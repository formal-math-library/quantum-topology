import Canon.Other.Proofs.FiniteType.Magnus
import Mathlib.Algebra.TrivSqZeroExt.Basic
import Mathlib.Tactic.NoncommRing

/-!
# Combed horizontal chord diagrams

The chords to the last strand generate a free subalgebra, the others the algebra on one strand
fewer, and products of the two in this order span. Freeness is proved by letting the algebra act
on the free algebra: the chords to the last strand by left multiplication, the others by
derivations.
-/

namespace Canon

open FreeAlgebra (ι)
open HorizontalChordAlgebra

variable (R : Type*) [CommRing R] (n : ℕ)

/-- Letter `j` as the chord between strand `j` and the last one. -/
noncomputable def pushWord : FreeAlgebra R (Fin n) →ₐ[R] HorizontalChordAlgebra R (n + 1) :=
  FreeAlgebra.lift R fun j => chord j.castSucc (Fin.last n)

/-- The inclusion that adds a bare last strand. -/
noncomputable def addLast : HorizontalChordAlgebra R n →ₐ[R] HorizontalChordAlgebra R (n + 1) :=
  strandMap fun j => Fin.lastCases none some j

/-- The map that deletes the last strand. -/
noncomputable def forgetLast :
    HorizontalChordAlgebra R (n + 1) →ₐ[R] HorizontalChordAlgebra R n :=
  strandMap fun j => some j.castSucc

variable {R n}

@[simp]
theorem pushWord_ι (j : Fin n) : pushWord R n (ι R j) = chord j.castSucc (Fin.last n) :=
  FreeAlgebra.lift_ι_apply _ _

theorem filter_lastCases_eq_some (i : Fin n) :
    (Finset.univ.filter fun a : Fin (n + 1) =>
      (Fin.lastCases none some a : Option (Fin n)) = some i) = {i.castSucc} := by
  ext a
  cases a using Fin.lastCases <;> simp [Fin.ext_iff]
  omega

@[simp]
theorem addLast_chord (a b : Fin n) :
    addLast R n (chord a b) = chord a.castSucc b.castSucc := by
  rcases eq_or_ne a b with rfl | h
  · simp [addLast]
  · simp [addLast, blockChord, h, filter_lastCases_eq_some]

theorem forgetLast_chord_last (a : Fin (n + 1)) :
    forgetLast R n (chord a (Fin.last n)) = 0 := by
  rcases eq_or_ne a (Fin.last n) with rfl | h
  · simp [forgetLast]
  · simp [forgetLast, blockChord]

theorem forgetLast_chord (a b : Fin n) :
    forgetLast R n (chord a.castSucc b.castSucc) = chord a b := by
  rcases eq_or_ne a b with rfl | h
  · simp [forgetLast]
  · simp [forgetLast, blockChord, h, Finset.filter_eq']

@[simp]
theorem forgetLast_addLast (x : HorizontalChordAlgebra R n) :
    forgetLast R n (addLast R n x) = x := by
  have : (forgetLast R n).comp (addLast R n) = AlgHom.id R _ := algHom_ext fun i j => by
    simp [forgetLast_chord]
  exact DFunLike.congr_fun this x

theorem addLast_injective : Function.Injective (addLast R n) :=
  Function.LeftInverse.injective forgetLast_addLast

theorem forgetLast_pushWord (x : FreeAlgebra R (Fin n)) :
    forgetLast R n (pushWord R n x) =
      algebraMap R _ (FreeAlgebra.algebraMapInv x) := by
  have : (forgetLast R n).comp (pushWord R n) =
      (Algebra.ofId R _).comp FreeAlgebra.algebraMapInv := FreeAlgebra.hom_ext <| funext fun j => by
    simp [forgetLast_chord_last, FreeAlgebra.algebraMapInv]
  exact DFunLike.congr_fun this x

variable (R) in
/-- The combed elements of degree `k`. -/
noncomputable def combedSpan (n k : ℕ) : Submodule R (HorizontalChordAlgebra R (n + 1)) :=
  Submodule.span R {x | ∃ i j w d, i + j = k ∧ w ∈ freeGrading R (Fin n) i ∧ d ∈ degree R n j ∧
    x = pushWord R n w * addLast R n d}

theorem mem_combedSpan {k i j : ℕ} (h : i + j = k) {w : FreeAlgebra R (Fin n)}
    (hw : w ∈ freeGrading R (Fin n) i) {d : HorizontalChordAlgebra R n} (hd : d ∈ degree R n j) :
    pushWord R n w * addLast R n d ∈ combedSpan R n k :=
  Submodule.subset_span ⟨i, j, w, d, h, hw, hd, rfl⟩

theorem ι_mem_freeGrading (j : Fin n) : ι R j ∈ freeGrading R (Fin n) 1 := by
  rw [freeGrading, pow_one]
  exact Submodule.subset_span ⟨j, rfl⟩

theorem chord_commutator {a b : Fin n} (hab : a ≠ b) (c : Fin n) :
    ∃ q ∈ freeGrading R (Fin n) 2, addLast R n (chord a b) * pushWord R n (ι R c) =
      pushWord R n (ι R c) * addLast R n (chord a b) + pushWord R n q := by
  have key : ∀ a b : Fin n, a ≠ b →
      addLast R n (chord a b) * pushWord R n (ι R a) =
        pushWord R n (ι R a) * addLast R n (chord a b) +
          pushWord R n (ι R a * ι R b - ι R b * ι R a) := by
    intro a b hab
    have h₁ : a.castSucc ≠ b.castSucc := by simpa using hab
    have e₁ := (commute_chord_add (R := R) (i := a.castSucc) (j := Fin.last n) (k := b.castSucc)
      h₁ (Fin.castSucc_lt_last b).ne').eq
    rw [chord_comm (Fin.last n) b.castSucc] at e₁
    simp only [addLast_chord, pushWord_ι, map_sub, map_mul]
    rw [mul_add, add_mul] at e₁
    linear_combination (norm := noncomm_ring) -e₁
  by_cases h : c = a
  · subst h
    exact ⟨_, Submodule.sub_mem _
      (SetLike.mul_mem_graded (ι_mem_freeGrading c) (ι_mem_freeGrading b))
      (SetLike.mul_mem_graded (ι_mem_freeGrading b) (ι_mem_freeGrading c)), key c b hab⟩
  by_cases h' : c = b
  · subst h'
    refine ⟨_, Submodule.sub_mem _
      (SetLike.mul_mem_graded (ι_mem_freeGrading c) (ι_mem_freeGrading a))
      (SetLike.mul_mem_graded (ι_mem_freeGrading a) (ι_mem_freeGrading c)), ?_⟩
    rw [chord_comm a c]
    exact key c a (Ne.symm hab)
  refine ⟨0, Submodule.zero_mem _, ?_⟩
  rw [map_zero, add_zero, addLast_chord, pushWord_ι]
  exact (commute_chord (by simpa [eq_comm] using h) (Fin.castSucc_lt_last a).ne
    (by simpa [eq_comm] using h') (Fin.castSucc_lt_last b).ne).eq

theorem addLast_chord_mul_pushWord (a b : Fin n) {i : ℕ} {w : FreeAlgebra R (Fin n)}
    (hw : w ∈ freeGrading R (Fin n) i) :
    ∃ q ∈ freeGrading R (Fin n) (i + 1), addLast R n (chord a b) * pushWord R n w =
      pushWord R n w * addLast R n (chord a b) + pushWord R n q := by
  rcases eq_or_ne a b with rfl | hab
  · exact ⟨0, Submodule.zero_mem _, by simp⟩
  induction hw using Submodule.pow_induction_on_left' with
  | algebraMap r =>
    refine ⟨0, Submodule.zero_mem _, ?_⟩
    rw [map_zero, add_zero, AlgHom.commutes]
    exact (Algebra.commutes r _).symm
  | add x y i _ _ hx hy =>
    obtain ⟨q, hq, hq'⟩ := hx
    obtain ⟨q', hq₂, hq₂'⟩ := hy
    refine ⟨q + q', Submodule.add_mem _ hq hq₂, ?_⟩
    rw [map_add, map_add, mul_add, hq', hq₂']
    noncomm_ring
  | mem_mul m hm i x hx ih =>
    obtain ⟨q, hq, hq'⟩ := ih
    obtain ⟨p, hp, hp'⟩ : ∃ p ∈ freeGrading R (Fin n) 2,
        addLast R n (chord a b) * pushWord R n m =
          pushWord R n m * addLast R n (chord a b) + pushWord R n p := by
      induction hm using Submodule.span_induction with
      | mem m hm => obtain ⟨c, rfl⟩ := hm; exact chord_commutator hab c
      | zero => exact ⟨0, Submodule.zero_mem _, by simp⟩
      | add x y _ _ hx hy =>
        obtain ⟨q, hq, hq'⟩ := hx
        obtain ⟨q', hq₂, hq₂'⟩ := hy
        refine ⟨q + q', Submodule.add_mem _ hq hq₂, ?_⟩
        rw [map_add, map_add, mul_add, hq', hq₂']
        noncomm_ring
      | smul r x _ hx =>
        obtain ⟨q, hq, hq'⟩ := hx
        exact ⟨r • q, Submodule.smul_mem _ _ hq,
          by rw [map_smul, map_smul, Algebra.mul_smul_comm, hq', smul_add, Algebra.smul_mul_assoc]⟩
    have hm₁ : m ∈ freeGrading R (Fin n) 1 := by rw [freeGrading, pow_one]; exact hm
    refine ⟨m * q + p * x, Submodule.add_mem _ ?_ ?_, ?_⟩
    · rw [show i.succ + 1 = 1 + (i + 1) by omega]
      exact SetLike.mul_mem_graded hm₁ hq
    · rw [show i.succ + 1 = 2 + i by omega]
      exact SetLike.mul_mem_graded hp hx
    · calc addLast R n (chord a b) * pushWord R n (m * x)
          = addLast R n (chord a b) * pushWord R n m * pushWord R n x := by
            rw [map_mul, mul_assoc]
        _ = pushWord R n m * (addLast R n (chord a b) * pushWord R n x) +
              pushWord R n p * pushWord R n x := by rw [hp']; noncomm_ring
        _ = _ := by rw [hq', map_mul, map_add, map_mul, map_mul]; noncomm_ring

theorem degree_le_combedSpan (k : ℕ) : degree R (n + 1) k ≤ combedSpan R n k := by
  intro x hx
  induction hx using Submodule.pow_induction_on_left' with
  | algebraMap r =>
    have h := mem_combedSpan (R := R) (n := n) (zero_add 0)
      (SetLike.algebraMap_mem_graded (freeGrading R (Fin n)) r)
      (SetLike.one_mem_graded (degree R n))
    rwa [map_one, mul_one, AlgHom.commutes] at h
  | add x y i _ _ hx hy => exact Submodule.add_mem _ hx hy
  | mem_mul m hm i x hx ih =>
    clear hx
    induction hm using Submodule.span_induction with
    | mem m hm =>
      obtain ⟨⟨a, b⟩, rfl⟩ := hm
      dsimp only
      induction ih using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨i', j', w, d, rfl, hw, hd, rfl⟩ := hx
        have hlast : ∀ c : Fin n, chord c.castSucc (Fin.last n) *
            (pushWord R n w * addLast R n d) ∈ combedSpan R n (i' + j').succ := fun c => by
          rw [← pushWord_ι c, ← mul_assoc, ← map_mul]
          exact mem_combedSpan (show 1 + i' + j' = _ by omega)
            (SetLike.mul_mem_graded (ι_mem_freeGrading c) hw) hd
        induction a using Fin.lastCases with
        | last =>
          induction b using Fin.lastCases with
          | last => simp
          | cast b => simpa [chord_comm (Fin.last n) b.castSucc] using hlast b
        | cast a =>
          induction b using Fin.lastCases with
          | last => exact hlast a
          | cast b =>
            obtain ⟨q, hq, hq'⟩ := addLast_chord_mul_pushWord a b hw
            rw [← addLast_chord, ← mul_assoc, hq', add_mul, mul_assoc, ← map_mul (addLast R n)]
            exact Submodule.add_mem _ (mem_combedSpan (show i' + (1 + j') = _ by omega) hw
                (SetLike.mul_mem_graded (chord_mem_degree_one a b) hd))
              (mem_combedSpan (show i' + 1 + j' = _ by omega) hq hd)
      | zero => simp
      | add x y _ _ hx hy => rw [mul_add]; exact Submodule.add_mem _ hx hy
      | smul r x _ hx => rw [Algebra.mul_smul_comm]; exact Submodule.smul_mem _ _ hx
    | zero => simp
    | add x y _ _ hx hy => rw [add_mul]; exact Submodule.add_mem _ hx hy
    | smul r x _ hx => rw [Algebra.smul_mul_assoc]; exact Submodule.smul_mem _ _ hx

section Representation

/-- Values on the letters of the derivation attached to the chord between strands `a` and `b`. -/
noncomputable def chordDerivationValue (a b c : Fin n) : FreeAlgebra R (Fin n) :=
  if c = a then ι R a * ι R b - ι R b * ι R a
  else if c = b then ι R b * ι R a - ι R a * ι R b
  else 0

/-- The derivation of the free algebra attached to the chord between strands `a` and `b`. -/
noncomputable def chordDerivation (a b : Fin n) : Module.End R (FreeAlgebra R (Fin n)) where
  toFun w := (FreeAlgebra.lift R
    (fun c => (TrivSqZeroExt.inl (ι R c) + TrivSqZeroExt.inr (chordDerivationValue a b c) :
      TrivSqZeroExt (FreeAlgebra R (Fin n)) (FreeAlgebra R (Fin n)))) w).snd
  map_add' v w := by simp
  map_smul' r w := by simp

theorem fst_lift_chordDerivation (a b : Fin n) (w : FreeAlgebra R (Fin n)) :
    (FreeAlgebra.lift R
      (fun c => (TrivSqZeroExt.inl (ι R c) + TrivSqZeroExt.inr (chordDerivationValue a b c) :
        TrivSqZeroExt (FreeAlgebra R (Fin n)) (FreeAlgebra R (Fin n)))) w).fst = w := by
  induction w using FreeAlgebra.induction with
  | grade0 r => simp [TrivSqZeroExt.algebraMap_eq_inl']
  | grade1 x => simp
  | add x y hx hy => simp [hx, hy]
  | mul x y hx hy => simp [hx, hy]

theorem chordDerivation_mul (a b : Fin n) (v w : FreeAlgebra R (Fin n)) :
    chordDerivation a b (v * w) = chordDerivation a b v * w + v * chordDerivation a b w := by
  simp [chordDerivation, fst_lift_chordDerivation, add_comm]

theorem chordDerivation_ι (a b c : Fin n) :
    chordDerivation a b (ι R c) = chordDerivationValue a b c := by
  simp [chordDerivation]

theorem chordDerivation_algebraMap (a b : Fin n) (r : R) :
    chordDerivation a b (algebraMap R (FreeAlgebra R (Fin n)) r) = 0 := by
  simp [chordDerivation, TrivSqZeroExt.algebraMap_eq_inl']

theorem derivation_ext {D E : Module.End R (FreeAlgebra R (Fin n))}
    (hD : ∀ v w, D (v * w) = D v * w + v * D w) (hE : ∀ v w, E (v * w) = E v * w + v * E w)
    (h₀ : ∀ r, D (algebraMap R _ r) = E (algebraMap R _ r)) (h₁ : ∀ c, D (ι R c) = E (ι R c)) :
    D = E := LinearMap.ext fun w => by
  induction w using FreeAlgebra.induction with
  | grade0 r => exact h₀ r
  | grade1 x => exact h₁ x
  | add x y hx hy => rw [map_add, map_add, hx, hy]
  | mul x y hx hy => rw [hD, hE, hx, hy]

/-- The images of the chords in the endomorphisms of the free algebra. -/
noncomputable def lastStrandAction (i j : Fin (n + 1)) : Module.End R (FreeAlgebra R (Fin n)) :=
  Fin.lastCases (Fin.lastCases 0 (fun b => LinearMap.mulLeft R (ι R b)) j)
    (fun a => Fin.lastCases (LinearMap.mulLeft R (ι R a))
      (fun b => if a = b then 0 else chordDerivation a b) j) i

theorem chordDerivationValue_symm (a b c : Fin n) :
    (chordDerivationValue a b c : FreeAlgebra R (Fin n)) = chordDerivationValue b a c := by
  unfold chordDerivationValue
  split_ifs <;> simp_all

theorem chordDerivation_symm (a b : Fin n) :
    (chordDerivation a b : Module.End R (FreeAlgebra R (Fin n))) = chordDerivation b a :=
  derivation_ext (chordDerivation_mul a b) (chordDerivation_mul b a)
    (by simp [chordDerivation_algebraMap])
    (fun c => by rw [chordDerivation_ι, chordDerivation_ι, chordDerivationValue_symm])

theorem chordDerivation_mulLeft (a b c : Fin n) :
    chordDerivation a b * LinearMap.mulLeft R (ι R c) =
      LinearMap.mulLeft R (ι R c) * chordDerivation a b +
        LinearMap.mulLeft R (chordDerivationValue a b c) :=
  LinearMap.ext fun w => by
    simp [chordDerivation_mul, chordDerivation_ι, add_comm]

theorem commute_chordDerivation {a b c d : Fin n} (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c)
    (hbd : b ≠ d) :
    Commute (chordDerivation a b : Module.End R (FreeAlgebra R (Fin n))) (chordDerivation c d) := by
  refine sub_eq_zero.mp (derivation_ext (E := 0) (fun v w => ?_) (by simp) (fun r => ?_)
    fun x => ?_)
  · simp only [LinearMap.sub_apply, Module.End.mul_apply, chordDerivation_mul, map_add]
    noncomm_ring
  · simp [chordDerivation_algebraMap]
  · simp only [LinearMap.sub_apply, Module.End.mul_apply, chordDerivation_ι, LinearMap.zero_apply]
    unfold chordDerivationValue
    split_ifs <;> simp_all [chordDerivation_mul, chordDerivation_ι, chordDerivationValue, eq_comm]

theorem commute_chordDerivation_add {a b c : Fin n} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    Commute (chordDerivation a b : Module.End R (FreeAlgebra R (Fin n)))
      (chordDerivation a c + chordDerivation b c) := by
  refine sub_eq_zero.mp (derivation_ext (E := 0) (fun v w => ?_) (by simp) (fun r => ?_)
    fun x => ?_)
  · simp only [LinearMap.sub_apply, Module.End.mul_apply, LinearMap.add_apply, chordDerivation_mul,
      map_add]
    noncomm_ring
  · simp [chordDerivation_algebraMap]
  · simp only [LinearMap.sub_apply, Module.End.mul_apply, LinearMap.add_apply, chordDerivation_ι,
      LinearMap.zero_apply]
    unfold chordDerivationValue
    split_ifs <;>
      simp_all [chordDerivation_mul, chordDerivation_ι, chordDerivationValue, eq_comm] <;>
      noncomm_ring

theorem isInfinitesimalBraidFamily_lastStrandAction :
    IsInfinitesimalBraidFamily (lastStrandAction (R := R) (n := n)) where
  symm i j := by
    cases i using Fin.lastCases <;> cases j using Fin.lastCases <;>
      simp [lastStrandAction]
    split_ifs <;> simp_all [chordDerivation_symm]
  diag i := by cases i using Fin.lastCases <;> simp [lastStrandAction]
  disjoint {i j k l} hij hkl hik hil hjk hjl := by
    have key : ∀ (a b c : Fin n), c ≠ a → c ≠ b →
        Commute (chordDerivation a b : Module.End R (FreeAlgebra R (Fin n)))
          (LinearMap.mulLeft R (ι R c)) := fun a b c hca hcb => by
      rw [Commute, SemiconjBy, chordDerivation_mulLeft, chordDerivationValue, if_neg hca,
        if_neg hcb]
      simp
    obtain ⟨i, rfl⟩ | rfl := i.eq_castSucc_or_eq_last
    · obtain ⟨j, rfl⟩ | rfl := j.eq_castSucc_or_eq_last
      · obtain ⟨k, rfl⟩ | rfl := k.eq_castSucc_or_eq_last
        · obtain ⟨l, rfl⟩ | rfl := l.eq_castSucc_or_eq_last
          · simp only [ne_eq, Fin.castSucc_inj] at hij hkl hik hil hjk hjl
            simp only [lastStrandAction, Fin.lastCases_castSucc, if_neg hij, if_neg hkl]
            exact commute_chordDerivation hik hil hjk hjl
          · simp only [ne_eq, Fin.castSucc_inj] at hij hik hjk
            simp only [lastStrandAction, Fin.lastCases_castSucc, Fin.lastCases_last, if_neg hij]
            exact key i j k (Ne.symm hik) (Ne.symm hjk)
        · obtain ⟨l, rfl⟩ | rfl := l.eq_castSucc_or_eq_last
          · simp only [ne_eq, Fin.castSucc_inj] at hij hil hjl
            simp only [lastStrandAction, Fin.lastCases_castSucc, Fin.lastCases_last, if_neg hij]
            exact key i j l (Ne.symm hil) (Ne.symm hjl)
          · exact absurd rfl hkl
      · obtain ⟨k, rfl⟩ := Fin.exists_castSucc_eq.mpr hjk.symm
        obtain ⟨l, rfl⟩ := Fin.exists_castSucc_eq.mpr hjl.symm
        simp only [ne_eq, Fin.castSucc_inj] at hkl hik hil
        simp only [lastStrandAction, Fin.lastCases_castSucc, Fin.lastCases_last, if_neg hkl]
        exact (key k l i hik hil).symm
    · obtain ⟨j, rfl⟩ := Fin.exists_castSucc_eq.mpr hij.symm
      obtain ⟨k, rfl⟩ := Fin.exists_castSucc_eq.mpr hik.symm
      obtain ⟨l, rfl⟩ := Fin.exists_castSucc_eq.mpr hil.symm
      simp only [ne_eq, Fin.castSucc_inj] at hkl hjk hjl
      simp only [lastStrandAction, Fin.lastCases_castSucc, Fin.lastCases_last, if_neg hkl]
      exact (key k l j hjk hjl).symm
  fourTerm {i j k} hij hik hjk := by
    obtain ⟨i, rfl⟩ | rfl := i.eq_castSucc_or_eq_last
    · obtain ⟨j, rfl⟩ | rfl := j.eq_castSucc_or_eq_last
      · simp only [ne_eq, Fin.castSucc_inj] at hij
        obtain ⟨k, rfl⟩ | rfl := k.eq_castSucc_or_eq_last
        · simp only [ne_eq, Fin.castSucc_inj] at hik hjk
          simp only [lastStrandAction, Fin.lastCases_castSucc, if_neg hij, if_neg hik, if_neg hjk]
          exact commute_chordDerivation_add hij hik hjk
        · simp only [lastStrandAction, Fin.lastCases_castSucc, Fin.lastCases_last, if_neg hij]
          rw [Commute, SemiconjBy, mul_add, add_mul, chordDerivation_mulLeft,
            chordDerivation_mulLeft]
          simp only [chordDerivationValue, hij, Ne.symm hij, if_true, if_false]
          refine LinearMap.ext fun w => ?_
          simp [sub_mul]
          abel
      · obtain ⟨k, rfl⟩ := Fin.exists_castSucc_eq.mpr hjk.symm
        simp only [ne_eq, Fin.castSucc_inj] at hik
        simp only [lastStrandAction, Fin.lastCases_castSucc, Fin.lastCases_last, if_neg hik]
        rw [Commute, SemiconjBy, mul_add, add_mul, chordDerivation_mulLeft,
          chordDerivationValue, if_pos rfl]
        refine LinearMap.ext fun w => ?_
        simp [mul_assoc, sub_mul]
        abel
    · obtain ⟨j, rfl⟩ := Fin.exists_castSucc_eq.mpr hij.symm
      obtain ⟨k, rfl⟩ := Fin.exists_castSucc_eq.mpr hik.symm
      simp only [ne_eq, Fin.castSucc_inj] at hjk
      simp only [lastStrandAction, Fin.lastCases_castSucc, Fin.lastCases_last, if_neg hjk]
      rw [Commute, SemiconjBy, mul_add, add_mul, chordDerivation_mulLeft,
        chordDerivationValue, if_pos rfl]
      refine LinearMap.ext fun w => ?_
      simp [mul_assoc, sub_mul]
      abel

theorem pushWord_injective : Function.Injective (pushWord R n) := by
  let ρ := lift (R := R) (lastStrandAction (R := R) (n := n))
    isInfinitesimalBraidFamily_lastStrandAction
  refine Function.LeftInverse.injective (g := fun x => ρ x 1) fun w => ?_
  have key : ρ.comp (pushWord R n) = Algebra.lmul R (FreeAlgebra R (Fin n)) :=
    FreeAlgebra.hom_ext <| funext fun j => by
      refine LinearMap.ext fun w => ?_
      simp [ρ, lastStrandAction]
  simpa using LinearMap.congr_fun (DFunLike.congr_fun key w) 1

end Representation

end Canon
