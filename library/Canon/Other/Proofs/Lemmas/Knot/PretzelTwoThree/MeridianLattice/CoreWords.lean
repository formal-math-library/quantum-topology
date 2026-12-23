import Canon.Other.Proofs.Lemmas.Knot.PretzelTwoThree.CoreMonomial
import Canon.Other.Proofs.Lemmas.Knot.PretzelTwoThree.GraphLattice
import Canon.Other.Proofs.Lemmas.Knot.PretzelTwoThree.MeridianLattice.InnerBases
import Canon.Other.Proofs.Lemmas.Knot.PretzelTwoThree.MeridianLattice.LevelImages
import Canon.Other.Proofs.Lemmas.Knot.PretzelTwoThree.MeridianLattice.SideMeridian
import Canon.Other.Proofs.Lemmas.Knot.PretzelTwoThree.MeridianLattice.StackClass
import Canon.Other.Proofs.Lemmas.Skein.PretzelTwoThree.CoreReadout

/-!
# Words in the two cores on the level

A product of cores on the level is in the collar a stack of cores. A loop that is the last or the
first factor sits beside the stack on its inner or its outer side. A small circle about a side
beside cores is read as a meridian.

## Main definitions

* `Canon.PretzelTwoThree.coreSkein`: a core on the level.
* `Canon.PretzelTwoThree.coreWord`: the powers of the two cores.

## Main results

* `Canon.PretzelTwoThree.collarClass_loops_mul_coreWord`
* `Canon.PretzelTwoThree.collarClass_coreWord_mul`
* `Canon.PretzelTwoThree.readout_side_mul_coreWord`
* `Canon.PretzelTwoThree.readout_sides_mul_coreWord`
-/

noncomputable section

open Real Set Function
open scoped Manifold ContDiff Topology

namespace Canon.PretzelTwoThree

open Skein.FourPuncturedSphere (ellipsePoint)

lemma isLevelLoop_core {w : ℝ} (hw : w = 0 ∨ w = 1 / 2) : IsLevelLoop fun t : ℝ => (t, w) := by
  rcases hw with rfl | rfl
  · exact (isCrossGraph_zero_core (c := 0) ⟨by norm_num, by norm_num⟩).isLevelLoop
  · exact (isCrossGraph_half_core (c := 1 / 2) ⟨by norm_num, by norm_num⟩).isLevelLoop

variable (R : Type*) [CommRing R] (A : Rˣ)

/-- The core at the angle `w` on the level. -/
def coreSkein {w : ℝ} (hw : w = 0 ∨ w = 1 / 2) : SkeinAlgebra levelOrientation R A :=
  (isLevelLoop_core hw).curve.skein levelOrientation R A

/-- `b` cores at one half times `a` cores at zero. -/
def coreWord (a b : ℕ) : SkeinAlgebra levelOrientation R A :=
  coreSkein R A (w := 1 / 2) (.inr rfl) ^ b * coreSkein R A (w := 0) (.inl rfl) ^ a

/-- The angle of the `i`-th of the cores of a word. -/
def wordAngle (a b : ℕ) : Fin (b + a) → ℝ := Fin.append (fun _ => 1 / 2) fun _ => 0

/-- The number in the stack of the `i`-th of `N` cores, so that the times increase with `i`. -/
def stackNumber (σ : ℤ) (N : ℕ) (i : Fin N) : ℕ := if σ = 1 then (Fin.rev i : ℕ) else i

/-- The time of the `i`-th of the cores of a word. -/
def wordTime (σ : ℤ) (a b : ℕ) : Fin (b + a) → ℝ :=
  Fin.append (fun i => stackTime σ (stackNumber σ b i))
    fun i => stackTime σ (stackNumber σ a i)

variable {R A}

lemma wordAngle_mem (a b : ℕ) (i : Fin (b + a)) :
    wordAngle a b i = 0 ∨ wordAngle a b i = 1 / 2 := by
  induction i using Fin.addCases <;> simp [wordAngle]

lemma prod_ofFn_core (a b : ℕ) :
    (List.ofFn fun i => coreSkein R A (wordAngle_mem a b i)).prod = coreWord R A a b := by
  have e : (fun i => coreSkein R A (wordAngle_mem a b i)) = Fin.append
      (fun _ : Fin b => coreSkein R A (w := 1 / 2) (.inr rfl))
      fun _ : Fin a => coreSkein R A (w := 0) (.inl rfl) := by
    funext i
    induction i using Fin.addCases <;>
      simp only [Fin.append_left, Fin.append_right] <;>
      congr 1 <;> simp [wordAngle]
  rw [e, List.ofFn_fin_append, List.prod_append, List.ofFn_const, List.ofFn_const,
    List.prod_replicate, List.prod_replicate, coreWord]

lemma stackTime_stackNumber_lt {σ : ℤ} (hσ : σ = 1 ∨ σ = -1) {N : ℕ} {i j : Fin N} (h : i < j) :
    stackTime σ (stackNumber σ N i) < stackTime σ (stackNumber σ N j) := by
  have key : ∀ {k l : ℕ}, k < l → (1 : ℝ) / (100 * ((l : ℝ) + 1)) < 1 / (100 * ((k : ℝ) + 1)) :=
    fun {k l} h => one_div_lt_one_div_of_lt (by positivity)
      (by linarith [show (k : ℝ) < l from Nat.cast_lt.2 h])
  rcases hσ with rfl | rfl
  · simp only [stackNumber, if_pos, stackTime, Int.cast_one]
    linarith [key (show (Fin.rev j : ℕ) < Fin.rev i from Fin.rev_lt_rev.2 h)]
  · simp only [stackNumber, show (-1 : ℤ) ≠ 1 by norm_num, if_false, stackTime, Int.cast_neg,
      Int.cast_one, neg_div]
    linarith [key (show (i : ℕ) < j from h)]

/-- Two cores of a word are disjoint or have increasing times. -/
lemma word_ordered {σ : ℤ} (hσ : σ = 1 ∨ σ = -1) (a b : ℕ) (i j : Fin (b + a)) (h : i < j) :
    Disjoint (isLevelLoop_core (wordAngle_mem a b i)).curve.range
        (isLevelLoop_core (wordAngle_mem a b j)).curve.range ∨
      wordTime σ a b i < wordTime σ a b j := by
  have hdis : ∀ {v w : ℝ} (hv : v = 0 ∨ v = 1 / 2) (hw : w = 0 ∨ w = 1 / 2), v = 1 / 2 → w = 0 →
      Disjoint (isLevelLoop_core hv).curve.range (isLevelLoop_core hw).curve.range :=
    fun {v w} hv hw e₁ e₂ => by
      subst e₁ e₂
      refine disjoint_left.2 ?_
      rintro _ ⟨s, rfl⟩ ⟨t, e⟩
      obtain ⟨k, l, e⟩ := levelPoint_eq_iff.1 (congrArg Subtype.val e :)
      have e2 := congrArg Prod.snd e
      simp only [Prod.snd_add] at e2
      have a₁ : (-1 : ℤ) < l := by exact_mod_cast (show (-1 : ℝ) < l by linarith)
      have a₂ : l < 0 := by exact_mod_cast (show (l : ℝ) < 0 by linarith)
      omega
  induction i using Fin.addCases with
  | left i =>
    induction j using Fin.addCases with
    | left j =>
      refine .inr ?_
      simp only [wordTime, Fin.append_left]
      exact stackTime_stackNumber_lt hσ (Fin.lt_def.2 (by
        have h := Fin.lt_def.1 h
        simp only [Fin.val_castAdd] at h
        omega))
    | right j => exact .inl (hdis (wordAngle_mem a b _) (wordAngle_mem a b _) (by simp [wordAngle])
      (by simp [wordAngle]))
  | right i =>
    induction j using Fin.addCases with
    | left j =>
      have h := Fin.lt_def.1 h
      simp only [Fin.val_natAdd, Fin.val_castAdd] at h
      omega
    | right j =>
      refine .inr ?_
      simp only [wordTime, Fin.append_right]
      exact stackTime_stackNumber_lt hσ (Fin.lt_def.2 (by
        have h := Fin.lt_def.1 h
        simp only [Fin.val_natAdd] at h
        omega))

lemma exists_stackNumber_eq (σ : ℤ) {N k : ℕ} (hk : k < N) :
    ∃ i : Fin N, stackNumber σ N i = k := by
  unfold stackNumber
  split
  · exact ⟨Fin.rev ⟨k, hk⟩, by rw [Fin.rev_rev]⟩
  · exact ⟨⟨k, hk⟩, rfl⟩

lemma stackNumber_lt (σ : ℤ) {N : ℕ} (i : Fin N) : stackNumber σ N i < N := by
  unfold stackNumber
  split <;> exact Fin.is_lt _

lemma iUnion_levelCurve_word (σ : ℤ) (a b : ℕ) :
    ⋃ i, range (levelCurve (wordTime σ a b i) fun t => (t, wordAngle a b i)) =
      coreStack (stackTime σ) a b := by
  ext y
  simp only [mem_iUnion, coreStack, mem_union, exists_prop]
  constructor
  · rintro ⟨i, hi⟩
    induction i using Fin.addCases with
    | left i =>
      simp only [wordTime, wordAngle, Fin.append_left] at hi
      exact .inr ⟨_, stackNumber_lt σ i, hi⟩
    | right i =>
      simp only [wordTime, wordAngle, Fin.append_right] at hi
      exact .inl ⟨_, stackNumber_lt σ i, hi⟩
  · rintro (⟨k, hk, hy⟩ | ⟨k, hk, hy⟩) <;> obtain ⟨i, rfl⟩ := exists_stackNumber_eq σ hk
    · exact ⟨Fin.natAdd b i, by simp only [wordTime, wordAngle, Fin.append_right]; exact hy⟩
    · exact ⟨Fin.castAdd a i, by simp only [wordTime, wordAngle, Fin.append_left]; exact hy⟩

lemma wordTime_mem {σ : ℤ} (hσ : σ = 1 ∨ σ = -1) (a b : ℕ) (i : Fin (b + a)) :
    wordTime σ a b i ∈ Ioo (16 / 100 : ℝ) (20 / 100) := by
  have h : ∀ k : ℕ, stackTime σ k ∈ Ioo (16 / 100 : ℝ) (20 / 100) := fun k =>
    ⟨by linarith [(stackTime_mem hσ k).1], by linarith [(stackTime_mem hσ k).2]⟩
  induction i using Fin.addCases <;>
    simp only [wordTime, Fin.append_left, Fin.append_right] <;> exact h _

/-- The times of the two stacks lie on the two sides of the top level. -/
lemma stackTime_side (k : ℕ) : 18 / 100 < stackTime 1 k ∧ stackTime (-1) k < 18 / 100 := by
  have h0 : (0 : ℝ) < 1 / (100 * ((k : ℝ) + 1)) := by positivity
  simp only [stackTime, Int.cast_one, Int.cast_neg, neg_div]
  constructor <;> linarith

lemma wordTime_side (a b : ℕ) (i : Fin (b + a)) :
    18 / 100 < wordTime 1 a b i ∧ wordTime (-1) a b i < 18 / 100 := by
  induction i using Fin.addCases <;>
    simp only [wordTime, Fin.append_left, Fin.append_right] <;>
    exact ⟨(stackTime_side _).1, (stackTime_side _).2⟩

variable {n : ℤ}

/-- Loops times cores are in the collar loops inside a stack. -/
theorem collarClass_loops_mul_coreWord {p : ℕ} {e : Fin p → ℝ → ℝ × ℝ}
    (he : ∀ i, IsLevelLoop (e i)) {τ : Fin p → ℝ} (hτ : StrictMono τ)
    (hmem : ∀ i, τ i ∈ Ioc (16 / 100 : ℝ) (18 / 100)) (a b : ℕ) :
    collarClass n R A
        ((List.ofFn fun i => (he i).curve.skein levelOrientation R A).prod * coreWord R A a b) =
      straightClass n R A
        (coreStack (stackTime 1) a b ∪ ⋃ i, range (levelCurve (τ i) (e i))) := by
  set c : Fin (p + (b + a)) → ℝ → ℝ × ℝ := Fin.append e fun i t => (t, wordAngle a b i) with hc
  have hcl : ∀ i, IsLevelLoop (c i) := fun i => by
    induction i using Fin.addCases with
    | left i => simpa [c] using he i
    | right i => simpa [c] using isLevelLoop_core (wordAngle_mem a b i)
  have hl : ∀ i, (hcl (Fin.castAdd (b + a) i)).curve = (he i).curve := fun i => by
    simp only [c, Fin.append_left]
  have hr : ∀ i, (hcl (Fin.natAdd p i)).curve = (isLevelLoop_core (wordAngle_mem a b i)).curve :=
    fun i => by simp only [c, Fin.append_right]
  have hprod : (List.ofFn fun i => (he i).curve.skein levelOrientation R A).prod * coreWord R A a b
      = (List.ofFn fun i => (hcl i).curve.skein levelOrientation R A).prod := by
    rw [← prod_ofFn_core, ← List.prod_append, ← List.ofFn_fin_append]
    refine congrArg (fun f => (List.ofFn f).prod) (funext fun i => ?_)
    induction i using Fin.addCases with
    | left i => rw [Fin.append_left, hl]
    | right i => rw [Fin.append_right, hr]; rfl
  rw [hprod, collarClass_prod_curve n hcl (Fin.append τ (wordTime 1 a b)) (fun i => ?_)
    fun i j hij => ?_]
  · congr 1
    rw [← iUnion_levelCurve_word 1 a b, union_comm]
    refine subset_antisymm (iUnion_subset fun i => ?_) (union_subset ?_ ?_)
    · induction i using Fin.addCases with
      | left i =>
        simp only [c, Fin.append_left]
        exact (subset_iUnion (fun i => range (levelCurve (τ i) (e i))) i).trans subset_union_left
      | right i =>
        simp only [c, Fin.append_right]
        exact (subset_iUnion (fun i =>
          range (levelCurve (wordTime 1 a b i) fun t => (t, wordAngle a b i))) i).trans
            subset_union_right
    · exact iUnion_subset fun i => subset_iUnion_of_subset (Fin.castAdd (b + a) i)
        (by simp only [c, Fin.append_left]; rfl)
    · exact iUnion_subset fun i => subset_iUnion_of_subset (Fin.natAdd p i)
        (by simp only [c, Fin.append_right]; rfl)
  · induction i using Fin.addCases with
    | left i =>
      rw [Fin.append_left]
      exact ⟨(hmem i).1, (hmem i).2.trans_lt (by norm_num)⟩
    | right i => rw [Fin.append_right]; exact wordTime_mem (.inl rfl) a b i
  · induction i using Fin.addCases with
    | left i =>
      induction j using Fin.addCases with
      | left j =>
        refine .inr ?_
        rw [Fin.append_left, Fin.append_left]
        exact hτ (Fin.lt_def.2 (by simpa using Fin.lt_def.1 hij))
      | right j =>
        refine .inr ?_
        rw [Fin.append_left, Fin.append_right]
        exact (hmem i).2.trans_lt (wordTime_side a b j).1
    | right i =>
      induction j using Fin.addCases with
      | left j =>
        have hij := Fin.lt_def.1 hij
        simp only [Fin.val_natAdd, Fin.val_castAdd] at hij
        omega
      | right j =>
        rw [Fin.append_right, Fin.append_right, hr, hr]
        exact word_ordered (.inl rfl) a b i j (Fin.lt_def.2 (by
          have h := Fin.lt_def.1 hij
          simp only [Fin.val_natAdd] at h
          omega))

/-- Cores times a loop are in the collar a loop outside a stack. -/
theorem collarClass_coreWord_mul {e : ℝ → ℝ × ℝ} (he : IsLevelLoop e) (a b : ℕ) :
    collarClass n R A (coreWord R A a b * he.curve.skein levelOrientation R A) =
      straightClass n R A
        (coreStack (stackTime (-1)) a b ∪ range (levelCurve (18 / 100) e)) := by
  set c : Fin (b + a + 1) → ℝ → ℝ × ℝ :=
    Fin.append (fun i t => (t, wordAngle a b i)) fun _ : Fin 1 => e with hc
  have hcl : ∀ i, IsLevelLoop (c i) := fun i => by
    induction i using Fin.addCases with
    | left i => simpa [c] using isLevelLoop_core (wordAngle_mem a b i)
    | right i => simpa [c] using he
  have hl : ∀ i, (hcl (Fin.castAdd 1 i)).curve = (isLevelLoop_core (wordAngle_mem a b i)).curve :=
    fun i => by simp only [c, Fin.append_left]
  have hr : ∀ i, (hcl (Fin.natAdd (b + a) i)).curve = he.curve :=
    fun i => by simp only [c, Fin.append_right]
  have hprod : coreWord R A a b * he.curve.skein levelOrientation R A =
      (List.ofFn fun i => (hcl i).curve.skein levelOrientation R A).prod := by
    rw [← prod_ofFn_core, show he.curve.skein levelOrientation R A =
      (List.ofFn fun _ : Fin 1 => he.curve.skein levelOrientation R A).prod by simp,
      ← List.prod_append, ← List.ofFn_fin_append]
    refine congrArg (fun f => (List.ofFn f).prod) (funext fun i => ?_)
    induction i using Fin.addCases with
    | left i => rw [Fin.append_left, hl]; rfl
    | right i => rw [Fin.append_right, hr]
  rw [hprod, collarClass_prod_curve n hcl
    (Fin.append (wordTime (-1) a b) fun _ => 18 / 100) (fun i => ?_) fun i j hij => ?_]
  · congr 1
    rw [← iUnion_levelCurve_word (-1) a b]
    refine subset_antisymm (iUnion_subset fun i => ?_) (union_subset ?_ ?_)
    · induction i using Fin.addCases with
      | left i =>
        simp only [c, Fin.append_left]
        exact (subset_iUnion (fun i =>
          range (levelCurve (wordTime (-1) a b i) fun t => (t, wordAngle a b i))) i).trans
            subset_union_left
      | right i =>
        simp only [c, Fin.append_right]
        exact subset_union_right
    · exact iUnion_subset fun i => subset_iUnion_of_subset (Fin.castAdd 1 i)
        (by simp only [c, Fin.append_left]; rfl)
    · exact subset_iUnion_of_subset (Fin.natAdd (b + a) 0)
        (by simp only [c, Fin.append_right]; rfl)
  · induction i using Fin.addCases with
    | left i => rw [Fin.append_left]; exact wordTime_mem (.inr rfl) a b i
    | right i => rw [Fin.append_right]; norm_num
  · induction i using Fin.addCases with
    | left i =>
      induction j using Fin.addCases with
      | left j =>
        rw [Fin.append_left, Fin.append_left, hl, hl]
        exact word_ordered (.inr rfl) a b i j (Fin.lt_def.2 (by
          have h := Fin.lt_def.1 hij
          simp only [Fin.val_castAdd] at h
          omega))
      | right j =>
        refine .inr ?_
        rw [Fin.append_left, Fin.append_right]
        exact (wordTime_side a b i).2
    | right i =>
      induction j using Fin.addCases with
      | left j =>
        have hij := Fin.lt_def.1 hij
        simp only [Fin.val_natAdd, Fin.val_castAdd] at hij
        omega
      | right j => exact absurd hij (by rw [Subsingleton.elim i j]; exact lt_irrefl _)

/-- The cores are in the collar their monomial. -/
theorem collarClass_coreWord (a b : ℕ) :
    collarClass n R A (coreWord R A a b) = coreClass n R A a b := by
  have h := collarClass_loops_mul_coreWord (n := n) (R := R) (A := A) (p := 0) (e := Fin.elim0)
    (fun i => i.elim0) (τ := Fin.elim0) (fun i => i.elim0) (fun i => i.elim0) a b
  simp only [List.ofFn_zero, List.prod_nil, one_mul, iUnion_of_empty, union_empty] at h
  rw [h, straightClass_stack_eq_coreClass n R A (.inl rfl)]

/-! ### Small circles about the sides -/

/-- Cores keep away from the squares about the points of the sides. -/
lemma coreStack_off {i : Fin 3} (hi : i ≠ 1) {σ : ℤ} {a b : ℕ} {x : ℝ × ℝ × ℝ}
    (hx : x ∈ coreStack (stackTime σ) a b) {p : ℝ × ℝ}
    (h₁ : |p.1 - (straightTarget i).1| < 1 / 5) (h₂ : |p.2 - (straightTarget i).2| < 1 / 5) :
    levelPoint (x.1, x.2.1) ≠ polarTorus p := by
  have hx0 : x.2.1 = 0 ∨ x.2.1 = 1 / 2 := by
    simp only [coreStack, mem_union, mem_iUnion, exists_prop] at hx
    rcases hx with ⟨k, -, t, rfl⟩ | ⟨k, -, t, rfl⟩
    · exact .inl rfl
    · exact .inr rfl
  intro e
  obtain ⟨k, l, e⟩ := levelPoint_eq_iff.1 e
  have e2 := congrArg Prod.snd e
  simp only [Prod.snd_add, polarAngles] at e2
  obtain ⟨u₁, u₂⟩ := abs_lt.1 h₁
  obtain ⟨v₁, v₂⟩ := abs_lt.1 h₂
  have hr : 0 < p.1 ^ 2 + p.2 ^ 2 ∧ p.1 ^ 2 + p.2 ^ 2 ≠ 3 := by
    fin_cases i
    · simp [straightTarget] at v₁ v₂ ⊢
      constructor <;> nlinarith
    · exact absurd rfl hi
    · simp [straightTarget] at u₁ u₂ v₁ v₂ ⊢
      exact ⟨by nlinarith, fun h => by nlinarith⟩
  have hm := radialAngle_mem hr.1
  rcases hx0 with h | h <;> rw [h] at e2
  · have a₁ : (-1 : ℤ) < l := by exact_mod_cast (show (-1 : ℝ) < l by linarith [hm.1, hm.2])
    have a₂ : l < 0 := by exact_mod_cast (show (l : ℝ) < 0 by linarith [hm.1, hm.2])
    omega
  · obtain rfl : l = 0 := by
      have a₁ : (-1 : ℤ) < l := by exact_mod_cast (show (-1 : ℝ) < l by linarith [hm.1, hm.2])
      have a₂ : l < 1 := by exact_mod_cast (show (l : ℝ) < 1 by linarith [hm.1, hm.2])
      omega
    rw [Int.cast_zero, add_zero] at e2
    exact hr.2 (radialAngle_injective hr.1.le (by norm_num)
      (e2.symm.trans (by norm_num [radialAngle])))

variable {S : Type*} [CommRing S] {φ : R →+* S} {M : Type*} [AddCommGroup M] [Module S M]
  {Φ : SkeinModule (modelKnot n).complementOrientation R A →ₛₗ[φ] M} {x : S}
  (hX : ∀ L U, (modelKnot n).IsMeridianExtension L U →
    Φ (SkeinModule.mk _ R A U) = x • Φ (SkeinModule.mk _ R A L))

include hX in
/-- A circle about a side is read as a meridian beside cores. -/
theorem readout_side_mul_coreWord {i : Fin 3} (hi : i ≠ 1) (a b : ℕ) :
    Φ (collarClass n R A
        ((isLevelLoop_sideLift hi).curve.skein levelOrientation R A * coreWord R A a b)) =
      x • Φ (coreClass n R A a b) := by
  have h := collarClass_loops_mul_coreWord (n := n) (R := R) (A := A)
    (e := fun _ : Fin 1 => sideLift i) (fun _ => isLevelLoop_sideLift hi)
    (τ := fun _ => 17 / 100) (fun a b h => absurd (Subsingleton.elim a b) h.ne)
    (fun _ => by norm_num) a b
  simp only [List.ofFn_succ, List.ofFn_zero, List.prod_cons, List.prod_nil, mul_one,
    iUnion_const] at h
  obtain ⟨L, U, hU, hL, hU'⟩ := exists_isMeridianExtension_union_sideLift (n := n) hi
    (isStraightSet_stack (σ := 1) (.inl rfl) a b) (θ := 17 / 100) (by norm_num)
    (fun y hy p => coreStack_off hi hy) A
  rw [h, hU', hX L U hU, ← hL, straightClass_stack_eq_coreClass n R A (.inl rfl)]

include hX in
/-- Circles about both sides are read as two meridians beside cores. -/
theorem readout_sides_mul_coreWord (a b : ℕ) :
    Φ (collarClass n R A
        ((isLevelLoop_sideLift (i := 0) (by decide)).curve.skein levelOrientation R A *
          (isLevelLoop_sideLift (i := 2) (by decide)).curve.skein levelOrientation R A *
            coreWord R A a b)) =
      x ^ 2 • Φ (coreClass n R A a b) := by
  have hσ : (1 : ℤ) = 1 ∨ (1 : ℤ) = -1 := .inl rfl
  have he : ∀ j : Fin 2, IsLevelLoop (![sideLift 0, sideLift 2] j) := fun j => by
    fin_cases j <;> exact isLevelLoop_sideLift (by decide)
  have h := collarClass_loops_mul_coreWord (n := n) (R := R) (A := A) he
    (τ := ![17 / 100, 175 / 1000]) (by
      intro p q hpq
      fin_cases p <;> fin_cases q <;> first | (simp at hpq; done) | (simp; norm_num))
    (fun j => by fin_cases j <;> norm_num) a b
  simp only [List.ofFn_succ, List.ofFn_zero, List.prod_cons, List.prod_nil, mul_one,
    Matrix.cons_val_zero, Matrix.cons_val_one, Fin.succ_zero_eq_one] at h
  set c := levelCurve (175 / 1000) (sideLift 2) with hc
  obtain ⟨hk, ha⟩ := isStraightKnot_levelCurve (θ := 175 / 1000)
    (isLevelLoop_sideLift (i := 2) (by decide)) ⟨by norm_num, by norm_num⟩
  have hS := (isStraightSet_stack (n := n) hσ a b).union (hk.isStraightSet ha)
    (disjoint_right.2 fun y ⟨t, e⟩ hy => by
      rcases mem_periodShifts_coreStack.1 hy with ⟨-, -, k, -, e'⟩ | ⟨-, -, k, -, e'⟩ <;>
        · subst e
          simp only [levelCurve] at e'
          have h0 : (0 : ℝ) < 1 / (100 * ((k : ℝ) + 1)) := by positivity
          simp only [stackTime, Int.cast_one] at e'
          linarith)
  obtain ⟨L, U, hU, hL, hU'⟩ := exists_isMeridianExtension_union_sideLift (n := n)
    (i := 0) (by decide) hS (θ := 17 / 100) (by norm_num) (fun y hy p h₁ h₂ => by
      rcases hy with hy | ⟨t, rfl⟩
      · exact coreStack_off (by decide) hy h₁ h₂
      · intro e
        have hne : ellipsePoint (straightTarget 2) (1 / 10, 0) (0, 1 / 10) t ≠ (0, 0) :=
          fun h => (mem_polarPlane.1 (targetCircle_mem 2 t)).1 h
        obtain ⟨u₁, u₂⟩ := abs_lt.1 h₂
        have hp : p ≠ (0, 0) := fun h => by
          subst h
          simp [straightTarget] at u₁ u₂
          linarith
        have := eq_of_polarTorus_eq hne hp e
        have b := ellipsePoint_bounds (straightTarget 2) (r := 1 / 10) (by norm_num) t
        subst this
        simp [straightTarget] at b u₁ u₂
        linarith [b.2.1, b.2.2]) A
  obtain ⟨L', U', hU₂, hL', hU₂'⟩ := exists_isMeridianExtension_union_sideLift (n := n)
    (i := 2) (by decide) (isStraightSet_stack (σ := 1) hσ a b) (θ := 175 / 1000) (by norm_num)
    (fun y hy p => coreStack_off (by decide) hy) A
  have hU₃ : ⋃ j : Fin 2, range (levelCurve (![17 / 100, 175 / 1000] j)
      (![sideLift 0, sideLift 2] j)) =
      range c ∪ range (levelCurve (17 / 100) (sideLift 0)) := by
    ext y
    simp [Fin.exists_fin_two, or_comm, hc]
  rw [hU₃, ← union_assoc, hU'] at h
  rw [h, hX L U hU, ← hL, hU₂', hX L' U' hU₂, ← hL', smul_smul, ← sq,
    straightClass_stack_eq_coreClass n R A hσ]

end Canon.PretzelTwoThree

end
