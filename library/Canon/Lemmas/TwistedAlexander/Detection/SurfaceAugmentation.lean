/-
The powers of the augmentation ideal of a surface group have torsion-free quotients.
-/
import Canon.GroupTheory.GroupAlgebraCompletion
import Canon.Lemmas.Surface.SurfaceRelator
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.GroupTheory.Commutator.Basic
import Mathlib.GroupTheory.PresentedGroup
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.RingTheory.Nilpotent.Basic
import Mathlib.Tactic.Group
import Mathlib.Tactic.Abel

/-!
# Augmentation quotients of surface groups

Let `A` have generators `X` and one relation `a b a⁻¹ b⁻¹ = c`, with `c` a product of commutators
of words without the letter `a`.  Modulo `I ^ n` the group ring `ℤ[A]` is spanned by the products
of factors `x - 1` along words of length less than `n` in which `a` is never followed by `b`,
because the relation moves a factor `a - 1` past a factor `b - 1`.  The same rule lets `A` act by
unipotent automorphisms on the free abelian group on these words, which shows that the products
are independent.  So every `ℤ[A] ⧸ I ^ n` is torsion-free.  This covers the closed orientable
surface groups and hence, as retracts, the free groups.

## Main results

* `TwistedAlexanderB.Detection.mem_augIdeal_pow_of_zsmul_mem_of_relation`
* `TwistedAlexanderB.Detection.mem_augIdeal_pow_of_zsmul_mem_surface`
* `TwistedAlexanderB.Detection.mem_augIdeal_pow_of_zsmul_mem_free`
-/

noncomputable section

open MonoidAlgebra Group.GroupAlgebraCompletion
open scoped commutatorElement

namespace TwistedAlexanderB.Detection

variable {X : Type*}

/-- In the word `w` the letter `a` is never followed by the letter `b`. -/
def NoPair (a b : X) : List X → Prop
  | [] => True
  | x :: w => ¬(x = a ∧ w.head? = some b) ∧ NoPair a b w

/-- The free abelian group on the words of length less than `n` without `a` followed by `b`. -/
abbrev WordModule (a b : X) (n : ℕ) : Type _ :=
  {w : List X // w.length < n ∧ NoPair a b w} →₀ ℤ

open Classical in
/-- The basis vector of a word, zero when it is too long or not allowed. -/
def wordVec (a b : X) (n : ℕ) (w : List X) : WordModule a b n :=
  if h : w.length < n ∧ NoPair a b w then Finsupp.single ⟨w, h⟩ 1 else 0

/-- The span of the words of length at least `j`. -/
def wordFiltration (a b : X) (n j : ℕ) : Submodule ℤ (WordModule a b n) :=
  Submodule.span ℤ {v | ∃ w : List X, j ≤ w.length ∧ v = wordVec a b n w}

variable {a b : X} {n : ℕ}

theorem wordVec_mem {w : List X} {j : ℕ} (h : j ≤ w.length) :
    wordVec a b n w ∈ wordFiltration a b n j :=
  Submodule.subset_span ⟨w, h, rfl⟩

theorem wordFiltration_antitone {i j : ℕ} (h : i ≤ j) :
    wordFiltration a b n j ≤ wordFiltration a b n i :=
  Submodule.span_mono fun _ ⟨w, hw, e⟩ => ⟨w, h.trans hw, e⟩

theorem eq_zero_of_mem_wordFiltration {j : ℕ} (hj : n ≤ j) {v : WordModule a b n}
    (hv : v ∈ wordFiltration a b n j) : v = 0 := by
  have h : wordFiltration a b n j ≤ ⊥ := Submodule.span_le.2 fun _ ⟨w, hw, e⟩ => by
    rw [e, wordVec, dif_neg fun h => by omega]
    exact zero_mem _
  exact (Submodule.mem_bot ℤ).1 (h hv)

theorem mem_wordFiltration_zero (v : WordModule a b n) : v ∈ wordFiltration a b n 0 := by
  induction v using Finsupp.induction_linear with
  | zero => exact zero_mem _
  | add u v hu hv => exact add_mem hu hv
  | single w r =>
    rw [show Finsupp.single w r = r • wordVec a b n w.1 by
      rw [wordVec, dif_pos w.2, Finsupp.smul_single_one]]
    exact Submodule.smul_mem _ _ (wordVec_mem (Nat.zero_le _))

/-- The map that takes the basis vector of a word `w` to `f w`. -/
def wordMap {N : Type*} [AddCommGroup N] (f : List X → N) : WordModule a b n →ₗ[ℤ] N :=
  Finsupp.linearCombination ℤ fun w : {w : List X // w.length < n ∧ NoPair a b w} => f w.1

theorem wordMap_wordVec {N : Type*} [AddCommGroup N] (f : List X → N) {w : List X}
    (hw : NoPair a b w) (hlong : n ≤ w.length → f w = 0) :
    wordMap f (wordVec a b n w) = f w := by
  by_cases h : w.length < n
  · simp [wordMap, wordVec, dif_pos (And.intro h hw)]
  · simp [wordVec, dif_neg fun h' : w.length < n ∧ _ => h h'.1, hlong (not_lt.1 h)]

theorem apply_mem_of_forall_wordVec {g : WordModule a b n →ₗ[ℤ] WordModule a b n} {k : ℕ}
    (h : ∀ w : List X, w.length < n → NoPair a b w → g (wordVec a b n w) ∈
      wordFiltration a b n (w.length + k)) (j : ℕ) {v : WordModule a b n}
    (hv : v ∈ wordFiltration a b n j) : g v ∈ wordFiltration a b n (j + k) := by
  suffices wordFiltration a b n j ≤ (wordFiltration a b n (j + k)).comap g from this hv
  refine Submodule.span_le.2 fun _ ⟨w, hw, e⟩ => ?_
  rw [e, SetLike.mem_coe, Submodule.mem_comap]
  by_cases hw' : w.length < n ∧ NoPair a b w
  · exact wordFiltration_antitone (by omega) (h w hw'.1 hw'.2)
  · rw [wordVec, dif_neg hw', map_zero]
    exact zero_mem _

/-- The automorphisms that differ from the identity by maps raising the length by `k`. -/
def raisingGroup (a b : X) (n k : ℕ) : Subgroup (Module.End ℤ (WordModule a b n))ˣ where
  carrier := {u | ∀ j, ∀ v ∈ wordFiltration a b n j,
    u.val v - v ∈ wordFiltration a b n (j + k) ∧ u⁻¹.val v - v ∈ wordFiltration a b n (j + k)}
  one_mem' j v _ := by simp
  inv_mem' {u} hu j v hv := by rw [inv_inv]; exact (hu j v hv).symm
  mul_mem' {u u'} hu hu' j v hv := by
    have hpres : ∀ (i : ℕ) (y), y ∈ wordFiltration a b n i →
        u.val y ∈ wordFiltration a b n i ∧ u'⁻¹.val y ∈ wordFiltration a b n i := fun i y hy =>
      ⟨by simpa using add_mem (wordFiltration_antitone (Nat.le_add_right i k) (hu i y hy).1) hy,
        by simpa using add_mem (wordFiltration_antitone (Nat.le_add_right i k) (hu' i y hy).2) hy⟩
    rw [mul_inv_rev, Units.val_mul, Units.val_mul, Module.End.mul_apply, Module.End.mul_apply]
    refine ⟨?_, ?_⟩
    · have h := add_mem (hpres _ _ (hu' j v hv).1).1 (hu j v hv).1
      rwa [map_sub, sub_add_sub_cancel] at h
    · have h := add_mem (hpres _ _ (hu j v hv).2).2 (hu' j v hv).2
      rwa [map_sub, sub_add_sub_cancel] at h

theorem mem_filtration_of_mem_raisingGroup {k : ℕ} {u : (Module.End ℤ (WordModule a b n))ˣ}
    (hu : u ∈ raisingGroup a b n k) {j : ℕ} {v : WordModule a b n}
    (hv : v ∈ wordFiltration a b n j) :
    u.val v ∈ wordFiltration a b n j := by
  simpa using add_mem (wordFiltration_antitone (Nat.le_add_right j k) (hu j v hv).1) hv

/-- Commutators raise the length by two. -/
theorem commutatorElement_mem_raisingGroup {u v : (Module.End ℤ (WordModule a b n))ˣ}
    (hu : u ∈ raisingGroup a b n 1) (hv : v ∈ raisingGroup a b n 1) :
    ⁅u, v⁆ ∈ raisingGroup a b n 2 := by
  have key : ∀ {u v : (Module.End ℤ (WordModule a b n))ˣ}, u ∈ raisingGroup a b n 1 →
      v ∈ raisingGroup a b n 1 → ∀ j, ∀ x ∈ wordFiltration a b n j,
        (u * v * u⁻¹ * v⁻¹).val x - x ∈ wordFiltration a b n (j + 2) := fun {u v} hu hv j x hx => by
    let y := (u⁻¹ * v⁻¹).val x
    have hy : y ∈ wordFiltration a b n j :=
      mem_filtration_of_mem_raisingGroup (mul_mem (inv_mem hu) (inv_mem hv)) hx
    have e : (u * v * u⁻¹ * v⁻¹).val x = u.val (v.val y) := by
      simp [y, Module.End.mul_apply]
    have e' : x = v.val (u.val y) := by
      simp [y, ← Module.End.mul_apply, ← mul_assoc]
    have h := sub_mem (hu _ _ (hv j y hy).1).1 (hv _ _ (hu j y hy).1).1
    simp only [map_sub, add_assoc, one_add_one_eq_two] at h
    rw [e]
    conv => arg 2; rw [e']
    convert h using 1
    abel
  refine fun j x hx => ⟨key hu hv j x hx, ?_⟩
  rw [commutatorElement_inv, commutatorElement_def]
  exact key hv hu j x hx

/-- A map that raises the length gives a unipotent automorphism. -/
theorem exists_unit_one_add (g : WordModule a b n →ₗ[ℤ] WordModule a b n)
    (hg : ∀ j, ∀ v ∈ wordFiltration a b n j, g v ∈ wordFiltration a b n (j + 1)) :
    ∃ u ∈ raisingGroup a b n 1, ∀ v, u.val v = v + g v := by
  have hpow : ∀ k, ∀ v : WordModule a b n, (g ^ k) v ∈ wordFiltration a b n k := by
    intro k
    induction k with
    | zero => exact fun v => by simpa using mem_wordFiltration_zero v
    | succ k ih => exact fun v => by rw [pow_succ', Module.End.mul_apply]; exact hg k _ (ih v)
  have hnil : IsNilpotent g :=
    ⟨n, LinearMap.ext fun v => eq_zero_of_mem_wordFiltration le_rfl (hpow n v)⟩
  refine ⟨hnil.isUnit_one_add.unit, fun j v hv => ⟨?_, ?_⟩, fun v => rfl⟩
  · simpa using hg j v hv
  · let y := (hnil.isUnit_one_add.unit⁻¹).val v
    have hy : y + g y = v := by
      have : (hnil.isUnit_one_add.unit).val y = v :=
        LinearMap.congr_fun hnil.isUnit_one_add.unit.mul_inv v
      exact this
    have hmem : ∀ i ≤ j, y ∈ wordFiltration a b n i := by
      intro i
      induction i with
      | zero => exact fun _ => mem_wordFiltration_zero y
      | succ i ih =>
        intro hi
        rw [eq_sub_of_add_eq hy]
        exact sub_mem (wordFiltration_antitone hi hv) (hg i y (ih (by omega)))
    rw [show (hnil.isUnit_one_add.unit⁻¹).val v - v = -g y by
      show y - v = _
      rw [← hy]; abel]
    exact neg_mem (hg j y (hmem j le_rfl))

open Classical in
/-- The action of the letter `a` by moving it past a following `b`, with correction `C`. -/
def pairVec (a b : X) (n : ℕ) (C : Module.End ℤ (WordModule a b n)) :
    List X → WordModule a b n
  | [] => wordVec a b n [a]
  | x :: w =>
    if x = b then
      let B : Module.End ℤ (WordModule a b n) := wordMap fun v => wordVec a b n (b :: v)
      B (pairVec a b n C w) + (C - 1) (pairVec a b n C w + B (pairVec a b n C w)) +
        (C - 1) (wordVec a b n w + B (wordVec a b n w))
    else wordVec a b n (a :: x :: w)

variable (a b) in
/-- The relator `a b a⁻¹ b⁻¹ c⁻¹`. -/
def pairRelator (c : FreeGroup X) : FreeGroup X :=
  FreeGroup.of a * FreeGroup.of b * (FreeGroup.of a)⁻¹ * (FreeGroup.of b)⁻¹ * c⁻¹

/-- **Torsion-freeness of the augmentation quotients for one commutator relation.** -/
theorem mem_augIdeal_pow_of_zsmul_mem_of_relation {X : Type*} {a b : X} (hab : a ≠ b)
    {c : FreeGroup X}
    (hc : c ∈ ⁅Subgroup.closure (FreeGroup.of '' {x | x ≠ a}),
      Subgroup.closure (FreeGroup.of '' {x | x ≠ a})⁆)
    (n : ℕ) (m : ℤ) (x : MonoidAlgebra ℤ (PresentedGroup {pairRelator a b c})) (hm : m ≠ 0)
    (hx : m • x ∈ augIdeal ℤ (PresentedGroup {pairRelator a b c}) ^ n) :
    x ∈ augIdeal ℤ (PresentedGroup {pairRelator a b c}) ^ n := by
  classical
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [Submodule.pow_zero, Ideal.one_eq_top]
    exact Submodule.mem_top
  let G := PresentedGroup {pairRelator a b c}
  let 𝕄 := WordModule a b n
  let K := Subgroup.closure (FreeGroup.of '' {x | x ≠ a})
  -- the operators of the letters other than `a`
  have hP : ∀ y : X, ∀ j, ∀ v ∈ wordFiltration a b n j,
      wordMap (fun w => wordVec a b n (y :: w)) v ∈ wordFiltration a b n (j + 1) := fun y j v hv =>
    apply_mem_of_forall_wordVec (fun w hw hw' => by
      rw [wordMap_wordVec _ hw' fun h => absurd h (by omega)]
      exact wordVec_mem le_rfl) j hv
  choose p hp hpv using fun y => exists_unit_one_add _ (hP y)
  let q : X → (Module.End ℤ 𝕄)ˣ := fun y => if y = a then 1 else p y
  let C := FreeGroup.lift q c
  have hC : C ∈ raisingGroup a b n 2 := by
    have hK : K.map (FreeGroup.lift q) ≤ raisingGroup a b n 1 := by
      rw [MonoidHom.map_closure, Subgroup.closure_le]
      rintro _ ⟨_, ⟨y, hy, rfl⟩, rfl⟩
      rw [FreeGroup.lift_apply_of]
      simp only [q, if_neg (show ¬y = a from hy)]
      exact hp y
    have h : (⁅K, K⁆).map (FreeGroup.lift q) ≤ raisingGroup a b n 2 := by
      rw [Subgroup.map_commutator, Subgroup.commutator_le]
      exact fun u hu v hv => commutatorElement_mem_raisingGroup (hK hu) (hK hv)
    exact h (Subgroup.mem_map_of_mem _ hc)
  -- the operator of `a`
  let V := pairVec a b n C.val
  have hB : ∀ {j v}, v ∈ wordFiltration a b n j →
      wordMap (fun w => wordVec a b n (b :: w)) v ∈ wordFiltration a b n (j + 1) :=
    fun {j v} hv => hP b j v hv
  have hV : ∀ w, V w ∈ wordFiltration a b n (w.length + 1) := by
    intro w
    induction w with
    | nil => exact wordVec_mem le_rfl
    | cons y w ih =>
      simp only [V, pairVec, List.length_cons]
      split_ifs
      · have hC' : ∀ {j v}, v ∈ wordFiltration a b n j →
            (C.val - 1 : Module.End ℤ 𝕄) v ∈ wordFiltration a b n (j + 2) :=
          fun {j v} hv => (hC j v hv).1
        have hle : wordVec a b n w ∈ wordFiltration a b n w.length := wordVec_mem le_rfl
        refine add_mem (add_mem (hB ih) (wordFiltration_antitone (by omega) (hC' (add_mem ih
          (wordFiltration_antitone (by omega) (hB ih))))))
          (hC' (add_mem hle (wordFiltration_antitone (by omega) (hB hle))))
      · exact wordVec_mem le_rfl
  have hVmap : ∀ w, NoPair a b w → wordMap V (wordVec a b n w) = V w := fun w hw =>
    wordMap_wordVec V hw fun h => eq_zero_of_mem_wordFiltration (by omega) (hV w)
  obtain ⟨ua, hua, huav⟩ := exists_unit_one_add (wordMap V)
    fun j v hv => apply_mem_of_forall_wordVec (fun w _ hw => by rw [hVmap w hw]; exact hV w) j hv
  let ρ : X → (Module.End ℤ 𝕄)ˣ := fun y => if y = a then ua else p y
  have hρc : FreeGroup.lift ρ c = C := by
    have hK : Set.EqOn (FreeGroup.lift ρ) (FreeGroup.lift q) K := by
      refine MonoidHom.eqOn_closure ?_
      rintro _ ⟨y, hy, rfl⟩
      simp [ρ, q, show ¬y = a from hy]
    exact hK ((Subgroup.commutator_le.2 fun u hu v hv => by
      rw [commutatorElement_def]
      exact mul_mem (mul_mem (mul_mem hu hv) (inv_mem hu)) (inv_mem hv)) hc)
  have hrel : ua * p b = C * p b * ua := Units.ext <| Finsupp.lhom_ext' fun w =>
    LinearMap.ext_ring (by
      have hw : Finsupp.single w (1 : ℤ) = wordVec a b n w.1 := by rw [wordVec, dif_pos w.2]
      have hbw : NoPair a b (b :: w.1) := ⟨fun h => hab h.1.symm, w.2.2⟩
      have e1 : wordMap (fun v => wordVec a b n (b :: v)) (wordVec a b n w.1) =
          wordVec a b n (b :: w.1) :=
        wordMap_wordVec _ w.2.2 fun h => absurd h (by have := w.2.1; omega)
      simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, Units.val_mul, Module.End.mul_apply,
        hw, huav, hpv, map_add, hVmap _ w.2.2]
      rw [e1, hVmap _ hbw]
      simp only [V, pairVec, if_pos, LinearMap.sub_apply, Module.End.one_apply, map_add, e1]
      abel)
  have hker : ∀ r ∈ ({pairRelator a b c} : Set (FreeGroup X)), FreeGroup.lift ρ r = 1 := by
    rintro r rfl
    have h1 : ρ a = ua := if_pos rfl
    have h2 : ρ b = p b := if_neg (Ne.symm hab)
    simp only [pairRelator, map_mul, map_inv, FreeGroup.lift_apply_of, hρc, h1, h2, hrel]
    group
  let φ : G →* (Module.End ℤ 𝕄)ˣ := PresentedGroup.toGroup hker
  let Φ := MonoidAlgebra.lift ℤ (Module.End ℤ 𝕄) G ((Units.coeHom _).comp φ)
  let ε := MonoidAlgebra.lift ℤ ℤ G 1
  let g : X → MonoidAlgebra ℤ G := fun y => MonoidAlgebra.of ℤ G (PresentedGroup.of y)
  let J := augIdeal ℤ G
  -- powers of the augmentation ideal raise the length
  have hφ : ∀ h : G, φ h ∈ raisingGroup a b n 1 := by
    intro h
    have hle : (⊤ : Subgroup G) ≤ (raisingGroup a b n 1).comap φ := by
      rw [← PresentedGroup.closure_range_of, Subgroup.closure_le]
      rintro _ ⟨y, rfl⟩
      rw [SetLike.mem_coe, Subgroup.mem_comap, PresentedGroup.toGroup.of]
      simp only [ρ]
      split_ifs
      exacts [hua, hp y]
    exact hle (Subgroup.mem_top h)
  have hraise : ∀ z, ∀ j, ∀ v ∈ wordFiltration a b n j,
      Φ z v - ε z • v ∈ wordFiltration a b n (j + 1) := by
    intro z
    induction z using MonoidAlgebra.induction_linear with
    | zero => intro j v _; simp
    | add y z hy hz =>
      intro j v hv
      rw [map_add, map_add, LinearMap.add_apply, add_smul, add_sub_add_comm]
      exact add_mem (hy j v hv) (hz j v hv)
    | single h r =>
      intro j v hv
      simp only [Φ, ε, lift_single, LinearMap.smul_apply, MonoidHom.one_apply, smul_eq_mul,
        mul_one, ← smul_sub]
      exact Submodule.smul_mem _ _ (hφ h j v hv).1
  have hpowJ : ∀ k, ∀ z ∈ J ^ k, ∀ j, ∀ v ∈ wordFiltration a b n j,
      Φ z v ∈ wordFiltration a b n (j + k) := by
    intro k
    induction k with
    | zero =>
      intro z _ j v hv
      simpa using add_mem (wordFiltration_antitone (Nat.le_succ j) (hraise z j v hv))
        (Submodule.smul_mem _ (ε z) hv)
    | succ k ih =>
      intro z hz
      rw [Submodule.pow_succ] at hz
      refine Submodule.mul_induction_on hz (fun u hu w hw j v hv => ?_) fun u w hu hw j v hv => ?_
      · have h := hraise w j v hv
        rw [show ε w = 0 from hw, zero_smul, sub_zero] at h
        rw [map_mul, Module.End.mul_apply, show j + (k + 1) = j + 1 + k by omega]
        exact ih u hu _ _ h
      · rw [map_add, LinearMap.add_apply]
        exact add_mem (hu j v hv) (hw j v hv)
  -- the products along words
  let ψ : List X → MonoidAlgebra ℤ G := fun w => (w.map fun y => g y - 1).prod
  have hψ : ∀ w, ψ w ∈ J ^ w.length := by
    intro w
    induction w with
    | nil => rw [List.length_nil, Submodule.pow_zero, Ideal.one_eq_top]; exact Submodule.mem_top
    | cons y w ih =>
      simp only [ψ, List.map_cons, List.prod_cons, List.length_cons]
      rw [add_comm, Ideal.IsTwoSided.pow_add, Submodule.pow_one]
      exact Ideal.mul_mem_mul (by simp [J, g]) ih
  have hΦψ : ∀ w, NoPair a b w → Φ (ψ w) (wordVec a b n []) = wordVec a b n w := by
    intro w
    induction w with
    | nil => intro _; simp [ψ]
    | cons y w ih =>
      intro hw
      simp only [ψ, List.map_cons, List.prod_cons, map_mul, Module.End.mul_apply]
      rw [ih hw.2]
      have e : ∀ v, Φ (g y - 1) v = (ρ y).val v - v := fun v => by
        simp [Φ, g, φ, PresentedGroup.toGroup.of hker]
      rw [e]
      simp only [ρ]
      split_ifs with hy
      · rw [huav, add_sub_cancel_left, hVmap w hw.2]
        cases w with
        | nil => rw [hy]; rfl
        | cons y' w' =>
          have : ¬y' = b := fun e => hw.1 ⟨hy, by simp [e]⟩
          simp [V, pairVec, this, hy]
      · rw [hpv, add_sub_cancel_left, wordMap_wordVec _ hw.2 fun h => ?_]
        exact eq_zero_of_mem_wordFiltration h (wordVec_mem (by simp))
  let Y : Submodule ℤ (MonoidAlgebra ℤ G) :=
    LinearMap.range (wordMap ψ : 𝕄 →ₗ[ℤ] MonoidAlgebra ℤ G) ⊔ (J ^ n).restrictScalars ℤ
  have hψY : ∀ w, NoPair a b w → ψ w ∈ Y := by
    intro w hw
    by_cases h : w.length < n
    · exact Submodule.mem_sup_left ⟨wordVec a b n w, wordMap_wordVec ψ hw fun h' => by omega⟩
    · exact Submodule.mem_sup_right (Ideal.pow_le_pow_right (not_lt.1 h) (hψ w))
  have hstable : ∀ z, (∀ w, NoPair a b w → z * ψ w ∈ Y) → ∀ y ∈ Y, z * y ∈ Y := by
    intro z hz y hy
    suffices Y ≤ Y.comap (LinearMap.mulLeft ℤ z) from this hy
    refine sup_le ?_ fun i hi => Submodule.mem_sup_right (Ideal.mul_mem_left _ z hi)
    rintro _ ⟨v, rfl⟩
    induction v using Finsupp.induction_linear with
    | zero => simp
    | add u v hu hv => rw [map_add]; exact add_mem hu hv
    | single w r =>
      rw [show Finsupp.single w r = r • wordVec a b n w.1 by
        rw [wordVec, dif_pos w.2, Finsupp.smul_single_one], map_smul,
        wordMap_wordVec ψ w.2.2 fun h => absurd w.2.1 (by omega)]
      exact Submodule.smul_mem _ r (hz _ w.2.2)
  let S : Subgroup G :=
    { carrier := {h | ∀ y ∈ Y, MonoidAlgebra.of ℤ G h * y ∈ Y ∧ MonoidAlgebra.of ℤ G h⁻¹ * y ∈ Y}
      one_mem' := fun y hy => by
        rw [inv_one, map_one, one_mul]; exact ⟨hy, hy⟩
      inv_mem' := fun {h} hh y hy => by rw [inv_inv]; exact (hh y hy).symm
      mul_mem' := fun {h h'} hh hh' y hy => by
        rw [mul_inv_rev, map_mul, map_mul, mul_assoc, mul_assoc]
        exact ⟨(hh _ (hh' y hy).1).1, (hh' _ (hh y hy).2).2⟩ }
  have hS : ∀ h : G, (∀ y ∈ Y, (MonoidAlgebra.of ℤ G h - 1) * y ∈ Y) → h ∈ S := by
    intro h hh y hy
    refine ⟨by simpa [sub_mul] using add_mem (hh y hy) hy, ?_⟩
    let z : MonoidAlgebra ℤ G := 1 - MonoidAlgebra.of ℤ G h
    have hone : MonoidAlgebra.of ℤ G h * MonoidAlgebra.of ℤ G h⁻¹ = 1 := by
      rw [← map_mul, mul_inv_cancel, map_one]
    have e : MonoidAlgebra.of ℤ G h⁻¹ * y =
        (∑ i ∈ Finset.range n, z ^ i * y) + z ^ n * (MonoidAlgebra.of ℤ G h⁻¹ * y) := by
      have h1 := geom_sum_mul_neg z n
      rw [show 1 - z = MonoidAlgebra.of ℤ G h by simp [z]] at h1
      rw [← Finset.sum_mul, ← sub_eq_iff_eq_add, ← one_sub_mul, ← h1, mul_assoc,
        ← mul_assoc (MonoidAlgebra.of ℤ G h), hone, one_mul]
    rw [e]
    refine add_mem (sum_mem fun i hi => ?_) (Submodule.mem_sup_right ?_)
    · clear hi
      induction i with
      | zero => simpa using hy
      | succ i ih =>
        rw [pow_succ', mul_assoc]
        simpa [z, sub_mul] using neg_mem (hh _ ih)
    · exact Ideal.mul_mem_right _ _
        (Ideal.pow_mem_pow (show z ∈ J from RingHom.mem_ker.2 (by simp [z])) n)
  have hSK : ∀ y, y ≠ a → PresentedGroup.of y ∈ S := fun y hy =>
    hS _ (hstable _ fun w hw => by
      have := hψY (y :: w) ⟨fun h => hy h.1, hw⟩
      simpa [ψ, g] using this)
  have hcS : PresentedGroup.mk {pairRelator a b c} c ∈ S := by
    have : ⁅K, K⁆ ≤ S.comap (PresentedGroup.mk {pairRelator a b c}) := by
      refine Subgroup.commutator_le.2 fun u hu v hv => ?_
      have hKS : K ≤ S.comap (PresentedGroup.mk {pairRelator a b c}) := by
        rw [Subgroup.closure_le]
        rintro _ ⟨y, hy, rfl⟩
        exact hSK y hy
      rw [commutatorElement_def]
      exact mul_mem (mul_mem (mul_mem (hKS hu) (hKS hv)) (inv_mem (hKS hu))) (inv_mem (hKS hv))
    exact this hc
  have hrelG : PresentedGroup.of (rels := {pairRelator a b c}) a * PresentedGroup.of b =
      PresentedGroup.mk {pairRelator a b c} c * PresentedGroup.of b * PresentedGroup.of a := by
    have h : PresentedGroup.of (rels := {pairRelator a b c}) a * PresentedGroup.of b *
        (PresentedGroup.of a)⁻¹ * (PresentedGroup.of b)⁻¹ *
          (PresentedGroup.mk {pairRelator a b c} c)⁻¹ = 1 := by
      refine Eq.trans ?_ (PresentedGroup.one_of_mem
        (rels := {pairRelator a b c}) (Set.mem_singleton _))
      conv_rhs => arg 2; rw [pairRelator]
      simp only [map_mul, map_inv, PresentedGroup.of]
    rw [mul_inv_eq_one] at h
    simp only [PresentedGroup.of, ← h, inv_mul_cancel_right]
  have haY : ∀ w, NoPair a b w → (g a - 1) * ψ w ∈ Y := by
    intro w
    induction w with
    | nil => intro _; simpa [ψ] using hψY [a] ⟨by simp, trivial⟩
    | cons y w ih =>
      intro hw
      by_cases hy : y = b
      · subst hy
        have hwY := hψY w hw.2
        have haw : g a * ψ w ∈ Y := by simpa [sub_mul] using add_mem (ih hw.2) hwY
        have e : (g a - 1) * ψ (y :: w) =
            MonoidAlgebra.of ℤ G (PresentedGroup.mk {pairRelator a y c} c) *
              (g y * (g a * ψ w)) - g a * ψ w - g y * ψ w + ψ w := by
          have h1 : g a * g y =
              MonoidAlgebra.of ℤ G (PresentedGroup.mk {pairRelator a y c} c) * (g y * g a) := by
            simp only [g, ← map_mul, hrelG, mul_assoc]
          rw [show ψ (y :: w) = (g y - 1) * ψ w by simp [ψ], ← mul_assoc,
            show (g a - 1) * (g y - 1) = g a * g y - g a - g y + 1 by
              simp only [sub_mul, mul_sub, one_mul, mul_one]
              abel, h1]
          simp only [add_mul, sub_mul, one_mul, mul_assoc]
        rw [e]
        exact add_mem (sub_mem (sub_mem (hcS _ ((hSK y hab.symm) _ haw).1).1 haw)
          ((hSK y hab.symm) _ hwY).1) hwY
      · have := hψY (a :: y :: w) ⟨fun h => hy (by simpa using h.2), hw⟩
        simpa [ψ] using this
  have hY : ∀ z, z ∈ Y := by
    intro z
    induction z using MonoidAlgebra.induction_linear with
    | zero => exact zero_mem _
    | add y z hy hz => exact add_mem hy hz
    | single h r =>
      have hh : h ∈ S := by
        have hle : (⊤ : Subgroup G) ≤ S := by
          rw [← PresentedGroup.closure_range_of, Subgroup.closure_le]
          rintro _ ⟨y, rfl⟩
          by_cases hy : y = a
          · subst hy; exact hS _ (hstable _ haY)
          · exact hSK y hy
        exact hle (Subgroup.mem_top h)
      have h1 := Submodule.smul_mem Y r (hh 1 (hψY [] trivial)).1
      simpa using h1
  obtain ⟨_, ⟨v, rfl⟩, i, hi, rfl⟩ := Submodule.mem_sup.1 (hY x)
  have hΦ : ∀ z ∈ J ^ n, Φ z (wordVec a b n []) = 0 := fun z hz =>
    eq_zero_of_mem_wordFiltration (by omega) (hpowJ n z hz 0 _ (mem_wordFiltration_zero _))
  have hv : ∀ v : 𝕄, Φ (wordMap ψ v) (wordVec a b n []) = v := by
    intro v
    induction v using Finsupp.induction_linear with
    | zero => simp
    | add u v hu hv => rw [map_add, map_add, LinearMap.add_apply, hu, hv]
    | single w r =>
      have hw : Finsupp.single w r = r • wordVec a b n w.1 := by
        rw [wordVec, dif_pos w.2, Finsupp.smul_single_one]
      rw [hw, map_smul, map_zsmul, LinearMap.smul_apply,
        wordMap_wordVec ψ w.2.2 fun h => absurd w.2.1 (by omega), hΦψ _ w.2.2]
  have h0 := hΦ _ hx
  rw [map_zsmul, LinearMap.smul_apply, map_add, LinearMap.add_apply, hv, hΦ i hi, add_zero,
    smul_eq_zero] at h0
  rw [h0.resolve_left hm, map_zero, zero_add]
  exact hi

/-- Torsion-free augmentation quotients pass to retracts and isomorphic groups. -/
theorem mem_augIdeal_pow_of_zsmul_mem_of_leftInverse {G H : Type*} [Group G] [Group H]
    (s : H →* G) (r : G →* H) (hrs : ∀ h, r (s h) = h) {n : ℕ}
    (htf : ∀ (m : ℤ) (x : MonoidAlgebra ℤ G),
      m ≠ 0 → m • x ∈ augIdeal ℤ G ^ n → x ∈ augIdeal ℤ G ^ n)
    (m : ℤ) (x : MonoidAlgebra ℤ H) (hm : m ≠ 0) (hx : m • x ∈ augIdeal ℤ H ^ n) :
    x ∈ augIdeal ℤ H ^ n := by
  have h1 := mapDomain_mem_pow ℤ s n hx
  rw [map_zsmul] at h1
  have h2 := mapDomain_mem_pow ℤ r n (htf m _ hm h1)
  have e : (mapDomainAlgHom ℤ ℤ r).comp (mapDomainAlgHom ℤ ℤ s) = AlgHom.id ℤ _ :=
    MonoidAlgebra.algHom_ext (fun h => by simp [hrs]) (Subsingleton.elim _ _)
  rwa [← AlgHom.comp_apply, e, AlgHom.id_apply] at h2

/-- The augmentation quotients of a closed orientable surface group are torsion-free. -/
theorem mem_augIdeal_pow_of_zsmul_mem_surface (g n : ℕ) (m : ℤ)
    (x : MonoidAlgebra ℤ (PresentedGroup {Surface.surfaceRelator (g + 1)})) (hm : m ≠ 0)
    (hx : m • x ∈ augIdeal ℤ (PresentedGroup {Surface.surfaceRelator (g + 1)}) ^ n) :
    x ∈ augIdeal ℤ (PresentedGroup {Surface.surfaceRelator (g + 1)}) ^ n := by
  set d : FreeGroup (Fin (g + 1) ⊕ Fin (g + 1)) :=
    (List.ofFn fun i : Fin g =>
      (FreeGroup.of (Sum.inl i.succ) : FreeGroup (Fin (g + 1) ⊕ Fin (g + 1))) *
        FreeGroup.of (Sum.inr i.succ) * (FreeGroup.of (Sum.inl i.succ))⁻¹ *
        (FreeGroup.of (Sum.inr i.succ))⁻¹).prod with hd
  have hrel : Surface.surfaceRelator (g + 1) = pairRelator (Sum.inl 0) (Sum.inr 0) d⁻¹ := by
    rw [Surface.surfaceRelator_succ, pairRelator, inv_inv]
  suffices hd' : d ∈ _ by
    have key := mem_augIdeal_pow_of_zsmul_mem_of_relation (a := Sum.inl (0 : Fin (g + 1)))
      (b := Sum.inr 0) Sum.inl_ne_inr (inv_mem hd')
    rw [← hrel] at key
    exact key n m x hm hx
  refine list_prod_mem fun e he => ?_
  obtain ⟨i, rfl⟩ := List.mem_ofFn.1 he
  rw [← commutatorElement_def]
  exact Subgroup.commutator_mem_commutator
    (Subgroup.subset_closure ⟨_, by simp [Fin.succ_ne_zero], rfl⟩)
    (Subgroup.subset_closure ⟨_, by simp, rfl⟩)

/-- The augmentation quotients of a free group of finite rank are torsion-free. -/
theorem mem_augIdeal_pow_of_zsmul_mem_free (k n : ℕ) (m : ℤ)
    (x : MonoidAlgebra ℤ (FreeGroup (Fin k))) (hm : m ≠ 0)
    (hx : m • x ∈ augIdeal ℤ (FreeGroup (Fin k)) ^ n) :
    x ∈ augIdeal ℤ (FreeGroup (Fin k)) ^ n := by
  -- the free group is a retract of the surface group of genus `k + 1`
  let f : Fin (k + 1) ⊕ Fin (k + 1) → FreeGroup (Fin k) :=
    Sum.elim (Fin.cons 1 fun i => FreeGroup.of i) fun _ => 1
  have hr : ∀ e ∈ ({Surface.surfaceRelator (k + 1)} : Set _), FreeGroup.lift f e = 1 := by
    rintro e rfl
    simp [Surface.surfaceRelator, map_list_prod, List.map_ofFn, Function.comp_def, f]
  refine mem_augIdeal_pow_of_zsmul_mem_of_leftInverse
    (FreeGroup.lift fun i => PresentedGroup.of (Sum.inl i.succ)) (PresentedGroup.toGroup hr)
    (DFunLike.congr_fun (FreeGroup.ext_hom ((PresentedGroup.toGroup hr).comp (FreeGroup.lift _))
      (MonoidHom.id _) fun i => by simp [f])) (mem_augIdeal_pow_of_zsmul_mem_surface k n) m x hm hx

end TwistedAlexanderB.Detection
