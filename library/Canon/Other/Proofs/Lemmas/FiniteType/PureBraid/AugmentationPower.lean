import Canon.Other.Proofs.FiniteType.BraidInvariant
import Mathlib.GroupTheory.Nilpotent
import Mathlib.Tactic.NoncommRing

/-!
# Powers of the augmentation ideal of a group algebra
-/

namespace Canon

open MonoidAlgebra
open scoped commutatorElement

variable {R : Type*} [CommRing R] {G : Type*} [Group G]

/-- The element `g - 1` of the group algebra. -/
noncomputable def groupDelta (g : G) : MonoidAlgebra R G := single g 1 - 1

theorem single_one_eq_delta_add_one (g : G) :
    (single g 1 : MonoidAlgebra R G) = groupDelta g + 1 :=
  (sub_add_cancel _ _).symm

@[simp]
theorem groupDelta_one : groupDelta (1 : G) = (0 : MonoidAlgebra R G) := by
  simp [groupDelta, MonoidAlgebra.one_def]

theorem groupDelta_mul (g h : G) :
    (groupDelta (g * h) : MonoidAlgebra R G) = single g 1 * groupDelta h + groupDelta g := by
  simp [groupDelta, mul_sub, MonoidAlgebra.single_mul_single]

theorem groupDelta_inv (g : G) :
    (groupDelta g⁻¹ : MonoidAlgebra R G) = -(single g⁻¹ 1 * groupDelta g) := by
  simp [groupDelta, mul_sub, MonoidAlgebra.single_mul_single, MonoidAlgebra.one_def]

theorem mem_augmentationIdeal_iff {x : MonoidAlgebra R G} :
    x ∈ augmentationIdeal R G ↔ MonoidAlgebra.lift R R G 1 x = 0 :=
  LinearMap.mem_ker

theorem groupDelta_mem (g : G) : groupDelta g ∈ augmentationIdeal R G := by
  simp [mem_augmentationIdeal_iff, groupDelta]

theorem augmentationIdeal_eq_span :
    augmentationIdeal R G = Submodule.span R (Set.range groupDelta) := by
  refine le_antisymm (fun x hx => ?_) (Submodule.span_le.mpr ?_)
  · have key : ∀ y : MonoidAlgebra R G, y - MonoidAlgebra.lift R R G 1 y • (1 : MonoidAlgebra R G) ∈
        Submodule.span R (Set.range groupDelta) := by
      intro y
      induction y using MonoidAlgebra.induction_linear with
      | zero => simp
      | add a b ha hb =>
        rw [map_add, add_smul, add_sub_add_comm]
        exact Submodule.add_mem _ ha hb
      | single g r =>
        have : (single g r : MonoidAlgebra R G) - r • 1 = r • groupDelta g := by
          simp [groupDelta, smul_sub, MonoidAlgebra.smul_single]
        simp only [lift_single, MonoidHom.one_apply, smul_eq_mul, mul_one]
        exact this ▸ Submodule.smul_mem _ _ (Submodule.subset_span ⟨g, rfl⟩)
    simpa [mem_augmentationIdeal_iff.mp hx] using key x
  · rintro _ ⟨g, rfl⟩
    exact groupDelta_mem g

theorem mul_augmentationIdeal_mem (x : MonoidAlgebra R G) {y : MonoidAlgebra R G}
    (hy : y ∈ augmentationIdeal R G) :
    x * y ∈ augmentationIdeal R G ∧ y * x ∈ augmentationIdeal R G := by
  simp [mem_augmentationIdeal_iff, map_mul, mem_augmentationIdeal_iff.mp hy]

variable (R G) in
theorem top_mul_augmentationPower (n : ℕ) :
    ⊤ * augmentationPower R G n ≤ augmentationPower R G n := by
  induction n with
  | zero => exact le_top
  | succ n ih => rw [augmentationPower, ← mul_assoc]; gcongr

theorem mul_mem_augmentationPower_of_mem {n : ℕ} (x : MonoidAlgebra R G) {y : MonoidAlgebra R G}
    (hy : y ∈ augmentationPower R G n) : x * y ∈ augmentationPower R G n :=
  top_mul_augmentationPower R G n (Submodule.mul_mem_mul trivial hy)

theorem mem_augmentationPower_mul {n : ℕ} {y : MonoidAlgebra R G}
    (hy : y ∈ augmentationPower R G n) (x : MonoidAlgebra R G) :
    y * x ∈ augmentationPower R G n := by
  induction n generalizing y with
  | zero => trivial
  | succ n ih =>
    rw [augmentationPower] at hy ⊢
    refine Submodule.mul_induction_on hy (fun a ha b hb => ?_) fun a b ha hb => ?_
    · rw [mul_assoc]
      exact Submodule.mul_mem_mul ha (mul_augmentationIdeal_mem x hb).2
    · rw [add_mul]; exact Submodule.add_mem _ ha hb

theorem augmentationPower_mul_mem {i j : ℕ} {x y : MonoidAlgebra R G}
    (hx : x ∈ augmentationPower R G i) (hy : y ∈ augmentationPower R G j) :
    x * y ∈ augmentationPower R G (i + j) := by
  induction j generalizing y with
  | zero => exact mem_augmentationPower_mul hx y
  | succ j ih =>
    rw [augmentationPower] at hy
    refine Submodule.mul_induction_on hy (fun a ha b hb => ?_) fun a b ha hb => ?_
    · rw [← mul_assoc]; exact Submodule.mul_mem_mul (ih ha) hb
    · rw [mul_add]; exact Submodule.add_mem _ ha hb

theorem augmentationPower_one : augmentationPower R G 1 = augmentationIdeal R G := by
  refine le_antisymm (Submodule.mul_le.mpr fun x _ y hy => (mul_augmentationIdeal_mem x hy).1)
    fun x hx => ?_
  have := Submodule.mul_mem_mul (M := (⊤ : Submodule R (MonoidAlgebra R G)))
    (show (1 : MonoidAlgebra R G) ∈ ⊤ from trivial) hx
  rwa [one_mul] at this

theorem groupDelta_mem_one (g : G) : groupDelta g ∈ augmentationPower R G 1 :=
  augmentationPower_one (R := R) (G := G) ▸ groupDelta_mem g

theorem augmentationPower_succ_le (n : ℕ) :
    augmentationPower R G (n + 1) ≤ augmentationPower R G n :=
  Submodule.mul_le.mpr fun _ hx y _ => mem_augmentationPower_mul hx y

theorem augmentationPower_antitone : Antitone (augmentationPower R G) :=
  antitone_nat_of_succ_le augmentationPower_succ_le

instance : SetLike.GradedMonoid (augmentationPower R G) where
  one_mem := trivial
  mul_mem _ _ _ _ := augmentationPower_mul_mem

/-- The action of a group element on the graded pieces is trivial. -/
theorem single_mul_sub_mem {n : ℕ} (g : G) {x : MonoidAlgebra R G}
    (hx : x ∈ augmentationPower R G n) : single g 1 * x - x ∈ augmentationPower R G (n + 1) := by
  rw [single_one_eq_delta_add_one, add_mul, one_mul, add_sub_cancel_right, Nat.add_comm]
  exact augmentationPower_mul_mem (groupDelta_mem_one g) hx

theorem mul_single_sub_mem {n : ℕ} (g : G) {x : MonoidAlgebra R G}
    (hx : x ∈ augmentationPower R G n) : x * single g 1 - x ∈ augmentationPower R G (n + 1) := by
  rw [single_one_eq_delta_add_one, mul_add, mul_one, add_sub_cancel_right]
  exact augmentationPower_mul_mem hx (groupDelta_mem_one g)

theorem groupDelta_conj_sub_mem (p g : G) :
    (groupDelta (p * g * p⁻¹) : MonoidAlgebra R G) - groupDelta g ∈
      augmentationPower R G 2 := by
  have e : (groupDelta (p * g * p⁻¹) : MonoidAlgebra R G) - groupDelta g =
      (single p 1 * groupDelta g - groupDelta g) * single p⁻¹ 1 +
        (groupDelta g * single p⁻¹ 1 - groupDelta g) := by
    simp [groupDelta, sub_mul, mul_sub, MonoidAlgebra.single_mul_single, MonoidAlgebra.one_def]
  rw [e]
  exact Submodule.add_mem _
    (mem_augmentationPower_mul (single_mul_sub_mem p (groupDelta_mem_one g)) _)
    (mul_single_sub_mem _ (groupDelta_mem_one g))

theorem groupDelta_mul_sub_mem (g h : G) :
    (groupDelta (g * h) : MonoidAlgebra R G) - (groupDelta g + groupDelta h) ∈
      augmentationPower R G 2 := by
  have e : (groupDelta (g * h) : MonoidAlgebra R G) - (groupDelta g + groupDelta h) =
      single g 1 * groupDelta h - groupDelta h := by
    rw [groupDelta_mul]; abel
  rw [e]
  exact single_mul_sub_mem g (groupDelta_mem_one h)

/-- An element of the lower central series is congruent to `1` modulo a power of the augmentation
ideal. -/
theorem groupDelta_mem_of_mem_lowerCentralSeries {R G : Type*} [CommRing R] [Group G] :
    ∀ (k : ℕ) {g : G}, g ∈ (⊤ : Subgroup G).lowerCentralSeries k →
      groupDelta g ∈ augmentationPower R G (k + 1) := by
  intro k
  induction k with
  | zero => exact fun {g} _ => groupDelta_mem_one g
  | succ k ih =>
    let S : Subgroup G :=
      { carrier := {g | groupDelta g ∈ augmentationPower R G (k + 2)}
        one_mem' := by
          show (groupDelta (1 : G) : MonoidAlgebra R G) ∈ augmentationPower R G (k + 2)
          simp
        mul_mem' := fun {a b} ha hb => by
          show (groupDelta (a * b) : MonoidAlgebra R G) ∈ augmentationPower R G (k + 2)
          rw [groupDelta_mul]
          exact add_mem (mul_mem_augmentationPower_of_mem _ hb) ha
        inv_mem' := fun {a} ha => by
          show (groupDelta a⁻¹ : MonoidAlgebra R G) ∈ augmentationPower R G (k + 2)
          rw [groupDelta_inv]
          exact neg_mem (mul_mem_augmentationPower_of_mem _ ha) }
    intro g hg
    rw [Subgroup.lowerCentralSeries_succ] at hg
    refine (Subgroup.commutator_le.2 (fun a ha b _ => ?_) :
      ⁅(⊤ : Subgroup G).lowerCentralSeries k, ⊤⁆ ≤ S) hg
    show (groupDelta ⁅a, b⁆ : MonoidAlgebra R G) ∈ augmentationPower R G (k + 2)
    have e : (groupDelta ⁅a, b⁆ : MonoidAlgebra R G) =
        (groupDelta a * groupDelta b - groupDelta b * groupDelta a) *
          MonoidAlgebra.single (a⁻¹ * b⁻¹) 1 := by
      simp [groupDelta, commutatorElement_def, mul_sub, sub_mul, MonoidAlgebra.single_mul_single,
        MonoidAlgebra.one_def, mul_assoc]
      abel
    rw [e]
    refine mem_augmentationPower_mul (sub_mem (augmentationPower_mul_mem (ih ha)
      (groupDelta_mem_one b)) ?_) _
    rw [show k + 1 + 1 = 1 + (k + 1) by omega]
    exact augmentationPower_mul_mem (groupDelta_mem_one b) (ih ha)

/-- If `s` generates `G`, the augmentation ideal is spanned by the translates of the `t - 1`. -/
theorem augmentationIdeal_le_span_of_closure {s : Set G} (hs : Subgroup.closure s = ⊤) :
    augmentationIdeal R G ≤
      Submodule.span R {x | ∃ g, ∃ t ∈ s, x = single g 1 * groupDelta t} := by
  set S := Submodule.span R {x : MonoidAlgebra R G | ∃ g, ∃ t ∈ s, x = single g 1 * groupDelta t}
  have hl : ∀ (a : G) x, x ∈ S → single a 1 * x ∈ S := by
    intro a x hx
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨g, t, ht, rfl⟩ := hx
      exact Submodule.subset_span ⟨a * g, t, ht,
        by simp [← mul_assoc, MonoidAlgebra.single_mul_single]⟩
    | zero => simp
    | add x y _ _ hx hy => rw [mul_add]; exact Submodule.add_mem _ hx hy
    | smul r x _ hx => rw [Algebra.mul_smul_comm]; exact Submodule.smul_mem _ _ hx
  rw [augmentationIdeal_eq_span, Submodule.span_le]
  rintro _ ⟨g, rfl⟩
  induction (hs ▸ Subgroup.mem_top g : g ∈ Subgroup.closure s) using Subgroup.closure_induction with
  | mem t ht => exact Submodule.subset_span ⟨1, t, ht, by simp [← MonoidAlgebra.one_def]⟩
  | one => simp
  | mul a b _ _ ha hb => rw [SetLike.mem_coe, groupDelta_mul]; exact S.add_mem (hl a _ hb) ha
  | inv a _ ha => rw [SetLike.mem_coe, groupDelta_inv]; exact S.neg_mem (hl _ _ ha)

variable {H : Type*} [Group H]

theorem mapDomain_groupDelta (f : G →* H) (g : G) :
    MonoidAlgebra.mapDomainAlgHom R R f (groupDelta g) = groupDelta (f g) := by
  rw [groupDelta, map_sub, map_one]; simp [groupDelta]

theorem mapDomain_mem_augmentationPower (f : G →* H) {n : ℕ} {x : MonoidAlgebra R G}
    (hx : x ∈ augmentationPower R G n) :
    MonoidAlgebra.mapDomainAlgHom R R f x ∈ augmentationPower R H n := by
  induction n generalizing x with
  | zero => trivial
  | succ n ih =>
    rw [augmentationPower] at hx ⊢
    refine Submodule.mul_induction_on hx (fun a ha b hb => ?_) fun a b ha hb => ?_
    · rw [map_mul]
      refine Submodule.mul_mem_mul (ih ha) ?_
      rw [augmentationIdeal_eq_span] at hb
      induction hb using Submodule.span_induction with
      | mem b hb => obtain ⟨g, rfl⟩ := hb; rw [mapDomain_groupDelta]; exact groupDelta_mem _
      | zero => simp
      | add x y _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
      | smul r x _ hx => rw [map_smul]; exact Submodule.smul_mem _ _ hx
    · rw [map_add]; exact Submodule.add_mem _ ha hb

variable {V : Type*} [AddCommGroup V] [Module R V]

omit [Group G] in
@[simp]
theorem groupAlgebraExtend_single (f : G → V) (g : G) (r : R) :
    groupAlgebraExtend f (single g r) = r • f g := by
  simp [groupAlgebraExtend, Module.Basis.constr_apply, MonoidAlgebra.basis]

theorem groupAlgebraExtend_hom {A : Type*} [Ring A] [Algebra R A] (f : G →* A)
    (x : MonoidAlgebra R G) :
    groupAlgebraExtend (⇑f) x = MonoidAlgebra.lift R A G f x := by
  induction x using MonoidAlgebra.induction_linear with
  | zero => simp
  | add a b ha hb => simp [ha, hb]
  | single g r => simp

theorem mapRingHom_mem_augmentationPower {S : Type*} [CommRing S] (f : R →+* S) {n : ℕ}
    {x : MonoidAlgebra R G} (hx : x ∈ augmentationPower R G n) :
    MonoidAlgebra.mapRingHom G f x ∈ augmentationPower S G n := by
  induction n generalizing x with
  | zero => trivial
  | succ n ih =>
    rw [augmentationPower] at hx ⊢
    refine Submodule.mul_induction_on hx (fun a ha b hb => ?_) fun a b ha hb => ?_
    · rw [map_mul]
      refine Submodule.mul_mem_mul (ih ha) ?_
      have key : ∀ y : MonoidAlgebra R G,
          MonoidAlgebra.lift S S G 1 (MonoidAlgebra.mapRingHom G f y) =
            f (MonoidAlgebra.lift R R G 1 y) := fun y => by
        induction y using MonoidAlgebra.induction_linear with
        | zero => simp
        | add u v hu hv => simp only [map_add, hu, hv]
        | single g r => simp
      rw [mem_augmentationIdeal_iff] at hb ⊢
      rw [key, hb, map_zero]
    · rw [map_add]
      exact Submodule.add_mem _ ha hb

/-- An invariant that vanishes on a power of the rational augmentation ideal vanishes on that of
the integral one. -/
theorem isVassilievMap_int_of_rat {n : ℕ} {v : G → ℚ}
    (h : IsVassilievMap n (groupAlgebraExtend (R := ℚ) v)) :
    IsVassilievMap n (groupAlgebraExtend (R := ℤ) v) := fun x hx => by
  have key : ∀ y : MonoidAlgebra ℤ G, groupAlgebraExtend (R := ℤ) v y =
      groupAlgebraExtend (R := ℚ) v (MonoidAlgebra.mapRingHom G (Int.castRingHom ℚ) y) :=
    fun y => by
    induction y using MonoidAlgebra.induction_linear with
    | zero => simp
    | add a b ha hb => simp only [map_add, ha, hb]
    | single g r => simp [zsmul_eq_mul]
  rw [key]
  exact h _ (mapRingHom_mem_augmentationPower _ hx)

end Canon
