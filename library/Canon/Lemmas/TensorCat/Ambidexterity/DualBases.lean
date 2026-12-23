/-
Dual bases of multiplicity spaces for a trivalent-ambidextrous pair.
-/
import Canon.Lemmas.FurtherTheory.RelativeModular.TrivalentVertex
import Mathlib.LinearAlgebra.PerfectPairing.Basic
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Dual bases of multiplicity spaces

Let `(A, d)` be a trivalent-ambidextrous pair over a field in which morphisms between
non-isomorphic objects of `A` vanish, let `d` be non-zero on `A`, and let the identity of `P` be a
sum of morphisms through objects of `A`. For `U` in `A` the form `(y, x) ↦ d(U)⟨y ≫ x⟩` pairs
`U ⟶ P` with `P ⟶ U` perfectly, and dual bases resolve the identity of `P`.

* `FurtherTheory.IsTrivalentAmbidextrous.isPerfPair_pairing`: the pairing is perfect.
* `FurtherTheory.IsTrivalentAmbidextrous.exists_dualBases`: dual bases, with their expansions.
* `FurtherTheory.IsTrivalentAmbidextrous.value_comp_eq_sum`: the value of `a ≫ b : U ⟶ P ⟶ U` over
  dual bases.
* `FurtherTheory.IsTrivalentAmbidextrous.sum_dualBases`: the resolution of the identity of `P`.
-/

open CategoryTheory MonoidalCategory

universe w v u

namespace FurtherTheory

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [MonoidalCategory C]
  [RightRigidCategory C] [PivotalCategoryB C] [Preadditive C] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C]

namespace IsTrivalentAmbidextrous

variable {A : ObjectProperty C} {d : C → k} (h : IsTrivalentAmbidextrous k A d)

/-- The value of a scalar endomorphism. -/
theorem value_smul_id {V : C} (hV : A V) (a : k) : h.value hV (a • 𝟙 V) = d V * a :=
  congrArg (d V * ·) ((h.isSimple V hV).endScalar_eq rfl)

include h in
/-- Every endomorphism of an object of `A` is a scalar. -/
theorem exists_smul_id {V : C} (hV : A V) (f : V ⟶ V) : ∃ a : k, f = a • 𝟙 V :=
  ((h.isSimple V hV).2 f).imp fun _ => Eq.symm

/-- The pairing `(y, x) ↦ d(U)⟨y ≫ x⟩` of `U ⟶ P` with `P ⟶ U`. -/
noncomputable def pairing {U : C} (hU : A U) (P : C) : (U ⟶ P) →ₗ[k] (P ⟶ U) →ₗ[k] k :=
  (Linear.comp U P U).compr₂ (h.value hU)

/-- The pairing is `d(U)` times the scalar of the composite. -/
theorem pairing_apply {U P : C} (hU : A U) (y : U ⟶ P) (x : P ⟶ U) :
    h.pairing hU P y x = h.value hU (y ≫ x) :=
  rfl

section Schur

variable (hz : ∀ U V, A U → A V → IsEmpty (U ≅ V) → ∀ f : U ⟶ V, f = 0)

include h hz in
/-- A non-zero morphism between objects of `A` is an isomorphism. -/
theorem isIso_of_ne_zero {U V : C} (hU : A U) (hV : A V) (f : U ⟶ V) (hf : f ≠ 0) : IsIso f := by
  by_cases he : Nonempty (U ≅ V)
  · obtain ⟨e⟩ := he
    obtain ⟨a, ha⟩ := h.exists_smul_id hU (f ≫ e.inv)
    have hfa : f = a • e.hom := by
      have := congrArg (· ≫ e.hom) ha
      simpa using this
    have ha0 : a ≠ 0 := fun h0 => hf (by rw [hfa, h0, zero_smul])
    refine ⟨a⁻¹ • e.inv, ?_, ?_⟩ <;>
      simp [hfa, Linear.smul_comp, Linear.comp_smul, smul_smul, mul_inv_cancel₀ ha0,
        inv_mul_cancel₀ ha0]
  · exact absurd (hz U V hU hV (not_nonempty_iff.mp he) f) hf

include h hz in
/-- The morphisms between two objects of `A` form a finite-dimensional space. -/
theorem finiteDimensional_hom {U V : C} (hU : A U) (hV : A V) :
    FiniteDimensional k (U ⟶ V) := by
  by_cases he : Nonempty (U ≅ V)
  · obtain ⟨e⟩ := he
    refine FiniteDimensional.of_surjective (LinearMap.toSpanSingleton k (U ⟶ V) e.hom) fun f => ?_
    obtain ⟨a, ha⟩ := h.exists_smul_id hU (f ≫ e.inv)
    refine ⟨a, ?_⟩
    have := congrArg (· ≫ e.hom) ha
    simpa using this.symm
  · refine FiniteDimensional.of_surjective (0 : k →ₗ[k] (U ⟶ V)) fun f => ⟨0, ?_⟩
    rw [hz U V hU hV (not_nonempty_iff.mp he) f, map_zero]

variable (hd : ∀ U, A U → d U ≠ 0) {P : C} {ι : Type*} [Fintype ι] {T : ι → C}
  (hT : ∀ t, A (T t)) (i : ∀ t, T t ⟶ P) (p : ∀ t, P ⟶ T t)
  (hs : ∑ t, p t ≫ i t = 𝟙 P)

include hz hd hT hs in
/-- The pairing is perfect for an object split through `A`. -/
theorem isPerfPair_pairing {U : C} (hU : A U) : (h.pairing hU P).IsPerfPair := by
  have hfin : FiniteDimensional k (U ⟶ P) := by
    have := fun t => h.finiteDimensional_hom hz hU (hT t)
    refine FiniteDimensional.of_injective
      (LinearMap.pi fun t => Linear.rightComp k U (p t)) fun g g' hg => ?_
    have hg' : ∀ t, g ≫ p t = g' ≫ p t := fun t => congrFun hg t
    rw [← Category.comp_id g, ← Category.comp_id g', ← hs]
    simp only [Preadditive.comp_sum]
    exact Finset.sum_congr rfl fun t _ => by rw [← Category.assoc, hg', Category.assoc]
  refine LinearMap.IsPerfPair.of_injective ?_ ?_
  · refine (injective_iff_map_eq_zero _).2 fun y hy => ?_
    by_contra hy0
    obtain ⟨t, ht⟩ : ∃ t, y ≫ p t ≠ 0 := by
      by_contra hc
      simp only [not_exists, not_not] at hc
      apply hy0
      rw [← Category.comp_id y, ← hs, Preadditive.comp_sum]
      simp [reassoc_of% hc]
    have := h.isIso_of_ne_zero hz hU (hT t) _ ht
    have h1 := LinearMap.congr_fun hy (p t ≫ inv (y ≫ p t))
    rw [pairing_apply, ← Category.assoc, IsIso.hom_inv_id, ← one_smul k (𝟙 U), value_smul_id,
      LinearMap.zero_apply, mul_one] at h1
    exact hd U hU h1
  · refine (injective_iff_map_eq_zero _).2 fun x hx => ?_
    by_contra hx0
    obtain ⟨t, ht⟩ : ∃ t, i t ≫ x ≠ 0 := by
      by_contra hc
      simp only [not_exists, not_not] at hc
      apply hx0
      rw [← Category.id_comp x, ← hs, Preadditive.sum_comp]
      simp [hc]
    have := h.isIso_of_ne_zero hz (hT t) hU _ ht
    have h1 := LinearMap.congr_fun hx (inv (i t ≫ x) ≫ i t)
    rw [LinearMap.flip_apply, pairing_apply, Category.assoc, IsIso.inv_hom_id,
      ← one_smul k (𝟙 U), value_smul_id, LinearMap.zero_apply, mul_one] at h1
    exact hd U hU h1

end Schur

/-- Dual bases of `U ⟶ P` and `P ⟶ U` for the pairing `d(U)⟨y ≫ x⟩`, with the two expansions. -/
structure DualBases {U : C} (hU : A U) (P : C) where
  /-- The number of basis vectors. -/
  card : ℕ
  /-- The basis of `U ⟶ P`. -/
  into : Fin card → (U ⟶ P)
  /-- The basis of `P ⟶ U`. -/
  out : Fin card → (P ⟶ U)
  /-- The bases are dual. -/
  value_comp : ∀ r s, h.value hU (into r ≫ out s) = if r = s then 1 else 0
  /-- The expansion of a morphism into `P`. -/
  expand_into : ∀ g : U ⟶ P, g = ∑ r, h.value hU (g ≫ out r) • into r
  /-- The expansion of a morphism out of `P`. -/
  expand_out : ∀ f : P ⟶ U, f = ∑ r, h.value hU (into r ≫ f) • out r

/-- A perfect pairing has dual bases. -/
theorem exists_dualBases {U : C} (hU : A U) {P : C} [FiniteDimensional k (U ⟶ P)]
    (hp : (h.pairing hU P).IsPerfPair) : Nonempty (h.DualBases hU P) := by
  let b := Module.finBasis k (U ⟶ P)
  let e : (P ⟶ U) ≃ₗ[k] Module.Dual k (U ⟶ P) :=
    LinearEquiv.ofBijective _ hp.bijective_right
  let c := b.dualBasis.map e.symm
  have hc : ∀ r s, h.value hU (b r ≫ c s) = if r = s then 1 else 0 := by
    intro r s
    have h1 : e (c s) (b r) = h.value hU (b r ≫ c s) := rfl
    rw [← h1, Module.Basis.map_apply, e.apply_symm_apply, Module.Basis.dualBasis_apply_self]
  refine ⟨⟨_, b, c, hc, fun g => ?_, fun f => ?_⟩⟩
  · conv_lhs => rw [← b.sum_repr g]
    refine Finset.sum_congr rfl fun r _ => ?_
    congr 1
    have h1 := congrArg (fun g => h.value hU (g ≫ c r)) (b.sum_repr g)
    simp only [Preadditive.sum_comp, Linear.smul_comp, map_sum, map_smul, hc, smul_eq_mul,
      mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true] at h1
    exact h1
  · conv_lhs => rw [← c.sum_repr f]
    refine Finset.sum_congr rfl fun r _ => ?_
    congr 1
    have h1 := congrArg (fun f => h.value hU (b r ≫ f)) (c.sum_repr f)
    simp only [Preadditive.comp_sum, Linear.comp_smul, map_sum, map_smul, hc, smul_eq_mul,
      mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true] at h1
    exact h1

variable {h}

/-- The value of a composite through `P` as a sum over dual bases. -/
theorem value_comp_eq_sum {U P : C} {hU : A U} (D : h.DualBases hU P) (a : U ⟶ P) (b : P ⟶ U) :
    h.value hU (a ≫ b) =
      ∑ r, h.value hU (a ≫ D.out r) * h.value hU (D.into r ≫ b) := by
  conv_lhs => rw [D.expand_into a]
  simp [Preadditive.sum_comp, Linear.smul_comp]

/-- Dual bases have as many vectors as the dimension of the space of morphisms. -/
theorem DualBases.card_eq_finrank {U P : C} {hU : A U} (D : h.DualBases hU P) :
    D.card = Module.finrank k (U ⟶ P) := by
  have hli : LinearIndependent k D.into := by
    rw [Fintype.linearIndependent_iff]
    intro g hg r
    have h1 := congrArg (fun y => h.value hU (y ≫ D.out r)) hg
    simpa [Preadditive.sum_comp, Linear.smul_comp, D.value_comp] using h1
  have hsp : ⊤ ≤ Submodule.span k (Set.range D.into) := by
    intro g _
    rw [D.expand_into g]
    exact Submodule.sum_mem _ fun r _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self r))
  rw [Module.finrank_eq_card_basis (Module.Basis.mk hli hsp), Fintype.card_fin]

/-- Dual bases over pairwise non-isomorphic objects `S j` of `A` resolve the identity of an
object split through objects isomorphic to some `S j`. -/
theorem sum_dualBases {P : C} (hz : ∀ U V, A U → A V → IsEmpty (U ≅ V) → ∀ f : U ⟶ V, f = 0)
    {κ : Type*} [Fintype κ] {S : κ → C} (hS : ∀ j, A (S j))
    (hne : Pairwise fun j j' => IsEmpty (S j ≅ S j')) {ι : Type*} [Fintype ι] {T : ι → C}
    (i : ∀ t, T t ⟶ P) (p : ∀ t, P ⟶ T t) (hs : ∑ t, p t ≫ i t = 𝟙 P)
    (hcov : ∀ t, ∃ j, Nonempty (T t ≅ S j)) (D : ∀ j, h.DualBases (hS j) P) :
    ∑ j, d (S j) • ∑ r, (D j).out r ≫ (D j).into r = 𝟙 P := by
  classical
  have key : ∀ j (g : S j ⟶ P),
      g ≫ (∑ j', d (S j') • ∑ r, (D j').out r ≫ (D j').into r) = g := by
    intro j g
    rw [Preadditive.comp_sum, Finset.sum_eq_single j]
    · rw [Linear.comp_smul, Preadditive.comp_sum, Finset.smul_sum]
      conv_rhs => rw [(D j).expand_into g]
      refine Finset.sum_congr rfl fun r _ => ?_
      obtain ⟨a, ha⟩ := h.exists_smul_id (hS j) (g ≫ (D j).out r)
      rw [← Category.assoc, ha, h.value_smul_id, Linear.smul_comp, Category.id_comp, smul_smul]
    · intro j' _ hj'
      rw [Linear.comp_smul, Preadditive.comp_sum, Finset.sum_eq_zero fun r _ => ?_, smul_zero]
      rw [← Category.assoc, hz _ _ (hS j) (hS j') (hne (Ne.symm hj')) (g ≫ (D j').out r),
        Limits.zero_comp]
    · simp
  have hi : ∀ t, i t ≫ (∑ j', d (S j') • ∑ r, (D j').out r ≫ (D j').into r) = i t := by
    intro t
    obtain ⟨j, ⟨e⟩⟩ := hcov t
    rw [← cancel_epi e.inv, ← Category.assoc]
    exact key j _
  calc _ = (∑ t, p t ≫ i t) ≫ (∑ j', d (S j') • ∑ r, (D j').out r ≫ (D j').into r) := by
        rw [hs, Category.id_comp]
    _ = ∑ t, p t ≫ i t := by
        rw [Preadditive.sum_comp]
        exact Finset.sum_congr rfl fun t _ => by rw [Category.assoc, hi]
    _ = 𝟙 P := hs

end IsTrivalentAmbidextrous

end FurtherTheory
