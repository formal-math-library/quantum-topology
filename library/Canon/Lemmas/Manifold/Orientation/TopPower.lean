/-
Orientations of a manifold are the homotopy classes of trivialisations of the top exterior power
of its tangent bundle.
-/
import Canon.Manifold.OrientedManifold
import Canon.Lemmas.Manifold.Orientation.Basic
import Canon.Lemmas.Manifold.Orientation.OfForm
import Mathlib.LinearAlgebra.ExteriorPower.Basis
import Mathlib.Topology.PartitionOfUnity

/-!
# Orientations as homotopy classes of trivialisations

An orientation of a real vector bundle `η` of rank `n` is often defined as a homotopy class of
trivialisations `∧ⁿ(η) ≅ ε` of its top exterior power, a line bundle, by the trivial line bundle.
For the tangent bundle of a manifold this file proves that these homotopy classes are the
orientations in the sense of `Manifold.Orientation`, which are orientations of all tangent spaces
that are locally constant in charts.  The manifold may have boundary or corners, and its dimension
may be zero, where both notions are a sign at every point.

## Main definitions

* `Manifold.TopPowerTrivialization I M`: the trivialisations of `∧ⁿ(TM)`, `n` the dimension.
* `Manifold.TopPowerTrivialization.Homotopic`: homotopy of trivialisations.
* `Manifold.TopPowerTrivialization.HomotopyClass I M`: the homotopy classes.
* `Manifold.TopPowerTrivialization.orientation`: the orientation of a trivialisation `γ`, for which
  a basis `b` of a tangent space is positive when `γ (b₁ ∧ … ∧ bₙ)` is positive.
* `Manifold.OrientedManifold.ofHomotopyClass`: the oriented manifold of a homotopy class.

## Main results

* `Manifold.TopPowerTrivialization.exists_orientation_eq`: every orientation of a paracompact
  manifold is the one of a trivialisation.
* `Manifold.TopPowerTrivialization.orientation_eq_iff`: two trivialisations define the same
  orientation exactly when they are homotopic.
* `Manifold.OrientedManifold.existsUnique_homotopyClass`: an oriented manifold is the same as a
  smooth manifold with a homotopy class of trivialisations of `∧ⁿ(TM)`;
  `Manifold.OrientedManifold.exists_surjective_orientation` writes this out.
-/

open scoped Manifold Topology ContDiff
open Module

noncomputable section

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  (M : Type*) [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]

/-- A trivialisation `γ : ∧ⁿ(TM) ≅ M × ℝ` of the top exterior power of the tangent bundle of a
manifold `M` of dimension `n`: for every point `x` a linear isomorphism of `∧ⁿ(TₓM)` with `ℝ`,
depending continuously on `x`, so that for vector fields `X₁, …, Xₙ` which are continuous at a
point the function `γ(X₁ ∧ … ∧ Xₙ)` is continuous there. -/
structure TopPowerTrivialization where
  /-- The isomorphism of the top exterior power of each tangent space with the real line. -/
  toFun : ∀ x : M, ⋀[ℝ]^(finrank ℝ E) (TangentSpace I x) ≃ₗ[ℝ] ℝ
  /-- The isomorphisms depend continuously on the point. -/
  continuousAt : ∀ (X : Fin (finrank ℝ E) → ∀ x : M, TangentSpace I x) (x₀ : M),
    (∀ i, ContinuousAt (fun x => (⟨x, X i x⟩ : TangentBundle I M)) x₀) →
      ContinuousAt (fun x => toFun x (exteriorPower.ιMulti ℝ _ fun i => X i x)) x₀

variable {I M}

namespace TopPowerTrivialization

/-- Two trivialisations of the top exterior power of the tangent bundle are homotopic: they are
the ends of a family of trivialisations, indexed by the unit interval, which is continuous in both
variables. -/
def Homotopic (γ γ' : TopPowerTrivialization I M) : Prop :=
  ∃ Γ : unitInterval → TopPowerTrivialization I M, Γ 0 = γ ∧ Γ 1 = γ' ∧
    ∀ (X : Fin (finrank ℝ E) → ∀ x : M, TangentSpace I x) (x₀ : M) (t₀ : unitInterval),
      (∀ i, ContinuousAt (fun x => (⟨x, X i x⟩ : TangentBundle I M)) x₀) →
        ContinuousAt (fun p : unitInterval × M =>
          (Γ p.1).toFun p.2 (exteriorPower.ιMulti ℝ _ fun i => X i p.2)) (t₀, x₀)

/-- Two trivialisations agree when they agree on all products of tangent vectors. -/
theorem ext_ιMulti {γ γ' : TopPowerTrivialization I M}
    (h : ∀ x (v : Fin (finrank ℝ E) → TangentSpace I x),
      γ.toFun x (exteriorPower.ιMulti ℝ _ v) = γ'.toFun x (exteriorPower.ιMulti ℝ _ v)) :
    γ = γ' := by
  obtain ⟨f, hf⟩ := γ
  obtain ⟨f', hf'⟩ := γ'
  have : f = f' := by
    funext x
    refine LinearEquiv.toLinearMap_injective (exteriorPower.linearMap_ext ?_)
    ext v
    exact h x v
  subst this
  rfl

end TopPowerTrivialization

/-- The coordinates, in the preferred chart at `x₀`, of a vector field which is continuous at a
point of the domain of this chart. -/
theorem continuousAt_tangentCoordChange_apply {X : ∀ x : M, TangentSpace I x} {x₀ x₁ : M}
    (hx₁ : x₁ ∈ (chartAt H x₀).source)
    (hX : ContinuousAt (fun x => (⟨x, X x⟩ : TangentBundle I M)) x₁) :
    ContinuousAt (fun x => tangentCoordChange I x x₀ x (X x)) x₁ := by
  let e := trivializationAt E (TangentSpace I) x₀
  have he : (⟨x₁, X x₁⟩ : TangentBundle I M) ∈ e.source := by
    rw [e.mem_source]
    exact hx₁
  have h := (e.continuousAt he).comp_of_eq (f := fun x => (⟨x, X x⟩ : TangentBundle I M)) hX rfl
  exact continuous_snd.continuousAt.comp h

/-- The vector field with constant coordinates in the preferred chart at `x₀` is continuous at
`x₀`. -/
theorem continuousAt_tangentCoordChange_const (x₀ : M) (v : E) :
    ContinuousAt (fun x => (⟨x, tangentCoordChange I x₀ x x v⟩ : TangentBundle I M)) x₀ := by
  rw [FiberBundle.continuousAt_totalSpace E]
  refine ⟨continuousAt_id, ?_⟩
  refine (continuousAt_const (y := v)).congr ?_
  filter_upwards [extChartAt_source_mem_nhds (I := I) x₀] with x hx
  have hx0 : x ∈ (extChartAt I x₀).source ∩ (extChartAt I x).source ∩ (extChartAt I x₀).source :=
    ⟨⟨hx, mem_extChartAt_source x⟩, hx⟩
  exact ((tangentCoordChange_comp hx0).trans (tangentCoordChange_self hx)).symm

/-- A form of top degree of the model vector space, read through the preferred chart at `x₀`, is
continuous on vector fields which are continuous at a point of the domain of this chart. -/
theorem continuousAt_topForm_apply [FiniteDimensional ℝ E] {x₀ x₁ : M}
    (hx₁ : x₁ ∈ (chartAt H x₀).source) {X : Fin (finrank ℝ E) → ∀ x : M, TangentSpace I x}
    (hX : ∀ i, ContinuousAt (fun x => (⟨x, X i x⟩ : TangentBundle I M)) x₁)
    (D : E [⋀^Fin (finrank ℝ E)]→ₗ[ℝ] ℝ) :
    ContinuousAt (fun x => D fun i => tangentCoordChange I x x₀ x (X i x)) x₁ := by
  classical
  have h : (fun x => D fun i => tangentCoordChange I x x₀ x (X i x)) = fun x =>
      D (finBasis ℝ E) * (finBasis ℝ E).det fun i => tangentCoordChange I x x₀ x (X i x) := by
    funext x
    conv_lhs => rw [D.eq_smul_basis_det (finBasis ℝ E)]
    rfl
  rw [h]
  refine continuousAt_const.mul ((finBasis ℝ E).continuous_det.continuousAt.comp ?_)
  exact continuousAt_pi.2 fun i => continuousAt_tangentCoordChange_apply hx₁ (hX i)

namespace TopPowerTrivialization

omit [IsManifold I 1 M] in
/-- The form of top degree of a linear isomorphism of the top exterior power with the real line
is not zero. -/
theorem compAlternatingMap_ne_zero {x : M}
    (f : ⋀[ℝ]^(finrank ℝ E) (TangentSpace I x) ≃ₗ[ℝ] ℝ) :
    (f : ⋀[ℝ]^(finrank ℝ E) (TangentSpace I x) →ₗ[ℝ] ℝ).compAlternatingMap
      (exteriorPower.ιMulti ℝ (finrank ℝ E)) ≠ 0 := by
  intro h0
  have h1 : (f : ⋀[ℝ]^(finrank ℝ E) (TangentSpace I x) →ₗ[ℝ] ℝ) = 0 :=
    exteriorPower.linearMap_ext (by rw [h0, LinearMap.zero_compAlternatingMap])
  have h2 := LinearMap.congr_fun h1 (f.symm 1)
  simp at h2

variable [FiniteDimensional ℝ E]

/-- The orientation defined by a trivialisation `γ` of the top exterior power of the tangent
bundle: a basis `b` of a tangent space is positive exactly when `γ (b₁ ∧ … ∧ bₙ)` is. -/
def orientation (γ : TopPowerTrivialization I M) : Orientation I M where
  toFun x := rayOfNeZero ℝ _ (compAlternatingMap_ne_zero (γ.toFun x))
  locally_const := eventually_map_tangentCoordChange_rayOfNeZero _ _ fun x₀ v =>
    γ.continuousAt (fun i x => tangentCoordChange I x₀ x x (v i)) x₀ fun i =>
      continuousAt_tangentCoordChange_const x₀ (v i)

/-- A basis of a tangent space is positive for the orientation of a trivialisation `γ` of the top
exterior power exactly when `γ` is positive on the product of the basis. -/
theorem basis_orientation_eq_iff (γ : TopPowerTrivialization I M) (x : M)
    (b : Basis (Fin (finrank ℝ E)) ℝ (TangentSpace I x)) :
    b.orientation = γ.orientation.toFun x ↔ 0 < γ.toFun x (exteriorPower.ιMulti ℝ _ b) :=
  b.orientation_eq_rayOfNeZero_iff _ _

omit [IsManifold I 1 M] in
/-- A nonzero form of top degree is a linear isomorphism of the top exterior power with the real
line. -/
theorem bijective_alternatingMapLinearEquiv {x : M}
    {α : TangentSpace I x [⋀^Fin (finrank ℝ E)]→ₗ[ℝ] ℝ} (hα : α ≠ 0) :
    Function.Bijective (exteriorPower.alternatingMapLinearEquiv α) := by
  have hfin : FiniteDimensional ℝ (TangentSpace I x) := inferInstanceAs (FiniteDimensional ℝ E)
  have hrank : finrank ℝ (⋀[ℝ]^(finrank ℝ E) (TangentSpace I x)) = finrank ℝ ℝ := by
    rw [exteriorPower.finrank_eq, finrank_self]
    exact Nat.choose_self _
  have hsurj : Function.Surjective (exteriorPower.alternatingMapLinearEquiv α) :=
    LinearMap.surjective (by simpa using hα)
  exact ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank hrank).2 hsurj, hsurj⟩

/-- The trivialisation of the top exterior power of the tangent bundle which a continuous form of
top degree without zeros defines. -/
def ofForm (α : ∀ x : M, TangentSpace I x [⋀^Fin (finrank ℝ E)]→ₗ[ℝ] ℝ) (h0 : ∀ x, α x ≠ 0)
    (hα : ∀ (X : Fin (finrank ℝ E) → ∀ x : M, TangentSpace I x) (x₀ : M),
      (∀ i, ContinuousAt (fun x => (⟨x, X i x⟩ : TangentBundle I M)) x₀) →
        ContinuousAt (fun x => α x fun i => X i x) x₀) : TopPowerTrivialization I M where
  toFun x := LinearEquiv.ofBijective _ (bijective_alternatingMapLinearEquiv (h0 x))
  continuousAt X x₀ hX := by simpa using hα X x₀ hX

/-- The value of the trivialisation of a form of top degree on a product of tangent vectors. -/
@[simp]
theorem ofForm_toFun_ιMulti (α : ∀ x : M, TangentSpace I x [⋀^Fin (finrank ℝ E)]→ₗ[ℝ] ℝ)
    (h0 : ∀ x, α x ≠ 0) (hα) (x : M) (v : Fin (finrank ℝ E) → TangentSpace I x) :
    (ofForm α h0 hα).toFun x (exteriorPower.ιMulti ℝ _ v) = α x v :=
  exteriorPower.alternatingMapLinearEquiv_apply_ιMulti _ _

/-- Homotopic trivialisations of the top exterior power define the same orientation: along the
homotopy the value on the product of a basis of a tangent space is continuous and never zero. -/
theorem Homotopic.orientation_eq {γ γ' : TopPowerTrivialization I M} (h : γ.Homotopic γ') :
    γ.orientation = γ'.orientation := by
  obtain ⟨Γ, rfl, rfl, hΓ⟩ := h
  refine Orientation.ext fun x => ?_
  let b : Basis (Fin (finrank ℝ E)) ℝ (TangentSpace I x) := finBasis ℝ E
  have hX : ∀ i, (fun y => tangentCoordChange I x y y (b i)) x = b i := fun i =>
    tangentCoordChange_self (mem_extChartAt_source x)
  have hcont : Continuous fun t : unitInterval => (Γ t).toFun x (exteriorPower.ιMulti ℝ _ b) := by
    refine continuous_iff_continuousAt.2 fun t₀ => ?_
    have h1 := hΓ (fun i y => tangentCoordChange I x y y (b i)) x t₀ fun i =>
      continuousAt_tangentCoordChange_const (E := E) x (b i : E)
    have h2 := h1.comp_of_eq (f := fun t : unitInterval => (t, x))
      (continuous_id.prodMk continuous_const).continuousAt rfl
    simpa only [Function.comp_def, hX] using h2
  have hne : ∀ t, (Γ t).toFun x (exteriorPower.ιMulti ℝ _ b) ≠ 0 := fun t =>
    AlternatingMap.apply_basis_ne_zero b _ (compAlternatingMap_ne_zero ((Γ t).toFun x))
  refine (AlternatingMap.rayOfNeZero_eq_iff_mul_pos b _ _ _ _).2 ?_
  change 0 < (Γ 0).toFun x (exteriorPower.ιMulti ℝ _ b) *
    (Γ 1).toFun x (exteriorPower.ιMulti ℝ _ b)
  by_contra hneg
  rcases (hne 0).lt_or_gt with h0 | h0 <;> rcases (hne 1).lt_or_gt with h1 | h1
  · exact hneg (mul_pos_of_neg_of_neg h0 h1)
  · obtain ⟨t, ht⟩ := mem_range_of_exists_le_of_exists_ge hcont ⟨0, h0.le⟩ ⟨1, h1.le⟩
    exact hne t ht
  · obtain ⟨t, ht⟩ := mem_range_of_exists_le_of_exists_ge hcont ⟨1, h1.le⟩ ⟨0, h0.le⟩
    exact hne t ht
  · exact hneg (mul_pos h0 h1)

/-- Two trivialisations of the top exterior power of the tangent bundle define the same
orientation exactly when they are homotopic. -/
theorem orientation_eq_iff {γ γ' : TopPowerTrivialization I M} :
    γ.orientation = γ'.orientation ↔ γ.Homotopic γ' := by
  refine ⟨fun h => ?_, Homotopic.orientation_eq⟩
  let α : unitInterval → ∀ x : M, TangentSpace I x [⋀^Fin (finrank ℝ E)]→ₗ[ℝ] ℝ := fun t x =>
    (1 - (t : ℝ)) • (γ.toFun x : _ →ₗ[ℝ] ℝ).compAlternatingMap (exteriorPower.ιMulti ℝ _) +
      (t : ℝ) • (γ'.toFun x : _ →ₗ[ℝ] ℝ).compAlternatingMap (exteriorPower.ιMulti ℝ _)
  have hα : ∀ t x v, α t x v = (1 - (t : ℝ)) * γ.toFun x (exteriorPower.ιMulti ℝ _ v) +
      (t : ℝ) * γ'.toFun x (exteriorPower.ιMulti ℝ _ v) := fun t x v => rfl
  have h0 : ∀ t x, α t x ≠ 0 := by
    intro t x hz
    let b : Basis (Fin (finrank ℝ E)) ℝ (TangentSpace I x) := finBasis ℝ E
    have h1 : 0 < γ.toFun x (exteriorPower.ιMulti ℝ _ b) *
        γ'.toFun x (exteriorPower.ιMulti ℝ _ b) :=
      (AlternatingMap.rayOfNeZero_eq_iff_mul_pos b _ _ _ _).1
        (congrArg (fun o : Orientation I M => o.toFun x) h)
    have h2 := hα t x b
    rw [hz, AlternatingMap.zero_apply] at h2
    have ht0 : (0 : ℝ) ≤ t := t.2.1
    have ht1 : (0 : ℝ) ≤ 1 - t := sub_nonneg.2 t.2.2
    rcases pos_and_pos_or_neg_and_neg_of_mul_pos h1 with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · rcases ht0.eq_or_lt with h3 | h3
      · rw [← h3] at h2
        simp at h2
        exact ha.ne h2
      · exact absurd h2 (add_pos_of_nonneg_of_pos (mul_nonneg ht1 ha.le) (mul_pos h3 hb)).ne
    · rcases ht0.eq_or_lt with h3 | h3
      · rw [← h3] at h2
        simp at h2
        exact ha.ne h2.symm
      · exact absurd h2 (add_neg_of_nonpos_of_neg (mul_nonpos_of_nonneg_of_nonpos ht1 ha.le)
          (mul_neg_of_pos_of_neg h3 hb)).ne'
  have hjoint : ∀ (X : Fin (finrank ℝ E) → ∀ x : M, TangentSpace I x) (x₀ : M)
      (t₀ : unitInterval),
      (∀ i, ContinuousAt (fun x => (⟨x, X i x⟩ : TangentBundle I M)) x₀) →
        ContinuousAt (fun p : unitInterval × M => α p.1 p.2 fun i => X i p.2) (t₀, x₀) := by
    intro X x₀ t₀ hX
    have h1 : ContinuousAt (fun p : unitInterval × M => (p.1 : ℝ)) (t₀, x₀) :=
      (continuous_subtype_val.comp continuous_fst).continuousAt
    exact ((continuousAt_const.sub h1).mul ((γ.continuousAt X x₀ hX).comp_of_eq
      continuous_snd.continuousAt rfl)).add (h1.mul ((γ'.continuousAt X x₀ hX).comp_of_eq
      continuous_snd.continuousAt rfl))
  refine ⟨fun t => ofForm (α t) (h0 t) fun X x₀ hX => ?_, ?_, ?_, fun X x₀ t₀ hX => ?_⟩
  · exact (hjoint X x₀ t hX).comp_of_eq (f := fun x => (t, x))
      (continuous_const.prodMk continuous_id).continuousAt rfl
  · refine ext_ιMulti fun x v => ?_
    rw [ofForm_toFun_ιMulti, hα]
    simp
  · refine ext_ιMulti fun x v => ?_
    rw [ofForm_toFun_ιMulti, hα]
    simp
  · simpa using hjoint X x₀ t₀ hX

/-- Every orientation of a paracompact manifold is the one of a trivialisation of the top exterior
power of the tangent bundle: positive forms in charts are added up by a partition of unity. -/
theorem exists_orientation_eq [T2Space M] [ParacompactSpace M] (o : Orientation I M) :
    ∃ γ : TopPowerTrivialization I M, γ.orientation = o := by
  let D : ∀ i : M, TangentSpace I i [⋀^Fin (finrank ℝ E)]→ₗ[ℝ] ℝ := fun i => (o.toFun i).someVector
  have hD0 : ∀ i, D i ≠ 0 := fun i => (o.toFun i).someVector_ne_zero
  have hD : ∀ i, rayOfNeZero ℝ (D i) (hD0 i) = o.toFun i := fun i => (o.toFun i).someVector_ray
  let η : M → ∀ x : M, TangentSpace I x [⋀^Fin (finrank ℝ E)]→ₗ[ℝ] ℝ := fun i x =>
    (D i).compLinearMap (tangentCoordChange I x i x : E →ₗ[ℝ] E)
  let V : M → Set M := fun i => {x | x ∈ (chartAt H i).source ∧
    ∃ A : TangentSpace I x ≃ₗ[ℝ] TangentSpace I i, (∀ v, A v = tangentCoordChange I x i x v) ∧
      _root_.Orientation.map (Fin (finrank ℝ E)) A (o.toFun x) = o.toFun i}
  have hV : ∀ i, i ∈ interior (V i) := fun i =>
    mem_interior_iff_mem_nhds.2 (Filter.inter_mem (chart_source_mem_nhds H i) (o.locally_const i))
  have hpos : ∀ i, ∀ x ∈ V i, ∀ b : Basis (Fin (finrank ℝ E)) ℝ (TangentSpace I x),
      0 < D x b * η i x b := by
    rintro i x ⟨-, A, hA, hAo⟩ b
    rw [← hD x, ← hD i, _root_.Orientation.map_rayOfNeZero_eq_iff A b] at hAo
    simp only [hA] at hAo
    exact hAo
  obtain ⟨ρ, hρ⟩ := PartitionOfUnity.exists_isSubordinate isClosed_univ
    (fun i => interior (V i)) (fun i => isOpen_interior)
    (fun x _ => Set.mem_iUnion.2 ⟨x, hV x⟩)
  let α : ∀ x : M, TangentSpace I x [⋀^Fin (finrank ℝ E)]→ₗ[ℝ] ℝ := fun x => ∑ᶠ i, ρ i x • η i x
  have hsum : ∀ (J : Finset M) (x : M), Function.support (fun i => ρ i x) ⊆ J →
      α x = ∑ i ∈ J, ρ i x • η i x := fun J x hJ =>
    finsum_eq_sum_of_support_subset _ ((Function.support_smul_subset_left _ _).trans hJ)
  have happly : ∀ (J : Finset M) (x : M) (v : Fin (finrank ℝ E) → TangentSpace I x),
      (∑ i ∈ J, ρ i x • η i x) v = ∑ i ∈ J, ρ i x * η i x v := fun J x v =>
    map_sum (⟨⟨fun f => f v, rfl⟩, fun _ _ => rfl⟩ :
      (TangentSpace I x [⋀^Fin (finrank ℝ E)]→ₗ[ℝ] ℝ) →+ ℝ) (fun i => ρ i x • η i x) J
  have hα : ∀ (x : M) (b : Basis (Fin (finrank ℝ E)) ℝ (TangentSpace I x)), 0 < D x b * α x b := by
    intro x b
    have hmem : ∀ i, ρ i x ≠ 0 → x ∈ V i := fun i hi =>
      interior_subset (hρ i (subset_closure hi))
    obtain ⟨i, hi⟩ := ρ.exists_pos (Set.mem_univ x)
    have h1 : D x b * α x b = ∑ i ∈ ρ.finsupport x, ρ i x * (D x b * η i x b) := by
      rw [hsum _ x (ρ.coe_finsupport x).ge, happly, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => mul_left_comm _ _ _
    rw [h1]
    refine Finset.sum_pos' (fun i hi => mul_nonneg (ρ.nonneg i x) (hpos i x
      (hmem i ((ρ.mem_finsupport x).1 hi)) b).le) ⟨i, (ρ.mem_finsupport x).2 hi.ne', ?_⟩
    exact mul_pos hi (hpos i x (hmem i hi.ne') b)
  refine ⟨ofForm α (fun x hx => ?_) fun X x₁ hX => ?_, Orientation.ext fun x => ?_⟩
  · have h := hα x (finBasis ℝ E)
    rw [hx] at h
    simp at h
  · obtain ⟨J, n, hn, hnU, hnJ⟩ :=
      ρ.exists_finset_nhds_support_subset hρ (fun i => isOpen_interior) x₁
    have hx₁ : ∀ i ∈ J, x₁ ∈ (chartAt H i).source := fun i hi =>
      (interior_subset (Set.mem_iInter₂.1 (hnU (mem_of_mem_nhds hn)) i hi)).1
    have h1 : ContinuousAt (fun x => ∑ i ∈ J, ρ i x * η i x fun j => X j x) x₁ :=
      tendsto_finsetSum _ fun i hi => ((ρ i).continuous.continuousAt).mul
        (continuousAt_topForm_apply (hx₁ i hi) hX (D i))
    refine h1.congr ?_
    filter_upwards [hn] with x hx
    rw [hsum J x (hnJ x hx), happly]
  · rw [← hD x]
    refine (AlternatingMap.rayOfNeZero_eq_iff_mul_pos (finBasis ℝ E) _ _ _ _).2 ?_
    have h := hα x (finBasis ℝ E)
    rw [mul_comm, ← ofForm_toFun_ιMulti α _ _ x] at h
    exact h

variable (I M) in
/-- The homotopy classes of trivialisations `∧ⁿ(TM) ≅ M × ℝ` of the top exterior power of the
tangent bundle of a manifold `M` of dimension `n`. -/
def HomotopyClass : Type _ :=
  Quotient (α := TopPowerTrivialization I M) ⟨Homotopic, fun _ => orientation_eq_iff.1 rfl,
    fun h => orientation_eq_iff.1 (Homotopic.orientation_eq h).symm,
    fun h h' => orientation_eq_iff.1
      ((Homotopic.orientation_eq h).trans (Homotopic.orientation_eq h'))⟩

/-- The orientation defined by a homotopy class of trivialisations of the top exterior power: a
basis `b` of a tangent space is positive when `γ (b₁ ∧ … ∧ bₙ)` is positive for the trivialisations
`γ` of the class. -/
def HomotopyClass.orientation (c : HomotopyClass I M) : Orientation I M :=
  Quotient.lift TopPowerTrivialization.orientation (fun _ _ h => Homotopic.orientation_eq h) c

end TopPowerTrivialization

/-- The oriented manifold given by a smooth manifold `X` of dimension `n` with a homotopy class of
trivialisations of `∧ⁿ(TX)`. -/
def OrientedManifold.ofHomotopyClass [FiniteDimensional ℝ E] {X : Type*} [TopologicalSpace X]
    [T2Space X] [SecondCountableTopology X] [ChartedSpace H X] [IsManifold I ∞ X]
    (c : TopPowerTrivialization.HomotopyClass I X) : OrientedManifold I :=
  ⟨X, c.orientation⟩

/-- **An oriented manifold is a smooth manifold with a homotopy class of trivialisations of the top
exterior power of its tangent bundle.**  Every oriented manifold `M` is the one of exactly one such
class on its underlying manifold, and by `Manifold.OrientedManifold.ofHomotopyClass` every class on
a smooth manifold gives an oriented manifold. -/
theorem OrientedManifold.existsUnique_homotopyClass [FiniteDimensional ℝ E]
    (M : OrientedManifold I) :
    ∃! c : TopPowerTrivialization.HomotopyClass I M.carrier, ofHomotopyClass c = M := by
  obtain ⟨X, o⟩ := M
  have := Manifold.locallyCompact_of_finiteDimensional (M := X) I
  obtain ⟨γ, rfl⟩ := TopPowerTrivialization.exists_orientation_eq o
  refine ⟨Quotient.mk _ γ, rfl, fun c hc => ?_⟩
  obtain ⟨γ', rfl⟩ := Quotient.exists_rep c
  injection hc with _ _ _ h
  exact Quotient.sound (TopPowerTrivialization.orientation_eq_iff.1 h)

/-- **The orientations are the homotopy classes of trivialisations of `∧ⁿ(TM)`**, with everything
written out.  On the smooth manifold beneath an oriented manifold `M` of dimension `n`, every field
`γ` of linear isomorphisms `∧ⁿ(TₓM) ≅ ℝ` which is continuous, that is, continuous on `X₁ ∧ … ∧ Xₙ`
for continuous vector fields `Xᵢ`, defines an orientation `Φ γ`, for which a basis `b` of a tangent
space is positive exactly when `γ (b₁ ∧ … ∧ bₙ)` is.  Every orientation arises so, and two fields
define the same one exactly when they are homotopic through such fields. -/
theorem OrientedManifold.exists_surjective_orientation [FiniteDimensional ℝ E]
    (M : OrientedManifold I) :
    ∃ Φ : {γ : ∀ x : M.carrier, ⋀[ℝ]^(finrank ℝ E) (TangentSpace I x) ≃ₗ[ℝ] ℝ //
        ∀ (X : Fin (finrank ℝ E) → ∀ x : M.carrier, TangentSpace I x) (x₀ : M.carrier),
          (∀ i, ContinuousAt (fun x => (⟨x, X i x⟩ : TangentBundle I M.carrier)) x₀) →
            ContinuousAt (fun x => γ x (exteriorPower.ιMulti ℝ _ fun i => X i x)) x₀} →
        Orientation I M.carrier,
      Function.Surjective Φ ∧
      (∀ γ (x : M.carrier) (b : Basis (Fin (finrank ℝ E)) ℝ (TangentSpace I x)),
        b.orientation = (Φ γ).toFun x ↔ 0 < γ.1 x (exteriorPower.ιMulti ℝ _ b)) ∧
      ∀ γ γ', Φ γ = Φ γ' ↔
        ∃ Γ : unitInterval → ∀ x : M.carrier, ⋀[ℝ]^(finrank ℝ E) (TangentSpace I x) ≃ₗ[ℝ] ℝ,
          Γ 0 = γ.1 ∧ Γ 1 = γ'.1 ∧
          ∀ (X : Fin (finrank ℝ E) → ∀ x : M.carrier, TangentSpace I x) (x₀ : M.carrier)
            (t₀ : unitInterval),
            (∀ i, ContinuousAt (fun x => (⟨x, X i x⟩ : TangentBundle I M.carrier)) x₀) →
              ContinuousAt (fun p : unitInterval × M.carrier =>
                Γ p.1 p.2 (exteriorPower.ιMulti ℝ _ fun i => X i p.2)) (t₀, x₀) := by
  have := Manifold.locallyCompact_of_finiteDimensional (M := M.carrier) I
  refine ⟨fun γ => (⟨γ.1, γ.2⟩ : TopPowerTrivialization I M.carrier).orientation, fun o => ?_,
    fun γ => TopPowerTrivialization.basis_orientation_eq_iff ⟨γ.1, γ.2⟩, fun γ γ' => ?_⟩
  · obtain ⟨γ, rfl⟩ := TopPowerTrivialization.exists_orientation_eq o
    exact ⟨⟨γ.toFun, γ.continuousAt⟩, rfl⟩
  · rw [TopPowerTrivialization.orientation_eq_iff]
    constructor
    · rintro ⟨Γ, h0, h1, hΓ⟩
      exact ⟨fun t => (Γ t).toFun, congrArg TopPowerTrivialization.toFun h0,
        congrArg TopPowerTrivialization.toFun h1, hΓ⟩
    · rintro ⟨Γ, h0, h1, hΓ⟩
      refine ⟨fun t => ⟨Γ t, fun X x₀ hX => (hΓ X x₀ t hX).comp_of_eq (f := fun x => (t, x))
        (continuous_const.prodMk continuous_id).continuousAt rfl⟩, ?_, ?_, hΓ⟩
      · simp only [h0]
      · simp only [h1]

end Manifold
