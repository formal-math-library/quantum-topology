/-
Planar points of subsets: circles and the union of two pieces.
-/
import Canon.Lemmas.Surface.ClosedTypes.Boundary
import Canon.Lemmas.Surface.Curve
import Canon.Lemmas.Surface.IntersectionValues
import Canon.Lemmas.Surface.PlanarSubset.Basic
import Canon.Lemmas.Surface.TypeUnion
import Canon.Lemmas.TopManifold.FlatChart
import Mathlib.Analysis.Complex.Circle
import Mathlib.Geometry.Manifold.Instances.Sphere

/-!
# Planar points of subsets

* `Surface.isPlanarAt_complex`, `Surface.isPlanarAt_circle_prod_circle`: the complex plane and
  the torus are planar everywhere.
* `Surface.IsPlanarAt.not_subset_range`: a neighbourhood of a planar point lies on no circle.
* `Surface.IsOfType.not_isPlanarAt_of_union`, `Surface.IsOfType.nonempty_diff_range`: where two
  surfaces meet in a circle of planar points of their union, it is a boundary circle of both.
-/

open Topology Set Metric Function

namespace Surface

variable {X : Type*} [TopologicalSpace X]

/-- The complex plane is planar everywhere. -/
theorem isPlanarAt_complex (z : ℂ) : IsPlanarAt z :=
  (isPlanarAt_homeomorph_iff Complex.orthonormalBasisOneI.repr.toHomeomorph).1
    (isPlanarAt_euclideanSpace _)

/-- The torus is planar everywhere. -/
theorem isPlanarAt_circle_prod_circle (y : Circle × Circle) : IsPlanarAt y :=
  ⟨((chartAt (EuclideanSpace ℝ (Fin 1)) y.1).prod (chartAt (EuclideanSpace ℝ (Fin 1)) y.2)).trans
    (TopManifold.euclideanAppend 1 1).toOpenPartialHomeomorph, by simp⟩

/-- A neighbourhood of a planar point is not contained in an embedded circle: it contains two
disjoint circles. -/
theorem IsPlanarAt.not_subset_range {x : X} (hx : IsPlanarAt x) {U : Set X} (hU : U ∈ 𝓝 x)
    {γ : Circle → X} (hγ : IsEmbedding γ) : ¬ U ⊆ range γ := by
  intro hsub
  obtain ⟨e, he⟩ := hx
  let L : ℂ ≃ₜ EuclideanSpace ℝ (Fin 2) := Complex.orthonormalBasisOneI.repr.toHomeomorph
  let k : ℂ → X := fun z => e.symm (L z + e x)
  have hc : ContinuousOn k {z | L z + e x ∈ e.target} :=
    e.continuousOn_symm.comp (by fun_prop) fun _ hz => hz
  have hopen : IsOpen {z : ℂ | L z + e x ∈ e.target} := e.open_target.preimage (by fun_prop)
  have hL0 : L 0 = 0 := map_zero Complex.orthonormalBasisOneI.repr
  have h0 : (0 : ℂ) ∈ {z : ℂ | L z + e x ∈ e.target} := by
    show L 0 + e x ∈ e.target
    rw [hL0, zero_add]
    exact e.map_source he
  have hk0 : k 0 = x := by
    show e.symm (L 0 + e x) = x
    rw [hL0, zero_add, e.left_inv he]
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1
    (Filter.inter_mem (hopen.mem_nhds h0) ((hc.continuousAt (hopen.mem_nhds h0)).preimage_mem_nhds
      (by rw [hk0]; exact hU)))
  have hinj : InjOn k (ball 0 δ) := fun z hz w hw h => by
    have h' := e.symm.injOn (hball hz).1 (hball hw).1 h
    exact L.injective (add_right_cancel h')
  have hfull : ∀ r, 0 < r → r < δ → k '' sphere 0 r = range γ := by
    intro r hr hrδ
    obtain ⟨σ, hσ, hσr⟩ := isSimpleClosedCurve_sphere (0 : ℂ) hr
    have hb : ∀ z, σ z ∈ ball (0 : ℂ) δ := fun z =>
      sphere_subset_ball hrδ (hσr ▸ mem_range_self z)
    have hmem : ∀ z, k (σ z) ∈ range γ := fun z => hsub (hball (hb z)).2
    let τ : Circle → Circle := fun z => hγ.toHomeomorph.symm ⟨k (σ z), hmem z⟩
    have hkσ : Continuous fun z => k (σ z) :=
      hc.comp_continuous hσ.continuous fun z => (hball (hb z)).1
    have hτ : IsEmbedding τ := by
      refine (Continuous.isClosedEmbedding
        (hγ.toHomeomorph.symm.continuous.comp (hkσ.subtype_mk _)) fun z w h => ?_).isEmbedding
      exact hσ.injective (hinj (hb z) (hb w)
        (congrArg Subtype.val (hγ.toHomeomorph.symm.injective h)))
    rw [← hσr, ← range_comp]
    refine subset_antisymm (range_subset_iff.2 hmem) ?_
    rintro _ ⟨u, rfl⟩
    obtain ⟨z, rfl⟩ : u ∈ range τ := by
      rw [IsSimpleClosedCurve.eq_univ_of_circle ⟨τ, hτ, rfl⟩]
      trivial
    exact ⟨z, (congrArg Subtype.val (hγ.toHomeomorph.apply_symm_apply ⟨_, hmem z⟩)).symm⟩
  have h2 : k ((δ / 2 : ℝ) : ℂ) ∈ k '' sphere 0 (δ / 2) :=
    mem_image_of_mem k (by simp [abs_of_pos hδ])
  rw [hfull _ (half_pos hδ) (half_lt_self hδ),
    ← hfull (δ / 3) (by positivity) (by linarith)] at h2
  obtain ⟨w, hw, hwe⟩ := h2
  obtain rfl := hinj (sphere_subset_ball (by linarith) hw)
    (by simp [abs_of_pos hδ]; linarith) hwe
  simp [abs_of_pos hδ] at hw
  linarith

/-- A surface of type `(g, n, 0)` in a Hausdorff space has points off any embedded circle. -/
theorem IsOfType.nonempty_diff_range [T2Space X] {B : Set X} {g n : ℕ}
    (hB : IsOfType ↥B g n 0) {γ : Circle → X} (hγ : Continuous γ) (hγi : Injective γ)
    (hγB : range γ ⊆ B) {V : Set X} (hV : IsOpen V) (hne : (V ∩ B).Nonempty) :
    ((V ∩ B) \ range γ).Nonempty := by
  by_contra h
  rw [not_nonempty_iff_eq_empty, sdiff_eq_empty] at h
  obtain ⟨x, hxV, hxB⟩ := hne
  obtain ⟨y, hy, hyp⟩ := hB.exists_isPlanarAt_mem (hV.preimage continuous_subtype_val)
    ⟨(⟨x, hxB⟩ : B), hxV⟩
  let δ : Circle → B := fun z => ⟨γ z, hγB (mem_range_self z)⟩
  have hδ : IsEmbedding δ :=
    ((hγ.subtype_mk _).isClosedEmbedding fun z w e => hγi (congrArg Subtype.val e)).isEmbedding
  refine hyp.not_subset_range ((hV.preimage continuous_subtype_val).mem_nhds hy) hδ fun z hz => ?_
  obtain ⟨w, hw⟩ := h ⟨hz, z.2⟩
  exact ⟨w, Subtype.ext hw⟩

/-- If two surfaces of a Hausdorff space meet in a circle of planar points of their union, the
points of the circle are boundary points of each. -/
theorem IsOfType.not_isPlanarAt_of_union [T2Space X] {A B : Set X} {g n : ℕ}
    (hB : IsOfType ↥B g n 0) {γ : Circle → X} (hγ : Continuous γ) (hγi : Injective γ)
    (hAB : A ∩ B = range γ) {x : A} (hx : (x : X) ∈ range γ)
    (hp : IsPlanarAt (⟨x, Or.inl x.2⟩ : ↥(A ∪ B))) : ¬ IsPlanarAt x := by
  intro hA
  let A' : Set ↥(A ∪ B) := Subtype.val ⁻¹' A
  let e : A' ≃ₜ A :=
    { toFun := fun y => ⟨y.1.1, y.2⟩
      invFun := fun y => ⟨⟨y.1, Or.inl y.2⟩, y.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hA' : IsPlanarAt (⟨⟨x, Or.inl x.2⟩, x.2⟩ : A') := (isPlanarAt_homeomorph_iff e).1 hA
  have hnhds := IsPlanarAt.mem_nhds_of_subtype (A := A') x.2 hp hA'
  rw [nhds_subtype, Filter.mem_comap] at hnhds
  obtain ⟨W, hW, hWA⟩ := hnhds
  obtain ⟨V, hVW, hV, hxV⟩ := mem_nhds_iff.1 hW
  have hxB : (x : X) ∈ B := (hAB.symm ▸ hx : (x : X) ∈ A ∩ B).2
  obtain ⟨y, ⟨hyV, hyB⟩, hy⟩ := hB.nonempty_diff_range hγ hγi
    (hAB ▸ inter_subset_right) hV ⟨x, hxV, hxB⟩
  exact hy (hAB ▸ ⟨hWA (show (⟨y, Or.inr hyB⟩ : ↥(A ∪ B)) ∈ _ from hVW hyV), hyB⟩)

end Surface
