import Canon.Other.Proofs.Lemmas.Manifold.Punctured.Torus
import Canon.Other.Proofs.Lemmas.Manifold.Surface.Examples
import Canon.Other.Proofs.Lemmas.Manifold.Surface.BandSide
import Canon.Other.Proofs.Lemmas.Manifold.TopologicalOrientability

/-!
# Closed domains bordered by bands

A closed set of a surface that, near each point outside its interior, is the upper half of a band
is a surface with boundary, and its boundary consists of the cores of the bands.

## Main results

* `Canon.BandDomain.isTopologicalManifoldWithBoundary`;
* `Canon.BandDomain.mem_manifoldBoundary_iff`;
* `Canon.BandDomain.isOrientableManifold`.
-/

noncomputable section

open Set Function Topology
open scoped Manifold ContDiff

namespace Canon

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) M]
  [IsManifold (𝓡 2) ∞ M] {ι : Type*}

/-- A closed set bordered by bands: each band meets it in its upper half, and each of its points
is an interior one or on the core of a band. -/
structure BandDomain (e : ι → ℝ × ℝ → M) (S : Set M) : Prop where
  isBand : ∀ i, IsAnnularBand (𝓡 2) (e i)
  mem_iff : ∀ i q, e i q ∈ S ↔ 0 ≤ q.2
  mem_or : ∀ x ∈ S, x ∈ interior S ∨ ∃ i θ, e i (θ, 0) = x

namespace BandDomain

variable {e : ι → ℝ × ℝ → M} {S : Set M}

/-- The inclusion of the interior as a partial homeomorphism. -/
def interiorIncl (x₀ : S) : OpenPartialHomeomorph S M where
  toFun := Subtype.val
  invFun := fun y => by classical exact if h : y ∈ S then ⟨y, h⟩ else x₀
  source := Subtype.val ⁻¹' interior S
  target := interior S
  map_source' := fun _ h => h
  map_target' := fun y hy => by simp [interior_subset hy, hy]
  left_inv' := fun x _ => by simp
  right_inv' := fun y hy => by simp [interior_subset hy]
  open_source := isOpen_interior.preimage continuous_subtype_val
  open_target := isOpen_interior
  continuousOn_toFun := continuous_subtype_val.continuousOn
  continuousOn_invFun := by
    refine IsInducing.subtypeVal.continuousOn_iff.2 (continuousOn_id.congr fun y hy => ?_)
    simp [interior_subset hy]

omit [IsManifold (𝓡 2) ∞ M] in
/-- A point of the interior is an interior point of the domain. -/
theorem mem_manifoldInterior {x : S} (hx : (x : M) ∈ interior S) :
    x ∈ manifoldInterior 2 S :=
  (OpenPartialHomeomorph.mem_manifoldInterior_iff (interiorIncl x) hx).2
    (by rw [manifoldInterior_eq_univ_of_chartedSpace]; exact mem_univ _)

/-- Around a point of a core the domain has a chart on the half-plane. -/
theorem exists_boundary_chart (h : BandDomain e S) (i : ι) (θ : ℝ) {x : S}
    (hx : e i (θ, 0) = x) :
    ∃ c : OpenPartialHomeomorph S (EuclideanHalfSpace 2), x ∈ c.source ∧ (c x).val 0 = 0 := by
  classical
  obtain ⟨ψ, hψmem, hψ⟩ := (h.isBand i).isLocalDiffeomorph.isLocalHomeomorph (θ, 0)
  have hψ' : ∀ q, ψ q = e i q := fun q => (congrFun hψ q).symm
  let toHalf : ℝ × ℝ → EuclideanHalfSpace 2 := fun q => Annulus.halfPoint q.2 q.1
  let ofHalf : EuclideanHalfSpace 2 → ℝ × ℝ := fun v => (v.1 1, v.1 0)
  have hof : ∀ q : ℝ × ℝ, 0 ≤ q.2 → ofHalf (toHalf q) = q := fun q hq => by
    simp [toHalf, ofHalf, Annulus.halfPoint, hq]
  have hto : ∀ v, toHalf (ofHalf v) = v := fun v => Subtype.ext (by
    ext j; fin_cases j <;> simp [toHalf, ofHalf, Annulus.halfPoint, v.2])
  have hS : ∀ v, e i (ofHalf v) ∈ S := fun v => (h.mem_iff i _).2 v.2
  have hnn : ∀ y : S, (y : M) ∈ ψ.target → 0 ≤ (ψ.symm y).2 := fun y hy => by
    have := ψ.right_inv hy
    rw [hψ'] at this
    exact (h.mem_iff i _).1 (by rw [this]; exact y.2)
  let c : OpenPartialHomeomorph S (EuclideanHalfSpace 2) :=
    { toFun := fun y => toHalf (ψ.symm y)
      invFun := fun v => ⟨e i (ofHalf v), hS v⟩
      source := Subtype.val ⁻¹' ψ.target
      target := ofHalf ⁻¹' ψ.source
      map_source' := fun y hy => by
        show ofHalf (toHalf (ψ.symm y)) ∈ ψ.source
        rw [hof _ (hnn y hy)]
        exact ψ.map_target hy
      map_target' := fun v hv => by
        show e i (ofHalf v) ∈ ψ.target
        exact hψ' _ ▸ ψ.map_source hv
      left_inv' := fun y hy => Subtype.ext (by
        show e i (ofHalf (toHalf (ψ.symm y))) = y
        rw [hof _ (hnn y hy), ← hψ', ψ.right_inv hy])
      right_inv' := fun v hv => by
        show toHalf (ψ.symm (e i (ofHalf v))) = v
        rw [← hψ', ψ.left_inv hv, hto]
      open_source := ψ.open_target.preimage continuous_subtype_val
      open_target := ψ.open_source.preimage (by fun_prop)
      continuousOn_toFun := by
        have hc : Continuous toHalf := by unfold toHalf Annulus.halfPoint; fun_prop
        exact hc.comp_continuousOn (ψ.continuousOn_symm.comp continuous_subtype_val.continuousOn
          fun _ hy => hy)
      continuousOn_invFun :=
        (((h.isBand i).contMDiff.continuous.comp (by fun_prop)).subtype_mk _).continuousOn }
  refine ⟨c, ?_, ?_⟩
  · show (x : M) ∈ ψ.target
    rw [← hx, ← hψ']
    exact ψ.map_source hψmem
  · show (toHalf (ψ.symm x)).val 0 = 0
    rw [← hx, ← hψ', ψ.left_inv hψmem]
    simp [toHalf, Annulus.halfPoint]

variable [T2Space M] [SecondCountableTopology M]

/-- The domain is a surface with boundary. -/
theorem isTopologicalManifoldWithBoundary (h : BandDomain e S) :
    IsTopologicalManifoldWithBoundary 2 S := by
  refine ⟨inferInstance, inferInstance, fun x => ?_⟩
  rcases h.mem_or x x.2 with hx | ⟨i, θ, hx⟩
  · exact exists_halfSpace_chart_of_mem_manifoldInterior (mem_manifoldInterior hx)
  · exact (h.exists_boundary_chart i θ hx).imp fun _ hc => hc.1

/-- The boundary consists of the cores. -/
theorem mem_manifoldBoundary_iff (h : BandDomain e S) (x : S) :
    x ∈ manifoldBoundary 2 S ↔ ∃ i θ, e i (θ, 0) = x := by
  refine ⟨fun hb => (h.mem_or x x.2).resolve_left fun hx => hb (mem_manifoldInterior hx),
    fun ⟨i, θ, hx⟩ => h.isTopologicalManifoldWithBoundary.mem_manifoldBoundary_iff.2
      (h.exists_boundary_chart i θ hx)⟩

/-- The boundary, seen in the surface, is the union of the cores. -/
theorem image_manifoldBoundary (h : BandDomain e S) :
    Subtype.val '' manifoldBoundary 2 S = ⋃ i, range fun θ : ℝ => e i (θ, 0) := by
  ext y
  simp only [mem_image, mem_iUnion, mem_range, h.mem_manifoldBoundary_iff]
  constructor
  · rintro ⟨x, ⟨i, θ, hx⟩, rfl⟩
    exact ⟨i, θ, hx⟩
  · rintro ⟨i, θ, rfl⟩
    exact ⟨⟨_, (h.mem_iff i (θ, 0)).2 le_rfl⟩, ⟨i, θ, rfl⟩, rfl⟩

/-- In an oriented surface the domain is orientable. -/
theorem isOrientableManifold (h : BandDomain e S) (o : ManifoldOrientation (𝓡 2) M)
    (hne : S.Nonempty) : IsOrientableManifold 2 S := by
  refine isOrientableManifold_of_partialHomeomorph h.isTopologicalManifoldWithBoundary
    (isOrientableManifold_of_manifoldOrientation o) (interiorIncl ⟨_, hne.some_mem⟩)
    fun x hx => ?_
  rcases h.mem_or x x.2 with h' | h'
  · exact h'
  · exact absurd hx ((h.mem_manifoldBoundary_iff x).2 h')

end BandDomain

end Canon

end
