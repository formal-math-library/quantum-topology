/-
Compact connected oriented surfaces with marked points are classified by the type of the
punctured interior.
-/
import Canon.Lemmas.Bordism.CompactSurfaceDiffeomorph
import Canon.Lemmas.Bordism.MarkedClassification
import Canon.Lemmas.Surface.EulerType

/-!
# Compact surfaces with marked points

Let `K` be a compact connected oriented smooth surface with boundary and `P` a finite set of
points of `K` with exactly one point on every boundary circle.  The interior of `K` without the
points of `P` is a surface without boundary, with one puncture for every point of `P`
(`Surface.exists_isOfType_interior_diff_of_marked`).  If `(K', P')` is a second such pair with
equally many interior marked points and with a homeomorphic punctured interior, then an
orientation-preserving diffeomorphism from `K` onto `K'` maps `P` onto `P'`
(`Surface.exists_diffeomorph_image_eq_of_marked`).  The surfaces may live in different universes.

Both statements are read off from the bordisms of the two surfaces
(`BordismB.exists_bordism_diffeomorph_of_compact`): the type of the punctured interior is
`BordismB.isOfType_interior_diff`, it determines the genus and the number of boundary circles,
and `BordismB.exists_diffeomorph_image_eq_of_marked` classifies the bordisms with marked points.

## Main results

* `Surface.exists_isOfType_interior_diff_of_marked`: the type of the punctured interior.
* `Surface.exists_diffeomorph_image_eq_of_marked`: the classification with marked points.
-/

open scoped Manifold ContDiff
open Set Function

universe u v

noncomputable section

namespace Surface

section Transport

variable {K : Type u} [TopologicalSpace K] [ChartedSpace (EuclideanHalfSpace 2) K]
  [IsManifold (𝓡∂ 2) ∞ K] {X : Type v} [TopologicalSpace X]
  [ChartedSpace (EuclideanHalfSpace 2) X] [IsManifold (𝓡∂ 2) ∞ X]

omit [IsManifold (𝓡∂ 2) ∞ K] [IsManifold (𝓡∂ 2) ∞ X] in
/-- A diffeomorphism carries a set with exactly one point on every boundary circle to such a
set: the statement for the preimage. -/
theorem existsUnique_preimage_of_existsUnique (e : X ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ K) {P : Set K}
    (hP : ∀ y ∈ (𝓡∂ 2).boundary K,
      ∃! x, x ∈ connectedComponentIn ((𝓡∂ 2).boundary K) y ∧ x ∈ P)
    (y : X) (hy : y ∈ (𝓡∂ 2).boundary X) :
    ∃! x, x ∈ connectedComponentIn ((𝓡∂ 2).boundary X) y ∧ x ∈ e ⁻¹' P := by
  have hn0 : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  have himg : e '' connectedComponentIn ((𝓡∂ 2).boundary X) y =
      connectedComponentIn ((𝓡∂ 2).boundary K) (e y) := by
    have h := e.toHomeomorph.image_connectedComponentIn hy
    have hb : (e.toHomeomorph : X → K) '' (𝓡∂ 2).boundary X = (𝓡∂ 2).boundary K :=
      e.image_boundary hn0
    rw [hb] at h
    exact h
  have hy' : e y ∈ (𝓡∂ 2).boundary K := by
    rw [← e.image_boundary hn0]
    exact mem_image_of_mem _ hy
  obtain ⟨x, ⟨hxc, hxP⟩, hxu⟩ := hP (e y) hy'
  rw [← himg] at hxc
  obtain ⟨x₀, hx₀, rfl⟩ := hxc
  exact ⟨x₀, ⟨hx₀, hxP⟩, fun z hz =>
    e.injective (hxu (e z) ⟨himg ▸ mem_image_of_mem _ hz.1, hz.2⟩)⟩

/-- A diffeomorphism identifies the interior of its source without the preimage of a set `P`
with the interior of its target without `P`. -/
def interiorDiffHomeomorph (e : X ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ K) (P : Set K) :
    ↥((𝓡∂ 2).interior X \ e ⁻¹' P) ≃ₜ ↥((𝓡∂ 2).interior K \ P) :=
  e.toHomeomorph.subtype fun x => by
    have h : x ∈ (𝓡∂ 2).interior X ↔ e x ∈ (𝓡∂ 2).interior K := by
      rw [← e.preimage_interior (by simp : (∞ : WithTop ℕ∞) ≠ 0)]
      rfl
    exact and_congr h Iff.rfl

omit [IsManifold (𝓡∂ 2) ∞ K] [IsManifold (𝓡∂ 2) ∞ X] in
/-- A diffeomorphism does not change the number of interior points of a set. -/
theorem ncard_preimage_inter_interior (e : X ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ K) (P : Set K) :
    (e ⁻¹' P ∩ (𝓡∂ 2).interior X).ncard = (P ∩ (𝓡∂ 2).interior K).ncard := by
  have h : e '' (e ⁻¹' P ∩ (𝓡∂ 2).interior X) = P ∩ (𝓡∂ 2).interior K := by
    rw [image_preimage_inter, e.image_interior (by simp : (∞ : WithTop ℕ∞) ≠ 0)]
  rw [← h]
  exact (ncard_image_of_injective (f := ⇑e) _ e.injective).symm

end Transport

variable {K : Type u} [TopologicalSpace K] [T2Space K] [CompactSpace K] [ConnectedSpace K]
  [ChartedSpace (EuclideanHalfSpace 2) K] [IsManifold (𝓡∂ 2) ∞ K]
  {K' : Type v} [TopologicalSpace K'] [T2Space K'] [CompactSpace K'] [ConnectedSpace K']
  [ChartedSpace (EuclideanHalfSpace 2) K'] [IsManifold (𝓡∂ 2) ∞ K']

/-- **The punctured interior of a compact surface with marked points.**  Let `K` be a compact
connected oriented smooth surface with boundary and `P` a finite set of points of `K` with
exactly one point on every boundary circle.  The interior of `K` without the points of `P` is a
surface without boundary of some genus with one puncture for every point of `P`. -/
theorem exists_isOfType_interior_diff_of_marked (o : Manifold.Orientation (𝓡∂ 2) K) {P : Set K}
    (hfin : P.Finite)
    (hP : ∀ y ∈ (𝓡∂ 2).boundary K,
      ∃! x, x ∈ connectedComponentIn ((𝓡∂ 2).boundary K) y ∧ x ∈ P) :
    ∃ g : ℕ, IsOfType ↥((𝓡∂ 2).interior K \ P) g 0 P.ncard := by
  obtain ⟨L, W, e, -⟩ := BordismB.exists_bordism_diffeomorph_of_compact o
  have : ConnectedSpace W.carrier :=
    e.toHomeomorph.symm.surjective.connectedSpace e.toHomeomorph.symm.continuous
  obtain ⟨x⟩ : Nonempty W.carrier := inferInstance
  have hQfin : (e ⁻¹' P).Finite := hfin.preimage e.injective.injOn
  have hT := (W.isOfType_interior_diff (ConnectedComponents.mk x) hQfin).of_homeomorph
    (interiorDiffHomeomorph e P)
  rw [← W.ncard_inter_boundary_eq_card (existsUnique_preimage_of_existsUnique e hP)] at hT
  have h1 : (e ⁻¹' P).ncard = P.ncard :=
    (ncard_image_of_injective (f := ⇑e) _ e.injective).symm.trans
      (congrArg ncard (image_preimage_eq _ e.surjective))
  have h2 : e ⁻¹' P = e ⁻¹' P ∩ (𝓡∂ 2).boundary W.carrier ∪
      e ⁻¹' P ∩ (𝓡∂ 2).interior W.carrier := by
    rw [← inter_union_distrib_left, union_comm, ModelWithCorners.interior_union_boundary_eq_univ,
      inter_univ]
  have h3 : Disjoint (e ⁻¹' P ∩ (𝓡∂ 2).boundary W.carrier)
      (e ⁻¹' P ∩ (𝓡∂ 2).interior W.carrier) :=
    ((𝓡∂ 2).disjoint_interior_boundary (M := W.carrier)).symm.mono inter_subset_right
      inter_subset_right
  rw [← ncard_union_eq h3 (hQfin.inter_of_left _) (hQfin.inter_of_left _), ← h2, h1] at hT
  exact ⟨_, hT⟩

/-- **Classification of the compact surfaces with marked points.**  Let `K` and `K'` be compact
connected oriented smooth surfaces with boundary, on types of any universes, and let `P` and `P'`
be finite sets of points of `K` and of `K'` with exactly one point on every boundary circle and
with equally many interior points.  If the interior of `K` without `P` is homeomorphic to the
interior of `K'` without `P'`, then there is an orientation-preserving diffeomorphism from `K`
onto `K'` which maps `P` onto `P'`. -/
theorem exists_diffeomorph_image_eq_of_marked (o : Manifold.Orientation (𝓡∂ 2) K)
    (o' : Manifold.Orientation (𝓡∂ 2) K') {P : Set K} {P' : Set K'} (hfin : P.Finite)
    (hfin' : P'.Finite)
    (hP : ∀ y ∈ (𝓡∂ 2).boundary K,
      ∃! x, x ∈ connectedComponentIn ((𝓡∂ 2).boundary K) y ∧ x ∈ P)
    (hP' : ∀ y ∈ (𝓡∂ 2).boundary K',
      ∃! x, x ∈ connectedComponentIn ((𝓡∂ 2).boundary K') y ∧ x ∈ P')
    (hcard : (P ∩ (𝓡∂ 2).interior K).ncard = (P' ∩ (𝓡∂ 2).interior K').ncard)
    (htype : Nonempty (↥((𝓡∂ 2).interior K \ P) ≃ₜ ↥((𝓡∂ 2).interior K' \ P'))) :
    ∃ Φ : K ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ K', o.Preserves o' Φ ∧ Φ '' P = P' := by
  obtain ⟨φ⟩ := htype
  obtain ⟨L, W, e, he⟩ := BordismB.exists_bordism_diffeomorph_of_compact o
  obtain ⟨L', W', e', he'⟩ := BordismB.exists_bordism_diffeomorph_of_compact o'
  have : ConnectedSpace W.carrier :=
    e.toHomeomorph.symm.surjective.connectedSpace e.toHomeomorph.symm.continuous
  have : ConnectedSpace W'.carrier :=
    e'.toHomeomorph.symm.surjective.connectedSpace e'.toHomeomorph.symm.continuous
  have hQfin : (e ⁻¹' P).Finite := hfin.preimage e.injective.injOn
  have hQfin' : (e' ⁻¹' P').Finite := hfin'.preimage e'.injective.injOn
  have hQ := existsUnique_preimage_of_existsUnique e hP
  have hQ' := existsUnique_preimage_of_existsUnique e' hP'
  have hn : (e ⁻¹' P ∩ (𝓡∂ 2).interior W.carrier).ncard =
      (e' ⁻¹' P' ∩ (𝓡∂ 2).interior W'.carrier).ncard := by
    rw [ncard_preimage_inter_interior, ncard_preimage_inter_interior, hcard]
  -- the types of the punctured interiors give the genus and the number of circles
  have hT : ∀ c, IsOfType ↥((𝓡∂ 2).interior W'.carrier \ e' ⁻¹' P') (BordismB.genus W c) 0
      (Fintype.card (ConnectedComponents L.carrier) +
        (e ⁻¹' P ∩ (𝓡∂ 2).interior W.carrier).ncard) := fun c =>
    (W.isOfType_interior_diff c hQfin).of_homeomorph
      (((interiorDiffHomeomorph e P).trans φ).trans (interiorDiffHomeomorph e' P').symm)
  have hT' := fun c' => W'.isOfType_interior_diff c' hQfin'
  have hgen : ∀ c c', BordismB.genus W c = BordismB.genus W' c' := fun c c' =>
    (hT c).genus_unique (hT' c')
  have hL : Fintype.card (ConnectedComponents L.carrier) =
      Fintype.card (ConnectedComponents L'.carrier) := by
    obtain ⟨x⟩ : Nonempty W.carrier := inferInstance
    obtain ⟨x'⟩ : Nonempty W'.carrier := inferInstance
    have h1 := (hT (ConnectedComponents.mk x)).eulerCharacteristic_eq_of_punctured
    have h2 := (hT' (ConnectedComponents.mk x')).eulerCharacteristic_eq_of_punctured
    rw [h1, hgen (ConnectedComponents.mk x) (ConnectedComponents.mk x'), hn] at h2
    push_cast at h2
    omega
  obtain ⟨Φ₀, hΦ₀, hΦ₀P⟩ := BordismB.exists_diffeomorph_image_eq_of_marked W W' hgen hL hQfin
    hQfin' hQ hQ' hn
  refine ⟨(e.symm.trans Φ₀).trans e', he.diffeomorph_symm.diffeomorph_trans
    (hΦ₀.diffeomorph_trans he'), ?_⟩
  have h3 : ((e.symm.trans Φ₀).trans e' : K → K') = e' ∘ Φ₀ ∘ e.symm := rfl
  rw [h3, image_comp, image_comp]
  have h4 : (e.symm : K → W.carrier) '' P = e ⁻¹' P := by
    ext z
    constructor
    · rintro ⟨x, hx, rfl⟩
      change e (e.symm x) ∈ P
      rwa [e.apply_symm_apply]
    · intro hz
      exact ⟨e z, hz, e.symm_apply_apply z⟩
  rw [h4, hΦ₀P]
  exact image_preimage_eq _ e'.surjective

end Surface
