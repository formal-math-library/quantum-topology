import Canon.Other.Proofs.Lemmas.Manifold.FlowCollar
import Canon.Other.Proofs.Lemmas.Manifold.PL.Polyhedron
import Canon.Other.Proofs.Lemmas.Manifold.SmoothComplex.Basic
import Canon.Other.Proofs.Lemmas.Topology.InverseOn

/-!
# A polyhedral side of a collared level

The setting in which the loop theorem is applied to a smooth surface: a smooth complex whose space
is a polyhedral 3-manifold lying where `H` is positive, cut off at a level `c` of a function affine
on its faces, which over a collar of the zero level of `H` is a graph along the flow lines.
-/

open Set Geometry Filter
open scoped Manifold ContDiff Topology

noncomputable section

namespace Canon

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {K K' : SimplicialComplex ℝ E} {h : E → M} {P : E → ℝ} {c : ℝ}
  {H : M → ℝ} {Φ : ℝ → M → M} {X : M → EuclideanSpace ℝ (Fin 3)} {δ : ℝ} {Ω : Set M}
  {π : M → E}

/-- The smooth complex `h` on `K` carries a polyhedral manifold with boundary the level `c` of
`vertexMap K P`, on the side where this is at least `c` and `H` is positive; over the collar `Ω`
that boundary is the graph `h ∘ π` of a continuous function along the flow lines, steep against
the projection. -/
structure IsPolyhedralSide (K : SimplicialComplex ℝ E) (h : E → M) (P : E → ℝ) (c : ℝ)
    (H : M → ℝ) (Φ : ℝ → M → M) (X : M → EuclideanSpace ℝ (Fin 3)) (δ : ℝ) (Ω : Set M)
    (π : M → E) : Prop where
  complex : IsSmoothComplex K h
  collar : IsFlowCollar H Φ X δ Ω
  isPLManifoldSet : IsPLManifoldSet 3 K.space
  le_level : ∀ p ∈ K.space, c ≤ vertexMap K P p
  plBoundary_eq : plBoundary 3 K.space = {p | p ∈ K.space ∧ vertexMap K P p = c}
  mem_interior : ∀ p ∈ K.space, c < vertexMap K P p → h p ∈ interior (h '' K.space)
  height_pos : ∀ p ∈ K.space, 0 < H (h p)
  continuousOn_lift : ContinuousOn π Ω
  lift_mem : ∀ y ∈ Ω, π y ∈ K.space ∧ vertexMap K P (π y) = c ∧ h (π y) ∈ Ω
  projection_lift : ∀ y ∈ Ω, collarProjection H Φ (h (π y)) = collarProjection H Φ y
  lift_projection : ∀ y ∈ Ω, π (collarProjection H Φ y) = π y
  lift_level : ∀ p ∈ K.space, vertexMap K P p = c → h p ∈ Ω → π (h p) = p
  mem_image_iff : ∀ y ∈ Ω, y ∈ h '' K.space ↔ H (h (π y)) ≤ H y
  steep : ∀ p ∈ K.space, vertexMap K P p = c → h p ∈ Ω → ∃ c₀ > 0, ∀ᶠ q in 𝓝 (p, p),
    q.1 ∈ K.space → q.2 ∈ K.space → vertexMap K P q.1 = c → vertexMap K P q.2 = c →
      c₀ * ‖extChartAt (𝓡 3) (h p) (h q.1) - extChartAt (𝓡 3) (h p) (h q.2)‖ ≤
        ‖extChartAt (𝓡 3) (collarProjection H Φ (h p)) (collarProjection H Φ (h q.1)) -
          extChartAt (𝓡 3) (collarProjection H Φ (h p)) (collarProjection H Φ (h q.2))‖

/-- A function affine on the faces stays itself on the faces of a complex inside them. -/
theorem vertexMap_vertexMap
    (hface : ∀ s ∈ K'.faces, ∃ t ∈ K.faces, (s : Set E) ⊆ convexHull ℝ (t : Set E)) (P : E → ℝ)
    {p : E} (hp : p ∈ K'.space) : vertexMap K' (vertexMap K P) p = vertexMap K P p := by
  obtain ⟨s, hs, hps⟩ := SimplicialComplex.mem_space_iff.1 hp
  obtain ⟨t, ht, hst⟩ := hface s hs
  obtain ⟨g, hg⟩ := exists_affine_interpolation (K.indep ht) P
  have hgt : ∀ q ∈ convexHull ℝ (t : Set E), vertexMap K P q = g q := fun q hq ↦
    vertexMap_eq_affine ht hq hg
  rw [vertexMap_eq_affine hs hps (g := g) fun v hv ↦ (hgt v (hst hv)).symm,
    hgt p (convexHull_min hst (convex_convexHull ℝ _) hps)]

/-- A finite subdivision of a polyhedral side is one. -/
theorem IsPolyhedralSide.of_isSubdivision (hS : IsPolyhedralSide K h P c H Φ X δ Ω π)
    (hfin : K'.faces.Finite) (hsub : IsSubdivision K' K) :
    IsPolyhedralSide K' h (vertexMap K P) c H Φ X δ Ω π := by
  obtain ⟨hcx, hco, hman, hle, hbd, hint, hpos, hcont, hmem, hpl, hlp, hll, himg, hst⟩ := hS
  have hval : ∀ p ∈ K.space, vertexMap K' (vertexMap K P) p = vertexMap K P p := fun p hp ↦
    vertexMap_vertexMap hsub.exists_face P (hsub.space_eq.symm ▸ hp)
  rw [← hsub.space_eq] at hval hman hle hbd hint hpos hmem hll himg hst
  refine ⟨hcx.of_isSubdivision hfin hsub, hco, hman,
    fun p hp ↦ (hle p hp).trans_eq (hval p hp).symm,
    ?_, fun p hp hlt ↦ hint p hp ((hval p hp) ▸ hlt), hpos, hcont,
    fun y hy ↦ ⟨(hmem y hy).1, (hval _ (hmem y hy).1).trans (hmem y hy).2.1, (hmem y hy).2.2⟩,
    hpl, hlp, fun p hp he ↦ hll p hp ((hval p hp).symm.trans he), himg, fun p hp he hΩ ↦ ?_⟩
  · rw [hbd]
    exact Set.ext fun p ↦ ⟨fun hp ↦ ⟨hp.1, (hval p hp.1).trans hp.2⟩,
      fun hp ↦ ⟨hp.1, (hval p hp.1).symm.trans hp.2⟩⟩
  obtain ⟨c₀, hc₀, hev⟩ := hst p hp ((hval p hp).symm.trans he) hΩ
  exact ⟨c₀, hc₀, hev.mono fun q hq h1 h2 e1 e2 ↦
    hq h1 h2 ((hval _ h1).symm.trans e1) ((hval _ h2).symm.trans e2)⟩

open Classical in
/-- The map back to the complex: the inverse of `h` on the image, the graph elsewhere. -/
def sideLift (K : SimplicialComplex ℝ E) (h : E → M) (π : M → E) (y : M) : E :=
  if y ∈ h '' K.space then Function.invFunOn h K.space y else π y

omit [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] in
/-- On the image the map back is the inverse of `h`. -/
theorem sideLift_of_mem {y : M} (hy : y ∈ h '' K.space) :
    sideLift K h π y = Function.invFunOn h K.space y := by
  classical
  exact if_pos hy

omit [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] in
/-- Off the image the map back is the graph. -/
theorem sideLift_of_notMem {y : M} (hy : y ∉ h '' K.space) : sideLift K h π y = π y := by
  classical
  exact if_neg hy

omit [FiniteDimensional ℝ E] in
/-- On the graph side of the collar the map back is the graph. -/
theorem IsPolyhedralSide.sideLift_eq_lift (hS : IsPolyhedralSide K h P c H Φ X δ Ω π) {y : M}
    (hy : y ∈ Ω) (hle : H y ≤ H (h (π y))) : sideLift K h π y = π y := by
  by_cases hi : y ∈ h '' K.space
  swap
  · exact sideLift_of_notMem hi
  have he : H y = H (h (π y)) := le_antisymm hle ((hS.mem_image_iff y hy).1 hi)
  have hyπ : y = h (π y) :=
    calc y = Φ (H y) (collarProjection H Φ y) := (hS.collar.flow_projection y).symm
      _ = Φ (H (h (π y))) (collarProjection H Φ (h (π y))) := by rw [he, hS.projection_lift y hy]
      _ = h (π y) := hS.collar.flow_projection _
  rw [sideLift_of_mem hi]
  conv_lhs => rw [hyπ]
  exact hS.complex.injOn.leftInvOn_invFunOn (hS.lift_mem y hy).1

omit [FiniteDimensional ℝ E] in
/-- The map back is continuous on the collar and on the interior of the image. -/
theorem IsPolyhedralSide.continuousOn_sideLift [T2Space M]
    (hS : IsPolyhedralSide K h P c H Φ X δ Ω π) :
    ContinuousOn (sideLift K h π) (interior (h '' K.space) ∪ Ω) := by
  have hinv : ContinuousOn (Function.invFunOn h K.space) (h '' K.space) :=
    continuousOn_invFunOn hS.complex.isCompact_space hS.complex.continuousOn hS.complex.injOn
  refine ContinuousOn.union_of_isOpen ?_ ?_ isOpen_interior hS.collar.isOpen
  · exact (hinv.mono interior_subset).congr fun y hy ↦ sideLift_of_mem (interior_subset hy)
  intro y hy
  have h1 : ContinuousWithinAt (sideLift K h π) (h '' K.space) y := by
    by_cases hi : y ∈ h '' K.space
    · exact (hinv y hi).congr (fun z hz ↦ sideLift_of_mem hz) (sideLift_of_mem hi)
    · exact continuousWithinAt_of_notMem_closure
        (by rwa [hS.complex.isCompact_image.isClosed.closure_eq])
  set B := {z | z ∈ Ω ∧ H z ≤ H (h (π z))}
  have h2 : ContinuousWithinAt (sideLift K h π) B y := by
    by_cases hle : H y ≤ H (h (π y))
    · exact ((hS.continuousOn_lift y hy).mono fun z hz ↦ hz.1).congr
        (fun z hz ↦ hS.sideLift_eq_lift hz.1 hz.2) (hS.sideLift_eq_lift hy hle)
    · refine continuousWithinAt_of_notMem_closure fun hcl ↦ hle ?_
      have hH : ContinuousAt H y :=
        hS.collar.smooth.continuousOn.continuousAt (hS.collar.isOpen.mem_nhds hy)
      have hHπ : ContinuousAt (fun z ↦ H (h (π z))) y := by
        refine ContinuousWithinAt.continuousAt ?_ (hS.collar.isOpen.mem_nhds hy)
        have hhπ : ContinuousWithinAt (fun z ↦ h (π z)) Ω y :=
          (hS.complex.continuousOn (π y) (hS.lift_mem y hy).1).comp (hS.continuousOn_lift y hy)
            fun z hz ↦ (hS.lift_mem z hz).1
        exact (hS.collar.smooth.continuousOn (h (π y)) (hS.lift_mem y hy).2.2).comp
          (f := fun z ↦ h (π z)) hhπ fun z hz ↦ (hS.lift_mem z hz).2.2
      have : (𝓝[B] y).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hcl
      exact le_of_tendsto_of_tendsto (b := 𝓝[B] y) (hH.tendsto.mono_left nhdsWithin_le_nhds)
        (hHπ.tendsto.mono_left nhdsWithin_le_nhds)
        (eventually_nhdsWithin_of_forall (p := fun z ↦ H z ≤ H (h (π z))) fun z hz ↦ hz.2)
  refine (h1.union h2).mono fun z hz ↦ ?_
  by_cases hi : z ∈ h '' K.space
  · exact Or.inl hi
  · exact Or.inr ⟨hz, le_of_lt (lt_of_not_ge fun h ↦ hi ((hS.mem_image_iff z hz).2 h))⟩

end Canon
