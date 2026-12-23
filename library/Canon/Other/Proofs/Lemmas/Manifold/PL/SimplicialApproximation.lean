import Canon.Other.Proofs.Lemmas.Manifold.PL.Face
import Mathlib.Topology.Homotopy.Affine
import Mathlib.Topology.MetricSpace.Pseudo.Basic

/-!
# Simplicial approximation

A continuous map of a compact metric space into the space of a finite complex has, at a small
enough scale, a choice of a vertex at each point that belongs to every face carrying a nearby
value. A complex with small faces is thereby sent simplicially into the given one, each point into
the face that carries its value, and two maps related in this way are homotopic by segments.
-/

open Set Geometry

namespace Canon

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] {K : SimplicialComplex ℝ E}

/-- At a small enough scale each point of a compact domain has a vertex of the complex which lies
in every face that carries the value at a nearby point: the Lebesgue number of the open stars. -/
theorem exists_forall_mem_face [FiniteDimensional ℝ E] (hK : K.faces.Finite) {X : Type*}
    [PseudoMetricSpace X] {D : Set X} (hD : IsCompact D) {f : X → E} (hf : ContinuousOn f D)
    (hfK : MapsTo f D K.space) :
    ∃ δ > 0, ∃ w : X → E,
      ∀ v ∈ D, ∀ x ∈ D, dist x v < δ → ∀ s ∈ K.faces, f x ∈ openFace s → w v ∈ s := by
  classical
  have hcont : ∀ u, ContinuousOn (fun x ↦ bary K u (f x)) D := fun u ↦
    ((isPiecewiseAffineOn_vertexMap hK fun y ↦ if y = u then (1 : ℝ) else 0).1.congr
      fun y hy ↦ bary_eq_vertexMap u hy).comp hf hfK
  choose V hV hVeq using fun u ↦ continuousOn_iff'.1 (hcont u) (Ioi 0) isOpen_Ioi
  obtain ⟨δ, hδ, hδV⟩ := lebesgue_number_lemma_of_metric hD hV fun x hx ↦ by
    obtain ⟨s, hs, hxs⟩ := exists_face_mem_openFace K (hfK hx)
    obtain ⟨u, hu⟩ := K.nonempty_of_mem_faces hs
    exact mem_iUnion.2 ⟨u, ((hVeq u).subset ⟨(bary_pos_iff hs hxs u).2 hu, hx⟩).1⟩
  have : Inhabited E := ⟨0⟩
  choose! w hw using hδV
  exact ⟨δ, hδ, w, fun v hv x hx hxv s hs hxs ↦ (bary_pos_iff hs hxs _).1
    ((hVeq (w v)).superset ⟨hw v hv (Metric.mem_ball.2 hxv), hx⟩).1⟩

/-- Simplicial approximation: a complex with small faces in the domain of a continuous map into a
finite complex has a simplicial map to the latter which sends each point into the face that
carries its value. -/
theorem exists_simplicial_approximation [FiniteDimensional ℝ E] [DecidableEq E]
    (hK : K.faces.Finite) {D : Set F} (hD : IsCompact D) {f : F → E} (hf : ContinuousOn f D)
    (hfK : MapsTo f D K.space) :
    ∃ δ > 0, ∀ L : SimplicialComplex ℝ F, L.space ⊆ D →
      (∀ a ∈ L.faces, ∀ u ∈ a, ∀ v ∈ a, dist u v < δ) →
      ∃ w : F → E, (∀ a ∈ L.faces, a.image w ∈ K.faces) ∧
        ∀ x ∈ L.space, ∀ s ∈ K.faces, f x ∈ openFace s →
          vertexMap L w x ∈ convexHull ℝ (s : Set E) := by
  obtain ⟨δ, hδ, w, hw⟩ := exists_forall_mem_face hK hD hf hfK
  refine ⟨δ, hδ, fun L hLD hsmall ↦ ⟨w, fun a ha ↦ ?_, fun x hx s hs hxs ↦ ?_⟩⟩
  · obtain ⟨u, hu⟩ := L.nonempty_of_mem_faces ha
    have hmem : ∀ v ∈ a, v ∈ D := fun v hv ↦
      hLD (L.convexHull_subset_space ha (subset_convexHull ℝ _ hv))
    obtain ⟨s, hs, hus⟩ := exists_face_mem_openFace K (hfK (hmem u hu))
    refine K.down_closed hs (Finset.image_subset_iff.2 fun v hv ↦ ?_)
      (Finset.Nonempty.image ⟨u, hu⟩ w)
    exact hw v (hmem v hv) u (hmem u hu) (hsmall a ha u hu v hv) s hs hus
  · obtain ⟨a, ha, hxa⟩ := SimplicialComplex.mem_space_iff.1 hx
    rw [vertexMap_eq_sum ha hxa]
    refine (convex_convexHull ℝ _).sum_mem (fun v _ ↦ (bary_spec ha hxa).1 v)
      (bary_spec ha hxa).2.2.1 fun v hv ↦ subset_convexHull ℝ _ ?_
    exact hw v (hLD (L.convexHull_subset_space ha (subset_convexHull ℝ _ hv))) x (hLD hx)
      (Metric.mem_ball.1 ((convex_ball v δ).convexHull_subset_iff.2
        (fun u hu ↦ Metric.mem_ball.2 (hsmall a ha u hu v hv)) hxa)) s hs hxs

/-- Two maps into a set which are joined in it by segments are homotopic relative to any set where
they agree. -/
theorem homotopicRel_of_segment_subset {X : Type*} [TopologicalSpace X] {S : Set E} (f g : C(X, S))
    (h : ∀ x, segment ℝ (f x : E) (g x) ⊆ S) {A : Set X} (hA : EqOn f g A) :
    f.HomotopicRel g A := by
  let e : C(X, S) → C(X, E) := fun k ↦ ⟨fun x ↦ k x, by fun_prop⟩
  let H := ContinuousMap.Homotopy.affine (e f) (e g)
  have hmem : ∀ p, H p ∈ S := fun p ↦ h p.2 <| by
    rw [segment_eq_image_lineMap]
    exact mem_image_of_mem _ p.1.2
  refine ⟨{
    toFun := fun p ↦ ⟨H p, hmem p⟩
    continuous_toFun := H.continuous.subtype_mk _
    map_zero_left := fun x ↦ Subtype.ext (H.apply_zero x)
    map_one_left := fun x ↦ Subtype.ext (H.apply_one x)
    prop' := fun t x hx ↦ Subtype.ext ?_ }⟩
  change AffineMap.lineMap (f x : E) (g x : E) (t : ℝ) = f x
  rw [hA hx, AffineMap.lineMap_same_apply]

end Canon
