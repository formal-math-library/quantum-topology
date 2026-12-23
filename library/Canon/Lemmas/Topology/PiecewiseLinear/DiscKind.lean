/-
The points of a polyhedron that have disc neighbourhoods.
-/
import Canon.Lemmas.SimplicialComplex.PLComposition
import Canon.Lemmas.Topology.PiecewiseLinear.CubeEmbedding
import Canon.Lemmas.Topology.PiecewiseLinear.OctahedronShadow
import Canon.Lemmas.Topology.PiecewiseLinear.SquareKinds

/-!
# Points of the disc kind

* `Geometry.SimplicialComplex.IsPLEmbeddingOn.comp`: composites of PL embeddings.
* `Geometry.SimplicialComplex.not_kind_singular_of_kind_disc`: the disc kind excludes the kinds of
  a triple line and of a vertex.
* `Geometry.SimplicialComplex.kind_of_chart`: a chart in a hyperplane gives the kind of the point.
* `Geometry.SimplicialComplex.exists_nhds_kind_disc`: a point of the disc kind has a preconnected
  neighbourhood of such points.
-/

noncomputable section

namespace Geometry.SimplicialComplex

open Set Topology SpineModel SimplePolyhedronSanity

variable {D E F : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D] [NormedAddCommGroup E]
  [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- A PL embedding after a PL embedding is a PL embedding. -/
theorem IsPLEmbeddingOn.comp {X : Set D} {Y : Set E} {f : D → E} {g : E → F}
    (hg : IsPLEmbeddingOn Y g) (hf : IsPLEmbeddingOn X f) (h : MapsTo f X Y) :
    IsPLEmbeddingOn X (g ∘ f) := by
  obtain ⟨hgi, S, rfl, hS, hgS⟩ := hg
  obtain ⟨hfi, T, rfl, hT, hfT⟩ := hf
  exact ⟨hgi.comp hfi h, T, rfl, hT,
    exists_subdivision_comp (K := T) (L := S) (fun x => ⟨f x, h x.2⟩) (fun y => g y) hfT hgS⟩

/-- A point of the disc kind is neither of the triple line kind nor of the vertex kind. -/
theorem not_kind_singular_of_kind_disc {X : Set E} {x : E} (hx : x ∈ X)
    (h : IsPLPointOfKind X disc x) :
    ¬IsPLPointOfKind X tripleLine x ∧ ¬IsPLPointOfKind X vertexCone x := by
  have h3 : (0 : Fin 3 → ℝ) ∈ tripleLine := mem_tripleLine_iff.2 ⟨by simp, by simp⟩
  have h4 : (0 : Fin 3 → ℝ) ∈ vertexCone := by
    simp only [vertexCone, mem_iUnion]
    exact ⟨0, 1, by decide, subset_convexHull ℝ _ (mem_insert _ _)⟩
  obtain ⟨N, hN, -, e, he, -⟩ := isSpinePointOfKind_of_isPLPointOfKind (by simp [disc]) hx h
  have hp : SpineWitness.IsPlanarAt (⟨x, hx⟩ : X) :=
    (SpineWitness.isPlanarAt_iff e (y := ⟨_, he⟩) hN).2 (isPlanarAt_disc _)
  exact ⟨not_kind_of_isPlanarAt hx h3 hp (not_isPlanarAt_tripleLine h3),
    not_kind_of_isPlanarAt hx h4 hp (not_isPlanarAt_vertexCone h4)⟩

/-- A point of the disc kind has a preconnected neighbourhood, in the polyhedron, of points of
the disc kind: the image of a small square. -/
theorem exists_nhds_kind_disc {X : Set E} {x : E} (h : IsPLPointOfKind X disc x) :
    ∃ N ∈ 𝓝[X] x, IsPreconnected N ∧ x ∈ N ∧ N ⊆ X ∧ ∀ y ∈ N, IsPLPointOfKind X disc y := by
  obtain ⟨f, hf, h0, hsub, hn⟩ := h
  obtain ⟨U, hUo, hxU, hU⟩ := mem_nhdsWithin.1 hn
  have hc : IsCompact disc := disc_eq_Icc ▸ isCompact_Icc
  have h00 : (0 : Fin 3 → ℝ) ∈ disc := by simp [disc]
  obtain ⟨V, hVo, hV⟩ := continuousOn_iff'.1 hf.continuousOn U hUo
  have hV0 : (0 : Fin 3 → ℝ) ∈ V := (hV.subset ⟨show f 0 ∈ U from h0 ▸ hxU, h00⟩).1
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 hVo 0 hV0
  set ρ := min δ 1 with hρ
  have hρ0 : 0 < ρ := lt_min hδ one_pos
  have hsq : Convex ℝ (Metric.ball (0 : Fin 3 → ℝ) ρ ∩ disc) :=
    (convex_ball _ _).inter (disc_eq_Icc ▸ convex_Icc _ _)
  refine ⟨f '' (Metric.ball 0 ρ ∩ disc), ?_, hsq.isPreconnected.image _
    (hf.continuousOn.mono inter_subset_right), ⟨0, ⟨Metric.mem_ball_self hρ0, h00⟩, h0⟩,
    (image_mono inter_subset_right).trans hsub, ?_⟩
  · have h1 : f '' (Metric.ball 0 ρ ∩ disc) ∈ 𝓝[f '' disc] f 0 :=
      image_mem_nhdsWithin_image hc hf.continuousOn hf.1 h00
        (Filter.inter_mem (mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds _ hρ0))
          self_mem_nhdsWithin)
    rw [h0] at h1
    exact nhdsWithin_le_of_mem hn h1
  · rintro _ ⟨q, ⟨hq, hqd⟩, rfl⟩
    have hqU : f q ∈ U :=
      (hV.superset ⟨hball (Metric.ball_subset_ball (min_le_left _ _) hq), hqd⟩).1
    have hqn : f '' disc ∈ 𝓝[X] f q := mem_nhdsWithin.2 ⟨U, hUo, hqU, hU⟩
    have hlt : ∀ i, |q i| < 1 := fun i =>
      lt_of_le_of_lt (norm_le_pi_norm q i)
        ((mem_ball_zero_iff.1 hq).trans_le (min_le_right _ _))
    obtain ⟨e, he, he0, hesub, hen⟩ := kind_disc_inner hqd (hlt 0) (hlt 1)
    refine ⟨f ∘ e, hf.comp he fun z hz => hesub (mem_image_of_mem e hz), congrArg f he0,
      (image_comp f e disc).symm ▸ (image_mono hesub).trans hsub, ?_⟩
    rw [image_comp]
    exact nhdsWithin_le_of_mem hqn (image_mem_nhdsWithin_image hc hf.continuousOn hf.1 hqd hen)

/-- A cube of a larger set in which a polyhedron is a model in the hyperplane of the first three
coordinates gives the kind of its centre. -/
theorem kind_of_chart {X W : Set E} {x : E} {m : Set (Fin 3 → ℝ)} {g : (Fin 4 → ℝ) → E}
    (hg : IsPLEmbeddingOn (Icc (-1) 1) g) (h0 : g 0 = x) (hn : g '' Icc (-1) 1 ∈ 𝓝[W] x)
    (hiff : ∀ p ∈ Icc (-1 : Fin 4 → ℝ) 1, g p ∈ X ↔ ![p 0, p 1, p 2] ∈ m ∧ p 3 = 0)
    (hXW : X ⊆ W) (hm : IsCompactPolyhedron m) (hmc : m ⊆ Icc (-1) 1) :
    IsPLPointOfKind X m x := by
  let ι : (Fin 3 → ℝ) →ᵃ[ℝ] (Fin 4 → ℝ) :=
    (LinearMap.pi ![LinearMap.proj 0, LinearMap.proj 1, LinearMap.proj 2, 0]).toAffineMap
  have hι : ∀ q, ι q = ![q 0, q 1, q 2, 0] := fun q => by ext i; fin_cases i <;> simp [ι]
  have hq : ∀ q : Fin 3 → ℝ, ![ι q 0, ι q 1, ι q 2] = q ∧ ι q 3 = 0 := fun q =>
    ⟨by rw [hι]; ext i; fin_cases i <;> simp, by simp [hι]⟩
  have hmaps : MapsTo ι m (Icc (-1 : Fin 4 → ℝ) 1) := fun q hqm => by
    have := hmc hqm
    simp only [mem_Icc, Pi.le_def, Fin.forall_fin_succ] at this ⊢
    simp only [hι]
    simpa using this
  have hinj : InjOn ι m := fun p _ q _ e => by
    rw [← (hq p).1, e, (hq q).1]
  refine ⟨g ∘ ι, hg.comp (isPLEmbeddingOn_affine hm ι hinj) hmaps, ?_, ?_, ?_⟩
  · simp [ι, h0]
  · rintro _ ⟨q, hqm, rfl⟩
    exact (hiff _ (hmaps hqm)).2 ⟨(hq q).1.symm ▸ hqm, (hq q).2⟩
  · filter_upwards [nhdsWithin_mono x hXW hn, self_mem_nhdsWithin] with y hy hyX
    obtain ⟨p, hp, rfl⟩ := hy
    obtain ⟨hpm, h3⟩ := (hiff p hp).1 hyX
    refine ⟨_, hpm, congrArg g ?_⟩
    rw [hι]
    ext i
    fin_cases i <;> simp [h3]

end Geometry.SimplicialComplex
