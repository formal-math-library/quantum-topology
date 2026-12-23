/-
Normal curve systems on a triangulated marked surface are in normal position with respect to the
triangles.
-/
import Canon.Export.Surface.NormalColouring
import Canon.Lemmas.Links3.Proofs.Surface.NormalTangle
import Canon.Other.Proofs.Lemmas.Manifold.IdealTriangulation.NormalSystem.FaceSystem
import Canon.Other.Proofs.Lemmas.Topology.InvarianceOfDomain

/-!
# Normal curve systems

`Export.IsTriangleNormal` says that a subset of a triangulated surface is in each triangle a union
of disjoint arcs between different sides.  `Canon.IdealTriangulation.IsNormalSystem` asks in
addition that the set is smooth.  We show that this is the only difference:

* `Published3.Links.isNormalSystem_iff_isTriangleNormal`.

## Main results

* `Published3.Links.isTriangleNormal_iff_faceArcs`: normal position with respect to the triangles,
  in the coordinates of the faces of a `Canon.IdealTriangulation`.
* `Published3.Links.isTriangleNormal_of_isNormalSystem`: at a point of a normal curve system on a
  side exactly one of the arcs in the triangle ends, since the system is a graph there.
* `Published3.Links.exists_sides_of_isTriangleNormal`: the smooth arcs of a set in normal position
  run from side to side, since a set is in only one way a disjoint union of open arcs.
-/

open Canon.IdealTriangulation Filter Function Set Surface Topology
open scoped Manifold ContDiff

namespace Published3.Links

variable {M : Canon.MarkedSurface} {T : Canon.IdealTriangulation M} {f : Fin T.numFaces}

/-- A point of the ideal triangle is on a side exactly when the opposite coordinate vanishes. -/
theorem parametrisation_mem_side_iff {x : idealTriangle} {k : Fin 3} :
    (parametrisation T f (toSimplex x) : EuclideanSpace ℝ (Fin 2)) ∈ Canon.stdTriangleSide k ↔
      (x : Fin 3 → ℝ) (k + 2) = 0 := by
  refine ⟨fun h => (coord_of_mem_side T h).1, fun h => ?_⟩
  have hv : (parametrisation T f (toSimplex x) : EuclideanSpace ℝ (Fin 2)) ∉
      range Canon.stdTriangleVertex := fun h =>
    not_exists_toSimplex_eq_one x ((parametrisation_mem_range_vertex_iff T).1 h)
  obtain ⟨r, hr, hrx⟩ := parametrisation_mem T f (x := toSimplex x) h
  rcases eq_endpoints_or_mem_Ioo_of_mem_Icc hr with rfl | rfl | h'
  · exact absurd ⟨k, by rw [← hrx]; simp [Canon.sidePath]⟩ hv
  · exact absurd ⟨k + 1, by rw [← hrx]; simp [Canon.sidePath]⟩ hv
  · exact Canon.sidePath_image k ▸ ⟨r, h', hrx⟩

/-- A point of the ideal triangle is inside exactly when its coordinates are positive. -/
theorem parametrisation_mem_interior_iff {x : idealTriangle} :
    (parametrisation T f (toSimplex x) : EuclideanSpace ℝ (Fin 2)) ∈ Canon.stdTriangleInterior ↔
      ∀ j, 0 < (x : Fin 3 → ℝ) j := by
  refine ⟨coord_pos T, fun h => ?_⟩
  rcases Canon.mem_stdTriangle_cases (parametrisation T f (toSimplex x)).2 with
    hi | ⟨k, hk⟩ | ⟨k, hk⟩
  · exact hi
  · exact absurd (parametrisation_mem_side_iff.1 hk) (h _).ne'
  · exact absurd ((parametrisation_mem_range_vertex_iff T).1 ⟨k, hk.symm⟩)
      (not_exists_toSimplex_eq_one x)

/-- The points of a face in a subset of the surface, read in the ideal triangle. -/
theorem image_preimage_faceMap (f : Fin T.numFaces) (X : Set M.punctured) :
    (fun x => (parametrisation T f (toSimplex x) : EuclideanSpace ℝ (Fin 2))) ''
      ((idealTriangulation T).faceMap f ⁻¹' X) =
        Canon.stdTriangle ∩ T.face f ⁻¹' (Subtype.val '' X) := by
  ext z
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨(parametrisation T f _).2, _, hx, coe_idealTriangulation_faceMap T f x⟩
  · rintro ⟨hz, y, hy, hyz⟩
    have hv : ¬ ∃ i, ((parametrisation T f).symm ⟨z, hz⟩ : Fin 3 → ℝ) i = 1 := by
      rw [← parametrisation_mem_range_vertex_iff T (f := f), Homeomorph.apply_symm_apply,
        ← T.face_mem_marked_iff hz, ← hyz]
      exact y.2
    have e : (parametrisation T f (toSimplex (ofSimplex _ hv)) : EuclideanSpace ℝ (Fin 2)) = z :=
      congrArg Subtype.val ((parametrisation T f).apply_symm_apply _)
    refine ⟨ofSimplex _ hv, ?_, e⟩
    rwa [mem_preimage, show (idealTriangulation T).faceMap f (ofSimplex _ hv) = y from
      Subtype.ext ((coe_idealTriangulation_faceMap T f _).trans (by rw [e, hyz]))]

/-- A subset of the surface is in normal position with respect to the triangles exactly when it is
in each face a union of disjoint arcs between different sides. -/
theorem isTriangleNormal_iff_faceArcs {X : Set M.punctured} :
    Export.IsTriangleNormal (idealTriangulation T) X ↔
      ∀ f, ∃ (N : ℕ) (u : Fin N → ℝ → Canon.EuclideanPlane), (∀ i, Canon.IsFaceArc (u i)) ∧
        Pairwise (Disjoint on fun i => u i '' Icc 0 1) ∧
        Canon.stdTriangle ∩ T.face f ⁻¹' (Subtype.val '' X) = ⋃ i, u i '' Icc 0 1 := by
  refine forall_congr' fun f => ?_
  let p : idealTriangle → Canon.EuclideanPlane := fun x => parametrisation T f (toSimplex x)
  have hp : IsEmbedding p := IsEmbedding.subtypeVal.comp
    ((parametrisation T f).isEmbedding.comp isOpenEmbedding_toSimplex.isEmbedding)
  rw [← image_preimage_faceMap f X]
  constructor
  · rintro ⟨n, γ, hγ, hd, hX⟩
    let u : Fin n → ℝ → Canon.EuclideanPlane := fun i t => p (γ i (projIcc 0 1 zero_le_one t))
    have hu : ∀ i, u i '' Icc 0 1 = p '' range (γ i) := fun i => by
      rw [← image_univ, ← (projIcc_surjOn zero_le_one).image_eq_of_mapsTo (mapsTo_univ _ _),
        image_image, image_image]
    refine ⟨n, u, fun i => ?_, fun i j hij => ?_, ?_⟩
    · obtain ⟨hc, hi, hpos, k, l, hkl, hk, hl⟩ := hγ i
      refine ⟨(hp.continuous.comp (hc.comp continuous_projIcc)).continuousOn,
        (hp.injective.comp hi).comp_injOn (strictMonoOn_projIcc zero_le_one).injOn, fun t ht => ?_,
        k, l, hkl, ?_, ?_⟩
      · refine parametrisation_mem_interior_iff.2 (hpos _ ?_ ?_) <;>
          rw [projIcc_of_mem _ (Ioo_subset_Icc_self ht), Ne, Subtype.ext_iff]
        exacts [ht.1.ne', ht.2.ne]
      · exact parametrisation_mem_side_iff.2 ((congrArg (fun s => (γ i s : Fin 3 → ℝ) (k + 2) = 0)
          (projIcc_left _)).mpr hk)
      · exact parametrisation_mem_side_iff.2 ((congrArg (fun s => (γ i s : Fin 3 → ℝ) (l + 2) = 0)
          (projIcc_right _)).mpr hl)
    · show Disjoint (u i '' Icc 0 1) (u j '' Icc 0 1)
      rw [hu, hu]
      exact (disjoint_image_iff hp.injective).2 (hd hij)
    · simp only [hu, ← image_iUnion]
      rw [hX]
  · rintro ⟨n, u, hu, hd, hX⟩
    choose γ hγX hγ using fun i (t : unitInterval) =>
      hX.superset (mem_iUnion.2 ⟨i, mem_image_of_mem (u i) t.2⟩)
    have hr : ∀ i, p '' range (γ i) = u i '' Icc 0 1 := fun i => by
      rw [← range_comp, image_eq_range]
      exact congrArg range (funext (hγ i))
    refine ⟨n, γ, fun i => ⟨?_, fun s t e => ?_, fun t h0 h1 => ?_, ?_⟩, fun i j hij => ?_, ?_⟩
    · exact hp.continuous_iff.2 ((continuousOn_iff_continuous_domRestrict.1
        (hu i).continuousOn).congr fun t => (hγ i t).symm)
    · exact Subtype.ext ((hu i).injOn s.2 t.2 (by rw [← hγ i s, e, hγ i t]))
    · refine parametrisation_mem_interior_iff.1 ((hγ i t).symm ▸ (hu i).mapsTo ?_)
      exact ⟨t.2.1.lt_of_ne' fun e => h0 (Subtype.ext e),
        t.2.2.lt_of_ne fun e => h1 (Subtype.ext e)⟩
    · obtain ⟨k, l, hkl, hk, hl⟩ := (hu i).exists_sides
      exact ⟨k, l, hkl, parametrisation_mem_side_iff.1 ((hγ i 0).symm ▸ hk),
        parametrisation_mem_side_iff.1 ((hγ i 1).symm ▸ hl)⟩
    · have := hd hij
      rwa [onFun, ← hr, ← hr, disjoint_image_iff hp.injective] at this
    · refine hp.injective.image_injective (hX.trans ?_)
      rw [image_iUnion]
      exact iUnion_congr fun i => (hr i).symm

/-- A normal curve system is in normal position with respect to the triangles. -/
theorem isTriangleNormal_of_isNormalSystem {X : Set M.punctured} (h : T.IsNormalSystem X) :
    Export.IsTriangleNormal (idealTriangulation T) X := by
  refine isTriangleNormal_iff_faceArcs.2 fun f => ?_
  let E : ∀ m, T.EdgeChart (T.side f m) := fun m => (T.exists_edgeChart _).some
  obtain ⟨D, hD⟩ := exists_straightDisc_charts E
  obtain ⟨n, γ, hγ, hd, hcov⟩ := h.exists_arcs f
  obtain ⟨u, hu, hud, hus, hX⟩ := D.exists_discArcs E hD h.isCompact.isClosed
    (fun m => h.exists_graph _ (E m)) hγ hd hcov
  have hb : ∀ i, MapsTo (u i) (Icc 0 1) (Metric.closedBall 0 1) := fun i t ht =>
    (hX.subset (mem_iUnion.2 ⟨i, mem_image_of_mem _ ht⟩)).1
  refine ⟨n, fun i => D.toFun ∘ u i, fun i => ⟨D.continuousOn.comp (hu i).continuousOn (hb i),
    D.injOn.comp (hu i).injOn (hb i), fun t ht =>
      D.image_ball ▸ mem_image_of_mem _ ((hu i).mapsTo ht), hus i⟩, fun i j hij => ?_, ?_⟩
  · simp only [onFun, image_comp]
    exact (hud hij).image D.injOn (hb i).image_subset (hb j).image_subset
  · simp only [image_comp, ← image_iUnion]
    rw [hX, ← D.image_closedBall, ← image_inter_preimage]
    rfl

/-- A continuous bijection of the open unit interval goes to different ends at the two ends. -/
theorem exists_tendsto_ends {ρ : ℝ → ℝ} (hc : ContinuousOn ρ (Ioo 0 1)) (hi : InjOn ρ (Ioo 0 1))
    (him : ρ '' Ioo 0 1 = Ioo 0 1) :
    ∃ a b : ℝ, (a = 0 ∧ b = 1 ∨ a = 1 ∧ b = 0) ∧ Tendsto ρ (𝓝[>] 0) (𝓝 a) ∧
      Tendsto ρ (𝓝[<] 1) (𝓝 b) := by
  have hne : (Ioo (0 : ℝ) 1).Nonempty := nonempty_Ioo.2 zero_lt_one
  have hb : BddBelow (ρ '' Ioo 0 1) := him.symm ▸ bddBelow_Ioo
  have ha : BddAbove (ρ '' Ioo 0 1) := him.symm ▸ bddAbove_Ioo
  have hinf : sInf (ρ '' Ioo 0 1) = 0 := him.symm ▸ csInf_Ioo zero_lt_one
  have hsup : sSup (ρ '' Ioo 0 1) = 1 := him.symm ▸ csSup_Ioo zero_lt_one
  rcases hc.strictMonoOn_of_injOn_Ioo zero_lt_one hi with h | h
  · have h₀ := h.monotoneOn.tendsto_nhdsWithin_Ioo_right hne hb
    have h₁ := h.monotoneOn.tendsto_nhdsWithin_Ioo_left hne ha
    rw [hinf] at h₀
    rw [hsup] at h₁
    exact ⟨0, 1, .inl ⟨rfl, rfl⟩, h₀, h₁⟩
  · have h₀ := h.antitoneOn.tendsto_nhdsWithin_Ioo_right hne ha
    have h₁ := h.antitoneOn.tendsto_nhdsWithin_Ioo_left hne hb
    rw [hsup] at h₀
    rw [hinf] at h₁
    exact ⟨1, 0, .inr ⟨rfl, rfl⟩, h₀, h₁⟩

/-- Two decompositions of one set into disjoint open arcs have the same arcs: read in the parameter
of an arc of the first, an arc of the second is a bijection of the open unit interval. -/
theorem exists_arcParameter {X : Type*} [TopologicalSpace X] [T2Space X] {N n : ℕ}
    {u : Fin N → ℝ → X} (hu : ∀ j, ContinuousOn (u j) (Icc 0 1)) (hui : ∀ j, InjOn (u j) (Icc 0 1))
    (hud : Pairwise (Disjoint on fun j => u j '' Icc 0 1)) {w : Fin n → ℝ → X}
    (hw : ∀ i, ContinuousOn (w i) (Ioo 0 1)) (hwi : ∀ i, InjOn (w i) (Ioo 0 1))
    (hwd : Pairwise (Disjoint on fun i => w i '' Ioo 0 1))
    (h : ⋃ i, w i '' Ioo 0 1 = ⋃ j, u j '' Ioo 0 1) (i : Fin n) :
    ∃ (j : Fin N) (ρ : ℝ → ℝ), ContinuousOn ρ (Ioo 0 1) ∧ InjOn ρ (Ioo 0 1) ∧
      ρ '' Ioo 0 1 = Ioo 0 1 ∧ ∀ t ∈ Ioo (0 : ℝ) 1, u j (ρ t) = w i t := by
  have hex : ∀ i, ∃ (j : Fin N) (ρ : ℝ → ℝ), ContinuousOn ρ (Ioo 0 1) ∧
      MapsTo ρ (Ioo 0 1) (Ioo 0 1) ∧ ∀ t ∈ Ioo (0 : ℝ) 1, u j (ρ t) = w i t := fun i => by
    have h₀ : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := by norm_num
    obtain ⟨j, hj⟩ := mem_iUnion.1 (h.subset (mem_iUnion.2 ⟨i, mem_image_of_mem _ h₀⟩))
    have hsub := subset_of_isPreconnected (c := fun j => u j '' Icc 0 1)
      (fun j => isPreconnected_Icc.image _ (hu j))
      (fun j => (isCompact_Icc.image_of_continuousOn (hu j)).isClosed) hud
      (isPreconnected_Ioo.image _ (hw i)) ((subset_iUnion (fun i => w i '' Ioo 0 1) i).trans
        (h.subset.trans (iUnion_mono fun j => image_mono Ioo_subset_Icc_self)))
      (mem_image_of_mem _ h₀) (image_mono Ioo_subset_Icc_self hj)
    refine ⟨j, invFunOn (u j) (Icc 0 1) ∘ w i, (Canon.continuousOn_invFunOn isCompact_Icc (hu j)
      (hui j)).comp (hw i) (mapsTo_iff_image_subset.2 hsub), fun t ht => ?_, fun t ht =>
        invFunOn_eq (hsub (mem_image_of_mem _ ht))⟩
    obtain ⟨j', s, hs, hst⟩ := mem_iUnion.1 (h.subset (mem_iUnion.2 ⟨i, mem_image_of_mem _ ht⟩))
    obtain rfl : j' = j := by_contra fun hne => (hud hne).notMem_of_mem_left
      (mem_image_of_mem _ (Ioo_subset_Icc_self hs)) (hst ▸ hsub (mem_image_of_mem _ ht))
    rwa [comp_apply, ← hst, (hui j').leftInvOn_invFunOn (Ioo_subset_Icc_self hs)]
  choose J ρ hρc hρm hρ using hex
  have hρi : ∀ i, InjOn (ρ i) (Ioo 0 1) := fun i s hs t ht e =>
    hwi i hs ht (by rw [← hρ i s hs, e, hρ i t ht])
  have hρo : ∀ i, IsOpen (ρ i '' Ioo 0 1) := fun i =>
    Canon.isOpen_image_of_continuousOn_injOn isOpen_Ioo (hρc i) (hρi i)
  refine ⟨J i, ρ i, hρc i, hρi i, (hρm i).image_subset.antisymm ?_, hρ i⟩
  -- the other arcs of the second kind on this arc would split the interval
  refine isPreconnected_Ioo.subset_left_of_subset_union (hρo i)
    (isOpen_biUnion fun i' (_ : i' ≠ i ∧ J i' = J i) => hρo i') (disjoint_left.2 ?_)
    (fun s hs => ?_) ⟨ρ i (1 / 2), hρm i (by norm_num), mem_image_of_mem _ (by norm_num)⟩
  · rintro _ ⟨t, ht, rfl⟩ hs
    obtain ⟨i', ⟨hne, hJ⟩, t', ht', e⟩ := mem_iUnion₂.1 hs
    exact (hwd hne).notMem_of_mem_left (mem_image_of_mem _ ht')
      ⟨t, ht, by rw [← hρ i t ht, ← hρ i' t' ht', hJ, e]⟩
  · obtain ⟨i', t, ht, e⟩ := mem_iUnion.1 (h.superset (mem_iUnion.2 ⟨J i, mem_image_of_mem _ hs⟩))
    have hJ : J i' = J i := by_contra fun hne => (hud hne).notMem_of_mem_left
      (mem_image_of_mem _ (Ioo_subset_Icc_self (hρm i' ht)))
      ⟨s, Ioo_subset_Icc_self hs, by rw [← e, hρ i' t ht]⟩
    have hs' : ρ i' t = s := hui (J i) (Ioo_subset_Icc_self (hρm i' ht)) (Ioo_subset_Icc_self hs)
      (by rw [← hJ, hρ i' t ht, e, hJ])
    by_cases hi : i' = i
    · subst hi
      exact .inl ⟨t, ht, hs'⟩
    · exact .inr (mem_iUnion₂.2 ⟨i', ⟨hi, hJ⟩, t, ht, hs'⟩)

/-- A set in normal position with respect to the triangles is compact. -/
theorem isCompact_of_isTriangleNormal {X : Set M.punctured}
    (h : Export.IsTriangleNormal (idealTriangulation T) X) : IsCompact X := by
  choose N u hu hd hX using isTriangleNormal_iff_faceArcs.1 h
  have e : Subtype.val '' X = ⋃ f, T.face f '' ⋃ i, u f i '' Icc 0 1 := by
    ext x
    simp only [mem_iUnion, ← hX]
    constructor
    · rintro hx
      obtain ⟨f, z, hz, rfl⟩ := T.exists_face_eq x
      exact ⟨f, z, ⟨hz, hx⟩, rfl⟩
    · rintro ⟨f, z, hz, rfl⟩
      exact hz.2
  rw [Subtype.isCompact_iff, e]
  exact isCompact_iUnion fun f => (isCompact_iUnion fun i =>
    isCompact_Icc.image_of_continuousOn (hu f i).continuousOn).image_of_continuousOn
      ((T.face_continuousOn f).mono
        (iUnion_subset fun i => (hu f i).mapsTo_stdTriangle.image_subset))

/-- A set in normal position with respect to the triangles has finitely many points on each
edge. -/
theorem finite_inter_of_isTriangleNormal {X : Set M.punctured}
    (h : Export.IsTriangleNormal (idealTriangulation T) X) (e : Fin T.numEdges) :
    (Subtype.val '' X ∩ (T.edge e).inner).Finite := by
  obtain ⟨p, rfl⟩ : ∃ p : Fin T.numFaces × Fin 3, T.side p.1 p.2 = e := T.exists_side_eq e
  obtain ⟨N, u, hu, -, hX⟩ := isTriangleNormal_iff_faceArcs.1 h p.1
  refine (finite_iUnion fun i => ((finite_singleton (u i 1)).insert (u i 0)).image
    (T.face p.1)).subset fun x ⟨hx, he⟩ => ?_
  obtain ⟨z, hz, rfl⟩ := (T.face_side p.1 p.2).surjOn he
  obtain ⟨i, t, ht, rfl⟩ := mem_iUnion.1 (hX.subset ⟨Canon.stdTriangleSide_subset _ hz, hx⟩)
  refine mem_iUnion.2 ⟨i, mem_image_of_mem _ ?_⟩
  rcases eq_endpoints_or_mem_Ioo_of_mem_Icc ht with rfl | rfl | ht'
  · exact .inl rfl
  · exact .inr rfl
  · exact absurd ((hu i).mapsTo ht') ((Canon.disjoint_side_interior _).notMem_of_mem_left hz)

/-- If a set in normal position with respect to the triangles consists in a face of disjoint arcs,
each of them runs from one side to another. -/
theorem exists_sides_of_isTriangleNormal {X : Set M.punctured}
    (h : Export.IsTriangleNormal (idealTriangulation T) X) {n : ℕ} {γ : Fin n → ℝ → M.punctured}
    (hγ : ∀ i, ContinuousOn (γ i) (Icc 0 1)) (hγi : ∀ i, InjOn (γ i) (Ioo 0 1))
    (hγd : Pairwise (Disjoint on fun i => γ i '' Ioo 0 1))
    (hγX : ⋃ i, γ i '' Ioo 0 1 = X ∩ {x : M.punctured | (x : M.carrier) ∈ T.openFace f})
    (i : Fin n) :
    ∃ k l, k ≠ l ∧ (γ i 0 : M.carrier) ∈ (T.edge (T.side f k)).inner ∧
      (γ i 1 : M.carrier) ∈ (T.edge (T.side f l)).inner ∧
      (∀ᶠ t in 𝓝[>] (0 : ℝ), (γ i t : M.carrier) ∈ T.face f '' Canon.stdTriangleSector k) ∧
      ∀ᶠ t in 𝓝[<] (1 : ℝ), (γ i t : M.carrier) ∈ T.face f '' Canon.stdTriangleSector l := by
  obtain ⟨N, u, hu, hd, hX⟩ := isTriangleNormal_iff_faceArcs.1 h f
  have hγc : ∀ i, ContinuousOn (fun t => (γ i t : M.carrier)) (Icc 0 1) := fun i =>
    continuous_subtype_val.comp_continuousOn (hγ i)
  have hγf : ∀ i, ∀ t ∈ Ioo (0 : ℝ) 1, γ i t ∈ X ∧ (γ i t : M.carrier) ∈ T.openFace f :=
    fun i t ht => hγX.subset (mem_iUnion.2 ⟨i, mem_image_of_mem _ ht⟩)
  have hex : ∀ i, ∃ w : ℝ → Canon.EuclideanPlane, ContinuousOn w (Ioo 0 1) ∧
      ∀ t ∈ Ioo (0 : ℝ) 1, w t ∈ Canon.stdTriangleInterior ∧ T.face f (w t) = γ i t := fun i => by
    obtain ⟨f', w, hw, hwt⟩ := T.exists_openTriangle_lift ((hγc i).mono Ioo_subset_Icc_self)
      zero_lt_one fun t ht => (T.disjoint_openFace_skeleton f).notMem_of_mem_left (hγf i t ht).2
    obtain rfl : f' = f := by
      by_contra hne
      have ht : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := by norm_num
      exact (T.face_disjoint hne).notMem_of_mem_left ⟨_, hwt _ ht⟩ (hγf i _ ht).2
    exact ⟨w, hw, hwt⟩
  choose w hw hwt using hex
  have hwe : ∀ {i i' s t}, s ∈ Ioo (0 : ℝ) 1 → t ∈ Ioo (0 : ℝ) 1 → w i s = w i' t →
      γ i s = γ i' t := fun {i i' s t} hs ht e =>
    Subtype.ext (by rw [← (hwt i s hs).2, e, (hwt i' t ht).2])
  have hwu : ⋃ i, w i '' Ioo 0 1 = ⋃ j, u j '' Ioo 0 1 := by
    refine Subset.antisymm (iUnion_subset fun i => ?_) (iUnion_subset fun j => ?_)
    · rintro _ ⟨t, ht, rfl⟩
      obtain ⟨hi, he⟩ := hwt i t ht
      obtain ⟨j, s, hs, e⟩ := mem_iUnion.1 (hX.subset
        ⟨Canon.stdTriangleInterior_subset hi, _, (hγf i t ht).1, he.symm⟩)
      refine mem_iUnion.2 ⟨j, s, ?_, e⟩
      obtain ⟨k, l, -, h0, h1⟩ := (hu j).exists_sides
      rcases eq_endpoints_or_mem_Ioo_of_mem_Icc hs with rfl | rfl | hs
      · exact absurd (e ▸ hi) ((Canon.disjoint_side_interior k).notMem_of_mem_left h0)
      · exact absurd (e ▸ hi) ((Canon.disjoint_side_interior l).notMem_of_mem_left h1)
      · exact hs
    · rintro _ ⟨s, hs, rfl⟩
      have hi := (hu j).mapsTo hs
      obtain ⟨-, x, hx, hxs⟩ := hX.superset
        (mem_iUnion.2 ⟨j, mem_image_of_mem _ (Ioo_subset_Icc_self hs)⟩)
      obtain ⟨i, t, ht, rfl⟩ := mem_iUnion.1 (hγX.superset
        ⟨hx, show (x : M.carrier) ∈ T.openFace f from hxs ▸ ⟨_, hi, rfl⟩⟩)
      exact mem_iUnion.2 ⟨i, t, ht, T.face_injOn f (hwt i t ht).1 hi ((hwt i t ht).2.trans hxs)⟩
  obtain ⟨j, ρ, hρc, hρi, hρm, hρ⟩ := exists_arcParameter (fun j => (hu j).continuousOn)
    (fun j => (hu j).injOn) hd hw (fun i s hs t ht e => hγi i hs ht (hwe hs ht e))
    (fun i i' hne => disjoint_left.2 fun x ⟨s, hs, e⟩ ⟨t, ht, e'⟩ =>
      (hγd hne).notMem_of_mem_left (mem_image_of_mem _ hs)
        ⟨t, ht, hwe ht hs (e'.trans e.symm)⟩) hwu i
  -- an end of the arc on a side
  have key : ∀ {t₀ a : ℝ} {F : Filter ℝ} [F.NeBot] {m}, t₀ ∈ Icc (0 : ℝ) 1 → F ≤ 𝓝 t₀ →
      Ioo (0 : ℝ) 1 ∈ F → a ∈ Icc (0 : ℝ) 1 → Tendsto ρ F (𝓝 a) → u j a ∈ Canon.stdTriangleSide m →
      (γ i t₀ : M.carrier) ∈ (T.edge (T.side f m)).inner ∧
        ∀ᶠ t in F, (γ i t : M.carrier) ∈ T.face f '' Canon.stdTriangleSector m := by
    intro t₀ a F _ m ht₀ hF hI ha hρa hm
    have hρI : ∀ᶠ t in F, ρ t ∈ Icc (0 : ℝ) 1 := mem_of_superset hI fun t ht =>
      Ioo_subset_Icc_self (hρm.subset (mem_image_of_mem _ ht))
    have hwa : Tendsto (w i) F (𝓝 (u j a)) :=
      (((hu j).continuousOn a ha).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨hρa, hρI⟩)).congr'
        (mem_of_superset hI hρ)
    refine ⟨?_, ?_⟩
    · have h₁ : Tendsto (fun t => (γ i t : M.carrier)) F (𝓝 (T.face f (u j a))) :=
        ((T.face_continuousOn f _ ((hu j).mapsTo_stdTriangle ha)).tendsto.comp
          (tendsto_nhdsWithin_iff.2 ⟨hwa, mem_of_superset hI fun t ht =>
            Canon.stdTriangleInterior_subset (hwt i t ht).1⟩)).congr'
          (mem_of_superset hI fun t ht => (hwt i t ht).2)
      rw [tendsto_nhds_unique ((hγc i t₀ ht₀).tendsto.mono_left (le_inf hF (le_principal_iff.2
        (mem_of_superset hI Ioo_subset_Icc_self)))) h₁]
      exact (T.face_side f m).mapsTo hm
    · filter_upwards [hwa.eventually (eventually_mem_stdTriangleSector hm), hI] with t ht htI
      exact ⟨w i t, ht (hwt i t htI).1, (hwt i t htI).2⟩
  obtain ⟨a, b, hab, ha, hb⟩ := exists_tendsto_ends hρc hρi hρm
  obtain ⟨k, l, hkl, hk, hl⟩ : ∃ k l, k ≠ l ∧ u j a ∈ Canon.stdTriangleSide k ∧
      u j b ∈ Canon.stdTriangleSide l := by
    obtain ⟨k, l, hkl, h0, h1⟩ := (hu j).exists_sides
    rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    exacts [⟨k, l, hkl, h0, h1⟩, ⟨l, k, hkl.symm, h1, h0⟩]
  obtain ⟨hk₁, hk₂⟩ := key (left_mem_Icc.2 zero_le_one) nhdsWithin_le_nhds
    (Ioo_mem_nhdsGT zero_lt_one) (by rcases hab with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> simp) ha hk
  obtain ⟨hl₁, hl₂⟩ := key (right_mem_Icc.2 zero_le_one) nhdsWithin_le_nhds
    (Ioo_mem_nhdsLT zero_lt_one) (by rcases hab with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> simp) hb hl
  exact ⟨k, l, hkl, hk₁, hl₁, hk₂, hl₂⟩

/-- **Normal curve systems.**  A subset of a triangulated marked surface is a normal curve system
exactly when it is in normal position with respect to the triangles and smooth: near each of its
points on an edge it is the graph of a smooth function of the height over the edge, and in each
open face it consists of disjoint simple arcs that are smooth and immersed up to their ends. -/
theorem isNormalSystem_iff_isTriangleNormal {X : Set M.punctured} :
    T.IsNormalSystem X ↔ Export.IsTriangleNormal (idealTriangulation T) X ∧
      (∀ e (E : T.EdgeChart e) (x : ℝ), E.toFun (x, 0) ∈ X →
        ∃ (g : ℝ → ℝ) (W : Set ℝ), IsOpen W ∧ (0 : ℝ) ∈ W ∧ ContDiffOn ℝ ∞ g W ∧ g 0 = x ∧
          ∀ᶠ z in 𝓝[univ ×ˢ E.heights] (x, 0), (E.toFun z ∈ X ↔ z.1 = g z.2)) ∧
      ∀ f, ∃ (n : ℕ) (γ : Fin n → ℝ → M.punctured),
        (∀ i, ContMDiffOn 𝓘(ℝ) (𝓡∂ 2) ∞ (γ i) (Icc 0 1) ∧
          (∀ t ∈ Icc (0 : ℝ) 1, mfderivWithin 𝓘(ℝ) (𝓡∂ 2) (γ i) (Icc 0 1) t (1 : ℝ) ≠ 0) ∧
          InjOn (γ i) (Ioo 0 1)) ∧
        Pairwise (Disjoint on fun i => γ i '' Ioo 0 1) ∧
        ⋃ i, γ i '' Ioo 0 1 = X ∩ {x : M.punctured | (x : M.carrier) ∈ T.openFace f} := by
  refine ⟨fun h => ⟨isTriangleNormal_of_isNormalSystem h, h.exists_graph, fun f => ?_⟩,
    fun ⟨h, hg, ha⟩ => ⟨isCompact_of_isTriangleNormal h, finite_inter_of_isTriangleNormal h, hg,
      fun f => ?_⟩⟩
  · obtain ⟨n, γ, hγ, hd, hX⟩ := h.exists_arcs f
    exact ⟨n, γ, fun i => ⟨(hγ i).contMDiffOn, (hγ i).velocity_ne, (hγ i).injOn⟩, hd, hX⟩
  · obtain ⟨n, γ, hγ, hd, hX⟩ := ha f
    exact ⟨n, γ, fun i => ⟨(hγ i).1, (hγ i).2.1, fun t ht =>
      (hX.subset (mem_iUnion.2 ⟨i, mem_image_of_mem _ ht⟩)).2, (hγ i).2.2,
      exists_sides_of_isTriangleNormal h (fun i => (hγ i).1.continuousOn) (fun i => (hγ i).2.2) hd
        hX i⟩, hd, hX⟩

end Published3.Links
