/-
Paths that avoid the excluded points of a triangulated collapsed manifold.
-/
import Canon.Lemmas.StatementNotions.CollapseLifts
import Canon.Lemmas.StatementNotions.Ptolemy.ExcludedPoints
import Canon.Lemmas.StatementNotions.Ptolemy.PuncturedInterior
import Canon.Lemmas.StatementNotions.Ptolemy.SmallLoops

/-!
# Avoiding the excluded points

For a finite ordered gluing and a homeomorphism onto a compact 3-manifold with collapsed boundary
the excluded points are finitely many and their complement maps onto the interior less finitely
many points.  Points of one tetrahedron off them are joined in it off them, and every face has a
point off them; so every class of paths of the complement of the vertices between points off them
has a path off them, and classes of paths of the manifold come from the complement of the excluded
points.

## Main results

* `TetrahedralGluing.exists_map_inclExcluded_eq`: paths off the vertices avoid the excluded
  points up to homotopy.
* `TetrahedralGluing.exists_map_complementMap_excluded_eq`,
  `TetrahedralGluing.exists_transport_complementMap_excluded_eq`: the manifold and the complement
  of the excluded points.
-/

noncomputable section

open Set Filter Topology
open scoped Manifold unitInterval

universe u v w

namespace TetrahedralGluing

/-- A class of paths at the end of two composites can be cancelled. -/
private theorem trans_right_cancel {Z : Type*} [TopologicalSpace Z] {a b c : Z}
    {P Q : Path.Homotopic.Quotient a b} {R : Path.Homotopic.Quotient b c}
    (h : P.trans R = Q.trans R) : P = Q := by
  simpa [Path.Homotopic.Quotient.trans_assoc] using congrArg (fun v => v.trans R.symm) h

variable {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M] {τ : Type v}
  (g : TetrahedralGluing τ) (h : g.space ≃ₜ BoundaryCollapse M)

theorem isClosed_excludedPoints : IsClosed (g.excludedPoints h) :=
  (isClosed_of_subset_idealVertices subset_rfl).union
    ((isOpen_compl_iff.1 BoundaryCollapse.isOpen_compl_conePoints).preimage h.continuous)

theorem finite_excludedPoints [Finite τ] [CompactSpace M] [IsManifold (𝓡∂ 3) 1 M] :
    (g.excludedPoints h).Finite :=
  (finite_range _).union (Ptolemy.finite_conePoints.preimage h.injective.injOn)

/-- The complement of the excluded points maps onto the interior less the vertices over it. -/
theorem range_excludedMap : range (g.excludedMap h) = ((𝓡∂ 3).boundary M ∪
    ((fun x => h.symm (Quot.mk _ x : BoundaryCollapse M)) ⁻¹' g.idealVertices \
      (𝓡∂ 3).boundary M))ᶜ := by
  rw [show (g.excludedMap h : _ → M) = Subtype.val ∘ g.excludedComplementHomeo h from rfl,
    (g.excludedComplementHomeo h).surjective.range_comp, Subtype.range_coe, union_sdiff_self,
    compl_union]
  rfl

section Compact

variable [Finite τ] [T2Space M] [CompactSpace M]

/-- Every class of paths of the manifold between image points comes from the complement of the
excluded points. -/
theorem exists_map_complementMap_excluded_eq (p q : ↥(g.excludedPoints h)ᶜ)
    (η : Path.Homotopic.Quotient (g.excludedMap h p) (g.excludedMap h q)) :
    ∃ γ : Path p q, Path.Homotopic.Quotient.mk (γ.map (g.excludedMap h).continuous) = η :=
  Manifold.exists_map_eq_of_puncturedInterior (g.isEmbedding_excludedMap h)
    (g.range_excludedMap h) (g.finite_interior_vertices h) (fun _ hx => hx.2) p q η

/-- A path transport off the excluded points extends to the manifold. -/
theorem exists_transport_complementMap_excluded_eq {K : Type w} [Group K]
    (P : PathTransport ↥(g.excludedPoints h)ᶜ K) :
    ∃ T : PathTransport M K, ∀ {p q : ↥(g.excludedPoints h)ᶜ} (γ : Path p q),
      T.toFun (γ.map (g.excludedMap h).continuous) = P.toFun γ :=
  Manifold.exists_transport_eq_of_puncturedInterior (g.isEmbedding_excludedMap h)
    (g.range_excludedMap h) (g.finite_interior_vertices h) (fun _ hx => hx.2) P

variable [IsManifold (𝓡∂ 3) 1 M]

omit [Finite τ] [T2Space M] in
/-- Two points of one tetrahedron off the excluded points are joined in it off them. -/
theorem exists_path_avoid (x y : IdealPoint τ) (hxy : x.1.1 = y.1.1)
    (hx : (g.idealMk x).1 ∉ g.excludedPoints h) (hy : (g.idealMk y).1 ∉ g.excludedPoints h) :
    ∃ Γ : Path x y, ∀ s, (Γ s).1.1 = x.1.1 ∧ (g.idealMk (Γ s)).1 ∉ g.excludedPoints h := by
  classical
  set t := x.1.1
  let S : Set (IdealPoint τ) :=
    {z | z.1.1 = t ∧ (g.idealMk z).1 ∉ g.excludedPoints h}
  obtain ⟨F, f, -, hpre, hop, hne, -, -, hl, hF⟩ := Ptolemy.exists_openTetrahedron_lift g h t
  let toIdeal : ↥(Ptolemy.openTetrahedron \ F) → IdealPoint τ := fun z =>
    ⟨⟨t, ⟨Ptolemy.simplexPoint z, (Ptolemy.mem_domain_of_mem_openTetrahedron z.2.1).1⟩⟩,
      (Ptolemy.mem_domain_of_mem_openTetrahedron z.2.1).2⟩
  have htoIdeal : Continuous toIdeal :=
    Continuous.subtype_mk
      ((@continuous_sigmaMk τ (fun _ => ↥(stdSimplex ℝ (Fin 4))) _ t).comp
        ((Ptolemy.continuous_simplexPoint.comp continuous_subtype_val).subtype_mk
          fun z : ↥(Ptolemy.openTetrahedron \ F) =>
            (Ptolemy.mem_domain_of_mem_openTetrahedron z.2.1).1))
      fun z => (Ptolemy.mem_domain_of_mem_openTetrahedron z.2.1).2
  have hopenS : ∀ z, toIdeal z ∈ S := fun z => ⟨rfl, fun hc => hc.elim (g.idealMk _).2 fun hc => by
    obtain ⟨hb, hz, e⟩ := hl z z.2
    refine hb (BoundaryCollapse.preimage_conePoints.subset
      (show Quot.mk _ (f z) ∈ BoundaryCollapse.conePoints M from ?_))
    rw [e]
    exact hc⟩
  have hmid : ∀ {a b : IdealPoint τ}, a ∈ range toIdeal → b ∈ range toIdeal → JoinedIn S a b := by
    rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩
    have : PathConnectedSpace ↥(Ptolemy.openTetrahedron \ F) :=
      isPathConnected_iff_pathConnectedSpace.1
        ((hop.isConnected_iff_isPathConnected).1 ⟨hne, hpre⟩)
    exact ⟨(PathConnectedSpace.somePath a b).map htoIdeal, fun s => hopenS _⟩
  -- from a point towards the barycentre
  have hend : ∀ z ∈ S, ∃ q ∈ range toIdeal, JoinedIn S z q := by
    rintro z ⟨hzt, hz⟩
    let sg : Path z (centrePoint t) := segment z (centrePoint t) hzt
    have hS : {s : I | (g.idealMk (sg s)).1 ∉ g.excludedPoints h} ∈ 𝓝 (0 : I) :=
      ((g.isClosed_excludedPoints h).isOpen_compl.preimage (continuous_subtype_val.comp
        (g.continuous_idealMk.comp sg.continuous))).mem_nhds (by
          show (g.idealMk (sg 0)).1 ∉ g.excludedPoints h
          rwa [sg.source])
    obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 hS
    let ε : I := ⟨min (r / 2) 1, le_min (by linarith) zero_le_one, min_le_right _ _⟩
    have hsub : ∀ s ∈ uIcc 0 ε, sg s ∈ S := fun s hs => by
      rw [uIcc_of_le (show (0 : I) ≤ ε from ε.2.1)] at hs
      refine ⟨hzt, hball ?_⟩
      rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq]
      show |(s : ℝ) - 0| < r
      rw [sub_zero, abs_of_nonneg s.2.1]
      exact lt_of_le_of_lt (le_trans (show (s : ℝ) ≤ ε from hs.2) (min_le_left _ _))
        (half_lt_self hr)
    have hεpos : 0 < (ε : ℝ) := lt_min (half_pos hr) one_pos
    have hpos : ∀ i, 0 < (sg ε).coord i := fun i => by
      show 0 < (1 - (ε : ℝ)) * z.coord i + (ε : ℝ) * (centrePoint t).coord i
      exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.2 ε.2.2) (z.1.2.2.1 i))
        (mul_pos hεpos (show (0 : ℝ) < 1 / 4 by norm_num))
    let pt : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 fun i => (sg ε).coord i.succ
    have hpt : Ptolemy.simplexPoint pt = (sg ε).coord :=
      Ptolemy.simplexPoint_toLp (sg ε).1.2.2.2
    have hO : pt ∈ Ptolemy.openTetrahedron := fun i => by rw [hpt]; exact hpos i
    have hoff : (g.idealMk (sg ε)).1 ∉ g.excludedPoints h := (hsub ε right_mem_uIcc).2
    have hlift : Ptolemy.LiftsAt g h t (fun _ => g.excludedMap h ⟨_, hoff⟩) pt := by
      have hmem : Ptolemy.simplexPoint pt ∈ stdSimplex ℝ (Fin 4) := by
        rw [hpt]
        exact (sg ε).1.2.2
      have ept : (sg ε).1 = ⟨t, ⟨_, hmem⟩⟩ :=
        Sigma.ext hzt (heq_of_eq (Subtype.ext hpt.symm))
      refine ⟨hmem, (g.mk_excludedMap h ⟨_, hoff⟩).trans ?_⟩
      exact congrArg (fun p : Σ _ : τ, stdSimplex ℝ (Fin 4) => h (Quot.mk g.Glued p)) ept
    have hF' : pt ∉ F := hF pt hO (fun _ => g.excludedMap h ⟨_, hoff⟩)
      (g.notMem_boundary_excludedMap h ⟨_, hoff⟩) hlift
    refine ⟨sg ε, ⟨⟨pt, hO, hF'⟩, IdealPoint.ext hzt.symm hpt⟩, ?_⟩
    exact ⟨(sg.subpath 0 ε).cast sg.source.symm rfl, fun s => by
      obtain ⟨s', hs', e⟩ : sg.subpath 0 ε s ∈ sg '' uIcc 0 ε := by
        rw [← Path.range_subpath]; exact mem_range_self s
      exact e ▸ hsub s' hs'⟩
  obtain ⟨q, hq, hxq⟩ := hend x ⟨rfl, hx⟩
  obtain ⟨q', hq', hyq⟩ := hend y ⟨hxy.symm, hy⟩
  obtain ⟨Γ, hΓ⟩ := (hxq.trans (hmid hq hq')).trans hyq.symm
  exact ⟨Γ, hΓ⟩

omit [T2Space M] in
/-- Every face has a point inside it off the excluded points, with its mate. -/
theorem exists_facePoint_avoid (f : τ × Fin 4) :
    ∃ y y' : IdealPoint τ, y.1.1 = f.1 ∧ y'.1.1 = (g.partner f).1 ∧ y.coord f.2 = 0 ∧
      (∀ c, y'.coord (g.vertexMap f c) = y.coord c) ∧ g.idealMk y' = g.idealMk y ∧
      (g.idealMk y).1 ∉ g.excludedPoints h ∧ ∀ c, c ≠ f.2 → 1 / 6 < y.coord c := by
  classical
  obtain ⟨b, d, hb, hd, hbd⟩ : ∃ b d : Fin 4, b ≠ f.2 ∧ d ≠ f.2 ∧ b ≠ d :=
    (by decide : ∀ a : Fin 4, ∃ b d : Fin 4, b ≠ a ∧ d ≠ a ∧ b ≠ d) f.2
  -- a segment inside the face
  let x : Ioo (-(1 / 8) : ℝ) (1 / 8) → Fin 4 → ℝ := fun s c =>
    if c = f.2 then 0 else if c = b then 1 / 3 + s else if c = d then 1 / 3 - s else 1 / 3
  have hx6 : ∀ s c, c ≠ f.2 → 1 / 6 < x s c := fun s c hc => by
    have := s.2.1; have := s.2.2
    simp only [x, if_neg hc]
    split_ifs <;> linarith
  have hx0 : ∀ s c, c ≠ f.2 → 0 < x s c := fun s c hc => lt_trans (by norm_num) (hx6 s c hc)
  have hsum : ∀ s, ∑ c, x s c = 1 := fun s => by
    have e : ∀ c, x s c = (1 / 3 - if c = f.2 then 1 / 3 else 0) +
        ((if c = b then (s : ℝ) else 0) - if c = d then (s : ℝ) else 0) := fun c => by
      simp only [x]
      rcases eq_or_ne c f.2 with rfl | hc
      · simp [hb.symm, hd.symm]
      · rcases eq_or_ne c b with rfl | hcb
        · simp [hc, hbd]
        · rcases eq_or_ne c d with rfl | hcd
          · simp [hc, hcb, sub_eq_add_neg]
          · simp [hc, hcb, hcd]
    simp only [e, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_ite_eq',
      Finset.mem_univ, if_true, sub_self, add_zero, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin]
    norm_num
  have hne : ∀ s c, x s c ≠ 1 := fun s c => by
    have := s.2.1; have := s.2.2
    simp only [x]
    split_ifs <;> linarith
  let pt : Ioo (-(1 / 8) : ℝ) (1 / 8) → IdealPoint τ := fun s =>
    ⟨⟨f.1, ⟨x s, fun c => by
      rcases eq_or_ne c f.2 with rfl | hc
      · simp [x]
      · exact (hx0 s c hc).le, hsum s⟩⟩, hne s⟩
  have hinj : Function.Injective fun s => (g.idealMk (pt s)).1 := fun s s' e => by
    have h1 := eq_of_mk_eq_of_face (fun c => ⟨fun h0 => by_contra fun hc =>
      (hx0 s c hc).ne' h0, fun hc => by subst hc; exact if_pos rfl⟩)
      (show x s' f.2 = 0 from if_pos rfl) e
    have h2 : x s b = x s' b := congrArg (fun p : stdSimplex ℝ (Fin 4) => p.1 b) h1
    simp only [x, if_neg hb, if_true] at h2
    exact Subtype.ext (add_left_cancel h2)
  have : Infinite (Ioo (-(1 / 8) : ℝ) (1 / 8)) :=
    (Ioo_infinite (by norm_num)).to_subtype
  obtain ⟨s, hs⟩ : ∃ s, (g.idealMk (pt s)).1 ∉ g.excludedPoints h := by
    by_contra! hall
    exact (g.finite_excludedPoints h).not_infinite
      (Set.infinite_of_injective_forall_mem hinj hall)
  let y' : IdealPoint τ := ⟨⟨(g.partner f).1, relabelPoint (g.vertexMap f)⁻¹ (pt s).1.2⟩,
    fun c => hne s ((g.vertexMap f).symm c)⟩
  have hc : ∀ c, y'.coord (g.vertexMap f c) = (pt s).coord c := fun c =>
    congrArg (pt s).coord ((g.vertexMap f).symm_apply_apply c)
  have hy : (pt s).coord f.2 = 0 := by simp [pt, x, IdealPoint.coord]
  exact ⟨pt s, y', rfl, rfl, hy, hc, (Subtype.ext (Quot.sound ⟨f.2, hy, rfl, hc⟩)).symm, hs, hx6 s⟩

omit [T2Space M] in
/-- Every class of paths of the complement of the vertices between points off the excluded points
has a path off them. -/
theorem exists_map_inclExcluded_eq (hord : g.IsOrdered) (z w : ↥(g.excludedPoints h)ᶜ)
    (η : Path.Homotopic.Quotient (g.inclExcluded h z) (g.inclExcluded h w)) :
    ∃ γ : Path z w, Path.Homotopic.Quotient.mk (γ.map (g.inclExcluded h).continuous) = η := by
  -- classes from `z` to a barycentre that avoid the excluded points up to the last segment
  let A : ∀ t, Path.Homotopic.Quotient (g.inclExcluded h z) (g.centre t) → Prop := fun t ξ =>
    ∀ (x : IdealPoint τ) (hxt : x.1.1 = t) (hx : (g.idealMk x).1 ∉ g.excludedPoints h),
      ∃ γ : Path z ⟨_, hx⟩, ξ = (Path.Homotopic.Quotient.mk
        (γ.map (g.inclExcluded h).continuous)).trans
          (Path.Homotopic.Quotient.mk (g.segmentPath x (centrePoint t) hxt))
  -- one point suffices
  have hA : ∀ t ξ (x : IdealPoint τ) (hxt : x.1.1 = t)
      (hx : (g.idealMk x).1 ∉ g.excludedPoints h) (γ : Path z ⟨_, hx⟩),
      ξ = (Path.Homotopic.Quotient.mk (γ.map (g.inclExcluded h).continuous)).trans
        (Path.Homotopic.Quotient.mk (g.segmentPath x (centrePoint t) hxt)) → A t ξ := by
    intro t ξ x hxt hx γ hξ y hyt hy
    obtain ⟨Γ, hΓ⟩ := g.exists_path_avoid h x y (hxt.trans hyt.symm) hx hy
    let Δ : Path (⟨_, hx⟩ : ↥(g.excludedPoints h)ᶜ) ⟨_, hy⟩ :=
      { toFun := fun s => ⟨(g.idealMk (Γ s)).1, (hΓ s).2⟩
        continuous_toFun := (continuous_subtype_val.comp
          (g.continuous_idealMk.comp Γ.continuous)).subtype_mk _
        source' := Subtype.ext (congrArg (fun w => (g.idealMk w).1) Γ.source)
        target' := Subtype.ext (congrArg (fun w => (g.idealMk w).1) Γ.target) }
    refine ⟨γ.trans Δ, ?_⟩
    rw [hξ, Path.map_trans, Path.Homotopic.Quotient.mk_trans]
    refine Eq.trans ?_ (Path.Homotopic.Quotient.trans_assoc _ _ _).symm
    refine congrArg _ ?_
    refine Eq.trans ?_ (Path.Homotopic.Quotient.mk_trans _ _)
    refine Path.Homotopic.Quotient.eq.2 (Path.Homotopic.trans ?_ (Path.Homotopic.hcomp
      (p₀ := g.segmentPath x y (hxt.trans hyt.symm)) (Path.Homotopic.map
        (homotopic_of_same_tetrahedron _ Γ (fun _ => rfl) fun s => (hΓ s).1)
          ⟨g.idealMk, g.continuous_idealMk⟩) (Path.Homotopic.refl _)))
    exact (g.segmentPath_trans (hxt.trans hyt.symm) hyt).symm
  have hinv : ∀ (f : τ × Fin 4) (ξ : Path.Homotopic.Quotient (g.inclExcluded h z) (g.centre f.1)),
      A (g.partner f).1 (ξ.trans (Path.Homotopic.Quotient.mk ((g.crossing f).map
        (ContinuousMap.id ↥(g.idealVerticesᶜ)).continuous))) = A f.1 ξ := by
    intro f ξ
    rw [show (g.crossing f).map (ContinuousMap.id ↥(g.idealVerticesᶜ)).continuous = g.crossing f
      from Path.ext rfl]
    obtain ⟨y, y', hyt, hyt', hy0, hyc, hyy, hy, -⟩ := g.exists_facePoint_avoid h f
    have hy' : (g.idealMk y').1 ∉ g.excludedPoints h := hyy ▸ hy
    have e : (⟨_, hy'⟩ : ↥(g.excludedPoints h)ᶜ) = ⟨_, hy⟩ :=
      Subtype.ext (congrArg (fun p : ↥(g.idealVerticesᶜ) => p.1) hyy)
    have key := (Path.Homotopic.Quotient.eq.2 (g.segmentPath_crossing hyt hyt' hy0 hyc hyy)).trans
      (Path.Homotopic.Quotient.mk_trans _ _)
    have hswap : ∀ γ : Path z ⟨_, hy⟩,
        (Path.Homotopic.Quotient.mk ((γ.cast rfl e).map (g.inclExcluded h).continuous)).trans
            (Path.Homotopic.Quotient.mk (g.segmentPath y' (centrePoint (g.partner f).1) hyt')) =
          ((Path.Homotopic.Quotient.mk (γ.map (g.inclExcluded h).continuous)).trans
            (Path.Homotopic.Quotient.mk (g.segmentPath y (centrePoint f.1) hyt))).trans
              (Path.Homotopic.Quotient.mk (g.crossing f)) := fun γ => by
      refine Eq.trans ?_ (Path.Homotopic.Quotient.trans_assoc _ _ _).symm
      refine Eq.trans ?_ (congrArg (fun v => Path.Homotopic.Quotient.trans
        (Path.Homotopic.Quotient.mk (γ.map (g.inclExcluded h).continuous)) v) key)
      exact quotient_cast_trans (Path.Homotopic.Quotient.mk (γ.map (g.inclExcluded h).continuous))
        _ hyy
    refine propext ⟨fun hξ => ?_, fun hξ => ?_⟩
    · obtain ⟨γ, hγ⟩ := hξ y' hyt' hy'
      refine hA f.1 ξ y hyt hy (γ.cast rfl e.symm) ?_
      have h1 := hswap (γ.cast rfl e.symm)
      rw [show (γ.cast rfl e.symm).cast rfl e = γ from Path.ext rfl, ← hγ] at h1
      exact trans_right_cancel h1
    · obtain ⟨γ, hγ⟩ := hξ y hyt hy
      refine hA _ _ y' hyt' hy' (γ.cast rfl e) ?_
      rw [hγ]
      exact (hswap γ).symm
  obtain ⟨x₀, hx₀⟩ := g.idealMk_surjective (g.inclExcluded h z)
  obtain ⟨x₁, hx₁⟩ := g.idealMk_surjective (g.inclExcluded h w)
  have hx₀' : (g.idealMk x₀).1 ∉ g.excludedPoints h := hx₀ ▸ z.2
  have hx₁' : (g.idealMk x₁).1 ∉ g.excludedPoints h := hx₁ ▸ w.2
  let ξ₀ : Path.Homotopic.Quotient (g.inclExcluded h z) (g.centre x₀.1.1) :=
    Path.Homotopic.Quotient.mk ((g.segmentPath x₀ (centrePoint x₀.1.1) rfl).cast hx₀.symm rfl)
  let ξ₁ : Path.Homotopic.Quotient (g.inclExcluded h z) (g.centre x₁.1.1) := η.trans
    (Path.Homotopic.Quotient.mk ((g.segmentPath x₁ (centrePoint x₁.1.1) rfl).cast hx₁.symm rfl))
  have h₀ : A x₀.1.1 ξ₀ := by
    refine hA _ _ x₀ rfl hx₀' ((Path.refl _).cast rfl
      (Subtype.ext (congrArg (fun p : ↥(g.idealVerticesᶜ) => p.1) hx₀))) ?_
    refine Eq.trans ?_ (quotient_cast_trans (Path.Homotopic.Quotient.refl (g.inclExcluded h z))
      (Path.Homotopic.Quotient.mk (g.segmentPath x₀ (centrePoint x₀.1.1) rfl)) hx₀).symm
    exact (Path.Homotopic.Quotient.refl_trans _).symm
  have h₁ : A x₁.1.1 ξ₁ := (g.eq_of_crossing_invariant (ι := ContinuousMap.id ↥(g.idealVerticesᶜ))
    hord
    (g.exists_nhds_loop_null_compl_idealVertices hord)
    (fun p q η => (Quotient.exists_rep η).imp fun a ha =>
      (congrArg Path.Homotopic.Quotient.mk (Path.ext rfl)).trans ha)
    A hinv x₀.1.1 x₁.1.1 ξ₀ ξ₁) ▸ h₀
  obtain ⟨γ, hγ⟩ := h₁ x₁ rfl hx₁'
  refine ⟨γ.cast rfl (Subtype.ext (congrArg (fun p : ↥(g.idealVerticesᶜ) => p.1) hx₁.symm)), ?_⟩
  refine (trans_right_cancel (hγ.trans ?_)).symm
  exact quotient_cast_trans (Path.Homotopic.Quotient.mk ((γ.cast rfl
      (Subtype.ext (congrArg (fun p : ↥(g.idealVerticesᶜ) => p.1) hx₁.symm))).map
        (g.inclExcluded h).continuous))
    (Path.Homotopic.Quotient.mk (g.segmentPath x₁ (centrePoint x₁.1.1) rfl)) hx₁

end Compact

end TetrahedralGluing

end
