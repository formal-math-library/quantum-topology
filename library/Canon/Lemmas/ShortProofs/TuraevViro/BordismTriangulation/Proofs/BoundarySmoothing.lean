/-
A smooth structure on a three-manifold adapted to a triangulation of its boundary.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.BordismTriangulation.Proofs.StackSmoothing
import Canon.Topology.ThreeManifold.Moise.Proofs.Boundary.HalfAtlas
import Canon.Topology.ThreeManifold.Moise.Proofs.Smoothing.SmoothTriangulation

/-!
# A smooth structure adapted to a triangulation of the boundary

A compact topological three-manifold has a smooth structure with boundary in which every simplex
of a given triangulation of the boundary is immersed smoothly up to its faces.

Route: the level one of the open collar extension carries the smooth structure of the triangulated
surface times the line, which extends over the extension; the manifold is the domain below it.

## Main results

* `ShortProofs.TuraevViroExtended.exists_smoothStructure_boundary`
-/

open Set Filter Topology Function
open scoped Manifold ContDiff

noncomputable section

namespace ShortProofs.TuraevViroExtended

section

variable {X : Type*} [TopologicalSpace X] {n : ℕ}

open Classical in
/-- The collar between the heights zero and two as the boundary times an interval. -/
def collarLevel (b₀ : Canon.manifoldBoundary n X) :
    OpenPartialHomeomorph (Canon.OpenCollarExtension n X) (Canon.manifoldBoundary n X × ℝ) where
  toFun z := (if h : z.1.1 ∈ Canon.manifoldBoundary n X then ⟨z.1.1, h⟩ else b₀, 1 - z.1.2)
  invFun w := ⟨((w.1 : X), max (1 - w.2) 0), Or.inr ⟨w.1.2, le_max_right _ _⟩⟩
  source := {z | z.1.2 ∈ Ioo (0 : ℝ) 2}
  target := univ ×ˢ Ioo (-1 : ℝ) 1
  map_source' := fun z (hz : z.1.2 ∈ Ioo (0 : ℝ) 2) =>
    ⟨mem_univ _, by show -1 < 1 - z.1.2; linarith [hz.2], by show 1 - z.1.2 < 1; linarith [hz.1]⟩
  map_target' := fun w hw => by
    show max (1 - w.2) 0 ∈ Ioo (0 : ℝ) 2
    rw [max_eq_left (by linarith [hw.2.2])]
    constructor <;> linarith [hw.2.1, hw.2.2]
  left_inv' := fun z (hz : z.1.2 ∈ Ioo (0 : ℝ) 2) => by
    refine Subtype.ext (Prod.ext ?_ ?_)
    · rw [dif_pos (z.2.elim (fun h => absurd h hz.1.ne') And.left)]
    · simp [hz.1.le]
  right_inv' := fun w hw => by
    refine Prod.ext ?_ ?_
    · simp [w.1.2]
    · show 1 - max (1 - w.2) 0 = w.2
      rw [max_eq_left (by linarith [hw.2.2])]
      ring
  open_source := isOpen_Ioo.preimage (continuous_snd.comp continuous_subtype_val)
  open_target := isOpen_univ.prod isOpen_Ioo
  continuousOn_toFun := by
    refine ContinuousOn.prodMk (IsInducing.subtypeVal.continuousOn_iff.2 ?_)
      (continuous_const.sub (continuous_snd.comp continuous_subtype_val)).continuousOn
    refine (continuous_fst.comp continuous_subtype_val).continuousOn.congr fun z hz => ?_
    simp [dif_pos (z.2.elim (fun h => absurd h hz.1.ne') And.left)]
  continuousOn_invFun := (((continuous_subtype_val.comp continuous_fst).prodMk
    ((continuous_const.sub continuous_snd).max continuous_const)).subtype_mk _).continuousOn

theorem collarLevel_eq (b₀ b₁ : Canon.manifoldBoundary n X) {z : Canon.OpenCollarExtension n X}
    (hz : z ∈ (collarLevel b₀).source) : collarLevel b₀ z = collarLevel b₁ z := by
  simp [collarLevel, dif_pos (z.2.elim (fun h => absurd h hz.1.ne') And.left)]

end

variable {X : Type} [TopologicalSpace X]

/-- **A smooth structure adapted to a triangulation of the boundary.** -/
theorem exists_smoothStructure_boundary [CompactSpace X]
    (hX : TopManifold.IsTopologicalManifold 3 X)
    (TY : TriangulationB (Canon.manifoldBoundary 3 X)) :
    ∃ cs : ChartedSpace (EuclideanHalfSpace 3) X,
      letI := cs
      IsManifold (𝓡∂ 3) ∞ X ∧
        ∀ s ∈ TY.faces, ∀ y : TY.complex.stdRealization,
          (y : Fin TY.numVertices → ℝ) ∈ AbstractSimplicialComplex.closedFace s →
          ∃ H : (Fin TY.numVertices → ℝ) → EuclideanSpace ℝ (Fin 3),
            ContDiffAt ℝ ∞ H y ∧
            (∀ v, (∀ i ∉ s, v i = 0) → ∑ i, v i = 0 → fderiv ℝ H y v = 0 → v = 0) ∧
            ∀ᶠ y' : TY.complex.stdRealization in 𝓝 y,
              (y' : Fin TY.numVertices → ℝ) ∈ AbstractSimplicialComplex.closedFace s →
                extChartAt (𝓡∂ 3) (TY.toHomeomorph y : X) (TY.toHomeomorph y' : X) = H y' := by
  classical
  have h := hX.toOther
  have := h.t2Space
  have := h.secondCountable
  have := h.locallyCompactSpace
  choose χ hχ using Canon.DehnLemma.hasPlaneCharts_manifoldBoundary h
  let : ChartedSpace (EuclideanSpace ℝ (Fin 2)) (Canon.manifoldBoundary 3 X) :=
    { atlas := range fun p => (χ p).trans
        Complex.orthonormalBasisOneI.repr.toHomeomorph.toOpenPartialHomeomorph
      chartAt := fun p => (χ p).trans
        Complex.orthonormalBasisOneI.repr.toHomeomorph.toOpenPartialHomeomorph
      mem_chart_source := fun p => ⟨hχ p, trivial⟩
      chart_mem_atlas := fun p => ⟨p, rfl⟩ }
  obtain ⟨cB, hcB, hlevel⟩ := exists_smoothStructure_stack TY
  let := cB
  let := Canon.OpenCollarExtension.chartedSpace h
  have : SecondCountableTopology (Canon.OpenCollarExtension 3 X) :=
    IsInducing.subtypeVal.secondCountableTopology
  have : LocallyCompactSpace (Canon.OpenCollarExtension 3 X) :=
    ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin 3)) _
  let P : Set (OpenPartialHomeomorph (Canon.OpenCollarExtension 3 X) (EuclideanSpace ℝ (Fin 3))) :=
    {e | ∃ b₀, ∃ φ ∈ cB.atlas, e = (collarLevel b₀).trans φ}
  have hP : Manifold3.SmoothlyRelated P P univ := by
    have key : ∀ (b b' : Canon.manifoldBoundary 3 X), ∀ φ ∈ cB.atlas, ∀ φ' ∈ cB.atlas,
        ∀ z, z ∈ ((collarLevel b).trans φ).source → z ∈ ((collarLevel b').trans φ').source →
        ContDiffAt ℝ ∞ ((collarLevel b').trans φ' ∘ ((collarLevel b).trans φ).symm)
          ((collarLevel b).trans φ z) := by
      intro b b' φ hφ φ' hφ' z hz hz'
      set w := collarLevel b z with hw
      have hw' : w ∈ φ'.source := by rw [hw, collarLevel_eq b b' hz.1]; exact hz'.2
      have hc : ContMDiffAt (𝓡 3) (𝓡 3) ∞ (φ' ∘ φ.symm) (φ w) :=
        (contMDiffAt_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas hφ')
          ((φ.left_inv hz.2).symm ▸ hw')).comp _
          (contMDiffAt_symm_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas hφ)
            (φ.map_source hz.2))
      refine (contMDiffAt_iff_contDiffAt.1 hc).congr_of_eventuallyEq ?_
      filter_upwards [((collarLevel b).trans φ).open_target.mem_nhds
        (((collarLevel b).trans φ).map_source hz)] with v hv
      show φ' (collarLevel b' ((collarLevel b).symm (φ.symm v))) = φ' (φ.symm v)
      rw [← collarLevel_eq b b' ((collarLevel b).map_target hv.2), (collarLevel b).right_inv hv.2]
    rintro _ ⟨b, φ, hφ, rfl⟩ _ ⟨b', φ', hφ', rfl⟩ z - hz hz'
    exact ⟨key b b' φ hφ φ' hφ' z hz hz', key b' b φ' hφ' φ hφ z hz' hz⟩
  let ht : Canon.OpenCollarExtension 3 X → ℝ := fun z => min z.1.2 (2 - z.1.2)
  have htc : Continuous ht := (continuous_snd.comp continuous_subtype_val).min
    (continuous_const.sub (continuous_snd.comp continuous_subtype_val))
  have hPcov : ∀ z, 0 < ht z → ∃ e ∈ P, z ∈ e.source := by
    intro z hz
    obtain ⟨h1, h2⟩ := lt_min_iff.1 hz
    have hb : z.1.1 ∈ Canon.manifoldBoundary 3 X :=
      z.2.elim (fun h0 => absurd h0 h1.ne') And.left
    exact ⟨_, ⟨⟨z.1.1, hb⟩, _, chart_mem_atlas _ _, rfl⟩, ⟨h1, by linarith⟩,
      mem_chart_source (EuclideanSpace ℝ (Fin 3)) _⟩
  obtain ⟨F, hF, hFcov, hPF⟩ := Manifold3.exists_smoothCharts_extend
    (fun z => ⟨chartAt (EuclideanSpace ℝ (Fin 3)) z, mem_chart_source _ z⟩) hP htc
    (show (0 : ℝ) < 1 / 2 by norm_num) hPcov
  obtain ⟨cM, hcM, hatlas⟩ := Manifold3.exists_chartedSpace_of_smoothCharts hF hFcov
  let := cM
  -- about a boundary point at height one, a chart of the surface times the line
  have hchart : ∀ p : Canon.manifoldBoundary 3 X, ∃ φ ∈ cB.atlas, (p, (0 : ℝ)) ∈ φ.source ∧
      ∃ e ∈ IsManifold.maximalAtlas (𝓡 3) ∞ (Canon.OpenCollarExtension 3 X),
        (∀ r ∈ e.source, e r = φ (collarLevel p r) ∧ (collarLevel p r) ∈ φ.source) ∧
        (∀ r ∈ e.source, r.1.2 ≤ 1 ↔ 0 ≤ e r 0) ∧
        ∀ r : Canon.OpenCollarExtension 3 X, r.1.1 = p → r.1.2 = 1 → r ∈ e.source ∧
          collarLevel p r = (p, 0) := by
    intro p
    obtain ⟨φ, hφ, hpφ, hsign, -⟩ := hlevel p
    refine ⟨φ, hφ, hpφ, _, IsManifold.subset_maximalAtlas (hatlas.ge
      (hPF (mem_image_of_mem _ (show (collarLevel p).trans φ ∈ P from ⟨p, φ, hφ, rfl⟩)))),
      fun r hr => ⟨rfl, hr.1.2⟩, fun r hr => ?_, fun r hr1 hr2 => ?_⟩
    · have hs : SignType.sign (φ (collarLevel p r) 0) = SignType.sign (collarLevel p r).2 :=
        hsign _ hr.1.2
      show r.1.2 ≤ 1 ↔ 0 ≤ φ (collarLevel p r) 0
      rw [← sign_nonneg_iff, hs, sign_nonneg_iff]
      show r.1.2 ≤ 1 ↔ 0 ≤ 1 - r.1.2
      exact sub_nonneg.symm
    · have hlev : collarLevel p r = (p, 0) := by
        have hb : r.1.1 ∈ Canon.manifoldBoundary 3 X := hr1 ▸ p.2
        refine Prod.ext ?_ (show 1 - r.1.2 = 0 by rw [hr2, sub_self])
        show (if h : r.1.1 ∈ Canon.manifoldBoundary 3 X then (⟨r.1.1, h⟩ : _) else p) = p
        rw [dif_pos hb]
        exact Subtype.ext hr1
      refine ⟨⟨⟨show r.1.2 ∈ Ioo (0 : ℝ) 2 by rw [hr2]; norm_num,
        show collarLevel p r ∈ φ.source by rw [hlev]; exact hpφ⟩,
        show (1 : ℝ) / 2 < ht r by simp only [ht, hr2]; norm_num⟩, hlev⟩
  -- the manifold is the domain below height one
  obtain ⟨Ψ, hΨb, hΨr⟩ := Canon.OpenCollarExtension.exists_push_one h
  set ι := Ψ ∘ Canon.OpenCollarExtension.incl 3 X
  have hι : IsEmbedding ι := Ψ.isEmbedding.comp
    (((Canon.OpenCollarExtension.incl 3 X).continuous.isClosedEmbedding fun a b hab =>
      congrArg (fun z : Canon.OpenCollarExtension 3 X => z.1.1) hab).isEmbedding)
  have hrange : range ι = {z | z.1.2 ≤ 1} := by
    rw [range_comp, hΨr]
    rfl
  have hdom : ∀ x, range ι ∈ 𝓝 (ι x) ∨
      ∃ φ ∈ IsManifold.maximalAtlas (𝓡 3) ∞ (Canon.OpenCollarExtension 3 X), ι x ∈ φ.source ∧
        ∀ q ∈ φ.source, q ∈ range ι ↔ 0 ≤ φ q 0 := fun x => by
    have hx : (ι x).1.2 ≤ 1 := hrange.le (mem_range_self x)
    rw [hrange]
    rcases hx.lt_or_eq with hlt | heq
    · exact Or.inl (mem_of_superset ((isOpen_lt (continuous_snd.comp continuous_subtype_val)
        continuous_const).mem_nhds hlt) fun q hq => le_of_lt (α := ℝ) hq)
    · have hb : (ι x).1.1 ∈ Canon.manifoldBoundary 3 X :=
        (ι x).2.elim (fun h0 => absurd (h0.symm.trans heq) zero_ne_one) And.left
      obtain ⟨φ, -, -, e, he, -, hesign, hesrc⟩ := hchart ⟨_, hb⟩
      exact Or.inr ⟨e, he, (hesrc _ rfl heq).1, hesign⟩
  obtain ⟨cs, hcs, hext⟩ := Manifold3.exists_halfSpaceAtlas hι hdom
  let := cs
  refine ⟨cs, hcs, fun s hs y hy => ?_⟩
  set p := TY.toHomeomorph y
  obtain ⟨φ, hφ, hpφ, hsign, hH⟩ := hlevel p
  obtain ⟨H, hHd, hHinj, hHe⟩ := hH s hs y hy rfl
  -- the chart of the collar at the point and the chart of the manifold
  set e := ((collarLevel p).trans φ).restrOpen {z | 1 / 2 < ht z}
    (isOpen_lt continuous_const htc)
  have he : e ∈ IsManifold.maximalAtlas (𝓡 3) ∞ (Canon.OpenCollarExtension 3 X) :=
    IsManifold.subset_maximalAtlas (hatlas.ge
      (hPF (mem_image_of_mem _ (show (collarLevel p).trans φ ∈ P from ⟨p, φ, hφ, rfl⟩))))
  have hιq : ∀ q : Canon.manifoldBoundary 3 X, (q, (0 : ℝ)) ∈ φ.source →
      ι q ∈ e.source ∧ e (ι q) = φ (q, 0) := by
    intro q hq
    have h1 : (ι q).1 = ((q : X), 1) := hΨb q q.2
    have hlev : collarLevel p (ι q) = (q, 0) := by
      show (if h : (ι q).1.1 ∈ Canon.manifoldBoundary 3 X then (⟨(ι q).1.1, h⟩ : _) else p,
        1 - (ι q).1.2) = (q, (0 : ℝ))
      simp [h1, q.2]
    refine ⟨⟨⟨show (ι q).1.2 ∈ Ioo (0 : ℝ) 2 by simp [h1],
      show collarLevel p (ι q) ∈ φ.source by rw [hlev]; exact hq⟩,
      show (1 : ℝ) / 2 < ht (ι q) by simp [ht, h1]; norm_num⟩, ?_⟩
    show φ (collarLevel p (ι q)) = _
    rw [hlev]
  obtain ⟨ψ, hψ, g, hpψ, hg, hginj, hgext⟩ := hext (p : X)
  obtain ⟨hpe, hep⟩ := hιq p hpφ
  have hHy : φ (p, 0) = H y := hHe.self_of_nhds hy
  have hc : ContDiffAt ℝ ∞ (ψ ∘ e.symm) (H y) := by
    rw [← hHy, ← hep]
    exact contMDiffAt_iff_contDiffAt.1 ((contMDiffAt_of_mem_maximalAtlas hψ
      ((e.left_inv hpe).symm ▸ hpψ)).comp _
      (contMDiffAt_symm_of_mem_maximalAtlas he (e.map_source hpe)))
  obtain ⟨L, hL, hLinj⟩ := (Manifold3.isC1Atlas_maximalAtlas (n := 3)).1 e he ψ hψ (ι p) hpe hpψ
  rw [hep, hHy] at hL
  refine ⟨g ∘ (ψ ∘ e.symm) ∘ H, (hg.contDiffAt).comp _ (hc.comp _ hHd), fun v hv hv1 hd => ?_,
    ?_⟩
  · have h1 := hL.hasFDerivAt.comp (y : Fin TY.numVertices → ℝ)
      (hHd.differentiableAt (by simp)).hasFDerivAt
    have h2 := ((hg.differentiable (by simp)) (((ψ ∘ e.symm) ∘ H) y)).hasFDerivAt.comp
      (y : Fin TY.numVertices → ℝ) h1
    rw [h2.fderiv] at hd
    exact hHinj v hv hv1 (hLinj (a₂ := 0) ((hginj _ (a₂ := 0) (by simpa using hd)).trans
      (map_zero L).symm))
  · have hcont : Continuous fun y' : TY.complex.stdRealization =>
        ((TY.toHomeomorph y' : Canon.manifoldBoundary 3 X), (0 : ℝ)) :=
      TY.toHomeomorph.continuous.prodMk continuous_const
    have hιc : Continuous fun y' : TY.complex.stdRealization => ι (TY.toHomeomorph y' : X) :=
      hι.continuous.comp (continuous_subtype_val.comp TY.toHomeomorph.continuous)
    filter_upwards [hcont.continuousAt.preimage_mem_nhds (φ.open_source.mem_nhds hpφ),
      hιc.continuousAt.preimage_mem_nhds (ψ.open_source.mem_nhds hpψ), hHe] with y' hy' hyψ hyH hys
    obtain ⟨hqe, hqv⟩ := hιq _ hy'
    rw [(hgext _ hyψ).2]
    show g (ψ (ι (TY.toHomeomorph y' : X))) = g (ψ (e.symm (H y')))
    rw [← hyH hys, ← hqv, e.left_inv hqe]

end ShortProofs.TuraevViroExtended
