/-
Motions of diagrams over a surface whose differentials may degenerate give isotopic diagrams.
-/
import Canon.Lemmas.Manifold.ChartMixDeriv
import Canon.Lemmas.RibbonGraph.Surface.FollowingFamily
import Canon.Lemmas.RibbonGraph.Surface.LevelMap

/-!
# Motions that carry a diagram through diagrams

Let `F t` be a smooth family of maps of an open set of `M × ℝ` around a diagram `S`, with `F 0`
the identity, that fixes neighbourhoods of the points of the bottom and of the top, and that at
each time of `[0, 1]` carries `S`, injectively, onto a diagram. Then the image of `S` at the
time `1` is the figure of a diagram isomorphic to `S`; nothing is asked of the differential of
`F t`. Near every time the images are carried to each other by a family of maps that starts at
the identity, glued from local ones in charts, and for it the motion lemma applies.

## Main statements

* `RibbonGraphB.SurfaceDiagram.exists_follows`: a family following near the whole image.
* `RibbonGraphB.SurfaceDiagram.exists_isomorphic_of_family`: the images are isotopic.
-/

open CategoryTheory MonoidalCategory Set Function Bundle TopologicalSpace Filter Manifold
open scoped ContDiff Topology Manifold

universe v u

noncomputable section

namespace RibbonGraphB

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {M : Type*} [TopologicalSpace M] [ChartedSpace (ℝ × ℝ) M] [IsManifold 𝓘(ℝ, ℝ × ℝ) ∞ M]
  [IsOrientedAtlas M] [T2Space M] {U : Opens M} {A B : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) U C}

omit [IsManifold 𝓘(ℝ, ℝ × ℝ) ∞ M] [IsOrientedAtlas M] [T2Space M] in
/-- The differential into `M × ℝ` is determined by the differential in space, and conversely. -/
theorem spaceMapDeriv_eq_iff {Θ Θ' : M × ℝ → M × ℝ} {y : M × ℝ}
    (h : MDifferentiableAt (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) Θ y)
    (h' : MDifferentiableAt (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) Θ' y)
    (v : ℝ × ℝ × ℝ) :
    spaceMapDeriv Θ y v = spaceMapDeriv Θ' y v ↔
      (mfderiv (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) Θ y
          ((ContinuousLinearEquiv.prodAssoc ℝ ℝ ℝ ℝ).symm v) : (ℝ × ℝ) × ℝ) =
        (mfderiv (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) Θ' y
          ((ContinuousLinearEquiv.prodAssoc ℝ ℝ ℝ ℝ).symm v) : (ℝ × ℝ) × ℝ) := by
  rw [spaceMapDeriv_eq_mfderiv h, spaceMapDeriv_eq_mfderiv h']
  exact (ContinuousLinearEquiv.prodAssoc ℝ ℝ ℝ ℝ).injective.eq_iff

namespace SurfaceDiagram

variable (S : SurfaceDiagram U A B) {F : ℝ → M × ℝ → M × ℝ} {W : Set (M × ℝ)} {a : ℝ}

/-- **Gluing.** Near a point where some family follows, every family that follows near a part of
the image glues with it to one that follows near both, and is the former off a closed set that
avoids given closed sets. -/
theorem exists_follows_extend {D' : Set (ℝ × M × ℝ)} {G' : ℝ → M × ℝ → M × ℝ}
    (hG' : S.Follows F a D' G') {y₀ : M × ℝ} (hy₀ : (a, y₀) ∈ D')
    {Fix : Set (M × ℝ)} (hFix : IsClosed Fix) (hy₀F : y₀ ∉ Fix) :
    ∃ N ∈ 𝓝 y₀, ∃ L, IsClosed L ∧ Disjoint L Fix ∧ ∀ D G, S.Follows F a D G →
      ∃ D'' G'', S.Follows F a D'' G'' ∧ (∀ y, (a, y) ∈ D → (a, y) ∈ D'') ∧
        (∀ y ∈ N, (a, y) ∈ D'') ∧ ∀ t y, y ∉ L → G'' t y = G t y := by
  obtain ⟨r, hr, hsub⟩ := exists_pos_ball_inter_range_subset_target
    (J := 𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) y₀
  set Bd : Set (M × ℝ) := chartDisc (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) y₀ r with hBd
  have hBo : IsOpen Bd := isOpen_chartDisc y₀ r
  have hca : Continuous fun y : M × ℝ => ((a, y) : ℝ × M × ℝ) :=
    continuous_const.prodMk continuous_id
  obtain ⟨f, hf, -, hfO, hf1⟩ := exists_bump_space
    ((hBo.inter (hG'.isOpen.preimage hca)).inter hFix.isOpen_compl)
    (show y₀ ∈ Bd ∩ (fun y => (a, y)) ⁻¹' D' ∩ Fixᶜ from
      ⟨⟨mem_chartDisc_self y₀ hr, hy₀⟩, hy₀F⟩)
  set χ : M × ℝ → ℝ := fun y => Real.smoothTransition (f y) with hχ
  have hχsm : ContMDiff (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞ χ :=
    Real.smoothTransition.contDiff.contMDiff.comp hf
  have hχ01 : ∀ y, χ y ∈ Icc (0 : ℝ) 1 := fun y =>
    ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  set L : Set (M × ℝ) := tsupport f with hL
  have hχ0 : ∀ y ∉ L, χ y = 0 := fun y hy => by
    simp [hχ, image_eq_zero_of_notMem_tsupport hy]
  set O₁ : Set (M × ℝ) := interior {y | f y = 1} with hO₁
  have hO₁χ : ∀ y ∈ O₁, χ y = 1 ∧ y ∈ L := fun y hy => by
    have h1 : f y = 1 := interior_subset (s := {y | f y = 1}) hy
    refine ⟨by simp [hχ, h1], subset_tsupport f ?_⟩
    simp [Function.mem_support, h1]
  refine ⟨O₁, interior_mem_nhds.2 hf1, L, isClosed_tsupport f,
    Set.disjoint_left.2 fun y hy hy' => (hfO hy).2 hy', fun D G hG => ?_⟩
  -- the three pieces
  set P₁ : Set (ℝ × M × ℝ) := D ∩ univ ×ˢ Lᶜ with hP₁
  set P₂ : Set (ℝ × M × ℝ) := (D ∩ D') ∩ (fun z => (G z.1 z.2, G' z.1 z.2)) ⁻¹' (Bd ×ˢ Bd) with hP₂
  set P₃ : Set (ℝ × M × ℝ) := D' ∩ univ ×ˢ O₁ with hP₃
  have hP₁o : IsOpen P₁ :=
    hG.isOpen.inter (isOpen_univ.prod (isClosed_tsupport f).isOpen_compl)
  have hP₂o : IsOpen P₂ :=
    ((hG.contMDiffOn.continuousOn.mono inter_subset_left).prodMk
      (hG'.contMDiffOn.continuousOn.mono inter_subset_right)).isOpen_inter_preimage
      (hG.isOpen.inter hG'.isOpen) (hBo.prod hBo)
  have hP₃o : IsOpen P₃ := hG'.isOpen.inter (isOpen_univ.prod isOpen_interior)
  classical
  set H : ℝ → M × ℝ → M × ℝ := fun t y =>
    if y ∉ L then G t y else if (t, y) ∈ P₂ then
      chartMix (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) y₀ (χ y) (G t y) (G' t y) else G' t y with hH
  have hH₁ : ∀ t y, y ∉ L → H t y = G t y := fun t y hy => by simp [hH, hy]
  have hH₂ : ∀ t y, (t, y) ∈ P₂ →
      H t y = chartMix (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) y₀ (χ y) (G t y) (G' t y) := fun t y hy => by
    by_cases hyL : y ∉ L
    · rw [hH₁ t y hyL, hχ0 y hyL, chartMix_zero hy.2.1.1]
    · simp [hH, not_not.1 hyL, hy]
  have hH₃ : ∀ t y, y ∈ O₁ → H t y = G' t y := fun t y hy => by
    by_cases hy2 : (t, y) ∈ P₂
    · rw [hH₂ t y hy2, (hO₁χ y hy).1, chartMix_one hy2.2.2.1]
    · simp [hH, (hO₁χ y hy).2, hy2]
  -- smoothness on the pieces
  have hmix : ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)))
      (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) ∞ (fun z : ℝ × M × ℝ => H z.1 z.2) P₂ := by
    set ψ := extChartAt (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) y₀ with hψ
    have hsrc : ∀ {y}, y ∈ Bd → y ∈ (chartAt (ModelProd (ℝ × ℝ) ℝ) y₀).source := fun hy =>
      (extChartAt_source (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) y₀ ▸ hy.1 :)
    have hχz : ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ))) 𝓘(ℝ, ℝ) ∞
        (fun z : ℝ × M × ℝ => χ z.2) P₂ :=
      (hχsm.comp contMDiff_snd).contMDiffOn
    have hg : ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ))) 𝓘(ℝ, (ℝ × ℝ) × ℝ) ∞
        (fun z : ℝ × M × ℝ => ψ (G z.1 z.2)) P₂ :=
      contMDiffOn_extChartAt.comp (hG.contMDiffOn.mono fun z hz => hz.1.1) fun z hz => hsrc hz.2.1
    have hg' : ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ))) 𝓘(ℝ, (ℝ × ℝ) × ℝ) ∞
        (fun z : ℝ × M × ℝ => ψ (G' z.1 z.2)) P₂ :=
      contMDiffOn_extChartAt.comp (hG'.contMDiffOn.mono fun z hz => hz.1.2) fun z hz => hsrc hz.2.2
    refine ((contMDiffOn_extChartAt_symm y₀).comp
      (((contMDiffOn_const (c := (1 : ℝ))).sub hχz).smul hg |>.add (hχz.smul hg'))
      fun z hz => hsub (combo_mem_ball_inter_range hz.2.1 hz.2.2 (hχ01 _))).congr
      fun z hz => hH₂ z.1 z.2 hz
  have hP₁e : ∀ z ∈ P₁, ∀ᶠ w in 𝓝 z, H w.1 w.2 = G w.1 w.2 := fun z hz =>
    (hP₁o.eventually_mem hz).mono fun w hw => hH₁ _ _ hw.2.2
  have hsm : ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)))
      (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) ∞ (fun z : ℝ × M × ℝ => H z.1 z.2) (P₁ ∪ P₂ ∪ P₃) := by
    rintro z ((hz | hz) | hz)
    · exact ((hG.contMDiffOn.contMDiffAt (hG.isOpen.mem_nhds hz.1)).congr_of_eventuallyEq
        (hP₁e z hz)).contMDiffWithinAt
    · exact (hmix.contMDiffAt (hP₂o.mem_nhds hz)).contMDiffWithinAt
    · exact ((hG'.contMDiffOn.contMDiffAt (hG'.isOpen.mem_nhds hz.1)).congr_of_eventuallyEq
        ((hP₃o.eventually_mem hz).mono fun w hw => hH₃ _ _ hw.2.2)).contMDiffWithinAt
  have hslice : ∀ {P : Set (ℝ × M × ℝ)}, IsOpen P → ∀ {t : ℝ} {y : M × ℝ}, (t, y) ∈ P →
      ∀ᶠ y' in 𝓝 y, (t, y') ∈ P := fun {P} hP {t y} h =>
    ((continuous_const.prodMk continuous_id : Continuous fun y' : M × ℝ =>
      ((t, y') : ℝ × M × ℝ)).tendsto y).eventually (hP.mem_nhds h)
  have hopen : IsOpen (P₁ ∪ P₂ ∪ P₃) := (hP₁o.union hP₂o).union hP₃o
  have hfol : S.Follows F a (P₁ ∪ P₂ ∪ P₃) H := by
    refine ⟨hopen, hsm, ?_, ?_, ?_⟩
    · rintro y ((h | h) | h)
      · rw [hH₁ a y h.2.2, hG.apply_self y h.1]
      · rw [hH₂ a y h, hG.apply_self y h.1.1, hG'.apply_self y h.1.2, chartMix_self]
        have : G a y ∈ Bd := h.2.1
        rw [hG.apply_self y h.1.1] at this
        exact this.1
      · rw [hH₃ a y h.2.2, hG'.apply_self y h.1]
    · rintro t x hx ((h | h) | h)
      · rw [hH₁ t _ h.2.2, hG.apply_point t x hx h.1]
      · rw [hH₂ t _ h, hG.apply_point t x hx h.1.1, hG'.apply_point t x hx h.1.2, chartMix_self]
        have : G t (F a x) ∈ Bd := h.2.1
        rw [hG.apply_point t x hx h.1.1] at this
        exact this.1
      · rw [hH₃ t _ h.2.2, hG'.apply_point t x hx h.1]
    · rintro t z hz ((h | h) | h)
      · have e := hG.apply_vectors t z hz h.1
        have hev : H t =ᶠ[𝓝 (F a z.1)] G t :=
          (hslice hP₁o h).mono fun y hy => hH₁ t y hy.2.2
        rwa [spaceMapDeriv_congr hev, spaceMapDeriv_congr hev]
      · obtain ⟨e1, e2⟩ := hG.apply_vectors t z hz h.1.1
        obtain ⟨e1', e2'⟩ := hG'.apply_vectors t z hz h.1.2
        have hd := hG.mdifferentiableAt h.1.1
        have hd' := hG'.mdifferentiableAt h.1.2
        have hHd : MDifferentiableAt (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ))
            (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) (H t) (F a z.1) :=
          (contMDiffAt_family hopen hsm (Or.inl (Or.inr h))).self_of_nhds.mdifferentiableAt
            (by simp)
        have hval : G t (F a z.1) = G' t (F a z.1) := by
          rw [hG.apply_point t _ (S.fst_mem_support_of_mem_figure hz) h.1.1,
            hG'.apply_point t _ (S.fst_mem_support_of_mem_figure hz) h.1.2]
        have key : ∀ w, spaceMapDeriv (G t) (F a z.1) w = spaceMapDeriv (G' t) (F a z.1) w →
            spaceMapDeriv (H t) (F a z.1) w = spaceMapDeriv (G t) (F a z.1) w := fun w hw =>
          (spaceMapDeriv_eq_iff hHd hd w).2 (mfderiv_chartMix_apply hsub
            (hχsm.mdifferentiableAt (by simp)) hχ01 hd hd' h.2.1 hval hHd
            ((hslice hP₂o h).mono fun y hy => hH₂ t y hy)
            ((spaceMapDeriv_eq_iff hd hd' w).1 hw))
        exact ⟨(key _ (e1.trans e1'.symm)).trans e1, (key _ (e2.trans e2'.symm)).trans e2⟩
      · have e := hG'.apply_vectors t z hz h.1
        have hev : H t =ᶠ[𝓝 (F a z.1)] G' t :=
          (hslice hP₃o h).mono fun y hy => hH₃ t y hy.2.2
        rwa [spaceMapDeriv_congr hev, spaceMapDeriv_congr hev]
  refine ⟨P₁ ∪ P₂ ∪ P₃, H, hfol, fun y hy => ?_, fun y hy => ?_, hH₁⟩
  · by_cases hyL : y ∈ L
    · refine Or.inl (Or.inr ⟨⟨hy, (hfO hyL).1.2⟩, ?_⟩)
      show G a y ∈ Bd ∧ G' a y ∈ Bd
      rw [hG.apply_self y hy, hG'.apply_self y (hfO hyL).1.2]
      exact ⟨(hfO hyL).1.1, (hfO hyL).1.1⟩
    · exact Or.inl (Or.inl ⟨hy, mem_univ _, hyL⟩)
  · exact Or.inr ⟨(hfO (hO₁χ y hy).2).1.2, mem_univ _, hy⟩

/-- **A following family along the whole image.** It fixes, at all times, neighbourhoods of the
points of the bottom and of the top. -/
theorem exists_follows (hW : IsOpen W) (hSW : S.support ⊆ W)
    (hF : ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)))
      (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) ∞ (fun z : ℝ × M × ℝ => F z.1 z.2) (univ ×ˢ W))
    (hinj : InjOn (F a) S.support) {E : SurfaceDiagram U A B}
    (hE : E.figure = S.figure.mapSpace (F a))
    (hface : ∀ top, ∀ c ∈ (if top then B else A).pts,
      ∀ᶠ x in 𝓝 ((c.1.proj, level top) : M × ℝ), ∀ t, F t x = x) :
    ∃ D G, S.Follows F a D G ∧ (∀ x ∈ S.support, (a, F a x) ∈ D) ∧
      ∀ top, ∀ c ∈ (if top then B else A).pts,
        ∀ᶠ y in 𝓝 ((c.1.proj, level top) : M × ℝ), ∀ t, G t y = y := by
  set faces : Set (M × ℝ) := ⋃ top : Bool,
    (fun c : TangentBundle 𝓘(ℝ, ℝ × ℝ) M × C × Bool => ((c.1.proj, level top) : M × ℝ)) ''
      (if top then B else A).pts with hfaces
  have hfc : IsClosed faces := (finite_iUnion fun top => Set.Finite.image _
    (if top then B else A).finite).isClosed
  have hfmem : ∀ top, ∀ c ∈ (if top then B else A).pts,
      ((c.1.proj, level top) : M × ℝ) ∈ faces := fun top c hc => mem_iUnion.2 ⟨top, c, hc, rfl⟩
  set Nf : Set (M × ℝ) := interior {x | ∀ t, F t x = x} with hNf
  have hFc : ContinuousOn (F a) S.support :=
    hF.continuousOn.comp (Continuous.prodMk_right a).continuousOn
      fun x hx => ⟨mem_univ _, hSW hx⟩
  set N₀ : Set (M × ℝ) := (F a '' (S.support \ Nf))ᶜ with hN₀
  have hN₀o : IsOpen N₀ :=
    ((S.isCompact_support.diff isOpen_interior).image_of_continuousOn
      (hFc.mono sdiff_subset)).isClosed.isOpen_compl
  have hN₀Nf : ∀ x ∈ S.support, F a x ∈ N₀ → x ∈ Nf := fun x hx hxN =>
    by_contra fun h => hxN ⟨x, ⟨hx, h⟩, rfl⟩
  have hfN₀ : ∀ y ∈ faces, y ∈ N₀ := by
    intro y hy
    obtain ⟨top, c, hc, rfl⟩ := mem_iUnion.1 hy
    rintro ⟨x, hx, hxy⟩
    have hfix : ((c.1.proj, level top) : M × ℝ) ∈ Nf := mem_interior_iff_mem_nhds.2 (hface top c hc)
    refine hx.2 ((hinj hx.1 (S.boundary_mem_support top c hc) ?_).symm ▸ hfix)
    rw [hxy, (hface top c hc).self_of_nhds a]
  -- families near parts of the image
  let Good : Set (M × ℝ) → Prop := fun K => ∃ D G, S.Follows F a D G ∧ (∀ y ∈ K, (a, y) ∈ D) ∧
    ∀ y ∈ faces, ∀ᶠ y' in 𝓝 y, ∀ t, G t y' = y'
  have h0 : Good N₀ := by
    refine ⟨univ ×ˢ N₀, fun _ y => y, ⟨isOpen_univ.prod hN₀o, contMDiffOn_snd, fun y _ => rfl,
      ?_, ?_⟩, fun y hy => ⟨mem_univ _, hy⟩, fun y _ => Eventually.of_forall fun _ _ => rfl⟩
    · intro t x hx hy
      have h := interior_subset (s := {x | ∀ t, F t x = x}) (hN₀Nf x hx hy.2)
      rw [h a, h t]
    · intro t z hz hy
      have h : ∀ s v, spaceMapDeriv (F s) z.1 v = v := fun s v =>
        spaceMapDeriv_of_eventually_eq_id
          ((isOpen_interior.eventually_mem (hN₀Nf z.1 (S.fst_mem_support_of_mem_figure hz) hy.2)).mono
            fun y hy => interior_subset (s := {x | ∀ t, F t x = x}) hy s) v
      simp only [h, spaceMapDeriv_id, and_self]
  have hall : ∀ K, N₀ ⊆ K → Good K → Good (K ∪ F a '' S.support) := by
    refine IsCompact.induction_on (S.isCompact_support.image_of_continuousOn hFc)
      (p := fun s => ∀ K, N₀ ⊆ K → Good K → Good (K ∪ s)) ?_ ?_ ?_ ?_
    · intro K _ hK
      rwa [union_empty]
    · intro s t hst ht K hN hK
      obtain ⟨D, G, hG, hD, hfix⟩ := ht K hN hK
      exact ⟨D, G, hG, fun y hy => hD y (union_subset_union_right K hst hy), hfix⟩
    · intro s t hs ht K hN hK
      rw [← union_assoc]
      exact ht _ (hN.trans subset_union_left) (hs K hN hK)
    · rintro y₀ ⟨x₀, hx₀, rfl⟩
      by_cases hyN : F a x₀ ∈ N₀
      · refine ⟨N₀, mem_nhdsWithin_of_mem_nhds (hN₀o.mem_nhds hyN), fun K hN hK => ?_⟩
        rwa [union_eq_left.2 hN]
      · obtain ⟨D', G', hG', hmem⟩ := S.exists_follows_at hW hSW hF hinj hE hx₀
        obtain ⟨N, hN, L, hL, hLF, hext⟩ :=
          S.exists_follows_extend hG' hmem hfc fun h => hyN (hfN₀ _ h)
        refine ⟨N, mem_nhdsWithin_of_mem_nhds hN, fun K _ hK => ?_⟩
        obtain ⟨D, G, hG, hD, hfix⟩ := hK
        obtain ⟨D'', G'', hG'', hDD, hND, heq⟩ := hext D G hG
        refine ⟨D'', G'', hG'', fun y hy => hy.elim (fun h => hDD y (hD y h)) (hND y), ?_⟩
        intro y hy
        filter_upwards [hfix y hy, hL.isOpen_compl.mem_nhds (Set.disjoint_right.1 hLF hy)]
          with y' hy' hy'' t
        rw [heq t y' hy'', hy' t]
  obtain ⟨D, G, hG, hD, hfix⟩ := hall N₀ Subset.rfl h0
  exact ⟨D, G, hG, fun x hx => hD _ (Or.inr (mem_image_of_mem _ hx)),
    fun top c hc => hfix _ (hfmem top c hc)⟩

omit [T2Space M] in
/-- A family that follows a moving diagram carries a diagram with the figure of the image at one
time to the figure of the image at another. -/
theorem Follows.mapSpace_eq {D : Set (ℝ × M × ℝ)} {G : ℝ → M × ℝ → M × ℝ}
    {E : SurfaceDiagram U A B}
    (hG : S.Follows F a D G) (hE : E.figure = S.figure.mapSpace (F a)) {t : ℝ}
    (hmem : ∀ x ∈ S.support, (t, F a x) ∈ D) :
    E.figure.mapSpace (G t) = S.figure.mapSpace (F t) := by
  rw [hE]
  refine Prod.ext ?_ ?_
  · simp only [SurfaceFigure.mapSpace, image_image]
    refine image_congr fun z hz => ?_
    have hm := hmem _ (S.fst_mem_support_of_mem_figure hz)
    obtain ⟨e1, e2⟩ := hG.apply_vectors t z hz hm
    rw [e1, e2, hG.apply_point t _ (S.fst_mem_support_of_mem_figure hz) hm]
  · simp only [SurfaceFigure.mapSpace, image_image]
    refine image_congr fun w hw => Prod.ext (funext fun q => ?_) rfl
    have hx := S.apply_mem_support_of_mem_figure hw q
    exact hG.apply_point t _ hx (hmem _ hx)

/-- **A motion through diagrams gives isotopic diagrams.** Let `F t` be smooth on `ℝ × W`, where
the open set `W` contains the diagram `S`, with `F 0` the identity and fixing neighbourhoods of
the points of the bottom and of the top. If at each time of `[0, 1]` it carries `S`, injectively,
onto a diagram, then a diagram isomorphic to `S` has the figure of `S` moved by `F 1`. -/
theorem exists_isomorphic_of_family (hW : IsOpen W) (hSW : S.support ⊆ W)
    (hF : ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)))
      (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) ∞ (fun z : ℝ × M × ℝ => F z.1 z.2) (univ ×ˢ W))
    (hF0 : ∀ x ∈ W, F 0 x = x)
    (hS : ∀ t ∈ Icc (0 : ℝ) 1, InjOn (F t) S.support ∧
      ∃ E : SurfaceDiagram U A B, E.figure = S.figure.mapSpace (F t))
    (hface : ∀ top, ∀ c ∈ (if top then B else A).pts,
      ∀ᶠ x in 𝓝 ((c.1.proj, level top) : M × ℝ), ∀ t, F t x = x) :
    ∃ E : SurfaceDiagram U A B, S.SpaceIsotopic E ∧ E.figure = S.figure.mapSpace (F 1) := by
  rcases Set.eq_empty_or_nonempty S.support with hsupp | ⟨q₀, hq₀⟩
  · refine ⟨S, Relation.EqvGen.refl _, (SurfaceFigure.mapSpace_id _).symm.trans ?_⟩
    exact S.mapSpace_figure_congr fun x hx => absurd hx (hsupp ▸ notMem_empty x)
  set p := q₀.1
  have hp : p ∈ U := S.fst_mem_of_mem_support hq₀
  let P : ℝ → Prop := fun t => ∃ E : SurfaceDiagram U A B,
    S.SpaceIsotopic E ∧ E.figure = S.figure.mapSpace (F t)
  have hP0 : P 0 := ⟨S, Relation.EqvGen.refl _, by
    rw [S.mapSpace_figure_congr (Θ' := fun y => y) fun x hx =>
      (hW.eventually_mem (hSW hx)).mono hF0]
    exact (SurfaceFigure.mapSpace_id _).symm⟩
  -- near every time the images are isomorphic
  have hlocal : ∀ a ∈ Icc (0 : ℝ) 1, ∃ η > 0, ∀ t ∈ Icc (0 : ℝ) 1, |t - a| < η → (P a ↔ P t) := by
    intro a ha
    obtain ⟨hinj, Ea, hEa⟩ := hS a ha
    obtain ⟨D, G, hG, hD, hfix⟩ := S.exists_follows hW hSW hF hinj hEa hface
    have hsuppE : Ea.support = F a '' S.support := by
      rw [Ea.support_eq_figure, hEa, SurfaceFigure.points_mapSpace, ← S.support_eq_figure]
    have hDa : ∀ y ∈ Ea.support, (a, y) ∈ D := by
      rw [hsuppE]
      rintro _ ⟨x, hx, rfl⟩
      exact hD x hx
    have hid : ∀ y, (a, y) ∈ D → ∀ v, spaceMapDeriv (G a) y v = v := fun y hy v => by
      refine spaceMapDeriv_of_eventually_eq_id ?_ v
      exact (((continuous_const.prodMk continuous_id : Continuous fun y' : M × ℝ =>
        ((a, y') : ℝ × M × ℝ)).tendsto y).eventually (hG.isOpen.mem_nhds hy)).mono hG.apply_self
    -- open conditions on the times
    set T : Set (ℝ × M × ℝ) := {z | z ∈ D ∧ 0 < det3 (spaceMapDeriv (G z.1) z.2 (1, 0, 0))
      (spaceMapDeriv (G z.1) z.2 (0, 1, 0)) (spaceMapDeriv (G z.1) z.2 (0, 0, 1))} with hT
    have hTo : IsOpen T := isOpen_iff_mem_nhds.2 fun z hz =>
      Filter.inter_mem (hG.isOpen.mem_nhds hz.1)
        (eventually_det3_spaceMapDeriv_pos hG.isOpen hG.contMDiffOn hz.1 hz.2)
    obtain ⟨Q, V, hQ, hV, haQ, hEV, hQV⟩ := generalized_tube_lemma (isCompact_singleton (x := a))
      Ea.isCompact_support hTo fun z hz => by
        obtain rfl : z.1 = a := hz.1
        exact ⟨hDa _ hz.2, by simp [hid _ (hDa _ hz.2), det3]⟩
    have hupc : ∀ c, ∃ Q₂ : Set ℝ, IsOpen Q₂ ∧ a ∈ Q₂ ∧ ∀ t ∈ Q₂, ∀ q ∈ unitSquare,
        0 < (spaceMapDeriv (G t) (Ea.plaque c q) (spaceDeriv (Ea.plaque c) q (0, 1))).2.2 := by
      intro c
      set T₂ : Set (ℝ × ℝ × ℝ) := {z | (z.1, Ea.plaque c z.2) ∈ D ∧
        0 < (spaceMapDeriv (G z.1) (Ea.plaque c z.2)
          (spaceDeriv (Ea.plaque c) z.2 (0, 1))).2.2} with hT₂
      have hT₂o : IsOpen T₂ := isOpen_iff_mem_nhds.2 fun z hz =>
        Filter.inter_mem ((hG.isOpen.preimage (continuous_fst.prodMk
            ((Ea.contMDiff_plaque c).continuous.comp continuous_snd))).mem_nhds hz.1)
          (eventually_height_spaceDeriv_pos hG.isOpen hG.contMDiffOn (Ea.contMDiff_plaque c)
            hz.1 hz.2)
      obtain ⟨Q₂, V₂, hQ₂, -, haQ₂, hV₂, hQV₂⟩ := generalized_tube_lemma
        (isCompact_singleton (x := a)) (isCompact_Icc.prod isCompact_Icc : IsCompact unitSquare)
        hT₂o fun z hz => by
          obtain rfl : z.1 = a := hz.1
          have hm := hDa _ (Or.inr (mem_iUnion.2 ⟨c, z.2, hz.2, rfl⟩))
          refine ⟨hm, ?_⟩
          rw [hid _ hm]
          exact Ea.plaque_upward c z.2 hz.2
      exact ⟨Q₂, hQ₂, haQ₂ rfl, fun t ht q hq =>
        (hQV₂ (show (t, q) ∈ Q₂ ×ˢ V₂ from ⟨ht, hV₂ hq⟩)).2⟩
    choose Q₂ hQ₂ haQ₂ hup using hupc
    obtain ⟨η, hη, hball⟩ := Metric.isOpen_iff.1 (hQ.inter (isOpen_iInter_of_finite hQ₂)) a
      ⟨haQ rfl, mem_iInter.2 haQ₂⟩
    refine ⟨η, hη, fun t ht hta => ?_⟩
    set σ : ℝ → ℝ := fun s => a + (t - a) * Real.smoothTransition s with hσ
    have hσI : ∀ s, σ s ∈ Icc (0 : ℝ) 1 := fun s => by
      have e : σ s = (1 - Real.smoothTransition s) • a + Real.smoothTransition s • t := by
        simp only [hσ, smul_eq_mul]
        ring
      rw [e]
      exact convex_Icc (0 : ℝ) 1 ha ht (sub_nonneg.2 (Real.smoothTransition.le_one s))
        (Real.smoothTransition.nonneg s) (by ring)
    have hσQ : ∀ s, σ s ∈ Q ∩ ⋂ c, Q₂ c := fun s => hball (by
      rw [Metric.mem_ball, Real.dist_eq]
      simp only [hσ, add_sub_cancel_left, abs_mul, abs_of_nonneg (Real.smoothTransition.nonneg s)]
      exact lt_of_le_of_lt (mul_le_of_le_one_right (abs_nonneg _)
        (Real.smoothTransition.le_one s)) hta)
    have hσD : ∀ s, ∀ y ∈ V, (σ s, y) ∈ T := fun s y hy => hQV ⟨(hσQ s).1, hy⟩
    obtain ⟨Et, hiso, hfig⟩ := Ea.exists_isomorphic_of_motion
      (F := fun s => G (σ s)) hV hEV
      (hG.contMDiffOn.comp
        (((contDiff_const.add (contDiff_const.mul Real.smoothTransition.contDiff)).contMDiff.comp
          contMDiff_fst).prodMk contMDiff_snd).contMDiffOn fun z hz => (hσD z.1 z.2 hz.2).1)
      (fun y hy => by
        simp only [hσ, Real.smoothTransition.zero, mul_zero, add_zero]
        refine hG.apply_self y ?_
        simpa [hσ] using (hσD 0 y hy).1)
      (fun s _ => by
        rw [hsuppE]
        rintro _ ⟨x, hx, rfl⟩ _ ⟨x', hx', rfl⟩ h
        have hmem : ∀ x ∈ S.support, (σ s, F a x) ∈ D := fun x hx =>
          (hσD s _ (hEV (hsuppE ▸ mem_image_of_mem _ hx))).1
        simp only [hG.apply_point _ x hx (hmem x hx), hG.apply_point _ x' hx' (hmem x' hx')] at h
        rw [(hS _ (hσI s)).1 hx hx' h])
      (fun s _ x hx => (hσD s x (hEV hx)).2)
      (fun s _ c q hq => hup c _ (mem_iInter.1 (hσQ s).2 c) q hq)
      (fun s _ y hy h1 h2 => by
        have hD' := (hσD s y (hEV hy)).1
        rw [hsuppE] at hy
        obtain ⟨x, hx, rfl⟩ := hy
        show (G (σ s) (F a x)).1 ∈ U ∧ _
        rw [hG.apply_point _ x hx hD']
        obtain ⟨Eτ, hEτ⟩ := (hS _ (hσI s)).2
        have hmem : F (σ s) x ∈ Eτ.support := by
          rw [Eτ.support_eq_figure, hEτ, SurfaceFigure.points_mapSpace, ← S.support_eq_figure]
          exact mem_image_of_mem _ hx
        refine (Eτ.mem_inside_or_mem_face hmem).elim id ?_
        rintro ⟨top, c, hc, e⟩
        exfalso
        have e' : x = (c.1.proj, level top) :=
          (hS _ (hσI s)).1 hx (S.boundary_mem_support top c hc)
            (e.trans ((hface top c hc).self_of_nhds _).symm)
        subst e'
        rw [(hface top c hc).self_of_nhds a] at h2
        cases top <;> simp [level] at h2)
      (fun top c hc => (hfix top c hc).mono fun y hy s => hy _)
    have hfig' : Et.figure = S.figure.mapSpace (F t) := by
      have hσ1 : σ 1 = t := by simp [hσ]
      have hmem : ∀ x ∈ S.support, (t, F a x) ∈ D := fun x hx => by
        have := (hσD 1 _ (hEV (hsuppE ▸ mem_image_of_mem _ hx))).1
        rwa [hσ1] at this
      rw [hfig, hσ1, hG.mapSpace_eq S hEa hmem]
    have hsame : ∀ {X Y : SurfaceDiagram U A B}, X.figure = Y.figure → X.SpaceIsotopic Y :=
      fun h => Relation.EqvGen.rel _ _ (isotopicB_of_figure_eq h.symm hp)
    constructor
    · rintro ⟨X, hX, hXf⟩
      exact ⟨Et, Relation.EqvGen.trans _ _ _ hX
        (Relation.EqvGen.trans _ _ _ (hsame (hXf.trans hEa.symm)) hiso), hfig'⟩
    · rintro ⟨X, hX, hXf⟩
      exact ⟨Ea, Relation.EqvGen.trans _ _ _ hX (Relation.EqvGen.trans _ _ _
        (hsame (hXf.trans hfig'.symm)) (Relation.EqvGen.symm _ _ hiso)), hEa⟩
  have hconst : IsLocallyConstant fun t : Icc (0 : ℝ) 1 => P t := by
    refine (IsLocallyConstant.iff_eventually_eq _).2 fun t => ?_
    obtain ⟨η, hη, hstep⟩ := hlocal t t.2
    filter_upwards [Metric.ball_mem_nhds t hη] with y hy
    exact propext (hstep y y.2 hy).symm
  have := hconst.apply_eq_of_preconnectedSpace ⟨0, le_rfl, zero_le_one⟩ ⟨1, zero_le_one, le_rfl⟩
  exact (show P 0 = P 1 from this).mp hP0

end SurfaceDiagram

end RibbonGraphB

end
