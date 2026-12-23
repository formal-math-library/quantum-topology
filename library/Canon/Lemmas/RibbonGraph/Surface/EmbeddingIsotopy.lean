/-
Isotopies between the images of diagrams under an embedding of surfaces come from isotopies.
-/
import Canon.Lemmas.RibbonGraph.Surface.IsotopyMotion
import Canon.Lemmas.RibbonGraph.Surface.SegmentPadding
import Canon.Lemmas.RibbonGraph.Surface.Pullback
import Canon.Lemmas.RibbonGraph.Surface.FigureAcross

/-!
# Isotopies of the images of diagrams

Let the embedding `f` of `M` into `N` carry the open set `U` onto `V`. An isotopy between the
images of two diagrams over `U` is fixed outside a 3-ball over the closure of `V`, and this
closure may leave the range of `f`. Squeezed into the middle third of the heights, with the
diagrams padded by segments, it stands still near the bottom and the top; near the padded
diagram it pulls back along `f`, and so the two diagrams are isomorphic.

## Main statements

* `RibbonGraphB.SurfaceFigure.map_padded`, `RibbonGraphB.SurfaceFigure.padded_mapSpace`: padded
  figures under embeddings and under maps of space.
* `RibbonGraphB.SurfaceDiagram.isomorphic_of_map_isotopicB`: pulling back an isotopy.
-/

open CategoryTheory MonoidalCategory Set Function Bundle TopologicalSpace FurtherNotions.CouponTurn
open scoped ContDiff Topology Manifold

universe v u

noncomputable section

namespace RibbonGraphB

variable {C : Type u} [Category.{v} C]
  {M : Type*} [TopologicalSpace M] [ChartedSpace (ℝ × ℝ) M]
  {N : Type*} [TopologicalSpace N] [ChartedSpace (ℝ × ℝ) N] {f : M → N}

/-- The squeeze into the middle third is smooth. -/
theorem contMDiff_middleThird : ContMDiff (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ))
    (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) ∞ (middleThird : M × ℝ → M × ℝ) :=
  contMDiff_fst.prodMk
    (((contDiff_id.div_const 3).add contDiff_const).contMDiff.comp contMDiff_snd)

/-- The image of segments over a boundary under an embedding are segments over its image. -/
theorem SurfaceBoundary.segments_map {U : Opens M}
    (A : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) U C) (f : M → N) (V : Opens N) (hV : ∀ p ∈ U, f p ∈ V)
    (hinj : InjOn f U)
    (hd : ∀ p ∈ U, Function.Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) f p)) (I : Set ℝ) :
    (A.map f V hV hinj hd).segments I = (A.segments I).map f := by
  refine Prod.ext ?_ ?_
  · ext z
    simp only [SurfaceBoundary.segments, SurfaceBoundary.map, SurfaceFigure.map, mem_image,
      mem_ofPred_eq]
    constructor
    · rintro ⟨_, ⟨a, ha, rfl⟩, t, ht, x, hx, y, hy, w, rfl⟩
      exact ⟨_, ⟨a, ha, t, ht, x, hx, y, hy, w, rfl⟩, Prod.ext rfl
        (Prod.ext (liftPlane_vertical _ _) (Prod.ext (liftPlane_smul_horizontal _ y _ w) rfl))⟩
    · rintro ⟨_, ⟨a, ha, t, ht, x, hx, y, hy, w, rfl⟩, rfl⟩
      exact ⟨_, ⟨a, ha, rfl⟩, t, ht, x, hx, y, hy, w, Prod.ext rfl
        (Prod.ext (liftPlane_vertical _ _) (Prod.ext (liftPlane_smul_horizontal _ y _ w) rfl))⟩
  · simp [SurfaceBoundary.segments, SurfaceFigure.map]

/-- The image under `f × id` of the image of a figure under a map `Θ` is the image of its image
under a map `Ψ` that `f × id` intertwines with `Θ` near the figure. -/
theorem SurfaceFigure.map_mapSpace_of_eventually (T : SurfaceFigure M C) {Θ : M × ℝ → M × ℝ}
    {Ψ : N × ℝ → N × ℝ} (hf : ∀ p, MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) f p)
    (hΘ : ∀ z ∈ T.1, MDifferentiableAt (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ))
      (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) Θ z.1)
    (hΨ : ∀ z ∈ T.1, MDifferentiableAt (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ))
      (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) Ψ (f z.1.1, z.1.2))
    (h₁ : ∀ z ∈ T.1, ∀ᶠ x in 𝓝 z.1, Ψ (f x.1, x.2) = (f (Θ x).1, (Θ x).2))
    (h₂ : ∀ w ∈ T.2, ∀ q, Ψ (f (w.1 q).1, (w.1 q).2) = (f (Θ (w.1 q)).1, (Θ (w.1 q)).2)) :
    (T.mapSpace Θ).map f = (T.map f).mapSpace Ψ := by
  have hF : ∀ y : M × ℝ, MDifferentiableAt (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ))
      (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) (fun y : M × ℝ => (f y.1, y.2)) y :=
    fun y => (hasMFDerivAt_map_prod (hf y.1)).mdifferentiableAt
  rw [SurfaceFigure.map_eq_across_prod _ hf, SurfaceFigure.map_eq_across_prod _ hf,
    ← SurfaceFigure.across_eq_mapSpace, ← SurfaceFigure.across_eq_mapSpace,
    T.across_comp (fun z _ => hF _) hΘ, T.across_comp hΨ fun z _ => hF _]
  exact T.across_congr (fun z hz => (h₁ z hz).mono fun x hx => hx.symm)
    fun w hw q => (h₂ w hw q).symm

/-- The image of a padded figure is the padded image. -/
theorem SurfaceFigure.map_padded {U : Opens M} (T : SurfaceFigure M C)
    (A B : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) U C) (V : Opens N) (hV : ∀ p ∈ U, f p ∈ V)
    (hinj : InjOn f U)
    (hd : ∀ p ∈ U, Function.Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) f p))
    (hf : ∀ p, MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) f p) :
    (T.padded A B).map f =
      (T.map f).padded (A.map f V hV hinj hd) (B.map f V hV hinj hd) := by
  rw [padded, padded, SurfaceFigure.map_sup, SurfaceFigure.map_sup, A.segments_map f V hV hinj hd,
    B.segments_map f V hV hinj hd, T.map_mapSpace_of_eventually hf
      (fun z _ => contMDiff_middleThird.mdifferentiableAt (by simp))
      (fun z _ => contMDiff_middleThird.mdifferentiableAt (by simp))
      (fun z _ => Filter.Eventually.of_forall fun x => rfl) fun w _ q => rfl]

/-- A map of space squeezed into the middle third, and the identity off it, carries a padded
figure to the padded image. -/
theorem SurfaceFigure.padded_mapSpace {U : Opens M} (T : SurfaceFigure M C)
    (A B : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) U C) {Ψ Ψ' : M × ℝ → M × ℝ}
    (hΨ : ContMDiff (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) ∞ Ψ)
    (hΨ' : ContMDiff (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) ∞ Ψ')
    (hconj : ∀ y, Ψ' (middleThird y) = middleThird (Ψ y))
    (hfix : ∀ y : M × ℝ, y.2 ∉ Icc (1 / 3 : ℝ) (2 / 3) → Ψ' y = y) :
    (T.padded A B).mapSpace Ψ' = (T.mapSpace Ψ).padded A B := by
  have hseg : ∀ (X : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) U C) (I : Set ℝ),
      (∀ h ∈ I, h ∉ Icc (1 / 3 : ℝ) (2 / 3)) →
      (X.segments I).mapSpace Ψ' = X.segments I := by
    intro X I hI
    rw [SurfaceFigure.mapSpace_congr (Θ' := fun y => y) _ ?_ fun w hw => (notMem_empty w hw).elim]
    · exact SurfaceFigure.mapSpace_id _
    rintro _ ⟨a, -, t, ht, x, -, y, -, w, rfl⟩
    exact ((continuousAt_snd (p := ((a.1.proj, t) : M × ℝ))).eventually
      (isClosed_Icc.isOpen_compl.mem_nhds (hI t ht))).mono hfix
  have hA : (A.segments (Ico 0 (1 / 3))).mapSpace Ψ' = A.segments (Ico 0 (1 / 3)) :=
    hseg A _ fun h hh h' => hh.2.not_ge h'.1
  have hB : (B.segments (Ioc (2 / 3) 1)).mapSpace Ψ' = B.segments (Ioc (2 / 3) 1) :=
    hseg B _ fun h hh h' => hh.1.not_ge h'.2
  rw [padded, padded, SurfaceFigure.mapSpace_sup, SurfaceFigure.mapSpace_sup, hA, hB,
    SurfaceFigure.mapSpace_comp _ (fun z _ => hΨ'.mdifferentiableAt (by simp))
      (fun z _ => contMDiff_middleThird.mdifferentiableAt (by simp)),
    SurfaceFigure.mapSpace_comp _ (fun z _ => contMDiff_middleThird.mdifferentiableAt (by simp))
      (fun z _ => hΨ.mdifferentiableAt (by simp))]
  simp only [hconj]

variable [MonoidalCategory C] [RightRigidCategory C] [IsManifold 𝓘(ℝ, ℝ × ℝ) ∞ M]
  [IsOrientedAtlas M] [IsManifold 𝓘(ℝ, ℝ × ℝ) ∞ N] [IsOrientedAtlas N] [T2Space M]
  (hf : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ f) (hinj : Function.Injective f)
  (hdet : ∀ p, 0 < (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) f p : ℝ × ℝ →L[ℝ] ℝ × ℝ).det)
  {U : Opens M} {V : Opens N} (hV : ∀ p ∈ U, f p ∈ V) (hsurj : ∀ q ∈ V, ∃ p ∈ U, f p = q)

include hf hinj hdet hsurj in
/-- **Pulling back an isotopy.** Diagrams over `U` whose images under an embedding of `U` onto
`V` have the figures of isotopic diagrams over `V` are isomorphic. -/
theorem SurfaceDiagram.isomorphic_of_map_isotopicB {A B : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) U C}
    {S S' : SurfaceDiagram U A B}
    {T T' : SurfaceDiagram V (A.map f V hV hinj.injOn fun p _ => injective_of_det_pos (hdet p))
      (B.map f V hV hinj.injOn fun p _ => injective_of_det_pos (hdet p))}
    (hT : T.figure = S.figure.map f) (hT' : T'.figure = S'.figure.map f) (h : T.IsotopicB T') :
    S.SpaceIsotopic S' := by
  obtain ⟨H, hsm, h0, ⟨K, ⟨e⟩, hKV, hKfix⟩, hH, hfin⟩ := h
  obtain ⟨p₀, hp₀⟩ : ∃ p, p ∈ U := by
    by_contra hU
    have hVe : (V : Set N) = ∅ := eq_empty_of_forall_notMem fun q hq => by
      obtain ⟨p, hp, -⟩ := hsurj q hq
      exact hU ⟨p, hp⟩
    have hk := hKV (e.symm ⟨0, Metric.mem_closedBall_self zero_le_one⟩).2
    rw [hVe, closure_empty, empty_prod] at hk
    exact hk
  have : Nonempty M := ⟨p₀⟩
  have hHt : ∀ s, ContMDiff (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) ∞ (H s) :=
    fun s => hsm.comp (contMDiff_const.prodMk contMDiff_id)
  have hHfix : ∀ s (y : N × ℝ), y.2 ∉ Ioo (0 : ℝ) 1 → H s y = y := fun s y hy => by
    refine hKfix s y fun hyK => hy ?_
    have h1 := interior_mono hKV hyK
    rw [interior_prod_eq, interior_Icc] at h1
    exact h1.2
  -- the isotopy squeezed into the middle third
  set H' : ℝ → N × ℝ → N × ℝ := fun s y => middleThird (H s (y.1, 3 * y.2 - 1)) with hH'
  have hH'sm : ContMDiff (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)))
      (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) ∞ (fun z : ℝ × N × ℝ => H' z.1 z.2) :=
    contMDiff_middleThird.comp (hsm.comp (contMDiff_fst.prodMk ((contMDiff_fst.comp
      contMDiff_snd).prodMk (((contDiff_const.mul contDiff_id).sub
        contDiff_const).contMDiff.comp (contMDiff_snd.comp contMDiff_snd)))))
  have hH't : ∀ s, ContMDiff (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) ∞ (H' s) :=
    fun s => hH'sm.comp (contMDiff_const.prodMk contMDiff_id)
  have hconj : ∀ s (y : N × ℝ), H' s (middleThird y) = middleThird (H s y) := fun s y => by
    simp only [hH', middleThird, show 3 * (y.2 / 3 + 1 / 3) - 1 = y.2 by ring]
  have hfix : ∀ s (y : N × ℝ), y.2 ∉ Ioo (1 / 3 : ℝ) (2 / 3) → H' s y = y := fun s y hy => by
    have h1 : H s (y.1, 3 * y.2 - 1) = (y.1, 3 * y.2 - 1) := hHfix s _ fun h => hy
      ⟨by linarith [h.1], by linarith [h.2]⟩
    simp only [hH', h1]
    exact Prod.ext rfl (by simp only [middleThird]; ring)
  have hfix' : ∀ s (y : N × ℝ), y.2 ∉ Icc (1 / 3 : ℝ) (2 / 3) → H' s y = y :=
    fun s y hy => hfix s y fun h => hy (Ioo_subset_Icc_self h)
  -- the padded diagram and its points
  obtain ⟨P, hSP, hPf⟩ := S.exists_isomorphic_padded
  have hTsupp : T.support = (fun p : M × ℝ => (f p.1, p.2)) '' S.support := by
    rw [← S.support_map f V hf hV hinj.injOn fun p _ => hdet p, T.support_eq_figure,
      SurfaceDiagram.support_eq_figure, SurfaceDiagram.figure_map, hT]
  have hpts : ∀ x ∈ P.support, x.2 ∈ Icc (1 / 3 : ℝ) (2 / 3) →
      ∃ y ∈ T.support, middleThird y = (f x.1, x.2) := by
    intro x hx hxI
    rw [P.support_eq_figure, hPf] at hx
    have hx' : x ∈ middleThird '' S.support := by
      rw [S.support_eq_figure, ← SurfaceFigure.points_mapSpace]
      rcases hx with ⟨z, hz | hz | hz, rfl⟩ | hx
      · exact Or.inl ⟨z, hz, rfl⟩
      · obtain ⟨a, -, t, ht, u, -, w, -, c, rfl⟩ := hz
        exact absurd hxI.1 (not_le.2 ht.2)
      · obtain ⟨a, -, t, ht, u, -, w, -, c, rfl⟩ := hz
        exact absurd hxI.2 (not_le.2 ht.1)
      · simp only [mem_iUnion, exists_prop] at hx ⊢
        obtain ⟨w, hw | hw | hw, hxw⟩ := hx
        · exact Or.inr (by simpa only [mem_iUnion, exists_prop] using ⟨w, hw, hxw⟩)
        · exact (notMem_empty w hw).elim
        · exact (notMem_empty w hw).elim
    obtain ⟨x₀, hx₀, rfl⟩ := hx'
    exact ⟨(f x₀.1, x₀.2), hTsupp ▸ mem_image_of_mem _ hx₀, rfl⟩
  have himg : ∀ s ∈ Icc (0 : ℝ) 1, ∀ x ∈ P.support, x.2 ∈ Icc (1 / 3 : ℝ) (2 / 3) →
      (H' s (f x.1, x.2)).1 ∈ range f ∧ (H' s (f x.1, x.2)).2 ∈ Icc (1 / 3 : ℝ) (2 / 3) := by
    intro s hs x hx hxI
    obtain ⟨y, hy, hyx⟩ := hpts x hx hxI
    obtain ⟨E, hE⟩ := (hH s hs).2
    have hHy : H s y ∈ E.support := by
      rw [E.support_eq_figure, hE, SurfaceFigure.points_mapSpace, ← T.support_eq_figure]
      exact mem_image_of_mem _ hy
    rw [← hyx, hconj]
    obtain ⟨p, -, hp⟩ := hsurj _ (E.fst_mem_of_mem_support hHy)
    have h2 := E.snd_mem_Icc_of_mem_support hHy
    exact ⟨⟨p, hp⟩, by simp only [middleThird]; constructor <;> linarith [h2.1, h2.2]⟩
  have hrange : ∀ s ∈ Icc (0 : ℝ) 1, ∀ x ∈ P.support, (H' s (f x.1, x.2)).1 ∈ range f := by
    intro s hs x hx
    by_cases hxI : x.2 ∈ Icc (1 / 3 : ℝ) (2 / 3)
    · exact (himg s hs x hx hxI).1
    · rw [hfix' s _ hxI]
      exact mem_range_self _
  -- the isotopy pulled back near the padded diagram
  set W : Set (M × ℝ) := {x | ∀ s ∈ Icc (0 : ℝ) 1, (H' s (f x.1, x.2)).1 ∈ range f} with hW
  have hc : Continuous fun z : (M × ℝ) × ℝ => (H' z.2 (f z.1.1, z.1.2)).1 :=
    continuous_fst.comp (hH'sm.continuous.comp (continuous_snd.prodMk
      ((hf.continuous.comp (continuous_fst.comp continuous_fst)).prodMk
        (continuous_snd.comp continuous_fst))))
  have hWo : IsOpen W := isOpen_iff_mem_nhds.2 fun x hx =>
    isCompact_Icc.eventually_forall_of_forall_eventually (P := fun (y : M × ℝ) s =>
      (H' s (f y.1, y.2)).1 ∈ range f) fun s hs =>
        hc.continuousAt.eventually ((isOpen_range_embedding hf hdet).mem_nhds (hx s hs))
  set st : ℝ → ℝ := Real.smoothTransition with hst
  have hst01 : ∀ t, st t ∈ Icc (0 : ℝ) 1 := fun t =>
    ⟨Real.smoothTransition.nonneg t, Real.smoothTransition.le_one t⟩
  set G : ℝ → M × ℝ → N × ℝ := fun t x => H' (st t) (f x.1, x.2) with hG
  have hGsm : ContMDiff (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)))
      (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) ∞ (fun z : ℝ × M × ℝ => G z.1 z.2) :=
    hH'sm.comp ((Real.smoothTransition.contDiff.contMDiff.comp contMDiff_fst).prodMk
      ((hf.comp (contMDiff_fst.comp contMDiff_snd)).prodMk (contMDiff_snd.comp contMDiff_snd)))
  set F : ℝ → M × ℝ → M × ℝ := fun t x => (invFun f (G t x).1, (G t x).2) with hF
  have hFsm : ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)))
      (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) ∞ (fun z : ℝ × M × ℝ => F z.1 z.2) (univ ×ˢ W) :=
    ((contMDiffOn_invFun hf hinj hdet).comp (contMDiff_fst.comp hGsm).contMDiffOn
      fun z hz => hz.2 _ (hst01 z.1)).prodMk (contMDiff_snd.comp hGsm).contMDiffOn
  have hGF : ∀ t, ∀ x ∈ W, G t x = (f (F t x).1, (F t x).2) := fun t x hx =>
    Prod.ext (invFun_eq (hx _ (hst01 t))).symm rfl
  have hself : ∀ t (x : M × ℝ), G t x = (f x.1, x.2) → F t x = x := fun t x h => by
    simp only [hF, h]
    exact Prod.ext (leftInverse_invFun hinj x.1) rfl
  have hF0 : ∀ x ∈ W, F 0 x = x := fun x _ => by
    refine hself 0 x ?_
    simp only [hG, hH', hst, Real.smoothTransition.zero_of_nonpos le_rfl, h0, middleThird]
    exact Prod.ext rfl (by ring)
  have hPW : P.support ⊆ W := fun x hx s hs => hrange s hs x hx
  have hPz : ∀ z ∈ P.figure.1, z.1 ∈ W := fun z hz =>
    hPW (P.fst_mem_support_of_mem_figure hz)
  have hPw : ∀ w ∈ P.figure.2, ∀ q, w.1 q ∈ W := fun w hw q => hPW <| by
    rw [P.support_eq_figure]
    exact Or.inr (mem_biUnion hw (mem_range_self q))
  have hkey : ∀ t (Q : SurfaceDiagram U A B), Q.figure.map f = T.figure.mapSpace (H (st t)) →
      Q.figure.padded A B = P.figure.mapSpace (F t) := by
    intro t Q hQ
    refine SurfaceFigure.map_injective hinj hdet ?_
    rw [SurfaceFigure.map_padded _ A B V hV hinj.injOn (fun p _ => injective_of_det_pos (hdet p))
        fun p => hf.mdifferentiableAt (by simp), hQ,
      ← SurfaceFigure.padded_mapSpace _ _ _ (hHt _) (hH't _) (hconj _) (hfix' _), hT,
      ← SurfaceFigure.map_padded _ A B V hV hinj.injOn (fun p _ => injective_of_det_pos (hdet p))
        fun p => hf.mdifferentiableAt (by simp), ← hPf,
      SurfaceFigure.map_mapSpace_of_eventually _ (Θ := F t) (Ψ := H' (st t))
        (fun p => hf.mdifferentiableAt (by simp))
        (fun z hz => ((hFsm.comp (contMDiff_const.prodMk contMDiff_id).contMDiffOn
          fun x hx => ⟨mem_univ t, hx⟩).contMDiffAt
            (hWo.mem_nhds (hPz z hz))).mdifferentiableAt (by simp))
        (fun z _ => (hH't (st t)).mdifferentiableAt (by simp))
        (fun z hz => Filter.eventually_of_mem (hWo.mem_nhds (hPz z hz)) (hGF t))
        fun w hw q => hGF t _ (hPw w hw q)]
  have hS : ∀ t ∈ Icc (0 : ℝ) 1, InjOn (F t) P.support ∧
      ∃ E : SurfaceDiagram U A B, E.figure = P.figure.mapSpace (F t) := by
    intro t _
    obtain ⟨hHinj, E, hE⟩ := hH _ (hst01 t)
    refine ⟨fun x hx x' hx' hxx' => ?_, ?_⟩
    · have hG' : H' (st t) (f x.1, x.2) = H' (st t) (f x'.1, x'.2) := by
        show G t x = G t x'
        rw [hGF t x (hPW hx), hGF t x' (hPW hx'), hxx']
      have hfi : ∀ {a b : M × ℝ}, ((f a.1, a.2) : N × ℝ) = (f b.1, b.2) → a = b := fun h =>
        Prod.ext (hinj (congrArg Prod.fst h :)) (congrArg Prod.snd h :)
      by_cases hxI : x.2 ∈ Icc (1 / 3 : ℝ) (2 / 3) <;>
        by_cases hxI' : x'.2 ∈ Icc (1 / 3 : ℝ) (2 / 3)
      · obtain ⟨y, hy, hyx⟩ := hpts x hx hxI
        obtain ⟨y', hy', hyx'⟩ := hpts x' hx' hxI'
        rw [← hyx, ← hyx', hconj, hconj] at hG'
        have hm : ∀ {a b : N × ℝ}, middleThird a = middleThird b → a = b := fun {a b} h =>
          Prod.ext (congrArg Prod.fst h :) (by
            have h2 : a.2 / 3 + 1 / 3 = b.2 / 3 + 1 / 3 := (congrArg Prod.snd h :)
            linarith)
        exact hfi (hyx ▸ hyx' ▸ congrArg middleThird (hHinj hy hy' (hm hG')))
      · have := (himg _ (hst01 t) x hx hxI).2
        rw [hG', hfix' _ _ hxI'] at this
        exact absurd this hxI'
      · have := (himg _ (hst01 t) x' hx' hxI').2
        rw [← hG', hfix' _ _ hxI] at this
        exact absurd this hxI
      · rw [hfix' _ _ hxI, hfix' _ _ hxI'] at hG'
        exact hfi hG'
    · obtain ⟨Q, hQ⟩ := E.exists_figure_map_eq hf hinj hdet hV hsurj
      obtain ⟨Qp, -, hQp⟩ := Q.exists_isomorphic_padded
      exact ⟨Qp, hQp.trans (hkey t Q (hQ.trans hE))⟩
  have hface : ∀ top, ∀ c ∈ (if top then B else A).pts,
      ∀ᶠ x in 𝓝 ((c.1.proj, level top) : M × ℝ), ∀ t, F t x = x := by
    intro top c _
    have hev : ∀ᶠ h in 𝓝 (level top), h ∉ Icc (1 / 3 : ℝ) (2 / 3) := by
      refine isClosed_Icc.isOpen_compl.mem_nhds fun h => ?_
      cases top
      · norm_num [level] at h
      · norm_num [level] at h
    filter_upwards [(continuousAt_snd (p := ((c.1.proj, level top) : M × ℝ))).eventually hev]
      with x hx t
    exact hself t x (hfix' _ (f x.1, x.2) hx)
  obtain ⟨E, hPE, hEf⟩ := P.exists_isomorphic_of_family hWo hPW hFsm hF0 hS hface
  obtain ⟨P', hSP', hP'f⟩ := S'.exists_isomorphic_padded
  have hEP' : forgetParameters E.figure = forgetParameters P'.figure := by
    obtain ⟨-, T₁, hT₁⟩ := hH 1 ⟨zero_le_one, le_rfl⟩
    obtain ⟨Q, hQ⟩ := T₁.exists_figure_map_eq hf hinj hdet hV hsurj
    have hQS : forgetParameters Q.figure = forgetParameters S'.figure :=
      SurfaceFigure.map_injective hinj hdet (by
        rw [← forgetParameters_mapSurface, ← forgetParameters_mapSurface, hQ, ← hT', hfin, hT₁])
    rw [hP'f, hEf, ← hkey 1 Q (by rw [hQ, hT₁, hst, Real.smoothTransition.one_of_one_le le_rfl])]
    simp only [SurfaceFigure.padded, forgetParameters_sup, forgetParameters_mapSpace, hQS]
  exact (hSP.trans _ _ _ hPE).trans _ _ _ (Relation.EqvGen.trans _ _ _
    (Relation.EqvGen.rel _ _ (SurfaceDiagram.isotopicB_of_forgetParameters_eq hEP' hp₀))
    (Relation.EqvGen.symm _ _ hSP'))

end RibbonGraphB

end
