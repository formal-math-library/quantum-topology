/-
Motions of a diagram over a surface that stand still near two heights move the slab between them
isotopically, for the locality of skein categories in Cooke, Excision of skein categories and
factorisation homology.
-/
import Canon.Lemmas.RibbonGraph.Surface.Locality.Cut
import Canon.Lemmas.RibbonGraph.Surface.Slicing.Move

/-!
# Motions between two heights

Let a family of embeddings of a neighbourhood of a diagram `S` stand still near what lies at the
heights `a` and `b` and move nothing across them, and let it carry `S` to the diagrams `E` and
`E'`. Then the piece of `E` between the two heights is isomorphic to one with the figure of that
of `E'`, and `E'` has the cuts and the sections of `E` at the two heights.

## Main statements

* `RibbonGraphB.SurfaceDiagram.exists_isomorphic_slabPart_of_family`
-/

open CategoryTheory MonoidalCategory Set Function Filter Bundle TopologicalSpace
open scoped ContDiff Topology Manifold

universe v u

noncomputable section

namespace RibbonGraphB

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {M : Type*} [TopologicalSpace M] [ChartedSpace (ℝ × ℝ) M] [IsManifold 𝓘(ℝ, ℝ × ℝ) ∞ M]
  [IsOrientedAtlas M] [T2Space M] {U W : Opens M} {A B : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) U C}

namespace SurfaceDiagram

omit [T2Space M] in
/-- A map that moves nothing to or from the height `h` and is the identity near the points there
keeps a cut at `h` and its sections. -/
theorem IsCut.of_mapSpace {E E' : SurfaceDiagram U A B} {h : ℝ} (hcut : E.IsCut h)
    {Θ : M × ℝ → M × ℝ} (hfig : E'.figure = E.figure.mapSpace Θ)
    (hΘ : ContinuousOn Θ E.support)
    (hiff : ∀ y ∈ E.support, (Θ y).2 = h → y.2 = h)
    (hfix : ∀ y ∈ E.support, y.2 = h → ∀ᶠ y' in 𝓝 y, Θ y' = y') :
    E'.IsCut h ∧ ∀ Z : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) U C,
      Z.IsSection E.figure h → Z.IsSection E'.figure h := by
  set N : Set (M × ℝ) := interior {y | Θ y = y} with hN
  set K : Set (M × ℝ) := E.support \ N with hK
  have hKc : IsCompact K := E.isCompact_support.diff isOpen_interior
  have hmov : ∀ y ∈ K, 0 < |y.2 - h| ∧ 0 < |(Θ y).2 - h| := fun y hy => by
    have key : y.2 ≠ h := fun e => hy.2 (mem_interior_iff_mem_nhds.2 (hfix y hy.1 e))
    exact ⟨abs_pos.2 (sub_ne_zero.2 key), abs_pos.2 (sub_ne_zero.2 fun e => key (hiff y hy.1 e))⟩
  have hc : ContinuousOn (fun y => min |y.2 - h| |(Θ y).2 - h|) K :=
    continuous_min.comp_continuousOn ((continuous_snd.continuousOn.sub continuousOn_const).abs.prodMk
      ((continuous_snd.comp_continuousOn (hΘ.mono sdiff_subset)).sub continuousOn_const).abs)
  obtain ⟨δ₀, hδ₀, hle⟩ := hKc.exists_forall_le' hc (a := 0) fun y hy =>
    lt_min (hmov y hy).1 (hmov y hy).2
  obtain ⟨X, δ₁, hδ₁, hz₁, hw₁⟩ := hcut
  set δ : ℝ := min δ₁ (δ₀ / 2) with hδ
  have hδpos : 0 < δ := lt_min hδ₁ (half_pos hδ₀)
  have hδ₀' : δ < δ₀ := (min_le_right _ _).trans_lt (half_lt_self hδ₀)
  have hout : ∀ y ∈ E.support, (|y.2 - h| ≤ δ ∨ |(Θ y).2 - h| ≤ δ) → y ∈ N := fun y hy hd =>
    by_contra fun hn => by
      have h2 := le_min_iff.1 (hle y ⟨hy, hn⟩)
      rcases hd with hd | hd <;> linarith [h2.1, h2.2]
  have hid : ∀ y ∈ N, Θ y = y ∧ ∀ v, spaceMapDeriv Θ y v = v := fun y hy =>
    ⟨interior_subset (s := {y | Θ y = y}) hy, spaceMapDeriv_of_eventually_eq_id
      ((isOpen_interior.eventually_mem hy).mono fun y' hy' =>
        interior_subset (s := {y | Θ y = y}) hy')⟩
  have hwin : ∀ z, |z.1.2 - h| ≤ δ → (z ∈ E'.figure.1 ↔ z ∈ E.figure.1) := by
    intro z hz
    rw [hfig]
    simp only [SurfaceFigure.mapSpace, mem_image]
    constructor
    · rintro ⟨w, hw, rfl⟩
      obtain ⟨e, ed⟩ := hid _ (hout _ (E.fst_mem_support_of_mem_figure hw) (Or.inr hz))
      rw [e, ed, ed]
      exact hw
    · intro hw
      obtain ⟨e, ed⟩ := hid _ (hout _ (E.fst_mem_support_of_mem_figure hw) (Or.inl hz))
      exact ⟨z, hw, by rw [e, ed, ed]⟩
  refine ⟨⟨X, δ, hδpos, fun z hz => (hwin z hz).trans (hz₁ z (hz.trans (min_le_left _ _))),
    fun w hw q => ?_⟩, fun Z hZ => ?_⟩
  · rw [hfig] at hw
    obtain ⟨w, hw', rfl⟩ := hw
    show δ < |(Θ (w.1 q)).2 - h|
    by_contra hle'
    obtain ⟨e, -⟩ := hid _ (hout _ (E.apply_mem_support_of_mem_figure hw' q) (Or.inr (not_lt.1 hle')))
    rw [e] at hle'
    exact hle' ((min_le_left _ _).trans_lt (hw₁ w hw' q))
  · refine Eq.trans (Set.ext fun z => and_congr_left fun hz => ?_) hZ
    exact hwin z (by rw [hz, sub_self, abs_zero]; exact hδpos.le)

/-- **A motion between two heights.** A family of embeddings of a neighbourhood of `S` that
stands still near what lies at the heights `a` and `b` and moves nothing across them moves the
piece between these heights isotopically, and keeps the cuts and sections at the two heights. -/
theorem exists_isomorphic_slabPart_of_family (S E E' : SurfaceDiagram U A B) {a b : ℝ}
    (hab : a < b) {K : ℝ → M × ℝ → M × ℝ} {V : Set (M × ℝ)} (hV : IsOpen V)
    (hSV : S.support ⊆ V)
    (hK : ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)))
      (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) ∞ (fun z : ℝ × M × ℝ => K z.1 z.2) (univ ×ˢ V))
    (hinj : ∀ σ ∈ Icc (0 : ℝ) 1, InjOn (K σ) V)
    (hdet : ∀ σ ∈ Icc (0 : ℝ) 1, ∀ x ∈ V, 0 < det3 (spaceMapDeriv (K σ) x (1, 0, 0))
      (spaceMapDeriv (K σ) x (0, 1, 0)) (spaceMapDeriv (K σ) x (0, 0, 1)))
    (hup : ∀ σ ∈ Icc (0 : ℝ) 1, ∀ c, ∀ q ∈ unitSquare,
      0 < (spaceMapDeriv (K σ) (S.plaque c q) (spaceDeriv (S.plaque c) q (0, 1))).2.2)
    (hE : E.figure = S.figure.mapSpace (K 0)) (hE' : E'.figure = S.figure.mapSpace (K 1))
    (hfix : ∀ x ∈ S.support, (K 0 x).2 = a ∨ (K 0 x).2 = b →
      ∀ᶠ y in 𝓝 x, ∀ σ, K σ y = K 0 y)
    (hside : ∀ σ ∈ Icc (0 : ℝ) 1, ∀ x ∈ S.support, ∀ h, h = a ∨ h = b →
      ((K σ x).2 ≤ h ↔ (K 0 x).2 ≤ h) ∧ (h ≤ (K σ x).2 ↔ h ≤ (K 0 x).2))
    (hin : ∀ σ ∈ Icc (0 : ℝ) 1, ∀ x ∈ S.support, (K 0 x).2 ∈ Icc a b → (K σ x).1 ∈ W)
    (ha : E.IsCut a) (hb : E.IsCut b)
    {X Y : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) W C} (T : SurfaceDiagram W X Y)
    (hT : T.figure = E.figure.slabPart a b) :
    (∃ T' : SurfaceDiagram W X Y, T.SpaceIsotopic T' ∧ T'.figure = E'.figure.slabPart a b) ∧
      E'.IsCut a ∧ E'.IsCut b ∧ (∀ Z : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) U C,
        Z.IsSection E.figure a → Z.IsSection E'.figure a) ∧
      ∀ Z : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) U C,
        Z.IsSection E.figure b → Z.IsSection E'.figure b := by
  -- the maps relative to the first one
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  have hKat : ∀ σ, ∀ x ∈ V, ContMDiffAt (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ))
      (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) ∞ (K σ) x := fun σ x hx =>
    (hK.contMDiffAt ((isOpen_univ.prod hV).mem_nhds
      (show (σ, x) ∈ (univ : Set ℝ) ×ˢ V from ⟨mem_univ _, hx⟩))).comp x
      (contMDiffAt_const.prodMk contMDiffAt_id)
  have hloc : ∀ x ∈ V, IsLocalDiffeomorphAt (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ))
      (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) ∞ (K 0) x := fun x hx =>
    Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
      BoundarylessManifold.isInteriorPoint ((hV.eventually_mem hx).mono fun y hy => hKat 0 y hy)
      (bijective_mfderiv_of_det3_pos ((hKat 0 x hx).mdifferentiableAt (by simp)) (hdet 0 h0 x hx))
  obtain ⟨hVo, hFsm⟩ := isOpen_image_and_contMDiffOn_relativeMap hV hK (hinj 0 h0) hloc
  set F : ℝ → M × ℝ → M × ℝ := fun σ => relativeMap (K 0) (K σ) V with hF
  have hFapp : ∀ σ, ∀ x ∈ V, F σ (K 0 x) = K σ x := fun σ x hx =>
    relativeMap_apply (hinj 0 h0) hx
  have hFat : ∀ σ, ∀ x ∈ V, MDifferentiableAt (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ))
      (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) (F σ) (K 0 x) := fun σ x hx =>
    ((hFsm.contMDiffAt ((isOpen_univ.prod hVo).mem_nhds
      (show (σ, K 0 x) ∈ (univ : Set ℝ) ×ˢ (K 0 '' V) from
        ⟨mem_univ _, mem_image_of_mem _ hx⟩))).comp (K 0 x)
      (contMDiffAt_const.prodMk contMDiffAt_id)).mdifferentiableAt (by simp)
  have hFd : ∀ σ, ∀ x ∈ V, ∀ v, spaceMapDeriv (F σ) (K 0 x) (spaceMapDeriv (K 0) x v) =
      spaceMapDeriv (K σ) x v := by
    intro σ x hx v
    rw [← spaceMapDeriv_comp (hFat σ x hx) ((hKat 0 x hx).mdifferentiableAt (by simp))]
    exact spaceMapDeriv_congr ((hV.eventually_mem hx).mono fun y hy => hFapp σ y hy) v
  have hsupp : E.support = K 0 '' S.support := by
    rw [E.support_eq_figure, hE, SurfaceFigure.points_mapSpace, ← S.support_eq_figure]
  have hfixF : ∀ y ∈ E.support, y.2 = a ∨ y.2 = b → ∀ᶠ y' in 𝓝 y, ∀ σ, F σ y' = y' := by
    rw [hsupp]
    rintro _ ⟨x, hx, rfl⟩ he
    rw [← (IsLocalDiffeomorphOn.isLocalHomeomorphOn (s := V)
      fun x => hloc x.1 x.2).map_nhds_eq (hSV hx), Filter.eventually_map]
    exact ((hV.eventually_mem (hSV hx)).and (hfix x hx he)).mono fun y hy σ => by
      rw [hFapp σ y hy.1, hy.2 σ]
  have hsideF : ∀ σ ∈ Icc (0 : ℝ) 1, ∀ y ∈ E.support, ∀ h, h = a ∨ h = b →
      ((F σ y).2 ≤ h ↔ y.2 ≤ h) ∧ (h ≤ (F σ y).2 ↔ h ≤ y.2) := by
    rw [hsupp]
    rintro σ hσ _ ⟨x, hx, rfl⟩ h hh
    rw [hFapp σ x (hSV hx)]
    exact hside σ hσ x hx h hh
  have hEV : ∀ y ∈ E.support, y ∈ K 0 '' V := hsupp ▸ image_mono hSV
  -- the figure of the end
  have hE'F : E'.figure = E.figure.mapSpace (F 1) := by
    rw [hE, hE', SurfaceFigure.mapSpace_comp _
      (fun z hz => hFat 1 _ (hSV (S.fst_mem_support_of_mem_figure hz)))
      (fun z hz => (hKat 0 _ (hSV (S.fst_mem_support_of_mem_figure hz))).mdifferentiableAt (by simp))]
    exact S.mapSpace_figure_congr fun x hx =>
      (hV.eventually_mem (hSV hx)).mono fun y hy => (hFapp 1 y hy).symm
  have hkeep : ∀ h, h = a ∨ h = b → E.IsCut h → E'.IsCut h ∧
      ∀ Z : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) U C,
        Z.IsSection E.figure h → Z.IsSection E'.figure h := fun h hh hc =>
    hc.of_mapSpace hE'F
      (hFsm.continuousOn.comp (Continuous.prodMk_right (1 : ℝ)).continuousOn
        fun y hy => ⟨mem_univ _, hEV y hy⟩)
      (fun y hy e => le_antisymm ((hsideF 1 h1 y hy h hh).1.1 e.le)
        ((hsideF 1 h1 y hy h hh).2.1 e.ge))
      (fun y hy e => (hfixF y hy (hh.imp (fun e' => e.trans e') fun e' => e.trans e')).mono
        fun y' hy' => hy' 1)
  refine ⟨?_, (hkeep a (Or.inl rfl) ha).1, (hkeep b (Or.inr rfl) hb).1,
    (hkeep a (Or.inl rfl) ha).2, (hkeep b (Or.inr rfl) hb).2⟩
  obtain ⟨T', hT', hfig⟩ := E.exists_isomorphic_slabPart_of_motion hab T hT hVo
    (fun y hy _ => hEV y hy) hFsm
    (by rintro _ ⟨x, hx, rfl⟩; exact hFapp 0 x hx)
    (fun σ hσ => by
      rintro _ ⟨hy, -⟩ _ ⟨hy', -⟩ e
      rw [hsupp] at hy hy'
      obtain ⟨x, hx, rfl⟩ := hy
      obtain ⟨x', hx', rfl⟩ := hy'
      rw [hFapp σ x (hSV hx), hFapp σ x' (hSV hx')] at e
      rw [hinj σ hσ (hSV hx) (hSV hx') e])
    (fun σ hσ y hy _ => by
      rw [hsupp] at hy
      obtain ⟨x, hx, rfl⟩ := hy
      have h2 := hdet σ hσ x (hSV hx)
      rw [← hFd σ x (hSV hx), ← hFd σ x (hSV hx), ← hFd σ x (hSV hx)] at h2
      simp only [← spaceMapCLM_apply] at h2 ⊢
      rw [det3_map] at h2
      exact pos_of_mul_pos_left h2 (hdet 0 h0 x (hSV hx)).le)
    (fun σ hσ c q hq _ => by
      have hmem : (unitSquare.domRestrict (E.plaque c), Arrow.mk (E.colouring.coupon c)) ∈
          (S.figure.mapSpace (K 0)).2 := hE ▸ mem_range_self c
      obtain ⟨w, hw, e⟩ := hmem
      obtain ⟨c₀, hc₀⟩ := S.exists_plaque_eq_of_mem_figure hw
      have hval : ∀ y ∈ unitSquare, E.plaque c y = K 0 (S.plaque c₀ y) := fun y hy => by
        rw [hc₀ y hy]
        exact (congrFun (congrArg Prod.fst e) ⟨y, hy⟩).symm
      have hmV : S.plaque c₀ q ∈ V := hSV (Or.inr (mem_iUnion.2 ⟨c₀, q, hq, rfl⟩))
      rw [spaceDeriv_eq_spaceMapDeriv_of_eqOn hq hval
          ((S.plaque_contMDiff c₀).1.mdifferentiableAt (by simp))
          ((S.plaque_contMDiff c₀).2.differentiable (by simp) q)
          ((E.plaque_contMDiff c).1.mdifferentiableAt (by simp))
          ((E.plaque_contMDiff c).2.differentiable (by simp) q)
          ((hKat 0 _ hmV).mdifferentiableAt (by simp)).fst
          ((hKat 0 _ hmV).mdifferentiableAt (by simp)).snd (0, 1),
        hval q hq, hFd σ _ hmV]
      exact hup σ hσ c₀ q hq)
    (fun σ hσ y hy hyI => by
      have hs₁ := hsideF σ hσ y hy a (Or.inl rfl)
      have hs₂ := hsideF σ hσ y hy b (Or.inr rfl)
      refine ⟨?_, not_le.1 fun hle => not_le.2 hyI.1 (hs₁.1.1 hle),
        not_le.1 fun hle => not_le.2 hyI.2 (hs₂.2.1 hle)⟩
      rw [hsupp] at hy
      obtain ⟨x, hx, rfl⟩ := hy
      rw [hFapp σ x (hSV hx)]
      exact hin σ hσ x hx (Ioo_subset_Icc_self hyI))
    (fun top p hp => by
      obtain ⟨hXa, hYb⟩ := T.isSection_of_figure_eq_slabPart hab hT
      have hsec : (if top then Y else X).IsSection E.figure (if top then b else a) := by
        cases top
        exacts [hXa, hYb]
      set t : ℝ := if top then b else a with ht
      obtain ⟨hz, -⟩ := hsec.symm.subset (show (((p.1.proj, t), (0, 0, (1 : ℝ) * outward p.2.2),
          ((1 : ℝ) * (p.1.snd : ℝ × ℝ).1, (1 : ℝ) * (p.1.snd : ℝ × ℝ).2, (0 : ℝ)), p.2.1) :
            (M × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C) ∈ ((if top then Y else X).segments {t}).1 from
        ⟨p, hp, t, rfl, 1, one_pos, 1, one_pos, 0, rfl⟩)
      refine hfixF _ (E.fst_mem_support_of_mem_figure hz :) ?_
      cases top
      exacts [Or.inl rfl, Or.inr rfl])
  refine ⟨T', hT', hfig.trans ?_⟩
  rw [hE'F, SurfaceFigure.slabPart, E.inside_mapSpace_eq fun y hy => ?_]
  exact and_congr (hsideF 1 h1 y hy a (Or.inl rfl)).2 (hsideF 1 h1 y hy b (Or.inr rfl)).1

end SurfaceDiagram

end RibbonGraphB

end
