/-
Slicings of diagrams between their boundaries, for the locality of skein categories in Cooke,
Excision of skein categories and factorisation homology.
-/
import Canon.Lemmas.RibbonGraph.Surface.Locality.Invariance
import Canon.Lemmas.RibbonGraph.Surface.Locality.StackCuts
import Canon.Lemmas.RibbonGraph.Surface.Locality.StackMotion

/-!
# Slicings between the boundaries of a diagram

A list of cuts has a slicing between any sections at its ends, whose morphism over the surface
is that of the part of the diagram between the ends. A stack is isomorphic to a stack of
diagrams with lists of cuts isomorphic to its halves.

## Main statements

* `RibbonGraphB.SurfaceDiagram.IsSlabList.exists_isSlicing`
* `RibbonGraphB.SurfaceChain.IsSlicing.toHom_eq`
* `RibbonGraphB.SurfaceDiagram.IsStack.exists_isomorphic_isCutList`
-/

open CategoryTheory MonoidalCategory Set Function Filter Bundle TopologicalSpace
open scoped ContDiff Topology Manifold

universe w v u

noncomputable section

namespace RibbonGraphB

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {M : Type*} [TopologicalSpace M] [ChartedSpace (ℝ × ℝ) M] [IsManifold 𝓘(ℝ, ℝ × ℝ) ∞ M]
  [IsOrientedAtlas M] [T2Space M] {U : Opens M} {P : Opens M → Prop}
  {A B D : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) U C} {S : SurfaceDiagram U A B} {b : ℝ}

/-- A list of cuts has a slicing between every two sections at its ends. -/
theorem SurfaceDiagram.IsSlabList.exists_isSlicing : ∀ {l : List (Opens M × ℝ)} {a : ℝ}
    {X Y : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) U C}, S.IsCutList P a l b → a < b →
    X.IsSection S.figure a → Y.IsSection S.figure b →
    ∃ L : SurfaceChain P X Y, L.IsSlicing S a l
  | [], _, _, _, h, hab, _, _ => absurd (show _ = b from h) hab.ne
  | [(W, c)], a, X, Y, ⟨hW, h0, hac, hc, ha, hcc, hover, h⟩, _, hX, hY => by
    obtain rfl : c = b := h
    obtain ⟨T, hT⟩ := S.exists_figure_eq_slabPart ha hcc h0 hac hc (W := W) hover
      (X := X.restrict W (hX.mem_of_slab hover ⟨le_rfl, hac.le⟩))
      (Y := Y.restrict W (hY.mem_of_slab hover ⟨hac.le, le_rfl⟩)) hX hY
    exact ⟨.cons W hW _ _ T (.nil Y), rfl, hT, trivial⟩
  | (W, c) :: p :: l, a, X, Y, ⟨hW, h0, hac, hc, ha, hcc, hover, h⟩, _, hX, hY => by
    obtain ⟨Z, hZ⟩ := hcc.exists_isSection ⟨h0.trans hac.le, hc⟩
    obtain ⟨T, hT⟩ := S.exists_figure_eq_slabPart ha hcc h0 hac hc (W := W) hover
      (X := X.restrict W (hX.mem_of_slab hover ⟨le_rfl, hac.le⟩))
      (Y := Z.restrict W (hZ.mem_of_slab hover ⟨hac.le, le_rfl⟩)) hX hZ
    obtain ⟨L, hL⟩ := exists_isSlicing h (show c < b from h.lt) hZ hY
    exact ⟨.cons W hW _ _ T L, rfl, hT, hL⟩

/-- **The morphism of a slicing.** It is that of every diagram over the surface with the figure of
the diagram between the ends of the list. -/
theorem SurfaceChain.IsSlicing.toHom_eq (k : Type w) [CommRing k] (hP : ∀ W, P W → W ≤ U) :
    ∀ {l : List (Opens M × ℝ)} {a : ℝ} {X Y : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) U C}
      {L : SurfaceChain P X Y}, L.IsSlicing S a l → S.IsCutList P a l b → a < b →
      ∀ T : SurfaceDiagram U X Y, T.figure = S.figure.slabPart a b → L.toHom k hP = T.toHom k
  | [], _, _, _, _, _, h, hab, _, _ => absurd (show _ = b from h) hab.ne
  | [(W, c)], a, _, _, .cons _ hW hX hY T' (.nil _), hL, h, _, T, hT => by
    obtain ⟨-, hT', -⟩ := hL
    obtain rfl : c = b := h.2.2.2.2.2.2.2
    refine (Category.comp_id _).trans ?_
    exact SurfaceRibbonCat.toHom_eq_of_figure_eq k (hT.trans hT'.symm)
  | (W, c) :: p :: l, a, _, Z, .cons (Y := Y) _ hW hX hY T₀ L, hL, h, _, T, hT => by
    obtain ⟨-, hT₀, hL⟩ := hL
    obtain ⟨-, h0, hac, hc, -, hcc, -, h⟩ := h
    obtain ⟨hb, hbI⟩ := h.end_mem hcc ⟨h0.trans hac.le, hc⟩
    have hY' : Y.IsSection S.figure c := (T₀.isSection_of_figure_eq_slabPart hac hT₀).2
    have hZ : Z.IsSection S.figure b :=
      (T.isSection_of_figure_eq_slabPart (hac.trans h.lt) hT).2
    obtain ⟨T₁, hT₁⟩ := S.exists_figure_eq_slabPart hcc hb (h0.trans hac.le)
      (show c < b from h.lt) hbI.2 (W := U) (fun x hx _ => S.fst_mem_of_mem_support hx)
      (X := Y) (Y := Z) hY' hZ
    have e := SurfaceRibbonCat.toHom_comp_of_slabPart (S := S) k hac h.lt
      (T₀ := T₀.inclusion (hP _ hW)) (T₁ := T₁) (T := T) hT₀ hT₁ hT
    exact (congrArg (CategoryStruct.comp _) (toHom_eq k hP hL h h.lt T₁ hT₁)).trans e
  | [(_, _)], _, _, _, .cons _ _ _ _ _ (.cons _ _ _ _ _ _), hL, _, _, _, _ => hL.2.2.elim
  | _ :: _, _, _, _, .nil _, hL, _, _, _, _ => hL.elim

namespace SurfaceDiagram

/-- **Cuts in one half.** The half of a diagram made of two halves can be replaced by an
isomorphic one with a list of cuts. -/
theorem exists_half_isCutList (hP : IsFineBasisOn U P)
    {A' B' A'' B'' : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) U C}
    {H : SurfaceDiagram U A D} {T : SurfaceDiagram U A' B'} {O : SurfaceDiagram U A'' B''}
    {top : Bool} (hH : H.figure =
      T.figure.mapSpace (surfaceSqueeze top) ⊔ O.figure.mapSpace (surfaceSqueeze (!top))) :
    ∃ (T' : SurfaceDiagram U A' B') (H' : SurfaceDiagram U A D), T.SpaceIsotopic T' ∧
      H.SpaceIsotopic H' ∧ H'.figure =
        T'.figure.mapSpace (surfaceSqueeze top) ⊔ O.figure.mapSpace (surfaceSqueeze (!top)) ∧
      ∃ l, T'.IsCutList P 0 l 1 := by
  obtain ⟨Φ, K, hΦ, hKc, hK, h0, hid, hmot, -, hrefine⟩ := T.exists_refining_motion hP
    (F := fun _ x => x) contMDiff_snd (fun _ _ _ _ _ => rfl) T.isStageFamily_id.stage
    (ι := Empty) Empty.elim (fun i => i.elim) Empty.elim fun i => i.elim
  have h00 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have hTid : T.figure = T.figure.mapSpace fun x => x := (SurfaceFigure.mapSpace_id _).symm
  obtain ⟨H₁, hH₁, e₁⟩ := exists_isomorphic_of_half_motion hH (Φ := fun σ => Φ σ 0)
    (hΦ.comp (contMDiff_fst.prodMk (contMDiff_const.prodMk contMDiff_snd))) hKc hK (h0 0)
    (fun σ => hid σ 0) (fun σ hσ => (hmot σ hσ 0 h00).1.1.1)
    (fun σ hσ => (hmot σ hσ 0 h00).1.2) (fun σ hσ => ((hmot σ hσ 0 h00).2.2 T hTid).1)
  obtain ⟨-, T₁, hT₁, hfig⟩ := (hmot 1 ⟨zero_le_one, le_rfl⟩ 0 h00).2.2 T hTid
  obtain ⟨l, hl, -⟩ := hrefine 0 h00 T₁ hfig
  obtain ⟨V, ε, hR, -⟩ := exists_isRoom hP hl (fun _ => U)
    fun _ _ _ x hx _ => T₁.fst_mem_of_mem_support hx
  obtain ⟨T₂, hT₂⟩ := hR.exists_isStraightened hR.pos le_rfl
  obtain ⟨F, L, hF, hLU, e₂, -⟩ := hT₂.motion
  obtain ⟨T₃, hT₃, e₃⟩ := T₁.exists_isomorphic_of_horizontalMotion hF hLU
  obtain ⟨H₂, hH₂, e₄⟩ := exists_isomorphic_of_half_motion
    (H := H₁) (T := T₁) (O := O) (top := top) (hfig.symm ▸ e₁) hF.contMDiff hF.isCompact hLU
    hF.zero hF.eq_self (fun σ _ => hF.injective σ) (fun σ _ => hF.det3_pos σ)
    fun σ _ c q hq => by
      rw [hF.spaceMapDeriv_height]
      exact T₁.plaque_upward c q hq
  refine ⟨T₃, H₂, hT₁.trans _ _ _ hT₃, hH₁.trans _ _ _ hH₂, e₃.symm ▸ e₄, shiftList ε l,
    hT₂.isCutList.transfer fun t ht => ?_⟩
  obtain ⟨-, -, -, -, -, -, h₁, h₂, h₃⟩ := hT₂.isCutList.of_mem_slabs ht
  have ee := e₃.trans e₂.symm
  refine ⟨h₁.congr ee, h₂.congr ee, fun x hx => h₃ x ?_⟩
  rwa [support_eq_figure, ← ee, ← support_eq_figure]

/-- **Cuts in a stack.** A stack is isomorphic to a stack of diagrams with lists of cuts that are
isomorphic to its halves. -/
theorem IsStack.exists_isomorphic_isCutList (hP : IsFineBasisOn U P)
    {F : SurfaceDiagram U A B} {G : SurfaceDiagram U B D} {H : SurfaceDiagram U A D}
    (hH : F.IsStack G H) :
    ∃ (F' : SurfaceDiagram U A B) (G' : SurfaceDiagram U B D) (H' : SurfaceDiagram U A D),
      F.SpaceIsotopic F' ∧ G.SpaceIsotopic G' ∧ H.SpaceIsotopic H' ∧ F'.IsStack G' H' ∧
      (∃ l, F'.IsCutList P 0 l 1) ∧ ∃ l, G'.IsCutList P 0 l 1 := by
  obtain ⟨F', H₁, hF, hH₁, e₁, hl⟩ := exists_half_isCutList (H := H) (T := F) (O := G)
    (top := false) hP (Prod.ext hH.1 hH.2)
  obtain ⟨G', H₂, hG, hH₂, e₂, hl'⟩ := exists_half_isCutList (H := H₁) (T := G) (O := F')
    (top := true) hP (e₁.trans (sup_comm _ _))
  have e := e₂.trans (sup_comm _ _)
  exact ⟨F', G', H₂, hF, hG, hH₁.trans _ _ _ hH₂,
    ⟨congrArg Prod.fst e, congrArg Prod.snd e⟩, hl, hl'⟩

end SurfaceDiagram

end RibbonGraphB

end
