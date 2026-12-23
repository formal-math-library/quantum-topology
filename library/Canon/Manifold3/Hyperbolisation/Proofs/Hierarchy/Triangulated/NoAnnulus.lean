/-
A least cut surface of a level has no accidental annulus.
-/
import Canon.Bridge.Proofs.Manifold.SmoothOrientation
import Canon.Bridge.Proofs.Manifold3.AnnularSurgery.NoAnnulus
import Canon.Bridge.Proofs.Manifold3.AnnularSurgery.SurfaceFamily
import Canon.Bridge.Proofs.Manifold.OrientableHalfSpace
import Canon.Bridge.Proofs.Manifold3.TorsionFree.Irreducible
import Canon.Manifold3.Hyperbolisation.Proofs.Hierarchy.RimNormal.LevelStage
import Canon.Manifold3.Hyperbolisation.Proofs.Hierarchy.Triangulated.CopyNear
import Canon.Manifold3.Hyperbolisation.Proofs.Hierarchy.Triangulated.CuspFrontier
import Canon.Manifold3.Hyperbolisation.Proofs.Hierarchy.Triangulated.NormalMeasure
import Canon.Manifold3.Hyperbolisation.Proofs.Hierarchy.Triangulated.RimNoncompact
import Canon.Manifold3.Hyperbolisation.Proofs.Hierarchy.Triangulated.TopLevel
import Canon.Manifold3.Hyperbolisation.Proofs.Hierarchy.Triangulated.TowerStrips

/-!
# No accidental annulus at a least cut surface of a level

A least cut surface of a stage is least in a surgery-closed family for the complexity that counts
its rim circles outside the cusp part less its frontier, by a least copy near a homeomorphism; at
the first level the family is that of classes that are not fibred.  A component of that part that
is kept lies in an annulus or is a torus, so the surgery along annuli applies.

## Main results

* `Manifold3.Hyperbolisation.IsCopy.noAnnulus`

This file contains auxiliary lemmas only.
-/

noncomputable section

open Set Function Topology TopManifold
open NormalSurfaces.Haken.Hierarchy (IsCutSurface IsTopCutSurface IsSurgeryClosed cuspComplexity
  isSurgeryClosed_isCutSurface isSurgeryClosed_isTopCutSurface isIrreducible_side)
open scoped Manifold ContDiff Pointwise

namespace Manifold3.Hyperbolisation

/-- A kept lifted cusp component less the frontier is connected and not empty. -/
private theorem IsTowerShape.kept_open_part {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {A C L P : Set E} (h : IsTowerLevel A C L P) (hs : IsTowerShape A C L) {W : Type}
    [TopologicalSpace W] {p : W → A} (hp : Canon.IsUniversalCover p)
    {g : Canon.deckTransformations p} (hg : g ≠ 1) {w : W} (hw : (p w : E) ∈ C)
    (hQ : g • connectedComponentIn (p ⁻¹' (Subtype.val ⁻¹' C)) w =
      connectedComponentIn (p ⁻¹' (Subtype.val ⁻¹' C)) w) :
    let R := connectedComponentIn (p ⁻¹' (Subtype.val ⁻¹' C)) w ∩
      p ⁻¹' (Subtype.val ⁻¹' (C \ outerBoundary A C))
    R.Nonempty ∧ IsPreconnected R := by
  intro R
  obtain ⟨I, hI, ψ, -, -, -, -, -, -, hψ⟩ := hs.exists_cusp_chart h hp hg hw hQ
  have hIc : IsClosed I ∧ Convex ℝ I ∧ (0 : ℝ) ∈ interior I := by
    rcases hI with rfl | rfl
    · simp [convex_univ]
    · simp [isClosed_Icc, convex_Icc]
  let J : Set ↥((univ : Set ℝ) ×ˢ I) := Subtype.val ⁻¹' ((univ : Set ℝ) ×ˢ interior I)
  have hR : R = (fun x => (ψ x : W)) '' J := by
    ext y
    constructor
    · rintro ⟨hy, hyC, hyO⟩
      refine ⟨ψ.symm ⟨y, hy⟩, ⟨mem_univ _, ?_⟩, by simp⟩
      rw [← self_sdiff_frontier]
      refine ⟨(ψ.symm ⟨y, hy⟩).2.2, fun hf => hyO ?_⟩
      simpa using (hψ _).2.2 hf
    · rintro ⟨x, ⟨-, hx⟩, rfl⟩
      rw [← self_sdiff_frontier] at hx
      exact ⟨(ψ x).2, connectedComponentIn_subset (p ⁻¹' (Subtype.val ⁻¹' C)) w (ψ x).2,
        fun hO => hx.2 ((hψ x).2.1 hO)⟩
  rw [hR]
  refine ⟨Set.Nonempty.image _
    ⟨⟨((0 : ℝ), 0), mem_univ _, interior_subset hIc.2.2⟩, mem_univ _, hIc.2.2⟩,
    IsPreconnected.image ?_ _
    (continuous_subtype_val.comp ψ.continuous).continuousOn⟩
  rw [← IsInducing.subtypeVal.isPreconnected_image, Subtype.image_preimage_coe,
    inter_eq_right.2 (prod_mono Subset.rfl interior_subset)]
  exact (convex_univ.prod hIc.2.1.interior).isPreconnected

variable {N : Type} [TopologicalSpace N] [T2Space N] [SigmaCompactSpace N]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N] {k : N → ℝ}
  [ChartedSpace (EuclideanHalfSpace 3) {x // 0 ≤ k x}] [IsManifold (𝓡∂ 3) ∞ {x // 0 ≤ k x}]
  {d : LevelDatum towerInvariant {x // 0 ≤ k x}} {S₀ : Set {x // 0 ≤ k x}} {S H : Set d.E}

/-- No accidental annulus, from a surgery-closed family in which the surface is least. -/
private theorem IsCopy.noAnnulus_of_family (oN : Canon.ManifoldOrientation (𝓡 3) N)
    (hk : Canon.Chartwise.IsStage univ k)
    (hval : ContMDiff (𝓡∂ 3) (𝓡 3) ∞ (Subtype.val : {x // 0 ≤ k x} → N))
    (hbd : Canon.manifoldBoundary 3 {x // 0 ≤ k x} = {x : {x // 0 ≤ k x} | k x = 0})
    (hinv : ∀ r : N → {x // 0 ≤ k x}, (∀ x : {x // 0 ≤ k x}, r x = x) →
      ContMDiffOn (𝓡 3) (𝓡∂ 3) ∞ r {x | 0 ≤ k x})
    (h : IsCopy d S₀ S H)
    (hmin : copyComplexity d S₀ = (cutWeight d.carrier d.cusp d.sides S : WithTop (ℕ ×ₗ ℕ)))
    {F : Set {x // 0 ≤ k x} → Prop} (hF : IsSurgeryClosed F) (hSF : F S₀)
    (hleast : ∀ U, F U → surfaceMeasure d S₀ ≤ surfaceMeasure d U)
    (hfront : S ∩ d.cusp ∩ outerBoundary d.carrier d.cusp ⊆ d.sides)
    (honce : ∀ (W : Type) [TopologicalSpace W] (p : W → d.carrier), Canon.IsUniversalCover p →
      ∀ u v : W, IsPreconnected (connectedComponentIn (p ⁻¹' (Subtype.val ⁻¹' S)) u ∩
        connectedComponentIn (p ⁻¹' (Subtype.val ⁻¹' d.cusp)) v))
    (harc : ∀ (W : Type) [TopologicalSpace W] (p : W → d.carrier), Canon.IsUniversalCover p →
      ∀ w ∈ p ⁻¹' (Subtype.val ⁻¹' S ∩ Subtype.val ⁻¹' d.cusp), IsPreconnected
        (connectedComponentIn (p ⁻¹' (Subtype.val ⁻¹' S ∩ Subtype.val ⁻¹' d.cusp)) w \
          p ⁻¹' (Subtype.val ⁻¹' d.sides))) :
    ∀ (W : Type) [TopologicalSpace W] (p : W → d.carrier), Canon.IsUniversalCover p →
    ∀ g : Canon.deckTransformations p, g ≠ 1 → ∀ e v : W, (p e : d.E) ∈ S →
      (p v : d.E) ∈ d.cusp →
      g • connectedComponentIn (p ⁻¹' (Subtype.val ⁻¹' S)) e =
        connectedComponentIn (p ⁻¹' (Subtype.val ⁻¹' S)) e →
      g • connectedComponentIn (p ⁻¹' (Subtype.val ⁻¹' d.cusp)) v =
        connectedComponentIn (p ⁻¹' (Subtype.val ⁻¹' d.cusp)) v →
      (connectedComponentIn (p ⁻¹' (Subtype.val ⁻¹' S)) e ∩
        connectedComponentIn (p ⁻¹' (Subtype.val ⁻¹' d.cusp)) v).Nonempty := by
  intro W _ p hp g hg e v he hv hgS hgC
  have := ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 3)) N
  have : CompactSpace {x // 0 ≤ k x} :=
    isCompact_iff_compactSpace.1 hk.isCompactSide.isCompact
  have : ConnectedSpace {x // 0 ≤ k x} := isConnected_iff_connectedSpace.1 hk.isConnected
  have hor : Canon.IsOrientableManifold 3 {x // 0 ≤ k x} :=
    hk.isCompactSide.isOrientableManifold (Canon.isOrientableManifold_of_manifoldOrientation oN)
  have hs : IsTowerShape d.carrier d.cusp d.sides := d.property.1
  set C' : Set d.carrier := Subtype.val ⁻¹' d.cusp with hC'
  set Oc : Set d.carrier := Subtype.val ⁻¹' (d.cusp \ outerBoundary d.carrier d.cusp) with hOc
  have hOC : Oc ⊆ C' := fun a ha => ha.1
  have hCB : C' ⊆ boundary 3 d.carrier := fun a ha => by
    obtain ⟨y, hy, hya⟩ := d.level.cusp_subset ha
    exact Subtype.ext hya ▸ hy
  -- the space of the surface
  obtain ⟨g₀, hg₀⟩ := h.exists_homeomorph
  have huniv : connectedComponent d.point = univ := PreconnectedSpace.connectedComponent_eq_univ _
  let G : {x // 0 ≤ k x} ≃ₜ d.carrier :=
    ((Homeomorph.Set.univ _).symm.trans (Homeomorph.setCongr huniv.symm)).trans g₀
  have himage : ∀ Z : Set d.carrier, Subtype.val '' (g₀ ⁻¹' Z) = G ⁻¹' Z := fun Z => by
    ext x
    exact ⟨fun ⟨y, hy, hyx⟩ => by subst hyx; exact hy, fun hx => ⟨⟨x, huniv ▸ mem_univ x⟩, hx, rfl⟩⟩
  have hGS : G ⁻¹' (Subtype.val ⁻¹' S) = S₀ := by
    rw [← hg₀, ← himage, preimage_image_eq _ g₀.injective, image_preimage_eq_inter_range,
      Subtype.range_coe, huniv, inter_univ]
  let p' : W → {x // 0 ≤ k x} := G.symm ∘ p
  have hp' : Canon.IsUniversalCover p' := ⟨hp.isCoveringMap.homeomorph_comp G.symm,
    G.symm.surjective.comp hp.surjective, hp.simplyConnectedSpace⟩
  have hpre : ∀ Z : Set d.carrier, p' ⁻¹' (G ⁻¹' Z) = p ⁻¹' Z := fun Z => by
    ext w
    simp [p']
  have hB : G ⁻¹' boundary 3 d.carrier = Canon.manifoldBoundary 3 {x // 0 ≤ k x} := by
    rw [← boundary_eq_other_of_chartedSpace (n := 3) (X := {x // 0 ≤ k x}),
      ← TopManifold.image_boundary G, preimage_image_eq _ G.injective]
  let φ : Canon.deckTransformations p' →* Canon.deckTransformations p :=
    MonoidHom.mk' (fun δ => ⟨δ.1, fun w => G.symm.injective (δ.2 w)⟩) fun _ _ => rfl
  have hφ1 : ∀ δ, φ δ = 1 → δ = 1 := fun δ hδ => by
    have h1 : (φ δ).1 = (1 : Canon.deckTransformations p).1 := congrArg Subtype.val hδ
    exact Subtype.ext h1
  let g' : Canon.deckTransformations p' := ⟨g.1, fun w => congrArg G.symm (g.2 w)⟩
  have hg' : g' ≠ 1 := fun hg1 => hg (by rw [← map_one φ, ← hg1]; rfl)
  -- a kept component over the part less the frontier
  have hkept : ∀ {δ : Canon.deckTransformations p}, δ ≠ 1 → ∀ {w : W}, p w ∈ Oc →
      δ • connectedComponentIn (p ⁻¹' C') w = connectedComponentIn (p ⁻¹' C') w →
      connectedComponentIn (p ⁻¹' Oc) w = connectedComponentIn (p ⁻¹' C') w ∩ p ⁻¹' Oc :=
    fun {δ} hδ {w} hw hfix => Subset.antisymm
      (subset_inter (connectedComponentIn_mono _ (preimage_mono hOC))
        (connectedComponentIn_subset _ _))
      ((hs.kept_open_part d.level hp hδ (hOC hw) hfix).2.subset_connectedComponentIn
        ⟨mem_connectedComponentIn (hOC hw), hw⟩ inter_subset_right)
  have hfix : ∀ {δ : Canon.deckTransformations p} {w : W}, p w ∈ Oc →
      δ • connectedComponentIn (p ⁻¹' Oc) w = connectedComponentIn (p ⁻¹' Oc) w →
      δ • connectedComponentIn (p ⁻¹' C') w = connectedComponentIn (p ⁻¹' C') w :=
    fun {δ w} hw hδ => (Canon.smul_connectedComponentIn_preimage δ C' (hOC hw)).trans
      (connectedComponentIn_eq (connectedComponentIn_mono _ (preimage_mono hOC)
        (hδ ▸ smul_mem_smul_set (mem_connectedComponentIn hw)))).symm
  -- a point of the kept component off the frontier
  obtain ⟨⟨v', hv'P, hv'O⟩, -⟩ := hs.kept_open_part d.level hp hg hv hgC
  have hPv' := connectedComponentIn_eq hv'P
  have hgC' : g • connectedComponentIn (p ⁻¹' C') v' = connectedComponentIn (p ⁻¹' C') v' :=
    hPv' ▸ hgC
  have hgO : g • connectedComponentIn (p ⁻¹' Oc) v' = connectedComponentIn (p ⁻¹' Oc) v' := by
    rw [hkept hg hv'O hgC', smul_set_inter, hgC']
    congr 1
    refine Subset.antisymm ?_ fun y hy => ⟨g⁻¹ • y, ?_, smul_inv_smul g y⟩
    · rintro _ ⟨y, hy, rfl⟩
      show p (g • y) ∈ Oc
      rwa [show p (g • y) = p y from g.2 y]
    · show p (g⁻¹ • y) ∈ Oc
      rwa [show p (g⁻¹ • y) = p y from (g⁻¹).2 y]
  suffices hgoal : (connectedComponentIn (p' ⁻¹' S₀) e ∩
      connectedComponentIn (p' ⁻¹' (G ⁻¹' Oc)) v').Nonempty by
    rw [← hGS, hpre, hpre] at hgoal
    exact hgoal.mono (inter_subset_inter_right _
      (hPv' ▸ connectedComponentIn_mono _ (preimage_mono hOC)))
  -- no torsion
  have := hor.1.secondCountable
  have hirr := isIrreducible_side oN hk.isCompactSide hk.spheresBoundBalls
  have : LocallyPathConnectedSpace {x // 0 ≤ k x} :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanHalfSpace 3) _
  have : LocallyPathConnectedSpace W := hp'.isCoveringMap.locallyPathConnectedSpace
  let Λ := TorusTheorem.deckLoopEquiv hp' e
  have : Infinite (FundamentalGroup {x // 0 ≤ k x} (p' e)) := by
    refine Infinite.of_injective (fun n : ℤ => Λ (g' ^ n))
      (Λ.injective.comp (injective_zpow_iff_not_isOfFinOrder.2 fun hfin => hg ?_))
    exact hs.eq_one_of_isOfFinOrder d.level hp hv hgC (φ.isOfFinOrder hfin)
  have htf : ∀ δ : Canon.deckTransformations p', δ ≠ 1 → ¬ IsOfFinOrder δ := fun δ hδ hfin =>
    hδ (Λ.injective ((Manifold3.eq_one_of_isOfFinOrder_of_irreducible
      (Bridge.isOrientableB_halfSpace_of_isOrientableManifold hor) hirr
      (Λ.toMonoidHom.isOfFinOrder hfin)).trans (map_one Λ).symm))
  refine Canon.nonempty_inter_of_smul_eq oN hk.isCompactSide hk.spheresBoundBalls hval hbd hinv hF
    hSF (O := G ⁻¹' Oc) (hB ▸ preimage_mono (hOC.trans hCB)) ?_ (fun U hU => ?_) hp' ?_ ?_ htf hg'
    (e := e) (v := v') ?_ (by show G (G.symm (p v')) ∈ Oc; rwa [G.apply_symm_apply]) ?_ ?_ ?_
  · -- open in the boundary
    have hopen : Oc = boundary 3 d.carrier ∩ (closure (boundary 3 d.carrier \ C'))ᶜ := by
      rw [hOc, hC', ← preimage_outerBoundary]
      exact Subset.antisymm (fun a ha => ⟨hCB ha.1, ha.2⟩) fun a ⟨hb, ho⟩ => ⟨by_contra fun hc =>
        ho (by rw [mem_preimage, ← mem_preimage (f := Subtype.val), preimage_outerBoundary];
               exact subset_closure ⟨hb, hc⟩), ho⟩
    rw [hopen, preimage_inter, hB, preimage_inter, Subtype.coe_preimage_self, univ_inter]
    exact (isClosed_closure.isOpen_compl.preimage G.continuous).preimage continuous_subtype_val
  · rw [← himage]
    exact cuspComplexity_le_of_minimal_surface hor h hmin (hs.outside_connected d.level) hg₀
      (hF.isCutSurface hU) (hleast U hU)
  · -- a lifted rim arc stays one without the sides
    intro u w
    rw [← hGS, hpre, hpre]
    refine isPreconnected_of_forall_pair fun y hy y₁ hy₁ => ?_
    obtain ⟨⟨hyS, hyO⟩, hzS, hzO⟩ := hy, hy₁
    have hyO' := connectedComponentIn_subset (p ⁻¹' Oc) _ hyO
    have hyS' := connectedComponentIn_subset (p ⁻¹' (Subtype.val ⁻¹' S)) _ hyS
    set Z := connectedComponentIn (p ⁻¹' (Subtype.val ⁻¹' S ∩ C')) y \
      p ⁻¹' (Subtype.val ⁻¹' d.sides)
    have hout : d.sides ⊆ d.cusp ∩ outerBoundary d.carrier d.cusp :=
      hs.sides_subset_frontier d.level.sides_subset
    have hyZ : y ∈ Z := ⟨mem_connectedComponentIn ⟨hyS', hOC hyO'⟩, fun hL => hyO'.2 (hout hL).2⟩
    have hZ : IsPreconnected Z := harc W p hp y ⟨hyS', hOC hyO'⟩
    have hZO : Z ⊆ p ⁻¹' (Subtype.val ⁻¹' S) ∩ p ⁻¹' Oc := fun a ⟨ha, haL⟩ => by
      obtain ⟨haS, haC⟩ := connectedComponentIn_subset _ _ ha
      exact ⟨haS, haC, fun hao => haL (hfront ⟨⟨haS, haC⟩, hao⟩)⟩
    refine ⟨Z, subset_inter ?_ ?_, hyZ, ⟨?_, fun hL =>
      (connectedComponentIn_subset (p ⁻¹' Oc) _ hzO).2 (hout hL).2⟩, hZ⟩
    · rw [connectedComponentIn_eq hyS]
      exact hZ.subset_connectedComponentIn hyZ (hZO.trans inter_subset_left)
    · rw [connectedComponentIn_eq hyO]
      exact hZ.subset_connectedComponentIn hyZ (hZO.trans inter_subset_right)
    · refine (honce W p hp y y).subset_connectedComponentIn
        ⟨mem_connectedComponentIn hyS', mem_connectedComponentIn (hOC hyO')⟩
        (inter_subset_inter (connectedComponentIn_subset _ _) (connectedComponentIn_subset _ _))
        ⟨(connectedComponentIn_eq hyS).symm ▸ hzS, ?_⟩
      refine connectedComponentIn_mono _ (preimage_mono hOC) ?_
      exact (connectedComponentIn_eq hyO).symm ▸ hzO
  · -- malnormality
    intro δ hδ a b ha hb hδa hδb
    have ha' : p a ∈ Oc := by simpa [p'] using ha
    have hb' : p b ∈ Oc := by simpa [p'] using hb
    rw [hpre] at hδa hδb ⊢
    have hne : φ δ ≠ 1 := fun h1 => hδ (hφ1 δ h1)
    have hca := hfix (δ := φ δ) ha' hδa
    have hcb := hfix (δ := φ δ) hb' hδb
    rw [hkept hne ha' hca, hkept hne hb' hcb,
      d.property.2 W p hp (φ δ) hne a b (hOC ha') (hOC hb') hca hcb]
  · show G.symm (p e) ∈ S₀
    rw [← hGS]
    simpa using he
  · rw [← hGS, hpre]
    exact hgS
  · rw [hpre]
    exact hgO
  · -- the component lies in a band or is a torus
    set a := p v' with hadef
    have hpa : p' v' = G.symm a := rfl
    rw [hpa]
    have haC : (a : d.E) ∈ d.cusp := hv'O.1
    have hcomp : connectedComponentIn (G ⁻¹' Oc) (G.symm a) =
        G ⁻¹' connectedComponentIn Oc a := by
      rw [← G.image_symm]
      exact (G.symm.image_connectedComponentIn hv'O).symm
    have hsub : connectedComponentIn Oc a ⊆ connectedComponentIn C' a ∩ Oc :=
      subset_inter (connectedComponentIn_mono _ hOC) (connectedComponentIn_subset _ _)
    obtain ⟨O, hO, hOR⟩ := d.level.isOpen_inner a haC
    have hR : connectedComponentIn C' a ∩ Oc = boundary 3 d.carrier ∩ O := by
      rw [← hOR]
      ext b
      refine ⟨fun hb => ⟨hb.1, fun hb' => hb.2.2 hb'.2⟩, fun hb => ⟨hb.1, ?_⟩⟩
      exact ⟨connectedComponentIn_subset C' a hb.1, fun ho =>
        hb.2 ⟨connectedComponentIn_subset C' a hb.1, ho⟩⟩
    have hRo : IsOpen (Subtype.val ⁻¹' (G ⁻¹' (connectedComponentIn C' a ∩ Oc)) :
        Set (Canon.manifoldBoundary 3 {x // 0 ≤ k x})) := by
      rw [hR, preimage_inter, hB, preimage_inter, Subtype.coe_preimage_self, univ_inter]
      exact (hO.preimage G.continuous).preimage continuous_subtype_val
    obtain ⟨hCa, eT, heT⟩ := exists_component_homeomorph
      (d.level.cusp_subset.trans (setBoundary_subset _)) haC
    rw [hcomp]
    rcases hs.cusp_cases _ haC with ⟨hdis, ⟨et⟩⟩ | ⟨ea, hea⟩ | ⟨er, -⟩
    · have hsubO : connectedComponentIn C' a ⊆ Oc := fun b hb =>
        ⟨connectedComponentIn_subset C' a hb,
          fun ho => disjoint_left.1 hdis (hCa.le hb) (.inr ho)⟩
      have heq : connectedComponentIn Oc a = connectedComponentIn C' a :=
        Subset.antisymm (hsub.trans inter_subset_left)
          (isPreconnected_connectedComponentIn.subset_connectedComponentIn
            (mem_connectedComponentIn (F := C') haC) hsubO)
      refine .inr ⟨_, ⟨((et.trans eT).trans (Homeomorph.setCongr hCa.symm)).trans
        (G.symm.image _ |>.trans (Homeomorph.setCongr ((congrFun G.image_symm _).trans
          (congrArg _ heq.symm))))⟩, ?_, rfl, fun z => ?_⟩
      · rw [heq]
        rwa [inter_eq_left.2 hsubO] at hRo
      · have hinj := hs.injective.image G.symm
        rw [G.image_symm] at hinj
        refine (injective_iff_map_eq_one _).2 fun l hl => ?_
        induction l using Path.Homotopic.Quotient.ind with | mk γ => ?_
        have hsC : G ⁻¹' connectedComponentIn Oc a ⊆ G ⁻¹' C' :=
          preimage_mono (hsub.trans (inter_subset_left.trans (connectedComponentIn_subset _ _)))
        let j : C(↥(G ⁻¹' connectedComponentIn Oc a), ↥(G ⁻¹' C')) :=
          ⟨Set.inclusion hsC, continuous_inclusion hsC⟩
        have h1 : (γ.map j.continuous).Homotopic (Path.refl _) :=
          Path.Homotopic.Quotient.eq.1 (hinj ⟨z.1, hsC z.2⟩
            (a₁ := FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (γ.map j.continuous)))
            (a₂ := 1) (hl.trans (map_one _).symm))
        refine Path.Homotopic.Quotient.eq.2 ?_
        obtain ⟨K⟩ := h1
        have hzC : G z.1 ∈ connectedComponentIn C' a := heq ▸ z.2
        have hKin : ∀ q, (K q : {x // 0 ≤ k x}) ∈ G ⁻¹' connectedComponentIn Oc a := by
          intro q
          show G (K q : {x // 0 ≤ k x}) ∈ connectedComponentIn Oc a
          refine heq.ge (connectedComponentIn_eq hzC ▸ ?_)
          exact (isPreconnected_range
            (G.continuous.comp (continuous_subtype_val.comp K.continuous))
            ).subset_connectedComponentIn ⟨(0, 0), by simp [K.apply_zero, j]⟩
            (range_subset_iff.2 fun q => (K q).2) ⟨q, rfl⟩
        have hext : ∀ {x : ↥(G ⁻¹' C')} {y : ↥(G ⁻¹' connectedComponentIn Oc a)} (hx), x = j y →
            (⟨x.1, hx⟩ : ↥(G ⁻¹' connectedComponentIn Oc a)) = y := fun hx hxy => by
          subst hxy; rfl
        exact ⟨{
          toFun := fun q => ⟨K q, hKin q⟩
          continuous_toFun := (continuous_subtype_val.comp K.continuous).subtype_mk _
          map_zero_left := fun t => hext _ (K.apply_zero t)
          map_one_left := fun t => hext _ (K.apply_one t)
          prop' := fun t q hq => hext _ (K.eq_fst t hq) }⟩
    · -- the open band of an annulus
      let q : ℝ ≃ₜ Ioo (-1 : ℝ) 1 := (orderIsoIooNegOneOne ℝ).toHomeomorph
      let j : Circle × ℝ → Circle × Icc (-1 : ℝ) 1 := fun z =>
        (z.1, ⟨q z.2, Ioo_subset_Icc_self (q z.2).2⟩)
      have hj : IsEmbedding j := IsEmbedding.id.prodMap
        ((IsEmbedding.inclusion Ioo_subset_Icc_self).comp q.isEmbedding)
      let κ : Circle × ℝ → {x // 0 ≤ k x} := fun z => G.symm (eT (ea (j z)))
      have hκ : IsEmbedding κ := G.symm.isEmbedding.comp (IsEmbedding.subtypeVal.comp
        (eT.isEmbedding.comp (ea.isEmbedding.comp hj)))
      have hκr : range κ = G ⁻¹' (connectedComponentIn C' a ∩ Oc) := by
        rw [hCa]
        ext x
        constructor
        · rintro ⟨z, rfl⟩
          simp only [mem_preimage, κ, G.apply_symm_apply]
          refine ⟨(eT _).2, connectedComponentIn_subset _ _ (eT _).2, fun ho => ?_⟩
          rw [heT, (hea _).2, abs_eq zero_le_one] at ho
          exact ho.elim (fun h1 => (q z.2).2.2.ne h1) fun h1 => (q z.2).2.1.ne' h1
        · rintro ⟨hx1, hx2⟩
          obtain ⟨y, hy⟩ := (ea.trans eT).surjective ⟨G x, hx1⟩
          have hy' : ((ea y : connectedComponentIn d.cusp (a : d.E)) : d.E) = G x := by
            rw [← heT]
            exact congrArg (fun w : (Subtype.val ⁻¹' connectedComponentIn d.cusp (a : d.E) :
              Set d.carrier) => ((w : d.carrier) : d.E)) hy
          have hy2 : (y.2 : ℝ) ∈ Ioo (-1 : ℝ) 1 := abs_lt.1 (lt_of_le_of_ne (abs_le.2 y.2.2)
            fun h1 => hx2.2 (hy' ▸ (hea y).2.2 h1))
          refine ⟨(y.1, q.symm ⟨y.2, hy2⟩), G.injective ?_⟩
          show G (G.symm (eT (ea (j _)))) = G x
          rw [G.apply_symm_apply]
          refine Subtype.ext ?_
          rw [heT, ← hy']
          simp [j]
      exact .inl ⟨⟨κ, hκ.continuous⟩, hκ,
        by show range κ ⊆ _; rw [hκr, ← hB]; exact preimage_mono (inter_subset_right.trans
          (hOC.trans hCB)),
        by show IsOpen (Subtype.val ⁻¹' range κ); rwa [hκr],
        by show _ ⊆ range κ; rw [hκr]; exact preimage_mono hsub⟩
    · -- a rectangle is kept by nothing
      have := (convex_Icc (-1 : ℝ) 1).contractibleSpace (nonempty_Icc.2 (by norm_num))
      have := (convex_Icc (-1 : ℝ) 1).locallyPathConnectedSpace
      exact absurd (hp.eq_one_of_injective_chart hs.injective haC hCa
        (IsCoveringMap.id.homeomorph_comp (er.trans eT)) (er.trans eT).surjective
        (er.trans eT).injective hgC') hg

/-- **No accidental annulus at a least copy of a least cut surface**, from the rim fields. -/
theorem IsCopy.noAnnulus (oN : Canon.ManifoldOrientation (𝓡 3) N)
    (hk : Canon.Chartwise.IsStage univ k)
    (hval : ContMDiff (𝓡∂ 3) (𝓡 3) ∞ (Subtype.val : {x // 0 ≤ k x} → N))
    (hbd : Canon.manifoldBoundary 3 {x // 0 ≤ k x} = {x : {x // 0 ≤ k x} | k x = 0})
    (hinv : ∀ r : N → {x // 0 ≤ k x}, (∀ x : {x // 0 ≤ k x}, r x = x) →
      ContMDiffOn (𝓡 3) (𝓡∂ 3) ∞ r {x | 0 ≤ k x})
    (h : IsCopy d S₀ S H)
    (hmin : copyComplexity d S₀ = (cutWeight d.carrier d.cusp d.sides S : WithTop (ℕ ×ₗ ℕ)))
    (hS : IsCutSurface S₀) (hμ : ∀ T, IsCutSurface T → normalMeasure d S₀ ≤ normalMeasure d T)
    (hfront : S ∩ d.cusp ∩ outerBoundary d.carrier d.cusp ⊆ d.sides)
    (honce : ∀ (W : Type) [TopologicalSpace W] (p : W → d.carrier), Canon.IsUniversalCover p →
      ∀ u v : W, IsPreconnected (connectedComponentIn (p ⁻¹' (Subtype.val ⁻¹' S)) u ∩
        connectedComponentIn (p ⁻¹' (Subtype.val ⁻¹' d.cusp)) v))
    (harc : ∀ (W : Type) [TopologicalSpace W] (p : W → d.carrier), Canon.IsUniversalCover p →
      ∀ w ∈ p ⁻¹' (Subtype.val ⁻¹' S ∩ Subtype.val ⁻¹' d.cusp), IsPreconnected
        (connectedComponentIn (p ⁻¹' (Subtype.val ⁻¹' S ∩ Subtype.val ⁻¹' d.cusp)) w \
          p ⁻¹' (Subtype.val ⁻¹' d.sides))) :
    ∀ (W : Type) [TopologicalSpace W] (p : W → d.carrier), Canon.IsUniversalCover p →
    ∀ g : Canon.deckTransformations p, g ≠ 1 → ∀ e v : W, (p e : d.E) ∈ S →
      (p v : d.E) ∈ d.cusp →
      g • connectedComponentIn (p ⁻¹' (Subtype.val ⁻¹' S)) e =
        connectedComponentIn (p ⁻¹' (Subtype.val ⁻¹' S)) e →
      g • connectedComponentIn (p ⁻¹' (Subtype.val ⁻¹' d.cusp)) v =
        connectedComponentIn (p ⁻¹' (Subtype.val ⁻¹' d.cusp)) v →
      (connectedComponentIn (p ⁻¹' (Subtype.val ⁻¹' S)) e ∩
        connectedComponentIn (p ⁻¹' (Subtype.val ⁻¹' d.cusp)) v).Nonempty := by
  have := ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 3)) N
  have : CompactSpace {x // 0 ≤ k x} :=
    isCompact_iff_compactSpace.1 hk.isCompactSide.isCompact
  have : ConnectedSpace {x // 0 ≤ k x} := isConnected_iff_connectedSpace.1 hk.isConnected
  by_cases htop : setBoundary d.carrier ⊆ d.cusp
  · obtain ⟨-, hT, hle⟩ := isTopCutSurface_of_normalMeasure_le oN hk d hS hμ htop
    exact h.noAnnulus_of_family oN hk hval hbd hinv hmin isSurgeryClosed_isTopCutSurface hT hle
      hfront honce harc
  · exact h.noAnnulus_of_family oN hk hval hbd hinv hmin isSurgeryClosed_isCutSurface hS
      (fun U hU => surfaceMeasure_le_of_normalMeasure_le (fun h' => absurd h' htop) (hμ U hU))
      hfront honce harc

end Manifold3.Hyperbolisation

end
