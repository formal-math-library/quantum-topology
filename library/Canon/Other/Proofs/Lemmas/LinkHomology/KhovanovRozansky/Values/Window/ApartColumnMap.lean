import Canon.Other.Proofs.Lemmas.Knot.Picture.Cut.ApartRefinement
import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.Columns.KeptHole
import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.Generators.Moves
import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.Values.Rule
import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.Values.Window.KindHeld

/-!
# The maps of a column apart from the disc of a listed picture

A column has its disc at a hole of a listed outer picture, the other holes being crossings, and a
motion of it keeps the first disc. Then the carried picture cuts a drawing at the last time with
the same code over the first disc, the two cuts differ at the hole of the column only, and a map of
the column is induced by a chain map that is pure at this hole.

## Main results

* `OuterPicture.ListedSection.exists_pure_apart`.
-/

noncomputable section

open Set Function

namespace Canon

open LinkHomology.KhovanovRozansky

/-- Fillings of one hole at the same ends have alike numbers of crossings and are isomorphic. -/
private theorem Link.IsFilling.numCrossings_eq_and_isIso {L : Link} {H H' : PictureHole}
    {a b : ℕ} {e : Fin a → PictureEnd} {f : Fin b → PictureEnd} {U : VirtualTangleDiagram a}
    {V : VirtualTangleDiagram b} {point ends inner point' ends' inner'}
    (h : L.IsFilling H e U point ends inner) (h' : L.IsFilling H' f V point' ends' inner')
    (hm : a = b) (hH : H = H') (he : ∀ j, f (Fin.cast hm j) = e j) :
    V.numCrossings = U.numCrossings ∧ ∃ U' : VirtualTangleDiagram b,
      (⟨b, U'⟩ : Σ b, VirtualTangleDiagram b) = ⟨a, U⟩ ∧ V.IsIso U' := by
  subst hm hH
  obtain rfl : f = e := funext fun j => by simpa using he j
  obtain ⟨σ, τ, -, -, -, hsign, hσ⟩ := h'.exists_renumbering h
  exact ⟨by simpa using Fintype.card_congr σ, U, rfl, by simpa using Fintype.card_congr τ,
    funext fun o => (h'.isInward_eq o).trans (h.isInward_eq o).symm, σ, hsign, hσ⟩

namespace OuterPicture.ListedSection

variable {n m : ℕ} {C : OuterPicture n} {l : C.Listing} {c x : ℝ × ℝ} {r r' ρ s t : ℝ}
  {X Y : DrawnDiagram} {φ : ℝ × ℝ → ℝ × ℝ}
  {ψ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} {L₀ L₁ : Link}
  {T : LinkCobordism L₀ L₁}
  (S : C.ListedSection l c r ρ X) (hcol : T.IsColumn x r' s t) (hX : T.IsSliceAt s X.link)
  (hY : T.IsSliceAt t Y.link) (M : T.ColumnMotion x r' (0, 0) ρ s t)
  (hkeep : (∀ u y, (M.planeFlow u y).1 ∈ openRoundDisc c r ↔ y.1 ∈ openRoundDisc c r) ∧
    (∀ u y, (M.planeFlow u y).1 ∈ roundDisc c r ↔ y.1 ∈ roundDisc c r) ∧
    ∀ y θ, y.1 = circlePlanePoint c r θ → ∃ φ : ℝ → ℝ, Continuous φ ∧ φ 0 = θ ∧
      ∀ u, (M.planeFlow u y).1 = circlePlanePoint c r (φ u))
  (hrimT : ∀ p ∈ T.carrier, p.2 ∈ Icc s t →
    ((p.1 0 - c.1) ^ 2 + (p.1 1 - c.2) ^ 2 = r ^ 2) →
    ∀ v ∈ tangentSpan T.carrier p, v.2 = 0 →
      (p.1 0 - c.1) * v.1 0 + (p.1 1 - c.2) * v.1 1 = 0 → v = 0)
  {i₀ : Fin C.numHoles} (hi₀ : C.place i₀ = .disc x r')
  (hcr : ∀ i, i ≠ i₀ → ∃ Q, C.place i = .crossing Q)
  (hφ : ∀ i, (C.place i).map M.planeMap = (C.place i).map φ)
  (hψrim : ∀ j, M.spaceMap (C.rim j).1 = ψ (C.rim j).1)
  (hψends : ∀ i j, M.spaceMap (C.ends i j).1 = ψ (C.ends i j).1)
  (hψcircle : ∀ q, M.spaceMap '' C.circle q = ψ '' C.circle q)
  (F : ∀ i, Y.link.HoleFilling ((C.moved φ ψ).place i) ((C.moved φ ψ).ends i))
  (K : T.ColumnCut x r' s t X.drawing Y.drawing) (hm : K.numEnds K.discHole = C.size i₀)
  (he : ∀ j, C.ends i₀ (Fin.cast hm j) = K.hole K.discHole j)

include hcol hX hφ hψends hi₀ hm he S in
/-- The fillings at the hole of the column are those of the column, up to numbering. -/
private theorem hasGenerator_place (hfit : ((C.moved φ ψ).withFillings F).Fits Y.link c r ρ)
    {d : ℤ} (hG : HasGenerator m (K.tangle K.discHole) (K.tangle' K.discHole) d) :
    HasGenerator m (C.tangle i₀) (F i₀).code d ∧
      (C.tangle i₀).numCrossings = (K.tangle K.discHole).numCrossings ∧
      (F i₀).code.numCrossings = (K.tangle' K.discHole).numCrossings := by
  obtain ⟨hhole, hend, -⟩ := column_data hcol hX M K
  obtain ⟨hU, U, hUe, hUiso⟩ := (K.isFilling K.discHole).numCrossings_eq_and_isIso
    (S.fits.isFilling i₀) hm (K.region_hole_disc.trans hi₀.symm) he
  obtain ⟨hV, V, hVe, hViso⟩ := (K.isFilling' K.discHole).numCrossings_eq_and_isIso
    (hfit.isFilling i₀) hm
    (by
      show _ = (C.place i₀).map φ
      rw [← hφ, hi₀, ← K.region_hole_disc, ← hhole])
    fun j => by
      refine Prod.ext ?_ (by simp [OuterPicture.withFillings, OuterPicture.moved, ← he j])
      show ψ (C.ends i₀ (Fin.cast hm j)).1 = K.motion.spaceMap (K.hole K.discHole j).1
      rw [← hψends, he j, hend]
  exact ⟨(hG.of_sigma_eq hUe hVe).of_isIso hUiso hViso, hU, hV⟩

include hcol hX hY hkeep hrimT hi₀ hcr hφ hψrim hψends hψcircle hm he in
/-- **A map of a column apart from the disc is pure at its hole.** The carried picture, with the
code over the first disc kept, cuts the drawing at the last time, the pieces differ at the hole of
the column only and have a generator there, and a chain map pure there that is not null induces
the map. -/
theorem exists_pure_apart
    (hdiscY : ∀ i u, Y.link.shadow i u ∈ openRoundDisc ((0 : ℝ), (0 : ℝ)) ρ)
    (hsame : ∀ i, i ≠ i₀ → (F i).code = C.tangle i)
    (hfit : ((C.moved φ ψ).withFillings F).Fits Y.link c r ρ) {d : ℤ}
    (hpar : resolutionParity Y.diagram - resolutionParity X.diagram =
      (d : ZMod 2) + (K.tangle K.discHole).numCrossings + (K.tangle' K.discHole).numCrossings)
    {χ : GradedMap m X.diagram Y.diagram} (hχ : columnRule m K d χ) :
    ∃ S₂ : ((C.moved φ ψ).withFillings F).ListedSection ⟨l.code, l.reindexing⟩ c r ρ Y,
      S₂.filling.code = S.filling.code ∧
      ∃ hsh : S.discCut.SharesPiecesOff S₂.discCut (Fin.natAdd 1 i₀),
        HasGenerator m (S.tangle (Fin.natAdd 1 i₀)) (S₂.tangle (Fin.natAdd 1 i₀)) d ∧
        resolutionParity Y.diagram - resolutionParity X.diagram = (d : ZMod 2) +
          (S.tangle (Fin.natAdd 1 i₀)).numCrossings +
          (S₂.tangle (Fin.natAdd 1 i₀)).numCrossings ∧
        ∃ g, (DiscCut.holeReplacement hsh).IsChainMap m
            (resolutionParity Y.diagram - resolutionParity X.diagram) ((1 - m) * d) g ∧
          ¬ (DiscCut.holeReplacement hsh).IsNullHomotopic m
            (resolutionParity Y.diagram - resolutionParity X.diagram) ((1 - m) * d) g ∧
          (DiscCut.holeTangle hsh).source.IsPure (DiscCut.holeTangle hsh).target g ∧
          (DiscCut.holeReplacement hsh).Induces m ((1 - m) * d) g χ := by
  obtain ⟨hG, f, hf, hf0, hfχ⟩ := hχ
  rw [LinkCobordism.ColumnCut.replacement_eq_discCut] at f
  set C₂ := (C.moved φ ψ).withFillings F
  let π := C.discFirst
  obtain ⟨-, hend, hCK⟩ := column_data hcol hX M K
  have hlists : ∀ i, (fun j => Prod.map M.spaceMap id (C.lists i j)) = C₂.lists i :=
    lists_carried M hψrim hψends F
  choose q ξ E circ href href' hinj hrange hB using
    exists_refines_apart S.fits S.shadow_mem hcol hX hY M hkeep hrimT hi₀ hcr hφ hψrim hψends F K
      hm he
  obtain ⟨hne, point, ends, circle, hfill, cE, cF, hcE, hcE', hcF, hcF', halike⟩ :=
    exists_parts_apart S.fits hcol hX hY M hkeep hrimT hi₀ hcr hψrim hψends F K href href'
      hrange hsame hfit S.filling
  obtain ⟨⟨fits₂, _, F₂, cA, hcA, hcA'⟩, hF₂⟩ := OuterPicture.exists_listedSection
    (P := C₂) ⟨l.code, l.reindexing⟩ hfit hdiscY
    ⟨S.filling.code, point, ends, circle, S.filling.isPlanar, hfill⟩
  dsimp only at hF₂
  subst hF₂
  refine ⟨⟨fits₂, hdiscY, _, cA, hcA, hcA'⟩, rfl, ?_⟩
  set S₂ : C₂.ListedSection ⟨l.code, l.reindexing⟩ c r ρ Y := ⟨fits₂, hdiscY, _, cA, hcA, hcA'⟩
  have hbij : Bijective fun p : Fin (∑ i, q (π i)) =>
      ξ (π (finSigmaFinEquiv.symm p).1) (finSigmaFinEquiv.symm p).2 := by
    have h : Bijective fun p : Σ i, Fin (q i) => ξ p.1 p.2 := by
      convert (bijective_index_apart S.fits S.shadow_mem hcol hX hi₀ K hinj hrange).comp
        (finSigmaFinEquiv (n := q)).bijective using 1
      funext p
      simp only [comp_apply]
      rw [Equiv.symm_apply_apply]
    exact (h.comp (Equiv.sigmaCongrLeft (β := fun i => Fin (q i)) π).bijective).comp
      finSigmaFinEquiv.symm.bijective
  obtain ⟨cC, cD, hA, hA', R, hR, hR'⟩ := K.exists_refined_cuts hcol.lt.le hX hY M.spaceMap
    hend hCK (R := ⟨(0, 0), ρ, fun i => C.holes c r (π i)⟩)
    (R' := ⟨(0, 0), ρ, fun i => C₂.holes c r (π i)⟩) (A := l.code)
    (hole := fun i => C.lists (π i)) (hole' := fun i => C₂.lists (π i))
    (circle := fun a => C.circle (l.reindexing.free a))
    (circle' := fun a => C₂.circle (l.reindexing.free a))
    (fun i => hlists (π i)) (fun a => hψcircle _) S.shadow_mem hdiscY
    ⟨S.fits.isPiece.of_reindexing l.reindexing, fun i => href (π i)⟩
    ⟨hfit.isPiece.of_reindexing (π := π) (A₁ := l.code) l.reindexing, fun i => href' (π i)⟩
    hbij
  have hrefX := hA S.cut (fun i => cE (π i)) S.crossingPoint_cut S.circleSet_cut
    (fun i => hcE (π i)) fun i => hcE' (π i)
  have hrefY := hA' S₂.cut (fun i => cF (π i)) S₂.crossingPoint_cut S₂.circleSet_cut
    (fun i => hcF (π i)) fun i => hcF' (π i)
  have hx : π (Fin.natAdd 1 i₀) = i₀.succ := C.discFirst_natAdd i₀
  have hoff : ∀ i, i ≠ Fin.natAdd 1 i₀ → π i ≠ i₀.succ := fun i hi h =>
    hi (π.injective (h.trans hx.symm))
  obtain ⟨hgen, hcount, hcount'⟩ := hasGenerator_place S hcol hX M hi₀ hφ hψends F K hm he hfit hG
  have hσ : (⟨_, S.tangle (Fin.natAdd 1 i₀)⟩ : Σ b, VirtualTangleDiagram b) =
        ⟨C.size i₀, C.tangle i₀⟩ ∧
      (⟨_, S₂.tangle (Fin.natAdd 1 i₀)⟩ : Σ b, VirtualTangleDiagram b) =
        ⟨C.size i₀, (F i₀).code⟩ :=
    ⟨(congrArg (fun j => (⟨_, (S.fits.parts S.filling j).code⟩ : Σ b, VirtualTangleDiagram b))
        hx).trans rfl,
      (congrArg (fun j => (⟨_, (S₂.fits.parts S₂.filling j).code⟩ : Σ b, VirtualTangleDiagram b))
        hx).trans rfl⟩
  have hgen' : HasGenerator m (S.tangle (Fin.natAdd 1 i₀)) (S₂.tangle (Fin.natAdd 1 i₀)) d :=
    hgen.of_sigma_eq hσ.1 hσ.2
  have hsh : S.discCut.SharesPiecesOff S₂.discCut (Fin.natAdd 1 i₀) := by
    refine ⟨fun i hi => ?_, hgen'.choose⟩
    have key : ∀ j, j ≠ i₀.succ →
        (S₂.fits.parts S₂.filling j).code = (S.fits.parts S.filling j).code := fun j hj => by
      cases j using Fin.cases with
      | zero => rfl
      | succ j => exact hsame j fun e => hj (congrArg Fin.succ e)
    exact key (π i) (hoff i hi)
  have hpar' : resolutionParity Y.diagram - resolutionParity X.diagram = (d : ZMod 2) +
      (S.tangle (Fin.natAdd 1 i₀)).numCrossings + (S₂.tangle (Fin.natAdd 1 i₀)).numCrossings := by
    rw [hpar, congrArg (fun p : Σ b, VirtualTangleDiagram b => p.2.numCrossings) hσ.1,
      congrArg (fun p : Σ b, VirtualTangleDiagram b => p.2.numCrossings) hσ.2, hcount, hcount']
  have hdirE : ∀ i, (E (π i)).IsDirected (fun j => (K.tangle (ξ (π i) j)).isInward)
      (S.fits.parts S.filling (π i)).code.isInward := fun i => by
    convert (href (π i)).isDirected using 1
    · funext j o
      exact (K.isFilling (ξ (π i) j)).isInward_eq o
    · funext o
      exact (S.fits.parts S.filling (π i)).isFilling.isInward_eq o
  obtain ⟨g, hg, hgχ⟩ := DiscCut.exists_isChainMap_holeReplacement hsh K.sharesPieces_discCut
    (C₁ := K.discCut) (C₁' := K.discCut') (ξ := fun i => ξ (π i)) (E := fun i => E (π i))
    (cE := fun i => cE (π i)) (cE' := fun i => cF (π i)) hR hR' hrefX hrefY
    hdirE
    (fun i hi j => hne (π i) (hoff i hi) j) (fun i hi => (halike (π i) (hoff i hi)).2)
    K.isPlanar K.isPlanar' X.drawing.isPlanar_ofLinkDiagram Y.drawing.isPlanar_ofLinkDiagram
    hf (add_sub_cancel _ _) hfχ
  obtain ⟨g', hg', hpure, hind, -⟩ := (DiscCut.holeTangle hsh).exists_isPure_induces hgen'
    hpar' rfl (add_sub_cancel _ _) hg hgχ
  refine ⟨hsh, hgen', hpar', ?_⟩
  by_cases hnull : (DiscCut.holeReplacement hsh).IsNullHomotopic m
      (resolutionParity Y.diagram - resolutionParity X.diagram) ((1 - m) * d) g'
  swap
  · exact ⟨g', hg', hnull, hpure, hind⟩
  -- if the map is zero, so is what any other map at the hole induces
  obtain ⟨g₀, hg₀, hg₀0⟩ := (DiscCut.holeTangle hsh).exists_isChainMap_not_isNullHomotopic hgen'
  rw [show (d : ZMod 2) + (S.discCut.tangle (Fin.natAdd 1 i₀)).numCrossings +
    (S₂.discCut.tangle (Fin.natAdd 1 i₀)).numCrossings =
      resolutionParity Y.diagram - resolutionParity X.diagram from hpar'.symm] at hg₀ hg₀0
  obtain ⟨g₁, hg₁, hpure₁, hsub⟩ :=
    (DiscCut.holeTangle hsh).exists_isPure_sub_isNullHomotopic hgen' hpar' rfl hg₀
  have hg₁0 : ¬ (DiscCut.holeReplacement hsh).IsNullHomotopic m
      (resolutionParity Y.diagram - resolutionParity X.diagram) ((1 - m) * d) g₁ := fun h =>
    hg₀0 (by
      have e := hsub.add h
      rwa [show g₀ - g₁ + g₁ = g₀ from LinearMap.ext fun v => by simp] at e)
  obtain ⟨χ₁, hχ₁⟩ := hg₁.exists_induces (add_sub_cancel _ _)
  obtain ⟨hfree, hξ, hk⟩ := hB _ hx
  obtain ⟨f₁, hf₁, hf₁χ⟩ := DiscCut.exists_isChainMap_replacement_of_kept hsh
    K.sharesPieces_discCut (C₁ := K.discCut) (C₁' := K.discCut') (ξ := fun i => ξ (π i))
    (E := fun i => E (π i)) (cE := fun i => cE (π i)) (cE' := fun i => cF (π i)) hR hR' hrefX hrefY
    hdirE (fun i hi j => hne (π i) (hoff i hi) j) (fun i hi => (halike (π i) (hoff i hi)).2)
    hk.eq_one hξ hk.card_eq hk.arc_eq hfree
    K.isPlanar K.isPlanar' X.drawing.isPlanar_ofLinkDiagram Y.drawing.isPlanar_ofLinkDiagram
    hg₁ (add_sub_cancel _ _) hχ₁
  obtain ⟨a, ha⟩ := K.exists_smul_sub_isNullHomotopic hG hpar hf hf0 hf₁
  have e₁ : χ₁ = a • χ := (hf₁χ.congr hf₁ (hf.smul a) ha (add_sub_cancel _ _)).eq (hfχ.smul a)
    (hf.smul a) (add_sub_cancel _ _)
  have e₂ : a • χ = χ :=
    ((hind.smul a).congr (hg'.smul a) hg' ((hnull.smul a).sub hnull) (add_sub_cancel _ _)).eq
      hind hg' (add_sub_cancel _ _)
  exact ⟨g₁, hg₁, hg₁0, hpure₁, e₂ ▸ e₁ ▸ hχ₁⟩

end OuterPicture.ListedSection

end Canon

end
