/-
Closed tangles with isotopic links and equal framings have words with one morphism.
-/
import Canon.Lemmas.Kontsevich.Combinatorial.WordIsotopy
import Canon.Lemmas.QuiverSeries.Bridge.LinkInBox
import Canon.Lemmas.Tangle.FramedProductIsotopy
import Canon.Lemmas.Tangle.Ribbon.WordTops

/-!
# The morphism of a closed diagram depends on the framed link only

Converse of `Kontsevich.Plat.exists_perm_of_ofWord_eq`: two closed tangles with isotopic links,
read with marks so that the framings agree, give one morphism of the presented ribbon category.

* `QuiverSeries.exists_framed_of_boxJoined`: a framing is carried along a family of tangles.
* `QuiverSeries.isClassOf_wordClass_of_isotopicB`: the class of a closed framed tangle, read off a
  diagram of its link with marks.
* `QuiverSeries.ofWord_eq_of_isotopicB`: the morphism of a closed diagram with marks.
-/

open Set Autonomous.WordCat TangleB
open scoped Manifold ContDiff

namespace QuiverSeries

variable {c : ℕ}

/-- **Framings travel along families of closed tangles.** A framed closed tangle whose tangle
is joined by a family to `Y`, and a reparametrisation `X` of `Y`, give a framed tangle over `X`
in the same class of free-end isotopy with the same self-linking numbers. -/
theorem exists_framed_of_boxJoined {F : FramedTangleB 0 c} {Y X : TangleB 0 c}
    (hJ : BoxJoined F.toTangleB Y) {σ : Equiv.Perm (Fin 0)} {τ : Equiv.Perm (Fin c)}
    {φ : Fin 0 → ℝ → ℝ} {ψ : Fin c → ℝ → ℝ} (hvia : Y.IsReparamVia X σ τ φ ψ) :
    ∃ P : FramedTangleB 0 c, P.toTangleB = X ∧ F.FreeEndIsotopic P ∧
      ∀ j, P.selfLinking (τ j) = F.selfLinking j := by
  obtain ⟨G, hG, hG0, hG1⟩ := hJ
  obtain ⟨H, ρ, hρ, hH, off, track, img⟩ :=
    TangleB.exists_isAmbientIsotopyRel_collar_of_family hG (fun _ i => i.elim0)
      (fun i => i.elim0) (fun i => i.elim0)
  rw [hG0] at off track img
  rw [hG1] at track img
  have hw : F.width = X.width := by
    rw [← hvia.1, ← hG1, hG.1 1, ← hG.1 0, hG0]
  have hh : F.height = X.height := by
    rw [← hvia.2.1, ← hG1, hG.2.1 1, ← hG.2.1 0, hG0]
  have hre : Y.IsReparam X := ⟨_, _, _, _, hvia⟩
  obtain ⟨P, hPt, hiso, hfr, -⟩ := FramedTangleB.exists_fixedEndIsotopic_of_collar_isotopy hw hh
    hρ hH off (img.trans hre.orientedCarrier_eq.symm)
  have hB : IsotopyExtension.IsAmbientIsotopyRel (TangleB.closedBox F.width F.height) H := by
    refine hH.of_fixed_off off ?_
    rw [TangleB.interior_closedBox]
    rintro p ⟨⟨a1, a2⟩, ⟨a3, a4⟩, a5, a6⟩
    exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩
  have hinj : Function.Injective (H 1) := by
    obtain ⟨⟨K, -, hl, -⟩, -⟩ := hH.2.2 1
    exact Function.LeftInverse.injective hl
  refine ⟨P, hPt, hiso.isotopic.freeEndIsotopic, fun j => ?_⟩
  have hcirc : ∀ t, P.circle (τ j) t = H 1 (F.circle j (ψ j t)) := fun t => by
    rw [track, ← (hvia.2.2.2 j).2.2 t]
    exact congrArg (fun Z : TangleB 0 c => Z.circle (τ j) t) hPt
  have e : P.selfLinking (τ j) = (F.stageImage H hB 1).selfLinking j := by
    refine FramedTangleB.selfLinking_eq_of_circle_comp (ψ := ψ j)
      (contDiff_infty.1 (hvia.2.2.2 j).1.contDiff 2) (hvia.2.2.2 j).2.1 hcirc fun t => ?_
    have hmem : (P.circle (τ j) t, P.circleFrame (τ j) t) ∈ P.framing :=
      P.mem_framing_circle _ t
    rw [hfr] at hmem
    obtain ⟨q, hq, hqe⟩ := hmem
    have h1 : H 1 q.1 = P.circle (τ j) t := congrArg Prod.fst hqe
    have h2 : fderiv ℝ (H 1) q.1 q.2 = P.circleFrame (τ j) t := congrArg Prod.snd hqe
    have hq1 : q.1 = F.circle j (ψ j t) := hinj (h1.trans (hcirc t))
    show P.circleFrame (τ j) t =
      fderiv ℝ (H 1) (F.circle j (ψ j t)) (F.circleFrame j (ψ j t))
    rw [← h2, hq1, F.eq_circleFrame_of_mem_framing hq hq1]
  rw [e, F.selfLinking_stageImage H hB 1 j]

/-- A framed closed tangle follows a chain of families without renumbering. -/
private theorem exists_framed_step {F : FramedTangleB 0 c} {Y : TangleB 0 c}
    (hJ : BoxJoined F.toTangleB Y) :
    ∃ P : FramedTangleB 0 c, P.toTangleB = Y ∧ F.FreeEndIsotopic P ∧
      ∀ j, P.selfLinking j = F.selfLinking j :=
  exists_framed_of_boxJoined hJ (σ := 1) (τ := 1) (φ := fun _ t => t) (ψ := fun _ t => t)
    ⟨rfl, rfl, fun i => i.elim0, fun _ => ⟨TangleB.isIncrDiffeo_id, fun _ => rfl, fun _ => rfl⟩⟩

/-- A closed framed tangle is in the class of the marked word of its diagram if its self-linking
numbers are the blackboard numbers plus the sums of the multiplicities of the marks. -/
private theorem isClassOf_wordClass_of_selfLinking {F : FramedTangleB 0 c} {M : List (Mark 0 c)}
    {W : List (Slab RibbonCat.sig)} (hM : M.Nodup) (hW : F.IsWordIn 0 F.width 0 F.height M W)
    (hp : IsPath [] W [])
    (hsl : ∀ j, F.selfLinking j = boardNumber F.toTangleB (Sum.inr j) + markSum M (Sum.inr j)) :
    (FramedHom.stacking.wordClass W hp).IsClassOf F := by
  have hbot : F.botWord = [] := TangleB.faceWord_of_no_arcs _ false
  have htop : F.topWord = [] := TangleB.faceWord_of_no_arcs _ true
  have hp0 : IsPath F.botWord W F.topWord := by rwa [hbot, htop]
  have hcl : (FramedHom.stacking.wordClass W hp0).IsClassOf F :=
    FramedHom.Stacking.isClassOf_wordClass FramedHom.stacking (fun i => i.elim0) hM
      (fun m _ => by
        rcases m.comp with i | j
        · exact i.elim0
        · exact mem_univ _)
      hW (fun i => i.elim0) hsl hp0
  have hcast : ∀ {v v' w w' : List Bool} (hv : v = v') (hw : w = w') (h : IsPath v W w)
      (h' : IsPath v' W w'), (FramedHom.stacking.wordClass W h).IsClassOf F →
      (FramedHom.stacking.wordClass W h').IsClassOf F := by
    rintro v _ w _ rfl rfl h h' hc
    exact hc
  exact hcast hbot htop hp0 hp hcl

/-- **The class of a closed framed tangle** is that of the marked word of any diagram of its
link, up to a renumbering, with its framings: the self-linking numbers are the blackboard numbers
plus the sums of the multiplicities of the marks. -/
theorem isClassOf_wordClass_of_isotopicB {F : FramedTangleB 0 c} {T : TangleB 0 c}
    {M : List (Mark 0 c)} {W : List (Slab RibbonCat.sig)} (hM : M.Nodup)
    (hW : T.IsWordIn 0 T.width 0 T.height M W) (hp : IsPath [] W []) (τ : Equiv.Perm (Fin c))
    (hiso : (T.circleLink.reindex τ.symm).IsotopicB F.circleLink)
    (hsl : ∀ j, F.selfLinking (τ j) = boardNumber T (Sum.inr j) + (markSum M (Sum.inr j) : ℝ)) :
    (FramedHom.stacking.wordClass W hp).IsClassOf F := by
  -- the framed tangle is moved into the box of the diagram
  have hf := FramedTangleB.isIncrDiffeo_const_mul (div_pos T.width_pos F.width_pos)
  have hg := FramedTangleB.isIncrDiffeo_const_mul (div_pos T.height_pos F.height_pos)
  have hF₀ : ∃ F₀ : FramedTangleB 0 c, F₀.width = T.width ∧ F₀.height = T.height ∧
      F.IsRescaling F₀ :=
    ⟨_, div_mul_cancel₀ _ F.width_pos.ne', div_mul_cancel₀ _ F.height_pos.ne',
      FramedTangleB.isRescaling_rescale F hf hg (mul_zero _) (mul_zero _)⟩
  obtain ⟨F₀, hw₀, hh₀, hres⟩ := hF₀
  have hlink : F₀.toTangleB.circleLink.IsotopicB (T.circleLink.reindex τ.symm) := by
    obtain ⟨f, g, hV, -, -⟩ := id hres
    exact (TangleB.IsRescaling.isotopicB_circleLink ⟨f, g, hV⟩).symm.trans hiso.symm
  -- the diagram with its components renumbered
  let Y : TangleB 0 c := TangleB.ofLink T.width T.height T.width_pos T.height_pos
    (T.circleLink.reindex τ.symm) fun j t => T.circle_mem_openBox _ _
  have hY : Y.circleLink = T.circleLink.reindex τ.symm := Knot.Link.ext fun j t => by
    show T.circleLink (τ.symm j) (2 * Real.pi * (t / (2 * Real.pi))) = T.circleLink (τ.symm j) t
    congr 1
    field_simp
  have hvia : Y.IsReparamVia T 1 τ.symm (fun _ t => t) (fun _ t => t) := by
    refine ⟨rfl, rfl, fun i => i.elim0, fun j => ⟨TangleB.isIncrDiffeo_id, fun _ => rfl,
      fun t => ?_⟩⟩
    show T.circle (τ.symm j) t = T.circle (τ.symm j) (2 * Real.pi * t / (2 * Real.pi))
    congr 1
    field_simp
  rw [← hY] at hlink
  obtain ⟨T₁, T₂, j1, j2, j3⟩ :=
    exists_boxChain_of_isotopicB (T := F₀.toTangleB) (T' := Y) hw₀ hh₀ hlink
  obtain ⟨P₁, rfl, i1, s1⟩ := exists_framed_step j1
  obtain ⟨P₂, rfl, i2, s2⟩ := exists_framed_step j2
  obtain ⟨P, rfl, i3, s3⟩ := exists_framed_of_boxJoined j3 hvia
  have hiso' : F.FreeEndIsotopic P := ((hres.isotopic.freeEndIsotopic.trans i1).trans i2).trans i3
  refine (isClassOf_wordClass_of_selfLinking hM hW hp fun j => ?_).of_freeEndIsotopic hiso'.symm
  have e := s3 (τ j)
  rw [Equiv.symm_apply_apply] at e
  rw [e, s2, s1, hres.selfLinking_eq, hsl]

/-- **The morphism of a closed diagram depends on the framed link only.** If the links of two
closed tangles are isotopic after a renumbering, and the blackboard numbers plus the sums of
the multiplicities of the marks agree, the marked words give one morphism. -/
theorem ofWord_eq_of_isotopicB {T T' : TangleB 0 c} {M M' : List (Mark 0 c)}
    {W W' : List (Slab RibbonCat.sig)} (hM : M.Nodup) (hM' : M'.Nodup)
    (hW : T.IsWordIn 0 T.width 0 T.height M W) (hW' : T'.IsWordIn 0 T'.width 0 T'.height M' W')
    (hp : IsPath [] W []) (hp' : IsPath [] W' []) (τ : Equiv.Perm (Fin c))
    (hiso : (T.circleLink.reindex τ.symm).IsotopicB T'.circleLink)
    (hsl : ∀ j, boardNumber T' (Sum.inr (τ j)) + (markSum M' (Sum.inr (τ j)) : ℝ) =
      boardNumber T (Sum.inr j) + (markSum M (Sum.inr j) : ℝ)) :
    RibbonCat.ofWord W hp = RibbonCat.ofWord W' hp' := by
  -- the framed tangle of the marks on the second diagram
  have hi' : T'.IsProjImmersed := by
    obtain ⟨w₀, hw₀⟩ := hW'.exists_isMorseWord hM'
    exact fun j hj => hw₀.proj_ne_zero hj
  obtain ⟨harc, hcircle⟩ := (isProjImmersed_iff _).1 hi'
  obtain ⟨F', rfl, hsl'⟩ : ∃ F' : FramedTangleB 0 c, F'.toTangleB = T' ∧
      ∀ j, F'.selfLinking j = boardNumber T' (Sum.inr j) + markSum M' (Sum.inr j) :=
    ⟨FramedTangleB.markFrame T' harc hcircle M' (ρ := 1 / 4) (by norm_num) (by norm_num)
        fun m _ i => i.elim0, FramedTangleB.markFrame_toTangle _ _ _ _ _ _ _, fun j => by
      rw [FramedTangleB.selfLinking_markFrame, boardNumber_of_isProjImmersed hi']
      rfl⟩
  exact FramedHom.Stacking.ofWord_eq_of_wordClass_eq FramedHom.stacking W W' hp hp'
    ((isClassOf_wordClass_of_isotopicB hM hW hp τ hiso fun j => by rw [hsl', hsl]).eq
      (isClassOf_wordClass_of_selfLinking hM' hW' hp' hsl'))

end QuiverSeries
