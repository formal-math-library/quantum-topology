import Canon.Other.Proofs.Lemmas.Knot.Cobordism.Columns.ApartMotion
import Canon.Other.Proofs.Lemmas.Knot.Picture.Cut.MovedOuterPicture
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.Local.ApartColumnMap
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.Local.ApartGenerator
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.Local.ApartHeld
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.Local.ApartSteps
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.Local.ColumnAbsorption
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.Local.SmallDecomposition
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.Local.WindowValue

/-!
# Outer pictures go over a column apart from the disc

Two surfaces that agree outside a disc have the same pictures there, so over the time of an
elementary column apart from it their values are given by one map of held complexes: the disc of
the column becomes a hole of a common outer picture, the codes over the first disc stay and the
numbering of its rim follows the surface. So values shared outside the disc stay shared.

## Main results

* `OuterPicture.Section.exists_carried_apart`;
* `LinkCobordism.IsFine.hasApartSteps`, `LinkCobordism.HasApartSteps.sharesApart`;
* `LinkCobordism.IsFine.sharesApart`.
-/

noncomputable section

open Set Filter

namespace Canon

open CategoryTheory BarNatan

/-- The identity of a bracket is the map of the renumbering that changes nothing. -/
private theorem isRenumberingMap_id {n : ℕ} {U : VirtualTangleDiagram n} (hU : U.IsPlanar) :
    VirtualTangleDiagram.IsRenumberingMap (𝟙 (U.bracket ℤ hU)) :=
  have hσ : UnorientedVirtualTangleDiagram.IsRenumbering
      (D := U.toUnorientedVirtualTangleDiagram) (D' := U.toUnorientedVirtualTangleDiagram)
      (Equiv.refl _) := fun x => by simp
  ⟨Equiv.refl _, Equiv.refl _, hσ, fun _ => rfl, fun r B =>
    VirtualTangleDiagram.eqToHom_entry_renumber rfl hσ (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
      hU hU rfl r B⟩

/-- Maps that go over between three isomorphic objects, one after the other. -/
private theorem comp_chain {C : Type*} [Category C] {P Q Q' P' X Y : C} {μ : P ≅ Q}
    {ν : Q ⟶ Q'} {μ' : P' ≅ Q'} {a : P ⟶ X} {b : Q ⟶ X} {k : X ⟶ Y} {a' : P' ⟶ Y}
    {b₁ b₂ : Q' ⟶ Y} (h₁ : a = μ.hom ≫ b) (h₂ : b ≫ k = ν ≫ b₁) (h₃ : a' = μ'.hom ≫ b₂)
    (h : b₁ = b₂) : a ≫ k = (μ.hom ≫ ν ≫ μ'.inv) ≫ a' := by
  subst h₁ h₃ h
  simp [h₂]

namespace OuterPicture

variable {L₀ L₁ K₀ K₁ : Link} {T : LinkCobordism L₀ L₁} {T' : LinkCobordism K₀ K₁} {c x : ℝ × ℝ}
  {r r' ρ s t : ℝ} {X X' Y Y' : DrawnDiagram} {n : ℕ} {W : VirtualTangleDiagram n}

/-- **An outer picture goes along two columns apart from the disc**: for every pair of its
sections one map of held objects carries the held maps followed by the maps of the columns given
by generators of one degree to held maps of the picture at the last time, by the same maps over the
disc, and the numbering of the rim follows the surface. -/
theorem Section.exists_carried_apart {P : OuterPicture n} (S : P.Section c r ρ X)
    (S' : P.Section c r ρ X') (hcrP : ∀ i, ∃ Q, P.place i = .crossing Q)
    (hr : 0 < r) (hag : LinkCobordism.AgreeOff T T' c r (Icc s t))
    (hdisj : Disjoint (roundDisc x r') (roundDisc c r))
    (hcol : T.IsColumn x r' s t) (hcol' : T'.IsColumn x r' s t)
    (hX : T.IsSliceAt s X.link) (hY : T.IsSliceAt t Y.link)
    (hX' : T'.IsSliceAt s X'.link) (hY' : T'.IsSliceAt t Y'.link)
    (hbig : ∀ p ∈ T.carrier, shadowPoint p ∈ openRoundDisc ((0 : ℝ), (0 : ℝ)) ρ)
    (hbig' : ∀ p ∈ T'.carrier, shadowPoint p ∈ openRoundDisc ((0 : ℝ), (0 : ℝ)) ρ)
    (hsubB : roundDisc x r' ⊆ openRoundDisc ((0 : ℝ), (0 : ℝ)) ρ)
    (M : T.ColumnMotion x r' (0, 0) ρ s t)
    (hkeep : (∀ u y, (M.planeFlow u y).1 ∈ openRoundDisc c r ↔ y.1 ∈ openRoundDisc c r) ∧
      (∀ u y, (M.planeFlow u y).1 ∈ roundDisc c r ↔ y.1 ∈ roundDisc c r) ∧
      ∀ y θ, y.1 = circlePlanePoint c r θ → ∃ φ : ℝ → ℝ, Continuous φ ∧ φ 0 = θ ∧
        ∀ u, (M.planeFlow u y).1 = circlePlanePoint c r (φ u))
    (M' : T'.ColumnMotion x r' (0, 0) ρ s t)
    (hkeep' : (∀ u y, (M'.planeFlow u y).1 ∈ openRoundDisc c r ↔ y.1 ∈ openRoundDisc c r) ∧
      (∀ u y, (M'.planeFlow u y).1 ∈ roundDisc c r ↔ y.1 ∈ roundDisc c r) ∧
      ∀ y θ, y.1 = circlePlanePoint c r θ → ∃ φ : ℝ → ℝ, Continuous φ ∧ φ 0 = θ ∧
        ∀ u, (M'.planeFlow u y).1 = circlePlanePoint c r (φ u))
    (hrimT : ∀ p ∈ T.carrier, p.2 ∈ Icc s t →
      ((p.1 0 - c.1) ^ 2 + (p.1 1 - c.2) ^ 2 = r ^ 2) →
      ∀ v ∈ tangentSpan T.carrier p, v.2 = 0 →
        (p.1 0 - c.1) * v.1 0 + (p.1 1 - c.2) * v.1 1 = 0 → v = 0)
    (hrimT' : ∀ p ∈ T'.carrier, p.2 ∈ Icc s t →
      ((p.1 0 - c.1) ^ 2 + (p.1 1 - c.2) ^ 2 = r ^ 2) →
      ∀ v ∈ tangentSpan T'.carrier p, v.2 = 0 →
        (p.1 0 - c.1) * v.1 0 + (p.1 1 - c.2) * v.1 1 = 0 → v = 0)
    (K : T.ColumnCut x r' s t X.drawing Y.drawing)
    (K' : T'.ColumnCut x r' s t X'.drawing Y'.drawing)
    (hm : K.numEnds K.discHole = K'.numEnds K'.discHole)
    (he : ∀ j, K'.hole K'.discHole (Fin.cast hm j) = K.hole K.discHole j) {d : ℤ}
    {g : K.discBracket ⟶ K.discBracket'} (hg : IsDegreeGenerator (d + K.signShift) g)
    {g' : K'.discBracket ⟶ K'.discBracket'} (hg' : IsDegreeGenerator (d + K'.signShift) g') :
    ∃ P₂ : OuterPicture n, (∀ i, ∃ Q, P₂.place i = .crossing Q) ∧
      T.IsRimMotion c r s t P.rim P₂.rim ∧
      ∃ (S₂ : P₂.Section c r ρ Y) (S₂' : P₂.Section c r ρ Y')
        (σ : S.filling.code.bracket ℤ S.filling.isPlanar ⟶
          S₂.filling.code.bracket ℤ S₂.filling.isPlanar)
        (σ' : S'.filling.code.bracket ℤ S'.filling.isPlanar ⟶
          S₂'.filling.code.bracket ℤ S₂'.filling.isPlanar),
        VirtualTangleDiagram.IsRenumberingMap σ ∧ VirtualTangleDiagram.IsRenumberingMap σ' ∧
        ∀ {W : VirtualTangleDiagram n} (hW : W.IsPlanar),
          ∃ μ : P.heldObj hW ⟶ P₂.heldObj hW,
            (∀ u, S.held hW u ≫ K.map g = μ ≫ S₂.held hW (u ≫ σ)) ∧
            ∀ u, S'.held hW u ≫ K'.map g' = μ ≫ S₂'.held hW (u ≫ σ') := by
  have hst := hcol.lt.le
  have hgenX := hX.isGeneric hcol.generic_start
  have hgenY := hY.isGeneric hcol.generic_end
  have hshadow : ∀ {J₀ J₁ : Link} {G : LinkCobordism J₀ J₁} {τ : ℝ} {L : Link},
      (∀ p ∈ G.carrier, shadowPoint p ∈ openRoundDisc ((0 : ℝ), (0 : ℝ)) ρ) → G.IsSliceAt τ L →
      ∀ i u, L.shadow i u ∈ openRoundDisc ((0 : ℝ), (0 : ℝ)) ρ := fun {_ _ _ τ L} h hs i u =>
    h (L.curve i u, τ) (hs.1.symm.subset (mem_iUnion.2 ⟨i, u, rfl⟩))
  have hρ := S.fits.radius_pos
  have hsub : roundDisc c r ⊆ openRoundDisc ((0 : ℝ), (0 : ℝ)) ρ := S.fits.isPiece.proper.subset 0
  have hf := K.isFilling K.discHole
  have hf' := K.isFilling' K.discHole
  rw [K.region_hole_disc] at hf hf'
  have hlist : X.link.IsRimList x r' (K.hole K.discHole) := by
    have := K.isPiece.isHoleList K.discHole
    rwa [K.region_hole_disc] at this
  -- the coarse outer picture at the first time
  obtain ⟨C₀, i₀, hC₀, hrim, hi₀, hcr, hm₀, hends⟩ := exists_fits_apart hgenX S.shadow_mem hρ hr
    hsub hcol.radius_pos hsubB hdisj.symm S.fits.isRimList hlist
  have hCeq : ∀ (C : OuterPicture n) (e : Fin n → PictureEnd), C.rim = e →
      C = { C with rim := e } := by
    rintro C _ rfl
    rfl
  let C : OuterPicture n := { C₀ with rim := P.rim }
  have hC : C.Fits X.link c r ρ :=
    (congrArg (fun Q : OuterPicture n => Q.Fits X.link c r ρ) (hCeq C₀ _ hrim)).mp hC₀
  have hagX := hag.agreesOn hX hX' (left_mem_Icc.2 hst)
  have hagY := hag.agreesOn hY hY' (right_mem_Icc.2 hst)
  have hC' : C.Fits X'.link c r ρ := hC.of_agreesOn hagX
  -- carried along
  obtain ⟨F, hsame, hfit, hfit', hmotion, -⟩ := hC.exists_carried_coarse (P := C) (i₀ := i₀) hi₀
    hcr hcol hag hX hY hY' (fun p hp _ => hbig p hp) hrimT M hkeep
  let C₂ := (C.moved M.planeMap M.spaceMap).withFillings F
  let F' : ∀ i, Y'.link.HoleFilling ((C.moved M.planeMap M.spaceMap).place i)
      ((C.moved M.planeMap M.spaceMap).ends i) := fun i =>
    ⟨(F i).code, (F i).point, (F i).ends, (F i).circle, (F i).isPlanar, hfit'.isFilling i⟩
  obtain ⟨hplace, hrim', hends', hcircle⟩ := hC.moved_fields_eq_of_agreeOff hag hst hX hX'
    X.drawing (x := x) (r' := r') (l := i₀.succ) hi₀
    (fun i c' r'' hi => by
      rcases eq_or_ne i i₀ with rfl | hne
      · obtain ⟨rfl, rfl⟩ : x = c' ∧ r' = r'' := PictureHole.disc.inj (hi₀.symm.trans hi)
        exact ⟨rfl, rfl⟩
      · obtain ⟨Q, hQ⟩ := hcr i hne
        exact PictureHole.noConfusion (hQ.symm.trans hi))
    M M' (fun u y => ⟨hkeep.1 u y, hkeep.2.1 u y⟩) fun u y => ⟨hkeep'.1 u y, hkeep'.2.1 u y⟩
  obtain ⟨point, ends, circle, h, hmap⟩ := (hC.sectionOf S.shadow_mem
    S.filling).exists_map_eq_slot_apart hcol hX hY M hkeep hrimT hi₀ hcr (fun _ => rfl)
      (fun _ => rfl) (fun _ _ => rfl) (fun _ => rfl) F K hm₀ hends (hshadow hbig hY) hsame hfit
  obtain ⟨point', ends', circle', h', hmap'⟩ := (hC'.sectionOf S'.shadow_mem
    S'.filling).exists_map_eq_slot_apart hcol' hX' hY' M' hkeep' hrimT' hi₀ hcr hplace
      (ψ := M.spaceMap) (fun j => (congrArg Prod.fst (hrim' j) :))
      (fun i j => (congrArg Prod.fst (hends' i j) :)) hcircle
      F' K' (hm.symm.trans hm₀) (fun j => by
        obtain ⟨k, rfl⟩ : ∃ k, Fin.cast hm k = j := ⟨Fin.cast hm.symm j, rfl⟩
        rw [he]
        exact hends k) (hshadow hbig' hY') hsame hfit'
  have hfill' : Y'.link.IsFilling (.disc c r) C₂.rim S'.filling.code point' ends' circle' := h'
  -- one generator at the hole of the column
  obtain ⟨gB, hgB⟩ : ∃ gB : (C.tangle i₀).bracket ℤ (C.isPlanar i₀) ⟶
      (F i₀).code.bracket ℤ (F i₀).isPlanar,
      IsDegreeGenerator (d + ((C.tangle i₀).signSum - (F i₀).code.signSum)) gB := by
    have hKM : ∀ j, M.spaceMap (K.hole K.discHole j).1 =
        K.motion.spaceMap (K.hole K.discHole j).1 := fun j => by
      simpa [LinkCobordism.ColumnMotion.spaceAt_start, LinkCobordism.ColumnMotion.spaceAt_end]
        using (K.moved M hcol hX le_rfl hst le_rfl hcol.generic_start hX X.drawing).2.1
          K.discHole j
    obtain ⟨h₁, h₂, hgen⟩ := Link.IsFilling.exists_isDegreeGenerator (L := X.link) (L' := Y.link)
      (H := C.place i₀) (H' := (C.place i₀).map M.planeMap) hm₀ hends
      (eS' := fun j => Prod.map K.motion.spaceMap id (K.hole K.discHole j))
      (eT' := fun j => Prod.map M.spaceMap id (C.ends i₀ j))
      (fun j => Prod.ext ((congrArg (fun e : PictureEnd => M.spaceMap e.1) (hends j)).trans (hKM j))
        (congrArg Prod.snd (hends j) :))
      ⟨K.tangle K.discHole, _, _, _, K.isPlanar _, hi₀.symm ▸ hf⟩
      ⟨K.tangle' K.discHole, _, _, _, K.isPlanar' _, by rw [hi₀]; exact hf'⟩
      ⟨C.tangle i₀, _, _, _, C.isPlanar i₀, hC.isFilling i₀⟩ (F i₀)
    obtain ⟨gB, hgB⟩ := hgen hg
    exact ⟨gB, by rwa [show (C.tangle i₀).signSum - (F i₀).code.signSum = K.signShift from
      congrArg₂ (· - ·) h₁.symm h₂.symm]⟩
  -- the crossings are gathered at both times
  obtain ⟨G₁, hG₁⟩ := S.fits.exists_grouping hgenX hC hcrP
  obtain ⟨P₀, hP₀, hrim₂, hcr₀⟩ := exists_fits hgenY (hshadow hbig hY) hρ hr hsub hfit.isRimList
  let P₂ : OuterPicture n := { P₀ with rim := C₂.rim }
  have hP₂ : P₂.Fits Y.link c r ρ :=
    (congrArg (fun Q : OuterPicture n => Q.Fits Y.link c r ρ) (hCeq P₀ _ hrim₂)).mp hP₀
  have hP₂' : P₂.Fits Y'.link c r ρ := hP₂.of_agreesOn hagY
  obtain ⟨G₂, hG₂⟩ := hP₂.exists_grouping hgenY hfit hcr₀
  refine ⟨P₂, hcr₀, hmotion, hP₂.sectionOf (hshadow hbig hY)
      ⟨S.filling.code, point, ends, circle, S.filling.isPlanar, h⟩,
    hP₂'.sectionOf (hshadow hbig' hY')
      ⟨S'.filling.code, point', ends', circle', S'.filling.isPlanar, hfill'⟩,
    𝟙 (S.filling.code.bracket ℤ S.filling.isPlanar),
    𝟙 (S'.filling.code.bracket ℤ S'.filling.isPlanar),
    isRenumberingMap_id _, isRenumberingMap_id _, fun {W} hW => ?_⟩
  obtain ⟨ν, hν⟩ := Section.exists_held_comp_slot (c := c) (r := r) (ρ := ρ) (Q := C) (F := F)
    hsame hW gB
  obtain ⟨μ₁, hμ₁⟩ := Grouping.exists_heldIso_self hG₁ S.fits hC rfl hW
  obtain ⟨μ₂, hμ₂⟩ := Grouping.exists_heldIso_self hG₂ hP₂ hfit rfl hW
  refine ⟨μ₁.hom ≫ ν ≫ μ₂.inv, fun u => ?_, fun u' => ?_⟩
  · have e₁ := hμ₁ X S (hC.sectionOf S.shadow_mem S.filling)
      ((hX.agreesOn hX).mono (subset_univ _)) rfl (fun _ => rfl) (fun _ => rfl) u
    have e₂ := hν X Y (hC.sectionOf S.shadow_mem S.filling) (hfit.sectionOf
        (hshadow hbig hY) ⟨(hC.sectionOf S.shadow_mem S.filling).filling.code, point,
          ends, circle, S.filling.isPlanar, h⟩) rfl
      (((Cut.keptSelf W).keptIso hW hW).inv ≫ u ≫ ((Cut.keptSelf S.filling.code).keptIso
        S.filling.isPlanar S.filling.isPlanar).hom ≫ eqToHom rfl)
    have e₃ := hμ₂ Y (hP₂.sectionOf (hshadow hbig hY)
        ⟨S.filling.code, point, ends, circle, S.filling.isPlanar, h⟩)
      (hfit.sectionOf (hshadow hbig hY)
        ⟨S.filling.code, point, ends, circle, S.filling.isPlanar, h⟩)
      ((hY.agreesOn hY).mono (subset_univ _)) rfl (fun _ => rfl) (fun _ => rfl) (u ≫ 𝟙 _)
    refine comp_chain e₁ ((congrArg ((hC.sectionOf S.shadow_mem S.filling).held hW
      (((Cut.keptSelf W).keptIso hW hW).inv ≫ u ≫ ((Cut.keptSelf S.filling.code).keptIso
        S.filling.isPlanar S.filling.isPlanar).hom ≫ eqToHom rfl) ≫ ·)
        (hmap g gB d hg hgB)).trans e₂) e₃ ?_
    exact congrArg _ ((Category.comp_id _).trans
      (congrArg (_ ≫ ·) (congrArg (· ≫ _) (Category.comp_id _).symm)))
  · have e₁ := hμ₁ X' S' (hC'.sectionOf S'.shadow_mem S'.filling) hagX rfl
      (fun _ => rfl) (fun _ => rfl) u'
    have e₂ := hν X' Y' (hC'.sectionOf S'.shadow_mem S'.filling) (hfit'.sectionOf
        (hshadow hbig' hY') ⟨(hC'.sectionOf S'.shadow_mem S'.filling).filling.code, point',
          ends', circle', S'.filling.isPlanar, hfill'⟩) rfl
      (((Cut.keptSelf W).keptIso hW hW).inv ≫ u' ≫ ((Cut.keptSelf S'.filling.code).keptIso
        S'.filling.isPlanar S'.filling.isPlanar).hom ≫ eqToHom rfl)
    have e₃ := hμ₂ Y' (hP₂'.sectionOf (hshadow hbig' hY')
        ⟨S'.filling.code, point', ends', circle', S'.filling.isPlanar, hfill'⟩)
      (hfit'.sectionOf (hshadow hbig' hY')
        ⟨S'.filling.code, point', ends', circle', S'.filling.isPlanar, hfill'⟩)
      hagY rfl (fun _ => rfl) (fun _ => rfl) (u' ≫ 𝟙 _)
    refine comp_chain e₁ ((congrArg ((hC'.sectionOf S'.shadow_mem S'.filling).held hW
      (((Cut.keptSelf W).keptIso hW hW).inv ≫ u' ≫ ((Cut.keptSelf S'.filling.code).keptIso
        S'.filling.isPlanar S'.filling.isPlanar).hom ≫ eqToHom rfl) ≫ ·)
        (hmap' g' gB d hg' hgB)).trans e₂) e₃ ?_
    exact congrArg _ ((Category.comp_id _).trans
      (congrArg (_ ≫ ·) (congrArg (· ≫ _) (Category.comp_id _).symm)))

end OuterPicture

namespace LinkCobordism

variable {L₀ L₁ : Link} {G G' : LinkCobordism L₀ L₁}

/-- **The maps of columns apart from a disc are common to two fine surfaces.** -/
theorem IsFine.hasApartSteps (hG : G.IsFine) (hG' : G'.IsFine) : HasApartSteps G G' := by
  intro c r s t x r' d hag hdisj hc hc' hsimple hsimple' _ ⟨a, b, has, htb, hw, hw'⟩ X X' hX hX'
  have hcol := hc.toIsColumn
  have hcol' := hc'.toIsColumn
  have hst := hcol.lt.le
  obtain ⟨Y, hY⟩ :=
    exists_drawnDiagram (T := G) (hcol.subset (right_mem_Icc.2 hst)) hcol.generic_end
  obtain ⟨Y', hY'⟩ :=
    exists_drawnDiagram (T := G') (hcol'.subset (right_mem_Icc.2 hst)) hcol'.generic_end
  obtain ⟨K⟩ := hcol.exists_columnCut hX hY X.drawing Y.drawing
  have hlist : X.link.IsRimList x r' (K.hole K.discHole) := by
    have := K.isPiece.isHoleList K.discHole
    rwa [K.region_hole_disc] at this
  obtain ⟨K', -, hm, he⟩ := hcol'.exists_columnCut_of_rim hX' hY' X'.drawing Y'.drawing 0
    ((hag.agreesOn hX hX' (left_mem_Icc.2 hst)).isRimList hlist
      fun P hP hin => disjoint_left.1 hdisj hP.1 (le_of_lt (α := ℝ) hin))
  obtain ⟨g, hg⟩ := hc.exists_generator hG (IsFine.hasSmallValues hG) (IsFine.columnsAbsorb hG)
    hsimple hX hY K
  obtain ⟨g', hg'⟩ := hc'.exists_generator hG' (IsFine.hasSmallValues hG')
    (IsFine.columnsAbsorb hG') hsimple' hX' hY' K'
  refine ⟨Y, Y', K, K', g, g', hY, hY', hg, hg', ?_⟩
  have hsub : Icc s t ⊆ Icc a b := Icc_subset_Icc has htb
  filter_upwards [eventually_forall_mem_openRoundDisc G x r',
    eventually_forall_mem_openRoundDisc G' x r',
    hw.eventually_exists_motion_keeping hcol has htb hdisj,
    hw'.eventually_exists_motion_keeping hcol' has htb hdisj]
    with ρ hρ hρ' ⟨M, hk⟩ ⟨M', hk'⟩ n P S S' hcr
  exact S.exists_carried_apart S' hcr hw.radius_pos hag hdisj hcol hcol' hX hY hX' hY'
    hρ.1 hρ'.1 hρ.2 M hk M' hk' (fun p hp hpt => hw.rim_transverse p hp (hsub hpt))
    (fun p hp hpt => hw'.rim_transverse p hp (hsub hpt)) K K' hm he hg hg'

/-- Values shared outside a disc stay shared over columns apart from it when the maps of those
columns are common. -/
theorem HasApartSteps.sharesApart (h : HasApartSteps G G') : SharesApart G G' := by
  intro c r s t x r' k _ hag hdisj hc hc' hsimple hsimple' hgen hw U X X' n W hW R hR hX hX' φ φ' hφ
  obtain ⟨Y, Y', K, K', g, g', hY, hY', hg, hg', hsteps⟩ :=
    h c r s t x r' k hag hdisj hc hc' hsimple hsimple' hgen hw hX hX'
  refine ⟨Y, Y', K.map g, K'.map g',
    by simpa using
        (ColumnTheory.HasValueWithin.refl (Θ := formalKhTheory) (P := fun _ _ _ _ => True) hX).step
          hc trivial hY K ⟨g, hg, rfl⟩,
    by simpa using
        (ColumnTheory.HasValueWithin.refl (Θ := formalKhTheory) (P := fun _ _ _ _ => True) hX').step
          hc' trivial hY' K' ⟨g', hg', rfl⟩, ?_⟩
  filter_upwards [hφ, hsteps] with ρ ⟨P, S, S', hcr, θ, u, u', hu, e, e'⟩ hρ
  obtain ⟨P₂, hcr₂, hmotion, S₂, S₂', σ, σ', hσ, hσ', hμ⟩ := hρ S S' hcr
  obtain ⟨μ, h₁, h₂⟩ := hμ hW
  exact ⟨P₂, S₂, S₂', hcr₂, θ ≫ μ, u ≫ σ, u' ≫ σ', hR hmotion u u' σ σ' hu hσ hσ',
    by rw [e, Category.assoc, h₁, Category.assoc], by rw [e', Category.assoc, h₂, Category.assoc]⟩

/-- **Values shared by two fine surfaces stay shared over columns apart from the disc.** -/
theorem IsFine.sharesApart (hG : G.IsFine) (hG' : G'.IsFine) : SharesApart G G' :=
  (hG.hasApartSteps hG').sharesApart

end LinkCobordism

end Canon

end
