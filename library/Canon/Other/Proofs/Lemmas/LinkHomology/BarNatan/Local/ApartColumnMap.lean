import Canon.Other.Proofs.Lemmas.Knot.Picture.Cut.ApartRefinement
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.Local.HeldMap
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.Local.KeptCutMap
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.Local.RefinedColumnMap

/-!
# The map of a column apart from the disc of an outer picture

A column has its disc among the holes of an outer picture, the other holes being crossings, and a
motion of it keeps the first disc. Over that disc only a motion of the plane takes place, so the
code there stays, and the map of the column is, up to sign and homotopy, the map given by a
generator at the hole of the column.

## Main results

* `OuterPicture.Section.exists_map_eq_slot_apart`.
-/

noncomputable section

open Set Function

namespace Canon

open CategoryTheory BarNatan

namespace OuterPicture

variable {n : ℕ} {C : OuterPicture n} {c x : ℝ × ℝ} {r r' ρ s t : ℝ} {X Y : DrawnDiagram}
  {φ : ℝ × ℝ → ℝ × ℝ} {ψ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
  

variable {L₀ L₁ : Link} {T : LinkCobordism L₀ L₁}

section Apart

variable (S : C.Section c r ρ X) (hcol : T.IsColumn x r' s t) (hX : T.IsSliceAt s X.link)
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

include hcol hX hY hkeep hrimT hi₀ hcr hφ hψrim hψends hψcircle hm he in
/-- **The map of a column apart from the disc is the map given by a generator at its hole**, the
code over the disc staying. -/
theorem Section.exists_map_eq_slot_apart
    (hdiscY : ∀ i u, Y.link.shadow i u ∈ openRoundDisc ((0 : ℝ), (0 : ℝ)) ρ)
    (hsame : ∀ i, i ≠ i₀ → (F i).code = C.tangle i)
    (hfit : ((C.moved φ ψ).withFillings F).Fits Y.link c r ρ) :
    ∃ (point : _) (ends : _) (circle : _)
      (h : Y.link.IsFilling (.disc c r) ((C.moved φ ψ).withFillings F).rim S.filling.code point ends
        circle),
      ∀ (g : K.discBracket ⟶ K.discBracket')
        (gB : (C.tangle i₀).bracket ℤ (C.isPlanar i₀) ⟶ (F i₀).code.bracket ℤ (F i₀).isPlanar)
        (d : ℤ), IsDegreeGenerator (d + K.signShift) g →
        IsDegreeGenerator (d + ((C.tangle i₀).signSum - (F i₀).code.signSum)) gB →
        let S₂ := hfit.sectionOf hdiscY
          ⟨S.filling.code, point, ends, circle, S.filling.isPlanar, h⟩
        K.map g = (toKobUpToSign ℤ).map (S.cut.cut.map S₂.cut.cut (hT := S.isPlanar_tangle)
          (hT' := S₂.isPlanar_tangle) X.drawing.isPlanar_ofLinkDiagram
          Y.drawing.isPlanar_ofLinkDiagram (slotFamily (hT := S.isPlanar_tangle)
            (hT' := S₂.isPlanar_tangle) i₀.succ gB)) := by
  have hst := hcol.lt.le
  set C₂ := (C.moved φ ψ).withFillings F
  obtain ⟨-, hend, hCK⟩ := column_data hcol hX M K
  choose q ξ E circ href href' hinj hrange hB using
    exists_refines_apart S.fits S.shadow_mem hcol hX hY M hkeep hrimT hi₀ hcr hφ hψrim hψends F K
      hm he
  obtain ⟨cC, cD, hA, hA', hmap⟩ := K.exists_map_eq_refined hst hX hY M.spaceMap
    hend hCK
    (R := ⟨(0, 0), ρ, C.holes c r⟩) (R' := ⟨(0, 0), ρ, C₂.holes c r⟩) (A := C.code)
    (hole := C.lists) (hole' := C₂.lists) (circle := C.circle) (circle' := C₂.circle)
    (lists_carried M hψrim hψends F) hψcircle S.shadow_mem hdiscY ⟨S.fits.isPiece, href⟩
    ⟨hfit.isPiece, href'⟩
    (bijective_index_apart S.fits S.shadow_mem hcol hX hi₀ K hinj hrange)
  obtain ⟨hne, point, ends, circle, hfill, cE, cF, hcE, hcE', hcF, hcF', halike⟩ :=
    exists_parts_apart S.fits hcol hX hY M hkeep hrimT hi₀ hcr hψrim hψends F K href href'
      hrange hsame hfit S.filling
  refine ⟨_, _, _, hfill, fun g gB d hg hgB => ?_⟩
  set S₂ := hfit.sectionOf hdiscY ⟨S.filling.code, _, _, _, S.filling.isPlanar, hfill⟩
  change ∀ i, Cut (E i) (fun j => K.tangle (ξ i j)) (S.tangle i) at cE
  change ∀ i, Cut (E i) (fun j => K.tangle' (ξ i j)) (S₂.tangle i) at cF
  replace hA := hA S.cut.cut cE S.cut.crossingPoint_cut
    (fun z => S.circle_cut ▸ S.cut.circle_cut z) hcE hcE'
  replace hA' := hA' S₂.cut.cut cF S₂.cut.crossingPoint_cut
    (fun z => S₂.circle_cut ▸ S₂.cut.circle_cut z) hcF hcF'
  let f : ∀ i j, (K.tangle (ξ i j)).bracket ℤ (K.isPlanar _) ⟶
      (K.tangle' (ξ i j)).bracket ℤ (K.isPlanar' _) := fun i j =>
    slotFamily (hT := K.isPlanar) (hT' := K.isPlanar') K.discHole g (ξ i j)
  have hKg : K.map g = (toKobUpToSign ℤ).map (S.cut.cut.map S₂.cut.cut
      (hT := S.isPlanar_tangle) (hT' := S₂.isPlanar_tangle)
      X.drawing.isPlanar_ofLinkDiagram Y.drawing.isPlanar_ofLinkDiagram
      fun i => (cE i).map (cF i) (hT := fun j => K.isPlanar (ξ i j))
        (hT' := fun j => K.isPlanar' (ξ i j)) (S.isPlanar_tangle i) (S₂.isPlanar_tangle i) (f i)) :=
    (hmap g).trans (toKobUpToSign_map_eq ((hA.map_eq_or_eq_neg hA' S.isPlanar_tangle
      S₂.isPlanar_tangle _ _ f).imp (fun e => ⟨Homotopy.ofEq e⟩) fun e => ⟨Homotopy.ofEq e⟩))
  have hother : ∀ i, i ≠ i₀.succ → ∀ h : S.tangle i = S₂.tangle i,
      (cE i).map (cF i) (hT := fun j => K.isPlanar (ξ i j))
        (hT' := fun j => K.isPlanar' (ξ i j)) (S.isPlanar_tangle i) (S₂.isPlanar_tangle i) (f i) =
      eqToHom (by simp only [h]) := fun i hi h => by
    have hf : f i = sameMap (fun j => K.tangle (ξ i j)) (fun j => K.tangle' (ξ i j))
        (fun j => K.isPlanar (ξ i j)) (fun j => K.isPlanar' (ξ i j)) := funext fun j => by
      simp only [f, slotFamily_of_ne (hne i hi j)]
      rfl
    rw [hf]
    exact Cut.map_sameMap_heq (cE i) (cF i) _ _ (halike i hi).1 h (halike i hi).2
  intro _
  rw [hKg]
  refine S.cut.cut.toKobUpToSign_map_congr S₂.cut.cut (hT := S.isPlanar_tangle)
    (hT' := S₂.isPlanar_tangle) _ _ (Fin.cases ?_ fun i => ?_)
  · -- over the disc the code stays
    exact .inl ⟨Homotopy.ofEq ((hother 0 (Fin.succ_ne_zero i₀).symm rfl).trans
      ((slotFamily_of_ne (hT := S.isPlanar_tangle) (hT' := S₂.isPlanar_tangle)
        (Fin.succ_ne_zero i₀).symm gB).trans (dif_pos rfl)).symm)⟩
  rcases eq_or_ne i i₀ with rfl | hi
  · obtain ⟨hfree, hξ, hk⟩ := hB i.succ rfl
    have hF : ∀ z, z = K.discHole → IsDegreeGenerator (d + K.signShift)
        (slotFamily (hT := K.isPlanar) (hT' := K.isPlanar') K.discHole g z) := by
      rintro z rfl
      simpa only [slotFamily_self] using hg
    obtain ⟨hgen', hsum⟩ := hk.isDegreeGenerator_map hfree (cE i.succ) (cF i.succ)
      (S.isPlanar_tangle _) (S₂.isPlanar_tangle _) (δ := d + K.signShift) (f := f i.succ)
      fun j => hF _ (hξ j)
    have hshift : K.signShift = (C.tangle i).signSum - (F i).code.signSum := by
      obtain ⟨h₁, h₂⟩ := hsum (Fin.cast hk.eq_one.symm 0)
      show (K.tangle _).signSum - (K.tangle' _).signSum = _
      rw [← hξ (Fin.cast hk.eq_one.symm 0), h₁, h₂]
      rfl
    rw [hshift] at hgen'
    have hslot := slotFamily_self (R := ℤ) (hT := S.isPlanar_tangle) (hT' := S₂.isPlanar_tangle)
      i.succ gB
    exact (hgen'.homotopic_or_homotopic_neg hgB).imp
      (fun ⟨h⟩ => ⟨h.trans (Homotopy.ofEq hslot.symm)⟩)
      fun ⟨h⟩ => ⟨h.trans (Homotopy.ofEq (congrArg Neg.neg hslot.symm))⟩
  · exact .inl ⟨Homotopy.ofEq ((hother i.succ ((Fin.succ_injective _).ne hi)
      (hsame i hi).symm).trans ((slotFamily_of_ne (hT := S.isPlanar_tangle)
        (hT' := S₂.isPlanar_tangle) ((Fin.succ_injective _).ne hi) gB).trans
          (dif_pos (show S.tangle i.succ = S₂.tangle i.succ from (hsame i hi).symm))).symm)⟩

end Apart

end OuterPicture

end Canon

end
