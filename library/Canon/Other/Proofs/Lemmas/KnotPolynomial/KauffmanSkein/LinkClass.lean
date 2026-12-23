import Canon.Other.Proofs.KnotPolynomial.KauffmanSkeinModule
import Canon.Other.Proofs.Lemmas.Knot.KinkSmoothing
import Canon.Other.Proofs.Lemmas.Knot.Reidemeister.Framed
import Canon.Other.Proofs.Lemmas.Knot.SkeinRealisation.Smoothing
import Canon.Other.Proofs.Lemmas.Knot.SkeinRealisation.Switch
import Mathlib.Tactic.Module

/-!
# Framings in the Kauffman skein module

A negative kink has the factor `a⁻¹` in the module, and `a^(-w)` times the class of a diagram of
writhe `w` depends only on the isotopy type of the oriented link.
-/

noncomputable section

namespace Canon.SphereKauffmanSkeinModule

variable {R : Type*} [CommRing R] {a x : Rˣ}

/-- A kink of either sign multiplies the class by `a` or its inverse, as its sign says. -/
theorem mk_of_isKink {D D' : LinkDiagram} {c : Fin D.numCrossings} {s : Fin 4}
    {e : Fin D'.numCrossings → Fin D.numCrossings} {F F' : SpatialFramedLink}
    (hk : D.IsKink c s) (he : D.IsErasure {c} D'.toUnorientedDiagram e)
    (hF : D.RepresentsFramed F) (hF' : D'.RepresentsFramed F') :
    mk a x F = (↑(a ^ D.sign c) : R) • mk a x F' := by
  have hiso := UnorientedDiagram.isIso_refl
  have hU := UnorientedDiagram.RepresentsFramed.of_linkDiagram hF (hiso _)
  have hU' := UnorientedDiagram.RepresentsFramed.of_linkDiagram hF' (hiso _)
  by_cases hs : (s : ℕ) % 2 = 0
  · rw [LinkDiagram.sign, LinkDiagram.isPositive_of_isKink hk, decide_eq_true hs, if_pos rfl,
      zpow_one]
    exact mk_kink hk (by simp [LinkDiagram.isPositive_of_isKink hk, hs]) he hU hU'
  -- the switched crossing is a positive kink and the smoothings undo the kink
  have hneg : D.isPositive c = false := by rw [LinkDiagram.isPositive_of_isKink hk]; simp [hs]
  obtain ⟨M, hM, -⟩ := hF
  obtain ⟨Ms, hMs⟩ := hM.exists_switchCrossing c
  obtain ⟨M₀, hM₀⟩ := hM.exists_smooth c
  have hswitch : (D.switchCrossing c).toUnorientedDiagram =
      D.toUnorientedDiagram.switchCrossing c := by
    simp [LinkDiagram.switchCrossing, UnorientedDiagram.switchCrossing, hneg]
  obtain ⟨Fs, hFs⟩ : ∃ Fs, (D.toUnorientedDiagram.switchCrossing c).RepresentsFramed Fs :=
    ⟨_, .of_linkDiagram ⟨Ms, hMs, SpatialFramedLink.isIsotopic_refl _⟩
      (hswitch.symm ▸ hiso _)⟩
  have hplus : mk a x Fs = (a : R) • mk a x F' := by
    refine mk_kink (D := D.switchCrossing c) (c := c) (s := s + 3) (e := e) ?_ ?_ ?_
      (hswitch.symm ▸ hFs) hU'
    · show (D.rotate fun d => if d = c then if D.isPositive c then 3 else 1 else 0).IsKink c (s + 3)
      rw [hneg]
      exact hk.switchCrossing
    · simp [LinkDiagram.switchCrossing, hneg]
    · show (D.rotate fun d => if d = c then if D.isPositive c then 3 else 1 else 0).IsErasure {c}
        D'.toUnorientedDiagram e
      rw [hneg]
      exact he.switchCrossing
  have hsplit : (D.toUnorientedDiagram.smooth c true).IsIso
      D'.toUnorientedDiagram.addCircle := by
    simpa [hs] using hk.smooth_isIso he true
  have hjoin : (D.toUnorientedDiagram.smooth c false).IsIso D'.toUnorientedDiagram := by
    simpa [hs] using hk.smooth_isIso he false
  have hB : (D.toUnorientedDiagram.smooth c true).RepresentsFramed
      (M₀.blackboard hM₀.1.immersed) :=
    .of_linkDiagram ⟨M₀, hM₀, SpatialFramedLink.isIsotopic_refl _⟩
      (by simpa [LinkDiagram.smooth, hneg] using hiso (D.toUnorientedDiagram.smooth c true))
  have hA : (D.toUnorientedDiagram.smooth c false).RepresentsFramed F' := hU'.of_isIso hjoin.symm
  have h := mk_skein (a := a) (x := x) hU hFs hA hB
  rw [hplus, mk_addCircle hU' (hB.of_isIso hsplit)] at h
  rw [eq_sub_of_add_eq h, LinkDiagram.sign, hneg, if_neg Bool.false_ne_true, zpow_neg_one]
  have hx : (x : R) * ↑x⁻¹ = 1 := x.mul_inv
  match_scalars
  linear_combination ((a : R) + ↑a⁻¹) * hx

/-- The class times `a^(-w)`, with `w` the writhe of a diagram, depends only on the oriented
link. -/
theorem zpow_neg_writhe_smul_mk_eq {D D' : LinkDiagram} {F F' : SpatialFramedLink}
    (hF : D.RepresentsFramed F) (hF' : D'.RepresentsFramed F')
    (h : F.toLink.IsIsotopic F'.toLink) :
    (↑(a ^ (-D.writhe)) : R) • mk a x F = (↑(a ^ (-D'.writhe)) : R) • mk a x F' := by
  let g : SpatialFramedLink → SphereKauffmanSkeinModule a x := fun G =>
    (↑(a ^ (-((∑ i, G.framingNumber i) + 2 * G.toLink.totalLinkingNumber))) : R) • mk a x G
  have hg : g F = g F' := by
    refine SpatialFramedLink.eq_of_isIsotopic_toLink g (fun G G' hG => ?_)
      (fun E E' G G' hE hG hG' => ?_) h
    · obtain ⟨e, he⟩ := hG.exists_framingNumber_eq
      simp only [g, mk_eq_mk_of_isIsotopicUnoriented hG.isIsotopicUnoriented,
        hG.toLink.totalLinkingNumber_eq, Fintype.sum_equiv e _ _ fun i => (he i).symm]
    · obtain ⟨c, s, e, hk, he, hsign⟩ := hE
      simp only [g]
      rw [← hG.writhe_eq, ← hG'.writhe_eq, mk_of_isKink hk he hG hG', smul_smul,
        ← Units.val_mul, ← zpow_add, LinkDiagram.writhe_eq_add_sum he hsign,
        Finset.sum_singleton, neg_add, neg_add_cancel_right]
  simpa only [g, ← hF.writhe_eq, ← hF'.writhe_eq] using hg

end Canon.SphereKauffmanSkeinModule

end
