import Canon.Other.Proofs.Lemmas.Knot.BlackboardWrithe
import Canon.Other.Proofs.Lemmas.Knot.FramedUnoriented
import Canon.Other.Proofs.Lemmas.Knot.Framing.Shadow
import Canon.Other.Proofs.Lemmas.Knot.UnorientedRepresents
import Canon.Other.Proofs.Lemmas.Knot.ProjectionCode
import Canon.Other.Proofs.Lemmas.Knot.ProjectionPlanar
import Canon.Other.Proofs.Lemmas.Knot.Reidemeister.Reversal
import Canon.Other.Proofs.Lemmas.Braid.BraidedLink.Framing
import Canon.Other.Proofs.Lemmas.Braid.Braiding.Braided

/-!
# Diagrams of framed links

Every framed link has a diagram with the blackboard framing. Reversing components keeps the
blackboard framing up to deformation, so a diagram of an unoriented framed link may be oriented at
will. The writhe of an oriented diagram is then the sum of the framing numbers and twice the total
linking number, an invariant of oriented framed links.
-/

noncomputable section

open scoped ContDiff Real

namespace Canon

namespace Link

variable (L : Link)

/-- The blackboard framing of a link with some components reversed is that of the link, reversed
with them, up to deformation that keeps the numbers of the components. -/
theorem blackboard_reverseComponents_isIsotopicVia (r : Fin L.numComponents → Bool)
    (h : ∀ i t, deriv (L.shadow i) t ≠ 0)
    (h' : ∀ i t, deriv ((L.reverseComponents r).shadow i) t ≠ 0) :
    ((L.reverseComponents r).blackboard h').IsIsotopicVia
      ((L.blackboard h).reverseComponents r) (Equiv.refl _) := by
  refine ⟨.refl, fun _ => .id, fun _ _ => rfl, fun i => ?_⟩
  simp only [AmbientIsotopy.refl, CircleReparam.id, fderiv_fun_id, ContinuousLinearMap.coe_id',
    id_eq]
  have hi := Link.isShadowImmersed h' i
  change Fin L.numComponents at i
  change AreFramingsHomotopic ((L.reverseComponents r).curve i) (blackboardField ((L.reverseComponents r).curve i))
    fun t => if r i then (L.blackboard h).framing i (-t) else (L.blackboard h).framing i t
  cases hr : r i
  · simp only [Bool.false_eq_true, if_false]
    have he : (L.reverseComponents r).curve i = L.curve i := by
      simp [Link.reverseComponents, hr]
    rw [he] at hi ⊢
    exact ((L.blackboard h).isFraming i).homotopic_refl
  · simp only [if_true]
    have he : (L.reverseComponents r).curve i = fun t => L.curve i (-t) := by
      simp [Link.reverseComponents, hr]
    have hturn : (fun t => (L.blackboard h).framing i (-t)) =
        turnedField ((L.reverseComponents r).curve i) fun _ => π := by
      funext t
      have hd : ∀ t, deriv (fun t => L.curve i (-t)) t = -deriv (L.curve i) (-t) := fun t =>
        deriv_comp_neg (f := L.curve i) (x := t)
      ext m
      fin_cases m <;> simp [turnedField, normalField, blackboardField, Link.blackboard, he, hd]
    have hzero : blackboardField ((L.reverseComponents r).curve i) =
        normalField ((L.reverseComponents r).curve i) (fun t => Real.exp 0 * Real.cos 0)
          fun t => Real.exp 0 * Real.sin 0 := by
      funext t
      simp [normalField]
    rw [hturn, hzero]
    exact hi.areFramingsHomotopic_turnedField (r := fun _ => 0) (φ := fun _ => 0) (k := 0)
      contDiff_const (fun _ => rfl) contDiff_const contDiff_const (by simp) (by simp)

/-- The blackboard framing of a link with some components reversed is isotopic to that of the link,
reversed with them. -/
theorem blackboard_reverseComponents_isIsotopic (r : Fin L.numComponents → Bool)
    (h : ∀ i t, deriv (L.shadow i) t ≠ 0)
    (h' : ∀ i t, deriv ((L.reverseComponents r).shadow i) t ≠ 0) :
    ((L.reverseComponents r).blackboard h').IsIsotopic ((L.blackboard h).reverseComponents r) :=
  ⟨_, L.blackboard_reverseComponents_isIsotopicVia r h h'⟩

end Link

namespace LinkDiagram

variable {D D' : LinkDiagram} {F G : SpatialFramedLink}

lemma RepresentsFramed.of_isIsotopic (hD : D.RepresentsFramed F) (h : F.IsIsotopic G) :
    D.RepresentsFramed G :=
  let ⟨L, hL, hF⟩ := hD
  ⟨L, hL, hF.trans h⟩

lemma RepresentsFramed.of_isIso (hD : D.RepresentsFramed F) (h : D.IsIso D') :
    D'.RepresentsFramed F :=
  let ⟨L, hL, hF⟩ := hD
  ⟨L, hL.of_isIso h, hF⟩

lemma RepresentsFramed.represents (hD : D.RepresentsFramed F) : D.Represents F.toLink :=
  let ⟨_, hL, hF⟩ := hD
  hL.represents.of_isIsotopic hF.toLink

/-- The writhe is the sum of the framing numbers and twice the total linking number. -/
theorem RepresentsFramed.writhe_eq (hD : D.RepresentsFramed F) :
    D.writhe = (∑ i, F.framingNumber i) + 2 * F.toLink.totalLinkingNumber := by
  classical
  obtain ⟨L, hL, hF⟩ := hD
  obtain ⟨e, he⟩ := hF.exists_framingNumber_eq
  obtain ⟨comp, hmix, hfr⟩ := hL.exists_framingNumber_blackboard
  have hsum : ∑ i, F.framingNumber i =
      ∑ c, if D.componentSetoid (c, 0) (c, 1) then D.sign c else 0 := by
    rw [← Fintype.sum_equiv e _ _ (fun i => (he i).symm)]
    change ∑ i : Fin L.numComponents, (L.blackboard hL.1.immersed).framingNumber i = _
    simp only [hfr]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun c _ => ?_
    by_cases hc : comp (c, false) = comp (c, true)
    · rw [if_pos ((hmix c).2 hc), hc]
      simp
    · rw [if_neg (mt (hmix c).1 hc)]
      exact Finset.sum_eq_zero fun i _ => if_neg fun h => hc (h.2.trans h.1.symm)
  rw [hsum, ← hF.toLink.totalLinkingNumber_eq]
  change _ = _ + 2 * L.totalLinkingNumber
  rw [hL.two_mul_totalLinkingNumber, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun c _ => ?_
  unfold mixedSign
  split_ifs <;> simp

end LinkDiagram

namespace UnorientedDiagram

variable {D D' : UnorientedDiagram} {F G : SpatialFramedLink}

/-- Any orientation of the components of a framed link has a diagram on the same code. -/
theorem RepresentsFramed.exists_linkDiagram (hD : D.RepresentsFramed F)
    (r : Fin F.numComponents → Bool) :
    ∃ E : LinkDiagram, E.toUnorientedDiagram.IsIso D ∧
      E.RepresentsFramed (F.reverseComponents r) := by
  obtain ⟨E, hE, s, L, hL, hF⟩ := hD
  obtain ⟨e, he⟩ := hF.reverseComponents_comp
  obtain ⟨E', hE', hL'⟩ := hL.exists_reverseComponents ((fun i => s i ^^ r i) ∘ e)
  refine ⟨E', hE'.trans hE, _, hL', ?_⟩
  have hc := SpatialFramedLink.reverseComponents_reverseComponents F s fun i => s i ^^ r i
  simp only [← Bool.xor_assoc, Bool.xor_self, Bool.false_xor] at hc
  exact (L.blackboard_reverseComponents_isIsotopic _ hL.1.immersed _).trans
    (hc ▸ he fun i => s i ^^ r i)

lemma RepresentsFramed.of_isIso (hD : D.RepresentsFramed F) (h : D.IsIso D') :
    D'.RepresentsFramed F :=
  let ⟨E, hE, hF⟩ := hD
  ⟨E, hE.trans h, hF⟩

lemma RepresentsFramed.of_linkDiagram {E : LinkDiagram} (h : E.RepresentsFramed F)
    (hE : E.toUnorientedDiagram.IsIso D) : D.RepresentsFramed F :=
  ⟨E, hE, fun _ => false, by rwa [SpatialFramedLink.reverseComponents_false]⟩

lemma RepresentsFramed.represents (hD : D.RepresentsFramed F) : D.Represents F.toLink :=
  let ⟨E, hE, r, hF⟩ := hD
  ⟨E, hE, r, hF.represents⟩

lemma RepresentsFramed.isPlanar (hD : D.RepresentsFramed F) : D.IsPlanar :=
  hD.represents.isPlanar

lemma RepresentsFramed.numComponents_eq (hD : D.RepresentsFramed F) :
    D.numComponents = F.numComponents :=
  hD.represents.numComponents_eq

/-- An unoriented diagram represents a framed link only up to isotopy and reversal. -/
lemma RepresentsFramed.of_isIsotopicUnoriented (hD : D.RepresentsFramed F)
    (h : F.IsIsotopicUnoriented G) : D.RepresentsFramed G := by
  obtain ⟨r, hr⟩ := h
  obtain ⟨E, hE, hF⟩ := hD.exists_linkDiagram r
  exact .of_linkDiagram (hF.of_isIsotopic hr) hE

/-- A diagram of a link is the blackboard diagram of some framed link. -/
theorem Represents.exists_representsFramed {L : Link} (hD : D.Represents L) :
    ∃ F, D.RepresentsFramed F :=
  let ⟨_, hE, _, _, _, hM⟩ := hD
  ⟨_, .of_linkDiagram ⟨_, hM, SpatialFramedLink.isIsotopic_refl _⟩ hE⟩

end UnorientedDiagram

namespace SpatialFramedLink

/-- Every oriented framed link has a diagram with the blackboard framing. -/
theorem exists_representsFramed (F : SpatialFramedLink) :
    ∃ D : LinkDiagram, D.RepresentsFramed F := by
  obtain ⟨L, hL, hb⟩ := F.toLink.exists_isIsotopic_isBraided
  obtain ⟨G, rfl, hFG⟩ := F.exists_isIsotopic_toLink_eq hL
  obtain ⟨M, -, hg, hGM⟩ := BraidTwist.exists_isIsotopic_blackboard hb
  obtain ⟨D, hD⟩ := hg.exists_isProjectionOf
  exact ⟨D, M, hD, (hFG.trans hGM).symm⟩

end SpatialFramedLink

end Canon

end
