import Canon.Other.Proofs.Lemmas.Knot.SkeinRealisation.Descending
import Canon.Other.Proofs.Lemmas.Knot.UnlinkOrientation
import Canon.Other.Proofs.Lemmas.Knot.DiagramCode.UnorientedSkeinInduction
import Canon.Other.Proofs.Lemmas.KnotPolynomial.BracketInvariance
import Canon.Other.Proofs.Lemmas.KnotPolynomial.BracketRecursion
import Canon.Other.Proofs.Lemmas.KnotPolynomial.KauffmanCircles
import Canon.Other.Proofs.Lemmas.KnotPolynomial.KauffmanSkein.LinkClass
import Canon.Other.Proofs.Lemmas.KnotPolynomial.Skein.Traversal

/-!
# Classes in the Kauffman skein module are values of Kauffman's invariant

By descending induction the class of every framed link with a component is Kauffman's invariant of
one of its blackboard diagrams times the trivial knot. The invariant thus depends only on the
framed link and, extended by `1` on the empty link, gives a functional on the module.
-/

noncomputable section

namespace Canon

open UnorientedDiagram (circles)
open SpatialFramedLink (flatUnlink)

variable {R : Type*} [CommRing R] {a x : Rˣ} {Φ : UnorientedDiagram → R}

namespace SphereKauffmanSkeinModule

/-- The crossingless diagram represents the flat unlink with its blackboard framing. -/
theorem circles_representsFramed (n : ℕ) : (circles n).RepresentsFramed (flatUnlink n) :=
  .of_linkDiagram ⟨_, KnotExample.circles_isProjectionOf_unlink n,
    SpatialFramedLink.isIsotopic_refl _⟩ (UnorientedDiagram.isIso_refl _)

/-- A flat unlink is a power of `(a + a⁻¹) / x - 1` times the trivial knot. -/
theorem mk_flatUnlink (n : ℕ) :
    mk a x (flatUnlink (n + 1)) =
      ((↑x⁻¹ : R) * ((a : R) + ↑a⁻¹) - 1) ^ n • mk a x (flatUnlink 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [mk_addCircle (circles_representsFramed (n + 1)) (circles_representsFramed (n + 2)), ih,
      smul_smul, ← pow_succ']

/-- On a framed trivial link the class is Kauffman's invariant times the trivial knot. -/
theorem mk_eq_of_isIsotopic_unlink (hΦ : IsKauffmanLambda a (x : R) Φ) {D : UnorientedDiagram}
    {F : SpatialFramedLink} {n : ℕ} (hD : D.RepresentsFramed F)
    (h : F.toLink.IsIsotopic (Link.unlink (n + 1))) :
    mk a x F = Φ D • mk a x (flatUnlink 1) := by
  obtain ⟨E, hE, hEF⟩ := hD.exists_linkDiagram fun _ => false
  rw [SpatialFramedLink.reverseComponents_false] at hEF
  have hc : (LinkDiagram.circles (n + 1)).RepresentsFramed (flatUnlink (n + 1)) :=
    ⟨_, KnotExample.circles_isProjectionOf_unlink _, SpatialFramedLink.isIsotopic_refl _⟩
  have h₁ := zpow_neg_writhe_smul_mk_eq (a := a) (x := x) hEF hc h
  have h₂ := hΦ.zpow_neg_writhe_mul_eq (hEF.represents.reidemeisterEquiv hc.represents h)
  rw [show (LinkDiagram.circles (n + 1)).writhe = 0 from rfl, neg_zero, zpow_zero, Units.val_one]
    at h₁ h₂
  rw [one_smul, mk_flatUnlink,
    ← (show Φ (LinkDiagram.circles (n + 1)).toUnorientedDiagram =
      ((↑x⁻¹ : R) * ((a : R) + ↑a⁻¹) - 1) ^ n from hΦ.apply_circles n),
    ← one_mul (Φ _), ← h₂, mul_smul] at h₁
  rw [← hΦ.eq_of_isIso hE]
  exact ((a ^ (-E.writhe)).isUnit.smul_left_cancel).1 h₁

/-- A code without crossings is the projection of trivial links only. -/
theorem _root_.Canon.LinkDiagram.IsProjectionOf.isUnlink_of_numCrossings_eq_zero {E : LinkDiagram}
    {L : Link} (hE : E.IsProjectionOf L) (h : E.numCrossings = 0) : L.IsUnlink := by
  obtain ⟨ts, hts⟩ := SkeinState.exists_isTraversal E.visitPerm
  have : IsEmpty (Fin E.numCrossings) := by rw [h]; infer_instance
  refine hE.isUnlink_of_isAscending hts ((SkeinState.isAscending_ascendingPattern _ hts.nodup).congr
    fun c _ => isEmptyElim c)

/-- The skein relation carries the formula to a diagram from the switched and smoothed ones. -/
theorem mk_eq_of_skein (hΦ : IsKauffmanLambda a (x : R) Φ) {D : UnorientedDiagram}
    {F : SpatialFramedLink} (hD : D.RepresentsFramed F) (c : Fin D.numCrossings)
    {Fm FA FB : SpatialFramedLink} (hm : (D.switchCrossing c).RepresentsFramed Fm)
    (hA : (D.smooth c false).RepresentsFramed FA) (hB : (D.smooth c true).RepresentsFramed FB)
    (em : mk a x Fm = Φ (D.switchCrossing c) • mk a x (flatUnlink 1))
    (eA : mk a x FA = Φ (D.smooth c false) • mk a x (flatUnlink 1))
    (eB : mk a x FB = Φ (D.smooth c true) • mk a x (flatUnlink 1)) :
    mk a x F = Φ D • mk a x (flatUnlink 1) := by
  rw [eq_sub_of_add_eq (mk_skein (a := a) (x := x) hD hm hA hB), em, eA, eB, smul_add, smul_smul,
    smul_smul,
    ← add_smul, ← sub_smul, ← mul_add, ← hΦ.skein D hD.isPlanar c, add_sub_cancel_right]

/-- On every diagram of a nonempty link an added circle has the factor `(a + a⁻¹) / x - 1`, and
some framed link on the diagram satisfies the formula. -/
theorem addCircle_and_exists_mk_eq (hΦ : IsKauffmanLambda a (x : R) Φ) {D : UnorientedDiagram}
    {L : Link} (hD : D.Represents L) :
    D.numComponents ≠ 0 → Φ D.addCircle = ((↑x⁻¹ : R) * ((a : R) + ↑a⁻¹) - 1) * Φ D ∧
      ∃ F, D.RepresentsFramed F ∧ mk a x F = Φ D • mk a x (flatUnlink 1) := by
  refine hD.skein_induction (P := fun D => D.numComponents ≠ 0 →
    Φ D.addCircle = ((↑x⁻¹ : R) * ((a : R) + ↑a⁻¹) - 1) * Φ D ∧
    ∃ F, D.RepresentsFramed F ∧ mk a x F = Φ D • mk a x (flatUnlink 1)) ?_ ?_ ?_
  · intro D D' h hP hne
    obtain ⟨e, F, hF, eF⟩ := hP (by rwa [h.numComponents_eq])
    rw [← hΦ.eq_of_isIso h.addCircle, ← hΦ.eq_of_isIso h]
    exact ⟨e, F, hF.of_isIso h, eF⟩
  · intro D L hD hL hne
    obtain ⟨E, hE, r, M, hM, hEM⟩ := hD
    obtain ⟨n, hn⟩ : ∃ n, L.numComponents = n + 1 := ⟨L.numComponents - 1, by
      have := (hE.numComponents_eq.symm.trans hEM.numComponents_eq)
      obtain ⟨e, -⟩ := hM
      have he : L.numComponents = M.numComponents := Fin.equiv_iff_eq.mp ⟨e⟩
      omega⟩
    have hu : M.IsIsotopic (Link.unlink (n + 1)) := by
      have hu' : (L.reverseComponents r).IsUnlink :=
        (Link.IsIsotopicUnoriented.symm ⟨r, Link.isIsotopic_refl _⟩).trans hL
      have h := hM.symm.trans hu'.isIsotopic_unlink
      rwa [show (L.reverseComponents r).numComponents = n + 1 from hn] at h
    have hF : D.RepresentsFramed (M.blackboard hEM.1.immersed) :=
      .of_linkDiagram ⟨M, hEM, SpatialFramedLink.isIsotopic_refl _⟩ hE
    refine ⟨?_, _, hF, mk_eq_of_isIsotopic_unlink hΦ hF hu⟩
    rw [← hΦ.eq_of_isIso hE, ← hΦ.eq_of_isIso hE.addCircle]
    exact hΦ.apply_addCircle_of_represents_unlink ⟨M, hu.symm, hEM⟩
  · intro D L c hD hm hA hB
    have hne : D.numCrossings ≠ 0 := (Fin.pos c).ne'
    have hsm := fun b => (UnorientedDiagram.numComponents_ne_zero_iff _).2
      (D.smooth_numCrossings_ne_zero_or c b)
    obtain ⟨em, Fm, hFm, eFm⟩ := hm ((UnorientedDiagram.numComponents_ne_zero_iff _).2 (.inl hne))
    obtain ⟨eA, FA, hFA, eFA⟩ := hA (hsm false)
    obtain ⟨eB, FB, hFB, eFB⟩ := hB (hsm true)
    obtain ⟨F, hF⟩ := hD.exists_representsFramed
    refine fun _ => ⟨?_, F, hF, mk_eq_of_skein hΦ hF c hFm hFA hFB eFm eFA eFB⟩
    have hp := hF.isPlanar
    have h := hΦ.skein D.addCircle hp.addCircle c
    have hs : Φ (D.addCircle.switchCrossing c) =
        ((↑x⁻¹ : R) * ((a : R) + ↑a⁻¹) - 1) * Φ (D.switchCrossing c) := em
    rw [hs, hΦ.eq_of_isIso (D.smooth_addCircle_isIso c false),
      hΦ.eq_of_isIso (D.smooth_addCircle_isIso c true), eA, eB] at h
    linear_combination h - ((↑x⁻¹ : R) * ((a : R) + ↑a⁻¹) - 1) * hΦ.skein D hp c

/-- The class of a nonempty framed link is Kauffman's invariant of any of its diagrams times the
trivial knot. -/
theorem mk_eq_smul_flatUnlink (hΦ : IsKauffmanLambda a (x : R) Φ) {D : UnorientedDiagram}
    {F : SpatialFramedLink} (hD : D.RepresentsFramed F) (hne : F.numComponents ≠ 0) :
    mk a x F = Φ D • mk a x (flatUnlink 1) := by
  by_cases h0 : D.numCrossings = 0
  · obtain ⟨E, hE, hEF⟩ := hD.exists_linkDiagram fun _ => false
    rw [SpatialFramedLink.reverseComponents_false] at hEF
    obtain ⟨M, hM, hMF⟩ := hEF
    have hu := (hM.isUnlink_of_numCrossings_eq_zero
      (hE.numCrossings_eq.trans h0)).isIsotopic_unlink
    obtain ⟨e, -⟩ := hMF.toLink
    have hn : M.numComponents = F.numComponents - 1 + 1 := by
      have he : M.numComponents = F.numComponents := Fin.equiv_iff_eq.mp ⟨e⟩
      omega
    rw [hn] at hu
    exact mk_eq_of_isIsotopic_unlink hΦ hD (hMF.toLink.symm.trans hu)
  · let c : Fin D.numCrossings := ⟨0, Nat.pos_of_ne_zero h0⟩
    have key := fun {U : UnorientedDiagram} {L : Link} (hU : U.Represents L)
      (h : U.numComponents ≠ 0) => (addCircle_and_exists_mk_eq hΦ hU h).2
    have hsm := fun b => (UnorientedDiagram.numComponents_ne_zero_iff _).2
      (D.smooth_numCrossings_ne_zero_or c b)
    obtain ⟨Lm, hLm⟩ := hD.represents.exists_switchCrossing c
    obtain ⟨LA, hLA⟩ := hD.represents.exists_smooth c false
    obtain ⟨LB, hLB⟩ := hD.represents.exists_smooth c true
    obtain ⟨Fm, hFm, em⟩ := key hLm ((UnorientedDiagram.numComponents_ne_zero_iff _).2 (.inl h0))
    obtain ⟨FA, hFA, eA⟩ := key hLA (hsm false)
    obtain ⟨FB, hFB, eB⟩ := key hLB (hsm true)
    exact mk_eq_of_skein hΦ hD c hFm hFA hFB em eA eB

end SphereKauffmanSkeinModule

/-- Kauffman's invariant is the same on all blackboard diagrams of an unoriented framed link. -/
theorem IsRegularInvariant.eq_of_representsFramed (hΦ : IsRegularInvariant a Φ)
    {D D' : UnorientedDiagram} {F F' : SpatialFramedLink} (hD : D.RepresentsFramed F)
    (hD' : D'.RepresentsFramed F') (h : F.IsIsotopicUnoriented F') : Φ D = Φ D' := by
  obtain ⟨r, hr⟩ := h
  obtain ⟨E, hE, hEF⟩ := hD.exists_linkDiagram r
  obtain ⟨E', hE', hEF'⟩ := hD'.exists_linkDiagram fun _ => false
  rw [SpatialFramedLink.reverseComponents_false] at hEF'
  have hEG := hEF.of_isIsotopic hr
  have hinv := hΦ.zpow_neg_writhe_mul_eq
    (hEG.represents.reidemeisterEquiv hEF'.represents (Link.isIsotopic_refl _))
  rw [hEG.writhe_eq, hEF'.writhe_eq] at hinv
  rw [← hΦ.eq_of_isIso hE, ← hΦ.eq_of_isIso hE']
  exact (Units.isUnit _).mul_left_cancel hinv

namespace SphereKauffmanSkeinModule

/-- The empty link spans the module. -/
theorem span_flatUnlink_zero
    (hmk : ∀ (D : UnorientedDiagram) (F : SpatialFramedLink), D.RepresentsFramed F →
      F.numComponents ≠ 0 → mk a x F = Φ D • mk a x (flatUnlink 1))
    (y : SphereKauffmanSkeinModule a x) : ∃ r : R, r • mk a x (flatUnlink 0) = y := by
  induction y using Submodule.Quotient.induction_on with | _ f => ?_
  induction f using Finsupp.induction_linear with
  | zero => exact ⟨0, zero_smul _ _⟩
  | add f g hf hg =>
    obtain ⟨r, hr⟩ := hf
    obtain ⟨s, hs⟩ := hg
    exact ⟨r + s, by rw [add_smul, hr, hs, Submodule.Quotient.mk_add]⟩
  | single T r =>
    induction T using Quot.ind with | mk F => ?_
    have hF : ∃ t : R, t • mk a x (flatUnlink 0) = mk a x F := by
      obtain ⟨D, hD⟩ := F.exists_representsFramed
      have hU : D.toUnorientedDiagram.RepresentsFramed F :=
        .of_linkDiagram hD (UnorientedDiagram.isIso_refl _)
      by_cases hne : F.numComponents = 0
      · refine ⟨1, (one_smul R _).trans (mk_eq_mk_of_isIsotopicUnoriented ?_)⟩
        exact SpatialFramedLink.IsIsotopic.isIsotopicUnoriented ⟨Equiv.cast (congrArg Fin hne.symm),
          .refl, fun _ => .id, fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
      · exact ⟨Φ D.toUnorientedDiagram * ((↑x⁻¹ : R) * ((a : R) + ↑a⁻¹) - 1), by
          rw [hmk _ F hU hne, mul_smul,
            mk_addCircle (circles_representsFramed 0) (circles_representsFramed 1)]⟩
    obtain ⟨t, ht⟩ := hF
    exact ⟨r * t, by
      rw [mul_smul, ht, mk, ← Submodule.Quotient.mk_smul, Finsupp.smul_single_one]; rfl⟩

/-- Kauffman's invariant gives a functional on the module with value `1` on the empty link. -/
theorem exists_functional (hΦ : IsKauffmanLambda a (x : R) Φ)
    (haddCircle : ∀ (D : UnorientedDiagram) (F : SpatialFramedLink), D.RepresentsFramed F →
      F.numComponents ≠ 0 → Φ D.addCircle = ((↑x⁻¹ : R) * ((a : R) + ↑a⁻¹) - 1) * Φ D) :
    ∃ φ : SphereKauffmanSkeinModule a x →ₗ[R] R, φ (mk a x (flatUnlink 0)) = 1 := by
  classical
  choose C hC using SpatialFramedLink.exists_representsFramed
  have hC' : ∀ F, (C F).toUnorientedDiagram.RepresentsFramed F := fun F =>
    .of_linkDiagram (hC F) (UnorientedDiagram.isIso_refl _)
  let f : UnorientedFramedLinkType → R := Quot.lift
    (fun F => if F.numComponents = 0 then 1
      else ((↑x⁻¹ : R) * ((a : R) + ↑a⁻¹) - 1) * Φ (C F).toUnorientedDiagram) fun F G h => by
      obtain ⟨r, e, -⟩ := id h
      have hn : F.numComponents = G.numComponents := Fin.equiv_iff_eq.mp ⟨e⟩
      simp only [hn, hΦ.eq_of_representsFramed (hC' F) (hC' G) h]
  have hf : ∀ {D : UnorientedDiagram} {F : SpatialFramedLink}, D.RepresentsFramed F →
      D.numComponents ≠ 0 → f (linkClass F) = ((↑x⁻¹ : R) * ((a : R) + ↑a⁻¹) - 1) * Φ D :=
    fun {D F} h hne => by
    have hn : F.numComponents ≠ 0 := h.numComponents_eq ▸ hne
    show (if F.numComponents = 0 then 1
      else ((↑x⁻¹ : R) * ((a : R) + ↑a⁻¹) - 1) * Φ (C F).toUnorientedDiagram) = _
    rw [if_neg hn,
      hΦ.eq_of_representsFramed (hC' F) h (SpatialFramedLink.isIsotopicUnoriented_refl F)]
  refine ⟨lift f (fun D c Lp Lm LA LB hp hm hA hB => ?_)
    (fun D D' c s e L₁ L hk hs he h₁ h => ?_) (fun D L L' h h' => ?_), ?_⟩
  · have hne : D.numCrossings ≠ 0 := (Fin.pos c).ne'
    have hsm := fun b => (UnorientedDiagram.numComponents_ne_zero_iff _).2
      (D.smooth_numCrossings_ne_zero_or c b)
    rw [hf hp ((UnorientedDiagram.numComponents_ne_zero_iff _).2 (.inl hne)),
      hf hm ((UnorientedDiagram.numComponents_ne_zero_iff _).2 (.inl hne)), hf hA (hsm _),
      hf hB (hsm _), smul_eq_mul]
    linear_combination ((↑x⁻¹ : R) * ((a : R) + ↑a⁻¹) - 1) * hΦ.skein D hp.isPlanar c
  · have hne := (UnorientedDiagram.numComponents_ne_zero_iff D.toUnorientedDiagram).2
      (.inl (Fin.pos c).ne')
    have heven : Even (s : ℕ) := Nat.even_iff.2 <| by
      simpa [LinkDiagram.isPositive_of_isKink hk] using hs
    rw [hf h₁ hne, hf h (by rwa [he.numComponents_eq]),
      hΦ.curl D.toUnorientedDiagram D' c s e h₁.isPlanar h.isPlanar hk he, if_pos heven,
      smul_eq_mul]
    ring
  · have hne : D.addCircle.numComponents ≠ 0 :=
      (UnorientedDiagram.numComponents_ne_zero_iff _).2 (.inr (Nat.succ_ne_zero _))
    rw [hf h' hne, smul_eq_mul]
    by_cases h0 : L.numComponents = 0
    · have hD := (not_congr (UnorientedDiagram.numComponents_ne_zero_iff D)).1
        (by rw [h.numComponents_eq, h0]; simp)
      push Not at hD
      have hcirc : D.addCircle.IsIso (circles 1) := ⟨congrArg (· + 1) hD.2,
        Equiv.cast (congrArg Fin hD.1), fun _ => false, fun y => (hD.1 ▸ y.1 : Fin 0).elim0⟩
      show ((↑x⁻¹ : R) * ((a : R) + ↑a⁻¹) - 1) * _ =
        ((↑x⁻¹ : R) * ((a : R) + ↑a⁻¹) - 1) * (if L.numComponents = 0 then 1 else _)
      rw [hΦ.eq_of_isIso hcirc, hΦ.circle, if_pos h0]
    · rw [hf h (h.numComponents_eq ▸ h0), haddCircle D L h h0]
  · rw [lift_mk]
    exact if_pos rfl

end SphereKauffmanSkeinModule

end Canon

end
