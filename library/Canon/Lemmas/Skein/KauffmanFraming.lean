/-
Kauffman's polynomial of framed links in Euclidean 3-space: blackboard framings and twists.
-/
import Canon.Lemmas.Skein.KauffmanFunction
import Canon.Lemmas.Knot.FramedTwistLinking

/-!
# Kauffman's polynomial of framed links in `ℝ³`: blackboard framings and twists

* `Diagram.PD.Presents.sum_finsum_overCrossings_eq`: for the code `P` of the vertical projection
  of a link, the signs of the crossings of the curves of the projection with themselves add up to
  the number `s(P)` of the code.
* `Knot.FramedLink.framing_bandLink_of_horizontal`: the total framing of the band link of a link
  with a horizontal normal field perpendicular to it is `s(P)`; so Kauffman's polynomial of the
  band link is `Λ(P)` (`Knot.FramedLink.kauffman_bandLink_of_horizontal`).
* `Knot.FramedLink.framing_bandLink_twist`: `k i` more twists on the component `i` raise the
  total framing by the sum of the `k i`; so they multiply Kauffman's polynomial by `a` to that
  power (`Knot.FramedLink.kauffman_bandLink_twist`).
-/

open Set
open scoped Manifold ContDiff

noncomputable section

/-- Finitely many positive numbers and a positive number have a common positive lower bound. -/
theorem Knot.exists_pos_le_forall_le {ι : Type*} [Finite ι] (e : ι → ℝ) (he : ∀ i, 0 < e i)
    {w : ℝ} (hw : 0 < w) : ∃ ε : ℝ, 0 < ε ∧ ε ≤ w ∧ ∀ i, ε ≤ e i := by
  obtain ⟨o₀, ho₀⟩ := Finite.exists_min (fun o : Option ι => o.elim w e)
  refine ⟨o₀.elim w e, ?_, ho₀ none, fun i => ho₀ (some i)⟩
  cases o₀ with
  | none => exact hw
  | some i => exact he i

namespace Diagram

namespace PD

open LinkPoly LinkPoly.KauffmanDescent

variable {n : ℕ} {P : PD} {o : P.Orientation} {D : PlaneDiagram n}
  {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}

/-- If the code `P` is the code of the vertical projection `D` of a link in `ℝ³`, the local
writhes of the crossings of the curves of `D` with themselves add up to the sum of the signs of
the crossings of a component of `P` with itself. -/
theorem Presents.sum_finsum_overCrossings_eq (hP : P.Presents o D) (hD : D.IsProjectionOf L) :
    ∑ i, ∑ᶠ p ∈ D.overCrossings i i, D.localWrithe p = selfWrithe P := by
  classical
  have h1 : P.writhe o = D.writhe := hP.writhe_eq
  have h3 : P.writhe o = selfWrithe P + 2 * L.totalLinkingNumber :=
    IsDiagramOf.writhe_eq_selfWrithe_add ⟨D, hP, hD.isDiagramOf⟩
  have hmix : ∀ i j : Fin n, i ≠ j →
      ∑ᶠ p ∈ D.overCrossings i j, D.localWrithe p = L.linkingNumber i j := by
    intro i j hij
    rw [D.overCrossings_of_ne hij, hD.linkingNumber_eq_over hij]
  have h2 : D.writhe = ∑ i, ∑ᶠ p ∈ D.overCrossings i i, D.localWrithe p +
      2 * L.totalLinkingNumber := by
    rw [D.writhe_eq_sum_overCrossings, Fintype.sum_prod_type, Knot.Link.totalLinkingNumber,
      Finset.mul_sum, ← Finset.sum_add_distrib]
    have hsplit : ∀ i : Fin n, ∑ j, ∑ᶠ p ∈ D.overCrossings i j, D.localWrithe p =
        ∑ᶠ p ∈ D.overCrossings i i, D.localWrithe p +
          ∑ j, if i = j then 0 else L.linkingNumber i j := by
      intro i
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
      congr 1
      rw [← Finset.sum_erase (a := i) (Finset.univ : Finset (Fin n)) (by simp)]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hji : i ≠ j := fun h => (Finset.ne_of_mem_erase hj) h.symm
      rw [if_neg hji, hmix i j hji]
    have hsym : ∑ i : Fin n, ∑ j, (if i = j then (0 : ℤ) else L.linkingNumber i j) =
        ∑ i : Fin n, 2 * ∑ j, if i < j then L.linkingNumber i j else 0 := by
      have e : ∀ i j : Fin n, (if i = j then (0 : ℤ) else L.linkingNumber i j) =
          (if i < j then L.linkingNumber i j else 0) +
            (if j < i then L.linkingNumber j i else 0) := by
        intro i j
        rcases lt_trichotomy i j with h | h | h
        · simp [h, h.ne, h.not_gt]
        · simp [h]
        · simp [h, h.ne', h.not_gt, L.linkingNumber_symm i j]
      simp_rw [e, Finset.sum_add_distrib]
      rw [Finset.sum_comm (f := fun i j => if j < i then L.linkingNumber j i else 0)]
      simp_rw [two_mul, Finset.sum_add_distrib]
    simp_rw [hsplit, Finset.sum_add_distrib]
    rw [hsym]
  have h4 := h2.symm.trans (h1.symm.trans h3)
  linarith

end PD

end Diagram

namespace Knot

namespace FramedLink

open Diagram LinkPoly LinkPoly.KauffmanDescent Skein

variable {R : Type*} [CommRing R] {a : Rˣ} {z : R} {Λ : PD → R} {n : ℕ}

/-- **The total framing of a blackboard framed link.**  Let a plane diagram `D` with code `P` be
the vertical projection of the link of a framed link `K` of `ℝ³` whose field is horizontal and
perpendicular to the link.  Then the total framing of the band link of `K` is the sum of the signs
of the crossings of a component of `P` with itself. -/
theorem framing_bandLink_of_horizontal (K : FramedLink (EuclideanSpace ℝ (Fin 3)) n)
    {D : PlaneDiagram n}
    (hD : D.IsProjectionOf K.toLink)
    (hK : ∀ i t, K.framing i t 2 = 0 ∧ inner ℝ (K.framing i t) (deriv (K.toFun i) t) = 0)
    {P : PD} {o : P.Orientation} (hP : P.Presents o D) {w : ℝ}
    (hw : IsBandFamily 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (K.bandOfWidth w)) (hwpos : 0 < w) :
    (K.bandLink w hw).framing = selfWrithe P := by
  choose e he heq using fun i => hD.exists_pos_linkingIntegral_pushoff_eq hK i
  obtain ⟨ε, hε, hεw, hεe⟩ := exists_pos_le_forall_le e he hwpos
  have h1 := K.framing_bandLink hw hwpos hε hεw
  rw [Finset.sum_congr rfl fun i _ => heq i ε hε (hεe i), ← Finset.mul_sum] at h1
  have hpi : (4 * Real.pi) ≠ 0 := by positivity
  have h2 := mul_left_cancel₀ hpi h1
  rw [← hP.sum_finsum_overCrossings_eq hD]
  exact_mod_cast h2

/-- **Kauffman's polynomial of a blackboard framed link is `Λ` of its diagram.**  Let a plane
diagram `D` with code `P` be the vertical projection of the link of a framed link `K` of `ℝ³`,
with at least one component, whose field is horizontal and perpendicular to the link.  Then
Kauffman's polynomial of the band link of `K` is `Λ(P)`. -/
theorem kauffman_bandLink_of_horizontal (hΛ : IsKauffmanLambda a z Λ)
    (K : FramedLink (EuclideanSpace ℝ (Fin 3)) n)
    (hn : n ≠ 0) {D : PlaneDiagram n} (hD : D.IsProjectionOf K.toLink)
    (hK : ∀ i t, K.framing i t 2 = 0 ∧ inner ℝ (K.framing i t) (deriv (K.toFun i) t) = 0)
    {P : PD} {o : P.Orientation} (hP : P.Presents o D) {w : ℝ}
    (hw : IsBandFamily 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (K.bandOfWidth w)) (hwpos : 0 < w) :
    Skein.FramedLink.kauffman a Λ (K.bandLink w hw) = Λ P := by
  rw [K.kauffman_bandLink hΛ hn hw (o := o) ⟨D, hP, hD.isDiagramOf⟩,
    K.framing_bandLink_of_horizontal hD hK hP hw hwpos, sub_self, zpow_zero, Units.val_one,
    one_mul]

/-- **Twists add to the total framing.**  Adding `k i` full twists to the field along the
component `i` of a framed link of `ℝ³` raises the total framing of its band link by the sum of
the `k i`. -/
theorem framing_bandLink_twist (K : FramedLink (EuclideanSpace ℝ (Fin 3)) n) (k : Fin n → ℤ)
    {w w' : ℝ}
    (hw : IsBandFamily 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (K.bandOfWidth w)) (hwpos : 0 < w)
    (hw' : IsBandFamily 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ((K.twist k).bandOfWidth w'))
    (hwpos' : 0 < w') :
    ((K.twist k).bandLink w' hw').framing = (K.bandLink w hw).framing + ∑ i, k i := by
  obtain ⟨ε₀, hε₀, htw⟩ := K.exists_pos_forall_linkingIntegral_pushoff_twist k
  obtain ⟨ε, hε, hεw, hεe⟩ := exists_pos_le_forall_le (fun b : Bool => if b then ε₀ else w')
    (fun b => by cases b <;> simp [hε₀, hwpos']) hwpos
  have hε0 : ε ≤ ε₀ := by simpa using hεe true
  have hεw' : ε ≤ w' := by simpa using hεe false
  have h1 := K.framing_bandLink hw hwpos hε hεw
  have h2 := (K.twist k).framing_bandLink hw' hwpos' hε hεw'
  have h3 : ∑ i, linkingIntegral ((K.twist k).toFun i) ((K.twist k).pushoff i ε) =
      ∑ i, linkingIntegral (K.toFun i) (K.pushoff i ε) + 4 * Real.pi * ∑ i, (k i : ℝ) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => htw ε hε hε0 i
  rw [h3, ← h1, ← mul_add] at h2
  have hpi : (4 * Real.pi) ≠ 0 := by positivity
  have h4 := mul_left_cancel₀ hpi h2
  exact_mod_cast h4

/-- **Twists multiply Kauffman's polynomial by powers of `a`.**  Adding `k i` full twists to the
field along the component `i` of a framed link of `ℝ³` with at least one component multiplies
Kauffman's polynomial of its band link by `a` to the sum of the `k i`. -/
theorem kauffman_bandLink_twist (hΛ : IsKauffmanLambda a z Λ)
    (K : FramedLink (EuclideanSpace ℝ (Fin 3)) n) (hn : n ≠ 0)
    (k : Fin n → ℤ) {w w' : ℝ} (hw : IsBandFamily 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (K.bandOfWidth w))
    (hwpos : 0 < w)
    (hw' : IsBandFamily 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ((K.twist k).bandOfWidth w'))
    (hwpos' : 0 < w') :
    Skein.FramedLink.kauffman a Λ ((K.twist k).bandLink w' hw') =
      ((a ^ (∑ i, k i) : Rˣ) : R) * Skein.FramedLink.kauffman a Λ (K.bandLink w hw) := by
  obtain ⟨P, o, hP⟩ := PD.exists_isDiagramOf_link K.toLink
  rw [K.kauffman_bandLink hΛ hn hw hP, (K.twist k).kauffman_bandLink hΛ hn hw' (P := P) (o := o) hP,
    K.framing_bandLink_twist k hw hwpos hw' hwpos', ← mul_assoc, ← Units.val_mul, ← zpow_add]
  congr 3
  ring

end FramedLink

end Knot
