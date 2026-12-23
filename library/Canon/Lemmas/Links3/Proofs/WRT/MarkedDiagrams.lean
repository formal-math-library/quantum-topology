import Canon.Bridge.Proofs.BHMV.PairSum
import Canon.Lemmas.Links3.Proofs.Diagram.DoubledLinkingMatrix
import Canon.Other.Proofs.Lemmas.LinearAlgebra.GaussSum.Reciprocity
import Canon.Other.Proofs.Lemmas.LinearAlgebra.SignatureDual
import Canon.Published3.QuantumInvariant.MarkedDiagram

/-!
# The surgery formula on a marked diagram: two versions that agree

Some proofs mark a set `S` of components of a blackboard framed diagram for surgery. They colour
these components by the Kirby colour and expand the bracket over all colourings
(`Canon.LinkDiagram.partialKirbyBracket`, `Canon.LinkDiagram.pairBracket`), as a Laurent polynomial
that is evaluated afterwards. The official `Published3.MarkedDiagram.bracket` is taken at a unit of
any commutative ring, with an integer, the framing, on each component. With the writhes as framings
they agree, and so do the signatures of the marked components and the surgery formulas.

The statements are about an official oriented code and its translation `Diagram.PD.toLinkDiagram`;
by `Published3.Links.toLinkDiagram_ofUnoriented` every planar code is such a translation.

## Main results

In the namespace `Published3.Links.MarkedDiagrams`:

* `bracket_eq_partialKirbyBracket`, `bracket_eq_pairBracket`: the brackets agree.
* `signature_eq_subSignature`: the signatures agree.
* `pairValue_eq`: the surgery formulas agree.
-/

noncomputable section

open Polynomial Diagram
open scoped LaurentPolynomial

namespace Published3.Links.MarkedDiagrams

variable {R : Type*} [CommRing R]

/-- The bracket with one sum of colours on the marked components and one colour on each other
component is the sum of the coloured brackets over the colourings of the marked components. -/
theorem multiBracketAt_marked (A : Rˣ) (P : PD) (o : P.Orientation)
    (S : Finset (P.toLinkDiagram o).Component) {N : ℕ} (w : Fin N → ℤ[T;T⁻¹]) (k : Fin N → ℤ)
    (m : (P.toLinkDiagram o).Component → ℤ) :
    LinkPoly.multiBracketAt A P (fun a => if P.componentEquiv o a ∈ S then
        ∑ i, C (LaurentPolynomial.eval₂ (Int.castRingHom R) A (w i)) * Chebyshev.S R (k i)
      else Chebyshev.S R (m (P.componentEquiv o a))) =
    LaurentPolynomial.eval₂ (Int.castRingHom R) A (∑ f : S → Fin N, (∏ x, w (f x)) *
      (P.toLinkDiagram o).coloredBracket fun x => if h : x ∈ S then k (f ⟨x, h⟩) else m x) := by
  classical
  let e := P.componentEquiv o
  let s : P.Component → Finset (Option (Fin N)) := fun a =>
    if e a ∈ S then Finset.univ.map Function.Embedding.some else {none}
  let v : P.Component → Option (Fin N) → R := fun _ i =>
    i.elim 1 fun i => LaurentPolynomial.eval₂ (Int.castRingHom R) A (w i)
  let q : P.Component → Option (Fin N) → R[X] := fun a i =>
    Chebyshev.S R (i.elim (m (e a)) k)
  have hq : (fun a => if e a ∈ S then
        ∑ i, C (LaurentPolynomial.eval₂ (Int.castRingHom R) A (w i)) * Chebyshev.S R (k i)
      else Chebyshev.S R (m (e a))) = fun a => ∑ i ∈ s a, Polynomial.C (v a i) * q a i := by
    funext a
    by_cases h : e a ∈ S <;> simp [s, v, q, h]
  rw [hq, LinkPoly.multiBracketAt_sum, map_sum]
  refine (Finset.sum_bij
    (fun (f : S → Fin N) _ a => if h : e a ∈ S then some (f ⟨e a, h⟩) else none)
    (fun f _ => Fintype.mem_piFinset.2 fun a => ?_) (fun f _ g _ hfg => _root_.funext fun x => ?_)
    (fun g hg => ?_) fun f _ => ?_).symm
  · by_cases h : e a ∈ S <;> simp [s, h]
  · have h := congrFun hfg (e.symm x)
    simpa using h
  · have h : ∀ x : S, ∃ i, some i = g (e.symm x) := fun x => by
      have := Fintype.mem_piFinset.1 hg (e.symm x)
      simpa [s] using this
    choose f hf using h
    refine ⟨f, Finset.mem_univ _, _root_.funext fun a => ?_⟩
    by_cases h : e a ∈ S
    · simpa [h] using hf ⟨e a, h⟩
    · have := Fintype.mem_piFinset.1 hg a
      simpa [s, h, eq_comm] using this
  · rw [map_mul, map_prod]
    refine congrArg₂ (· * ·) ?_ ?_
    · let F : (P.toLinkDiagram o).Component → R := fun x =>
        if h : x ∈ S then LaurentPolynomial.eval₂ (Int.castRingHom R) A (w (f ⟨x, h⟩)) else 1
      have h : ∀ a, v a (if h : e a ∈ S then some (f ⟨e a, h⟩) else none) = F (e a) := fun a => by
        by_cases h : e a ∈ S <;> simp [v, F, h]
      refine Eq.symm ((Finset.prod_congr rfl fun a _ => h a).trans ((e.prod_comp F).trans ?_))
      rw [Fintype.prod_dite]
      simp only [Finset.prod_const_one, mul_one]
      convert rfl
    · rw [← (LinkPoly.cableBracketsAgree_toLinkDiagram P o).multiBracketAt_chebyshev]
      refine congrArg (LinkPoly.multiBracketAt A P) (_root_.funext fun a => ?_)
      by_cases h : e a ∈ S <;> simp [q, e, h]

variable (A : Rˣ) (P : PD) (o : P.Orientation) (S : Finset (P.toLinkDiagram o).Component)

/-- The framings with which an oriented code draws its components. -/
abbrev writhes (a : P.Component) : ℤ := P.linking o a a

/-- The components in a set marked as surgery components. -/
abbrev marks (a : P.Component) : Bool := decide (P.componentEquiv o a ∈ S)

/-- The bracket of a marked diagram with its writhes as framings, the colours of the marked
components being numbered by `k`. -/
theorem bracket_eq {s : Finset ℕ} {N : ℕ} {k : Fin N → ℕ}
    (hs : ∀ φ : ℕ → R[X], ∑ i ∈ s, φ i = ∑ i, φ (k i)) (m : (P.toLinkDiagram o).Component → ℕ) :
    MarkedDiagram.bracket A s P o (writhes P o) (marks P o S)
        (fun a => m (P.componentEquiv o a)) =
      LaurentPolynomial.eval₂ (Int.castRingHom R) A (∑ f : S → Fin N,
        (∏ x, Canon.unknotColourValue (k (f x))) * (P.toLinkDiagram o).coloredBracket fun x =>
          if h : x ∈ S then (k (f ⟨x, h⟩) : ℤ) else m x) := by
  rw [← multiBracketAt_marked A P o S (fun i => Canon.unknotColourValue (k i)) (fun i => k i)
    fun x => m x]
  refine congrArg (LinkPoly.multiBracketAt A P) (_root_.funext fun a => ?_)
  by_cases h : P.componentEquiv o a ∈ S <;>
    simp [h, WRT.twistedColor, hs, LinkPoly.eval₂_unknotColourValue]

/-- **The bracket with the Kirby colour on some components.** With the writhes as framings, the
official bracket with the colours `0, …, N - 1` on the components in `S` and the colour `m x` on
every other component `x` is the value at the unit `A` of the proof's bracket. -/
theorem bracket_eq_partialKirbyBracket (N : ℕ) (m : (P.toLinkDiagram o).Component → ℕ) :
    MarkedDiagram.bracket A (Finset.range N) P o (writhes P o) (marks P o S)
        (fun a => m (P.componentEquiv o a)) =
      LaurentPolynomial.eval₂ (Int.castRingHom R) A
        ((P.toLinkDiagram o).partialKirbyBracket S N m) :=
  bracket_eq A P o S (k := fun i : Fin N => i) (fun φ => Finset.sum_range φ) m

/-- **The bracket of a surgery link and a link.** With the writhes as framings, the official bracket
with the Kirby colour of the level `p` on the components in `S`, the others being kept as they are,
is the value at the unit `A` of the proof's bracket. -/
theorem bracket_eq_pairBracket (p : ℕ) :
    MarkedDiagram.bracket A (WRT.levelColours p) P o (writhes P o) (marks P o S) (fun _ => 1) =
      LaurentPolynomial.eval₂ (Int.castRingHom R) A ((P.toLinkDiagram o).pairBracket p S) :=
  bracket_eq A P o S (WRT.sum_levelColours p) fun _ => 1

/-- **The signature of the surgery link.** With the writhes as framings, the official signature of
the components in `S` is the proof's signature of them. -/
theorem signature_eq_subSignature :
    MarkedDiagram.signature P o (writhes P o) (marks P o S) =
      (P.toLinkDiagram o).subSignature S := by
  classical
  let B : Matrix {a // marks P o S a = true} {a // marks P o S a = true} ℤ :=
    (WRT.framedLinkingMatrix P o (writhes P o)).submatrix Subtype.val Subtype.val
  let i : {a // marks P o S a = true} ≃ S :=
    (P.componentEquiv o).subtypeEquiv fun a => by simp
  have hB : ∀ a b, B a b = P.linkingMatrix o a.1 b.1 := fun a b => by
    show (if a.1 = b.1 then P.linking o a.1 a.1 else P.linking o a.1 b.1) = P.linking o b.1 a.1
    split_ifs with h
    · rw [h]
    · exact DoubledLinkingMatrix.linking_comm P o _ _
  have hsymm : B.IsSymm := Matrix.IsSymm.ext fun a b => by
    rw [hB, hB]
    exact DoubledLinkingMatrix.linking_comm P o _ _
  rw [Canon.LinkDiagram.subSignature, ← Canon.IntegralForm.signature_submatrix_equiv i,
    MarkedDiagram.signature, Matrix.signature_map_intCast _ hsymm, ← one_mul
      (Canon.IntegralForm.signature _), ← Int.sign_eq_one_of_pos two_pos,
    ← Canon.IntegralForm.signature_smul _ two_ne_zero]
  congr 1
  ext a b
  exact (congrArg (2 * ·) (hB a b)).trans
    (DoubledLinkingMatrix.doubledLinkingMatrix_toLinkDiagram P o a.1 b.1).symm

/-- **The surgery formula.** With the writhes as framings, the official value
`η ^ (1 + n) κ ^ (-σ) ⟨ω, …, ω, L'⟩` of a diagram is the proof's value, for all `p` and `A`. -/
theorem pairValue_eq (p : ℕ) (A : ℂˣ) :
    MarkedDiagram.pairValue p A P o (writhes P o) (marks P o S) =
      (P.toLinkDiagram o).pairValue p A S := by
  have hcard : Fintype.card {a // marks P o S a = true} = S.card := by
    rw [← Fintype.card_coe]
    exact Fintype.card_congr ((P.componentEquiv o).subtypeEquiv fun a => by simp)
  rw [MarkedDiagram.pairValue, Canon.LinkDiagram.pairValue, hcard, Export.levelEta,
    Export.levelKappa, WRT.eta_eq_so3Eta, WRT.kappa_eq_bhmvKappa, signature_eq_subSignature,
    bracket_eq_pairBracket, Canon.bracketEval]

end Published3.Links.MarkedDiagrams
