import Canon.Other.Proofs.Category.GradedProjective.Rank
import Canon.Other.Proofs.DiagramAlgebra.KLR.GrothendieckGroup
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.KLR.Spanning

/-!
# The bilinear form on the Grothendieck group of KLR algebras

Over a field the homogeneous parts of `R(ν)` are finite dimensional and vanish in sufficiently
negative degrees, so that `([P], [Q]) = gdim (P^ψ ⊗_{R(ν)} Q)` is a Laurent series. As
`P^ψ ⊗_{R(ν)} Q = HOM(P̄, Q)`, it is computed by maps out of the dual of `P`.
-/

noncomputable section

namespace Canon.KLR

universe u v

variable {I : Type u} {D : CartanDatum I} {k : Type v} [Field k] (P : KLRParameters D k)
  {ν : I →₀ ℕ}

lemma degreePiece_fg (n : ℤ) : (degreePiece P ν n).FG :=
  (exists_finitely_generated_degreePiece P ν).1 n

lemma degreePiece_bddBelow : ∃ b, ∀ n < b, degreePiece P ν n = ⊥ :=
  (exists_finitely_generated_degreePiece P ν).2

open scoped Classical in
/-- The bilinear pairing of `K₀(R)`: `([P], [Q]) = gdim (P^ψ ⊗_{R(ν)} Q)` for modules of one
weight `ν`, computed as the graded dimension of `HOM(P̄, Q)`, and `0` for different weights.



-/
def form : K0 P →+ K0 P →+ LaurentSeries ℤ :=
  DirectSum.toAddMonoid fun ν =>
    (((GradedProjective.K0.homRankHom (degreePiece_fg P (ν := ν)) (degreePiece_bddBelow P)).comp
      (GradedProjective.K0.dual (reflection P ν) (reflection_mem_degreePiece P))).flip.comp
      (DirectSum.component (LaurentPolynomial ℤ) _ _ ν).toAddMonoidHom).flip

open scoped Classical in
lemma form_of (M N : Proj P ν) :
    form P (K0.of P M) (K0.of P N) =
      GradedProjective.homRank (degreePiece_bddBelow P)
        (GradedProjective.dualObj (reflection P ν) (reflection_mem_degreePiece P) M) N := by
  simp [form, K0.of, DirectSum.lof_eq_of, ← DirectSum.apply_eq_component]

open scoped Classical in
lemma form_of_ne {ν' : I →₀ ℕ} (h : ν ≠ ν') (M : Proj P ν) (N : Proj P ν') :
    form P (K0.of P M) (K0.of P N) = 0 := by
  simp [form, K0.of, DirectSum.lof_eq_of, ← DirectSum.apply_eq_component,
    DirectSum.of_eq_of_ne _ _ _ h]

end Canon.KLR
