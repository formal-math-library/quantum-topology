import Canon.Other.Proofs.KnotPolynomial.SeifertMatrix
import Canon.Other.Proofs.Lemmas.Knot.SeifertCollar.Cut
import Canon.Other.Proofs.Lemmas.Knot.SeifertDuality.Sides
import Canon.Other.Proofs.Lemmas.Knot.Seifert.Unimodular
import Canon.Other.Proofs.Lemmas.KnotPolynomial.SeifertMatrix.Normalized

/-!
# The determinant of a Seifert matrix

The skew part of a Seifert matrix of a knot is unimodular, and the determinant of the matrix in
the half power of the variable is the normalised Alexander polynomial of the knot.
-/

noncomputable section

open Matrix LaurentPolynomial Filter Topology
open scoped LaurentPolynomial

namespace Canon

namespace SeifertSurface

/-- The skew part of a Seifert matrix of a knot is unimodular, and the normalised Alexander
polynomial of the knot, written in `T = t^(1/2)`, is the determinant of the matrix. -/
theorem isUnit_det_and_mapDomain_normalized_eq_det {K : Knot} (F : SeifertSurface K.1) {n : ℕ}
    {S : Matrix (Fin n) (Fin n) ℤ} (hS : F.IsSeifertMatrix S) :
    IsUnit (S - Sᵀ).det ∧ ∀ {Δ : ℤ[T;T⁻¹]}, IsNormalizedAlexanderPolynomial K Δ →
      AddMonoidAlgebra.mapDomain (fun k : ℤ => 2 * k) Δ =
        ((T 1 : ℤ[T;T⁻¹]) • S.map ⇑(C : ℤ →+* ℤ[T;T⁻¹]) -
          (T (-1) : ℤ[T;T⁻¹]) • Sᵀ.map ⇑(C : ℤ →+* ℤ[T;T⁻¹])).det := by
  obtain ⟨x, γ, hc, hp, hm, h0, hb, hlk⟩ := hS
  let comb : (Fin n → ℤ) →+ AbelianizedFundamentalGroup F.carrier x :=
    { toFun := fun c => ∑ i, c i • F.loopClass (γ i) (hc i).continuous (hp i) (hm i) (h0 i)
      map_zero' := by simp
      map_add' := fun c d => by simp [add_smul, Finset.sum_add_distrib] }
  obtain ⟨s, ⟨hpos, hneg, hL⟩, hAB, hfit⟩ :=
    ((F.eventually_linkingVector_sideClass hc hp hm hlk h0).and
      (F.eventually_surjective_sideClass_sub.and
        F.eventually_exists_fittingIdeal_eq_span_det)).exists
  have := F.pathConnectedSpace_compl
  obtain ⟨y⟩ : Nonempty ↥F.carrierᶜ := PathConnectedSpace.nonempty
  obtain ⟨hu, hbij⟩ := isUnit_det_sub_transpose_of_surjective (comb := comb) hb
    (F.sideClass s hpos x y) (F.sideClass (-s) hneg x y) (hAB hpos hneg x y)
    (F.linkingVector hc hp hm y) (F.surjective_linkingVector hc hp hm h0 hb y)
    (fun c => (hL y c).1) fun c => (hL y c).2
  refine ⟨hu, fun {Δ} hΔ => ?_⟩
  obtain ⟨z, t, ht, hspan⟩ := hfit hpos hneg x y (AddEquiv.ofBijective comb hb)
    (AddEquiv.ofBijective (F.linkingVector hc hp hm y) hbij).symm
  refine mapDomain_normalized_eq_det_of_fittingIdeal K hu ht ?_ hΔ
  rw [hspan, ← span_det_sheetMatrix_eq S]
  congr 3
  refine Matrix.ext fun i j => ?_
  simp only [of_apply, AddEquiv.symm_symm, AddEquiv.ofBijective_apply, comb, AddMonoidHom.coe_mk,
    ZeroHom.coe_mk, (hL y (Pi.single i 1)).1, (hL y (Pi.single i 1)).2, mulVec_single,
    Pi.smul_apply, MulOpposite.op_one, one_smul, transpose_apply, Matrix.col_apply]

/-- The skew part `S - Sᵀ` of a Seifert matrix of a knot is unimodular. -/
theorem isUnit_det_sub_transpose_of_isSeifertMatrix {K : Knot} (F : SeifertSurface K.1) {n : ℕ}
    {S : Matrix (Fin n) (Fin n) ℤ} (hS : F.IsSeifertMatrix S) : IsUnit (S - Sᵀ).det :=
  (F.isUnit_det_and_mapDomain_normalized_eq_det hS).1

end SeifertSurface

end Canon
