import Canon.Other.Proofs.Knot.Genus
import Canon.Other.Proofs.Lemmas.Knot.GenusRank.Carrier
import Canon.Other.Proofs.Lemmas.Knot.GenusRank.EvenRank
import Canon.Other.Proofs.KnotPolynomial.SeifertMatrix
import Canon.Other.Proofs.Lemmas.Knot.Seifert.MatrixExists
import Canon.Other.Proofs.Lemmas.KnotPolynomial.SeifertMatrix.Determinant

/-!
# The genus of a Seifert surface from a Seifert matrix

A Seifert surface of a knot with a Seifert matrix whose skew part is unimodular has a genus, half
the size of the matrix. Every Seifert surface has a Seifert matrix, and for a knot its skew part
is unimodular, so every Seifert surface of a knot has a genus.
-/

noncomputable section

open Matrix

namespace Canon.SeifertSurface

/-- A Seifert surface of a knot with a Seifert matrix of unimodular skew part has a genus. -/
theorem exists_hasGenus_of_isSeifertMatrix {K : Knot} (F : SeifertSurface K.1) {n : ℕ}
    {S : Matrix (Fin n) (Fin n) ℤ} (hS : F.IsSeifertMatrix S) (hu : IsUnit (S - Sᵀ).det) :
    ∃ g, F.HasGenus g := by
  obtain ⟨x, γ, hc, hp, hm, h0, hb, -⟩ := hS
  obtain ⟨g, hg⟩ : Even n := Nat.not_odd_iff_even.1 fun hn => hu.ne_zero
    (GenusRank.det_eq_zero_of_odd hn (by rw [transpose_sub, transpose_transpose, neg_sub]))
  let comb : (Fin n → ℤ) →+ AbelianizedFundamentalGroup F.carrier x :=
    { toFun := fun c => ∑ i, c i • F.loopClass (γ i) (hc i).continuous (hp i) (hm i) (h0 i)
      map_zero' := by simp
      map_add' := fun c d => by simp [add_smul, Finset.sum_add_distrib] }
  refine ⟨g, fun y => ?_⟩
  have e₀ : AbelianizedFundamentalGroup F.carrier y ≃+ (Fin n → ℤ) :=
    (MulEquiv.toAdditive (FundamentalGroup.fundamentalGroupMulEquivOfPathConnected y x
      ).abelianizationCongr).trans (AddEquiv.ofBijective comb hb).symm
  have hn : n = 2 * g + (K.1.numComponents - 1) := by
    rw [show K.1.numComponents = 1 from K.2]; omega
  exact ⟨e₀.trans (LinearEquiv.funCongrLeft ℤ ℤ (finCongr hn.symm)).toAddEquiv⟩

/-- Every Seifert surface of a knot has a genus. -/
theorem exists_hasGenus {K : Knot} (F : SeifertSurface K.1) : ∃ g, F.HasGenus g :=
  have ⟨_, _, hS⟩ := F.exists_isSeifertMatrix
  F.exists_hasGenus_of_isSeifertMatrix hS (F.isUnit_det_sub_transpose_of_isSeifertMatrix hS)

end Canon.SeifertSurface
