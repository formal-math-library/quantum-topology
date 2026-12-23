import Canon.LanglandsStatement.Satake.LatticeAmbient
import Canon.Lemmas.AffineGroup.MatrixEmbedding
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.DiscJet

/-!
# The action of jets on windows of lattices

A change `T ↦ T u` of the coordinate and an arc `a` act on the vectors `∑ f_b e_b` of Laurent
series by `f_b ↦ f_b(T u)` and then `a`.  On the vectors without terms below degree `-N`, modulo
those without terms below degree `N`, the action is that of a matrix in the jet of order `2 * N`.

## Main definitions

* `LanglandsStatement.MatrixRealisation.discJetMatrix ρ N j g`: the matrix of a jet.

## Main results

* `LanglandsStatement.MatrixRealisation.discJetMatrix_mul`: a product acts as the second factor
  followed by the first.
-/

noncomputable section

universe u

open SatakeTheory.OneLabel

namespace SatakeTheory.OneLabel.TruncatedDisc

variable {R : Type u} [CommRing R] {m : ℕ}

theorem coeff_coord_pow {n : ℕ} (hn : n < m) (s : ℕ) :
    coeff n (coord R m ^ s) = if n = s then 1 else 0 := by
  change coeff n (AdjoinRoot.mk (Polynomial.X ^ m : Polynomial R) Polynomial.X ^ s) = _
  rw [← map_pow, coeff_mk hn, Polynomial.coeff_X_pow]

/-- A rescaling in coefficients. -/
theorem rescale_eq_sum (u a : TruncatedDisc R m) :
    rescale u a = ∑ n : Fin m, coeff n.1 a • (coord R m * u) ^ n.1 := by
  have h : a = ∑ n : Fin m, coeff n.1 a • coord R m ^ n.1 := ext_coeff fun n hn => by
    rw [map_sum, Finset.sum_eq_single ⟨n, hn⟩ (fun s _ hs => by
      rw [map_smul, coeff_coord_pow hn, if_neg fun h => hs (Fin.ext h.symm), smul_zero])
      (fun h => (h (Finset.mem_univ _)).elim), map_smul, coeff_coord_pow hn, if_pos rfl,
      smul_eq_mul, mul_one]
  conv_lhs => rw [h]
  simp only [map_sum, map_smul, map_pow, rescale_coord]

end SatakeTheory.OneLabel.TruncatedDisc

namespace LanglandsStatement.MatrixRealisation

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] (ρ : MatrixRealisation k H)
  (N : ℕ) (j : Fin ρ.count) {R S : Type u} [CommRing R] [Algebra k R] [CommRing S] [Algebra k S]
  (g h : DiscJet k H R (2 * N))

/-- The image of `T ^ (s - N) e_b` in the place `a`, times `T ^ N`. -/
def discJetEntry (s : ℕ) (a b : Fin (ρ.size j)) : TruncatedDisc R (2 * N) :=
  (TruncatedDisc.coord R _ * g.factor.val) ^ s * (g.factor ^ (-(N : ℤ))).val *
    g.arc.val.ofConv (ρ.coeff j a b)

/-- The matrix of a jet on the slots. -/
def discJetMatrix : Matrix (ρ.Slots j N) (ρ.Slots j N) R :=
  Matrix.of fun p q => TruncatedDisc.coeff q.down.2
    (ρ.discJetEntry N j g p.down.2 q.down.1 p.down.1)

theorem discJetMatrix_map (φ : R →ₐ[k] S) :
    ρ.discJetMatrix N j (DiscJet.map φ g) = (ρ.discJetMatrix N j g).map φ := by
  have h (s a b) : ρ.discJetEntry N j (DiscJet.map φ g) s a b =
      TruncatedDisc.map φ (ρ.discJetEntry N j g s a b) := by
    have hz := map_zpow (Units.map (TruncatedDisc.map (m := 2 * N) φ).toMonoidHom) g.factor
      (-(N : ℤ))
    rw [discJetEntry, discJetEntry, map_mul, map_mul, map_pow, map_mul, TruncatedDisc.map_coord]
    exact congrArg (_ * Units.val · * _) hz.symm
  ext p q
  exact (congrArg _ (h _ _ _)).trans (TruncatedDisc.coeff_map φ q.down.2.2 _)

theorem discJetMatrix_one : ρ.discJetMatrix N j (1 : DiscJet k H R (2 * N)) = 1 := by
  ext ⟨b, s⟩ ⟨a, t⟩
  have h : ρ.discJetEntry N j (1 : DiscJet k H R (2 * N)) s a b =
      if a = b then TruncatedDisc.coord R _ ^ s.1 else 0 := by
    have h1 := congr($(HopfAlgebra.map_comatrix_convOne (ρ.isComatrix j)
      (R := TruncatedDisc R (2 * N))) a b)
    rw [Matrix.one_apply] at h1
    refine (congrArg (_ * ·) h1).trans ?_
    change (TruncatedDisc.coord R _ * 1) ^ s.1 * (1 ^ (-(N : ℤ)) : (TruncatedDisc R _)ˣ).val * _ = _
    rw [one_zpow, Units.val_one, mul_one, mul_one, mul_ite, mul_one, mul_zero]
  change TruncatedDisc.coeff t.1 (ρ.discJetEntry N j _ s a b) = _
  rw [h, Matrix.one_apply, apply_ite (TruncatedDisc.coeff t.1), map_zero,
    TruncatedDisc.coeff_coord_pow t.2, ← ite_and]
  refine if_congr ?_ rfl rfl
  simp [Fin.ext_iff, eq_comm]

theorem discJetEntry_mul (s : ℕ) (a b : Fin (ρ.size j)) :
    ρ.discJetEntry N j (g * h) s a b = ∑ c, ∑ t : Fin (2 * N),
      TruncatedDisc.coeff t.1 (ρ.discJetEntry N j h s c b) • ρ.discJetEntry N j g t a c := by
  have hsum (c) : ∑ t : Fin (2 * N), TruncatedDisc.coeff t.1 (ρ.discJetEntry N j h s c b) •
      ρ.discJetEntry N j g t a c = g.change (ρ.discJetEntry N j h s c b) *
        ((g.factor ^ (-(N : ℤ))).val * g.arc.val.ofConv (ρ.coeff j a c)) := by
    rw [show g.change (ρ.discJetEntry N j h s c b) = _ from TruncatedDisc.rescale_eq_sum _ _,
      Finset.sum_mul]
    exact Finset.sum_congr rfl fun t _ => (congrArg _ (mul_assoc _ _ _)).trans
      (smul_mul_assoc _ _ _).symm
  have harc := congr($(HopfAlgebra.map_comatrix_convMul (ρ.isComatrix j) g.arc.val
    (HopfAlgebra.pointsMap k H g.change h.arc).val) a b)
  rw [Matrix.mul_apply] at harc
  have hpow : ((g * h).factor ^ (-(N : ℤ))).val =
      (g.factor ^ (-(N : ℤ))).val * g.change (h.factor ^ (-(N : ℤ))).val := by
    rw [DiscJet.factor_mul, mul_zpow, ← map_zpow]
    rfl
  have hcoord : TruncatedDisc.coord R _ * (g * h).factor.val =
      g.change (TruncatedDisc.coord R _ * h.factor.val) := by
    rw [map_mul, show g.change (TruncatedDisc.coord R _) = _ from TruncatedDisc.rescale_coord _,
      mul_assoc]
    rfl
  rw [Finset.sum_congr rfl fun c _ => hsum c, discJetEntry, hpow, hcoord]
  refine (congrArg (_ * ·) harc).trans ((Finset.mul_sum _ _ _).trans
    (Finset.sum_congr rfl fun c _ => ?_))
  change _ * (g.arc.val.ofConv (ρ.coeff j a c) * g.change (h.arc.val.ofConv (ρ.coeff j c b))) = _
  simp only [discJetEntry, map_mul, map_pow]
  ring

theorem discJetMatrix_mul :
    ρ.discJetMatrix N j (g * h) = ρ.discJetMatrix N j h * ρ.discJetMatrix N j g := by
  ext ⟨b, s⟩ ⟨a, t⟩
  change TruncatedDisc.coeff t.1 (ρ.discJetEntry N j _ s a b) = _
  rw [discJetEntry_mul, Matrix.mul_apply, ← Equiv.ulift.symm.sum_comp, Fintype.sum_prod_type]
  simp only [map_sum, map_smul, smul_eq_mul]
  rfl

/-- The matrices of jets are invertible. -/
theorem discJetMatrix_mul_inv : ρ.discJetMatrix N j g * ρ.discJetMatrix N j g⁻¹ = 1 := by
  rw [← discJetMatrix_mul, inv_mul_cancel, discJetMatrix_one]

end LanglandsStatement.MatrixRealisation

end
