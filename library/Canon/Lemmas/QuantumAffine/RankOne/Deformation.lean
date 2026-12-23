import Canon.Lemmas.QuantumAffine.RankOne.Fibre
import Mathlib.Algebra.CharP.Algebra
import Mathlib.RingTheory.LaurentSeries
import Mathlib.RingTheory.PowerSeries.Inverse

/-!
# Rank-one modules at arbitrary points

For nonzero points `x j` of a field, coinciding ones allowed, the deformation `x j + e j t` with
distinct `e j` is a configuration over the power series ring. Its special fibre is a representation
of the relations of the quantum loop algebra of `sl₂` on a space of dimension `2 ^ n`, with a
highest vector of eigenvalue series `q^n ∏ j, (1 - q⁻² x_j u) / (1 - x_j u)` and with the
`2 ^ n` subsets as spectrum.

## Main statement

* `QuantumAffine.RankOne.exists_rankOneModule`.
-/

open Module

namespace QuantumAffine.RankOne

/-- The relations are preserved by algebra homomorphisms. -/
theorem SlTwoRelations.map {k A B : Type*} [Field k] [Ring A] [Algebra k A] [Ring B] [Algebra k B]
    {q : k} {xp xm h : ℤ → A} {ψp ψm : ℕ → A} (H : SlTwoRelations q xp xm h ψp ψm)
    (φ : A →ₐ[k] B) :
    SlTwoRelations q (fun m => φ (xp m)) (fun m => φ (xm m)) (fun r => φ (h r))
      (fun s => φ (ψp s)) fun s => φ (ψm s) where
  plus_comm s t := (H.plus_comm s t).map φ
  minus_comm s t := (H.minus_comm s t).map φ
  plus_minus_comm s t := (H.plus_minus_comm s t).map φ
  imag_comm r s := (H.imag_comm r s).map φ
  imag_plus_comm r s := (H.imag_plus_comm r s).map φ
  imag_minus_comm r s := (H.imag_minus_comm r s).map φ
  minus_zero_mul_plus_zero := by rw [← map_mul, H.minus_zero_mul_plus_zero, map_one]
  plus_zero_lowering l := by simp only [← map_mul, ← map_smul, H.plus_zero_lowering]
  plus_zero_raising l := by simp only [← map_mul, ← map_smul, H.plus_zero_raising]
  natCast_smul_plus s := by
    simp only [← map_mul, ← map_smul, ← map_sum, H.natCast_smul_plus]
  natCast_smul_minus s := by
    simp only [← map_mul, ← map_smul, ← map_sum, H.natCast_smul_minus]
  imag_lowering r l hr := by
    simp only [← map_mul, ← map_smul, ← map_sub, H.imag_lowering r l hr]
  imag_raising r l hr := by
    simp only [← map_mul, ← map_smul, ← map_sub, H.imag_raising r l hr]
  lowering_exchange a l := by
    simp only [← map_mul, ← map_smul, ← map_sub, H.lowering_exchange a l]
  raising_exchange a l := by
    simp only [← map_mul, ← map_smul, ← map_sub, H.raising_exchange a l]
  commutator a b := by
    rw [← map_mul, ← map_mul, ← map_sub, H.commutator, map_smul, map_sub, apply_ite φ,
      apply_ite φ, map_zero]

/-- The maximal generalised eigenspaces of a conjugate operator. -/
theorem maxGenEigenspace_conjAlgEquiv {k V W : Type*} [Field k] [AddCommGroup V] [Module k V]
    [AddCommGroup W] [Module k W] (e : V ≃ₗ[k] W) (f : End k V) (μ : k) :
    (e.conjAlgEquiv k f).maxGenEigenspace μ =
      (f.maxGenEigenspace μ).comap e.symm.toLinearMap := by
  ext w
  simp only [Submodule.mem_comap, End.mem_maxGenEigenspace]
  refine exists_congr fun n => ?_
  rw [show e.conjAlgEquiv k f - μ • 1 = e.conjAlgEquiv k (f - μ • 1) by simp, ← map_pow]
  simp [LinearEquiv.conjAlgEquiv_apply]

/-- A representation of the relations of the quantum loop algebra of `sl₂` on functions of the
subsets, with highest vector and spectrum those of the points `x`. -/
structure RankOneModule {k ι : Type*} [Field k] [Fintype ι] [DecidableEq ι] (q : k)
    (x : ι → k) where
  /-- The modes of `x⁺`. -/
  raise : ℤ → End k (Finset ι → k)
  /-- The modes of `x⁻`. -/
  lower : ℤ → End k (Finset ι → k)
  /-- The imaginary root vectors. -/
  imag : ℤ → End k (Finset ι → k)
  /-- The modes of `ψ⁺`. -/
  plus : ℕ → End k (Finset ι → k)
  /-- The modes of `ψ⁻`. -/
  minus : ℕ → End k (Finset ι → k)
  /-- The highest vector. -/
  top : Finset ι → k
  /-- The relations hold. -/
  relations : SlTwoRelations q raise lower imag plus minus
  /-- The highest vector is not zero. -/
  top_ne_zero : top ≠ 0
  /-- The raising currents kill the highest vector. -/
  raise_top : ∀ m, raise m top = 0
  /-- The eigenvalues of `ψ⁺` at the highest vector. -/
  plus_top : ∀ N, plus N top = PowerSeries.coeff N (plusSeries x q ∅) • top
  /-- The eigenvalues of `ψ⁻` at the highest vector. -/
  minus_top : ∀ N, minus N top = PowerSeries.coeff N (minusSeries x q ∅) • top
  /-- A product of more lowering operators than there are points is zero. -/
  lower_prod_eq_zero : ∀ L : List ℤ, Fintype.card ι < L.length → (L.map lower).prod = 0
  /-- The multiplicities of the joint generalised eigenvalues. -/
  finrank_eigenspace : ∀ γ : ℕ ⊕ ℕ → k,
    finrank k (⨅ a, End.maxGenEigenspace (Sum.elim plus minus a) (γ a) :
      Submodule k (Finset ι → k)) = Nat.card {S : Finset ι //
        (Sum.elim (fun N => PowerSeries.coeff N (plusSeries x q S))
          fun N => PowerSeries.coeff N (minusSeries x q S)) = γ}

/-- **Rank-one modules exist at all points.** -/
theorem exists_rankOneModule {k ι : Type*} [Field k] [CharZero k] [IsAlgClosed k] [Fintype ι]
    [DecidableEq ι] {q : k} (hq0 : q ≠ 0) (hq : q - q⁻¹ ≠ 0) (x : ι → k) (hx : ∀ j, x j ≠ 0) :
    Nonempty (RankOneModule q x) := by
  classical
  let O := PowerSeries k
  let K := FractionRing (PowerSeries k)
  let _ : Algebra O k := PowerSeries.constantCoeff.toAlgebra
  have : IsScalarTower k O k := IsScalarTower.of_algebraMap_eq fun a =>
    (PowerSeries.constantCoeff_C a).symm
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap k K).injective
  let e : ι → k := fun j => ((Fintype.equivFin ι j : ℕ) : k)
  have hu : ∀ j, IsUnit (PowerSeries.C (x j) + PowerSeries.C (e j) * PowerSeries.X : O) :=
    fun j => PowerSeries.isUnit_iff_constantCoeff.2 (by simpa using (hx j).isUnit)
  have hinj : Function.Injective fun j => algebraMap O K ((hu j).unit : O) := fun i j h => by
    have := congrArg (PowerSeries.coeff 1) (IsFractionRing.injective O K h)
    exact (Fintype.equivFin ι).injective (Fin.ext (by simpa [e] using this))
  let D : Configuration k O K ι :=
    { q := q, q_ne_zero := hq0, point := fun j => (hu j).unit, point_injective := hinj }
  have hpt : D.fibrePoint = x := funext fun j => by
    simp [Configuration.fibrePoint, D, O, RingHom.algebraMap_toAlgebra]
  have := subsetAlgebra_finite (c := D.point)
  have := subsetAlgebra_free (c := D.point)
  let b := LinearEquiv.ofFinrankEq (TensorProduct O k D.Lattice) (Finset ι → k)
    (D.finrank_fibre.trans (by rw [finrank_pi, Fintype.card_finset]))
  let φ : End k (TensorProduct O k D.Lattice) →ₐ[k] End k (Finset ι → k) :=
    (b.conjAlgEquiv k).toAlgHom
  have hφ : ∀ f v, φ f (b v) = b (f v) := fun f v => by simp [φ, LinearEquiv.conjAlgEquiv_apply]
  refine ⟨{
    raise := fun m => φ (D.fibreRaise m), lower := fun m => φ (D.fibreLower m),
    imag := fun r => φ (D.fibreMul (D.imagElt r)), plus := fun s => φ (D.fibreMul (D.plusElt s)),
    minus := fun s => φ (D.fibreMul (D.minusElt s)), top := b D.fibreTop,
    relations := (D.slTwoRelations_fibre hq).map φ,
    top_ne_zero := b.map_eq_zero_iff.not.2 D.fibreTop_ne_zero,
    raise_top := fun m => by rw [hφ, D.fibreRaise_fibreTop, map_zero],
    plus_top := fun N => by
      rw [hφ, D.fibreMul_fibreTop, D.algebraMap_plusElt hq, map_smul, hpt],
    minus_top := fun N => by
      rw [hφ, D.fibreMul_fibreTop, D.algebraMap_minusElt hq, map_smul, hpt],
    lower_prod_eq_zero := fun L hL => ?_, finrank_eigenspace := fun γ => ?_ }⟩
  · rw [show L.map (fun m => φ (D.fibreLower m)) = (L.map D.fibreLower).map φ by
      rw [List.map_map]; rfl, ← map_list_prod, D.list_prod_fibreLower_eq_zero hL, map_zero]
  · have hop : ∀ a, Sum.elim (fun s => φ (D.fibreMul (D.plusElt s)))
        (fun s => φ (D.fibreMul (D.minusElt s))) a =
          b.conjAlgEquiv k (D.fibreMul (Sum.elim D.plusElt D.minusElt a)) := fun a => by
      rcases a with s | s <;> rfl
    rw [iInf_congr fun a => (congrArg (fun f => End.maxGenEigenspace f (γ a)) (hop a)).trans
      (maxGenEigenspace_conjAlgEquiv b _ _), ← Submodule.comap_iInf]
    rw [Submodule.comap_equiv_eq_map_symm, LinearEquiv.symm_symm, LinearEquiv.finrank_map_eq,
      D.finrank_iInf_maxGenEigenspace_fibreCartan hq γ, Nat.card_eq_fintype_card,
      Fintype.card_subtype]
    refine congrArg Finset.card (Finset.filter_congr fun S _ => iff_of_eq ?_)
    rw [Configuration.fibreEigen, hpt]

end QuantumAffine.RankOne
