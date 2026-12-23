import Canon.Lemmas.BandInsulator.BandSystem

/-!
# Lattice functions without translations

In dimension zero a lattice function is one vector, and a constant symbol acts on it as its matrix.

## Main definitions

* `Supplements.latticeEquiv`: a lattice function as a vector.
* `Supplements.bandEquiv`: the same for the system of a band that is the whole bundle.

## Main results

* `Supplements.bandEquiv_hamiltonianOf`: the Hamiltonian of a constant field is its matrix.
-/

noncomputable section

open KTheory AltlandZirnbauer
open scoped Matrix

namespace Supplements

variable {σ : LatticeSymmetry 0} {m : ℕ}

variable (σ) in
/-- In dimension zero there are no translations but the unit. -/
theorem subsingleton_translations : Subsingleton σ.translations :=
  σ.basis.symm.injective.subsingleton

open Classical in
variable (σ m) in
/-- Without translations a lattice function is its value at the unit. -/
def latticeEquiv : σ.LatticeSpace m ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin m) :=
  .ofSurjective
    { toFun f := (f : σ.translations → EuclideanSpace ℂ (Fin m)) 1
      map_add' _ _ := rfl
      map_smul' _ _ := rfl
      norm_map' f := by
        rw [lp.norm_eq_tsum_rpow (by norm_num), tsum_eq_single 1 fun l hl =>
          (hl ((subsingleton_translations σ).elim l 1)).elim, one_div]
        exact (Real.rpow_rpow_inv (norm_nonneg _) (by norm_num)).symm }
    fun v => ⟨σ.point 1 v, Pi.single_eq_same (M := fun _ => EuclideanSpace ℂ (Fin m)) _ _⟩

/-- The components of the vector of a lattice function. -/
theorem latticeEquiv_apply (f : σ.LatticeSpace m) (i : Fin m) :
    latticeEquiv σ m f i = (σ.component i f : σ.translations → ℂ) 1 := rfl

/-- A constant symbol acts by its matrix. -/
theorem latticeEquiv_mulOp {K : C(σ.Torus, Matrix (Fin m) (Fin m) ℂ)} {A : Matrix (Fin m) (Fin m) ℂ}
    (h : ∀ χ, K χ = A) (f : σ.LatticeSpace m) :
    latticeEquiv σ m (σ.mulOp K f) = .toLp 2 (A *ᵥ (latticeEquiv σ m f).ofLp) := by
  have he (i j) : σ.entry K i j = algebraMap ℂ _ (A i j) :=
    ContinuousMap.ext fun χ => congrFun₂ (h χ) i j
  ext i
  rw [latticeEquiv_apply, σ.component_mulOp, lp.coeFn_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [he, AlgHomClass.commutes]
  rfl

variable {B : BandFrame σ.twist (Fin m)} (hB : ∀ χ, B.P χ = 1)

/-- The space of the system of a band that is the whole bundle. -/
def bandEquiv : B.latticeSystem.space ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin m) :=
  (LinearIsometryEquiv.ofTop _ B.latticeSubspace (Submodule.eq_top_iff'.2 fun f =>
    DFunLike.congr_fun (σ.mulOp_one B.bandSymbol hB) f)).trans (latticeEquiv σ m)

/-- The Hamiltonian of a constant field acts by its matrix. -/
theorem bandEquiv_hamiltonianOf {h : σ.twist.space → Matrix (Fin m) (Fin m) ℂ} (hh : B.IsGapped h)
    {A : Matrix (Fin m) (Fin m) ℂ} (hA : ∀ χ, h χ = A) (v : B.latticeSystem.space) :
    bandEquiv hB ((B.hamiltonianOf hh).op v) = .toLp 2 (A *ᵥ (bandEquiv hB v).ofLp) :=
  latticeEquiv_mulOp (K := hh.symbol) hA _

end Supplements

end
