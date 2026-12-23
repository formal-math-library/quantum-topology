/-
The functional that reads a sign on every point of a crossingless matching.
-/
import Canon.Lemmas.Links3.Proofs.TemperleyLieb.Algebra
import Canon.Lemmas.Links3.TemperleyLieb.TensorMap
import Canon.Other.Proofs.Lemmas.KnotPolynomial.CurlCoefficient

/-!
# Signs on the points of a matching

`Canon.BoxSum.signWeight` gives each arc of a matching of points on one line the weight `u` or
`-u⁻¹`, by the signs at its ends.  These weights are the coordinates of the tensor that the matching
creates in the tensor power of a free module with two basis vectors and a nondegenerate form.

## Main definitions

* `Published3.Links.SignWeight.signForm u`: the form on the signs.

## Main results

* `Published3.Links.SignWeight.signWeight_toMatching`: the weight is an entry of the official matrix
  of the matching.
* `Published3.Links.SignWeight.signEval_homEquiv`: the functional `Canon.BoxSum.signEval` is a
  coordinate of the combination of the maps with the official matrices.
-/

noncomputable section

open CategoryTheory TemperleyLiebB Canon.BoxSum

namespace Published3.Links.SignWeight

universe u

variable {R : Type u} [CommRing R] (a : Rˣ) {M : ℕ}

/-- The form on the two signs, `true` for `+`, with the values `-a` at `+ ⊗ -` and `a⁻¹` at
`- ⊗ +`. -/
def signForm : GL Bool R where
  val := Matrix.of fun x y => arcWeight (-(a : R)) (-((a⁻¹ : Rˣ) : R)) x y
  inv := Matrix.of fun x y => arcWeight (a : R) ((a⁻¹ : Rˣ) : R) x y
  val_inv := by
    ext x y
    cases x <;> cases y <;> simp [Matrix.mul_apply, arcWeight]
  inv_val := by
    ext x y
    cases x <;> cases y <;> simp [Matrix.mul_apply, arcWeight]

/-- **Weights of matchings.**  The weight of a matching of `M` points with the signs `v` is the
coordinate at `v` of the tensor that the matching creates. -/
theorem signWeight_toMatching (v : Fin M → Bool) (D : Diagram 0 M) :
    signWeight (a : R) ((a⁻¹ : Rˣ) : R) v (Diagram.toMatching D) =
      TemperleyLieb.tensorMatrix (signForm a) D v Fin.elim0 := by
  rw [TemperleyLieb.tensorMatrix, Fintype.prod_sum_type, Fintype.prod_empty, one_mul, signWeight]
  refine Finset.prod_congr rfl fun p _ => ?_
  rw [← Diagram.toMatching_partner, partner_inr]
  rfl

/-- A circle has the value `-a ^ 2 - a⁻¹ ^ 2` for the form on the signs. -/
theorem loopValue_signForm {d : R} (hd : d + (a : R) ^ 2 + ((a⁻¹ : Rˣ) : R) ^ 2 = 0) :
    TemperleyLieb.loopValue (signForm a) = d := by
  have h : TemperleyLieb.loopValue (signForm a) = -(a : R) * a + (a⁻¹ : Rˣ) * -(a⁻¹ : Rˣ) := by
    rw [TemperleyLieb.loopValue]
    simp [signForm, arcWeight]
  rw [h]
  linear_combination -hd

/-- **The functional on combinations of matchings.**  It is the coordinate at `v` of the image of
the basis vector of the ground ring under the same combination of the maps with the official
matrices. -/
theorem signEval_homEquiv {d : R} (v : Fin M → Bool) (f : TLCat.obj R d 0 ⟶ TLCat.obj R d M) :
    signEval d (a : R) ((a⁻¹ : Rˣ) : R) v (TemperleyLieb.homEquiv d 0 M f) =
      TemperleyLieb.tensorMap (m := 0) (n := M) (signForm a) f (fun _ => 1) v := by
  let L : (Diagram 0 M →₀ R) →ₗ[R] R :=
    signEval d (a : R) ((a⁻¹ : Rˣ) : R) v ∘ₗ (TemperleyLieb.homEquiv d 0 M).toLinearMap
  let L' : (Diagram 0 M →₀ R) →ₗ[R] R :=
    LinearMap.proj v ∘ₗ LinearMap.applyₗ (fun _ => 1) ∘ₗ TemperleyLieb.tensorMap (signForm a)
  suffices h : L = L' from LinearMap.congr_fun h f
  refine Finsupp.lhom_ext' fun D => LinearMap.ext_ring ?_
  refine (congrArg (signEval d _ _ v) (TemperleyLieb.homEquiv_diagram d D)).trans ?_
  rw [signEval_diagram, signWeight_toMatching]
  simp only [L', TemperleyLieb.tensorMap_single, LinearMap.comp_apply, LinearMap.applyₗ_apply_apply,
    Finsupp.lsingle_apply, one_smul, Matrix.toLin'_apply, LinearMap.proj_apply, Matrix.mulVec,
    dotProduct, mul_one, Fintype.sum_unique]
  exact congrArg _ (Subsingleton.elim _ _)

end Published3.Links.SignWeight
