import Canon.Lemmas.OblomkovRozansky.TripleCohomologyFinite.ChartSections
import Canon.OblomkovRozansky.BorelProduct

/-!
# The normaliser of a chart of the free flag Hilbert scheme

The element `chartBorel j p` of `B` moves a point `p` of the chart `j` into a slice.  Its inverse is
equivariant in `p`: a map from the chart to `B` that carries the action of `B` to the left
translations (`chartBorel_smul`).  It is regular (`comp_chartBorel_inv_mem`): so the chart is a
trivial torsor under `B`.
-/

noncomputable section

open FurtherTheory Matrix MatrixFactorization

namespace OblomkovRozansky

open FreeTriple

variable {n : ℕ} {j : ChartIndex n}

/-- The normaliser of a translate by an element of `B`. -/
theorem chartBorel_smul (b : borelSubgroup n) {p q : ChartPoint j}
    (h : q.1 = borelElement b • p.1) : chartBorel j q = chartBorel j p * b⁻¹ := by
  have hp := isUnit_cornerMinors_chartPoint j p
  refine Subtype.ext (Units.ext (eq_upperNormaliser (isUnit_cornerMinors_chartPoint j q)
    (chartBorel j p * b⁻¹).2 ((Matrix.isUnit_iff_isUnit_det _).1
      (chartBorel j p * b⁻¹ : borelSubgroup n).1.isUnit) ?_).symm)
  rw [h, pair_borelElement_smul, v_borelElement_smul, wordMatrix_conj, ← Matrix.mul_assoc,
    ← Units.val_mul, ← Subgroup.coe_mul, inv_mul_cancel_right]
  exact isLowerUnitriangular_upperNormaliser_mul hp

/-- A regular function on `B` at the inverse of the normaliser is a regular function of the point:
it lies in every algebra that contains the functions of the triple and the inverse of the chart
minor. -/
theorem comp_chartBorel_inv_mem {U : Type*} (π : U → ChartPoint j) (R : Subalgebra ℂ (U → ℂ))
    (hR : ∀ g : functions n, (fun u => evalAt (π u).1 g) ∈ R)
    (hj : (fun u => (evalAt (π u).1 (chartFunction j))⁻¹) ∈ R) {f : borelSubgroup n → ℂ}
    (hf : f ∈ borelRing n) : (fun u => f (chartBorel j (π u))⁻¹) ∈ R := by
  let ev : U → R →+* ℂ := fun u => (Pi.evalRingHom (fun _ : U => ℂ) u).comp R.val.toRingHom
  let Z : Fin 2 → Matrix (Fin n) (Fin n) R := fun a =>
    Matrix.of fun r s => ⟨fun u => evalAt (π u).1 (entry a r s), hR _⟩
  let v : Fin n → R := fun r => ⟨fun u => evalAt (π u).1 (vecEntry r), hR _⟩
  let M := wordMatrix Z v (ofLex j.1)
  have hM : ∀ u, M.map (ev u) = wordMatrix (π u).1.pair (π u).1.v (ofLex j.1) := fun u =>
    (wordMatrix_map (ev u) (Z := Z) (v := v) _).symm
  have hunit : IsUnit (cornerMinors M) := by
    refine IsUnit.of_mul_eq_one ⟨_, hj⟩ (Subtype.ext (funext fun u => ?_))
    show ev u (cornerMinors M) * (evalAt (π u).1 (chartFunction j))⁻¹ = 1
    rw [← cornerMinors_map, hM, ← evalAt_chartMinor]
    exact mul_inv_cancel₀ (π u).2
  have hN : ∀ u, (upperNormaliser M).map (ev u) = (chartBorel j (π u)).1.val := fun u => by
    rw [← upperNormaliser_map (ev u) hunit, hM]
    rfl
  have hNi : ∀ u, (upperNormaliser M)⁻¹.map (ev u) = (chartBorel j (π u))⁻¹.1.val := fun u => by
    refine (inv_eq_right_inv ?_).symm.trans (Matrix.coe_units_inv (chartBorel j (π u)).1).symm
    rw [← hN u, ← Matrix.map_mul, mul_nonsing_inv _ (isUnit_det_upperNormaliser hunit),
      Matrix.map_one _ (map_zero _) (map_one _)]
  induction hf using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with ⟨⟨r, s⟩, rfl⟩ | ⟨r, rfl⟩
    · convert ((upperNormaliser M)⁻¹ r s).2 using 1
      exact funext fun u => (congrFun₂ (hNi u) r s).symm
    · convert (upperNormaliser M r r).2 using 1
      funext u
      exact (inv_eq_of_mul_eq_one_left (borel_diag_mul_inv (chartBorel j (π u)) r)).trans
        (congrFun₂ (hN u) r r).symm
  | algebraMap c => exact R.algebraMap_mem c
  | add x y _ _ hx hy => exact R.add_mem hx hy
  | mul x y _ _ hx hy => exact R.mul_mem hx hy

end OblomkovRozansky
