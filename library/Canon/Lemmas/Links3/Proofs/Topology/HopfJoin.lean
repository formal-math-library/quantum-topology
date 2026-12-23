import Canon.Lemmas.TwoBridgeCover.JoinMap
import Canon.Published3.Topology.HopfConstruction

/-!
# The Hopf construction on a map of the torus

The proofs on covers of two-bridge plats extend a map of the torus into the 2-sphere to a map of the
3-sphere. It is the official Hopf construction, with the 3-spheres of `ℂ²` and of `ℝ⁴` in place of
those of `ℂ × ℂ` and of `ℝ³ × ℝ`.

## Main definitions

* `Published3.Links.HopfConstruction.source`, `target`: the 3-spheres correspond.

## Main results

* `Published3.Links.HopfConstruction.joinMap_eq`
-/

noncomputable section

open Metric Knot.TwoBridgeCover

namespace Published3.Links.HopfConstruction

/-- The unit sphere of `ℂ²` is that of `ℂ × ℂ`. -/
def source : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1 ≃ₜ sphere (0 : WithLp 2 (ℂ × ℂ)) 1 :=
  Homeomorph.subtype
    { toFun := fun x => WithLp.toLp 2 (x 0, x 1)
      invFun := fun p => !₂[p.fst, p.snd]
      left_inv := fun x => by ext i; fin_cases i <;> rfl
      right_inv := fun p => rfl
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop } fun x => by
    rw [mem_sphere_zero_iff_norm, mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq,
      WithLp.prod_norm_eq_of_L2, Fin.sum_univ_two]
    rfl

/-- The unit sphere of `ℝ³ × ℝ` is that of `ℝ⁴`, where the last coordinate becomes the third. -/
def target : sphere (0 : WithLp 2 (EuclideanSpace ℝ (Fin 3) × ℝ)) 1 ≃ₜ
    sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
  Homeomorph.subtype
    { toFun := fun p => !₂[p.fst 0, p.fst 1, p.snd, p.fst 2]
      invFun := fun x => WithLp.toLp 2 (!₂[x 0, x 1, x 3], x 2)
      left_inv := fun p => by
        refine congrArg (WithLp.toLp 2) (Prod.ext ?_ rfl)
        ext i
        fin_cases i <;> rfl
      right_inv := fun x => by ext i; fin_cases i <;> rfl
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop } fun x => by
    rw [mem_sphere_zero_iff_norm, mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq,
      WithLp.prod_norm_eq_of_L2, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, Fin.sum_univ_four,
      add_right_comm]
    rfl

/-- **The join of a map of the torus** into the 2-sphere is its official Hopf construction. -/
theorem joinMap_eq (φ : C(Circle × Circle, sphere (0 : EuclideanSpace ℝ (Fin 3)) 1))
    (x : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1) :
    joinMap φ x = target (hopfConstruction (E := ℂ) (F := ℂ) φ (source x)) := by
  have key : radialExtension (E := ℂ) (F := ℂ) φ (x.1 0) (x.1 1) =
      (‖x.1 0‖ * ‖x.1 1‖) • (φ (torusDir x)).1 := by
    have hd : ∀ {z : ℂ} (hz : z ≠ 0), (dir z : ℂ) = NormedSpace.normalize z := fun {z} hz => by
      rw [coe_dir hz, NormedSpace.normalize, Complex.real_smul, div_eq_inv_mul, Complex.ofReal_inv]
    by_cases h : x.1 0 ≠ 0 ∧ x.1 1 ≠ 0
    · refine (dif_pos h).trans (congrArg (fun c => (‖x.1 0‖ * ‖x.1 1‖) • (φ c).1) ?_)
      exact Prod.ext (Subtype.ext (hd h.1).symm) (Subtype.ext (hd h.2).symm)
    · refine (dif_neg h).trans (Eq.symm ?_)
      rw [not_and_or, not_not, not_not] at h
      rcases h with h | h <;> simp [h]
  have h : ∀ i, joinRadius x * (φ (torusDir x)).1 i =
      ((2 : ℝ) • radialExtension (E := ℂ) (F := ℂ) φ (x.1 0) (x.1 1)) i := fun i => by
    rw [key, joinRadius, smul_smul, mul_assoc 2]
    rfl
  refine Subtype.ext ?_
  ext i
  fin_cases i
  exacts [h 0, h 1, rfl, h 2]

end Published3.Links.HopfConstruction
