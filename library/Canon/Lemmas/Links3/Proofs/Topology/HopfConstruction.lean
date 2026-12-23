import Canon.Lemmas.TwoBridgeCover.JoinMap
import Canon.Published3.Topology.HopfConstruction

/-!
# The Hopf construction for maps of the torus

The proofs on two-bridge links make a map of the 3-sphere from a map of the torus into the 2-sphere.
It is the official Hopf construction, with the suspension coordinate in the third place.

## Main results

* `Published3.Links.HopfConstruction.join_eq`: the two maps of the 3-sphere agree.
-/

open Metric

namespace Published3.Links.HopfConstruction

/-- A map of the torus into the 2-sphere, with the unit spheres of `ℂ` for the circles. -/
noncomputable def ofTorus (φ : C(Circle × Circle, sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)) :
    C(sphere (0 : ℂ) 1 × sphere (0 : ℂ) 1, sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
  φ.comp ⟨fun p => (⟨p.1, p.1.2⟩, ⟨p.2, p.2.2⟩), by fun_prop⟩

/-- The map before the suspension: the lengths of two complex numbers times the value at their
directions. -/
theorem smul_torusDir (φ : C(Circle × Circle, sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)) (z w : ℂ) :
    (‖z‖ * ‖w‖) • (φ (Knot.TwoBridgeCover.dir z, Knot.TwoBridgeCover.dir w)).1 =
      radialExtension (ofTorus φ) z w := by
  rw [radialExtension]
  split_ifs with h
  · have hd {z : ℂ} (hz : z ≠ 0) (h' : NormedSpace.normalize z ∈ sphere (0 : ℂ) 1) :
        Knot.TwoBridgeCover.dir z = ⟨NormedSpace.normalize z, h'⟩ := by
      refine Circle.ext ((Knot.TwoBridgeCover.coe_dir hz).trans ?_)
      change _ = (‖z‖⁻¹ : ℝ) • z
      rw [Complex.real_smul, Complex.ofReal_inv, div_eq_inv_mul]
    rw [hd h.1, hd h.2]
    rfl
  · rcases not_and_or.1 h with h | h <;> simp [not_not.1 h]

/-- **The Hopf construction.**  The map of the 3-sphere given by a map of the torus into the
2-sphere is the official one; its suspension coordinate stands in the third place. -/
theorem join_eq (φ : C(Circle × Circle, sphere (0 : EuclideanSpace ℝ (Fin 3)) 1))
    (x : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1) (p : sphere (0 : WithLp 2 (ℂ × ℂ)) 1)
    (hp : p.1 = WithLp.toLp 2 (x.1 0, x.1 1)) :
    (Knot.TwoBridgeCover.join φ x).1 =
      !₂[(hopfConstruction (ofTorus φ) p).1.fst 0, (hopfConstruction (ofTorus φ) p).1.fst 1,
        (hopfConstruction (ofTorus φ) p).1.snd, (hopfConstruction (ofTorus φ) p).1.fst 2] := by
  have h : (hopfConstruction (ofTorus φ) p).1 = WithLp.toLp 2
      (Knot.TwoBridgeCover.joinRadius x • (φ (Knot.TwoBridgeCover.torusDir x)).1,
        Knot.TwoBridgeCover.joinHeight x) := by
    change WithLp.toLp 2 (_, _) = _
    rw [hp, WithLp.toLp_fst, WithLp.toLp_snd, ← smul_torusDir, smul_smul, ← mul_assoc]
    rfl
  rw [h]
  rfl

end Published3.Links.HopfConstruction
