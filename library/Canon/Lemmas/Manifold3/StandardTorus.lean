/-
The standard torus of the open solid torus `ℂ × Circle`.
-/
import Canon.Manifold3.Incompressible
import Canon.Lemmas.Manifold3.Compressible
import Canon.Lemmas.Manifold3.LoopContractible
import Canon.Lemmas.Surface.Circle
import Canon.Lemmas.Topology.DiscCone
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# The standard torus of the open solid torus

The open solid torus is `ℂ × Circle` (the complement of the unknot in the 3-sphere), and its
standard torus is `{(z, w) | ‖z‖ = 1}`, the boundary of the solid torus of radius one.

* `Manifold3.StandardTorus.polar`: polar coordinates `(u, t) ↦ exp t * u`, a homeomorphism of
  `Circle × ℝ` onto the punctured plane.
* `Manifold3.StandardTorus.exists_collar`: the standard torus is the middle level of a product
  neighbourhood, the image of `((u, w), t) ↦ (exp t * u, w)`.
* `Manifold3.StandardTorus.not_isLoopContractible`: the standard torus is compressible; the disc
  `z ↦ (z, 1)` compresses it, since its boundary circle winds once around the first factor.
-/

open Topology

namespace Manifold3

namespace StandardTorus

/-- Polar coordinates: `(u, t) ↦ exp t * u` is a homeomorphism of `Circle × ℝ` onto the
punctured plane, with inverse `z ↦ (z / ‖z‖, log ‖z‖)`. -/
noncomputable def polar : Circle × ℝ ≃ₜ {z : ℂ // z ≠ 0} where
  toFun p := ⟨(Real.exp p.2 : ℂ) * (p.1 : ℂ), mul_ne_zero
    (by exact_mod_cast (Real.exp_pos p.2).ne') p.1.coe_ne_zero⟩
  invFun z := (Circle.ofNonzero z, Real.log ‖(z : ℂ)‖)
  left_inv p := by
    have hn : ‖(Real.exp p.2 : ℂ) * (p.1 : ℂ)‖ = Real.exp p.2 := by
      rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (Real.exp_pos p.2)]
    refine Prod.ext (Circle.ext ?_) ?_
    · change (Real.exp p.2 : ℂ) * (p.1 : ℂ) / (‖(Real.exp p.2 : ℂ) * (p.1 : ℂ)‖ : ℂ) = p.1
      rw [hn]
      have h0 : (Real.exp p.2 : ℂ) ≠ 0 := by exact_mod_cast (Real.exp_pos p.2).ne'
      field_simp
    · change Real.log ‖(Real.exp p.2 : ℂ) * (p.1 : ℂ)‖ = p.2
      rw [hn, Real.log_exp]
  right_inv z := by
    have hz : ‖(z : ℂ)‖ ≠ 0 := norm_ne_zero_iff.2 z.2
    have hz' : (‖(z : ℂ)‖ : ℂ) ≠ 0 := by exact_mod_cast hz
    refine Subtype.ext ?_
    change (Real.exp (Real.log ‖(z : ℂ)‖) : ℂ) * ((z : ℂ) / (‖(z : ℂ)‖ : ℂ)) = z
    rw [Real.exp_log (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hz))]
    field_simp
  continuous_toFun := Continuous.subtype_mk (by fun_prop) _
  continuous_invFun := by
    refine Continuous.prodMk Circle.ofNonzero.continuous ?_
    exact Continuous.log (by fun_prop) fun z => norm_ne_zero_iff.2 z.2

/-- The value of `polar` as a complex number. -/
theorem coe_polar (p : Circle × ℝ) : (polar p : ℂ) = (Real.exp p.2 : ℂ) * (p.1 : ℂ) := rfl

/-- The map `(u, t) ↦ exp t * u` is an open embedding of `Circle × ℝ` into the plane. -/
theorem isOpenEmbedding_coe_polar :
    IsOpenEmbedding fun p : Circle × ℝ => (Real.exp p.2 : ℂ) * (p.1 : ℂ) :=
  (isOpen_ne.isOpenEmbedding_subtypeVal).comp polar.isOpenEmbedding

/-- The standard torus `{(z, w) | ‖z‖ = 1}` of `ℂ × Circle` is the middle level of a product
neighbourhood: the map `((u, w), t) ↦ (exp t * u, w)` is an open embedding. -/
theorem exists_collar :
    ∃ c : (Circle × Circle) × ℝ → ℂ × Circle, IsOpenEmbedding c ∧
      c '' {p | p.2 = 0} = {p : ℂ × Circle | ‖p.1‖ = 1} := by
  let σ : (Circle × Circle) × ℝ ≃ₜ (Circle × ℝ) × Circle :=
    { toFun := fun q => ((q.1.1, q.2), q.1.2)
      invFun := fun q => ((q.1.1, q.2), q.1.2)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  refine ⟨Prod.map (fun p : Circle × ℝ => (Real.exp p.2 : ℂ) * (p.1 : ℂ)) id ∘ σ,
    (isOpenEmbedding_coe_polar.prodMap IsOpenEmbedding.id).comp σ.isOpenEmbedding, ?_⟩
  ext p
  constructor
  · rintro ⟨q, hq, rfl⟩
    have hq' : q.2 = 0 := hq
    change ‖(Real.exp q.2 : ℂ) * (q.1.1 : ℂ)‖ = 1
    rw [hq', Real.exp_zero, Complex.ofReal_one, one_mul, Circle.norm_coe]
  · intro hp
    have hp' : ‖p.1‖ = 1 := hp
    refine ⟨((Circle.ofNormOne p.1 hp', p.2), 0), rfl, Prod.ext ?_ rfl⟩
    change (Real.exp 0 : ℂ) * (Circle.ofNormOne p.1 hp' : ℂ) = p.1
    rw [Real.exp_zero, Complex.ofReal_one, one_mul, Circle.coe_ofNormOne]

/-- The disc `z ↦ (z, 1)` of `ℂ × Circle`, spanning the standard torus. -/
noncomputable def disc : C(Metric.closedBall (0 : ℂ) 1, ℂ × Circle) where
  toFun z := ((z : ℂ), 1)
  continuous_toFun := by fun_prop

/-- The disc `z ↦ (z, 1)` is embedded. -/
theorem isEmbedding_disc : IsEmbedding disc :=
  (disc.continuous.isClosedEmbedding fun _ _ h =>
    Subtype.ext (congrArg Prod.fst h)).isEmbedding

/-- The disc `z ↦ (z, 1)` meets the standard torus exactly along its boundary circle. -/
theorem disc_preimage :
    disc ⁻¹' {p : ℂ × Circle | ‖p.1‖ = 1} =
      {z : Metric.closedBall (0 : ℂ) 1 | ‖(z : ℂ)‖ = 1} := rfl

/-- The standard torus of `ℂ × Circle` is compressible: the boundary of the disc `z ↦ (z, 1)`
winds once around the first factor, so it bounds no disc in the torus. -/
theorem not_isLoopContractible : ¬ IsLoopContractible {p : ℂ × Circle | ‖p.1‖ = 1} := by
  intro h
  obtain ⟨g, hg, hgT, hgd⟩ := h disc isEmbedding_disc disc_preimage
  let G : C(Metric.closedBall (0 : ℂ) 1, {p : ℂ × Circle | ‖p.1‖ = 1}) :=
    ⟨fun z => ⟨g z, hgT ⟨z, rfl⟩⟩, Continuous.subtype_mk hg _⟩
  let ρ : C({p : ℂ × Circle | ‖p.1‖ = 1}, Circle) :=
    ⟨fun p => Circle.ofNormOne p.1.1 p.2, Continuous.subtype_mk (by fun_prop) _⟩
  refine Circle.not_nullhomotopic_of_comp_eq_id (G.comp Circle.toClosedBall) ρ ?_
    (Circle.nullhomotopic_of_extends_closedBall G)
  intro u
  refine Circle.ext ?_
  change (g (Circle.toClosedBall u)).1 = u
  rw [hgd _ (Circle.norm_coe u)]
  rfl

/-- The standard torus of `ℂ × Circle` fails the loop condition: the boundary circle of the disc
`z ↦ (z, 1)` bounds no disc in the torus. -/
theorem not_isLoopIncompressible : ¬ IsLoopIncompressible {p : ℂ × Circle | ‖p.1‖ = 1} :=
  fun h => not_isLoopContractible h.isLoopContractible

end StandardTorus

end Manifold3
