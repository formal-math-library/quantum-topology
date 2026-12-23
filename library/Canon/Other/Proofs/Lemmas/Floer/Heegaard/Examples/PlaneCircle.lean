import Canon.Other.Proofs.Lemmas.Floer.Heegaard.Examples.Plane
import Canon.Other.Proofs.Lemmas.Manifold.GreatCircle

/-!
# Round circles in the plane

A round circle in the plane is a smoothly embedded circle: in polar coordinates about a point of
it the parametrisation is `u ↦ (u, 0)`.
-/

noncomputable section

open Metric Set Module Filter
open scoped Manifold ContDiff

namespace Canon.Floer.Heegaard.Examples

/-- The identification of `ℂ` with the plane. -/
def complexToE2 : ℂ ≃ₗᵢ[ℝ] E2 := Complex.orthonormalBasisOneI.repr

/-- The round circle with centre `c` and radius `r`, parametrised anticlockwise. -/
def roundCircle (c : E2) (r : ℝ) (z : Circle) : E2 := c + r • complexToE2 z

theorem continuous_roundCircle (c : E2) (r : ℝ) : Continuous (roundCircle c r) :=
  continuous_const.add
    ((complexToE2.continuous.comp continuous_subtype_val).const_smul r)

theorem norm_complexToE2_circle (z : Circle) : ‖complexToE2 (z : ℂ)‖ = 1 :=
  (complexToE2.norm_map _).trans (Circle.norm_coe z)

theorem range_roundCircle (c : E2) {r : ℝ} (hr : 0 < r) :
    range (roundCircle c r) = sphere c r := by
  ext p
  constructor
  · rintro ⟨z, rfl⟩
    rw [mem_sphere_iff_norm, roundCircle, add_sub_cancel_left, norm_smul,
      norm_complexToE2_circle, mul_one, Real.norm_of_nonneg hr.le]
  · intro hp
    refine ⟨⟨complexToE2.symm (r⁻¹ • (p - c)), mem_sphere_zero_iff_norm.2 ?_⟩, ?_⟩
    · rw [complexToE2.symm.norm_map, norm_smul, mem_sphere_iff_norm.1 hp, norm_inv,
        Real.norm_of_nonneg hr.le, inv_mul_cancel₀ hr.ne']
    · show c + r • complexToE2 (complexToE2.symm (r⁻¹ • (p - c))) = p
      rw [LinearIsometryEquiv.apply_symm_apply, smul_smul, mul_inv_cancel₀ hr.ne', one_smul,
        add_sub_cancel]

/-- A family of round circles, whose centre and radius depend smoothly on time, is smooth. -/
theorem contMDiff_roundCircle {c : ℝ → E2} {r : ℝ → ℝ} (hc : ContDiff ℝ ∞ c)
    (hr : ContDiff ℝ ∞ r) :
    ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 1)) (𝓡 2) ∞
      (fun p : ℝ × Circle => roundCircle (c p.1) (r p.1) p.2) := by
  have : Fact (finrank ℝ ℂ = 1 + 1) := ⟨Complex.finrank_real_complex⟩
  exact (hc.contMDiff.comp contMDiff_fst).add ((hr.contMDiff.comp contMDiff_fst).smul
    ((complexToE2.toContinuousLinearEquiv.contDiff.contMDiff).comp
      (contMDiff_coe_sphere.comp contMDiff_snd)))

/-- Polar coordinates about the ray through `e 0` from `c`: slope and radius minus `r`. -/
def polarMap (e : OrthonormalBasis (Fin 2) ℝ E2) (c : E2) (r : ℝ) (p : E2) : E2 :=
  !₂[e.repr (p - c) 1 / e.repr (p - c) 0, ‖p - c‖ - r]

/-- The point with given polar coordinates. -/
def polarSymm (e : OrthonormalBasis (Fin 2) ℝ E2) (c : E2) (r : ℝ) (v : E2) : E2 :=
  c + (r + v 1) • (‖gnomonicPoint e !₂[v 0]‖⁻¹ • gnomonicPoint e !₂[v 0])

theorem contDiffOn_polarMap (e : OrthonormalBasis (Fin 2) ℝ E2) (c : E2) (r : ℝ) :
    ContDiffOn ℝ ∞ (polarMap e c r) {p | 0 < e.repr (p - c) 0} := by
  refine (contDiffOn_piLp 2).2 fun i => ?_
  have h : ∀ j, ContDiff ℝ ∞ fun p => e.repr (p - c) j := fun j =>
    (contDiff_repr e j).comp (contDiff_id.sub contDiff_const)
  fin_cases i
  · exact ((h 1).contDiffOn.div (h 0).contDiffOn fun p hp => ne_of_gt hp).congr fun p _ => by
      simp [polarMap]
  · refine ContDiffOn.sub ?_ contDiffOn_const
    refine fun p hp => ((contDiff_id.sub contDiff_const).contDiffAt.norm ℝ ?_).contDiffWithinAt
    intro h0
    have hp : 0 < e.repr (p - c) 0 := hp
    rw [show p - c = 0 from h0] at hp
    simp at hp

theorem contDiff_polarSymm (e : OrthonormalBasis (Fin 2) ℝ E2) (c : E2) (r : ℝ) :
    ContDiff ℝ ∞ (polarSymm e c r) := by
  have h1 : ContDiff ℝ ∞ fun v : E2 => gnomonicPoint e (!₂[v 0] : EuclideanSpace ℝ (Fin 1)) :=
    (contDiff_gnomonicPoint e).comp ((contDiff_piLp 2).2 fun i => by fin_cases i; simp; fun_prop)
  have h2 : ContDiff ℝ ∞ fun v : E2 => r + v 1 := by fun_prop
  exact contDiff_const.add (h2.smul (((h1.norm ℝ fun v => gnomonicPoint_ne_zero e _).inv
    fun v => norm_ne_zero_iff.2 (gnomonicPoint_ne_zero e _)).smul h1))

/-- Polar coordinates as a chart of the plane. -/
def polarChart (e : OrthonormalBasis (Fin 2) ℝ E2) (c : E2) (r : ℝ) :
    OpenPartialHomeomorph E2 E2 where
  toFun := polarMap e c r
  invFun := polarSymm e c r
  source := {p | 0 < e.repr (p - c) 0}
  target := {v | 0 < r + v 1}
  map_source' p hp := by
    have hp : 0 < e.repr (p - c) 0 := hp
    have : p - c ≠ 0 := fun h0 => by rw [h0] at hp; simp at hp
    simpa [polarMap] using this
  map_target' v hv := by
    have hv : 0 < r + v 1 := hv
    have hn := norm_pos_iff.2 (gnomonicPoint_ne_zero e (!₂[v 0] : EuclideanSpace ℝ (Fin 1)))
    show 0 < e.repr (polarSymm e c r v - c) 0
    simp [polarSymm, repr_gnomonicPoint]
    positivity
  left_inv' p hp := by
    have hp : 0 < e.repr (p - c) 0 := hp
    have hd : p - c ≠ 0 := fun h0 => by rw [h0] at hp; simp at hp
    have hg : gnomonicPoint e (!₂[polarMap e c r p 0] : EuclideanSpace ℝ (Fin 1)) =
        (e.repr (p - c) 0)⁻¹ • (p - c) := by
      refine e.repr.injective (PiLp.ext fun i => ?_)
      rw [repr_gnomonicPoint, map_smul]
      fin_cases i
      · exact (inv_mul_cancel₀ hp.ne').symm
      · simp [polarMap, div_eq_inv_mul]
    have h1 : polarMap e c r p 1 = ‖p - c‖ - r := by simp [polarMap]
    rw [polarSymm, hg, h1, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hp.le), mul_inv, inv_inv,
      smul_smul, smul_smul]
    have : (r + (‖p - c‖ - r)) * ((e.repr (p - c) 0) * ‖p - c‖⁻¹) * (e.repr (p - c) 0)⁻¹ = 1 := by
      field_simp [norm_ne_zero_iff.2 hd]
      ring
    rw [this, one_smul, add_sub_cancel]
  right_inv' v hv := by
    have hv : 0 < r + v 1 := hv
    have hn := norm_ne_zero_iff.2 (gnomonicPoint_ne_zero e (!₂[v 0] : EuclideanSpace ℝ (Fin 1)))
    refine PiLp.ext fun i => ?_
    fin_cases i
    · simp [polarMap, polarSymm, repr_gnomonicPoint]
      field_simp
    · simp [polarMap, polarSymm, norm_smul, hn, abs_of_pos hv]
  open_source := isOpen_lt continuous_const
    ((contDiff_repr e 0 (m := 0)).continuous.comp (continuous_id.sub continuous_const))
  open_target := isOpen_lt continuous_const (by fun_prop)
  continuousOn_toFun := (contDiffOn_polarMap e c r).continuousOn
  continuousOn_invFun := (contDiff_polarSymm e c r).continuous.continuousOn

theorem polarChart_mem_maximalAtlas (e : OrthonormalBasis (Fin 2) ℝ E2) (c : E2) (r : ℝ) :
    polarChart e c r ∈ IsManifold.maximalAtlas (𝓡 2) ∞ E2 :=
  (polarChart e c r).mem_maximalAtlas_of_contMDiffOn (contDiffOn_polarMap e c r).contMDiffOn
    (contDiff_polarSymm e c r).contMDiff.contMDiffOn

/-- A round circle is a smoothly embedded circle. -/
theorem isSmoothEmbedding_roundCircle (c : E2) {r : ℝ} (hr : 0 < r) :
    Manifold.IsSmoothEmbedding (𝓡 1) (𝓡 2) ∞ (roundCircle c r) := by
  have : Fact (finrank ℝ ℂ = 1 + 1) := ⟨Complex.finrank_real_complex⟩
  have hinj : Function.Injective (roundCircle c r) := fun p q h =>
    Subtype.ext (complexToE2.injective
      (smul_right_injective E2 hr.ne' (add_left_cancel h)))
  refine ⟨⟨ℝ, inferInstance, inferInstance, fun q => ?_⟩,
    ((continuous_roundCircle c r).isClosedEmbedding hinj).isEmbedding⟩
  let e' := circleFrame q
  let e := e'.map complexToE2
  have he : ∀ (w : ℂ) (i : Fin 2), e.repr (complexToE2 w) i = e'.repr w i := fun w i => by
    show e'.repr (complexToE2.symm (complexToE2 w)) i = _
    rw [LinearIsometryEquiv.symm_apply_apply]
  let L : (EuclideanSpace ℝ (Fin 1) × ℝ) ≃L[ℝ] E2 :=
    LinearEquiv.toContinuousLinearEquiv
      { toFun := fun p => !₂[p.1 0, p.2]
        invFun := fun v => (!₂[v 0], v 1)
        left_inv := fun p => by
          refine Prod.ext (PiLp.ext fun i => ?_) ?_
          · fin_cases i; simp
          · simp
        right_inv := fun v => by ext i; fin_cases i <;> simp
        map_add' := fun p p' => by ext i; fin_cases i <;> simp
        map_smul' := fun s p => by ext i; fin_cases i <;> simp }
  refine Manifold.IsImmersionAtOfComplement.mk_of_continuousAt
    (continuous_roundCircle c r).continuousAt L (gnomonicChart e') (polarChart e c r) ?_ ?_
    (gnomonicChart_mem_maximalAtlas e') (polarChart_mem_maximalAtlas e c r) fun u _ => ?_
  · show 0 < e'.repr (q : ℂ) 0
    rw [← circleFrame_zero q, e'.repr_self]
    simp
  · show 0 < e.repr (roundCircle c r q - c) 0
    simp only [roundCircle, add_sub_cancel_left, map_smul, PiLp.smul_apply, smul_eq_mul, he]
    rw [← circleFrame_zero q, e'.repr_self]
    simpa using hr
  · refine PiLp.ext fun i => ?_
    show polarMap e c r (roundCircle c r (gnomonicSymm e' u)) i = _
    have hne := norm_ne_zero_iff.2 (gnomonicPoint_ne_zero e' u)
    fin_cases i
    · show _ / _ = u 0
      simp only [roundCircle, add_sub_cancel_left, map_smul, PiLp.smul_apply, smul_eq_mul, he]
      rw [repr_gnomonicSymm_zero, show (1 : Fin 2) = (0 : Fin 1).succ from rfl,
        repr_gnomonicSymm_succ]
      field_simp
    · show ‖roundCircle c r (gnomonicSymm e' u) - c‖ - r = 0
      show ‖c + r • complexToE2 (gnomonicSymm e' u : ℂ) - c‖ - r = 0
      rw [add_sub_cancel_left, norm_smul, complexToE2.norm_map,
        mem_sphere_zero_iff_norm.1 (gnomonicSymm e' u).2, mul_one,
        Real.norm_of_nonneg hr.le, sub_self]

end Canon.Floer.Heegaard.Examples

end
