/-
Tubes around the two axes of a weighted circle action on the 3-sphere.
-/
import Canon.Lemmas.Manifold3.TorusKnotSurgery.Charts
import Canon.Lemmas.Manifold3.TorusKnotSurgery.OrbitMap

/-!
# Axis tubes of a weighted circle action

For the action `θ • (u, v) = (θ ^ a u, θ ^ b v)` on the 3-sphere the complement of the circle
`v = 0` is an open tube of multiplicity `|b|` around the circle `u = 0`, and the complement of the
circle `u = 0` one of multiplicity `|a|` around `v = 0`. So every point with both coordinates
non-zero is regular.

## Main results

* `Manifold3.WeightedAction.exists_isTube_fst`, `Manifold3.WeightedAction.exists_isTube_snd`.
* `Manifold3.WeightedAction.mem_regularPart`.
-/

open Metric Set Topology

noncomputable section

namespace Manifold3.WeightedAction

/-- The exchange of the two coordinates. -/
def swapCoord :
    sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 where
  toFun x := ofCoord (sndCoord x) (fstCoord x) (by rw [add_comm, norm_sq_add_norm_sq])
  invFun x := ofCoord (sndCoord x) (fstCoord x) (by rw [add_comm, norm_sq_add_norm_sq])
  left_inv _ := ext_coord rfl rfl
  right_inv _ := ext_coord rfl rfl
  continuous_toFun := by
    refine Continuous.subtype_mk ((PiLp.continuous_toLp 2 (fun _ : Fin 4 => ℝ)).comp
      (continuous_pi fun i => ?_)) _
    fin_cases i
    exacts [Complex.continuous_re.comp continuous_sndCoord,
      Complex.continuous_im.comp continuous_sndCoord,
      Complex.continuous_re.comp continuous_fstCoord,
      Complex.continuous_im.comp continuous_fstCoord]
  continuous_invFun := by
    refine Continuous.subtype_mk ((PiLp.continuous_toLp 2 (fun _ : Fin 4 => ℝ)).comp
      (continuous_pi fun i => ?_)) _
    fin_cases i
    exacts [Complex.continuous_re.comp continuous_sndCoord,
      Complex.continuous_im.comp continuous_sndCoord,
      Complex.continuous_re.comp continuous_fstCoord,
      Complex.continuous_im.comp continuous_fstCoord]

/-- The point of the sphere on the ray of `(z, w)`. -/
def rayPoint (z : ℂ) (w : Circle) : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
  ofCoord (z / (√(1 + ‖z‖ ^ 2) : ℝ)) ((w : ℂ) / (√(1 + ‖z‖ ^ 2) : ℝ)) (by
    have h : 0 < 1 + ‖z‖ ^ 2 := by positivity
    rw [norm_div, norm_div, Circle.norm_coe, Complex.norm_real,
      Real.norm_of_nonneg (Real.sqrt_nonneg _), div_pow, div_pow, Real.sq_sqrt h.le, one_pow,
      ← add_div, add_comm, div_self h.ne'])

/-- The points with non-zero second coordinate form an open solid torus. -/
def rayHomeomorph :
    {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 | sndCoord x ≠ 0} ≃ₜ ℂ × Circle where
  toFun x := (fstCoord x.1 / (‖sndCoord x.1‖ : ℂ),
    ⟨dir (sndCoord x.1), mem_sphere_zero_iff_norm.2 (norm_dir x.2)⟩)
  invFun a := ⟨rayPoint a.1 a.2, by
    change (a.2 : ℂ) / _ ≠ 0
    exact div_ne_zero (Circle.coe_ne_zero _) (by
      exact_mod_cast (Real.sqrt_pos.2 (by positivity : (0 : ℝ) < 1 + ‖a.1‖ ^ 2)).ne')⟩
  left_inv := by
    rintro ⟨x, hx⟩
    have hv : 0 < ‖sndCoord x‖ := norm_pos_iff.2 hx
    have hs : √(1 + ‖fstCoord x / (‖sndCoord x‖ : ℂ)‖ ^ 2) = ‖sndCoord x‖⁻¹ := by
      rw [norm_div, Complex.norm_real, norm_norm]
      refine (Real.sqrt_eq_iff_eq_sq (by positivity) (by positivity)).2 ?_
      field_simp
      linarith [norm_sq_add_norm_sq x]
    have hvc : (‖sndCoord x‖ : ℂ) ≠ 0 := by exact_mod_cast hv.ne'
    refine Subtype.ext (ext_coord ?_ ?_)
    · simp only [rayPoint, fstCoord_ofCoord, hs, Complex.ofReal_inv]
      rw [div_inv_eq_mul, div_mul_cancel₀ _ hvc]
    · simp only [rayPoint, sndCoord_ofCoord, hs, Complex.ofReal_inv]
      rw [div_inv_eq_mul, dir, div_mul_cancel₀ _ hvc]
  right_inv := by
    rintro ⟨z, w⟩
    have h : (0 : ℝ) < √(1 + ‖z‖ ^ 2) := Real.sqrt_pos.2 (by positivity)
    have hn : ‖(w : ℂ) / (√(1 + ‖z‖ ^ 2) : ℝ)‖ = (√(1 + ‖z‖ ^ 2))⁻¹ := by
      rw [norm_div, Circle.norm_coe, Complex.norm_real, Real.norm_of_nonneg h.le, one_div]
    have hc : ((√(1 + ‖z‖ ^ 2) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast h.ne'
    refine Prod.ext ?_ (Circle.ext ?_)
    · simp only [rayPoint, fstCoord_ofCoord, sndCoord_ofCoord, hn, Complex.ofReal_inv]
      rw [div_inv_eq_mul, div_mul_cancel₀ _ hc]
    · simp only [rayPoint, sndCoord_ofCoord, dir, hn, Complex.ofReal_inv]
      rw [div_inv_eq_mul, div_mul_cancel₀ _ hc]
  continuous_toFun := by
    have hc : Continuous fun x : {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 | sndCoord x ≠ 0} =>
        (‖sndCoord x.1‖ : ℂ) :=
      Complex.continuous_ofReal.comp (continuous_sndCoord.comp continuous_subtype_val).norm
    have hne : ∀ x : {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 | sndCoord x ≠ 0},
        (‖sndCoord x.1‖ : ℂ) ≠ 0 := fun x => Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 x.2)
    exact ((continuous_fstCoord.comp continuous_subtype_val).div hc hne).prodMk
      (((continuous_sndCoord.comp continuous_subtype_val).div hc hne).subtype_mk _)
  continuous_invFun := by
    refine Continuous.subtype_mk ?_ _
    have hs : Continuous fun a : ℂ × Circle => ((√(1 + ‖a.1‖ ^ 2) : ℝ) : ℂ) :=
      Complex.continuous_ofReal.comp
        (Real.continuous_sqrt.comp (continuous_const.add (continuous_fst.norm.pow 2)))
    have hne : ∀ a : ℂ × Circle, ((√(1 + ‖a.1‖ ^ 2) : ℝ) : ℂ) ≠ 0 := fun a => by
      exact_mod_cast (Real.sqrt_pos.2 (by positivity : (0 : ℝ) < 1 + ‖a.1‖ ^ 2)).ne'
    have h1 : Continuous fun a : ℂ × Circle => a.1 / ((√(1 + ‖a.1‖ ^ 2) : ℝ) : ℂ) :=
      continuous_fst.div hs hne
    have h2 : Continuous fun a : ℂ × Circle => (a.2 : ℂ) / ((√(1 + ‖a.1‖ ^ 2) : ℝ) : ℂ) :=
      (continuous_subtype_val.comp continuous_snd).div hs hne
    refine Continuous.subtype_mk ((PiLp.continuous_toLp 2 (fun _ : Fin 4 => ℝ)).comp
      (continuous_pi fun i => ?_)) _
    fin_cases i
    exacts [Complex.continuous_re.comp h1, Complex.continuous_im.comp h1,
      Complex.continuous_re.comp h2, Complex.continuous_im.comp h2]

/-- The inverse of `Manifold3.WeightedAction.rayHomeomorph` is an open embedding into the
sphere. -/
theorem isOpenEmbedding_rayPoint :
    IsOpenEmbedding fun a : ℂ × Circle => rayPoint a.1 a.2 :=
  (isOpen_ne_fun continuous_sndCoord continuous_const).isOpenEmbedding_subtypeVal.comp
    rayHomeomorph.symm.isOpenEmbedding

/-- The orbit relation between ray points. -/
theorem isOrbit_rayPoint_iff (a b : ℤ) (z : ℂ) (w : Circle)
    (x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    IsOrbit a b (rayPoint z w) x ↔
      ∃ θ : Circle, x = rayPoint (((θ ^ a : Circle) : ℂ) * z) (θ ^ b * w) := by
  refine exists_congr fun θ => ?_
  have e1 : fstCoord (rayPoint (((θ ^ a : Circle) : ℂ) * z) (θ ^ b * w)) =
      ((θ ^ a : Circle) : ℂ) * fstCoord (rayPoint z w) := by
    simp only [rayPoint, fstCoord_ofCoord, norm_mul, Circle.norm_coe, one_mul, mul_div_assoc]
  have e2 : sndCoord (rayPoint (((θ ^ a : Circle) : ℂ) * z) (θ ^ b * w)) =
      ((θ ^ b : Circle) : ℂ) * sndCoord (rayPoint z w) := by
    simp only [rayPoint, sndCoord_ofCoord, norm_mul, Circle.norm_coe, one_mul, Circle.coe_mul,
      mul_div_assoc]
  exact ⟨fun ⟨h₁, h₂⟩ => ext_coord (h₁.trans e1.symm) (h₂.trans e2.symm),
    fun h => ⟨h ▸ e1, h ▸ e2⟩⟩

variable {a b : ℤ} {S : SeifertFibration (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
  (hS : ∀ x y, S.fibres.r x y ↔ IsOrbit a b x y) (hab : IsCoprime a b)

include hS hab in
/-- The tube of multiplicity `|b|` around the circle `u = 0`. -/
theorem exists_isTube_fst (hb : b ≠ 0) :
    ∃ k : ℤ, S.IsTube k b.natAbs fun c => rayPoint c.1 c.2 := by
  obtain ⟨k, hk, hkx⟩ := exists_nat_tubeAct hab
  refine ⟨k, ⟨isOpenEmbedding_rayPoint, hk, Int.natAbs_ne_zero.2 hb, fun c x => ?_⟩⟩
  rw [hS, isOrbit_rayPoint_iff]
  constructor
  · rintro ⟨θ, rfl⟩
    obtain ⟨η, hη⟩ :=
      (hkx c (((θ ^ a : Circle) : ℂ) * c.1, θ ^ b * c.2)).1 ⟨θ, rfl, rfl⟩
    exact ⟨η, by rw [← hη]⟩
  · rintro ⟨η, rfl⟩
    obtain ⟨θ, h₁, h₂⟩ := (hkx c (tubeAct k b.natAbs η c)).2 ⟨η, rfl⟩
    exact ⟨θ, by rw [← h₁, ← h₂]⟩

include hS hab in
/-- The tube of multiplicity `|a|` around the circle `v = 0`. -/
theorem exists_isTube_snd (ha : a ≠ 0) :
    ∃ k : ℤ, S.IsTube k a.natAbs fun c => swapCoord (rayPoint c.1 c.2) := by
  obtain ⟨k, hk, hkx⟩ := exists_nat_tubeAct hab.symm
  refine ⟨k, ⟨swapCoord.isOpenEmbedding.comp isOpenEmbedding_rayPoint, hk,
    Int.natAbs_ne_zero.2 ha, fun c x => ?_⟩⟩
  have hsw : ∀ y y', IsOrbit a b (swapCoord y) (swapCoord y') ↔ IsOrbit b a y y' := fun y y' =>
    exists_congr fun θ => ⟨fun ⟨h₁, h₂⟩ => ⟨h₂, h₁⟩, fun ⟨h₁, h₂⟩ => ⟨h₂, h₁⟩⟩
  obtain ⟨x', rfl⟩ := swapCoord.surjective x
  rw [hS, hsw, isOrbit_rayPoint_iff]
  constructor
  · rintro ⟨θ, rfl⟩
    obtain ⟨η, hη⟩ :=
      (hkx c (((θ ^ b : Circle) : ℂ) * c.1, θ ^ a * c.2)).1 ⟨θ, rfl, rfl⟩
    exact ⟨η, by rw [← hη]⟩
  · rintro ⟨η, hη⟩
    obtain ⟨θ, h₁, h₂⟩ := (hkx c (tubeAct k a.natAbs η c)).2 ⟨η, rfl⟩
    exact ⟨θ, by rw [← h₁, ← h₂]; exact swapCoord.injective hη⟩

include hS hab in
/-- A point with both coordinates non-zero is regular. -/
theorem mem_regularPart (hb : b ≠ 0) {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    (hu : fstCoord x ≠ 0) (hv : sndCoord x ≠ 0) : S.fibreMk x ∈ S.regularPart := by
  obtain ⟨k, hk⟩ := exists_isTube_fst hS hab hb
  have hx : rayPoint (rayHomeomorph ⟨x, hv⟩).1 (rayHomeomorph ⟨x, hv⟩).2 = x :=
    congrArg Subtype.val (rayHomeomorph.symm_apply_apply ⟨x, hv⟩)
  rw [← hx]
  refine hk.mem_regularPart_of_ne_zero (a := rayHomeomorph ⟨x, hv⟩) ?_
  exact div_ne_zero hu (by simpa using hv)

end Manifold3.WeightedAction
