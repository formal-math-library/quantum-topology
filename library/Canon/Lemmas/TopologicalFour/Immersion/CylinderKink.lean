/-
An immersed plane in `S¹ × ℝ³` with one double point whose loop goes once round the circle.
-/
import Canon.Lemmas.Manifold.Intersection
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.Topology.Homotopy.Lifting

/-!
# A kinked plane in the thickened circle

`CylinderKink.map (t, u) = (exp (4 i arctan t), t², u, t u)` is a map of the plane into
`S¹ × ℝ³`.  Its only double point is the image of `(1, 0)` and `(-1, 0)`, the two sheets cross
there transversely, and the loop from one of the points to the other is not null homotopic.

## Main results

* `TopologicalFour.CylinderKink.eq_or`: the only double point.
* `TopologicalFour.CylinderKink.bijective_sumDeriv`: it is transverse.
* `TopologicalFour.CylinderKink.not_homotopic_refl`: its loop is not null homotopic.
-/

open scoped Manifold ContDiff Real
open Complex (I)

noncomputable section

namespace TopologicalFour.CylinderKink

/-- The angle of a point of the plane. -/
def angle : C(ℝ × ℝ, ℝ) := ⟨fun p => 4 * Real.arctan p.1, by fun_prop⟩

/-- The map `(t, u) ↦ (exp (4 i arctan t), t², u, t u)`. -/
def map : C(ℝ × ℝ, Circle × (ℝ × ℝ × ℝ)) :=
  ⟨fun p => (Circle.exp (angle p), (p.1 ^ 2, p.2, p.1 * p.2)), by fun_prop⟩

theorem angle_one : angle (1, 0) = π := by
  change 4 * Real.arctan 1 = π
  rw [Real.arctan_one]
  ring

theorem angle_neg_one : angle (-1, 0) = -π := by
  change 4 * Real.arctan (-1) = -π
  rw [Real.arctan_neg, Real.arctan_one]
  ring

theorem map_eq : map (1, 0) = map (-1, 0) := by
  refine Prod.ext ?_ (by simp [map])
  change Circle.exp (angle (1, 0)) = Circle.exp (angle (-1, 0))
  rw [angle_one, angle_neg_one, Circle.exp_eq_exp]
  exact ⟨1, by push_cast; ring⟩

/-- The only double point of the map. -/
theorem eq_or {p q : ℝ × ℝ} (hne : p ≠ q) (h : map p = map q) :
    (p = (1, 0) ∧ q = (-1, 0)) ∨ (p = (-1, 0) ∧ q = (1, 0)) := by
  obtain ⟨t, u⟩ := p
  obtain ⟨s, v⟩ := q
  simp only [map, ContinuousMap.coe_mk, Prod.mk.injEq, angle] at h
  obtain ⟨he, hsq, rfl, htu⟩ := h
  have hts : t ≠ s := fun e => hne (Prod.ext e rfl)
  obtain rfl : s = -t :=
    neg_eq_iff_eq_neg.1 ((sq_eq_sq_iff_eq_or_eq_neg.1 hsq).resolve_left hts).symm
  have ht0 : t ≠ 0 := fun e => hts (by simp [e])
  obtain rfl : u = 0 := by
    by_contra hu
    have : t * u = 0 := by linarith
    exact (mul_ne_zero ht0 hu) this
  obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 he
  rw [Real.arctan_neg] at hm
  have h1 := Real.neg_pi_div_two_lt_arctan t
  have h2 := Real.arctan_lt_pi_div_two t
  have hm' : Real.arctan t = m * (π / 4) := by linarith
  rcases lt_trichotomy m 0 with hm0 | rfl | hm0
  · have hle : (m : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hm0
    have hgt : -2 < (m : ℝ) := by nlinarith [Real.pi_pos]
    have : m = -1 := by
      have : -2 < m := by exact_mod_cast hgt
      omega
    subst this
    right
    have : t = -1 := by
      rw [← Real.tan_arctan t, hm']
      push_cast
      rw [neg_one_mul, Real.tan_neg, Real.tan_pi_div_four]
    subst this
    norm_num
  · simp only [Int.cast_zero, zero_mul, Real.arctan_eq_zero_iff] at hm'
    exact absurd hm' ht0
  · have hge : (1 : ℝ) ≤ m := by exact_mod_cast hm0
    have hlt : (m : ℝ) < 2 := by nlinarith [Real.pi_pos]
    have : m = 1 := by
      have : m < 2 := by exact_mod_cast hlt
      omega
    subst this
    left
    have : t = 1 := by
      rw [← Real.tan_arctan t, hm']
      push_cast
      rw [one_mul, Real.tan_pi_div_four]
    subst this
    norm_num

theorem contMDiff_map :
    ContMDiff 𝓘(ℝ, ℝ × ℝ) ((𝓡 1).prod 𝓘(ℝ, ℝ × ℝ × ℝ)) 1 map := by
  refine ContMDiff.prodMk (contMDiff_circleExp.comp ?_) ?_
  · exact (show ContDiff ℝ 1 (fun p : ℝ × ℝ => 4 * Real.arctan p.1) from
      contDiff_const.mul (Real.contDiff_arctan.comp contDiff_fst)).contMDiff
  · exact (show ContDiff ℝ 1 (fun p : ℝ × ℝ => (p.1 ^ 2, p.2, p.1 * p.2)) from
      (contDiff_fst.pow 2).prodMk (contDiff_snd.prodMk (contDiff_fst.mul contDiff_snd))).contMDiff

/-- The map followed by the inclusion into `ℂ × ℝ³`. -/
def ambient (p : ℝ × ℝ) : ℂ × (ℝ × ℝ × ℝ) :=
  (Complex.exp ((4 * Real.arctan p.1 : ℝ) * I), (p.1 ^ 2, p.2, p.1 * p.2))

theorem fderiv_ambient_apply (t : ℝ) (ht : t = 1 ∨ t = -1) (v : ℝ × ℝ) :
    fderiv ℝ ambient (t, 0) v = (-(2 * v.1 : ℝ) * I, (2 * t * v.1, v.2, t * v.2)) := by
  have hexp : Complex.exp ((4 * Real.arctan t : ℝ) * I) = -1 := by
    rcases ht with rfl | rfl
    · rw [Real.arctan_one, show 4 * (π / 4) = π by ring, Complex.exp_pi_mul_I]
    · rw [Real.arctan_neg, Real.arctan_one, show 4 * -(π / 4) = -π by ring]
      push_cast
      rw [neg_mul, Complex.exp_neg, Complex.exp_pi_mul_I]
      norm_num
  have hd : HasDerivAt (fun s : ℝ => Complex.exp ((4 * Real.arctan s : ℝ) * I)) (-(2 * I)) t := by
    have h0 := ((((Real.hasDerivAt_arctan t).const_mul 4).ofReal_comp).mul_const I).cexp
    refine h0.congr_deriv ?_
    rw [hexp]
    rcases ht with rfl | rfl <;> norm_num
  have h1 := hd.hasFDerivAt.comp (t, (0 : ℝ)) (hasFDerivAt_fst (𝕜 := ℝ) (p := (t, (0 : ℝ))))
  have hf := hasFDerivAt_fst (𝕜 := ℝ) (p := (t, (0 : ℝ)))
  have hs := hasFDerivAt_snd (𝕜 := ℝ) (p := (t, (0 : ℝ)))
  have h := h1.prodMk ((hf.pow 2).prodMk (hs.prodMk (hf.mul hs)))
  rw [show ambient = _ from rfl]
  erw [h.fderiv]
  simp
  ring

theorem mdifferentiable_incl :
    MDifferentiable ((𝓡 1).prod 𝓘(ℝ, ℝ × ℝ × ℝ)) 𝓘(ℝ, ℂ × (ℝ × ℝ × ℝ))
      fun y : Circle × (ℝ × ℝ × ℝ) => ((y.1 : ℂ), y.2) := by
  have : Fact (Module.finrank ℝ ℂ = 1 + 1) := finrank_real_complex_fact'
  exact ((contMDiff_coe_sphere (E := ℂ) (m := 1) (n := 1)).comp contMDiff_fst).prodMk_space
    contMDiff_snd |>.mdifferentiable one_ne_zero

theorem mfderiv_incl_comp (p : ℝ × ℝ) (v : ℝ × ℝ) :
    mfderiv ((𝓡 1).prod 𝓘(ℝ, ℝ × ℝ × ℝ)) 𝓘(ℝ, ℂ × (ℝ × ℝ × ℝ))
        (fun y : Circle × (ℝ × ℝ × ℝ) => ((y.1 : ℂ), y.2)) (map p)
        (mfderiv 𝓘(ℝ, ℝ × ℝ) ((𝓡 1).prod 𝓘(ℝ, ℝ × ℝ × ℝ)) map p v) =
      fderiv ℝ ambient p v := by
  have h := mfderiv_comp p (mdifferentiable_incl (map p))
    (contMDiff_map.mdifferentiable one_ne_zero p)
  rw [mfderiv_eq_fderiv] at h
  have e : ((fun y : Circle × (ℝ × ℝ × ℝ) => ((y.1 : ℂ), y.2)) ∘ map) = ambient :=
    funext fun q => Prod.ext (Circle.coe_exp _) rfl
  rw [e] at h
  exact (congrArg (fun L : ℝ × ℝ →L[ℝ] ℂ × (ℝ × ℝ × ℝ) => L v) h).symm

/-- The two sheets cross transversely at the double point. -/
theorem bijective_sumDeriv :
    Function.Bijective (Manifold.sumDeriv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ)
      ((𝓡 1).prod 𝓘(ℝ, ℝ × ℝ × ℝ)) map map (1, 0) (-1, 0)) := by
  have hinj : Function.Injective (Manifold.sumDeriv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ)
      ((𝓡 1).prod 𝓘(ℝ, ℝ × ℝ × ℝ)) map map (1, 0) (-1, 0)) := by
    rw [injective_iff_map_eq_zero]
    rintro ⟨v, w⟩ h
    rw [Manifold.sumDeriv_apply] at h
    let D : EuclideanSpace ℝ (Fin 1) × (ℝ × ℝ × ℝ) →L[ℝ] ℂ × (ℝ × ℝ × ℝ) :=
      mfderiv ((𝓡 1).prod 𝓘(ℝ, ℝ × ℝ × ℝ)) 𝓘(ℝ, ℂ × (ℝ × ℝ × ℝ))
        (fun y : Circle × (ℝ × ℝ × ℝ) => ((y.1 : ℂ), y.2)) (map (1, 0))
    have h' : fderiv ℝ ambient (1, 0) v + fderiv ℝ ambient (-1, 0) w = 0 := by
      rw [← mfderiv_incl_comp, ← mfderiv_incl_comp, ← map_eq]
      exact (D.map_add _ _).symm.trans ((congrArg D h).trans D.map_zero)
    rw [fderiv_ambient_apply 1 (Or.inl rfl), fderiv_ambient_apply (-1) (Or.inr rfl)] at h'
    simp only [Prod.mk_add_mk, Prod.mk_eq_zero, Complex.ext_iff] at h'
    simp at h'
    obtain ⟨h1, h2, h3, h4⟩ := h'
    refine Prod.ext (Prod.ext ?_ ?_) (Prod.ext ?_ ?_) <;>
      simp only [Prod.fst_zero, Prod.snd_zero] <;> linarith
  exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by simp)).1 hinj⟩

/-- The loop of the double point is not null homotopic. -/
theorem not_homotopic_refl (δ : Path ((1, 0) : ℝ × ℝ) (-1, 0)) :
    ¬ Path.Homotopic ((δ.map map.continuous).cast rfl map_eq) (Path.refl (map (1, 0))) := by
  intro h
  have h' := h.map ⟨Prod.fst, continuous_fst⟩
  let f₀ : C(unitInterval, ℝ) := angle.comp δ.toContinuousMap
  let f₁ : C(unitInterval, ℝ) := ContinuousMap.const _ (angle (1, 0))
  have hp : (ContinuousMap.comp ⟨Circle.exp, Circle.isCoveringMap_exp.continuous⟩ f₀).HomotopicRel
      (.comp ⟨Circle.exp, Circle.isCoveringMap_exp.continuous⟩ f₁) {0, 1} := h'
  have hs : ∃ a ∈ ({0, 1} : Set unitInterval), f₀ a = f₁ a :=
    ⟨0, Or.inl rfl, congrArg angle δ.source⟩
  obtain ⟨F⟩ := (IsCoveringMap.homotopicRel_iff_comp Circle.isCoveringMap_exp hs).2 hp
  have h1 : angle (δ 1) = angle (1, 0) := F.fst_eq_snd (Or.inr rfl : (1 : unitInterval) ∈ _)
  rw [δ.target, angle_one, angle_neg_one] at h1
  linarith [Real.pi_pos]

/-- The loop out along the first sheet and back along the second is not null homotopic. -/
theorem not_homotopic_refl_crossing (γ : Path ((1, 0) : ℝ × ℝ) (1, 0))
    (δ : Path ((1, 0) : ℝ × ℝ) (-1, 0)) :
    ¬ Path.Homotopic
      (((Path.refl (map (1, 0))).trans (γ.map map.continuous)).trans
        (((δ.map map.continuous).symm.trans (Path.refl (map (1, 0))).symm).cast map_eq rfl))
      (Path.refl (map (1, 0))) := by
  intro h
  apply not_homotopic_refl δ
  have hγ : Path.Homotopic (γ.map map.continuous) (Path.refl (map (1, 0))) := by
    have := (SimplyConnectedSpace.paths_homotopic γ (Path.refl ((1, 0) : ℝ × ℝ))).map map
    rwa [show (Path.refl ((1, 0) : ℝ × ℝ)).map map.continuous = Path.refl (map (1, 0)) from
      Path.ext rfl] at this
  have h₁ : Path.Homotopic ((Path.refl (map (1, 0))).trans (γ.map map.continuous))
      (Path.refl (map (1, 0))) := (Path.Homotopic.refl_trans _).trans hγ
  have h₂ : Path.Homotopic
      (((δ.map map.continuous).symm.trans (Path.refl (map (1, 0))).symm).cast map_eq rfl)
      ((δ.map map.continuous).symm.cast map_eq rfl) := by
    rw [Path.refl_symm]
    exact (Path.Homotopic.trans_refl _).pathCast map_eq rfl
  have h₃ := (((h₁.hcomp h₂).trans (Path.Homotopic.refl_trans _)).symm.trans h).symm₂
  rw [Path.refl_symm] at h₃
  exact (show ((δ.map map.continuous).symm.cast map_eq rfl).symm =
    (δ.map map.continuous).cast rfl map_eq from Path.ext (funext fun t => by simp)) ▸ h₃

end TopologicalFour.CylinderKink

end
