import Canon.Lemmas.FundamentalGroup.Circle
import Canon.Lemmas.Topology.TorusWinding

/-!
# Winding around the zeros of a function in a ball

A complex function on a space that tends to one at infinity extends by one to every Hausdorff space
in which the first space lies openly. So a simply connected set that contains a loop along which the
function winds once contains a zero of the function.

## Main results

* `TorusWinding.exists_eq_zero_mem`: such a set contains a zero.
-/

open Set Function Topology Filter
open scoped unitInterval Real

noncomputable section

namespace TorusWinding

variable {X W : Type} [TopologicalSpace X] [TopologicalSpace W] [T2Space W] {φ : X → W} {g : X → ℂ}

/-- A function that tends to one at infinity extends by one. -/
theorem continuous_extend_one (hφ : IsOpenEmbedding φ) (hg : Continuous g)
    (hlim : Tendsto g (cocompact X) (𝓝 1)) : Continuous (extend φ g fun _ => 1) := by
  refine continuous_iff_continuousAt.2 fun x => ?_
  by_cases hx : ∃ p, φ p = x
  · obtain ⟨p, rfl⟩ := hx
    rw [← hφ.continuousAt_iff, show extend φ g (fun _ => 1) ∘ φ = g from
      funext fun p => hφ.injective.extend_apply _ _ p]
    exact hg.continuousAt
  · intro V hV
    rw [extend_apply' _ _ _ hx] at hV
    obtain ⟨K, hK, hKV⟩ := mem_cocompact.1 (hlim hV)
    refine mem_map.2 (mem_of_superset ((hK.image hφ.continuous).isClosed.isOpen_compl.mem_nhds
      fun ⟨p, _, hp⟩ => hx ⟨p, hp⟩) fun y hy => ?_)
    by_cases hy' : ∃ p, φ p = y
    · obtain ⟨p, rfl⟩ := hy'
      rw [mem_preimage, hφ.injective.extend_apply]
      exact hKV fun hp => hy ⟨p, hp, rfl⟩
    · rw [mem_preimage, extend_apply' _ _ _ hy']
      exact mem_of_mem_nhds hV

/-- A simply connected set that contains the image of a loop along which the function `g` winds
once clockwise, so that `g (A t)` is a positive multiple of `exp (-t i) w t` with `0 < re (w t)`,
contains the image of a zero of `g`. -/
theorem exists_eq_zero_mem (hφ : IsOpenEmbedding φ) (hg : Continuous g)
    (hlim : Tendsto g (cocompact X) (𝓝 1)) {U : Set W} [SimplyConnectedSpace U] {A : ℝ → X}
    (hA : Continuous A) (hper : A (2 * π) = A 0) (hU : ∀ t, φ (A t) ∈ U) {w : ℝ → ℂ}
    (hw : Continuous w) (hwper : w (2 * π) = w 0) (hpos : ∀ t, 0 < (w t).re)
    (h : ∀ t, ∃ r : ℝ, 0 < r ∧ g (A t) = r * (Complex.exp ((-t : ℝ) * Complex.I) * w t)) :
    ∃ p, g p = 0 ∧ φ p ∈ U := by
  by_contra! h0
  have hne : ∀ x : U, extend φ g (fun _ => 1) (x : W) ≠ 0 := fun x hx => by
    by_cases hp : ∃ p, φ p = x
    · obtain ⟨p, hp⟩ := hp
      rw [← hp, hφ.injective.extend_apply] at hx
      exact h0 p hx (hp ▸ x.2)
    · rw [extend_apply' _ _ _ hp] at hx
      exact one_ne_zero hx
  let f : C(U, Circle) := ⟨_, continuous_nrm_comp
    ((continuous_extend_one hφ hg hlim).comp continuous_subtype_val) hne⟩
  let γ : Path (⟨_, hU 0⟩ : U) ⟨_, hU 0⟩ :=
    { toFun := fun t => ⟨_, hU (2 * π * (t : ℝ))⟩
      continuous_toFun := (hφ.continuous.comp (hA.comp (by fun_prop))).subtype_mk _
      source' := by simp
      target' := by simp [hper] }
  let Γ : C(I, ℝ) := ⟨fun t => -(2 * π * (t : ℝ)) + Complex.arg (w (2 * π * (t : ℝ))), by
      refine Continuous.add (by fun_prop) (continuous_iff_continuousAt.2 fun t => ?_)
      exact ContinuousAt.comp (f := fun t : I => w (2 * π * (t : ℝ)))
        (Complex.continuousAt_arg (Or.inl (hpos _))) (hw.comp (by fun_prop)).continuousAt⟩
  have hΓ : ∀ t, Circle.exp (Γ t) = (γ.map f.continuous) t := fun t => by
    obtain ⟨r, hr, e⟩ := h (2 * π * t)
    have hw0 : w (2 * π * t) ≠ 0 := fun h => by
      have h2 := hpos (2 * π * t)
      rw [h] at h2
      exact h2.false
    show Circle.exp (-(2 * π * (t : ℝ)) + Complex.arg _) =
      nrm (extend φ g (fun _ => 1) (φ (A (2 * π * t))))
    rw [hφ.injective.extend_apply, e, nrm_mul (by exact_mod_cast hr.ne')
      (mul_ne_zero (Complex.exp_ne_zero _) hw0), nrm_mul (Complex.exp_ne_zero _) hw0,
      Circle.exp_add, exp_arg_eq_nrm hw0]
    have e1 : nrm r = 1 := by
      apply Subtype.ext
      rw [coe_nrm (by exact_mod_cast hr.ne'), Complex.norm_real,
        Real.norm_of_nonneg hr.le, div_self (by exact_mod_cast hr.ne'), Circle.coe_one]
    have e2 : ∀ s : ℝ, nrm (Complex.exp (s * Complex.I)) = Circle.exp s := fun s => by
      apply Subtype.ext
      rw [coe_nrm (Complex.exp_ne_zero _), Complex.norm_exp_ofReal_mul_I,
        Complex.ofReal_one, div_one, Circle.coe_exp]
    rw [e1, e2, one_mul]
  have h1 := (Circle.fundamentalGroupEquiv_apply_eq_iff _ Γ hΓ 0).1 (by
    rw [Path.Homotopic.Quotient.eq.2 ((SimplyConnectedSpace.paths_homotopic γ (Path.refl _)).map f)]
    exact map_one _)
  simp [Γ, hwper] at h1

end TorusWinding

end
