import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Topology.Homotopy.Lifting

namespace Winding

open unitInterval Real

section Lift

/-- The continuous lift through `Circle.exp` of a loop in the circle, starting at `t₀`. -/
noncomputable def lift {x : Circle} (γ : Path x x) (t₀ : ℝ) (h : Circle.exp t₀ = x) : C(I, ℝ) :=
  Circle.isCoveringMap_exp.liftPath γ.toContinuousMap t₀ (by simp [h])

/-- The lift starts at `t₀`. -/
theorem lift_zero {x : Circle} (γ : Path x x) (t₀ : ℝ) (h : Circle.exp t₀ = x) :
    lift γ t₀ h 0 = t₀ :=
  Circle.isCoveringMap_exp.liftPath_zero ..

/-- The lift lies over the loop. -/
theorem exp_lift {x : Circle} (γ : Path x x) (t₀ : ℝ) (h : Circle.exp t₀ = x) (s : I) :
    Circle.exp (lift γ t₀ h s) = γ s :=
  congr_fun (Circle.isCoveringMap_exp.liftPath_lifts γ.toContinuousMap t₀ _) s

/-- Every map of the interval into the circle has a continuous lift through `Circle.exp`. -/
theorem exists_lift (γ : C(I, Circle)) : ∃ Γ : C(I, ℝ), ∀ s, Circle.exp (Γ s) = γ s := by
  obtain ⟨t₀, ht₀⟩ := Circle.exp_surjective (γ 0)
  exact ⟨Circle.isCoveringMap_exp.liftPath γ t₀ ht₀.symm,
    fun s => congr_fun (Circle.isCoveringMap_exp.liftPath_lifts γ t₀ ht₀.symm) s⟩

/-- Two lifts of one map of the interval into the circle have the same increment. -/
theorem sub_eq_of_lifts {γ : C(I, Circle)} {Γ₁ Γ₂ : C(I, ℝ)}
    (h₁ : ∀ s, Circle.exp (Γ₁ s) = γ s) (h₂ : ∀ s, Circle.exp (Γ₂ s) = γ s) :
    Γ₁ 1 - Γ₁ 0 = Γ₂ 1 - Γ₂ 0 := by
  obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 ((h₁ 0).trans (h₂ 0).symm)
  let Γ₃ : C(I, ℝ) := ⟨fun s => Γ₂ s + m * (2 * π), by fun_prop⟩
  have e : (Γ₁ : I → ℝ) = Γ₃ := by
    refine Circle.isCoveringMap_exp.eq_of_comp_eq Γ₁.continuous Γ₃.continuous ?_ 0 ?_
    · funext s
      simp [Γ₃, Circle.exp_add, h₁, h₂]
    · simp [Γ₃, hm]
  have e1 := congr_fun e 1
  have e0 := congr_fun e 0
  simp only [Γ₃, ContinuousMap.coe_mk] at e1 e0
  rw [e1, e0]
  ring

end Lift

section Wind

/-- Two integers whose products with `2 * π` agree are equal. -/
theorem int_eq_of_two_pi_mul {a b : ℤ} (h : 2 * π * a = 2 * π * b) : a = b := by
  have := mul_left_cancel₀ (by positivity : (2 * π : ℝ) ≠ 0) h
  exact_mod_cast this

/-- The winding number of a loop in the circle: the increment of its lift through `Circle.exp`,
divided by `2 * π`. -/
noncomputable def wind {x : Circle} (γ : Path x x) : ℤ :=
  round ((lift γ (Complex.arg x) (Circle.exp_arg x) 1 - Complex.arg x) / (2 * π))

/-- Every lift of a loop through `Circle.exp` increases by `2 * π` times its winding number. -/
theorem sub_eq_of_lift {x : Circle} (γ : Path x x) {Γ : C(I, ℝ)}
    (hΓ : ∀ s, Circle.exp (Γ s) = γ s) : Γ 1 - Γ 0 = 2 * π * wind γ := by
  rw [sub_eq_of_lifts (γ := γ.toContinuousMap) hΓ (exp_lift γ _ (Circle.exp_arg x))]
  have h0 : lift γ (Complex.arg x) (Circle.exp_arg x) 0 = Complex.arg x := lift_zero ..
  obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 ((exp_lift γ _ (Circle.exp_arg x) 1).trans
    ((γ.target.trans γ.source.symm).trans (exp_lift γ _ (Circle.exp_arg x) 0).symm))
  have hw : wind γ = m := by
    unfold wind
    rw [hm, h0, show (Complex.arg x + m * (2 * π) - Complex.arg x) / (2 * π) = m by
      field_simp; ring]
    exact round_intCast m
  rw [hw, hm]
  ring

/-- The lift from any starting point `t₀` ends at `t₀ + 2 * π * wind γ`. -/
theorem wind_spec {x : Circle} (γ : Path x x) :
    ∀ (t₀ : ℝ) (h : Circle.exp t₀ = x), lift γ t₀ h 1 = t₀ + 2 * π * wind γ := by
  intro t₀ h
  have := sub_eq_of_lift γ (exp_lift γ t₀ h)
  rw [lift_zero] at this
  linarith

/-- The winding number is additive on concatenation of loops. -/
theorem wind_trans {x : Circle} (γ δ : Path x x) : wind (γ.trans δ) = wind γ + wind δ := by
  obtain ⟨Γ, hΓ⟩ := exists_lift γ.toContinuousMap
  have h1 : Circle.exp (Γ 1) = x := (hΓ 1).trans γ.target
  let P : Path (Γ 0) (Γ 1) := ⟨Γ, rfl, rfl⟩
  let Q : Path (Γ 1) (lift δ (Γ 1) h1 1) := ⟨lift δ (Γ 1) h1, lift_zero .., rfl⟩
  have hPQ : ∀ s, Circle.exp ((P.trans Q).toContinuousMap s) = (γ.trans δ) s := by
    intro s
    change Circle.exp ((P.trans Q) s) = (γ.trans δ) s
    simp only [Path.trans_apply]
    split_ifs
    · exact hΓ _
    · exact exp_lift δ _ h1 _
  have e := sub_eq_of_lift (γ.trans δ) hPQ
  have eγ := sub_eq_of_lift γ hΓ
  have eδ := sub_eq_of_lift δ (exp_lift δ (Γ 1) h1)
  rw [lift_zero] at eδ
  have a1 : (P.trans Q).toContinuousMap 1 = lift δ (Γ 1) h1 1 := (P.trans Q).target
  have a0 : (P.trans Q).toContinuousMap 0 = Γ 0 := (P.trans Q).source
  rw [a1, a0] at e
  apply int_eq_of_two_pi_mul
  push_cast
  linarith

/-- Reversing a loop changes the sign of its winding number. -/
theorem wind_symm {x : Circle} (γ : Path x x) : wind γ.symm = - wind γ := by
  obtain ⟨Γ, hΓ⟩ := exists_lift γ.toContinuousMap
  let Δ : C(I, ℝ) := Γ.comp ⟨σ, continuous_symm⟩
  have hΔ : ∀ s, Circle.exp (Δ s) = γ.symm s := fun s => by
    simp [Δ, Path.symm_apply, hΓ]
  have e := sub_eq_of_lift γ.symm hΔ
  have eγ := sub_eq_of_lift γ hΓ
  simp only [Δ, ContinuousMap.comp_apply, ContinuousMap.coe_mk, symm_zero, symm_one] at e
  apply int_eq_of_two_pi_mul
  push_cast
  linarith

/-- The constant loop has winding number zero. -/
theorem wind_refl (x : Circle) : wind (Path.refl x) = 0 := by
  have e := sub_eq_of_lift (Path.refl x) (Γ := ContinuousMap.const I (Complex.arg x))
    (fun s => by simp [Circle.exp_arg])
  simp only [ContinuousMap.const_apply, sub_self] at e
  apply int_eq_of_two_pi_mul
  push_cast
  linarith

/-- Homotopic loops have the same winding number. -/
theorem wind_eq_of_homotopic {x : Circle} {γ δ : Path x x} (h : γ.Homotopic δ) :
    wind γ = wind δ := by
  have e := Circle.isCoveringMap_exp.liftPath_apply_one_eq_of_homotopicRel h (Complex.arg x)
    (by simp [Circle.exp_arg]) (by simp [Circle.exp_arg])
  change lift γ (Complex.arg x) (Circle.exp_arg x) 1 = lift δ (Complex.arg x) (Circle.exp_arg x) 1
    at e
  rw [wind_spec γ, wind_spec δ] at e
  apply int_eq_of_two_pi_mul
  linarith

/-- The loop at `x` that runs `n` times around the circle at constant speed:
`t ↦ x * Circle.exp (2 * π * n * t)`. -/
noncomputable def expLoop (n : ℤ) (x : Circle) : Path x x where
  toFun t := x * Circle.exp (2 * π * n * t)
  continuous_toFun := by fun_prop
  source' := by simp
  target' := by simp [Circle.exp_two_pi_mul_int]

/-- The values of `expLoop n x`. -/
theorem expLoop_apply (n : ℤ) (x : Circle) (t : I) :
    expLoop n x t = x * Circle.exp (2 * π * n * t) := rfl

/-- The loop `t ↦ x * Circle.exp (2 * π * n * t)` has winding number `n`. -/
theorem wind_expLoop (n : ℤ) (x : Circle) : wind (expLoop n x) = n := by
  let Γ : C(I, ℝ) := ⟨fun t => Complex.arg x + 2 * π * n * t, by fun_prop⟩
  have hΓ : ∀ s, Circle.exp (Γ s) = expLoop n x s := fun s => by
    simp [Γ, expLoop_apply, Circle.exp_add, Circle.exp_arg]
  have e := sub_eq_of_lift (expLoop n x) hΓ
  simp only [Γ, ContinuousMap.coe_mk, Set.Icc.coe_one, Set.Icc.coe_zero] at e
  apply int_eq_of_two_pi_mul
  linarith

/-- Loops with the same winding number are homotopic: the straight line between the two lifts,
pushed down to the circle. -/
theorem homotopic_of_wind_eq {x : Circle} {γ δ : Path x x} (h : wind γ = wind δ) :
    γ.Homotopic δ := by
  have hx : Circle.exp (Complex.arg x) = x := Circle.exp_arg x
  have e₂ : lift δ (Complex.arg x) hx 1 = lift γ (Complex.arg x) hx 1 := by
    rw [wind_spec γ, wind_spec δ, h]
  let P₁ : Path (Complex.arg x) (lift γ (Complex.arg x) hx 1) :=
    ⟨lift γ (Complex.arg x) hx, lift_zero .., rfl⟩
  let P₂ : Path (Complex.arg x) (lift γ (Complex.arg x) hx 1) :=
    ⟨lift δ (Complex.arg x) hx, lift_zero .., e₂⟩
  obtain ⟨F⟩ := SimplyConnectedSpace.paths_homotopic P₁ P₂
  have c₁ : Circle.exp.comp (lift γ (Complex.arg x) hx) = γ.toContinuousMap :=
    ContinuousMap.ext (exp_lift γ _ hx)
  have c₂ : Circle.exp.comp (lift δ (Complex.arg x) hx) = δ.toContinuousMap :=
    ContinuousMap.ext (exp_lift δ _ hx)
  have G : (Circle.exp.comp (lift γ (Complex.arg x) hx)).HomotopicRel
      (Circle.exp.comp (lift δ (Complex.arg x) hx)) {0, 1} :=
    ⟨F.compContinuousMap Circle.exp⟩
  rw [c₁, c₂] at G
  exact G

/-- Two loops at one point of the circle that are nowhere antipodal have the same winding
number. -/
theorem wind_eq_of_ne_neg {x : Circle} {γ δ : Path x x} (h : ∀ t, (γ t : ℂ) ≠ -(δ t : ℂ)) :
    wind γ = wind δ := by
  have hslit : ∀ s, ((γ s * (δ s)⁻¹ : Circle) : ℂ) ∈ Complex.slitPlane := by
    intro s
    rw [Complex.mem_slitPlane_iff_arg]
    refine ⟨fun hπ => h s ?_, Circle.coe_ne_zero _⟩
    have hm : γ s * (δ s)⁻¹ = -1 := by
      rw [← Circle.exp_arg (γ s * (δ s)⁻¹), hπ]
      apply Circle.coe_injective
      rw [Circle.coe_exp, Circle.coe_neg, Circle.coe_one]
      exact Complex.exp_pi_mul_I
    have hm' := congrArg (fun z : Circle => (z : ℂ)) hm
    simp only [Circle.coe_mul, Circle.coe_inv, Circle.coe_neg, Circle.coe_one] at hm'
    have hd := Circle.coe_ne_zero (δ s)
    field_simp at hm'
    linear_combination hm'
  obtain ⟨Γδ, hδ⟩ := exists_lift δ.toContinuousMap
  have hq : Continuous fun s => ((γ s * (δ s)⁻¹ : Circle) : ℂ) := by fun_prop
  have hc : Continuous fun s => Complex.arg ((γ s * (δ s)⁻¹ : Circle) : ℂ) :=
    continuous_iff_continuousAt.2 fun s =>
      ContinuousAt.comp (g := Complex.arg) (f := fun s => ((γ s * (δ s)⁻¹ : Circle) : ℂ))
        (Complex.continuousAt_arg (hslit s)) hq.continuousAt
  let Γ : C(I, ℝ) := ⟨fun s => Complex.arg ((γ s * (δ s)⁻¹ : Circle) : ℂ) + Γδ s, by fun_prop⟩
  have hΓ : ∀ s, Circle.exp (Γ s) = γ s := fun s => by
    simp only [Γ, ContinuousMap.coe_mk, Circle.exp_add, Circle.exp_arg]
    rw [show Circle.exp (Γδ s) = δ s from hδ s]
    group
  have e := sub_eq_of_lift γ hΓ
  have eδ := sub_eq_of_lift δ hδ
  simp only [Γ, ContinuousMap.coe_mk, Path.source, Path.target, mul_inv_cancel, Circle.coe_one,
    Complex.arg_one] at e
  apply int_eq_of_two_pi_mul
  linarith

end Wind

section WindC

/-- The map `x ↦ P x / ‖P x‖` into the circle, for a continuous map `P` into `ℂ` that never
vanishes. -/
noncomputable def normC {X : Type*} [TopologicalSpace X] (P : C(X, ℂ)) (hP : ∀ x, P x ≠ 0) :
    C(X, Circle) where
  toFun x := ⟨P x / (‖P x‖ : ℂ), mem_sphere_zero_iff_norm.2 <| by
    rw [norm_div, Complex.norm_real, norm_norm, div_self (norm_ne_zero_iff.mpr (hP x))]⟩
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    refine P.continuous.div (Complex.continuous_ofReal.comp P.continuous.norm) fun x => ?_
    exact_mod_cast norm_ne_zero_iff.mpr (hP x)

/-- The complex value of `normC P hP x` is `P x / ‖P x‖`. -/
theorem coe_normC {X : Type*} [TopologicalSpace X] (P : C(X, ℂ)) (hP : ∀ x, P x ≠ 0) (x : X) :
    (normC P hP x : ℂ) = P x / (‖P x‖ : ℂ) := rfl

/-- The winding number of a map `P` into `ℂ` that never vanishes along a loop `γ` of its domain:
the winding number of `t ↦ P (γ t) / ‖P (γ t)‖` as a loop in the circle. -/
noncomputable def windC {X : Type*} [TopologicalSpace X] (P : C(X, ℂ)) (hP : ∀ x, P x ≠ 0)
    {x₀ : X} (γ : Path x₀ x₀) : ℤ :=
  wind (γ.map (normC P hP).continuous)

/-- `windC` is additive on concatenation of loops. -/
theorem windC_trans {X : Type*} [TopologicalSpace X] (P : C(X, ℂ)) (hP : ∀ x, P x ≠ 0)
    {x₀ : X} (γ δ : Path x₀ x₀) : windC P hP (γ.trans δ) = windC P hP γ + windC P hP δ := by
  unfold windC
  rw [Path.map_trans, wind_trans]

/-- `windC` is invariant under homotopy of the loop in the domain. -/
theorem windC_eq_of_homotopic {X : Type*} [TopologicalSpace X] (P : C(X, ℂ))
    (hP : ∀ x, P x ≠ 0) {x₀ : X} {γ δ : Path x₀ x₀} (h : γ.Homotopic δ) :
    windC P hP γ = windC P hP δ :=
  wind_eq_of_homotopic (h.map (normC P hP))

end WindC

end Winding
