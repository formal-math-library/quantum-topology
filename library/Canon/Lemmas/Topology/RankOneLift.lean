/-
Continuous square roots of matrices of rank one.
-/
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Topology.Homotopy.Lifting

/-!
# Square roots of matrices of rank one

A continuous family of matrices `v vᵀ`, `v ≠ 0`, over a simply connected, locally path connected
space comes from a continuous family of vectors, since `v ↦ v vᵀ` is a two-sheeted covering.

## Main results

* `exists_continuous_forall_eq_mul_mul`: the lift.
-/

open Set Topology

noncomputable section

variable {ι : Type*}

/-- A continuous family of matrices `v vᵀ` with `v ≠ 0` over a simply connected, locally path
connected space comes from a continuous family of vectors `v`. -/
theorem exists_continuous_forall_eq_mul_mul {A : Type*} [TopologicalSpace A]
    [SimplyConnectedSpace A] [LocallyPathConnectedSpace A] {P : A → ι → ι → ℝ} (hP : Continuous P)
    (h : ∀ z, ∃ v : ι → ℝ, v ≠ 0 ∧ ∀ a b, P z a b = v a * v b) :
    ∃ ψ : A → ι → ℝ, Continuous ψ ∧ ∀ z a b, P z a b = ψ z a * ψ z b := by
  let Y := {Q : ι → ι → ℝ // ∃ v : ι → ℝ, v ≠ 0 ∧ ∀ a b, Q a b = v a * v b}
  let p : {v : ι → ℝ // v ≠ 0} → Y := fun v => ⟨fun a b => v.1 a * v.1 b, v.1, v.2, fun _ _ => rfl⟩
  have hp : Continuous p :=
    (continuous_pi fun a => continuous_pi fun b =>
      ((continuous_apply a).comp continuous_subtype_val).mul
        ((continuous_apply b).comp continuous_subtype_val)).subtype_mk _
  have hcov : IsCoveringMap p := fun Q => by
    obtain ⟨v, hv, hQ⟩ := Q.2
    obtain ⟨a, ha⟩ : ∃ a, v a ≠ 0 := by
      by_contra! h0
      exact hv (funext h0)
    have hU : IsOpen {R : Y | 0 < R.1 a a} :=
      isOpen_lt continuous_const ((continuous_apply a).comp ((continuous_apply a).comp
        continuous_subtype_val))
    set U := {R : Y | 0 < R.1 a a}
    have hsign : Continuous fun w : p ⁻¹' U => decide (0 < w.1.1 a) := by
      rw [continuous_discrete_rng]
      have hc : Continuous fun w : p ⁻¹' U => w.1.1 a :=
        (continuous_apply a).comp (continuous_subtype_val.comp continuous_subtype_val)
      have hne : ∀ w : p ⁻¹' U, w.1.1 a ≠ 0 := fun w h0 => by
        have : 0 < w.1.1 a * w.1.1 a := w.2
        simp [h0] at this
      intro b
      cases b
      · rw [show (fun w : p ⁻¹' U => decide (0 < w.1.1 a)) ⁻¹' {false} = {w | w.1.1 a < 0} by
          ext w
          simp only [mem_preimage, mem_singleton_iff, decide_eq_false_iff_not, not_lt, mem_ofPred]
          exact ⟨fun h => lt_of_le_of_ne h (hne w), le_of_lt⟩]
        exact isOpen_lt hc continuous_const
      · rw [show (fun w : p ⁻¹' U => decide (0 < w.1.1 a)) ⁻¹' {true} = {w | 0 < w.1.1 a} by
          ext w; simp]
        exact isOpen_lt continuous_const hc
    let sec : U × Bool → ι → ℝ := fun q c =>
      (if q.2 then 1 else -1) * (q.1.1.1 a c / Real.sqrt (q.1.1.1 a a))
    have hsec : ∀ q : U × Bool, sec q ≠ 0 ∧ ∀ c e, sec q c * sec q e = q.1.1.1 c e := fun q => by
      obtain ⟨⟨⟨R, w, hw, hR⟩, hRa⟩, b⟩ := q
      have hRa' : (0 : ℝ) < R a a := hRa
      have hs : Real.sqrt (R a a) ≠ 0 := (Real.sqrt_pos.2 hRa').ne'
      refine ⟨fun h0 => ?_, fun c e => ?_⟩
      · have := congrFun h0 a
        cases b <;> simp [sec, hs] at this
      · have hsq := Real.mul_self_sqrt hRa'.le
        have hne : R a a ≠ 0 := hRa'.ne'
        cases b <;> simp only [sec, if_true, Bool.false_eq_true, if_false] <;>
          field_simp <;> rw [sq, hsq] <;> simp only [hR] <;> ring
    have hfib : ∀ q : U × Bool, p ⟨sec q, (hsec q).1⟩ = q.1.1 :=
      fun q => Subtype.ext (funext fun c => funext fun e => (hsec q).2 c e)
    let H : p ⁻¹' U ≃ₜ U × Bool :=
      { toFun := fun w => (⟨p w.1, w.2⟩, decide (0 < w.1.1 a))
        invFun := fun q => ⟨⟨sec q, (hsec q).1⟩, by rw [mem_preimage, hfib q]; exact q.1.2⟩
        left_inv := fun w => Subtype.ext (Subtype.ext (funext fun c => by
          obtain ⟨⟨w, hw0⟩, hw⟩ := w
          have hne : w a ≠ 0 := fun h0 => by
            have : 0 < w a * w a := hw
            simp [h0] at this
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · simp [sec, p, hlt.not_gt, Real.sqrt_mul_self_eq_abs, abs_of_neg hlt]
            field_simp
          · simp [sec, p, hgt, Real.sqrt_mul_self hgt.le]
            field_simp))
        right_inv := fun q => by
          refine Prod.ext (Subtype.ext (hfib q)) ?_
          obtain ⟨⟨R, hRa⟩, b⟩ := q
          have hRa' : (0 : ℝ) < R.1 a a := hRa
          have hs : 0 < R.1 a a / Real.sqrt (R.1 a a) := div_pos hRa' (Real.sqrt_pos.2 hRa')
          cases b <;> simp [sec, hRa']
        continuous_toFun := ((hp.comp continuous_subtype_val).subtype_mk _).prodMk hsign
        continuous_invFun := by
          refine ((continuous_pi fun c => ?_).subtype_mk _).subtype_mk _
          have h1 : ∀ c, Continuous fun q : U × Bool => q.1.1.1 a c := fun c =>
            (continuous_apply c).comp ((continuous_apply a).comp
              (continuous_subtype_val.comp (continuous_subtype_val.comp continuous_fst)))
          exact ((continuous_of_discreteTopology
            (f := fun b : Bool => if b then (1 : ℝ) else -1)).comp continuous_snd).mul
              ((h1 c).div (Real.continuous_sqrt.comp (h1 a))
                fun q => (Real.sqrt_pos.2 q.1.2).ne') }
    have hQU : Q ∈ U := by
      show 0 < Q.1 a a
      rw [hQ]
      exact mul_self_pos.2 ha
    exact IsEvenlyCovered.to_isEvenlyCovered_preimage (I := Bool)
      ⟨inferInstance, U, hQU, hU, hU.preimage hp, H, fun _ => rfl⟩
  let g : C(A, Y) := ⟨fun z => ⟨P z, h z⟩, hP.subtype_mk _⟩
  obtain ⟨z₀⟩ := (inferInstance : Nonempty A)
  obtain ⟨v₀, hv₀, hPv⟩ := h z₀
  obtain ⟨F, ⟨-, hF⟩, -⟩ := hcov.existsUnique_continuousMap_lifts g z₀ ⟨v₀, hv₀⟩
    (Subtype.ext (funext fun a => funext fun b => (hPv a b).symm))
  exact ⟨fun z => (F z).1, continuous_subtype_val.comp F.continuous,
    fun z a b => (congrFun (congrFun (congrArg Subtype.val (congrFun hF z)) a) b).symm⟩
