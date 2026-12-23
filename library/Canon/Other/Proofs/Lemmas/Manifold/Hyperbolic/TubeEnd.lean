import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.PeripheralInjective
import Canon.Other.Proofs.Lemmas.Manifold.Tube.Exterior
import Canon.Other.Proofs.Lemmas.Topology.InjectiveUnion
import Mathlib.Topology.LocalAtTarget

/-!
# The end of the complement of a knot at a tube

A tube less its core is a torus end of the complement of the core. When that complement is
hyperbolic of finite volume the boundary torus of the tube is therefore π₁-injective in it.

## Main results

* `Canon.IsTube.exists_torusEnd`
* `Canon.IsTube.injective_map_torusInCompl`
-/

noncomputable section

open Set Topology

namespace Canon

variable {X : Type*} [TopologicalSpace X] [T2Space X] {τ : SolidTorus → X}

/-- A tube less its core is a torus end of the complement of the core, starting at the boundary
torus; outside its part below height one lies only the exterior. -/
theorem IsTube.exists_torusEnd (hτ : IsTube τ) :
    ∃ e : C(Torus × Ioc (0 : ℝ) 1, ↥(tubeCore τ)ᶜ), IsClosedEmbedding e ∧
      IsOpen (e '' {x | (x.2 : ℝ) < 1}) ∧ (∀ p, e (p, ⟨1, by norm_num⟩) = hτ.torusInCompl p) ∧
      (∀ x, (e x : X) ∈ range τ) ∧
      e '' {x | (x.2 : ℝ) < 1} = Subtype.val ⁻¹' (knotExterior τ)ᶜ := by
  have hcore : ∀ q : SolidTorus, τ q ∈ tubeCore τ ↔ (q.2 : ℂ) = 0 := fun q => by
    refine ⟨?_, fun h => ⟨q.1, congrArg τ (Prod.ext rfl (Subtype.ext h.symm))⟩⟩
    rintro ⟨z, hz⟩
    rw [← hτ.isEmbedding.injective hz]
    rfl
  let j : Torus × Ioc (0 : ℝ) 1 → SolidTorus := fun x =>
    (x.1.1, ⟨((x.2 : ℝ) : ℂ) * x.1.2, by
      rw [mem_closedBall_zero_iff, norm_mul, Circle.norm_coe, mul_one, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos x.2.2.1]
      exact x.2.2.2⟩)
  have hn : ∀ x : Torus × Ioc (0 : ℝ) 1, ‖((j x).2 : ℂ)‖ = x.2 := fun x => by
    simp [j, Circle.norm_coe, abs_of_pos x.2.2.1]
  have hmem : ∀ x, τ (j x) ∈ (tubeCore τ)ᶜ := fun x h => by
    have := hn x
    rw [(hcore _).1 h, norm_zero] at this
    exact x.2.2.1.ne this
  have hjc : Continuous j := by fun_prop
  let g : ↥((τ : SolidTorus → X) ⁻¹' (tubeCore τ)ᶜ) → Torus × Ioc (0 : ℝ) 1 := fun q =>
    ((q.1.1, ⟨(q.1.2 : ℂ) / ‖(q.1.2 : ℂ)‖, mem_sphere_zero_iff_norm.2 (by
        rw [norm_div, Complex.norm_real, norm_norm,
          div_self (norm_ne_zero_iff.2 fun h => q.2 ((hcore _).2 h))])⟩),
      ⟨‖(q.1.2 : ℂ)‖, norm_pos_iff.2 fun h => q.2 ((hcore _).2 h),
        mem_closedBall_zero_iff.1 q.1.2.2⟩)
  let φ : Torus × Ioc (0 : ℝ) 1 ≃ₜ ↥((τ : SolidTorus → X) ⁻¹' (tubeCore τ)ᶜ) :=
    { toFun := fun x => ⟨j x, hmem x⟩
      invFun := g
      left_inv := fun x => by
        refine Prod.ext (Prod.ext rfl (Subtype.ext ?_)) (Subtype.ext (hn x))
        show ((j x).2 : ℂ) / ‖((j x).2 : ℂ)‖ = x.1.2
        rw [hn]
        exact mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.2 x.2.2.1.ne')
      right_inv := fun q => Subtype.ext (Prod.ext rfl (Subtype.ext
        (mul_div_cancel₀ _ (Complex.ofReal_ne_zero.2
          (norm_ne_zero_iff.2 fun h => q.2 ((hcore _).2 h))))))
      continuous_toFun := hjc.subtype_mk _
      continuous_invFun := by
        refine Continuous.prodMk (Continuous.prodMk (by fun_prop) (Continuous.subtype_mk ?_ _))
          (Continuous.subtype_mk (by fun_prop) _)
        refine Continuous.div (by fun_prop) (by fun_prop) fun q => ?_
        exact Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 fun h => q.2 ((hcore _).2 h)) }
  have hcl := (hτ.isEmbedding.continuous.isClosedEmbedding hτ.isEmbedding.injective)
  let e : C(Torus × Ioc (0 : ℝ) 1, ↥(tubeCore τ)ᶜ) :=
    ⟨fun x => ⟨τ (j x), hmem x⟩, (hτ.isEmbedding.continuous.comp hjc).subtype_mk _⟩
  have h : e '' {x | (x.2 : ℝ) < 1} = Subtype.val ⁻¹' (knotExterior τ)ᶜ := by
    ext y
    simp only [tubeExterior, iUnion_const, compl_compl, mem_preimage]
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨j x, show ‖((j x).2 : ℂ)‖ < 1 from (hn x).trans_lt hx, rfl⟩
    · rintro ⟨q, hq, hqy⟩
      have hq' : q ∈ (τ : SolidTorus → X) ⁻¹' (tubeCore τ)ᶜ := fun h => y.2 (hqy ▸ h)
      obtain ⟨x, hx⟩ := φ.surjective ⟨q, hq'⟩
      have hjx : j x = q := congrArg Subtype.val hx
      refine ⟨x, ?_, Subtype.ext ((congrArg τ hjx).trans hqy)⟩
      show (x.2 : ℝ) < 1
      rw [← hn x, hjx]
      exact hq
  refine ⟨e, (hcl.restrictPreimage _).comp φ.isClosedEmbedding, ?_, fun p => Subtype.ext ?_,
    fun x => mem_range_self _, h⟩
  · rw [h]
    exact hτ.isClosed_knotExterior.isOpen_compl.preimage continuous_subtype_val
  · refine congrArg τ (Prod.ext rfl (Subtype.ext ?_))
    show ((1 : ℝ) : ℂ) * p.2 = p.2
    rw [Complex.ofReal_one, one_mul]

/-- The boundary torus of a tube is π₁-injective in a hyperbolic complement of finite volume. -/
theorem IsTube.injective_map_torusInCompl (hτ : IsTube τ) {v : ℝ}
    (hv : HasHyperbolicVolume ↥(tubeCore τ)ᶜ v) (p : Torus) :
    Function.Injective (FundamentalGroup.map hτ.torusInCompl p) := by
  obtain ⟨e, he, ho, hone, -⟩ := hτ.exists_torusEnd
  let i : C(Torus, Torus × Ioc (0 : ℝ) 1) := ⟨fun q => (q, ⟨1, by norm_num⟩), by fun_prop⟩
  have hi : Function.Injective (FundamentalGroup.map i p) :=
    fundamentalGroup_map_injective_of_comp (g := ⟨Prod.fst, continuous_fst⟩)
      (fundamentalGroup_map_id_injective p)
  rw [show hτ.torusInCompl = e.comp i from ContinuousMap.ext fun q => (hone q).symm]
  rw [fundamentalGroup_map_injective_iff] at hi ⊢
  intro q hq
  refine hi q ((fundamentalGroup_map_injective_iff e (i p)).1
    (hv.injective_fundamentalGroupMap_torusEnd he ho (i p)) _ ?_)
  rw [← Path.Homotopic.Quotient.map_comp]
  exact hq

end Canon

end
