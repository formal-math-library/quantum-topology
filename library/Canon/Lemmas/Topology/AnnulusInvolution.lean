/-
Free involutions of an annulus which preserve its circles.
-/
import Canon.Lemmas.Topology.CircleInvolution

/-!
# Free involutions of an annulus which preserve its circles

Let `B` be an open embedding of the annulus `(-δ, δ) × S¹` in a space `X`, and let `τ` be a
continuous involution of `X` without fixed points which maps each circle `B ({s} × S¹)` to
itself.  In the coordinates of the annulus, `τ` is `(s, z) ↦ (s, ψ_s z)` for fixed-point-free
involutions `ψ_s` of the circle, and the fibres of `z ↦ z * ψ_s z` are the orbits of `ψ_s`
(`Circle.mul_apply_eq_mul_apply_iff`).  Hence the map `B (s, z) ↦ exp s * (z * ψ_s z)` to the
complex plane is continuous on the annulus and identifies exactly the pairs of points of the
annulus exchanged by `τ`: the quotient of the annulus by `τ` embeds in the plane.

## Main results

* `Circle.exists_continuousOn_eq_iff_of_annulus`: the map of the annulus to the plane whose
  fibres are the orbits of the involution.
-/

open Set Filter Topology

namespace Circle

variable {X : Type*} [TopologicalSpace X]

/-- **The quotient of an annulus by a free involution preserving its circles embeds in the
plane.**  Let `B` be continuous, injective and open on the annulus `|s| < δ` of `ℝ × S¹`, with
values in a space `X`, and let `τ` be a continuous involution of `X` without fixed points which
maps each point `B (s, z)` of the image to a point `B (s, z')` of the same circle.  Then there is
a complex function, continuous on the image of the annulus, which takes the same value at two
points of the image exactly when they are equal or exchanged by `τ`. -/
theorem exists_continuousOn_eq_iff_of_annulus {τ : X → X} (hτ : Continuous τ)
    (hinv : ∀ x, τ (τ x) = x) (hfree : ∀ x, τ x ≠ x) {δ : ℝ} {B : ℝ × Circle → X}
    (hBc : ContinuousOn B {p | |p.1| < δ}) (hBi : InjOn B {p | |p.1| < δ})
    (hBo : ∀ p : ℝ × Circle, |p.1| < δ → ∀ N ∈ 𝓝 p, B '' N ∈ 𝓝 (B p))
    (hBτ : ∀ p : ℝ × Circle, |p.1| < δ → ∃ z, τ (B p) = B (p.1, z)) :
    ∃ Φ : X → ℂ, ContinuousOn Φ (B '' {p | |p.1| < δ}) ∧
      ∀ x ∈ B '' {p | |p.1| < δ}, ∀ y ∈ B '' {p | |p.1| < δ}, (Φ x = Φ y ↔ y = x ∨ y = τ x) := by
  classical
  set Ω : Set (ℝ × Circle) := {p | |p.1| < δ} with hΩ
  have hΩo : IsOpen Ω := isOpen_lt (continuous_abs.comp continuous_fst) continuous_const
  -- the annulus coordinates, as a partial homeomorphism
  let e₀ : PartialEquiv (ℝ × Circle) X := hBi.toPartialEquiv B Ω
  have ho : IsOpenMap (e₀.source.domRestrict e₀) := by
    refine IsOpenMap.of_nhds_le fun a N hN => ?_
    rw [Filter.mem_map, nhds_subtype_eq_comap, Filter.mem_comap] at hN
    obtain ⟨N', hN', hsub⟩ := hN
    have h1 : B '' (N' ∩ Ω) ∈ 𝓝 (B a.1) :=
      hBo a.1 a.2 _ (Filter.inter_mem hN' (hΩo.mem_nhds a.2))
    refine Filter.mem_of_superset h1 ?_
    rintro _ ⟨q, ⟨hqN, hqΩ⟩, rfl⟩
    exact hsub (show (⟨q, hqΩ⟩ : Ω).1 ∈ N' from hqN)
  let e : OpenPartialHomeomorph (ℝ × Circle) X :=
    OpenPartialHomeomorph.ofContinuousOpenRestrict e₀ hBc ho hΩo
  have hes : e.source = Ω := rfl
  have het : e.target = B '' Ω := rfl
  have heB : ∀ p, e p = B p := fun p => rfl
  -- the involution in the coordinates of the annulus
  let T : ℝ × Circle → ℝ × Circle := fun p => e.symm (τ (e p))
  have hτmem : ∀ p ∈ Ω, τ (B p) ∈ B '' Ω := by
    intro p hp
    obtain ⟨z, hz⟩ := hBτ p hp
    exact ⟨(p.1, z), hp, hz.symm⟩
  have hT : ∀ p ∈ Ω, T p ∈ Ω ∧ B (T p) = τ (B p) := by
    intro p hp
    have h1 : τ (e p) ∈ e.target := hτmem p hp
    exact ⟨e.map_target h1, e.right_inv h1⟩
  have hT1 : ∀ p ∈ Ω, (T p).1 = p.1 := by
    intro p hp
    obtain ⟨z, hz⟩ := hBτ p hp
    have h2 : T p = (p.1, z) := by
      show e.symm (τ (e p)) = (p.1, z)
      rw [heB, hz]
      exact e.left_inv (show (p.1, z) ∈ Ω from hp)
    rw [h2]
  have hTc : ContinuousOn T Ω := by
    have h1 : ContinuousOn (fun p => τ (e p)) Ω := hτ.comp_continuousOn e.continuousOn
    exact e.continuousOn_symm.comp h1 fun p hp => hτmem p hp
  let ψ : ℝ → Circle → Circle := fun s z => (T (s, z)).2
  have hTψ : ∀ s z, |s| < δ → T (s, z) = (s, ψ s z) := by
    intro s z hs
    exact Prod.ext (hT1 (s, z) hs) rfl
  have hψB : ∀ s z, |s| < δ → B (s, ψ s z) = τ (B (s, z)) := by
    intro s z hs
    rw [← hTψ s z hs]
    exact (hT (s, z) hs).2
  have hψinv : ∀ s z, |s| < δ → ψ s (ψ s z) = z := by
    intro s z hs
    have h1 : B (s, ψ s (ψ s z)) = B (s, z) := by
      rw [hψB s _ hs, hψB s z hs, hinv]
    exact congrArg Prod.snd (hBi (show (s, ψ s (ψ s z)) ∈ Ω from hs) (show (s, z) ∈ Ω from hs) h1)
  have hψfree : ∀ s z, |s| < δ → ψ s z ≠ z := by
    intro s z hs h
    have := hψB s z hs
    rw [h] at this
    exact hfree _ this.symm
  have hψc : ∀ s, |s| < δ → Continuous (ψ s) := by
    intro s hs
    have h1 : Continuous fun z : Circle => T (s, z) :=
      continuousOn_univ.1 (hTc.comp (Continuous.prodMk_right s).continuousOn
        fun z _ => show (s, z) ∈ Ω from hs)
    exact continuous_snd.comp h1
  -- the map to the plane, in the coordinates of the annulus
  let Ψ : ℝ × Circle → ℂ := fun p => (Real.exp p.1 : ℂ) * ((p.2 : ℂ) * ((T p).2 : ℂ))
  have hΨc : ContinuousOn Ψ Ω := by
    have h1 : ContinuousOn (fun p : ℝ × Circle => (Real.exp p.1 : ℂ)) Ω :=
      (Complex.continuous_ofReal.comp (Real.continuous_exp.comp continuous_fst)).continuousOn
    have h2 : ContinuousOn (fun p : ℝ × Circle => (p.2 : ℂ)) Ω :=
      (continuous_subtype_val.comp continuous_snd).continuousOn
    have h3 : ContinuousOn (fun p : ℝ × Circle => ((T p).2 : ℂ)) Ω :=
      (continuous_subtype_val.comp continuous_snd).comp_continuousOn hTc
    exact h1.mul (h2.mul h3)
  have hΨnorm : ∀ p, ‖Ψ p‖ = Real.exp p.1 := by
    intro p
    show ‖(Real.exp p.1 : ℂ) * ((p.2 : ℂ) * ((T p).2 : ℂ))‖ = _
    rw [norm_mul, norm_mul, Circle.norm_coe, Circle.norm_coe, mul_one, mul_one,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  have hΨ : ∀ p ∈ Ω, ∀ q ∈ Ω, (Ψ p = Ψ q ↔ q = p ∨ q = T p) := by
    rintro ⟨s, z⟩ hp ⟨s', z'⟩ hq
    have hs : |s| < δ := hp
    have hs' : |s'| < δ := hq
    let σ : Circle ≃ₜ Circle :=
      { toFun := ψ s
        invFun := ψ s
        left_inv := fun w => hψinv s w hs
        right_inv := fun w => hψinv s w hs
        continuous_toFun := hψc s hs
        continuous_invFun := hψc s hs }
    have hσ : ∀ w, σ w = ψ s w := fun w => rfl
    have key := Circle.mul_apply_eq_mul_apply_iff σ (fun w => hψinv s w hs)
      (fun w => hψfree s w hs) (z := z) (w := z')
    constructor
    · intro h
      have h1 : s = s' := by
        have := congrArg norm h
        rw [hΨnorm, hΨnorm] at this
        exact Real.exp_injective this
      subst h1
      have h2 : ((z * σ z : Circle) : ℂ) = ((z' * σ z' : Circle) : ℂ) := by
        have h3 : (Real.exp s : ℂ) ≠ 0 := by
          exact_mod_cast (Real.exp_pos s).ne'
        have h4 : (Real.exp s : ℂ) * ((z : ℂ) * ((T (s, z)).2 : ℂ)) =
            (Real.exp s : ℂ) * ((z' : ℂ) * ((T (s, z')).2 : ℂ)) := h
        have h5 := mul_left_cancel₀ h3 h4
        rw [Circle.coe_mul, Circle.coe_mul]
        exact h5
      rcases key.1 (Circle.ext h2) with h6 | h6
      · left
        rw [h6]
      · right
        rw [h6, hTψ s z hs]
        rfl
    · rintro (h | h)
      · rw [h]
      · rw [hTψ s z hs] at h
        obtain ⟨h1, h2⟩ := Prod.mk.inj h
        subst h1
        have h3 : z' = σ z := h2
        have h4 : z * σ z = z' * σ z' := key.2 (Or.inr h3)
        show (Real.exp s' : ℂ) * ((z : ℂ) * ((T (s', z)).2 : ℂ)) =
          (Real.exp s' : ℂ) * ((z' : ℂ) * ((T (s', z')).2 : ℂ))
        have h5 : ((z * σ z : Circle) : ℂ) = ((z' * σ z' : Circle) : ℂ) := by rw [h4]
        rw [Circle.coe_mul, Circle.coe_mul] at h5
        exact congrArg _ h5
  refine ⟨fun x => Ψ (e.symm x), ?_, ?_⟩
  · exact hΨc.comp e.continuousOn_symm fun x hx => e.map_target hx
  · rintro _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩
    have hp' : e.symm (B p) = p := e.left_inv hp
    have hq' : e.symm (B q) = q := e.left_inv hq
    show Ψ (e.symm (B p)) = Ψ (e.symm (B q)) ↔ _
    rw [hp', hq', hΨ p hp q hq]
    constructor
    · rintro (h | h)
      · left
        rw [h]
      · right
        rw [h, (hT p hp).2]
    · rintro (h | h)
      · left
        exact hBi hq hp h
      · right
        rw [← (hT p hp).2] at h
        exact hBi hq (hT p hp).1 h

end Circle
