/-
The propagator kernel of the flat bundle with eight elements along the fibres.
-/
import Canon.Lemmas.Gauge.AxelrodSinger.Kernel.LocalKernel
import Canon.Lemmas.Manifold.DeRhamHomotopy
import Canon.Lemmas.StatementNotions.AxelrodSinger.Counterexample.FibreSum

/-!
# The kernel along the fibres of a Berger metric

For the group with eight elements the propagator kernel along a fibre `e^{iθ} x` is a function of
class `C¹` of the angle on the closed interval from `0` to `π / 2`, with the same value at both
ends.

* `StatementNotions.Berger.exists_fibreFunction`.

This file contains lemmas and auxiliary definitions only.
-/

open Metric Module Set MulOpposite Filter Gauge Gauge.AxelrodSinger
open scoped Quaternion Manifold ContDiff Topology

noncomputable section

namespace StatementNotions.Berger

attribute [local instance] Quaternion.fact_finrank_eq_three_add_one
  Quaternion.lieGroup_infty_unitSphere Quaternion.lieGroup_three_unitSphere

section Family

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless] {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]
  [IsManifold I' ∞ N] {k : ℕ}

/-- A form along a smooth family of maps, on the images of fixed vectors, depends smoothly on the
parameter. -/
theorem contDiffAt_family {Φ : M × ℝ → N} (hΦ : ContMDiff (I.prod 𝓘(ℝ)) I' ∞ Φ)
    {η : (y : N) → TangentSpace I' y [⋀^Fin k]→L[ℝ] ℝ} {x : M} {θ₀ : ℝ}
    (hη : ContDiffWithinAt ℝ ∞ (Manifold.formInChartB I' (Φ (x, θ₀)) η) (range I')
      (extChartAt I' (Φ (x, θ₀)) (Φ (x, θ₀)))) (v : Fin k → TangentSpace I x) :
    ContDiffAt ℝ ∞ (fun θ => η (Φ (x, θ)) fun i => mfderiv I I' (fun y => Φ (y, θ)) x (v i))
      θ₀ := by
  have h1 := Manifold.contDiffWithinAt_formInChart_pullback (I := I.prod 𝓘(ℝ)) (x := (x, θ₀))
    (Eventually.of_forall fun y => hΦ y) hη
  rw [ModelWithCorners.Boundaryless.range_eq_univ, contDiffWithinAt_univ] at h1
  have h2 : extChartAt (I.prod 𝓘(ℝ)) (x, θ₀) (x, θ₀) = (extChartAt I x x, θ₀) := by
    rw [Manifold.extChartAt_cylinder]
    rfl
  rw [h2] at h1
  have h3 : ContDiffAt ℝ ∞ (fun θ : ℝ => (extChartAt I x x, θ)) θ₀ :=
    contDiffAt_const.prodMk contDiffAt_id
  refine ((ContinuousAlternatingMap.apply ℝ (E × ℝ) ℝ fun i =>
    ((v i, 0) : E × ℝ)).contDiff.contDiffAt.comp θ₀ (h1.comp θ₀ h3)).congr_of_eventuallyEq
      (Eventually.of_forall fun θ => ?_)
  show _ = Manifold.formInChartB (I.prod 𝓘(ℝ)) (x, θ₀)
    (Manifold.pullback (I.prod 𝓘(ℝ)) I' Φ η) (extChartAt I x x, θ) _
  rw [Manifold.formInChartB_cylinder_self]
  refine Eq.trans ?_ (Manifold.pullback_slice_apply (Manifold.pullback (I.prod 𝓘(ℝ)) I' Φ η) θ x v)
  refine congrArg (fun α : (y : M) → TangentSpace I y [⋀^Fin k]→L[ℝ] ℝ => α x v)
    (Manifold.pullback_comp (hΦ.mdifferentiable (by simp)) (f := fun y : M => (y, θ)) ?_ η)
  exact fun y => mdifferentiableAt_id.prodMk mdifferentiableAt_const

end Family

/-- Three-space. -/
private abbrev E₃ : Type := EuclideanSpace ℝ (Fin 3)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {P : PrincipalBundle S3 M} [ChartedSpace H' P.E]
  [IsManifold I' ∞ P.E]
  {hP : P.IsSmooth (𝓡 3) (𝓡 3) I'} {Θ : P.flatConnections (𝓡 3) I' hP}
  {Γ : Subgroup S3} {ρ : S3 → S3} {π : S3 → M} {σ : S3 → P.E}
  {L : P.E → P.E → (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) [⋀^Fin 2]→L[ℝ]
    (EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ)}
  {g : Bundle.ContMDiffRiemannianMetric (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3))
    (fun x : M => TangentSpace (𝓡 3) x)}
  {o : Manifold.Orientation (𝓡 3) M}
  {τ : (p : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace (𝓡 3) p}

/-- For the group with eight elements, nearby points of a fibre differ in the base. -/
theorem IsDevelopment.ne_circle_mul (hd : IsDevelopment Θ (dihedral 1) ρ π σ) {θ : ℝ} (h0 : 0 < θ)
    (h1 : θ < Real.pi / 2) (x : S3) : π x ≠ π (circle θ * x) := fun h => by
  obtain ⟨γ, hγ, h'⟩ := (hd.eq_iff _ _).1 h
  exact circle_notMem_dihedral_one h0 h1 (mul_right_cancel h' ▸ hγ)

/-- **The kernel along a fibre is smooth** where the two points differ in the base. -/
theorem contDiffAt_fibreKernel [T2Space M] [CompactSpace M] (hd : IsDevelopment Θ Γ ρ π σ)
    {B : LinearMap.BilinForm ℝ (EuclideanSpace ℝ (Fin 3))} (hL : IsPropagatorKernel Θ g o B L)
    {x : S3} {θ₀ : ℝ} (h : π x ≠ π (circle θ₀ * x)) (ξ ζ : EuclideanSpace ℝ (Fin 3)) :
    ContDiffAt ℝ ∞ (fun θ => fibreKernel π σ L x θ ξ ζ) θ₀ := by
  obtain ⟨U, ψ, hs, hxU, -, -, hψ⟩ := hd.exists_section x
  obtain ⟨W, χ, ht, hyW, -, -, hχ⟩ := hd.exists_section (circle θ₀ * x)
  have hπ : ContMDiff (𝓡 3) (𝓡 3) ∞ π := fun y => hd.isLocalDiffeomorph.contMDiff y
  let Φ : S3 × ℝ → M × M := fun q => (π q.1, π (circle q.2 * q.1))
  have hΦ : ContMDiff ((𝓡 3).prod 𝓘(ℝ)) ((𝓡 3).prod (𝓡 3)) ∞ Φ :=
    (hπ.comp contMDiff_fst).prodMk
      (hπ.comp ((contMDiff_circle.comp contMDiff_snd).mul contMDiff_fst))
  let ξ' : E₃ := rightFrame (1 : S3) ξ
  let ζ' : E₃ := rightFrame (1 : S3) ζ
  let ev : (E₃ →L[ℝ] E₃ →L[ℝ] ℝ) →L[ℝ] ℝ :=
    (ContinuousLinearMap.apply ℝ ℝ ζ').comp (ContinuousLinearMap.apply ℝ (E₃ →L[ℝ] ℝ) ξ')
  let η : (z : M × M) → TangentSpace ((𝓡 3).prod (𝓡 3)) z [⋀^Fin 2]→L[ℝ] ℝ := fun z =>
    ev.compContinuousAlternatingMap (kernelSectionForm L (σ ∘ ψ) (σ ∘ χ) z)
  have hη : ContDiffWithinAt ℝ ∞ (Manifold.formInChartB ((𝓡 3).prod (𝓡 3)) (Φ (x, θ₀)) η)
      (range ((𝓡 3).prod (𝓡 3))) (extChartAt ((𝓡 3).prod (𝓡 3)) (Φ (x, θ₀)) (Φ (x, θ₀))) := by
    have h1 := hL.2.2.1 U W _ _ hs ht (Φ (x, θ₀))
    have h2 := (ContinuousLinearMap.compContinuousAlternatingMapCLM ℝ (E₃ × E₃)
      (E₃ →L[ℝ] E₃ →L[ℝ] ℝ) ℝ (Fin 2) ev).contDiff.comp_contDiffOn h1
    have h3 : IsOpen {z : M × M | z.1 ∈ U ∧ z.2 ∈ W ∧ z.1 ≠ z.2} :=
      (hs.1.preimage continuous_fst).inter ((ht.1.preimage continuous_snd).inter
        (isOpen_ne_fun continuous_fst continuous_snd))
    have h4 := (continuousAt_extChartAt_symm (I := (𝓡 3).prod (𝓡 3))
      (Φ (x, θ₀))).preimage_mem_nhds (h3.mem_nhds (by
        rw [extChartAt_to_inv]
        exact ⟨hxU, hyW, h⟩))
    exact (h2.contDiffAt (inter_mem (extChartAt_target_mem_nhds _) h4)).contDiffWithinAt
  let e : Fin 2 → E₃ := ![EuclideanSpace.single 1 1, EuclideanSpace.single 2 1]
  have key := contDiffAt_family hΦ hη fun j => rightFrame x (e j)
  refine key.congr_of_eventuallyEq ?_
  have hc : ContinuousAt (fun θ => circle θ * x) θ₀ :=
    (contMDiff_circle.continuous.mul continuous_const).continuousAt
  filter_upwards [hc.eventually hχ] with θ hθ
  have hv : ∀ j, mfderiv (𝓡 3) ((𝓡 3).prod (𝓡 3)) (fun y => Φ (y, θ)) x
      (rightFrame x (e j)) = (mfderiv (𝓡 3) (𝓡 3) π x (rightFrame x (e j)),
        mfderiv (𝓡 3) (𝓡 3) π (circle θ * x)
          (rightFrame (circle θ * x) (turn (circle θ) (e j)))) := fun j => by
    have h5 := mfderiv_prodMk ((hπ x).mdifferentiableAt (by simp))
      ((hπ.comp (contMDiff_mul_left (I := 𝓡 3) (n := ∞) (a := circle θ)) x).mdifferentiableAt
        (by simp))
    exact (congrArg (fun T : E₃ →L[ℝ] E₃ × E₃ => T (rightFrame x (e j))) h5).trans
      (Prod.ext rfl (mfderiv_comp_mul_left hπ (circle θ) x (e j)))
  show _ = L (σ (ψ (π x))) (σ (χ (π (circle θ * x)))) (fun j => mfderiv (𝓡 3)
    ((𝓡 3).prod (𝓡 3)) (fun y => Φ (y, θ)) x (rightFrame x (e j))) ξ' ζ'
  rw [hψ.self_of_nhds, hθ]
  exact congrArg (fun v : Fin 2 → E₃ × E₃ => L (σ x) (σ (circle θ * x)) v ξ' ζ')
    (funext fun j => (hv j).symm)

omit [IsManifold (𝓡 3) ∞ M] in
/-- The lifted kernel on multiples of its arguments. -/
theorem liftKernel_smul (x y : S3) (a : Fin 2 → E₃ × E₃) (s : Fin 2 → ℝ) (c d : ℝ) (ξ ζ : E₃) :
    liftKernel π σ L x y (fun j => s j • a j) (c • ξ) (d • ζ) =
      s 0 * s 1 * c * d * liftKernel π σ L x y a ξ ζ := by
  unfold liftKernel
  have h1 : (fun j => (mfderiv (𝓡 3) (𝓡 3) π x (rightFrame x (s j • a j).1),
      mfderiv (𝓡 3) (𝓡 3) π y (rightFrame y (s j • a j).2)) : Fin 2 → E₃ × E₃) = fun j => s j •
        (mfderiv (𝓡 3) (𝓡 3) π x (rightFrame x (a j).1),
          mfderiv (𝓡 3) (𝓡 3) π y (rightFrame y (a j).2)) := by
    funext j
    refine Prod.ext ?_ ?_
    · show mfderiv (𝓡 3) (𝓡 3) π x (rightFrame x (s j • (a j).1)) = _
      rw [map_smul, map_smul]
      rfl
    · show mfderiv (𝓡 3) (𝓡 3) π y (rightFrame y (s j • (a j).2)) = _
      rw [map_smul, map_smul]
      rfl
  have h2 : ∀ (T : (E₃ × E₃) [⋀^Fin 2]→L[ℝ] (E₃ →L[ℝ] E₃ →L[ℝ] ℝ)) (v : Fin 2 → E₃ × E₃)
      (u w : E₃), T (fun j => s j • v j) (c • u) (d • w) = s 0 * s 1 * c * d * T v u w :=
    fun T v u w => by
      rw [T.map_smul_univ, Fin.prod_univ_two, map_smul, map_smul]
      simp only [smul_apply, smul_eq_mul]
      ring
  rw [h1]
  refine Eq.trans ?_ (h2 _ _ _ _)
  exact congrArg₂ (fun u w : E₃ => L (σ x) (σ y) _ u w) (map_smul (rightFrame (1 : S3)) c ξ)
    (map_smul (rightFrame (1 : S3)) d ζ)

section Translation

variable [T2Space M] [CompactSpace M] (hd : IsDevelopment Θ (dihedral 1) ρ π σ)
  (hρ : ∀ γ ∈ dihedral 1, ρ γ = γ) (hΘ : IsAcyclic Θ) (hτ : IsOrthonormalFraming g o τ) {t : ℝ}
  (hτπ : ∀ x a, τ (π x) a = mfderiv (𝓡 3) (𝓡 3) π x (rightFrame x (shrink t (turn x a))))
  {B : LinearMap.BilinForm ℝ (EuclideanSpace ℝ (Fin 3))} (hL : IsPropagatorKernel Θ g o B L)
include hd hρ hΘ hτ hτπ hL

/-- **The kernel along a fibre does not depend on the fibre.** -/
theorem fibreKernel_eq {θ : ℝ} (h0 : 0 < θ) (h1 : θ < Real.pi / 2) (x x' : S3) (ξ ζ : E₃) :
    fibreKernel π σ L x θ ξ ζ = fibreKernel π σ L x' θ ξ ζ := by
  have hne : π (x' * (x'⁻¹ * x)) ≠ π (circle θ * x' * (x'⁻¹ * x)) := by
    rw [mul_assoc]
    exact hd.ne_circle_mul h0 h1 _
  have h := hd.liftKernel_eq_sum hd hτ hτπ hτ hτπ hL hL hΘ le_rfl (fun _ _ => rfl) (ι := Unit)
    (r := fun _ => 1) (fun _ => one_mem _) (fun γ hγ => ⟨(), by simpa using hγ, fun _ _ => rfl⟩)
    (x'⁻¹ * x) x' (circle θ * x') hne (fun j =>
      ((![EuclideanSpace.single 1 1, EuclideanSpace.single 2 1] : Fin 2 → E₃) j,
        turn (circle θ) ((![EuclideanSpace.single 1 1, EuclideanSpace.single 2 1] : Fin 2 → E₃) j)))
    ξ ζ
  simp only [Fintype.sum_unique, hρ 1 (one_mem _), turn_one, one_mul, mul_assoc,
    mul_inv_cancel_left] at h
  exact h

/-- **The kernel along a fibre is symmetric.** -/
theorem fibreKernel_sub {θ : ℝ} (h0 : 0 < θ) (h1 : θ < Real.pi / 2) (x : S3) {ξ : E₃} {ε : ℝ}
    (hε : ε ^ 2 = 1) (hi : turn (circle (Real.pi / 2)) ξ = -ξ) (hj : turn unitJ ξ = ε • ξ) :
    fibreKernel π σ L x (Real.pi / 2 - θ) ξ ξ = fibreKernel π σ L x θ ξ ξ := by
  let v : Fin 2 → E₃ := ![EuclideanSpace.single 1 1, EuclideanSpace.single 2 1]
  set k : S3 := circle (Real.pi / 2) * unitJ with hk
  have hJ := unitJ_mem_dihedral 1
  have hkΓ : k ∈ dihedral 1 :=
    circle_mul_unitJ_mem_dihedral_iff.2 ⟨1, by push_cast; ring⟩
  have hkθ : k * circle θ = circle (Real.pi / 2 - θ) * unitJ := by
    rw [hk, mul_assoc, unitJ_mul_circle, ← mul_assoc, ← circle_add, sub_eq_add_neg]
  have h2 := hd.liftKernel_mul_left hL.2.1 hJ x (k * (circle θ * x))
    (fun j => (v j, turn k (turn (circle θ) (v j)))) (turn unitJ ξ) (turn k ξ)
  have h3 := hd.liftKernel_mul_right hL.2.1 hkΓ x (circle θ * x)
    (fun j => (v j, turn (circle θ) (v j))) ξ (turn k ξ)
  rw [hρ _ hJ, ← turn_mul, inv_mul_cancel, turn_one, h3, hρ _ hkΓ, ← turn_mul, inv_mul_cancel,
    turn_one] at h2
  have h4 : (fun j => (turn unitJ (v j), turn k (turn (circle θ) (v j)))) =
      fun j => (![1, -1] : Fin 2 → ℝ) j • (v j, turn (circle (Real.pi / 2 - θ)) (v j)) := by
    funext j
    have h5 : turn unitJ (v j) = (![1, -1] : Fin 2 → ℝ) j • v j := by
      fin_cases j
      · exact turn_unitJ_single 1
      · exact turn_unitJ_single 2
    rw [← turn_mul, hkθ, turn_mul, h5, map_smul]
    rfl
  have h5 : turn k ξ = -ε • ξ := by
    rw [hk, turn_mul, hj, map_smul, hi, smul_neg, neg_smul]
  have h6 : k * (circle θ * x) = circle (Real.pi / 2 - θ) * (unitJ * x) := by
    rw [← mul_assoc, hkθ, mul_assoc]
  rw [fibreKernel_eq hd hρ hΘ hτ hτπ hL (by linarith) (by linarith) x (unitJ * x)]
  refine Eq.trans ?_ h2
  show _ = liftKernel π σ L (unitJ * x) (k * (circle θ * x))
    (fun j => (turn unitJ (v j), turn k (turn (circle θ) (v j)))) (turn unitJ ξ) (turn k ξ)
  have h7 : (![1, -1] : Fin 2 → ℝ) 0 * (![1, -1] : Fin 2 → ℝ) 1 * ε * -ε = 1 := by
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    linear_combination hε
  rw [h4, h5, hj, h6, liftKernel_smul, h7, one_mul]
  rfl

end Translation

variable [T2Space M] [CompactSpace M]

/-- **The kernel along a fibre near angle zero.** -/
theorem exists_contDiffAt_fibreKernel (hd : IsDevelopment Θ (dihedral 1) ρ π σ) (hΘ : IsAcyclic Θ)
    (hτ : IsOrthonormalFraming g o τ) {t : ℝ} (ht : 0 < t)
    (hτπ : ∀ x a, τ (π x) a = mfderiv (𝓡 3) (𝓡 3) π x (rightFrame x (shrink t (turn x a))))
    (hL : IsPropagatorKernel Θ g o bilin L) (x : S3) {ξ : E₃} (hξ : ‖ξ‖ = 1) :
    ∃ h : ℝ → ℝ, ContDiffAt ℝ ∞ h 0 ∧ h 0 = (2 * Real.pi)⁻¹ * (t ^ 2 - 2) ∧
      ∀ᶠ θ in 𝓝[>] 0, fibreKernel π σ L x θ ξ ξ = h θ := by
  have hB := And.intro (LinearMap.BilinForm.isSymm_iff.2 hL.1.1) hL.1.2
  obtain ⟨L₀, ρ₀, hL₀, hp⟩ := exists_isPropagatorKernel_isPolarKernel (Θ := Θ) hB hΘ hτ
  obtain ⟨h, h1, h2, h3⟩ := exists_contDiffAt_fibre hτ hp hd ht hτπ x (rightFrame (1 : S3) ξ)
  refine ⟨h, h1, ?_, ?_⟩
  · rw [h2, bilin_rightFrame, real_inner_self_eq_norm_sq, hξ, one_pow, mul_one]
  · filter_upwards [h3, Ioo_mem_nhdsGT (half_pos Real.pi_pos)] with θ hθ hθ'
    have hne : P.proj (σ x) ≠ P.proj (σ (circle θ * x)) := by
      rw [hd.proj, hd.proj]
      exact hd.ne_circle_mul hθ'.1 hθ'.2 x
    have h4 := eq_of_isPropagatorKernel
      (fun _ _ hψ => (existsUnique_isTwistedLaplacian hB hΘ hψ).exists) hL₀ hL hne
    rw [← hθ, ← h4]
    refine congrArg (fun v : Fin 2 → E₃ × E₃ => L (σ x) (σ (circle θ * x)) v
      (rightFrame (1 : S3) ξ) (rightFrame (1 : S3) ξ)) (funext fun j => ?_)
    fin_cases j <;> rfl

/-- **The propagator kernel along the fibres** for the group with eight elements. -/
theorem exists_fibreFunction (hd : IsDevelopment Θ (dihedral 1) ρ π σ)
    (hρ : ∀ γ ∈ dihedral 1, ρ γ = γ) (hΘ : IsAcyclic Θ) (hτ : IsOrthonormalFraming g o τ) {t : ℝ}
    (ht : 0 < t)
    (hτπ : ∀ x a, τ (π x) a = mfderiv (𝓡 3) (𝓡 3) π x (rightFrame x (shrink t (turn x a))))
    (hL : IsPropagatorKernel Θ g o bilin L) :
    ∃ f : ℝ → ℝ, ContDiffOn ℝ 1 f (Icc 0 1) ∧ f 0 = Real.pi⁻¹ * (t ^ 2 - 2) ∧
      f 1 = Real.pi⁻¹ * (t ^ 2 - 2) ∧ ∀ s ∈ Ioo (0 : ℝ) 1, ∀ x,
        fibreKernel π σ L x (Real.pi * s / 2) (EuclideanSpace.single 1 1)
          (EuclideanSpace.single 1 1) + fibreKernel π σ L x (Real.pi * s / 2)
            (EuclideanSpace.single 2 1) (EuclideanSpace.single 2 1) = f s := by
  have hpi := Real.pi_pos
  let e₁ : E₃ := EuclideanSpace.single 1 1
  let e₂ : E₃ := EuclideanSpace.single 2 1
  obtain ⟨h₁, hs₁, hv₁, he₁⟩ := exists_contDiffAt_fibreKernel hd hΘ hτ ht hτπ hL 1 (ξ := e₁)
    (by simp [e₁])
  obtain ⟨h₂, hs₂, hv₂, he₂⟩ := exists_contDiffAt_fibreKernel hd hΘ hτ ht hτπ hL 1 (ξ := e₂)
    (by simp [e₂])
  let S : ℝ → ℝ := fun s => fibreKernel π σ L 1 (Real.pi * s / 2) e₁ e₁ +
    fibreKernel π σ L 1 (Real.pi * s / 2) e₂ e₂
  let f : ℝ → ℝ := fun s => if s = 0 ∨ s = 1 then Real.pi⁻¹ * (t ^ 2 - 2) else S s
  have hf0 : f 0 = Real.pi⁻¹ * (t ^ 2 - 2) := if_pos (Or.inl rfl)
  have hf1 : f 1 = Real.pi⁻¹ * (t ^ 2 - 2) := if_pos (Or.inr rfl)
  have hf : ∀ s ∈ Ioo (0 : ℝ) 1, f s = S s := fun s hs =>
    if_neg (not_or.2 ⟨hs.1.ne', hs.2.ne⟩)
  have hrange : ∀ s ∈ Ioo (0 : ℝ) 1, 0 < Real.pi * s / 2 ∧ Real.pi * s / 2 < Real.pi / 2 :=
    fun s hs => ⟨by have := hs.1; positivity, by nlinarith [hs.2]⟩
  have hi : ∀ i : Fin 3, i ≠ 0 → turn (circle (Real.pi / 2)) (EuclideanSpace.single i 1) =
      -EuclideanSpace.single i 1 := fun i hi => by
    have h2 : 2 * (Real.pi / 2) = Real.pi := by ring
    fin_cases i
    · exact (hi rfl).elim
    · exact (turn_circle_one _).trans (by simp [h2])
    · exact (turn_circle_two _).trans (by simp [h2])
  have hsymm : ∀ s ∈ Icc (0 : ℝ) 1, f s = f (1 - s) := fun s hs => by
    rcases hs.1.eq_or_lt with rfl | h0
    · rw [sub_zero, hf0, hf1]
    rcases hs.2.eq_or_lt with rfl | h1
    · rw [sub_self, hf0, hf1]
    obtain ⟨h2, h3⟩ := hrange s ⟨h0, h1⟩
    have h4 : Real.pi * (1 - s) / 2 = Real.pi / 2 - Real.pi * s / 2 := by ring
    rw [hf s ⟨h0, h1⟩, hf (1 - s) ⟨by linarith, by linarith⟩]
    simp only [S]
    rw [h4, fibreKernel_sub hd hρ hΘ hτ hτπ hL h2 h3 1 (ε := 1) (one_pow 2) (hi 1 (by decide))
        (turn_unitJ_single 1), fibreKernel_sub hd hρ hΘ hτ hτπ hL h2 h3 1 (ε := -1) (by norm_num)
        (hi 2 (by decide)) (turn_unitJ_single 2)]
  have hzero : ContDiffWithinAt ℝ 1 f (Icc 0 1) 0 := by
    have hlin : ContDiff ℝ ∞ fun s : ℝ => Real.pi * s / 2 := by fun_prop
    have hlin0 : Real.pi * 0 / 2 = 0 := by simp
    have hlim : Tendsto (fun s : ℝ => Real.pi * s / 2) (𝓝[>] 0) (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · have := hlin.continuous.tendsto 0
        rw [hlin0] at this
        exact this.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with s hs
        have : 0 < s := hs
        exact (by positivity : 0 < Real.pi * s / 2)
    have hh : ContDiffAt ℝ ∞ (fun s => h₁ (Real.pi * s / 2) + h₂ (Real.pi * s / 2)) 0 := by
      refine ContDiffAt.comp 0 (g := fun θ => h₁ θ + h₂ θ) ?_ hlin.contDiffAt
      rw [hlin0]
      exact hs₁.add hs₂
    rw [← Ioc_insert_left zero_le_one, contDiffWithinAt_insert_self]
    refine (hh.of_le (by simp)).contDiffWithinAt.congr_of_eventuallyEq ?_ ?_
    · refine Eventually.filter_mono (nhdsWithin_mono _ Ioc_subset_Ioi_self) ?_
      filter_upwards [hlim.eventually he₁, hlim.eventually he₂, Ioo_mem_nhdsGT one_pos]
        with s hs1 hs2 hs
      rw [hf s hs, ← hs1, ← hs2]
    · rw [hf0, hlin0, hv₁, hv₂, mul_inv]
      ring
  refine ⟨f, fun s hs => ?_, hf0, hf1, fun s hs x => ?_⟩
  · rcases hs.1.eq_or_lt with rfl | h0
    · exact hzero
    rcases hs.2.eq_or_lt with rfl | h1
    · have h1 : ContDiffWithinAt ℝ 1 f (Icc 0 1) (1 - 1) := by rwa [sub_self]
      exact (h1.comp 1 (contDiff_const.sub contDiff_id).contDiffWithinAt fun s hs =>
        ⟨by have := hs.2; simpa using this, by have := hs.1; simpa using this⟩).congr hsymm
          (hsymm 1 hs)
    · obtain ⟨h2, h3⟩ := hrange s ⟨h0, h1⟩
      have h4 : ∀ ξ : E₃, ContDiffAt ℝ ∞ (fun s => fibreKernel π σ L 1 (Real.pi * s / 2) ξ ξ) s :=
        fun ξ => ContDiffAt.comp s (g := fun θ => fibreKernel π σ L 1 θ ξ ξ)
          (contDiffAt_fibreKernel hd hL (hd.ne_circle_mul h2 h3 1) ξ ξ) (by fun_prop)
      refine (((h4 e₁).add (h4 e₂)).of_le (by simp)).congr_of_eventuallyEq ?_ |>.contDiffWithinAt
      filter_upwards [Ioo_mem_nhds h0 h1] with r hr
      exact hf r hr
  · obtain ⟨h0, h1⟩ := hrange s hs
    rw [hf s hs, fibreKernel_eq hd hρ hΘ hτ hτπ hL h0 h1 x 1,
      fibreKernel_eq hd hρ hΘ hτ hτπ hL h0 h1 x 1]

end StatementNotions.Berger

end
