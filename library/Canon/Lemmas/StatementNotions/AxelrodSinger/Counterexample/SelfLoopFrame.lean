/-
The contraction with the bracket of the propagator over a Berger metric.
-/
import Canon.Lemmas.Gauge.AxelrodSinger.Family.ContractionPrimitive
import Canon.Lemmas.Gauge.AxelrodSinger.Kernel.LocalKernel
import Canon.Lemmas.Gauge.AxelrodSinger.Kernel.SelfLoopLimit
import Canon.Lemmas.StatementNotions.AxelrodSinger.Counterexample.FibreSum
import Canon.Lemmas.StatementNotions.AxelrodSinger.Counterexample.SelfLoopValue

/-!
# The contraction with the bracket over a Berger metric

The propagator kernel of a flat bundle over a quotient of the three-sphere with a Berger metric is
invariant under right translations, so its contraction with the bracket at the diagonal is constant
in the right-invariant frame.  If the group turns about the fibres and its holonomy turns by another
angle, only the component along the fibres is left, and it is a limit of the kernel along the fibres.

## Main results

* `StatementNotions.AxelrodSinger.exists_isBracketContraction`: the contraction of a polar kernel.
* `StatementNotions.Berger.exists_isBracketContraction_fibre`: its value over a Berger metric.

This file contains lemmas and auxiliary definitions only.
-/

open Metric Module Set MulOpposite Filter Gauge Gauge.AxelrodSinger FurtherNotions.SelfLoops
open scoped Quaternion Manifold ContDiff Topology Matrix

noncomputable section

namespace StatementNotions.AxelrodSinger

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {P : PrincipalBundle G M} [ChartedSpace H' P.E]
  [IsManifold I' ∞ P.E]
  {hP : P.IsSmooth (𝓡 3) I I'} {Θ : P.flatConnections I I' hP}
  {B : LinearMap.BilinForm ℝ E}
  {τ : (p : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace (𝓡 3) p}
  {hτ : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞
    (fun i p => τ p (EuclideanSpace.single i 1)) univ}
  {L : P.E → P.E → (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) [⋀^Fin 2]→L[ℝ]
    (E →L[ℝ] E →L[ℝ] ℝ)}
  {ρ : P.E → EuclideanSpace ℝ (Fin 3) [⋀^Fin 2]→L[ℝ] (E →L[ℝ] E →L[ℝ] ℝ)}

/-- **The contraction with the bracket of a polar kernel** is that of its diagonal part, in any
orthonormal frame of the Lie algebra. -/
theorem exists_isBracketContraction (hL : IsPolarKernel Θ B τ hτ L ρ) (hB : B.IsSymm)
    {n : ℕ} (hn : n = finrank ℝ E) {e : Fin n → E}
    (he : ∀ i j, B (e i) (e j) = if i = j then 1 else 0) :
    ∃ J, IsBracketContraction Θ B L J ∧ ∀ p v ξ,
      J p v ξ = ∑ c, ∑ d, ρ p v (e c) (e d) * B ξ (modelBracket I G (e c) (e d)) := by
  subst hn
  let Φ : E →ₗ[ℝ] E →ₗ[ℝ] E := LinearMap.mk₂ ℝ (modelBracket I G)
    (fun x x' y => (modelBracket_linear I G x x' y 1).1)
    (fun c x y => (modelBracket_linear I G x x y c).2.1)
    (fun x y y' => (modelBracket_linear I G y y' x 1).2.2.1)
    (fun c x y => (modelBracket_linear I G y y x c).2.2.2.1)
  let C : (E →L[ℝ] E →L[ℝ] ℝ) →L[ℝ] E →L[ℝ] ℝ := ∑ c, ∑ d,
    ((ContinuousLinearMap.apply ℝ ℝ (e d)).comp
      (ContinuousLinearMap.apply ℝ (E →L[ℝ] ℝ) (e c))).smulRight
        (LinearMap.toContinuousLinearMap (B.flip (Φ (e c) (e d))))
  have hC : ∀ A ξ, C A ξ = ∑ c, ∑ d, A (e c) (e d) * B ξ (Φ (e c) (e d)) := fun A ξ => by
    simp [C]
  have hexp : ∀ f : Fin (finrank ℝ E) → E, (∀ i j, B (f i) (f j) = if i = j then 1 else 0) →
      ∀ x, ∑ i, B x (f i) • f i = x :=
    fun f hf => sum_smul_eq_of_orthonormal hf (Fintype.card_fin _)
  refine ⟨fun p => C.compContinuousAlternatingMap (ρ p), fun b hb U s hs x hx a v w => ?_,
    fun p v ξ => hC _ _⟩
  have h := hL.tendsto_contraction hs hx b hb a v w (fun _ => v) (fun _ => w)
    (by simpa using Asymptotics.isBigO_zero _ _) (by simpa using Asymptotics.isBigO_zero _ _)
  refine h.trans_eq (congrArg 𝓝 ?_)
  set A := ρ (s x) ![v, w]
  calc ∑ c, ∑ d, structureConstant I (G := G) B b a c d * A (b c) (b d)
      = ∑ c, ∑ d, A (b c) (b d) • B (b a) (Φ (b c) (b d)) :=
        Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => mul_comm _ _
    _ = ∑ c, ∑ j, A (b c) (e j) • B (b a) (Φ (b c) (e j)) := Finset.sum_congr rfl fun c _ =>
        sum_smul_eq_sum_smul hB.eq (hexp _ hb) (hexp _ he) (A (b c)).toLinearMap
          (B (b a) ∘ₗ Φ (b c))
    _ = ∑ j, ∑ c, A (b c) (e j) • B (b a) (Φ (b c) (e j)) := Finset.sum_comm
    _ = ∑ j, ∑ c, A (e c) (e j) • B (b a) (Φ (e c) (e j)) := Finset.sum_congr rfl fun j _ =>
        sum_smul_eq_sum_smul hB.eq (hexp _ hb) (hexp _ he) (A.flip (e j)).toLinearMap
          (B (b a) ∘ₗ Φ.flip (e j))
    _ = _ := Finset.sum_comm.trans (hC A (b a)).symm

end StatementNotions.AxelrodSinger

namespace StatementNotions.Berger

open StatementNotions.AxelrodSinger

attribute [local instance] Quaternion.fact_finrank_eq_three_add_one
  Quaternion.lieGroup_infty_unitSphere Quaternion.lieGroup_three_unitSphere

/-- Three-space. -/
private abbrev E₃ : Type := EuclideanSpace ℝ (Fin 3)

/-- A two-form on three-space with values in the dual that is turned about the first axis by
different angles in the arguments and in the values has only the component along this axis. -/
theorem apply_eq_of_turn {T : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3) →ₗ[ℝ]
      EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] ℝ} (hT : ∀ a, T a a = 0) {α β : ℝ}
    (h : ∀ a b c, T (turn (circle α) a) (turn (circle α) b) (turn (circle β) c) = T a b c)
    (h1 : Real.cos (2 * α) ≠ 1) (h2 : Real.cos (2 * β) ≠ 1)
    (h3 : Real.cos (2 * α) ≠ Real.cos (2 * β)) (a b c : EuclideanSpace ℝ (Fin 3)) :
    T a b c = T (EuclideanSpace.single 1 1) (EuclideanSpace.single 2 1)
      (EuclideanSpace.single 0 1) * (a.ofLp ⨯₃ b.ofLp) 0 * c 0 := by
  set e₀ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 0 1 with he₀
  set e₁ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 1 1 with he₁
  set e₂ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 2 1 with he₂
  have hinv : ∀ (θ : ℝ) (a : EuclideanSpace ℝ (Fin 3)),
      turn (circle θ) (turn (circle (-θ)) a) = a := fun θ a => by
    rw [← turn_mul, ← circle_add, add_neg_cancel, circle_zero, turn_one]
  have hswap : ∀ a b, T b a = -T a b := fun a b => by
    have h0 := hT (a + b)
    rw [map_add, map_add, LinearMap.add_apply, LinearMap.add_apply, hT, hT, zero_add,
      add_zero] at h0
    exact eq_neg_of_add_eq_zero_left h0
  -- the sum with the inverse rotation
  have key : ∀ a b c, T (turn (circle α) a) (turn (circle α) b) c +
      T (turn (circle (-α)) a) (turn (circle (-α)) b) c =
        T a b (turn (circle (-β)) c + turn (circle β) c) := fun a b c => by
    rw [map_add, ← h a b (turn (circle (-β)) c), hinv,
      ← h (turn (circle (-α)) a) (turn (circle (-α)) b) c, hinv, hinv]
  have hn : ∀ θ : ℝ, 2 * -θ = -(2 * θ) := fun θ => by ring
  have hc := Real.cos_sq_add_sin_sq (2 * α)
  have k : ∀ {x y z : ℝ}, y ≠ z → y * x = z * x → x = 0 := fun {x y z} hyz hx => by
    have : (y - z) * x = 0 := by linarith
    exact (mul_eq_zero.1 this).resolve_left (sub_ne_zero.2 hyz)
  have h121 : T e₁ e₂ e₁ = 0 := k h2 (by
    have h0 := key e₁ e₂ e₁
    simp only [he₁, he₂, turn_circle_one, turn_circle_two, hn, Real.cos_neg, Real.sin_neg] at h0
    simp only [← he₁, ← he₂, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, hT,
      hswap e₁ e₂, LinearMap.neg_apply, LinearMap.zero_apply, smul_eq_mul] at h0
    linear_combination (-1/2 : ℝ) * h0 + T e₁ e₂ e₁ * hc)
  have h122 : T e₁ e₂ e₂ = 0 := k h2 (by
    have h0 := key e₁ e₂ e₂
    simp only [he₁, he₂, turn_circle_one, turn_circle_two, hn, Real.cos_neg, Real.sin_neg] at h0
    simp only [← he₁, ← he₂, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, hT,
      hswap e₁ e₂, LinearMap.neg_apply, LinearMap.zero_apply, smul_eq_mul] at h0
    linear_combination (-1/2 : ℝ) * h0 + T e₁ e₂ e₂ * hc)
  have h0k : ∀ c (μ : ℝ), turn (circle (-β)) c + turn (circle β) c = (2 * μ) • c →
      Real.cos (2 * α) ≠ μ → T e₀ e₁ c = 0 ∧ T e₀ e₂ c = 0 := fun c μ hμ hne => by
    have h01 := key e₀ e₁ c
    have h02 := key e₀ e₂ c
    rw [hμ] at h01 h02
    simp only [he₀, he₁, he₂, turn_circle_zero, turn_circle_one, turn_circle_two, hn, Real.cos_neg,
      Real.sin_neg] at h01 h02
    simp only [← he₀, ← he₁, ← he₂, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
      smul_eq_mul] at h01 h02
    exact ⟨k hne (by linear_combination (1/2 : ℝ) * h01),
      k hne (by linear_combination (1/2 : ℝ) * h02)⟩
  obtain ⟨h010, h020⟩ := h0k e₀ 1 (by
    rw [he₀, turn_circle_zero, turn_circle_zero, mul_one, two_smul]) h1
  obtain ⟨h011, h021⟩ := h0k e₁ (Real.cos (2 * β)) (by
    rw [he₁, turn_circle_one, turn_circle_one, hn, Real.cos_neg, Real.sin_neg]
    module) h3
  obtain ⟨h012, h022⟩ := h0k e₂ (Real.cos (2 * β)) (by
    rw [he₂, turn_circle_two, turn_circle_two, hn, Real.cos_neg, Real.sin_neg]
    module) h3
  have hv : ∀ a : EuclideanSpace ℝ (Fin 3), a = a 0 • e₀ + a 1 • e₁ + a 2 • e₂ := fun a => by
    ext i
    fin_cases i <;> simp [e₀, e₁, e₂]
  conv_lhs => rw [hv a, hv b, hv c]
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, hT, hswap e₀ e₁,
    hswap e₀ e₂, hswap e₁ e₂, LinearMap.neg_apply, LinearMap.zero_apply, smul_eq_mul, h121, h122,
    h010, h020, h011, h021, h012, h022, cross_apply]
  simp
  ring

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {P : PrincipalBundle S3 M} [ChartedSpace H' P.E]
  [IsManifold I' ∞ P.E]
  {hP : P.IsSmooth (𝓡 3) (𝓡 3) I'} {Θ : P.flatConnections (𝓡 3) I' hP}
  {Γ : Subgroup S3} {ρ : S3 → S3} {π : S3 → M} {σ : S3 → P.E}
  {L : P.E → P.E → (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) [⋀^Fin 2]→L[ℝ]
    (EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ)}
  {ρ' : P.E → EuclideanSpace ℝ (Fin 3) [⋀^Fin 2]→L[ℝ]
    (EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ)}
  {g : Bundle.ContMDiffRiemannianMetric (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3))
    (fun x : M => TangentSpace (𝓡 3) x)}
  {o : Manifold.Orientation (𝓡 3) M}
  {τ : (p : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace (𝓡 3) p}

/-- Nearby points of a fibre `e^{iθ} x` lie over different points. -/
theorem IsDevelopment.eventually_ne (hd : IsDevelopment Θ Γ ρ π σ) (x : S3) :
    ∀ᶠ θ in 𝓝[>] (0 : ℝ), π x ≠ π (circle θ * x) := by
  obtain ⟨U, ψ, -, -, -, -, hψ⟩ := hd.exists_section x
  have hc : Continuous fun θ => circle θ * x := contMDiff_circle.continuous.mul continuous_const
  have hlim : Tendsto (fun θ => circle θ * x) (𝓝[>] 0) (𝓝 x) := by
    have := hc.tendsto 0
    rw [circle_zero, one_mul] at this
    exact this.mono_left nhdsWithin_le_nhds
  filter_upwards [hlim.eventually hψ, Ioo_mem_nhdsGT (show (0 : ℝ) < Real.pi / 2 by positivity)]
    with θ hθ h0 h
  rw [← h, hψ.self_of_nhds] at hθ
  refine circle_notMem_dihedral_one h0.1 h0.2 ?_
  rw [show circle θ = 1 from mul_eq_right.1 hθ.symm]
  exact one_mem _

/-- **The diagonal part of a polar kernel along the lift** is half of the limit along the fibres of
the part antisymmetric in the indices. -/
theorem IsDevelopment.tendsto_liftKernel_sub (hd : IsDevelopment Θ Γ ρ π σ)
    (hτ : IsOrthonormalFraming g o τ) (hL : IsPolarKernel Θ bilin τ hτ.smooth L ρ') {t : ℝ}
    (ht : 0 < t)
    (hτπ : ∀ x a, τ (π x) a = mfderiv (𝓡 3) (𝓡 3) π x (rightFrame x (shrink t (turn x a))))
    (x : S3) (v : Fin 2 → EuclideanSpace ℝ (Fin 3)) (ξ ζ : EuclideanSpace ℝ (Fin 3)) :
    Tendsto (fun θ =>
        liftKernel π σ L x (circle θ * x) (fun j => (v j, turn (circle θ) (v j))) ξ ζ -
          liftKernel π σ L x (circle θ * x) (fun j => (v j, turn (circle θ) (v j))) ζ ξ) (𝓝[>] 0)
      (𝓝 (2 * ρ' (σ x) (fun j => mfderiv (𝓡 3) (𝓡 3) π x (rightFrame x (v j)))
        (rightFrame (1 : S3) ξ) (rightFrame (1 : S3) ζ))) := by
  obtain ⟨h, hc, h0, hθ⟩ := exists_contDiffAt_pairVector hτ hL hd ht hτπ x (v 0) (v 1)
    (rightFrame (1 : S3) ξ) (rightFrame (1 : S3) ζ)
  obtain ⟨h', hc', h0', hθ'⟩ := exists_contDiffAt_pairVector hτ hL hd ht hτπ x (v 0) (v 1)
    (rightFrame (1 : S3) ζ) (rightFrame (1 : S3) ξ)
  have hlim : Tendsto (fun θ => h θ - h' θ) (𝓝[>] 0) (𝓝 (h 0 - h' 0)) :=
    (hc.continuousAt.sub hc'.continuousAt).tendsto.mono_left nhdsWithin_le_nhds
  have hval : h 0 - h' 0 = 2 * ρ' (σ x) (fun j => mfderiv (𝓡 3) (𝓡 3) π x (rightFrame x (v j)))
      (rightFrame (1 : S3) ξ) (rightFrame (1 : S3) ζ) := by
    have h1 : bilin (rightFrame (1 : S3) ζ) (rightFrame (1 : S3) ξ) =
        bilin (rightFrame (1 : S3) ξ) (rightFrame (1 : S3) ζ) :=
      (bilin_rightFrame ζ ξ).trans ((real_inner_comm _ _).trans (bilin_rightFrame ξ ζ).symm)
    have h2 : ∀ {r r' b b' c : ℝ}, b' = b → r' = -r → r - b * c - (r' - b' * c) = 2 * r := by
      rintro r _ b _ c rfl rfl
      ring
    refine (congrArg₂ (· - ·) h0 h0').trans ((h2 h1 (hL.antisymm_rho _ _ _ _)).trans ?_)
    exact congrArg (fun V : Fin 2 → E₃ => 2 * ρ' (σ x) V (rightFrame (1 : S3) ξ)
      (rightFrame (1 : S3) ζ)) (funext fun j => by fin_cases j <;> rfl)
  rw [← hval]
  refine hlim.congr' ?_
  filter_upwards [hθ, hθ'] with θ h1 h2
  rw [← h1, ← h2]
  refine congrArg₂ (· - ·) ?_ ?_ <;>
    exact congrArg (fun V : Fin 2 → E₃ × E₃ => L (σ x) (σ (circle θ * x)) V _ _)
      (funext fun j => by fin_cases j <;> rfl)

/-- **Right translations** keep the lifted kernel of a Berger metric. -/
theorem IsDevelopment.liftKernel_mul_right_mul_right [T2Space M] [CompactSpace M]
    (hd : IsDevelopment Θ Γ ρ π σ) (hΘ : IsAcyclic Θ) {t : ℝ} (hτ : IsOrthonormalFraming g o τ)
    (hτπ : ∀ x a, τ (π x) a = mfderiv (𝓡 3) (𝓡 3) π x (rightFrame x (shrink t (turn x a))))
    {B : LinearMap.BilinForm ℝ (EuclideanSpace ℝ (Fin 3))} (hL : IsPropagatorKernel Θ g o B L)
    (w x y : S3) (hxy : π (x * w) ≠ π (y * w))
    (a : Fin 2 → EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3))
    (ξ ζ : EuclideanSpace ℝ (Fin 3)) :
    liftKernel π σ L (x * w) (y * w) a ξ ζ = liftKernel π σ L x y a ξ ζ := by
  have h := hd.liftKernel_eq_sum hd hτ hτπ hτ hτπ hL hL hΘ le_rfl (fun _ _ => rfl)
    (r := fun _ : Unit => 1) (fun _ => one_mem _)
    (fun γ hγ => ⟨(), by rwa [inv_one, mul_one], fun _ _ => rfl⟩) w x y hxy a ξ ζ
  rw [h, Fintype.sum_unique, hd.liftKernel_mul_right hL.2.1 (one_mem Γ), ← turn_mul, inv_mul_cancel,
    turn_one]

/-- **The contraction with the bracket over a Berger metric** has only the component along the
fibres, if an element of the group turns about the fibres and its holonomy turns by another
angle. -/
theorem exists_isBracketContraction_fibre [T2Space M] [CompactSpace M]
    (hd : IsDevelopment Θ Γ ρ π σ) (hΘ : IsAcyclic Θ)
    (hτ : IsOrthonormalFraming g o τ) {t : ℝ} (ht : 0 < t)
    (hτπ : ∀ x a, τ (π x) a = mfderiv (𝓡 3) (𝓡 3) π x (rightFrame x (shrink t (turn x a))))
    (hL : IsPropagatorKernel Θ g o bilin L) {α β m : ℝ} (hα : circle α ∈ Γ)
    (hβ : ρ (circle α) = circle β) (h1 : Real.cos (2 * α) ≠ 1) (h2 : Real.cos (2 * β) ≠ 1)
    (h3 : Real.cos (2 * α) ≠ Real.cos (2 * β))
    (hm : ∀ x, Tendsto (fun θ => fibreKernel π σ L x θ (EuclideanSpace.single 1 1)
        (EuclideanSpace.single 2 1) - fibreKernel π σ L x θ (EuclideanSpace.single 2 1)
          (EuclideanSpace.single 1 1)) (𝓝[>] 0) (𝓝 m)) :
    ∃ J, IsBracketContraction Θ bilin L J ∧
      ∀ x a b c, J (σ x) ![mfderiv (𝓡 3) (𝓡 3) π x (rightFrame x a),
        mfderiv (𝓡 3) (𝓡 3) π x (rightFrame x b)] (rightFrame (1 : S3) c) =
          2 * m * (a.ofLp ⨯₃ b.ofLp) 0 * c 0 := by
  have hB := LinearMap.BilinForm.isSymm_iff.2 hL.1.1
  obtain ⟨L₀, ρ', hL₀, hp⟩ := exists_isPropagatorKernel_isPolarKernel ⟨hB, hL.1.2⟩ hΘ hτ
  have heq : ∀ p q, P.proj p ≠ P.proj q → L₀ p q = L p q := fun p q =>
    eq_of_isPropagatorKernel (fun _ _ hψ => (existsUnique_isTwistedLaplacian
      ⟨hB, hL.1.2⟩ hΘ hψ).exists) hL hL₀
  let e : Fin 3 → E₃ := fun i => rightFrame (1 : S3) (EuclideanSpace.single i 1)
  obtain ⟨J, hJ, hJρ⟩ := exists_isBracketContraction hp hB finrank_euclideanSpace_fin.symm (e := e)
    (fun i j => (bilin_rightFrame _ _).trans (by simp [EuclideanSpace.inner_single_left]))
  have hbr : ∀ i j, modelBracket (𝓡 3) S3 (e i) (e j) = rightFrame (1 : S3) ((2 : ℝ) •
      WithLp.toLp 2 ((EuclideanSpace.single i (1 : ℝ)).ofLp ⨯₃
        (EuclideanSpace.single j (1 : ℝ)).ofLp)) := fun i j => lie_rightFrame _ _
  -- the contraction in the right-invariant frame
  have hval : ∀ p v (c : E₃), J p v (rightFrame (1 : S3) c) =
      4 * (ρ' p v (e 1) (e 2) * c 0 + ρ' p v (e 2) (e 0) * c 1 + ρ' p v (e 0) (e 1) * c 2) := by
    intro p v c
    have h4 : ∀ i j, bilin (rightFrame (1 : S3) c) (modelBracket (𝓡 3) S3 (e i) (e j)) =
        inner ℝ c ((2 : ℝ) • WithLp.toLp 2 ((EuclideanSpace.single i (1 : ℝ)).ofLp ⨯₃
          (EuclideanSpace.single j (1 : ℝ)).ofLp)) := fun i j =>
      (congrArg (bilin (rightFrame (1 : S3) c)) (hbr i j)).trans (bilin_rightFrame _ _)
    refine (hJρ p v _).trans ?_
    simp only [h4, Fin.sum_univ_three, hp.antisymm_rho p v (e 0) (e 1),
      hp.antisymm_rho p v (e 1) (e 2), hp.antisymm_rho p v (e 2) (e 0), inner_smul_right,
      PiLp.inner_apply]
    simp [cross_apply]
    ring
  let F : S3 → E₃ → E₃ := fun x a => mfderiv (𝓡 3) (𝓡 3) π x (rightFrame x a)
  -- it is the same at all points
  have hconst : ∀ x w (v : Fin 2 → E₃) (ξ ζ : E₃), ρ' (σ (x * w)) (fun j => F (x * w) (v j))
      (rightFrame (1 : S3) ξ) (rightFrame (1 : S3) ζ) =
        ρ' (σ x) (fun j => F x (v j)) (rightFrame (1 : S3) ξ) (rightFrame (1 : S3) ζ) := by
    intro x w v ξ ζ
    refine mul_left_cancel₀ two_ne_zero (tendsto_nhds_unique
      (hd.tendsto_liftKernel_sub hτ hp ht hτπ (x * w) v ξ ζ)
      ((hd.tendsto_liftKernel_sub hτ hp ht hτπ x v ξ ζ).congr' ?_))
    filter_upwards [hd.eventually_ne (x * w)] with θ hθ
    rw [← mul_assoc] at hθ ⊢
    rw [hd.liftKernel_mul_right_mul_right hΘ hτ hτπ hL₀ w x _ hθ,
      hd.liftKernel_mul_right_mul_right hΘ hτ hτπ hL₀ w x _ hθ]
  have hJx : ∀ x w a b (c : E₃), J (σ (x * w)) ![F (x * w) a, F (x * w) b] (rightFrame (1 : S3) c) =
      J (σ x) ![F x a, F x b] (rightFrame (1 : S3) c) := by
    intro x w a b c
    have h4 : ∀ y, (fun j => F y (![a, b] j)) = ![F y a, F y b] := fun y =>
      funext fun j => by fin_cases j <;> rfl
    have h5 := fun i k => hconst x w ![a, b] (EuclideanSpace.single i 1) (EuclideanSpace.single k 1)
    simp only [h4] at h5
    rw [hval, hval]
    simp only [e, h5]
  refine ⟨J, fun b hb U s hs x hx a v w => (hJ b hb U s hs x hx a v w).congr' ?_,
    fun x a b c => ?_⟩
  · filter_upwards [nhdsWithin_le_nhds (hs.1.mem_nhds hx), self_mem_nhdsWithin] with y hy hne
    refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => congrArg _ ?_
    exact congrArg (fun T : (E₃ × E₃) [⋀^Fin 2]→L[ℝ] (E₃ →L[ℝ] E₃ →L[ℝ] ℝ) => T _ (b c) (b d))
      (heq (s x) (s y) (by rw [(hs.2.2 x hx).1, (hs.2.2 y hy).1]; exact Ne.symm hne))
  · let f := J (σ x)
    let D : E₃ →ₗ[ℝ] E₃ →ₗ[ℝ] E₃ →L[ℝ] ℝ := LinearMap.mk₂ ℝ (fun v w => f ![v, w])
      (fun v v' w => f.toAlternatingMap.map_vecCons_add ![w] v v')
      (fun r v w => f.toAlternatingMap.map_vecCons_smul ![w] r v)
      (fun v w w' => (f.curryLeft v).toAlternatingMap.map_vecCons_add ![] w w')
      (fun r v w => (f.curryLeft v).toAlternatingMap.map_vecCons_smul ![] r w)
    let V : E₃ →ₗ[ℝ] E₃ := (hd.derivEquiv x).toLinearMap ∘ₗ (rightFrame x).toLinearMap
    let T : E₃ →ₗ[ℝ] E₃ →ₗ[ℝ] E₃ →ₗ[ℝ] ℝ := (D.compl₁₂ V V).compr₂
      (LinearMap.lcomp ℝ ℝ (rightFrame (1 : S3)).toLinearMap ∘ₗ ContinuousLinearMap.coeLM ℝ)
    have hTJ : ∀ a b c, T a b c = J (σ x) ![F x a, F x b] (rightFrame (1 : S3) c) :=
      fun _ _ _ => rfl
    refine (apply_eq_of_turn (T := T) (fun a => ?_) (fun a b c => ?_) h1 h2 h3 a b c).trans ?_
    · refine LinearMap.ext fun c => ?_
      exact congrArg (fun l : E₃ →L[ℝ] ℝ => l (rightFrame (1 : S3) c))
        (f.toAlternatingMap.map_eq_zero_of_eq ![V a, V a] (i := 0) (j := 1) rfl (by decide))
    · have hw : x * (x⁻¹ * (circle α * x)) = circle α * x := mul_inv_cancel_left _ _
      have h4 := hJx x (x⁻¹ * (circle α * x)) (turn (circle α) a) (turn (circle α) b)
        (turn (circle β) c)
      have h5 : ∀ a, F (circle α * x) (turn (circle α) a) = F x a := fun a => by
        show (mfderiv (𝓡 3) (𝓡 3) π (circle α * x)
          (rightFrame (circle α * x) (turn (circle α) a)) : E₃) = _
        rw [← mfderiv_mul_left_rightFrame]
        exact hd.mfderiv_mul hα x _
      rw [hTJ, hTJ, ← h4, hw, h5, h5, hd.smul _ hα, hβ]
      refine (bracketContraction_smul hL₀ hJ _ _ _ _ _).trans (congrArg _ ?_)
      refine (adjoint_rightFrame _ _).trans (congrArg _ ?_)
      rw [← turn_mul, inv_mul_cancel, turn_one]
    · have h4 := tendsto_nhds_unique (hd.tendsto_liftKernel_sub hτ hp ht hτπ x
        ![EuclideanSpace.single 1 1, EuclideanSpace.single 2 1] (EuclideanSpace.single 1 1)
        (EuclideanSpace.single 2 1)) ((hm x).congr' (by
          filter_upwards [hd.eventually_ne x] with θ hθ
          unfold fibreKernel liftKernel
          rw [heq _ _ (by rwa [hd.proj, hd.proj])]))
      have h5 : ρ' (σ x) ![F x (EuclideanSpace.single 1 1), F x (EuclideanSpace.single 2 1)]
          (e 1) (e 2) = m / 2 := by
        rw [← h4, mul_div_cancel_left₀ _ two_ne_zero]
        exact congrArg (fun v : Fin 2 → E₃ => ρ' (σ x) v (e 1) (e 2))
          (funext fun j => by fin_cases j <;> rfl)
      rw [hTJ, hval, h5]
      refine congrArg (fun r => r * (a.ofLp ⨯₃ b.ofLp) 0 * c 0) ?_
      simp
      ring

end StatementNotions.Berger

end
