/-
Fredholm theory of `d/dt + A + B(t)` on paths with an exponential weight.
-/
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Cylinder.WeightedFredholm.Basic
import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.LinearAlgebra.Quotient.Basic

/-!
# Weighted Fredholm theory on the cylinder

Multiplication by `exp (φ t)` turns the equation with the term `B` into the one with the term
`B - φ'`.  So if `φ'` has limits `cp`, `cm` at the two ends and the ends of `A + B(t)` shifted by
these numbers have Green operators, the solutions of the homogeneous equation with `exp φ • v`
bounded form a space of finite dimension, and the right hand sides which have such a solution have
finite codimension in the weighted space, and hence in each of its subspaces.  The shifted end of
an operator with an eigenbasis has a Green operator when the shift is no eigenvalue.

At an end with a gap `μ` a solution takes the exponential rate of its right hand side, inside the
gap.  So slow paths, which grow more slowly than `exp (μ |t|)` after the weight, have the same
homogeneous solutions as bounded ones, and the same finite codimension of the range: this covers
the sections with decay at some rate, which no single weight does.

## Main definition

* `FarTopology.InstantonClosed.Cylinder.slowRange i A B φ μ`: the right hand sides of the paths
  growing more slowly than the gap.

## Main results

* `FarTopology.InstantonClosed.Cylinder.finiteDimensional_weightedKernel`: the kernel.
* `FarTopology.InstantonClosed.Cylinder.exists_weightedComplement`: the cokernel, with a basis in
  a prescribed space of right hand sides.
* `FarTopology.InstantonClosed.Cylinder.mem_weightedBounded_of_mem_slowBounded`: no slow growth.
* `FarTopology.InstantonClosed.Cylinder.exists_slowComplement`: the cokernel of slow paths.
-/

open Set Filter Topology Real
open scoped RealInnerProductSpace BoundedContinuousFunction

noncomputable section

namespace FarTopology.InstantonClosed.Cylinder

variable {ι S H : Type*} [AddCommGroup S] [Module ℝ S] [NormedAddCommGroup H]
  [InnerProductSpace ℝ H] {i A : S →ₗ[ℝ] H}

section End

variable [CompleteSpace H] {b : HilbertBasis ι ℝ H} {lam : ι → ℝ} {e : ι → S}
  {B₁ : H →L[ℝ] H} (hie : ∀ k, i (e k) = b k)
  (hAe : ∀ k, A (e k) + B₁ (b k) = lam k • b k)
  (hsymm : ∀ φ ψ, ⟪A φ, i ψ⟫ = ⟪i φ, A ψ⟫) (hB₁ : ∀ x y, ⟪B₁ x, y⟫ = ⟪x, B₁ y⟫)
  (hfin : ∀ N, ∃ F : Finset ι, ∀ k ∉ F, N ≤ |lam k|)

variable {I : H →L[ℝ] H} {J : S →ₗ[ℝ] S}

include hie hAe hsymm hB₁ hfin in
/-- **The shifted end with a complex structure.**  The end of an operator which commutes with the
complex structure `I` may in addition be moved by a multiple of `I`. -/
theorem exists_isEndOperator_shift_rotate {c : ℝ} (hc : ∀ k, lam k ≠ c)
    (hI : ∀ x, I (I x) = -x) (hskew : ∀ x y, ⟪I x, y⟫ = -⟪x, I y⟫)
    (hiJ : ∀ φ, i (J φ) = I (i φ)) (hAJ : ∀ φ, A (J φ) = I (A φ))
    (hBI : ∀ x, B₁ (I x) = I (B₁ x)) (r : ℝ) :
    ∃ G, IsEndOperator i A (B₁ - c • ContinuousLinearMap.id ℝ H + r • I) G := by
  obtain ⟨G, hG⟩ := exists_isEndOperator_shift hie hAe hsymm hB₁ hfin hc
  exact hG.exists_rotate hI hskew hiJ hAJ (fun x => by simp [hBI]) r

end End

section Complement

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- A subspace within the sum of `R` and a space of finite dimension has finitely many elements
which complement `R` with unique coefficients. -/
theorem exists_complement_of_le_sup {R V T₀ : Submodule ℝ E} [FiniteDimensional ℝ V]
    (hle : T₀ ≤ R ⊔ V) :
    ∃ (n : ℕ) (z : Fin n → E), (∀ j, z j ∈ T₀) ∧
      ∀ f ∈ T₀, ∃! c : Fin n → ℝ, f - ∑ j, c j • z j ∈ R := by
  let q : T₀ →ₗ[ℝ] E ⧸ R := R.mkQ ∘ₗ T₀.subtype
  have : FiniteDimensional ℝ (LinearMap.range q) := by
    refine Submodule.finiteDimensional_of_le (S₂ := V.map R.mkQ) ?_
    rintro _ ⟨f, rfl⟩
    obtain ⟨r, hr, x, hx, hrx⟩ := Submodule.mem_sup.1 (hle f.2)
    refine ⟨x, hx, ?_⟩
    simp only [q, LinearMap.comp_apply, Submodule.subtype_apply, Submodule.mkQ_apply, ← hrx,
      Submodule.Quotient.mk_add, (Submodule.Quotient.mk_eq_zero R).2 hr, zero_add]
  let γ := Module.finBasis ℝ (LinearMap.range q)
  choose z hz using fun j => (γ j).2
  refine ⟨_, fun j => (z j : E), fun j => (z j).2, fun f hf => ?_⟩
  have hiff : ∀ c : Fin _ → ℝ, f - ∑ j, c j • (z j : E) ∈ R ↔
      γ.equivFun.symm c = ⟨q ⟨f, hf⟩, LinearMap.mem_range_self q ⟨f, hf⟩⟩ := fun c => by
    rw [← Submodule.Quotient.eq, Module.Basis.equivFun_symm_apply, Subtype.ext_iff,
      Submodule.coe_sum]
    simp only [Submodule.coe_smul, ← hz, q, LinearMap.comp_apply, Submodule.subtype_apply,
      Submodule.mkQ_apply]
    rw [show (Submodule.Quotient.mk (∑ j, c j • (z j : E)) : E ⧸ R) =
      ∑ j, c j • Submodule.Quotient.mk (z j : E) from map_sum R.mkQ _ _ |>.trans (by simp)]
    exact eq_comm
  exact ⟨γ.equivFun ⟨q ⟨f, hf⟩, LinearMap.mem_range_self q ⟨f, hf⟩⟩,
    (hiff _).2 (γ.equivFun.symm_apply_apply _),
    fun c hc => by rw [← (hiff c).1 hc, LinearEquiv.apply_symm_apply]⟩

end Complement

section Weight

variable {B : ℝ → H →L[ℝ] H} {φ d : ℝ → ℝ} {f v : ℝ → H}

/-- A continuous path with limits at both ends is bounded. -/
theorem exists_norm_le_of_tendsto {E : Type*} [SeminormedAddCommGroup E] {g : ℝ → E} {p m : E}
    (hg : Continuous g) (hp : Tendsto g atTop (𝓝 p)) (hm : Tendsto g atBot (𝓝 m)) :
    ∃ C, ∀ t, ‖g t‖ ≤ C := by
  obtain ⟨a, ha⟩ := eventually_atTop.1 (hp.norm.eventually_le_const (lt_add_one ‖p‖))
  obtain ⟨a', ha'⟩ := eventually_atBot.1 (hm.norm.eventually_le_const (lt_add_one ‖m‖))
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := a') (b := a)).exists_bound_of_continuousOn hg.continuousOn
  refine ⟨max C (max (‖p‖ + 1) (‖m‖ + 1)), fun t => ?_⟩
  rcases le_or_gt t a' with h | h
  · exact (ha' t h).trans (le_max_of_le_right (le_max_right _ _))
  rcases le_or_gt a t with h' | h'
  · exact (ha t h').trans (le_max_of_le_right (le_max_left _ _))
  · exact (hC t ⟨h.le, h'.le⟩).trans (le_max_left _ _)

variable {Bp Bm : H →L[ℝ] H} {cp cm : ℝ} {Gp Gm : (ℝ →ᵇ H) →L[ℝ] (ℝ →ᵇ H)}
  (hφ : ∀ t, HasDerivAt φ (d t) t) (hd : Continuous d) (hdp : Tendsto d atTop (𝓝 cp))
  (hdm : Tendsto d atBot (𝓝 cm)) (hB : Continuous B) (hBp : Tendsto B atTop (𝓝 Bp))
  (hBm : Tendsto B atBot (𝓝 Bm))
  (hp : IsEndOperator i A (Bp - cp • ContinuousLinearMap.id ℝ H) Gp)
  (hm : IsEndOperator i A (Bm - cm • ContinuousLinearMap.id ℝ H) Gm)

omit [InnerProductSpace ℝ H] in
/-- A limit at `∞` in the form used by the unweighted theory. -/
theorem forall_exists_norm_sub_le {E : Type*} [SeminormedAddCommGroup E] {g : ℝ → E} {p m : E}
    (hp : Tendsto g atTop (𝓝 p)) (hm : Tendsto g atBot (𝓝 m)) :
    (∀ η > 0, ∃ a, ∀ t, a ≤ t → ‖g t - p‖ ≤ η) ∧
      ∀ η > 0, ∃ a, ∀ t, t ≤ -a → ‖g t - m‖ ≤ η := by
  refine ⟨fun η hη => ?_, fun η hη => ?_⟩
  · obtain ⟨a, ha⟩ := eventually_atTop.1 (hp (Metric.closedBall_mem_nhds p hη))
    exact ⟨a, fun t ht => by simpa [dist_eq_norm] using ha t ht⟩
  · obtain ⟨a, ha⟩ := eventually_atBot.1 (hm (Metric.closedBall_mem_nhds m hη))
    exact ⟨-a, fun t ht => by simpa [dist_eq_norm] using ha t (by linarith)⟩

include hd hdp hdm hB hBp hBm in
/-- The term of order zero after the weight, as a bounded continuous path with its limits. -/
theorem exists_weightedTerm :
    ∃ B' : ℝ →ᵇ (H →L[ℝ] H), (∀ t, B' t = B t - d t • ContinuousLinearMap.id ℝ H) ∧
      (∀ η > 0, ∃ a, ∀ t, a ≤ t → ‖B' t - (Bp - cp • ContinuousLinearMap.id ℝ H)‖ ≤ η) ∧
      ∀ η > 0, ∃ a, ∀ t, t ≤ -a → ‖B' t - (Bm - cm • ContinuousLinearMap.id ℝ H)‖ ≤ η := by
  have htp := hBp.sub (hdp.smul_const (ContinuousLinearMap.id ℝ H))
  have htm := hBm.sub (hdm.smul_const (ContinuousLinearMap.id ℝ H))
  have hc : Continuous fun t => B t - d t • ContinuousLinearMap.id ℝ H :=
    hB.sub (hd.smul continuous_const)
  obtain ⟨C, hC⟩ := exists_norm_le_of_tendsto hc htp htm
  exact ⟨BoundedContinuousFunction.ofNormedAddCommGroup _ hc C hC, fun t => rfl,
    forall_exists_norm_sub_le htp htm⟩

include hφ hd hdp hdm hB hBp hBm hp hm in
/-- **The weighted kernel.**  The homogeneous solutions in a weighted space form a space of
finite dimension. -/
theorem finiteDimensional_weightedKernel :
    FiniteDimensional ℝ (weightedKernel i A B φ) := by
  obtain ⟨B', hB', hlp, hlm⟩ := exists_weightedTerm hd hdp hdm hB hBp hBm
  obtain ⟨K, hK, hmem⟩ := exists_finiteDimensional_solutions hp hm hlp hlm
  have hφc : Continuous φ := continuous_iff_continuousAt.2 fun t => (hφ t).continuousAt
  let T : weightedKernel i A B φ →ₗ[ℝ] K :=
    { toFun := fun v => ⟨BoundedContinuousFunction.ofNormedAddCommGroup
          (fun t => exp (φ t) • (v : ℝ → H) t) ((continuous_exp.comp hφc).smul v.2.1.1)
          v.2.1.2.choose v.2.1.2.choose_spec, hmem _ (by
          have h := v.2.2.expSmul hφ
          simp only [Pi.zero_apply, smul_zero] at h
          rwa [show ⇑B' = fun s => B s - d s • ContinuousLinearMap.id ℝ H from funext hB'])⟩
      map_add' := fun v w => by ext t; simp
      map_smul' := fun a v => by ext t; simp [smul_comm a] }
  refine FiniteDimensional.of_injective T fun v w h => Subtype.ext (funext fun t => ?_)
  have h' : exp (φ t) • (v : ℝ → H) t = exp (φ t) • (w : ℝ → H) t :=
    congrArg (fun u : K => (u : ℝ →ᵇ H) t) h
  exact smul_right_injective H (exp_ne_zero _) h'

include hφ hd hdp hdm hB hBp hBm hp hm in
/-- Up to a space of finite dimension every right hand side in a weighted space has a solution in
that space. -/
theorem exists_finiteDimensional_weightedBounded_le [CompleteSpace H] :
    ∃ V : Submodule ℝ (ℝ → H), FiniteDimensional ℝ V ∧
      weightedBounded φ ≤ weightedRange i A B φ ⊔ V := by
  obtain ⟨B', hB', hlp, hlm⟩ := exists_weightedTerm hd hdp hdm hB hBp hBm
  obtain ⟨V, hV, hsol⟩ := exists_finiteDimensional_cokernel hp hm hlp hlm
  have hφc : Continuous φ := continuous_iff_continuousAt.2 fun t => (hφ t).continuousAt
  let R : (ℝ →ᵇ H) →ₗ[ℝ] (ℝ → H) :=
    { toFun := fun g t => exp (-φ t) • g t
      map_add' := fun g g' => by ext t; simp
      map_smul' := fun a g => by ext t; simp [smul_comm a] }
  refine ⟨V.map R, inferInstance, fun f hf => ?_⟩
  let f' : ℝ →ᵇ H := BoundedContinuousFunction.ofNormedAddCommGroup
    (fun t => exp (φ t) • f t) ((continuous_exp.comp hφc).smul hf.1) hf.2.choose hf.2.choose_spec
  obtain ⟨v, g, hw, hg⟩ := hsol f'
  have hcancel : ∀ (x : H) t, exp (φ t) • exp (-φ t) • x = x := fun x t => by
    rw [smul_smul, ← exp_add, add_neg_cancel, exp_zero, one_smul]
  refine Submodule.mem_sup.2 ⟨R g, ⟨R v, ⟨((continuous_exp.comp hφc.neg).smul v.continuous),
    ‖v‖, fun t => ?_⟩, IsWeak.of_expSmul hφ ?_⟩, R (f' - g), ⟨_, hg, rfl⟩, ?_⟩
  · show ‖exp (φ t) • exp (-φ t) • v t‖ ≤ _
    rw [hcancel]
    exact v.norm_coe_le_norm t
  · simp only [R, LinearMap.coe_mk, AddHom.coe_mk, hcancel]
    rwa [show ⇑B' = fun s => B s - d s • ContinuousLinearMap.id ℝ H from funext hB'] at hw
  · funext t
    simp only [map_sub, Pi.add_apply, Pi.sub_apply, add_sub_cancel]
    simp only [R, f', LinearMap.coe_mk, AddHom.coe_mk,
      BoundedContinuousFunction.coe_ofNormedAddCommGroup, smul_smul, ← exp_add, neg_add_cancel,
      exp_zero, one_smul]

include hφ hd hdp hdm hB hBp hBm hp hm in
/-- **The weighted cokernel.**  In every space `T₀` of weighted right hand sides finitely many
elements complement, with unique coefficients, those which have a weighted solution. -/
theorem exists_weightedComplement [CompleteSpace H] {T₀ : Submodule ℝ (ℝ → H)}
    (hT₀ : T₀ ≤ weightedBounded φ) :
    ∃ (n : ℕ) (z : Fin n → ℝ → H), (∀ j, z j ∈ T₀) ∧
      ∀ f ∈ T₀, ∃! c : Fin n → ℝ, f - ∑ j, c j • z j ∈ weightedRange i A B φ := by
  obtain ⟨V, hV, hle⟩ :=
    exists_finiteDimensional_weightedBounded_le hφ hd hdp hdm hB hBp hBm hp hm
  exact exists_complement_of_le_sup (hT₀.trans hle)

end Weight

section Gap

variable {B : ℝ → H →L[ℝ] H} {B₀ : H →L[ℝ] H} {μ : ℝ} {f v : ℝ → H}

variable {χ d : ℝ → ℝ} {T : Set ℝ} {a b C : ℝ}

variable {κ K : ℝ}

/-- A right hand side `q • f` at one end, bounded for a weight `exp (a t)` in the gap, is solved
there up to a remainder which is bounded. -/
theorem IsEndGap.exists_correction (hg : IsEndGap i A B₀ μ) (ha : |a| < μ)
    (hχ : ∀ t, HasDerivAt χ (d t) t) (hdc : Continuous d) (hχ1 : ∀ t, |χ t| ≤ 1)
    {q : ℝ → ℝ} (hqc : Continuous q) (hqT : ∀ t, q t ≠ 0 → t ∈ T) (hq1 : ∀ t, |q t| ≤ 1)
    (hqχ : ∀ t, χ t * q t = q t) (hT : ∀ t, t ∉ T → χ t = 0 ∧ d t = 0) {D K : ℝ}
    (hD : ∀ t, |d t| * exp (-a * t) ≤ D) (hK : ∀ t ∈ T, exp (-a * t) * ‖B t - B₀‖ ≤ K)
    (hBc : Continuous B) (hfc : Continuous f) (hfa : ∀ t ∈ T, ‖exp (a * t) • f t‖ ≤ C) :
    ∃ (u r : ℝ → H) (C' : ℝ), Continuous u ∧ Continuous r ∧
      (∀ t, ‖exp (a * t) • u t‖ ≤ C') ∧ (∀ t, t ∉ T → u t = 0) ∧ (∀ t, ‖r t‖ ≤ C') ∧
      IsWeak i A B (fun t => q t • f t + r t) u := by
  obtain ⟨G, hG⟩ := hg.exists_end (-a) (by rwa [abs_neg])
  let k : ℝ →ᵇ H := BoundedContinuousFunction.ofNormedAddCommGroup
    (fun t => exp (a * t) • q t • f t) (by fun_prop) (max C 0) fun t => by
      by_cases h : q t = 0
      · simp [h]
      · rw [smul_comm, norm_smul, Real.norm_eq_abs]
        exact (mul_le_of_le_one_left (norm_nonneg _) (hq1 t)).trans
          ((hfa t (hqT t h)).trans (le_max_left _ _))
  set w : ℝ → H := fun t => exp (-a * t) • G k t with hwdef
  have hcancel : ∀ (x : H) t, exp (a * t) • exp (-a * t) • x = x := fun x t => by
    rw [smul_smul, ← exp_add, neg_mul, add_neg_cancel, exp_zero, one_smul]
  have hw : IsWeak i A (fun _ => B₀) (fun t => q t • f t) w := by
    refine IsWeak.of_expSmul (φ := fun t => a * t) (d := fun _ => a)
      (fun t => by simpa using (hasDerivAt_id t).const_mul a) ?_
    have := hG.isWeak k
    simp only [hwdef, hcancel, sub_eq_add_neg, ← neg_smul]
    exact this
  have hχc : Continuous χ := continuous_iff_continuousAt.2 fun t => (hχ t).continuousAt
  have hwc : Continuous w := by fun_prop
  refine ⟨fun t => χ t • w t, fun t => d t • w t + (B t - B₀) (χ t • w t),
    ‖G k‖ + |D| * ‖G k‖ + |K| * ‖G k‖, by fun_prop, by fun_prop, fun t => ?_,
    fun t ht => by simp [(hT t ht).1], fun t => ?_, ?_⟩
  · rw [smul_comm, hwdef, hcancel, norm_smul, Real.norm_eq_abs]
    refine (mul_le_of_le_one_left (norm_nonneg _) (hχ1 t)).trans ?_
    nlinarith [(G k).norm_coe_le_norm t, abs_nonneg D, abs_nonneg K, norm_nonneg (G k)]
  · by_cases ht : t ∈ T
    · refine (norm_add_le _ _).trans ?_
      have h1 : ‖d t • w t‖ ≤ |D| * ‖G k‖ := by
        rw [hwdef, smul_smul, norm_smul, Real.norm_eq_abs, abs_mul, abs_exp]
        exact mul_le_mul ((hD t).trans (le_abs_self D)) ((G k).norm_coe_le_norm t) (norm_nonneg _)
          (abs_nonneg D)
      have h2 : ‖(B t - B₀) (χ t • w t)‖ ≤ |K| * ‖G k‖ := by
        rw [map_smul, norm_smul, Real.norm_eq_abs]
        refine (mul_le_of_le_one_left (norm_nonneg _) (hχ1 t)).trans ?_
        refine ((B t - B₀).le_opNorm _).trans ?_
        rw [hwdef, norm_smul, Real.norm_eq_abs, abs_exp, ← mul_assoc, mul_comm ‖B t - B₀‖]
        exact mul_le_mul ((hK t ht).trans (le_abs_self K)) ((G k).norm_coe_le_norm t)
          (norm_nonneg _) (abs_nonneg K)
      linarith [norm_nonneg (G k)]
    · simp only [(hT t ht).1, (hT t ht).2, zero_smul, map_zero, add_zero, norm_zero]
      positivity
  · convert (hw.timeSmul hχ).change B using 1
    funext t
    rw [smul_smul, hqχ t]
    abel_nf

end Gap

section Slow

variable {B : ℝ → H →L[ℝ] H} {φ d : ℝ → ℝ} {Bp Bm : H →L[ℝ] H} {cp cm μ κ K : ℝ}

variable (i A B) in
/-- The right hand sides of the slow paths. -/
def slowRange (φ : ℝ → ℝ) (μ : ℝ) : Submodule ℝ (ℝ → H) where
  carrier := {f | ∃ v ∈ slowBounded φ μ, IsWeak i A B f v}
  zero_mem' := ⟨0, zero_mem _, fun ψ t => by simpa using hasDerivAt_const t (0 : ℝ)⟩
  add_mem' := fun {x y} ⟨u, hu, hx⟩ ⟨w, hw, hy⟩ => ⟨u + w, add_mem hu hw, hx.add hy⟩
  smul_mem' := fun a x ⟨u, hu, hx⟩ => ⟨a • u, Submodule.smul_mem _ a hu, hx.smul a⟩

variable (hφ : ∀ t, HasDerivAt φ (d t) t) (hd : Continuous d) (hB : Continuous B)
  (hμκ : μ ≤ κ)
  (hKp : ∀ t, 0 ≤ t → ‖B t - d t • ContinuousLinearMap.id ℝ H -
    (Bp - cp • ContinuousLinearMap.id ℝ H)‖ ≤ K * exp (-κ * t))
  (hKm : ∀ t, t ≤ 0 → ‖B t - d t • ContinuousLinearMap.id ℝ H -
    (Bm - cm • ContinuousLinearMap.id ℝ H)‖ ≤ K * exp (κ * t))
  (hp : IsEndGap i A (Bp - cp • ContinuousLinearMap.id ℝ H) μ)
  (hm : IsEndGap i A (Bm - cm • ContinuousLinearMap.id ℝ H) μ)

include hφ hd hB hμκ hKp hKm hp hm in
/-- **No slow growth.**  A slow solution of the homogeneous equation is bounded for the weight. -/
theorem mem_weightedBounded_of_mem_slowBounded {v : ℝ → H} (hv : v ∈ slowBounded φ μ)
    (h : IsWeak i A B 0 v) : v ∈ weightedBounded φ := by
  obtain ⟨hvc, s, hs, C, hC⟩ := hv
  have hφc : Continuous φ := continuous_iff_continuousAt.2 fun t => (hφ t).continuousAt
  have hw := h.expSmul hφ
  simp only [Pi.zero_apply, smul_zero] at hw
  set r := max s 0
  have hr : |r| < μ := by
    rw [abs_of_nonneg (le_max_right _ _)]
    exact max_lt hs hp.pos
  have hC0 : 0 ≤ C := by simpa using (norm_nonneg _).trans (hC 0)
  have hCr : ∀ t, ‖exp (φ t) • v t‖ ≤ C * exp (r * |t|) := fun t => (hC t).trans
    (mul_le_mul_of_nonneg_left (exp_le_exp.2
      (mul_le_mul_of_nonneg_right (le_max_left s 0) (abs_nonneg t))) hC0)
  have hrκ : r - 0 ≤ κ := by
    rw [sub_zero]
    exact ((le_abs_self r).trans hr.le).trans hμκ
  obtain ⟨C₁, hC₁⟩ := hp.exists_norm_le_exp_atTop hr (by simpa using hp.pos) (le_max_right s 0)
    hrκ (by fun_prop) hKp hw continuous_const (by fun_prop) (C := C)
    (fun t ht => by simpa [abs_of_nonneg ht] using hCr t) (fun t _ => by simpa using hC0)
  obtain ⟨C₂, hC₂⟩ := hm.exists_norm_le_exp_atBot hr (by simpa using hm.pos) (le_max_right s 0)
    hrκ (by fun_prop) hKm hw continuous_const (by fun_prop) (C := C)
    (fun t ht => by simpa [abs_of_nonpos ht, neg_mul, mul_neg] using hCr t)
    (fun t _ => by simpa using hC0)
  refine ⟨hvc, max C₁ C₂, fun t => ?_⟩
  rcases le_total 0 t with ht | ht
  · simpa using (hC₁ t ht).trans (mul_le_mul_of_nonneg_right (le_max_left C₁ C₂) (exp_nonneg _))
  · simpa using (hC₂ t ht).trans (mul_le_mul_of_nonneg_right (le_max_right C₁ C₂) (exp_nonneg _))

include hφ hd hB hμκ hKp hKm hp hm in
/-- A slow right hand side has a slow solution up to a bounded one. -/
theorem slowBounded_le_slowRange_sup :
    slowBounded φ μ ≤ slowRange i A B φ μ ⊔ weightedBounded φ := by
  rintro f ⟨hfc, s, hs, C, hC⟩
  have hφc : Continuous φ := continuous_iff_continuousAt.2 fun t => (hφ t).continuousAt
  set r := max s 0
  have hr : |r| < μ := by
    rw [abs_of_nonneg (le_max_right _ _)]
    exact max_lt hs hp.pos
  have hC0 : 0 ≤ C := by simpa using (norm_nonneg _).trans (hC 0)
  have hrκ : r ≤ κ := ((le_abs_self r).trans hr.le).trans hμκ
  set g : ℝ → H := fun t => exp (φ t) • f t
  have hg : ∀ t, ‖g t‖ ≤ C * exp (r * |t|) := fun t => (hC t).trans
    (mul_le_mul_of_nonneg_left (exp_le_exp.2
      (mul_le_mul_of_nonneg_right (le_max_left s 0) (abs_nonneg t))) hC0)
  obtain ⟨Cd, hCd, hstep⟩ := exists_step
  obtain ⟨χ, e, hχ, he, hχ01, hχ0, hχ1, heC, he0⟩ := hstep 0
  obtain ⟨ξ, e', hξ, he', hξ01, hξ0, hξ1, he'C, he'0⟩ := hstep (-1)
  set p : ℝ → ℝ := fun t => max 0 (min 1 (t - 1)) with hpdef
  set m : ℝ → ℝ := fun t => max 0 (min 1 (-t - 1)) with hmdef
  set Bw := fun t => B t - d t • ContinuousLinearMap.id ℝ H
  obtain ⟨D, hD⟩ := exists_norm_le_of_eq_zero
    (g := fun t => |e t| * exp (- -r * t)) (by fun_prop) (p := 0) (q := 1)
    (fun t ht => by simp [he0 t (by simpa using ht)])
  obtain ⟨D', hD'⟩ := exists_norm_le_of_eq_zero
    (g := fun t => |e' t| * exp (-r * t)) (by fun_prop) (p := -1) (q := 0)
    (fun t ht => by simp [he'0 t (by simpa using ht)])
  have h01 : ∀ x : ℝ, |max 0 (min 1 x)| ≤ 1 := fun x => by
    rw [abs_of_nonneg (le_max_left _ _)]
    exact max_le zero_le_one (min_le_left _ _)
  obtain ⟨u, x, Cu, huc, hxc, hu, hu0, hx, huw⟩ := hp.exists_correction (a := -r) (T := Ici 0)
    (B := Bw) (f := g) (C := C) (D := D) (K := |K|) (by rwa [abs_neg]) hχ he
    (fun t => abs_le.2 ⟨by linarith [(hχ01 t).1], (hχ01 t).2⟩) (q := p) (by fun_prop)
    (fun t ht => show (_ : ℝ) ≤ _ from le_of_not_gt fun h => ht (max_eq_left ((min_le_right _ _).trans
      (by linarith : t - 1 ≤ (0 : ℝ)))))
    (fun t => h01 _) (fun t => by
      rcases le_or_gt t 1 with h | h
      · rw [show p t = 0 from max_eq_left ((min_le_right _ _).trans (by linarith)), mul_zero]
      · rw [hχ1 t (by linarith), one_mul])
    (fun t ht => ⟨hχ0 t (le_of_not_ge ht), he0 t (.inl (not_le.1 ht))⟩)
    (fun t => (le_abs_self _).trans (hD t))
    (fun t (ht : 0 ≤ t) => by
      refine (mul_le_mul_of_nonneg_left ((hKp t ht).trans
        (mul_le_mul_of_nonneg_right (le_abs_self K) (exp_nonneg _))) (exp_nonneg _)).trans ?_
      rw [mul_left_comm, ← exp_add]
      exact mul_le_of_le_one_right (abs_nonneg K) (exp_le_one_iff.2 (by nlinarith)))
    (by fun_prop) (by fun_prop) fun t (ht : 0 ≤ t) => by
      rw [norm_smul, Real.norm_eq_abs, abs_exp, neg_mul, exp_neg, inv_mul_le_iff₀ (exp_pos _),
        mul_comm]
      simpa [abs_of_nonneg ht] using hg t
  obtain ⟨u', x', Cu', huc', hxc', hu', hu0', hx', huw'⟩ := hm.exists_correction (a := r)
    (T := Iic 0) (B := Bw) (f := g) (C := C) (D := D') (K := |K|) hr
    (χ := fun t => 1 - ξ t) (d := fun t => -e' t) (fun t => by simpa using (hξ t).const_sub 1)
    he'.neg (fun t => abs_le.2 ⟨by linarith [(hξ01 t).2], by linarith [(hξ01 t).1]⟩) (q := m)
    (by fun_prop)
    (fun t ht => show (_ : ℝ) ≤ _ from le_of_not_gt fun h => ht (max_eq_left ((min_le_right _ _).trans
      (by linarith : -t - 1 ≤ (0 : ℝ)))))
    (fun t => h01 _) (fun t => by
      rcases le_or_gt t (-1) with h | h
      · rw [hξ0 t h, sub_zero, one_mul]
      · rw [show m t = 0 from max_eq_left ((min_le_right _ _).trans (by linarith)), mul_zero])
    (fun t ht => ⟨by rw [hξ1 t (by linarith [not_le.1 (mt Set.mem_Iic.2 ht)]), sub_self],
      by rw [he'0 t (.inr (by linarith [not_le.1 (mt Set.mem_Iic.2 ht)])), neg_zero]⟩)
    (fun t => by simpa using (le_abs_self _).trans (hD' t))
    (fun t (ht : t ≤ 0) => by
      refine (mul_le_mul_of_nonneg_left ((hKm t ht).trans
        (mul_le_mul_of_nonneg_right (le_abs_self K) (exp_nonneg _))) (exp_nonneg _)).trans ?_
      rw [mul_left_comm, ← exp_add]
      exact mul_le_of_le_one_right (abs_nonneg K) (exp_le_one_iff.2 (by nlinarith)))
    (by fun_prop) (by fun_prop) fun t (ht : t ≤ 0) => by
      rw [norm_smul, Real.norm_eq_abs, abs_exp]
      have h := hg t
      rw [abs_of_nonpos ht, mul_neg, exp_neg, ← div_eq_mul_inv, le_div_iff₀ (exp_pos _),
        mul_comm] at h
      exact h
  set R : ℝ → H := fun t => exp (-φ t) • ((p t • g t + x t) + (m t • g t + x' t))
  have hcancel : ∀ (y : H) t, exp (φ t) • exp (-φ t) • y = y := fun y t => by
    rw [smul_smul, ← exp_add, add_neg_cancel, exp_zero, one_smul]
  have hR : R ∈ slowRange i A B φ μ := by
    refine ⟨fun t => exp (-φ t) • (u t + u' t), ⟨by fun_prop, r, ((le_abs_self r).trans_lt hr),
      max Cu 0 + max Cu' 0, fun t => ?_⟩, IsWeak.of_expSmul hφ ?_⟩
    · rw [hcancel, add_mul]
      refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
      · by_cases ht : 0 ≤ t
        · have h := hu t
          rw [norm_smul, Real.norm_eq_abs, abs_exp, neg_mul, exp_neg,
            inv_mul_le_iff₀ (exp_pos _), mul_comm] at h
          rw [abs_of_nonneg ht]
          exact h.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (exp_nonneg _))
        · rw [hu0 t ht, norm_zero]
          positivity
      · by_cases ht : t ≤ 0
        · have h := hu' t
          rw [norm_smul, Real.norm_eq_abs, abs_exp, ← le_div_iff₀' (exp_pos _), div_eq_mul_inv,
            ← exp_neg] at h
          rw [abs_of_nonpos ht, mul_neg]
          exact h.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (exp_nonneg _))
        · rw [hu0' t ht, norm_zero]
          positivity
    · simp only [R, hcancel]
      exact huw.add huw'
  refine Submodule.mem_sup.2 ⟨R, hR, f - R, ⟨by fun_prop, |C| * exp (2 * r) + |Cu| + |Cu'|,
    fun t => ?_⟩, add_sub_cancel R f⟩
  rw [Pi.sub_apply, smul_sub]
  show ‖g t - exp (φ t) • R t‖ ≤ _
  simp only [R, hcancel]
  rw [show g t - ((p t • g t + x t) + (m t • g t + x' t)) =
    (1 - p t - m t) • g t + -x t + -x' t by module]
  refine norm_add₃_le.trans (add_le_add (add_le_add ?_ ?_) ?_)
  · rcases le_or_gt |t| 2 with h | h
    · rw [norm_smul, Real.norm_eq_abs]
      have h1 : |1 - p t - m t| ≤ 1 := by
        rcases le_total 0 t with h0 | h0
        · rw [show m t = 0 from max_eq_left ((min_le_right _ _).trans (by linarith)), sub_zero,
            abs_le]
          constructor <;> linarith [le_max_left (0 : ℝ) (min 1 (t - 1)),
            max_le (zero_le_one (α := ℝ)) (min_le_left (1 : ℝ) (t - 1))]
        · rw [show p t = 0 from max_eq_left ((min_le_right _ _).trans (by linarith)), sub_zero,
            abs_le]
          constructor <;> linarith [le_max_left (0 : ℝ) (min 1 (-t - 1)),
            max_le (zero_le_one (α := ℝ)) (min_le_left (1 : ℝ) (-t - 1))]
      refine ((mul_le_of_le_one_left (norm_nonneg _) h1).trans (hg t)).trans ?_
      refine mul_le_mul (le_abs_self C) (exp_le_exp.2 ?_) (exp_nonneg _) (abs_nonneg C)
      nlinarith [le_max_right s 0]
    · have h1 : 1 - p t - m t = 0 := by
        rcases lt_abs.1 h with h | h
        · simp only [hpdef, hmdef, min_eq_left (by linarith : (1 : ℝ) ≤ t - 1),
            min_eq_right (by linarith : -t - 1 ≤ (1 : ℝ)), max_eq_right zero_le_one,
            max_eq_left (by linarith : -t - 1 ≤ (0 : ℝ))]
          ring
        · simp only [hpdef, hmdef, min_eq_left (by linarith : (1 : ℝ) ≤ -t - 1),
            min_eq_right (by linarith : t - 1 ≤ (1 : ℝ)), max_eq_right zero_le_one,
            max_eq_left (by linarith : t - 1 ≤ (0 : ℝ))]
          ring
      rw [h1, zero_smul, norm_zero]
      positivity
  · rw [norm_neg]
    exact (hx t).trans (le_abs_self _)
  · rw [norm_neg]
    exact (hx' t).trans (le_abs_self _)

include hφ hd hB hμκ hKp hKm hp hm in
/-- **The cokernel of slow paths.**  In every space `T₀` of slow right hand sides finitely many
elements complement, with unique coefficients, those which have a slow solution. -/
theorem exists_slowComplement [CompleteSpace H] (hdp : Tendsto d atTop (𝓝 cp))
    (hdm : Tendsto d atBot (𝓝 cm)) (hBp : Tendsto B atTop (𝓝 Bp))
    (hBm : Tendsto B atBot (𝓝 Bm)) {T₀ : Submodule ℝ (ℝ → H)} (hT₀ : T₀ ≤ slowBounded φ μ) :
    ∃ (n : ℕ) (z : Fin n → ℝ → H), (∀ j, z j ∈ T₀) ∧
      ∀ f ∈ T₀, ∃! c : Fin n → ℝ, f - ∑ j, c j • z j ∈ slowRange i A B φ μ := by
  obtain ⟨Gp, hGp⟩ := hp.exists_end 0 (by simpa using hp.pos)
  obtain ⟨Gm, hGm⟩ := hm.exists_end 0 (by simpa using hm.pos)
  rw [zero_smul, add_zero] at hGp hGm
  obtain ⟨V, hV, hle⟩ :=
    exists_finiteDimensional_weightedBounded_le hφ hd hdp hdm hB hBp hBm hGp hGm
  refine exists_complement_of_le_sup (V := V) ((hT₀.trans
    (slowBounded_le_slowRange_sup hφ hd hB hμκ hKp hKm hp hm)).trans
      (sup_le le_sup_left (hle.trans (sup_le_sup_right ?_ V))))
  rintro f ⟨v, ⟨hvc, C, hC⟩, h⟩
  exact ⟨v, ⟨hvc, 0, hp.pos, C, fun t => by simpa using hC t⟩, h⟩

end Slow

end FarTopology.InstantonClosed.Cylinder
