/-
Gauge transformations of trajectories.
-/
import Canon.Lemmas.TopologicalTheories.InstantonFloer.Translation
import Canon.Lemmas.InstantonFloer.Closed.GradientCovariance
import Mathlib.Data.Set.Finite.List

/-!
# Gauge transformations of trajectories

Multiplication by a smooth function loses at most a constant in each bound on derivatives along
the frame, so conjugation by a gauge transformation keeps exponential decay.  As the vector field
is covariant, a time independent gauge transformation carries trajectories to trajectories.

## Main results

* `FarTopology.InstantonClosed.exists_norm_iteratedDeriv_mul_le`: derivatives of products.
* `FarTopology.InstantonClosed.isFlowLine_gaugeTransform`: covariance of trajectories.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Filter

noncomputable section

namespace FarTopology.InstantonClosed

open InstantonFloer.Closed

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} (e : OrientedFrame o)

/-- The derivatives along the frame add. -/
theorem iteratedDeriv_add (w : List (Fin 3)) {f g : M → ℍ[ℝ]}
    (hf : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ f) (hg : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ g) :
    e.iteratedDeriv w (fun x => f x + g x) =
      fun x => e.iteratedDeriv w f x + e.iteratedDeriv w g x := by
  induction w with
  | nil => rfl
  | cons i v ih =>
    show e.deriv i (e.iteratedDeriv v _) = _
    rw [ih]
    funext x
    exact e.deriv_fun_add i ((e.contMDiff_iteratedDeriv v hf x).mdifferentiableAt (by simp))
      ((e.contMDiff_iteratedDeriv v hg x).mdifferentiableAt (by simp))

/-- The derivative along a word ending in a letter. -/
theorem iteratedDeriv_append_singleton (v : List (Fin 3)) (i : Fin 3) (f : M → ℍ[ℝ]) :
    e.iteratedDeriv (v ++ [i]) f = e.iteratedDeriv v (e.deriv i f) := by
  simp [OrientedFrame.iteratedDeriv]

omit [IsManifold (𝓡 3) ∞ M] in
/-- The product of two smooth quaternion valued functions is smooth. -/
theorem contMDiff_mul_quaternion {f g : M → ℍ[ℝ]}
    (hf : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ f) (hg : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ g) :
    ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ fun x => f x * g x :=
  contDiff_mul.comp_contMDiff (hf.prodMk_space hg)

/-- **The derivatives of a product with a fixed smooth factor are bounded by those of the
other.** -/
theorem exists_norm_iteratedDeriv_mul_le [CompactSpace M] (n : ℕ) :
    ∀ p q : M → ℍ[ℝ], ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ p → ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ q →
      ∃ L : ℝ, 0 ≤ L ∧ ∀ (f : M → ℍ[ℝ]) (R : ℝ), ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ f → 0 ≤ R →
        (∀ v : List (Fin 3), v.length ≤ n → ∀ x, ‖e.iteratedDeriv v f x‖ ≤ R) →
        ∀ w : List (Fin 3), w.length ≤ n → ∀ x,
          ‖e.iteratedDeriv w (fun y => p y * f y * q y) x‖ ≤ L * R := by
  induction n with
  | zero =>
    intro p q hp hq
    obtain ⟨Cp, hCp⟩ := isCompact_univ.exists_bound_of_continuousOn hp.continuous.continuousOn
    obtain ⟨Cq, hCq⟩ := isCompact_univ.exists_bound_of_continuousOn hq.continuous.continuousOn
    refine ⟨|Cp| * |Cq|, by positivity, fun f R _ hR hf w hw x => ?_⟩
    obtain rfl : w = [] := List.length_eq_zero_iff.1 (Nat.le_zero.1 hw)
    show ‖p x * f x * q x‖ ≤ _
    rw [norm_mul, norm_mul, mul_right_comm |Cp| |Cq| R]
    exact mul_le_mul (mul_le_mul ((hCp x trivial).trans (le_abs_self Cp)) (hf [] le_rfl x)
      (norm_nonneg _) (abs_nonneg _)) ((hCq x trivial).trans (le_abs_self Cq)) (norm_nonneg _)
      (by positivity)
  | succ n ih =>
    intro p q hp hq
    obtain ⟨L₀, hL₀, h₀⟩ := ih p q hp hq
    have hb : ∀ i, ∃ L, 0 ≤ L ∧ ∀ (f : M → ℍ[ℝ]) (R : ℝ), ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ f →
        0 ≤ R → (∀ v : List (Fin 3), v.length ≤ n + 1 → ∀ x, ‖e.iteratedDeriv v f x‖ ≤ R) →
        ∀ w : List (Fin 3), w.length ≤ n → ∀ x,
          ‖e.iteratedDeriv w (e.deriv i fun y => p y * f y * q y) x‖ ≤ L * R := by
      intro i
      obtain ⟨L₁, hL₁, h₁⟩ := ih (e.deriv i p) q (e.contMDiff_deriv i hp) hq
      obtain ⟨L₂, hL₂, h₂⟩ := ih p (e.deriv i q) hp (e.contMDiff_deriv i hq)
      refine ⟨L₁ + L₀ + L₂, by positivity, fun f R hf hR hfR w hw x => ?_⟩
      have hdf := e.contMDiff_deriv i hf
      have hm : ∀ {φ : M → ℍ[ℝ]}, ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ φ → ∀ y,
          MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) φ y := fun hφ y =>
        (hφ y).mdifferentiableAt (by simp)
      have hexp : (e.deriv i fun y => p y * f y * q y) = fun y =>
          (e.deriv i p y * f y * q y + p y * e.deriv i f y * q y) + p y * f y * e.deriv i q y := by
        funext y
        rw [e.deriv_fun_mul i (hm (contMDiff_mul_quaternion hp hf) y) (hm hq y),
          e.deriv_fun_mul i (hm hp y) (hm hf y), add_mul]
        abel
      have s₁ := contMDiff_mul_quaternion (contMDiff_mul_quaternion (e.contMDiff_deriv i hp) hf) hq
      have s₂ := contMDiff_mul_quaternion (contMDiff_mul_quaternion hp hdf) hq
      have s₃ := contMDiff_mul_quaternion (contMDiff_mul_quaternion hp hf) (e.contMDiff_deriv i hq)
      have s₁₂ : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ fun y =>
          e.deriv i p y * f y * q y + p y * e.deriv i f y * q y := s₁.add s₂
      rw [hexp, iteratedDeriv_add e w s₁₂ s₃, iteratedDeriv_add e w s₁ s₂]
      refine (norm_add₃_le).trans ?_
      rw [add_mul, add_mul]
      refine add_le_add (add_le_add (h₁ f R hf hR (fun v hv => hfR v (hv.trans (Nat.le_succ n)))
        w hw x) (h₀ _ R hdf hR (fun v hv y => ?_) w hw x))
        (h₂ f R hf hR (fun v hv => hfR v (hv.trans (Nat.le_succ n))) w hw x)
      rw [← iteratedDeriv_append_singleton]
      exact hfR (v ++ [i]) (by simp; omega) y
    choose L hL hbd using hb
    have hsum : 0 ≤ ∑ i, L i := Finset.sum_nonneg fun i _ => hL i
    refine ⟨L₀ + ∑ i, L i, add_nonneg hL₀ hsum, fun f R hf hR hfR w hw x => ?_⟩
    rcases List.eq_nil_or_concat w with rfl | ⟨v, i, rfl⟩
    · refine (h₀ f R hf hR (fun v hv => hfR v (hv.trans (Nat.le_succ n))) [] (Nat.zero_le n)
        x).trans ?_
      exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hsum) hR
    · rw [List.concat_eq_append, iteratedDeriv_append_singleton]
      refine (hbd i f R hf hR hfR v (by simpa [List.concat_eq_append] using hw) x).trans
        (mul_le_mul_of_nonneg_right ?_ hR)
      exact (Finset.single_le_sum (fun j _ => hL j) (Finset.mem_univ i)).trans
        (le_add_of_nonneg_left hL₀)

/-- Multiplication of a path of pairs on both sides by fixed smooth functions keeps bounds by a
weight. -/
theorem exists_bound_mul [CompactSpace M] {S : Set ℝ} {u : PairPath M} (hu : IsSmoothPairPath u)
    {p q : M → ℍ[ℝ]} (hp : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ p)
    (hq : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ q) {φ : ℝ → ℝ} (hφ : ∀ t ∈ S, 0 ≤ φ t) (j : ℕ)
    (w : List (Fin 3))
    (hC : ∀ v : List (Fin 3), ∃ C : ℝ, ∀ t ∈ S, ∀ x,
      ‖e.iteratedDeriv v (timeDeriv^[j] u t).1 x‖ ≤ C * φ t ∧
        ∀ a, ‖e.iteratedDeriv v ((timeDeriv^[j] u t).2 a) x‖ ≤ C * φ t) :
    let v : PairPath M := fun t =>
      (fun x => p x * (u t).1 x * q x, fun a x => p x * (u t).2 a x * q x)
    ∃ C : ℝ, ∀ t ∈ S, ∀ x, ‖e.iteratedDeriv w (timeDeriv^[j] v t).1 x‖ ≤ C * φ t ∧
      ∀ a, ‖e.iteratedDeriv w ((timeDeriv^[j] v t).2 a) x‖ ≤ C * φ t := by
  intro _
  have hiter : ∀ j, timeDeriv^[j] (fun t =>
      ((fun x => p x * (u t).1 x * q x, fun a x => p x * (u t).2 a x * q x) : Pair M)) =
        fun t => (fun x => p x * (timeDeriv^[j] u t).1 x * q x,
          fun a x => p x * (timeDeriv^[j] u t).2 a x * q x) := by
    intro j
    induction j with
    | zero => rfl
    | succ j ih =>
      rw [Function.iterate_succ_apply', ih, Function.iterate_succ_apply']
      have hs := isSmoothPairPath_iterate_timeDeriv hu j
      funext t
      refine Prod.ext (funext fun x => ?_) (funext fun a => funext fun x => ?_)
      · exact (((contDiff_time hs.1 x).differentiable (by simp) t).hasDerivAt.const_mul (p x)
          |>.mul_const (q x)).deriv
      · exact (((contDiff_time (hs.2 a) x).differentiable (by simp) t).hasDerivAt.const_mul (p x)
          |>.mul_const (q x)).deriv
  obtain ⟨L, hL, hmul⟩ := exists_norm_iteratedDeriv_mul_le e w.length p q hp hq
  choose C hC using hC
  set R := ∑ v ∈ (List.finite_length_le (Fin 3) w.length).toFinset, |C v| with hR
  refine ⟨L * R, fun t ht x => ?_⟩
  rw [hiter, mul_assoc L R]
  have hs := isSmoothPairPath_iterate_timeDeriv hu j
  have hR0 : 0 ≤ R * φ t :=
    mul_nonneg (Finset.sum_nonneg fun v _ => abs_nonneg _) (hφ t ht)
  have hle : ∀ v : List (Fin 3), v.length ≤ w.length →
      C v * φ t ≤ R * φ t := fun v hv =>
    mul_le_mul_of_nonneg_right ((le_abs_self _).trans (Finset.single_le_sum
      (f := fun v => |C v|) (fun v _ => abs_nonneg _)
      ((List.finite_length_le (Fin 3) w.length).mem_toFinset.2 hv))) (hφ t ht)
  exact ⟨hmul _ _ (contMDiff_slice hs.1 t) hR0
      (fun v hv y => ((hC v t ht y).1).trans (hle v hv)) w le_rfl x,
    fun a => hmul _ _ (contMDiff_slice (hs.2 a) t) hR0
      (fun v hv y => ((hC v t ht y).2 a).trans (hle v hv)) w le_rfl x⟩

/-- Multiplication of a path of pairs on both sides by fixed smooth functions keeps exponential
decay. -/
theorem isExpSmall_mul [CompactSpace M] {S : Set ℝ} {u : PairPath M} (hu : IsSmoothPairPath u)
    {p q : M → ℍ[ℝ]} (hp : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ p)
    (hq : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ q) (h : IsExpSmall e S u) :
    IsExpSmall e S fun t =>
      (fun x => p x * (u t).1 x * q x, fun a x => p x * (u t).2 a x * q x) := by
  obtain ⟨δ, hδ, h⟩ := h
  exact ⟨δ, hδ, fun j w =>
    exists_bound_mul e hu hp hq (fun _ _ => (Real.exp_pos _).le) j w (h j)⟩

variable [MeasurableSpace M] [BorelSpace M] {e} {P : PerturbationFamily e} {π : P.Element}
  {α β : Form M} {A : ℝ → Form M}

/-- **A time independent gauge transformation carries trajectories to trajectories.** -/
theorem isFlowLine_gaugeTransform [T2Space M] [CompactSpace M] {g : M → ℍ[ℝ]}
    (hg : g ∈ gaugeGroup M) (hα : IsConnection α) (hβ : IsConnection β)
    (h : IsFlowLine P π α β A) :
    IsFlowLine P π (gaugeTransform e g α) (gaugeTransform e g β)
      fun t => gaugeTransform e g (A t) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  have hinv := inv_eq_star_of_mem_gaugeGroup hg
  have hsg := (star_mem_gaugeGroup hg).1
  have hdiff : ∀ (t : ℝ) (γ : Form M), ((0 : M → ℍ[ℝ]), gaugeTransform e g (A t) -
      gaugeTransform e g γ) = (fun x => star (g x) * (0 : M → ℍ[ℝ]) x * g x,
        fun a x => star (g x) * (A t - γ) a x * g x) := fun t γ => by
    refine Prod.ext (funext fun x => by simp) (funext fun a => funext fun x => ?_)
    simp [gaugeTransform, hinv, mul_sub, sub_mul]
  refine ⟨fun t => isConnection_gaugeTransform e hg (h1 t), fun a => ?_, fun t a x => ?_, ?_, ?_⟩
  · have hc : ∀ {f : M → ℍ[ℝ]}, ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ f →
        IsSmoothFamily fun (_ : ℝ) (x : M) => f x := fun hf => hf.comp contMDiff_snd
    have h' : IsSmoothFamily fun t x =>
        star (g x) * A t a x * g x + star (g x) * e.deriv a g x :=
      (contDiff_mul.comp_contMDiff ((contDiff_mul.comp_contMDiff
        ((hc hsg).prodMk_space (h2 a))).prodMk_space (hc hg.1))).add
          (hc (contMDiff_mul_quaternion hsg (e.contMDiff_deriv a hg.1)))
    simpa [gaugeTransform, hinv] using h'
  · have hd : HasDerivAt (fun s => gaugeTransform e g (A s) a x)
        ((g x)⁻¹ * deriv (fun s => A s a x) t * g x) t :=
      ((((contDiff_time (h2 a) x).differentiable (by simp) t).hasDerivAt.const_mul
        (g x)⁻¹).mul_const (g x)).add_const _
    rw [hd.deriv, h3]
    simp only [vectorField, Pi.add_apply]
    rw [starCurvature_gaugeTransform e hg (h1 t), P.gradient_gaugeTransform π hg (h1 t)]
    simp [hinv, mul_add, add_mul]
  · simp only [hdiff]
    exact isExpSmall_mul e (isSmoothPairPath_sub h2 hα) hsg hg.1 h4
  · simp only [hdiff]
    exact isExpSmall_mul e (isSmoothPairPath_sub h2 hβ) hsg hg.1 h5

end FarTopology.InstantonClosed
