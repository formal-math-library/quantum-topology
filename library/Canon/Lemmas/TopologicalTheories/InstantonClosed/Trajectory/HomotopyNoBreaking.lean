/-
Solutions of index zero decay uniformly.
-/
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Gluing.BrokenPairs
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Gluing.ContractionLimit
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Natural.HomotopicFrame
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Trajectory.MovingVelocity
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Trajectory.NoEscape
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Trajectory.ParameterFamily
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Trajectory.SingularTime
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Trajectory.UniformEndDecay
import Canon.Lemmas.SeibergWitten.Compactness.FrameFamily

/-!
# Solutions of index zero do not break

Let paths have two autonomous ends along paths of frames from a smooth family with compact
parameters, exponential limits, small velocity far out and all derivatives of their components in
the first frame bounded near each time in some gauge.  Then all derivatives of their velocities
decay at one exponential rate, with constants that do not depend on the path.  As nothing escapes
at index zero, this holds for a subsequence of any sequence of solutions of index zero.

## Main results

* `FarTopology.InstantonClosed.exists_norm_iteratedDeriv_velocity_matForm_le`: bounds in a moving
  frame, uniform on compact sets of a parameter.
* `FarTopology.InstantonClosed.exists_uniform_decay_of_velocity_small`: uniform decay.
* `FarTopology.InstantonClosed.exists_subseq_decay_indexZeroSolutions`: uniform decay at index zero.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Filter InstantonFloer.Closed

noncomputable section

namespace FarTopology.InstantonClosed

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M}

/-- The iterated velocities of a sum of smooth paths. -/
theorem formVelocity_iterate_add {A B : ℝ → Form M} (hA : IsSmoothPath A) (hB : IsSmoothPath B)
    (k : ℕ) : formVelocity^[k] (A + B) = formVelocity^[k] A + formVelocity^[k] B := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [Function.iterate_succ_apply', ih]
    funext t i x
    exact ((hasDerivAt_formVelocity (isSmoothPath_formVelocity_iterate hA k) t i x).add
      (hasDerivAt_formVelocity (isSmoothPath_formVelocity_iterate hB k) t i x)).deriv

/-- The iterated velocities of a path in a still field of matrices. -/
theorem formVelocity_iterate_matForm (T : M → Matrix (Fin 3) (Fin 3) ℝ) {B : ℝ → Form M}
    (hB : IsSmoothPath B) (k : ℕ) :
    formVelocity^[k] (fun r => matForm T (B r)) = fun t => matForm T (formVelocity^[k] B t) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [Function.iterate_succ_apply', ih]
    funext t i x
    exact (HasDerivAt.fun_sum fun b _ =>
      (hasDerivAt_formVelocity (isSmoothPath_formVelocity_iterate hB k) t b x).const_smul
        (T x i b)).deriv

variable [CompactSpace M]

/-- **The velocities in a moving field of matrices**: on a compact set of times their derivatives
are bounded by those of the velocities of at most the same order. -/
theorem exists_norm_iteratedDeriv_velocity_matForm_le (e : OrientedFrame o) {J K : Set ℝ}
    (hJ : IsCompact J) (hK : IsCompact K) (n j : ℕ) :
    ∀ T : ℝ → ℝ → M → Matrix (Fin 3) (Fin 3) ℝ,
      (∀ a b, ContMDiff (𝓘(ℝ, ℝ × ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞
        fun p : (ℝ × ℝ) × M => T p.1.1 p.1.2 p.2 a b) →
      ∃ C : ℝ, 0 ≤ C ∧ ∀ r ∈ J, ∀ B : ℝ → Form M, IsSmoothPath B → ∀ t ∈ K, ∀ R : ℝ,
        (∀ i ≤ j, ∀ v : List (Fin 3), v.length ≤ n → ∀ a x,
          ‖e.iteratedDeriv v (formVelocity^[i] B t a) x‖ ≤ R) →
        ∀ w : List (Fin 3), w.length ≤ n → ∀ a x,
          ‖e.iteratedDeriv w (formVelocity^[j] (fun s => matForm (T r s) (B s)) t a) x‖ ≤
            C * R := by
  induction j with
  | zero =>
    intro T hT
    let ι : ℝ →L[ℝ] ℍ[ℝ] := (ContinuousLinearMap.id ℝ ℝ).smulRight 1
    have hι : ∀ v a b, ContMDiff (𝓘(ℝ, ℝ × ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞
        fun p : (ℝ × ℝ) × M => e.iteratedDeriv v (fun z => ι (T p.1.1 p.1.2 z a b)) p.2 := by
      intro v a b
      induction v with
      | nil => exact ι.contMDiff.comp (hT a b)
      | cons i v ih =>
        exact SeibergWitten.contMDiff_frameDeriv_family (V := ℍ[ℝ]) e.isFrame i
          (F := fun (q : ℝ × ℝ) => e.iteratedDeriv v fun z => ι (T q.1 q.2 z a b)) ih
    choose G hG using fun p : List (Fin 3) × Fin 3 × Fin 3 =>
      ((hJ.prod hK).prod (isCompact_univ (X := M))).exists_bound_of_continuousOn
        (hι p.1 p.2.1 p.2.2).continuous.continuousOn
    set W := (List.finite_length_le (Fin 3) n).toFinset
    set S : ℝ := ∑ p ∈ W ×ˢ (Finset.univ : Finset (Fin 3 × Fin 3)), |G p|
    refine ⟨3 * (2 ^ n * S), by positivity, fun r hr B hB t ht R hR w hw a x => ?_⟩
    have hTr : ∀ b, IsSmoothFamily fun s y => T r s y a b := fun b =>
      isSmoothFamily_member (F := fun q s y => T q s y a b) (hT a b) r
    have hc : ∀ b, ∀ v : List (Fin 3), v.length ≤ n → ∀ y,
        ‖e.iteratedDeriv v (fun z => ι (T r t z a b)) y‖ ≤ S := fun b v hv y =>
      ((hG (v, a, b) ((r, t), y) ⟨⟨hr, ht⟩, trivial⟩).trans (le_abs_self _)).trans
        (Finset.single_le_sum (f := fun p => |G p|) (fun p _ => abs_nonneg _) (Finset.mem_product.2
          ⟨(List.finite_length_le (Fin 3) n).mem_toFinset.2 hv, Finset.mem_univ _⟩))
    show ‖e.iteratedDeriv w (fun y => ∑ b, T r t y a b • B t b y) x‖ ≤ _
    rw [iteratedDeriv_sum e (f := fun b y => T r t y a b • B t b y) (fun b =>
      (contMDiff_slice (hTr b) t).smul (contMDiff_slice (hB b) t))]
    refine (norm_sum_le_of_le _ fun b _ => ?_).trans_eq
      (show ∑ _b : Fin 3, 2 ^ n * (S * R) = 3 * (2 ^ n * S) * R by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; push_cast; ring)
    rw [show (fun y => T r t y a b • B t b y) = fun y => ι (T r t y a b) * B t b y from
      funext fun y => by simp [ι]]
    exact norm_iteratedDeriv_mul_le e n (ι.contMDiff.comp (contMDiff_slice (hTr b) t))
      (contMDiff_slice (hB b) t)
      (hc b) (fun v hv y => hR 0 le_rfl v hv b y) w hw x
  | succ j ih =>
    intro T hT
    have hT' : ∀ a b, ContMDiff (𝓘(ℝ, ℝ × ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞
        fun p : (ℝ × ℝ) × M => matrixVelocity (T p.1.1) p.1.2 p.2 a b := fun a b =>
      contMDiff_deriv_parameterFamily (F := fun q s y => T q s y a b) (hT a b)
    obtain ⟨C₁, hC₁, h₁⟩ := ih (fun q => matrixVelocity (T q)) hT'
    obtain ⟨C₂, hC₂, h₂⟩ := ih T hT
    refine ⟨C₁ + C₂, add_nonneg hC₁ hC₂, fun r hr B hB t ht R hR w hw a x => ?_⟩
    have hTr : ∀ a b, IsSmoothFamily fun s y => T r s y a b := fun a b =>
      isSmoothFamily_member (F := fun q s y => T q s y a b) (hT a b) r
    have hTv : ∀ a b, IsSmoothFamily fun s y => matrixVelocity (T r) s y a b := fun a b =>
      contMDiff_timeDeriv (hTr a b)
    have hsplit : formVelocity (fun s => matForm (T r s) (B s)) =
        (fun s => matForm (matrixVelocity (T r) s) (B s)) +
          fun s => matForm (T r s) (formVelocity B s) :=
      funext fun s => funext fun i => funext fun y => (hasDerivAt_matForm hTr hB s i y).deriv
    rw [Function.iterate_succ_apply, hsplit,
      formVelocity_iterate_add (isSmoothPath_matForm hTv hB)
      (isSmoothPath_matForm hTr (isSmoothPath_formVelocity hB))]
    have hs₁ := contMDiff_slice (isSmoothPath_formVelocity_iterate
      (isSmoothPath_matForm hTv hB) j a) t
    have hs₂ := contMDiff_slice (isSmoothPath_formVelocity_iterate
      (isSmoothPath_matForm hTr (isSmoothPath_formVelocity hB)) j a) t
    rw [Pi.add_apply, Pi.add_apply, Pi.add_def, iteratedDeriv_add e w hs₁ hs₂]
    refine (norm_add_le _ _).trans ((add_le_add (h₁ r hr B hB t ht R
      (fun i hi v hv => hR i (hi.trans j.le_succ) v hv) w hw a x) (h₂ r hr (formVelocity B)
        (isSmoothPath_formVelocity hB) t ht R (fun i hi v hv => ?_) w hw a x)).trans_eq
      (add_mul _ _ _).symm)
    rw [← Function.iterate_succ_apply formVelocity i B]
    exact hR (i + 1) (Nat.succ_le_succ hi) v hv

variable [MeasurableSpace M] [BorelSpace M] [T2Space M] [ConnectedSpace M]
  {e e' : OrientedFrame o} {P : PerturbationFamily e} {π : P.Element} {P' : PerturbationFamily e'}
  {π' : P'.Element}

omit [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M] [ConnectedSpace M] in
/-- The left side of a bound over finitely many words. -/
theorem le_sum_of_length_le {n : ℕ} (f : List (Fin 3) → ℝ) {v : List (Fin 3)} (hv : v.length ≤ n) :
    f v ≤ ∑ u ∈ (List.finite_length_le (Fin 3) n).toFinset, |f u| :=
  (le_abs_self _).trans (Finset.single_le_sum (f := fun u => |f u|) (fun _ _ => abs_nonneg _)
    ((List.finite_length_le (Fin 3) n).mem_toFinset.2 hv))

omit [T2Space M] [ConnectedSpace M] [MeasurableSpace M] [BorelSpace M] in
/-- Bounds in local gauges pass to another still frame. -/
theorem exists_windows_transition (e e' : OrientedFrame o) (B : ℕ → List (Fin 3) → ℝ) :
    ∃ B' : ℕ → List (Fin 3) → ℝ, ∀ A D : ℝ → Form M, IsSmoothPath A → IsSmoothPath D →
      ∀ t : ℝ, (∀ s ∈ Icc t (t + 1), ∀ᶠ r in 𝓝 s, D r = matForm (e'.transition e) (A r)) →
      (∃ h ∈ gaugeGroup M, ∀ s ∈ Icc t (t + 1), ∀ k u i x, ‖e.iteratedDeriv u
        (formVelocity^[k] (fun r => gaugeTransform e h (D r)) s i) x‖ ≤ B k u) →
      ∃ h ∈ gaugeGroup M, ∀ s ∈ Icc t (t + 1), ∀ k u i x, ‖e'.iteratedDeriv u
        (formVelocity^[k] (fun r => gaugeTransform e' h (A r)) s i) x‖ ≤ B' k u := by
  choose K hK hK' using fun n =>
    exists_norm_iteratedDeriv_matForm_le e e' (contMDiff_transition e e') n
  refine ⟨fun k u => K u.length *
    ∑ v ∈ (List.finite_length_le (Fin 3) u.length).toFinset, |B k v|,
    fun A D hA hD t heq ⟨h, hh, hB⟩ => ⟨h, hh, fun s hs k u i x => ?_⟩⟩
  have hev : ∀ᶠ r in 𝓝 s, gaugeTransform e' h (A r) =
      matForm (e.transition e') (gaugeTransform e h (D r)) := (heq s hs).mono fun r hr => by
    rw [hr, ← gaugeTransform_matForm e e', matForm_transition_symm]
  have hsD := (isSmoothPath_gaugeTransform (e := e) hD hh).1
  rw [(eventually_formVelocity_iterate_eq hev k).self_of_nhds,
    formVelocity_iterate_matForm _ hsD]
  exact hK' u.length _ (fun b => contMDiff_slice (isSmoothPath_formVelocity_iterate hsD k b) s) x _
    (fun v hv b => (hB s hs k v b x).trans (le_sum_of_length_le (B k) hv)) u le_rfl i

/-- **Uniform decay of paths with small velocity far out**, each along a path of frames of one
smooth family with parameter in a compact set. -/
theorem exists_uniform_decay_of_velocity_small {F : ℝ → ℝ → OrientedFrame o}
    (hF : ∀ a b, ContMDiff (𝓘(ℝ, ℝ × ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞
      fun p : (ℝ × ℝ) × M => e.transition (F p.1.1 p.1.2) p.2 a b)
    {J : Set ℝ} (hJ : IsCompact J) {r : ℕ → ℝ} (hr : ∀ n, r n ∈ J) {R₀ : ℝ} (hR₀ : 0 ≤ R₀)
    (hFl : ∀ n, ∀ t < -R₀, F (r n) t = e) (hFr : ∀ n, ∀ t > R₀, F (r n) t = e')
    {γ β : Form M} (hγ : IsConnection γ) (hβ : IsConnection β)
    {C₀ C₁ : ℝ} (hC₀ : 0 < C₀)
    (hgap : ∀ u, IsSmoothPair u → u.1 = 0 →
      ∫ x, pairInner u u x ∂Manifold.frameVolume e.toFun ≤ C₀ *
        ∫ x, pairInner (hessian P π γ u) (hessian P π γ u) x ∂Manifold.frameVolume e.toFun)
    (hC₁ : 0 < C₁)
    (hgap' : ∀ u, IsSmoothPair u → u.1 = 0 →
      ∫ x, pairInner u u x ∂Manifold.frameVolume e'.toFun ≤ C₁ *
        ∫ x, pairInner (hessian P' π' β u) (hessian P' π' β u) x ∂Manifold.frameVolume e'.toFun)
    {A : ℕ → ℝ → Form M} {g : ℕ → M → ℍ[ℝ]} (hg : ∀ n, g n ∈ gaugeGroup M)
    (hA : ∀ n, IsEndedSolution P π P' π' R₀ γ (gaugeTransform e' (g n) β) (A n))
    {B : ℕ → List (Fin 3) → ℝ}
    (hjets : ∀ n t, ∃ h ∈ gaugeGroup M, ∀ s ∈ Icc t (t + 1), ∀ k u i x, ‖e.iteratedDeriv u
      (formVelocity^[k] (fun q => gaugeTransform e h (fixedComponents e (F (r n)) (A n) q)) s i)
        x‖ ≤ B k u)
    (hsmall : ∀ ε > 0, ∃ T : ℝ, ∀ᶠ n in atTop,
      (∀ t ≤ -T, ∀ i x, ‖vectorField P π (A n t) i x‖ ≤ ε) ∧
        ∀ t ≥ T, ∀ i x, ‖vectorField P' π' (A n t) i x‖ ≤ ε) :
    ∃ δ > 0, ∃ C : ℕ → List (Fin 3) → ℝ, ∀ᶠ n in atTop, ∀ j w t i x,
      ‖e.iteratedDeriv w (formVelocity^[j + 1] (A n) t i) x‖ ≤
        C j w * Real.exp (-δ * |t|) := by
  obtain ⟨δ₁, hδ₁, hl⟩ := exists_uniform_decay_atBot (P := P) hγ hC₀ hgap
  obtain ⟨δ₂, hδ₂, hrt⟩ := exists_uniform_decay_atTop (P := P') hβ hC₁ hgap'
  obtain ⟨B', hB'⟩ := exists_windows_transition e e' B
  obtain ⟨ε₁, hε₁, hl⟩ := hl B
  obtain ⟨ε₂, hε₂, hrt⟩ := hrt B'
  choose Cl hCl using hl
  choose Cr hCr using hrt
  obtain ⟨T, hT⟩ := hsmall (min ε₁ ε₂) (lt_min hε₁ hε₂)
  set δ := min δ₁ δ₂
  have hδ : 0 < δ := lt_min hδ₁ hδ₂
  set T₁ := max T R₀ + 2
  have hTT : T + 2 ≤ T₁ ∧ R₀ + 2 ≤ T₁ :=
    ⟨add_le_add (le_max_left _ _) le_rfl, add_le_add (le_max_right _ _) le_rfl⟩
  -- the fixed components
  have hfix : ∀ n, IsSmoothPath (fixedComponents e (F (r n)) (A n)) := fun n =>
    isSmoothPath_fixedComponents (isSmoothFramePath_of_smooth fun a b =>
      isSmoothFamily_member (F := fun q s y => e.transition (F q s) y a b) (hF a b) (r n))
      (hA n).smooth
  have hone : ∀ X : Form M, matForm (e.transition e) X = X := fun X => by
    rw [transition_self_eq_one]
    exact matForm_one X
  have hfl : ∀ n, ∀ q < -R₀, fixedComponents e (F (r n)) (A n) q = A n q := fun n q hq => by
    rw [fixedComponents, symmMatrix, hFl n q hq, hone]
  -- the right end in the gauge of the class
  set A' := fun n t => gaugeTransform e' (fun x => star (g n x)) (A n t)
  have hA's : ∀ n, IsSmoothPath (A' n) := fun n =>
    (isSmoothPath_gaugeTransform (e := e') (hA n).smooth (star_mem_gaugeGroup (hg n))).1
  have hA'c : ∀ n t, IsConnection (A' n t) := fun n t =>
    isConnection_gaugeTransform e' (star_mem_gaugeGroup (hg n)) ((hA n).conn t)
  have hback : ∀ n t, gaugeTransform e' (g n) (A' n t) = A n t := fun n t => by
    simpa only [star_star] using
      gaugeTransform_star_gaugeTransform (e := e') (star_mem_gaugeGroup (hg n)) (A n t)
  have hA'end : ∀ n, IsExpSmall e' (Ici 0) fun t => ((0 : M → ℍ[ℝ]), A' n t - β) := fun n => by
    have hm := isExpSmall_mul e' (isSmoothPairPath_sub (hA n).smooth
      (isConnection_gaugeTransform e' (hg n) hβ)) (hg n).1 (star_mem_gaugeGroup (hg n)).1
      (hA n).right
    refine (funext fun t => Prod.ext (funext fun x => ?_) (funext fun a => funext fun x => ?_) :
      (fun t => ((0 : M → ℍ[ℝ]), A' n t - β)) = _) ▸ hm
    · simp
    · conv_lhs => rw [← gaugeTransform_star_gaugeTransform (e := e') (hg n) β]
      simp [A', gaugeTransform, inv_eq_star_of_mem_gaugeGroup (star_mem_gaugeGroup (hg n)),
        inv_eq_star_of_mem_gaugeGroup (hg n), mul_sub, sub_mul]
  have hA'win : ∀ n, ∀ t ≥ T₁, ∃ h ∈ gaugeGroup M, ∀ s ∈ Icc t (t + 1), ∀ k u i x,
      ‖e'.iteratedDeriv u (formVelocity^[k] (fun r => gaugeTransform e' h (A' n r)) s i) x‖ ≤
        B' k u := by
    intro n t ht
    obtain ⟨h, hh, hb⟩ := hB' (A n) _ (hA n).smooth (hfix n) t
      (fun s hs => (eventually_gt_nhds (show R₀ < s by linarith [hs.1, hTT.2])).mono fun q hq => by
        rw [fixedComponents, symmMatrix, hFr n q hq]) (hjets n t)
    refine ⟨fun x => g n x * h x, mul_mem_gaugeGroup (hg n) hh, fun s hs k u i x => ?_⟩
    simpa only [gaugeTransform_mul e' (hg n) hh, hback] using hb s hs k u i x
  -- the decay of each velocity
  have key : ∀ j w, ∃ C, ∀ n, (∀ t ≤ -T, ∀ i x, ‖vectorField P π (A n t) i x‖ ≤ min ε₁ ε₂) →
      (∀ t ≥ T, ∀ i x, ‖vectorField P' π' (A n t) i x‖ ≤ min ε₁ ε₂) → ∀ t i x,
        ‖e.iteratedDeriv w (formVelocity^[j + 1] (A n) t i) x‖ ≤ C * Real.exp (-δ * |t|) := by
    intro j w
    set N := w.length
    set W := (List.finite_length_le (Fin 3) N).toFinset
    obtain ⟨Km, hKm, hKm'⟩ := exists_norm_iteratedDeriv_velocity_matForm_le e hJ
      (isCompact_Icc (a := -T₁ - 1) (b := T₁)) N (j + 1) (fun q => pathMatrix e (F q)) hF
    obtain ⟨Ka, hKa, hKa'⟩ := exists_norm_iteratedDeriv_velocity_matForm_le e hJ
      (isCompact_Icc (a := -T₁ - 1) (b := T₁)) N 0 (fun q => pathMatrix e (F q)) hF
    choose Cm hCm using fun p : ℕ × List (Fin 3) =>
      exists_jets_bound_Icc e B (2 * T₁ + 1) (Cl 0) p.1 p.2
    set M₀ := ∑ p ∈ Finset.range (j + 2) ×ˢ W, |Cm p|
    obtain ⟨Ks, hKs, hKs'⟩ := exists_norm_iteratedDeriv_matForm_le e e'
      (T := fun _ => 1) (fun _ _ => contMDiff_const) N
    obtain ⟨Kt, hKt, hKt'⟩ := exists_norm_iteratedDeriv_matForm_le e' e
      (T := fun _ => 1) (fun _ _ => contMDiff_const) N
    obtain ⟨U, hU, hU'⟩ := exists_norm_iteratedDeriv_gauge_le e' N
      (max (Ks * (Ka * M₀)) (∑ v ∈ W, |Cr 0 v|))
    set S := 2 ^ N * (2 ^ N * (U * ∑ v ∈ W, |Cr j v|) * U)
    refine ⟨|Cl j w| * Real.exp (δ₁ * (T₁ + 1)) + Km * M₀ * Real.exp (δ * (T₁ + 1)) +
      Kt * S * Real.exp (δ₂ * T₁), fun n hsl hsr t i x => ?_⟩
    have hS : 0 ≤ S := by positivity
    have hM₀ : 0 ≤ M₀ := Finset.sum_nonneg fun p _ => abs_nonneg _
    -- the left end
    have hleft := fun j v => hCl j v (A n) (hA n).smooth (hA n).conn (hA n).left (-T₁)
      (fun s hs => (hA n).flow_left s (by linarith [hTT.2]))
      (fun s hs => by
        obtain ⟨h, hh, hb⟩ := hjets n s
        refine ⟨h, hh, fun p hp k u a y => ?_⟩
        have hev : ∀ᶠ q in 𝓝 p, gaugeTransform e h (A n q) =
            gaugeTransform e h (fixedComponents e (F (r n)) (A n) q) :=
          (eventually_lt_nhds (show p < -R₀ by linarith [hp.2, hTT.2])).mono fun q hq => by
            rw [hfl n q hq]
        rw [(eventually_formVelocity_iterate_eq hev k).self_of_nhds]
        exact hb p hp k u a y)
      fun s hs a y => by
        rw [(hA n).flow_left s (by linarith [hTT.2])]
        exact (hsl s (by linarith [hTT.1]) a y).trans (min_le_left _ _)
    -- the middle
    have hmid : ∀ s ∈ Icc (-T₁ - 1) T₁, ∀ k ≤ j + 1, ∀ v : List (Fin 3), v.length ≤ N → ∀ a y,
        ‖e.iteratedDeriv v (formVelocity^[k] (fixedComponents e (F (r n)) (A n)) s a) y‖ ≤ M₀ :=
      fun s hs k hk v hv a y => ((hCm (k, v) _ (hfix n)
        (fun q => isConnection_fixedComponents (hA n).conn q) (-T₁ - 1) T₁ (by linarith)
        (fun q _ => hjets n q) (fun u b z => by
          rw [hfl n _ (by linarith [hTT.2])]
          exact (hleft 0 u (-T₁ - 1) le_rfl b z).2) s hs a y).trans (le_abs_self _)).trans
        (Finset.single_le_sum (f := fun p => |Cm p|) (fun p _ => abs_nonneg _)
          (Finset.mem_product.2 ⟨Finset.mem_range.2 (Nat.lt_succ_of_le hk),
            (List.finite_length_le (Fin 3) N).mem_toFinset.2 hv⟩))
    have hexp : ∀ {c s : ℝ}, |s| ≤ c → 1 ≤ Real.exp (δ * c) * Real.exp (-δ * |s|) :=
      fun {c s} hs => by
        rw [← Real.exp_add]
        exact Real.one_le_exp (by nlinarith)
    have hEl : 0 ≤ |Cl j w| * Real.exp (δ₁ * (T₁ + 1)) := by positivity
    have hEm : 0 ≤ Km * M₀ * Real.exp (δ * (T₁ + 1)) := by positivity
    have hEr : 0 ≤ Kt * S * Real.exp (δ₂ * T₁) := by positivity
    have hsplit : ∀ {v : ℝ} {P Q : ℝ}, v ≤ P * Real.exp (-δ * |t|) → P ≤ Q →
        v ≤ Q * Real.exp (-δ * |t|) :=
      fun h h' => h.trans (mul_le_mul_of_nonneg_right h' (Real.exp_pos _).le)
    rcases le_or_gt t (-T₁ - 1) with htl | htl
    · refine hsplit (P := |Cl j w| * Real.exp (δ₁ * (T₁ + 1))) ?_ (by linarith)
      refine ((hleft j w t htl i x).1.trans (mul_le_mul_of_nonneg_right (le_abs_self _)
        (Real.exp_pos _).le)).trans ?_
      rw [mul_assoc |Cl j w|, ← Real.exp_add]
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (abs_nonneg _)
      rw [abs_of_nonpos (by linarith [hTT.2])]
      nlinarith [min_le_left δ₁ δ₂, hTT.2]
    rcases le_or_gt t T₁ with htr | htr
    · refine hsplit (P := Km * M₀ * Real.exp (δ * (T₁ + 1))) ?_ (by linarith)
      have heq : (fun q => matForm (pathMatrix e (F (r n)) q)
          (fixedComponents e (F (r n)) (A n) q)) = A n :=
        funext fun q => fixedComponents_symm (A n) q
      have h := hKm' _ (hr n) _ (hfix n) t ⟨htl.le, htr⟩ M₀ (hmid t ⟨htl.le, htr⟩) w le_rfl i x
      rw [heq] at h
      rw [mul_assoc (Km * M₀)]
      refine h.trans (le_mul_of_one_le_right (mul_nonneg hKm hM₀) ?_)
      exact hexp (abs_le.2 ⟨by linarith, by linarith⟩)
    · refine hsplit (P := Kt * S * Real.exp (δ₂ * T₁)) ?_ (by linarith)
      have hright := fun j v => hCr j v (A' n) (hA's n) (hA'c n) (hA'end n) T₁
        (fun s hs => (formVelocity_gaugeTransform (P := P') (π := π') (hA n).smooth (hA n).conn
          (star_mem_gaugeGroup (hg n)) ((hA n).flow_right s (by linarith [hTT.2]))).1)
        (hA'win n) fun s hs a y => by
          rw [(isSmoothPath_gaugeTransform (e := e') (hA n).smooth (star_mem_gaugeGroup (hg n))).2,
            norm_star_mul_mul (star_mem_gaugeGroup (hg n)),
            (hA n).flow_right s (by linarith [hTT.2])]
          exact (hsr s (by linarith [hTT.1]) a y).trans (min_le_right _ _)
      -- the gauge transformation at the end
      have hgU := hU' (g n) (hg n) (A' n T₁) (hA'c n T₁)
        (fun v hv a y => ((hright 0 v T₁ le_rfl a y).2.trans
          (le_sum_of_length_le (Cr 0) hv)).trans (le_max_right _ _))
        (fun v hv a y => by
          rw [hback]
          have h1 : ∀ u : List (Fin 3), u.length ≤ N → ∀ b,
              ‖e.iteratedDeriv u (A n T₁ b) y‖ ≤ Ka * M₀ := fun u hu b => by
            have h := hKa' _ (hr n) _ (hfix n) T₁ (right_mem_Icc.2 (by linarith)) M₀
              (fun k hk => hmid T₁ (right_mem_Icc.2 (by linarith)) k (by omega)) u hu b y
            rwa [Function.iterate_zero_apply, fixedComponents_symm] at h
          have h := hKs' (A n T₁) (fun b => ((hA n).conn T₁ b).1) y _ h1 v hv a
          rw [matForm_one] at h
          exact h.trans (le_max_left _ _))
      have hv : formVelocity^[j + 1] (A n) t =
          fun a y => star (g n y) * formVelocity^[j + 1] (A' n) t a y * g n y := by
        rw [show A n = fun r => gaugeTransform e' (g n) (A' n r) from
          funext fun r => (hback n r).symm, formVelocity_iterate_gaugeTransform (hA's n) (hg n)]
      have hsg := (star_mem_gaugeGroup (hg n)).1
      have hf : ∀ a, ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ (formVelocity^[j + 1] (A' n) t a) := fun a =>
        contMDiff_slice (isSmoothPath_formVelocity_iterate (hA's n) (j + 1) a) t
      have he' : ∀ u : List (Fin 3), u.length ≤ N → ∀ a,
          ‖e'.iteratedDeriv u (formVelocity^[j + 1] (A n) t a) x‖ ≤
            S * Real.exp (-δ₂ * (t - T₁)) := by
        intro u hu a
        rw [hv]
        have hb : ∀ v : List (Fin 3), v.length ≤ N → ∀ y,
            ‖e'.iteratedDeriv v (formVelocity^[j + 1] (A' n) t a) y‖ ≤
              (∑ v ∈ W, |Cr j v|) * Real.exp (-δ₂ * (t - T₁)) := fun v hv y =>
          (hright j v t htr.le a y).1.trans
            (mul_le_mul_of_nonneg_right (le_sum_of_length_le (Cr j) hv) (Real.exp_pos _).le)
        refine (norm_iteratedDeriv_mul_le e' N (contMDiff_mul_quaternion hsg (hf a)) (hg n).1
          (norm_iteratedDeriv_mul_le e' N hsg (hf a) (R := U) (fun v hv y => ?_) hb)
          (fun v hv y => hgU v (hv.trans N.le_succ) y) u hu x).trans_eq (by ring)
        rw [iteratedDeriv_star e' v (hg n).1, Quaternion.norm_star]
        exact hgU v (hv.trans N.le_succ) y
      have h := hKt' (formVelocity^[j + 1] (A n) t)
        (fun b => contMDiff_slice (isSmoothPath_formVelocity_iterate (hA n).smooth (j + 1) b) t)
        x _ he' w le_rfl i
      rw [matForm_one] at h
      refine h.trans ?_
      rw [← mul_assoc, mul_assoc (Kt * S), ← Real.exp_add]
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (mul_nonneg hKt hS)
      rw [abs_of_nonneg (by linarith [hTT.2])]
      nlinarith [min_le_right δ₁ δ₂, hTT.2]
  choose C hC using key
  exact ⟨δ, hδ, C, hT.mono fun n hn j w => hC j w n hn.1 hn.2⟩

variable [Finite (CriticalClass P π)] [Finite (CriticalClass P' π')]

omit [CompactSpace M] [T2Space M] [ConnectedSpace M] [Finite (CriticalClass P π)]
  [Finite (CriticalClass P' π')] in
/-- The representative of a class is critical. -/
theorem rep_mem_criticalSet (d : OrientationData P π) (a : IrreducibleCriticalClass P π) :
    d.rep a ∈ criticalSet P π := by
  obtain ⟨B, hB, -⟩ := (d.representative a).2
  rw [OrientationData.rep, ← hB]
  exact B.2.1

/-- **Solutions of index zero decay uniformly along a subsequence**, when moving trajectories of
the two ends have index at least one, solutions of the data index at least zero and these of index
zero at most zero, the subsequences have limits with bubbles and all derivatives are bounded near
each time in some gauge. -/
theorem exists_subseq_decay_indexZeroSolutions (H : Homotopy P π P' π') (d : OrientationData P π)
    (d' : OrientationData P' π') (a : IrreducibleCriticalClass P π)
    (b : IrreducibleCriticalClass P' π') {f f' : Form M → ℝ}
    (hinv : ∀ g ∈ gaugeGroup M, ∀ X, IsConnection X → f (gaugeTransform e g X) = f X)
    (hinv' : ∀ g ∈ gaugeGroup M, ∀ X, IsConnection X → f' (gaugeTransform e' g X) = f' X)
    (hone : ∀ p ∈ criticalSet P π, ∀ q ∈ criticalSet P π, ∀ w, IsFlowLine P π p q w →
      perturbedChernSimons P π q < perturbedChernSimons P π p →
        1 ≤ f p - f q + 8 * (perturbedChernSimons P π p - perturbedChernSimons P π q))
    (hone' : ∀ p ∈ criticalSet P' π', ∀ q ∈ criticalSet P' π', ∀ w, IsFlowLine P' π' p q w →
      perturbedChernSimons P' π' q < perturbedChernSimons P' π' p →
        1 ≤ f' p - f' q + 8 * (perturbedChernSimons P' π' p - perturbedChernSimons P' π' q))
    (hnonneg : ∀ p ∈ criticalSet P π, ∀ q ∈ criticalSet P' π', ∀ w, H.IsFlowLine p q w →
      0 ≤ f p - f' q + 8 * (perturbedChernSimons P π p - perturbedChernSimons P' π' q))
    (hindex : ∀ p ∈ H.indexZeroSolutions d d' a b,
      f (d.rep a) - f' (gaugeTransform e' p.2 (d'.rep b)) +
      8 * (perturbedChernSimons P π (d.rep a) -
        perturbedChernSimons P' π' (gaugeTransform e' p.2 (d'.rep b))) ≤ 0)
    {C₀ C₁ : ℝ} (hC₀ : 0 < C₀)
    (hgap : ∀ u, IsSmoothPair u → u.1 = 0 →
      ∫ x, pairInner u u x ∂Manifold.frameVolume e.toFun ≤ C₀ * ∫ x,
        pairInner (hessian P π (d.rep a) u) (hessian P π (d.rep a) u) x
          ∂Manifold.frameVolume e.toFun)
    (hC₁ : 0 < C₁)
    (hgap' : ∀ u, IsSmoothPair u → u.1 = 0 →
      ∫ x, pairInner u u x ∂Manifold.frameVolume e'.toFun ≤ C₁ * ∫ x,
        pairInner (hessian P' π' (d'.rep b) u) (hessian P' π' (d'.rep b) u) x
          ∂Manifold.frameVolume e'.toFun)
    {A : ℕ → ℝ → Form M} (hA : ∀ n, A n ∈ Prod.fst '' H.indexZeroSolutions d d' a b)
    (hconn : ∀ n t, IsConnection (A n t))
    (hbefore : HasBubbleLimits P π A hconn fun _ => Iic 0)
    (hafter : HasBubbleLimits P' π' A hconn fun _ => Ici 1)
    (hzero : ∀ φ : ℕ → ℕ, StrictMono φ → ∃ (χ : ℕ → ℕ) (p q : Form M) (w : ℝ → Form M)
      (h : H.IsFlowLine p q w) (S : Finset ℝ) (ℓ : ℝ → ℕ), StrictMono χ ∧
      p ∈ criticalSet P π ∧ q ∈ criticalSet P' π' ∧
      IsContinuationBubbleLimit H (fun k => A (φ (χ k))) (fun _ => hconn _) w h.1 S ℓ)
    {B : ℕ → List (Fin 3) → ℝ}
    (hjets : ∀ n t, ∃ h ∈ gaugeGroup M, ∀ s ∈ Icc t (t + 1), ∀ k u i x, ‖e.iteratedDeriv u
      (formVelocity^[k] (fun r => gaugeTransform e h (fixedComponents e H.frame (A n) r)) s i) x‖ ≤
        B k u) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ δ > 0, ∃ C : ℕ → List (Fin 3) → ℝ, ∀ n j w t i x,
      ‖e.iteratedDeriv w (formVelocity^[j + 1] (A (φ n)) t i) x‖ ≤
        C j w * Real.exp (-δ * |t|) := by
  choose p hp hpA using hA
  obtain rfl : (fun n => (p n).1) = A := funext hpA
  have ha := rep_mem_criticalSet d a
  have hb := rep_mem_criticalSet d' b
  have hbc : ∀ n, IsConnection (gaugeTransform e' (p n).2 (d'.rep b)) := fun n =>
    isConnection_gaugeTransform e' (hp n).1 hb.1
  have hline : ∀ n, H.IsFlowLine (d.rep a) (gaugeTransform e' (p n).2 (d'.rep b)) (p n).1 :=
    fun n => (hp n).2.1
  obtain ⟨δ, hδ, C, hC⟩ := exists_uniform_decay_of_velocity_small (F := fun _ => H.frame)
    (fun a b => (H.smooth_frame a b).comp (f := fun p : (ℝ × ℝ) × M => (p.1.2, p.2))
      ((contDiff_snd.comp_contMDiff contMDiff_fst).prodMk contMDiff_snd))
    isCompact_singleton (r := fun _ => 0) (fun _ => rfl) zero_le_one
    (fun _ t ht => H.frame_left t (by linarith)) (fun _ t ht => H.frame_right t ht.le) ha.1 hb.1
    hC₀ hgap hC₁ hgap' (fun n => (hp n).1)
    (fun n => isEndedSolution_of_isFlowLine H (hline n) (hbc n)) hjets
    fun ε hε => exists_radius_velocity_le_of_homotopy hinv hinv' hone hone' H hline hbefore hafter
      hzero hnonneg (fun _ => ha.1) hbc ha hb (fun _ => rfl)
      (fun n => GaugeSpace.point_gaugeTransform hb.1 (hp n).1)
      (fun n => by simpa only [hinv' _ (hp n).1 _ hb.1] using hindex _ (hp n)) hε
  obtain ⟨N, hN⟩ := eventually_atTop.1 hC
  exact ⟨fun n => N + n, fun _ _ h => Nat.add_lt_add_left h N, δ, hδ, C,
    fun n => hN _ (Nat.le_add_right N n)⟩

end FarTopology.InstantonClosed

end
