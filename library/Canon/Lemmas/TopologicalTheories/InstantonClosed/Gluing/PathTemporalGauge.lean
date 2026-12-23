/-
The temporal gauge for the equation of a path of frames.
-/
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Gluing.ContractionGauge
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Gluing.TemporalGauge
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Natural.RotatedJets

/-!
# The temporal gauge in a moving frame

A decaying solution of the equation of a path of frames and covariant gradients with a time
component `γ` becomes a solution without one in the gauge of the temporal gauge of `γ`, acting at
each time through the frame of that time.  The end at `+∞` moves by the limit of the gauge, acting
through the frame there.

## Main results

* `FarTopology.InstantonClosed.hasDerivAt_deriv_pathFamily`: the derivative along a path of frames
  of a moving family.
* `FarTopology.InstantonClosed.exists_isPathSolution_of_gaugedFlow`: the solution.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Filter InstantonFloer.Closed

noncomputable section

namespace FarTopology.InstantonClosed

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {e e' : OrientedFrame o}
  {F : ℝ → OrientedFrame o} {G : ℝ → Form M → Form M}

/-- The derivative in time of the derivative of a moving family along a path of frames. -/
theorem hasDerivAt_deriv_pathFamily
    (hF : ∀ a b, ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞
      fun p : ℝ × M => e.transition (F p.1) p.2 a b)
    {u : ℝ → M → ℍ[ℝ]} (hu : IsSmoothFamily u) (t : ℝ) (a : Fin 3) (x : M) :
    HasDerivAt (fun s => (F s).deriv a (u s) x)
      (∑ b, pathVelocity e F t x a b • (F t).deriv b (u t) x +
        (F t).deriv a (fun y => deriv (fun s => u s y) t) x) t := by
  have hd : ∀ c, HasDerivAt (fun s => e.transition (F s) x a c)
      (deriv (fun s => e.transition (F s) x a c) t) t := fun c =>
    ((mdifferentiable_iff_differentiable.1 (((hF a c).comp
      (contMDiff_id.prodMk contMDiff_const)).mdifferentiable (by simp))) t).hasDerivAt
  have heq := ((hasDerivAt_deriv_pathFrame hF (u t) t a x).congr_of_eventuallyEq
    (.of_forall fun s => (deriv_eq_sum_transition e (F s) a (u t) x).symm)).unique
      (HasDerivAt.fun_sum fun c _ => (hd c).smul_const (e.deriv c (u t) x))
  refine HasDerivAt.congr_of_eventuallyEq ((HasDerivAt.fun_sum (u := (Finset.univ : Finset _))
    fun c _ => (hd c).fun_smul (hasDerivAt_deriv_family (e := e) hu c t x)).congr_deriv ?_)
      (.of_forall fun s => deriv_eq_sum_transition e (F s) a (u s) x)
  rw [heq, deriv_eq_sum_transition e (F t) a _ x, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun c _ => add_comm _ _

/-- The transform of a smooth path by a smooth family, through a path of frames, is smooth. -/
theorem isSmoothPath_gaugeTransform_pathFrame
    (hF : ∀ a b, ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞
      fun p : ℝ × M => e.transition (F p.1) p.2 a b)
    {B : ℝ → Form M} (hB : IsSmoothPath B) {u : ℝ → M → ℍ[ℝ]} (hu : IsSmoothFamily u)
    (hug : ∀ t, u t ∈ gaugeGroup M) :
    IsSmoothPath fun t => gaugeTransform (F t) (u t) (B t) := fun a => by
  have hs := isSmoothFamily_star hu
  have hd : IsSmoothFamily fun t x => ∑ b, e.transition (F t) x a b • e.deriv b (u t) x :=
    contMDiff_finsetSum fun b _ => (hF a b).smul (isSmoothFamily_familyFrameDeriv hu b)
  refine ContMDiff.congr
    ((isSmoothFamily_mul (isSmoothFamily_mul hs (hB a)) hu).add (isSmoothFamily_mul hs hd))
    fun p => ?_
  simp only [gaugeTransform, Pi.add_apply, inv_eq_star_of_mem_gaugeGroup (hug p.1),
    deriv_eq_sum_transition e (F p.1)]

variable [CompactSpace M]

/-- **The temporal gauge in a moving frame**: a decaying solution with time component `γ` gives a
solution, to the transform of its end in the frame there. -/
theorem exists_isPathSolution_of_gaugedFlow [T2Space M] {R : ℝ}
    (hF : ∀ a b, ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞
      fun p : ℝ × M => e.transition (F p.1) p.2 a b)
    (hFl : ∀ t, t ≤ -R → F t = e) (hFr : ∀ t, R ≤ t → F t = e')
    (hG : ∀ g ∈ gaugeGroup M, ∀ t B, IsConnection B →
      G t (gaugeTransform e g B) = fun a x => star (g x) * G t B a x * g x)
    {α β : Form M} (hα : IsConnection α) (hβ : IsConnection β) {B : ℝ → Form M}
    {γ : ℝ → M → ℍ[ℝ]} (hB : ∀ t, IsConnection (B t)) (hBs : IsSmoothPath B)
    (hγ : IsSmoothFamily γ) (hγre : ∀ t x, (γ t x).re = 0)
    (hγd : IsExpSmall e univ fun t => (γ t, (0 : Form M)))
    (heq : ∀ t a x, deriv (fun s => B s a x) t =
      pathField e F G t (B t) a x + covDeriv (F t) (B t) (γ t) a x)
    (hBα : IsExpSmall e (Iic 0) fun t => (0, B t - α))
    (hBβ : IsExpSmall e (Ici 0) fun t => (0, B t - β)) :
    ∃ (u : ℝ → M → ℍ[ℝ]) (g : M → ℍ[ℝ]), IsSmoothFamily u ∧ (∀ t, u t ∈ gaugeGroup M) ∧
      g ∈ gaugeGroup M ∧ (∀ t x, HasDerivAt (fun s => u s x) (-γ t x * u t x) t) ∧
      (∀ x, Tendsto (fun t => u t x) atBot (𝓝 1)) ∧
      IsPathSolution e F G α (gaugeTransform e' g β)
        fun t => gaugeTransform (F t) (u t) (B t) := by
  have hc : ∀ {f : M → ℍ[ℝ]}, ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ f →
      IsSmoothFamily fun (_ : ℝ) x => f x := fun hf => hf.comp contMDiff_snd
  have h0 : IsSmoothFamily fun (_ : ℝ) (_ : M) => (0 : ℍ[ℝ]) := contMDiff_const
  -- the same right end in the frame of the start
  set T := e'.transition e
  set T' := e.transition e'
  set B₁ : ℝ → Form M := fun t => matForm T (B t) with hB₁
  set β₁ : Form M := matForm T β with hβ₁
  have hB₁s : IsSmoothPath B₁ := fun a => contMDiff_finsetSum fun b _ =>
    ((contMDiff_transition e' e a b).comp contMDiff_snd).smul (hBs b)
  have hβ₁c : IsConnection β₁ := isConnection_matForm e' e hβ
  have hB₁d : IsExpSmall e (Ici 0) fun t => (0, B₁ t - β₁) := by
    have h := isExpSmall_turnPair (e' := e) (contMDiff_transition e' e)
      (isSmoothPairPath_sub hBs hβ) hBβ
    convert h using 2 with t
    refine Prod.ext rfl (funext fun a => funext fun x => ?_)
    simp [turnPair, B₁, β₁, T, matForm, smul_sub, Finset.sum_sub_distrib]
  obtain ⟨δ₀, hδ₀, hγb⟩ := (isExpSmall_iff_isFamilyBounded hγ fun _ => h0).1 hγd
  obtain ⟨δ₁, hδ₁, hαb⟩ :=
    (isExpSmall_iff_isFamilyBounded h0 fun a => (hBs a).sub (hc (hα a).1)).1 hBα
  obtain ⟨δ₂, hδ₂, hβb⟩ :=
    (isExpSmall_iff_isFamilyBounded h0 fun a => (hB₁s a).sub (hc (hβ₁c a).1)).1 hB₁d
  set δ := min δ₀ (min δ₁ δ₂)
  have hδ : 0 < δ := lt_min hδ₀ (lt_min hδ₁ hδ₂)
  have hmono : ∀ {δ' : ℝ}, δ ≤ δ' → ∀ t : ℝ, Real.exp (-δ' * |t|) ≤ Real.exp (-δ * |t|) :=
    fun h t => Real.exp_le_exp.2 (by nlinarith [abs_nonneg t])
  obtain ⟨u, g, hu, hug, hg, hud, hum, hup⟩ := exists_temporalGauge (e := e) hγ hγre hδ
    fun n => (hγb n).1.mono subset_rfl fun t _ => hmono (min_le_left _ _) t
  have hα' := isFamilyBounded_gaugeTransform_sub (g := fun _ => 1) hδ.le hBs hα hu hug
    one_mem_gaugeGroup (S := Iic 0) (fun a n => ((hαb n).2 a).mono subset_rfl fun t _ =>
      hmono ((min_le_right _ _).trans (min_le_left _ _)) t) hum
  have hβ' := isFamilyBounded_gaugeTransform_sub hδ.le hB₁s hβ₁c hu hug hg (S := Ici 0)
    (fun a n => ((hβb n).2 a).mono subset_rfl fun t _ =>
      hmono ((min_le_right _ _).trans (min_le_right _ _)) t) hup
  have hone : gaugeTransform e (fun _ => 1) α = α :=
    funext fun a => funext fun x => by simp [gaugeTransform, deriv_of_const]
  rw [hone] at hα'
  have hsmooth := isSmoothPath_gaugeTransform_pathFrame hF hBs hu hug
  have hgc := isConnection_gaugeTransform e hg hβ₁c
  have hAe : IsSmoothPath fun t => gaugeTransform e (u t) (B t) :=
    isSmoothPath_gaugeTransform_pathFrame (F := fun _ => e)
      (fun a b => (contMDiff_transition e e a b).comp contMDiff_snd) hBs hu hug
  have hA₁ : IsSmoothPath fun t => gaugeTransform e (u t) (B₁ t) :=
    isSmoothPath_gaugeTransform_pathFrame (F := fun _ => e)
      (fun a b => (contMDiff_transition e e a b).comp contMDiff_snd) hB₁s hu hug
  -- the right end transforms in the last frame
  have hback : ∀ (v : M → ℍ[ℝ]) (C : Form M),
      matForm T' (gaugeTransform e v (matForm T C)) = gaugeTransform e' v C := fun v C => by
    rw [← gaugeTransform_matForm, matForm_matForm]
    refine congrArg _ ?_
    rw [show (fun x => T' x * T x) = fun _ => 1 from
      funext fun x => transition_mul_transition_eq_one e' e x, matForm_one]
  -- outside a compact interval of times the frame is constant
  have hend : ∀ {S : Set ℝ} {O : Set ℝ} {f : OrientedFrame o} {Γ : Form M}, IsOpen O →
      IsConnection Γ → (∀ s ∈ O, F s = f) → (∀ t ∈ S, t ∈ O ∨ |t| ≤ |R| + 1) →
      IsExpSmall e S (fun t => ((0 : M → ℍ[ℝ]), gaugeTransform f (u t) (B t) - Γ)) →
      IsExpSmall e S fun t => ((0 : M → ℍ[ℝ]), gaugeTransform (F t) (u t) (B t) - Γ) := by
    intro S O f Γ hO hΓ hf hS h
    obtain ⟨δ', hδ', hC⟩ := h
    have hfar : IsExpSmall e (S ∩ O) fun t =>
        ((0 : M → ℍ[ℝ]), gaugeTransform (F t) (u t) (B t) - Γ) := by
      refine ⟨δ', hδ', fun j w => (hC j w).imp fun C hC t ht => ?_⟩
      rw [iterate_timeDeriv_eqOn hO (v := fun s => ((0 : M → ℍ[ℝ]),
        gaugeTransform f (u s) (B s) - Γ)) (fun s hs => by simp [hf s hs]) j ht.2]
      exact hC t ht.1
    simpa using isExpSmall_translate (isSmoothPairPath_sub hsmooth hΓ)
      (isCompact_Icc (a := -(|R| + 1)) (b := |R| + 1)) (c := 0) (S' := S)
      (fun t ht => by
        rw [add_zero]
        exact (hS t ht).imp (fun h => ⟨ht, h⟩) fun h => abs_le.1 h) hfar
  refine ⟨u, g, hu, hug, hg, hud, fun x => ?_,
    fun t => isConnection_gaugeTransform _ (hug t) (hB t), hsmooth, fun t a x => ?_, ?_, ?_⟩
  · obtain ⟨C, -, hC⟩ := hum 0
    refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero' (.of_forall fun _ => norm_nonneg _)
      (eventually_of_mem (Iic_mem_atBot (0 : ℝ)) fun t ht => hC t ht x) ?_)
    simpa using ((Real.tendsto_exp_atBot.comp
      (tendsto_abs_atBot_atTop.const_mul_atTop_of_neg (neg_neg_of_pos hδ)))).const_mul C
  · obtain ⟨L, hL⟩ := exists_clm_eq_star
    have hinv : ∀ s, (u s x)⁻¹ = star (u s x) := fun s =>
      inv_eq_star_of_mem_gaugeGroup (hug s) x
    have hs : HasDerivAt (fun s => star (u s x)) (star (-γ t x * u t x)) t := by
      simpa [Function.comp_def, hL] using L.hasFDerivAt.comp_hasDerivAt t (hud t x)
    have hdB : HasDerivAt (fun s => B s a x)
        (pathField e F G t (B t) a x + covDeriv (F t) (B t) (γ t) a x) t := by
      rw [← heq]; exact ((contDiff_time (hBs a) x).differentiable (by simp) t).hasDerivAt
    have hdu : HasDerivAt (fun s => (F s).deriv a (u s) x)
        (∑ b, pathVelocity e F t x a b • (F t).deriv b (u t) x -
          ((F t).deriv a (γ t) x * u t x + γ t x * (F t).deriv a (u t) x)) t := by
      refine (hasDerivAt_deriv_pathFamily hF hu t a x).congr_deriv ?_
      rw [show (fun y => deriv (fun s => u s y) t) = fun y => -γ t y * u t y from
        funext fun y => (hud t y).deriv]
      simp only [neg_mul]
      rw [show (F t).deriv a (fun y => -(γ t y * u t y)) x =
          -(F t).deriv a (fun y => γ t y * u t y) x from
        deriv_clm_comp (-ContinuousLinearMap.id ℝ ℍ[ℝ]) a
          ((contMDiff_slice (isSmoothFamily_mul hγ hu) t x).mdifferentiableAt (by simp)),
        (F t).deriv_fun_mul a ((contMDiff_slice hγ t x).mdifferentiableAt (by simp))
          ((contMDiff_slice hu t x).mdifferentiableAt (by simp)), sub_eq_add_neg]
      abel
    simp only [gaugeTransform, hinv]
    rw [show deriv (fun s => star (u s x) * B s a x * u s x +
      star (u s x) * (F s).deriv a (u s) x) t = _ from
        (((hs.mul hdB).mul (hud t x)).add (hs.mul hdu)).deriv]
    simp only [pathField, Pi.add_apply]
    rw [starCurvature_gaugeTransform (F t) (hug t) (hB t),
      pathGradient_gaugeTransform (hG (u t) (hug t)) t (hB t), StarMul.star_mul, star_neg,
      Quaternion.star_eq_neg.2 (hγre t x), neg_neg]
    simp only [matForm, gaugeTransform, inv_eq_star_of_mem_gaugeGroup (hug t), covDeriv,
      Ring.lie_def, Pi.mul_apply, Fin.sum_univ_three, smul_add, mul_smul_comm, smul_mul_assoc,
      mul_add, add_mul, sub_eq_add_neg, neg_mul, mul_neg, neg_add_rev,
      mul_assoc]
    abel
  · refine hend (O := Iio (-R)) isOpen_Iio hα (fun s hs => hFl s (le_of_lt hs))
      (fun t (ht : t ≤ 0) => ?_) ((isExpSmall_iff_isFamilyBounded h0 fun a =>
        (hAe a).sub (hc (hα a).1)).2
        ⟨δ, hδ, fun n => ⟨isFamilyBounded_zero _ _ n, fun a => hα' a n⟩⟩)
    rcases lt_or_ge t (-R) with h | h
    · exact Or.inl h
    · exact Or.inr (abs_le.2 ⟨by linarith [le_abs_self R], by linarith [abs_nonneg R]⟩)
  · refine hend (O := Ioi R) isOpen_Ioi (isConnection_gaugeTransform e' hg hβ)
      (fun s hs => hFr s (le_of_lt hs)) (fun t (ht : 0 ≤ t) => ?_) ?_
    · rcases lt_or_ge R t with h | h
      · exact Or.inl h
      · exact Or.inr (abs_le.2 ⟨by linarith [abs_nonneg R], by linarith [le_abs_self R]⟩)
    · have h := isExpSmall_turnPair (e' := e) (contMDiff_transition e e')
        (isSmoothPairPath_sub hA₁ hgc) ((isExpSmall_iff_isFamilyBounded h0 fun a =>
          (hA₁ a).sub (hc (hgc a).1)).2
          ⟨δ, hδ, fun n => ⟨isFamilyBounded_zero _ _ n, fun a => hβ' a n⟩⟩)
      convert h using 2 with t
      refine Prod.ext rfl ?_
      rw [← hback (u t) (B t), ← hback g β]
      funext a x
      simp [turnPair, B₁, β₁, T', matForm, smul_sub, Finset.sum_sub_distrib]

end FarTopology.InstantonClosed

end
