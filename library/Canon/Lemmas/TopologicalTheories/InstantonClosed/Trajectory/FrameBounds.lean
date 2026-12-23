import Canon.Lemmas.SeibergWitten.Compactness.FrameFamily
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Trajectory.FrameFamily
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Trajectory.MovingVelocity
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Trajectory.ParameterFamily

/-!
# A smooth path of frames constant near both ends is bounded

The derivatives along a moving frame, its structure functions and its divergences are smooth in
time and point.  So for a path of frames constant before the time `0` and after the time `1` all
the coefficients which enter the Bochner inequality are bounded.

## Main results

* `FarTopology.InstantonClosed.isSmoothFamily_structureFunction`: smoothness.
* `FarTopology.InstantonClosed.exists_bound_of_eventually_const`: bounds of families constant
  outside `[0, 1]`.
* `FarTopology.InstantonClosed.exists_isFramePathBounded`: the bound of a path of frames.
* `FarTopology.InstantonClosed.exists_isFramePathBounded_family`: the bound of a family of paths.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Filter

noncomputable section

namespace FarTopology.InstantonClosed

open InstantonFloer.Closed

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {e : OrientedFrame o}
  {F : ℝ → OrientedFrame o}

/-- The structure functions of a moving frame are a smooth family. -/
theorem isSmoothFamily_structureFunction (hF : IsSmoothFramePath e F) (i j k : Fin 3) :
    IsSmoothFamily fun t => Manifold.structureFunction (F t).isFrame i j k :=
  SeibergWitten.contMDiff_structureFunction_family (e' := fun t => (F t).toFun) e.isFrame
    (fun t => (F t).isFrame) hF.smooth i j k

/-- A family of frames with smooth matrices has smooth inverse matrices. -/
theorem contMDiff_transition_symm {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {F : W → OrientedFrame o} (hF : ∀ a b, ContMDiff (𝓘(ℝ, W).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞
      fun p : W × M => e.transition (F p.1) p.2 a b) (a b : Fin 3) :
    ContMDiff (𝓘(ℝ, W).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞
      fun p : W × M => (F p.1).transition e p.2 a b :=
  (SeibergWitten.contMDiff_inv_frameMatrix_family (e' := fun q => (F q).toFun) e.isFrame
    (fun q => (F q).isFrame) hF a b).congr fun p =>
      (congrFun (congrFun (congrFun (inv_transition e (F p.1)) p.2) a) b).symm

/-- A path of frames with smooth matrices has smooth inverse matrices. -/
theorem isSmoothFramePath_of_smooth
    (hF : ∀ a b, ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞
      fun p : ℝ × M => e.transition (F p.1) p.2 a b) :
    IsSmoothFramePath e F :=
  ⟨hF, contMDiff_transition_symm hF⟩

/-- The members of a smooth family of paths of frames are smooth paths. -/
theorem isSmoothFramePath_member {F : ℝ → ℝ → OrientedFrame o}
    (hF : ∀ a b, ContMDiff (𝓘(ℝ, ℝ × ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞
      fun p : (ℝ × ℝ) × M => e.transition (F p.1.1 p.1.2) p.2 a b) (s : ℝ) :
    IsSmoothFramePath e (F s) :=
  isSmoothFramePath_of_smooth fun a b =>
    isSmoothFamily_member (F := fun r t x => e.transition (F r t) x a b) (hF a b) s

/-- The derivative in time of a moving field of matrices is smooth. -/
theorem isSmoothFamily_matrixVelocity {T : ℝ → M → Matrix (Fin 3) (Fin 3) ℝ}
    (hT : ∀ a b, IsSmoothFamily fun t x => T t x a b) (a b : Fin 3) :
    IsSmoothFamily fun t x => matrixVelocity T t x a b :=
  contMDiff_timeDeriv (hT a b)

/-- A larger constant bounds a bounded path of frames. -/
theorem IsFramePathBounded.mono {F : ℝ → OrientedFrame o} {C C' : ℝ}
    (h : IsFramePathBounded e F C) (hC : C ≤ C') : IsFramePathBounded e F C' where
  toIsSmoothFramePath := h.toIsSmoothFramePath
  frame t i j k l x :=
    ⟨((h.frame t) i j k l x).1.trans hC, ((h.frame t) i j k l x).2.1.trans hC,
      ((h.frame t) i j k l x).2.2.1.trans hC, ((h.frame t) i j k l x).2.2.2.trans hC⟩
  entries t x a b :=
    ⟨(h.entries t x a b).1.trans hC, (h.entries t x a b).2.1.trans hC,
      (h.entries t x a b).2.2.1.trans hC, (h.entries t x a b).2.2.2.1.trans hC,
      (h.entries t x a b).2.2.2.2.trans hC⟩
  velocity t x a b :=
    ⟨(h.velocity t x a b).1.trans hC, fun l => ((h.velocity t x a b).2 l).trans hC⟩

variable [CompactSpace M]

omit [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] in
/-- A continuous family over a compact set of parameters which is constant in the time before `a`
and after `b` is bounded. -/
theorem exists_bound_of_const_outside {f : ℝ → ℝ → M → ℝ}
    (hf : Continuous fun p : (ℝ × ℝ) × M => f p.1.1 p.1.2 p.2) {J : Set ℝ} (hJ : IsCompact J)
    {a b : ℝ} (h₀ : ∀ s ∈ J, ∀ t < a, ∀ t' < a, f s t = f s t')
    (h₁ : ∀ s ∈ J, ∀ t, b < t → ∀ t', b < t' → f s t = f s t') :
    ∃ C, ∀ s ∈ J, ∀ t x, |f s t x| ≤ C := by
  obtain ⟨C, hC⟩ := ((hJ.prod (isCompact_Icc (a := min a b - 1) (b := max a b + 1))).prod
    (isCompact_univ (X := M))).exists_bound_of_continuousOn hf.continuousOn
  have hab : min a b - 1 ≤ max a b + 1 := by linarith [min_le_left a b, le_max_left a b]
  refine ⟨C, fun s hs t x => ?_⟩
  rcases lt_or_ge t (min a b - 1) with h | h
  · rw [h₀ s hs t (by linarith [min_le_left a b]) (min a b - 1) (by linarith [min_le_left a b])]
    exact hC ((s, _), x) ⟨⟨hs, le_rfl, hab⟩, trivial⟩
  rcases le_or_gt t (max a b + 1) with h2 | h2
  · exact hC ((s, t), x) ⟨⟨hs, h, h2⟩, trivial⟩
  · rw [h₁ s hs t (by linarith [le_max_right a b]) (max a b + 1) (by linarith [le_max_right a b])]
    exact hC ((s, _), x) ⟨⟨hs, hab, le_rfl⟩, trivial⟩

omit [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] in
/-- A continuous family which is constant before the time `0` and after the time `1` is
bounded. -/
theorem exists_bound_of_eventually_const {f : ℝ → M → ℝ}
    (hf : Continuous fun p : ℝ × M => f p.1 p.2) (h₀ : ∀ t < 0, ∀ s < 0, f t = f s)
    (h₁ : ∀ t, 1 < t → ∀ s, 1 < s → f t = f s) : ∃ C, ∀ t x, |f t x| ≤ C := by
  obtain ⟨C, hC⟩ := exists_bound_of_const_outside (f := fun _ => f)
    (hf.comp ((continuous_snd.comp continuous_fst).prodMk continuous_snd))
    (isCompact_singleton (x := (0 : ℝ))) (fun _ _ => h₀) fun _ _ => h₁
  exact ⟨C, hC 0 rfl⟩

/-- **A smooth family of paths of frames, constant near both ends, is bounded uniformly over
compact sets of the parameter.** -/
theorem exists_isFramePathBounded_family {F : ℝ → ℝ → OrientedFrame o}
    (hF : ∀ a b, ContMDiff (𝓘(ℝ, ℝ × ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞
      fun p : (ℝ × ℝ) × M => e.transition (F p.1.1 p.1.2) p.2 a b)
    {J : Set ℝ} (hJ : IsCompact J) {c d : ℝ} {e₀ e₁ : OrientedFrame o}
    (h₀ : ∀ s ∈ J, ∀ t < c, F s t = e₀) (h₁ : ∀ s ∈ J, ∀ t, d < t → F s t = e₁) :
    ∃ C₀ : ℝ, 0 ≤ C₀ ∧ ∀ s ∈ J, IsFramePathBounded e (F s) C₀ := by
  set ι := Fin 3 × Fin 3 × Fin 3 × Fin 3
  have hs : ∀ s, IsSmoothFramePath e (F s) := fun s => isSmoothFramePath_of_smooth fun a b =>
    isSmoothFamily_member (F := fun r t x => e.transition (F r t) x a b) (hF a b) s
  set g : ℝ × ℝ → OrientedFrame o := fun q => F q.1 q.2
  have hder := fun i {Φ : ℝ × ℝ → M → ℝ} (hΦ : ContMDiff (𝓘(ℝ, ℝ × ℝ).prod (𝓡 3)) 𝓘(ℝ) ∞
      fun p : (ℝ × ℝ) × M => Φ p.1 p.2) =>
    SeibergWitten.contMDiff_frameDeriv_family' (e' := fun q => (g q).toFun) e.isFrame hF i hΦ
  have hsym : ∀ a b, ContMDiff (𝓘(ℝ, ℝ × ℝ).prod (𝓡 3)) 𝓘(ℝ) ∞
      fun p : (ℝ × ℝ) × M => (g p.1).transition e p.2 a b := fun a b =>
    (SeibergWitten.contMDiff_inv_frameMatrix_family (e' := fun q => (g q).toFun) e.isFrame
      (fun q => (g q).isFrame) hF a b).congr fun p =>
        (congrFun (congrFun (congrFun (inv_transition e (g p.1)) p.2) a) b).symm
  have hstr := SeibergWitten.contMDiff_structureFunction_family (e' := fun q => (g q).toFun)
    e.isFrame (fun q => (g q).isFrame) hF
  have hdiv : ∀ i, ContMDiff (𝓘(ℝ, ℝ × ℝ).prod (𝓡 3)) 𝓘(ℝ) ∞
      fun p : (ℝ × ℝ) × M => Manifold.frameDivergence (g p.1).isFrame i p.2 := fun i =>
    contMDiff_finsetSum fun j _ => hstr j i j
  have hcof : ∀ a b, ContMDiff (𝓘(ℝ, ℝ × ℝ).prod (𝓡 3)) 𝓘(ℝ) ∞
      fun p : (ℝ × ℝ) × M => cofactorField e (g p.1) p.2 a b := fun a b => by
    simp only [cofactorField_apply]
    exact ((hF _ _).mul (hF _ _)).sub ((hF _ _).mul (hF _ _))
  have hcof' : ∀ a b, ContMDiff (𝓘(ℝ, ℝ × ℝ).prod (𝓡 3)) 𝓘(ℝ) ∞
      fun p : (ℝ × ℝ) × M => cofactorField (g p.1) e p.2 a b := fun a b => by
    simp only [cofactorField_apply]
    exact ((hsym _ _).mul (hsym _ _)).sub ((hsym _ _).mul (hsym _ _))
  have hM : ∀ a b, ContMDiff (𝓘(ℝ, ℝ × ℝ).prod (𝓡 3)) 𝓘(ℝ) ∞ fun p : (ℝ × ℝ) × M =>
      (pathMatrix e (F p.1.1) p.1.2 p.2 *
        matrixVelocity (symmMatrix e (F p.1.1)) p.1.2 p.2) a b := fun a b => by
    simp only [Matrix.mul_apply]
    exact contMDiff_finsetSum fun k _ => (hF a k).mul (contMDiff_deriv_parameterFamily
      (F := fun r t x => (F r t).transition e x k b) (hsym k b))
  -- velocities vanish outside the interval
  have hvel : ∀ (Φ : OrientedFrame o → M → Matrix (Fin 3) (Fin 3) ℝ), ∀ s ∈ J, ∀ t,
      t < c ∨ d < t → matrixVelocity (fun r => Φ (F s r)) t = 0 := fun Φ s hsJ t ht => by
    funext x
    ext a b
    rcases ht with ht | ht
    · exact (EventuallyEq.deriv_eq (f := fun _ => Φ e₀ x a b)
        ((eventually_lt_nhds ht).mono fun r hr => by simp only [h₀ s hsJ r hr])).trans
          (deriv_const _ _)
    · exact (EventuallyEq.deriv_eq (f := fun _ => Φ e₁ x a b)
        ((eventually_gt_nhds ht).mono fun r hr => by simp only [h₁ s hsJ r hr])).trans
          (deriv_const _ _)
  have hb : ∀ (Ψ : OrientedFrame o → M → ℝ),
      Continuous (fun p : (ℝ × ℝ) × M => Ψ (g p.1) p.2) →
      ∃ C, ∀ s ∈ J, ∀ t x, |Ψ (F s t) x| ≤ C := fun Ψ hΨ =>
    exists_bound_of_const_outside (f := fun s t => Ψ (F s t)) hΨ hJ (a := c) (b := d)
      (fun s hsJ t ht r hr => by rw [h₀ s hsJ t ht, h₀ s hsJ r hr])
      fun s hsJ t ht r hr => by rw [h₁ s hsJ t ht, h₁ s hsJ r hr]
  choose B₁ hB₁ using fun p : Fin 3 × Fin 3 × Fin 3 =>
    hb (fun f => Manifold.structureFunction f.isFrame p.1 p.2.1 p.2.2)
      (hstr p.1 p.2.1 p.2.2).continuous
  choose B₂ hB₂ using fun p : ι =>
    hb (fun f => Manifold.frameDeriv f.toFun p.2.2.2
      (Manifold.structureFunction f.isFrame p.1 p.2.1 p.2.2.1))
      (hder p.2.2.2 (Φ := fun q => Manifold.structureFunction (g q).isFrame p.1 p.2.1 p.2.2.1)
        (hstr p.1 p.2.1 p.2.2.1)).continuous
  choose B₃ hB₃ using fun i : Fin 3 => hb (fun f => Manifold.frameDivergence f.isFrame i)
    (hdiv i).continuous
  choose B₄ hB₄ using fun p : Fin 3 × Fin 3 =>
    hb (fun f => Manifold.frameDeriv f.toFun p.2 (Manifold.frameDivergence f.isFrame p.1))
      (hder p.2 (Φ := fun q => Manifold.frameDivergence (g q).isFrame p.1) (hdiv p.1)).continuous
  choose B₅ hB₅ using fun p : Fin 3 × Fin 3 => hb (fun f x => e.transition f x p.1 p.2)
    (hF p.1 p.2).continuous
  choose B₆ hB₆ using fun p : Fin 3 × Fin 3 => hb (fun f x => f.transition e x p.1 p.2)
    (hsym p.1 p.2).continuous
  choose B₇ hB₇ using fun p : Fin 3 × Fin 3 => hb (fun f x => cofactorField e f x p.1 p.2)
    (hcof p.1 p.2).continuous
  choose B₈ hB₈ using fun p : Fin 3 × Fin 3 => hb (fun f x => cofactorField f e x p.1 p.2)
    (hcof' p.1 p.2).continuous
  have hz : ∀ s ∈ J, ∀ t, t < c ∨ d < t →
      (fun x => pathMatrix e (F s) t x * matrixVelocity (symmMatrix e (F s)) t x) = 0 :=
    fun s hsJ t ht => by
    funext x
    rw [show matrixVelocity (symmMatrix e (F s)) t = 0 from
      hvel (fun f => f.transition e) s hsJ t ht]
    simp
  choose B₉ hB₉ using fun p : Fin 3 × Fin 3 => exists_bound_of_const_outside
    (f := fun s t x => matrixVelocity (fun r => cofactorField e (F s r)) t x p.1 p.2)
    (contMDiff_deriv_parameterFamily (F := fun r t x => cofactorField e (F r t) x p.1 p.2)
      (hcof p.1 p.2)).continuous hJ (a := c) (b := d)
    (fun s hsJ t ht r hr => by simp only [hvel (cofactorField e) s hsJ t (.inl ht),
      hvel (cofactorField e) s hsJ r (.inl hr)])
    (fun s hsJ t ht r hr => by simp only [hvel (cofactorField e) s hsJ t (.inr ht),
      hvel (cofactorField e) s hsJ r (.inr hr)])
  choose B₁₀ hB₁₀ using fun p : Fin 3 × Fin 3 => exists_bound_of_const_outside
    (f := fun s t x => (pathMatrix e (F s) t x * matrixVelocity (symmMatrix e (F s)) t x) p.1 p.2)
    (hM p.1 p.2).continuous hJ (a := c) (b := d)
    (fun s hsJ t ht r hr => funext fun x => congrFun (congrFun (congrFun
      ((hz s hsJ t (.inl ht)).trans (hz s hsJ r (.inl hr)).symm) x) p.1) p.2)
    (fun s hsJ t ht r hr => funext fun x => congrFun (congrFun (congrFun
      ((hz s hsJ t (.inr ht)).trans (hz s hsJ r (.inr hr)).symm) x) p.1) p.2)
  have hzd : ∀ a b l, ∀ s ∈ J, ∀ t, t < c ∨ d < t → Manifold.frameDeriv (F s t).toFun l
      (fun y => (pathMatrix e (F s) t y * matrixVelocity (symmMatrix e (F s)) t y) a b) = 0 :=
    fun a b l s hsJ t ht => funext fun x => by
      rw [show (fun y => (pathMatrix e (F s) t y * matrixVelocity (symmMatrix e (F s)) t y) a b) =
        fun _ => (0 : ℝ) from
          funext fun y => congrFun (congrFun (congrFun (hz s hsJ t ht) y) a) b]
      exact Manifold.frameDeriv_fun_const (F s t).toFun l 0 x
  choose B₁₁ hB₁₁ using fun p : Fin 3 × Fin 3 × Fin 3 => exists_bound_of_const_outside
    (f := fun s t => Manifold.frameDeriv (F s t).toFun p.2.2
      (fun y => (pathMatrix e (F s) t y * matrixVelocity (symmMatrix e (F s)) t y) p.1 p.2.1))
    (hder p.2.2 (Φ := fun q y => (pathMatrix e (F q.1) q.2 y *
      matrixVelocity (symmMatrix e (F q.1)) q.2 y) p.1 p.2.1) (hM p.1 p.2.1)).continuous hJ
    (a := c) (b := d)
    (fun s hsJ t ht r hr =>
      (hzd _ _ _ s hsJ t (.inl ht)).trans (hzd _ _ _ s hsJ r (.inl hr)).symm)
    (fun s hsJ t ht r hr =>
      (hzd _ _ _ s hsJ t (.inr ht)).trans (hzd _ _ _ s hsJ r (.inr hr)).symm)
  obtain ⟨C, hC⟩ : ∃ C, ∀ i j k l,
      B₁ (i, j, k) ≤ C ∧ B₂ (i, j, k, l) ≤ C ∧ B₃ i ≤ C ∧ B₄ (i, l) ≤ C ∧ B₅ (i, j) ≤ C ∧
        B₆ (i, j) ≤ C ∧ B₇ (i, j) ≤ C ∧ B₈ (i, j) ≤ C ∧ B₉ (i, j) ≤ C ∧ B₁₀ (i, j) ≤ C ∧
        B₁₁ (i, j, l) ≤ C := by
    obtain ⟨C, hC⟩ := Finite.bddAbove_range fun p : ι =>
      |B₁ (p.1, p.2.1, p.2.2.1)| + |B₂ p| + |B₃ p.1| + |B₄ (p.1, p.2.2.2)| + |B₅ (p.1, p.2.1)| +
        |B₆ (p.1, p.2.1)| + |B₇ (p.1, p.2.1)| + |B₈ (p.1, p.2.1)| + |B₉ (p.1, p.2.1)| +
        |B₁₀ (p.1, p.2.1)| + |B₁₁ (p.1, p.2.1, p.2.2.2)|
    refine ⟨C, fun i j k l => ?_⟩
    have h := hC ⟨(i, j, k, l), rfl⟩
    simp only at h
    have := abs_nonneg (B₁ (i, j, k)); have := abs_nonneg (B₂ (i, j, k, l))
    have := abs_nonneg (B₃ i); have := abs_nonneg (B₄ (i, l))
    have := abs_nonneg (B₅ (i, j)); have := abs_nonneg (B₆ (i, j))
    have := abs_nonneg (B₇ (i, j)); have := abs_nonneg (B₈ (i, j))
    have := abs_nonneg (B₉ (i, j)); have := abs_nonneg (B₁₀ (i, j))
    have := abs_nonneg (B₁₁ (i, j, l))
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      linarith [le_abs_self (B₁ (i, j, k)), le_abs_self (B₂ (i, j, k, l)), le_abs_self (B₃ i),
        le_abs_self (B₄ (i, l)), le_abs_self (B₅ (i, j)), le_abs_self (B₆ (i, j)),
        le_abs_self (B₇ (i, j)), le_abs_self (B₈ (i, j)), le_abs_self (B₉ (i, j)),
        le_abs_self (B₁₀ (i, j)), le_abs_self (B₁₁ (i, j, l))]
  refine ⟨|C|, abs_nonneg _, fun s hsJ => ⟨hs s, fun t i j k l x => ?_, fun t x a b => ?_,
    fun t x a b => ?_⟩⟩
  · obtain ⟨c₁, c₂, c₃, c₄, -⟩ := hC i j k l
    exact ⟨(hB₁ (i, j, k) s hsJ t x).trans (c₁.trans (le_abs_self C)),
      (hB₂ (i, j, k, l) s hsJ t x).trans (c₂.trans (le_abs_self C)),
      (hB₃ i s hsJ t x).trans (c₃.trans (le_abs_self C)),
      (hB₄ (i, l) s hsJ t x).trans (c₄.trans (le_abs_self C))⟩
  · obtain ⟨-, -, -, -, c₅, c₆, c₇, c₈, c₉, -⟩ := hC a b 0 0
    exact ⟨(hB₅ (a, b) s hsJ t x).trans (c₅.trans (le_abs_self C)),
      (hB₆ (a, b) s hsJ t x).trans (c₆.trans (le_abs_self C)),
      (hB₇ (a, b) s hsJ t x).trans (c₇.trans (le_abs_self C)),
      (hB₈ (a, b) s hsJ t x).trans (c₈.trans (le_abs_self C)),
      (hB₉ (a, b) s hsJ t x).trans (c₉.trans (le_abs_self C))⟩
  · exact ⟨(hB₁₀ (a, b) s hsJ t x).trans
      ((hC a b 0 0).2.2.2.2.2.2.2.2.2.1.trans (le_abs_self C)),
      fun l => (hB₁₁ (a, b, l) s hsJ t x).trans
        ((hC a b 0 l).2.2.2.2.2.2.2.2.2.2.trans (le_abs_self C))⟩

/-- **A path of frames constant near both ends is bounded.** -/
theorem exists_isFramePathBounded (hF : IsSmoothFramePath e F) {e₀ e₁ : OrientedFrame o}
    (h₀ : ∀ t < 0, F t = e₀) (h₁ : ∀ t, 1 < t → F t = e₁) :
    ∃ C₀ : ℝ, 0 ≤ C₀ ∧ IsFramePathBounded e F C₀ := by
  obtain ⟨C₀, hC₀, h⟩ := exists_isFramePathBounded_family (F := fun _ => F)
    (fun a b => (hF.smooth a b).comp (f := fun p : (ℝ × ℝ) × M => (p.1.2, p.2))
      ((contDiff_snd.comp_contMDiff contMDiff_fst).prodMk contMDiff_snd))
    (isCompact_singleton (x := (0 : ℝ))) (fun _ _ => h₀) fun _ _ => h₁
  exact ⟨C₀, hC₀, h 0 rfl⟩

end FarTopology.InstantonClosed
