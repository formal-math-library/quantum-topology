import Canon.Lemmas.ClassicalLanglands.DetCohomology.Weil.Sheaf.LineGenerators
import Canon.Lemmas.StatementNotions.ChernForm.Metric

/-!
# Operations on Hermitian metrics

Two Hermitian metrics on a line bundle differ by a positive function, and metrics on two line
bundles give one on their tensor product, whose curvature is the sum.

## Main results

* `StatementNotions.exists_log_eq_log_add`: the quotient of two metrics.
* `StatementNotions.exists_tensor_metric`: the tensor product of two metrics.
-/

open AlgebraicGeometry CategoryTheory Scheme.Modules Scheme.ValuedPoints Set Filter
open scoped Manifold ContDiff Topology

noncomputable section

namespace StatementNotions

open SchemePoints

variable {X : Over (Spec (CommRingCat.of ℂ))} {N N' : X.left.Modules} {M : Type*}
  {j : M → analyticPoints X}

/-- Every point has a generator. -/
theorem exists_isGenerator_pointsIn (hN : N.IsInvertible) (p : analyticPoints X) :
    ∃ (W : X.left.Opens) (s : Γ(N, W)), IsGenerator N s ∧ p ∈ pointsIn W := by
  obtain ⟨W, hW, s, hs⟩ := hN.exists_isGenerator (basePoint p)
  exact ⟨W, s, hs, mem_pointsIn_iff.2 hW⟩

/-- Two generators at a point differ by the same factor in all metrics. -/
theorem exists_forall_eq_mul {W W' : X.left.Opens} {s : Γ(N, W)} {t : Γ(N, W')}
    (hs : IsGenerator N s) (ht : IsGenerator N t) {x : M} (hx : j x ∈ pointsIn W)
    (hx' : j x ∈ pointsIn W') : ∃ r : ℝ, 0 < r ∧ ∀ h : ∀ {W : X.left.Opens}, Γ(N, W) → M → ℝ,
      (∀ {W W' : X.left.Opens} (hW : W' ≤ W) (t : Γ(N, W)) (f : Γ(X.left, W')) (x : M),
        j x ∈ pointsIn W' → h (f • N.res hW t) x = ‖evalOrZero f (j x)‖ ^ 2 * h t x) →
          h t x = r * h s x := by
  let V : X.left.Opens := W ⊓ W'
  have hV : j x ∈ pointsIn V := by
    rw [pointsIn_inf]
    exact ⟨hx, hx'⟩
  obtain ⟨f, hf⟩ := (hs V inf_le_left).2 (N.res inf_le_right t)
  obtain ⟨g, hg⟩ := (ht V inf_le_right).2 (N.res inf_le_left s)
  dsimp only at hf hg
  have h1 : g * f = 1 := by
    refine (hs V inf_le_left).1 ?_
    dsimp only
    rw [mul_smul, hf, hg, one_smul]
  have h0 : evalOrZero f (j x) ≠ 0 := fun h0 => by
    have h2 := congrArg (fun f => evalOrZero f (j x)) h1
    rw [evalOrZero_mul _ _ hV, h0, mul_zero, evalOrZero_of_mem _ hV, map_one] at h2
    exact one_ne_zero h2.symm
  refine ⟨‖evalOrZero f (j x)‖ ^ 2, by positivity, fun h hh => ?_⟩
  have h3 := hh inf_le_right t (1 : Γ(X.left, V)) x hV
  rw [one_smul, evalOrZero_of_mem _ hV, map_one, norm_one, one_pow, one_mul] at h3
  rw [← h3, ← hh inf_le_left s f x hV, hf]

section Change

variable {h h' : ∀ {W : X.left.Opens}, Γ(N, W) → M → ℝ}
  (h1 : ∀ {W W' : X.left.Opens} (hW : W' ≤ W) (t : Γ(N, W)) (f : Γ(X.left, W')) (x : M),
    j x ∈ pointsIn W' → h (f • N.res hW t) x = ‖evalOrZero f (j x)‖ ^ 2 * h t x)
  (h1' : ∀ {W W' : X.left.Opens} (hW : W' ≤ W) (t : Γ(N, W)) (f : Γ(X.left, W')) (x : M),
    j x ∈ pointsIn W' → h' (f • N.res hW t) x = ‖evalOrZero f (j x)‖ ^ 2 * h' t x)
  (h2 : ∀ {W : X.left.Opens} (t : Γ(N, W)), IsGenerator N t → ∀ x, j x ∈ pointsIn W → 0 < h t x)
  (h2' : ∀ {W : X.left.Opens} (t : Γ(N, W)), IsGenerator N t → ∀ x, j x ∈ pointsIn W → 0 < h' t x)

include h1 h1' h2 h2'

/-- Two metrics differ by a function. -/
theorem exists_log_eq_log_add (hN : N.IsInvertible) :
    ∃ u : M → ℝ, ∀ {W : X.left.Opens} (t : Γ(N, W)), IsGenerator N t → ∀ x, j x ∈ pointsIn W →
      Real.log (h' t x) = Real.log (h t x) + u x := by
  choose W s hs hW using fun x => exists_isGenerator_pointsIn hN (j x)
  refine ⟨fun x => Real.log (h' (s x) x) - Real.log (h (s x) x), fun t ht x hx => ?_⟩
  obtain ⟨r, hr, h3⟩ := exists_forall_eq_mul (hs x) ht (hW x) hx
  rw [h3 h h1, h3 h' h1', Real.log_mul hr.ne' (h2 _ (hs x) x (hW x)).ne',
    Real.log_mul hr.ne' (h2' _ (hs x) x (hW x)).ne']
  ring

end Change

section Tensor

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace M]
  [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] (hj : Continuous j)
  (hreg : ∀ {W : X.left.Opens} (f : Γ(X.left, W)) (x : M), j x ∈ pointsIn W →
    ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, ℂ) ∞ (fun y => evalOrZero f (j y)) x)
  {J : ∀ x : M, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x}
  (hJ : ∀ {W : X.left.Opens} (f : Γ(X.left, W)) (x : M), j x ∈ pointsIn W → ∀ v,
    mvfderiv 𝓘(ℝ, E) (fun y => evalOrZero f (j y)) x (J x v) =
      Complex.I * mvfderiv 𝓘(ℝ, E) (fun y => evalOrZero f (j y)) x v)
  (hJ' : ∀ x, DifferentiableAt ℝ (endomorphismInChart J x) (extChartAt 𝓘(ℝ, E) x x))
  {h : ∀ {W : X.left.Opens}, Γ(N, W) → M → ℝ} {h' : ∀ {W : X.left.Opens}, Γ(N', W) → M → ℝ}
  (h1 : ∀ {W W' : X.left.Opens} (hW : W' ≤ W) (t : Γ(N, W)) (f : Γ(X.left, W')) (x : M),
    j x ∈ pointsIn W' → h (f • N.res hW t) x = ‖evalOrZero f (j x)‖ ^ 2 * h t x)
  (h1' : ∀ {W W' : X.left.Opens} (hW : W' ≤ W) (t : Γ(N', W)) (f : Γ(X.left, W')) (x : M),
    j x ∈ pointsIn W' → h' (f • N'.res hW t) x = ‖evalOrZero f (j x)‖ ^ 2 * h' t x)
  (h2 : ∀ {W : X.left.Opens} (t : Γ(N, W)), IsGenerator N t → ∀ x, j x ∈ pointsIn W →
    0 < h t x ∧ ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ (h t) x)
  (h2' : ∀ {W : X.left.Opens} (t : Γ(N', W)), IsGenerator N' t → ∀ x, j x ∈ pointsIn W →
    0 < h' t x ∧ ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ (h' t) x)

include hj hreg hJ hJ' h1 h1' h2 h2'

/-- The tensor product of two metrics. -/
theorem exists_tensor_metric (hN : N.IsInvertible) (hN' : N'.IsInvertible) :
    ∃ k : ∀ {W : X.left.Opens}, Γ(tensorObj N N', W) → M → ℝ,
      (∀ {W W' : X.left.Opens} (hW : W' ≤ W) (t : Γ(tensorObj N N', W)) (f : Γ(X.left, W')) (x : M),
        j x ∈ pointsIn W' →
          k (f • (tensorObj N N').res hW t) x = ‖evalOrZero f (j x)‖ ^ 2 * k t x) ∧
      ∀ {W : X.left.Opens} (t : Γ(tensorObj N N', W)), IsGenerator (tensorObj N N') t →
        ∀ x, j x ∈ pointsIn W → 0 < k t x ∧ ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ (k t) x ∧
          ∃ (V : X.left.Opens) (s : Γ(N, V)) (s' : Γ(N', V)), IsGenerator N s ∧ IsGenerator N' s' ∧
            j x ∈ pointsIn V ∧
            Manifold.extDeriv 𝓘(ℝ, E) (twistedDifferential J fun y => Real.log (k t y)) x =
              Manifold.extDeriv 𝓘(ℝ, E) (twistedDifferential J fun y => Real.log (h s y)) x +
              Manifold.extDeriv 𝓘(ℝ, E) (twistedDifferential J fun y => Real.log (h' s' y)) x := by
  have hex : ∀ x : M, ∃ (V : X.left.Opens) (s : Γ(N, V)) (s' : Γ(N', V)), IsGenerator N s ∧
      IsGenerator N' s' ∧ j x ∈ pointsIn V := fun x => by
    obtain ⟨W, s, hs, hW⟩ := exists_isGenerator_pointsIn hN (j x)
    obtain ⟨W', s', hs', hW'⟩ := exists_isGenerator_pointsIn hN' (j x)
    refine ⟨W ⊓ W', N.res inf_le_left s, N'.res inf_le_right s', hs.res _, hs'.res _, ?_⟩
    rw [pointsIn_inf]
    exact ⟨hW, hW'⟩
  choose V s s' hs hs' hV using hex
  have hss : ∀ i, IsGenerator (tensorObj N N') (tmul (s i) (s' i)) := fun i => (hs i).tmul (hs' i)
  have hU : ∀ x, ∃ i, j x ∈ pointsIn (V i) := fun x => ⟨x, hV x⟩
  have hcoc : ∀ i l (W : X.left.Opens) (hi : W ≤ V i) (hl : W ≤ V l) (g : Γ(X.left, W)),
      g • (tensorObj N N').res hl (tmul (s l) (s' l)) =
          (tensorObj N N').res hi (tmul (s i) (s' i)) →
        ∀ x, j x ∈ pointsIn W → h (s i) x * h' (s' i) x =
          ‖evalOrZero g (j x)‖ ^ 2 * (h (s l) x * h' (s' l) x) := fun i l W hi hl g hg x hx => by
    obtain ⟨f, hf⟩ := (hs l W hl).2 (N.res hi (s i))
    obtain ⟨f', hf'⟩ := (hs' l W hl).2 (N'.res hi (s' i))
    dsimp only at hf hf'
    have e : g = f * f' := by
      refine (hss l W hl).1 (hg.trans ((res_tmul hi (s i) (s' i)).trans (Eq.trans ?_
        (congrArg ((f * f') • ·) (res_tmul hl (s l) (s' l)).symm))))
      refine (congrArg₂ tmul hf hf').symm.trans ?_
      rw [smul_tmul_left, tmul_smul_right, smul_smul]
    have e1 : h (s i) x = ‖evalOrZero f (j x)‖ ^ 2 * h (s l) x := by
      have := h1 hi (s i) (1 : Γ(X.left, W)) x hx
      rw [one_smul, evalOrZero_of_mem _ hx, map_one, norm_one, one_pow, one_mul] at this
      rw [← this, ← h1 hl (s l) f x hx, hf]
    have e2 : h' (s' i) x = ‖evalOrZero f' (j x)‖ ^ 2 * h' (s' l) x := by
      have := h1' hi (s' i) (1 : Γ(X.left, W)) x hx
      rw [one_smul, evalOrZero_of_mem _ hx, map_one, norm_one, one_pow, one_mul] at this
      rw [← this, ← h1' hl (s' l) f' x hx, hf']
    rw [e1, e2, e, evalOrZero_mul _ _ hx, norm_mul]
    ring
  obtain ⟨k, hk⟩ := exists_metric (j := j) (fun i => tmul (s i) (s' i)) hss hU
    (fun i y => h (s i) y * h' (s' i) y) hcoc
  have ha0 : ∀ i x, j x ∈ pointsIn (V i) → 0 < h (s i) x * h' (s' i) x := fun i x hx =>
    mul_pos (h2 _ (hs i) x hx).1 (h2' _ (hs' i) x hx).1
  have ha : ∀ i x, j x ∈ pointsIn (V i) →
      ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ (fun y => h (s i) y * h' (s' i) y) x := fun i x hx => by
    have hm : ContDiff ℝ ∞ fun r : ℝ × ℝ => r.1 * r.2 := contDiff_fst.mul contDiff_snd
    exact hm.contDiffAt.contMDiffAt.comp x
      ((h2 _ (hs i) x hx).2.prodMk_space (h2' _ (hs' i) x hx).2)
  refine ⟨k, fun hW t f x hx => metric_smul_res hss hk hU hW t f x hx, fun t ht x hx =>
    ⟨metric_pos hss hk hU ha0 ht x hx, contMDiffAt_metric hss hk hj hreg hU ha ht x hx, V x, s x,
      s' x, hs x, hs' x, hV x, ?_⟩⟩
  have hlog : ∀ {g : M → ℝ}, ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ g x → 0 < g x →
      ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, ℝ) 2 (fun y => Real.log (g y)) x := fun hg hg0 =>
    (((Real.contDiffAt_log (n := ∞)).2 hg0.ne').contMDiffAt.comp x hg).of_le ENat.LEInfty.out
  have e : (fun y => Real.log (h (s x) y * h' (s' x) y)) =ᶠ[𝓝 x]
      (fun y => Real.log (h (s x) y)) + fun y => Real.log (h' (s' x) y) := by
    filter_upwards [hj.continuousAt.eventually_mem ((isOpen_pointsIn (V x)).mem_nhds (hV x))]
      with y hy
    exact Real.log_mul (h2 _ (hs x) y hy).1.ne' (h2' _ (hs' x) y hy).1.ne'
  rw [extDeriv_log_metric hss hk hj hreg hJ ha0 ha ht hx (hV x) (hJ' x),
    extDeriv_twistedDifferential_congr J e, extDeriv_twistedDifferential_add J
      (hlog (h2 _ (hs x) x (hV x)).2 (h2 _ (hs x) x (hV x)).1)
      (hlog (h2' _ (hs' x) x (hV x)).2 (h2' _ (hs' x) x (hV x)).1) (hJ' x)]

end Tensor

end StatementNotions
