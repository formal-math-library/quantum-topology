/-
Solutions of the linearised flow of monopole Floer theory on half lines.
-/
import Canon.Lemmas.MonopoleFloer.BlownUp.DecayingVariations
import Canon.Lemmas.MonopoleFloer.BlownUp.TangentFlow
import Canon.Lemmas.MonopoleFloer.BlownUp.TestPaths
import Canon.Lemmas.MonopoleFloer.Reversal.Trajectory
import Canon.Lemmas.RefinedNotions.StableManifolds.AsymptoticSum
import Canon.Lemmas.RefinedNotions.StableManifolds.Basic
import Canon.Lemmas.RefinedNotions.StableManifolds.Values

/-!
# Solutions of the linearised flow on half lines

Let the linearised flow equation along a trajectory be solvable.  Then each vector tangent to the
blow-up at time zero is a sum of the values of two solutions, one on `(-∞, 0]` and one on `[0, ∞)`.
The proof takes a path of variations with the given value that solves the equation to infinite order
at time zero.  There its error may be cut off, and the solution with the cut error on the right
separates the two half lines.

## Main result

* `RefinedNotions.exists_halfLine_add`: **the sum.**
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace Topology
open Set Filter Manifold MeasureTheory MonopoleFloer FurtherProofs.MonopoleKnot

noncomputable section

namespace RefinedNotions

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]

private theorem isSmoothTangentPath_add {v w : ℝ → Tangent Y} (hv : IsSmoothTangentPath v)
    (hw : IsSmoothTangentPath w) : IsSmoothTangentPath fun t => v t + w t :=
  ⟨isSmoothFamily_add hv.1 hw.1, hv.2.add hw.2⟩

private theorem isSmoothTangentPath_smul {v : ℝ → Tangent Y} (hv : IsSmoothTangentPath v)
    {χ : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ) : IsSmoothTangentPath fun t => χ t • v t :=
  ⟨isSmoothFamily_smul hv.1 hχ, hχ.mul hv.2⟩

variable [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y]

/-- Asymptotic sums of paths of variations. -/
private theorem exists_isSmoothTangentPath_eq_sum_add [Nonempty Y] {c : ℕ → ℝ → Tangent Y}
    (hc : ∀ k, IsSmoothTangentPath (c k)) : ∃ W : ℝ → Tangent Y, IsSmoothTangentPath W ∧
      ∀ n, ∃ R : ℝ → Tangent Y, IsSmoothTangentPath R ∧
        ∀ t, W t = ∑ k ∈ Finset.range n, t ^ k • c k t + t ^ n • R t := by
  obtain ⟨y₀⟩ := ‹Nonempty Y›
  obtain ⟨W, hW, h⟩ := exists_contMDiff_eq_sum_add (V := (Fin 3 → ℝ) × ℝ × ℍ[ℝ])
    (c := fun k (p : ℝ × Y) => ((c k p.1).1 p.2, (c k p.1).2.1, (c k p.1).2.2 p.2)) fun k =>
      (hc k).1.1.prodMk_space (((hc k).2.contMDiff.comp contMDiff_fst).prodMk_space (hc k).1.2)
  let P (W : ℝ × Y → (Fin 3 → ℝ) × ℝ × ℍ[ℝ]) (t : ℝ) : Tangent Y :=
    (fun y => (W (t, y)).1, (W (t, y₀)).2.1, fun y => (W (t, y)).2.2)
  have hP {W : ℝ × Y → (Fin 3 → ℝ) × ℝ × ℍ[ℝ]}
      (hW : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, (Fin 3 → ℝ) × ℝ × ℍ[ℝ]) ∞ W) :
      IsSmoothTangentPath (P W) := by
    have h1 : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ fun t => (W (t, y₀)).2.1 :=
      contDiff_snd.fst.contMDiff.comp (hW.comp (contMDiff_id.prodMk contMDiff_const))
    exact ⟨⟨contDiff_fst.contMDiff.comp hW, contDiff_snd.snd.contMDiff.comp hW⟩,
      contMDiff_iff_contDiff.1 h1⟩
  refine ⟨P W, hP hW, fun n => ?_⟩
  obtain ⟨R, hR, hn⟩ := h n
  refine ⟨P R, hP hR, fun t => Prod.ext (funext fun y => ?_) (Prod.ext ?_ (funext fun y => ?_))⟩
  · simp [P, hn, Prod.fst_sum]
  · simp [P, hn, Prod.fst_sum, Prod.snd_sum]
  · simp [P, hn, Prod.snd_sum]

omit [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y] in
/-- A path of variations that vanishes to infinite order at time zero may be cut off there. -/
private theorem isSmoothTangentPath_ite {G : ℝ → Tangent Y} (hG : ∀ n : ℕ, ∃ R : ℝ → Tangent Y,
      IsSmoothTangentPath R ∧ ∀ t, G t = t ^ n • R t) :
    IsSmoothTangentPath fun t => (if 0 ≤ t then (1 : ℝ) else 0) • G t := by
  have h1 : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ (Prod.fst : ℝ × Y → ℝ) := contMDiff_fst
  choose R hR h using hG
  have h2 := contMDiff_ite_of_flat (f := fun p : ℝ × Y => (G p.1).1 p.2) h1 fun n =>
    ⟨_, (hR n).1.1, fun p => by rw [h n]; rfl⟩
  have h3 := contMDiff_ite_of_flat (f := fun p : ℝ × Y => (G p.1).2.2 p.2) h1 fun n =>
    ⟨_, (hR n).1.2, fun p => by rw [h n]; rfl⟩
  have h4 := contMDiff_ite_of_flat (f := fun t => (G t).2.1) contMDiff_id fun n =>
    ⟨_, (hR n).2.contMDiff, fun t => by rw [h n]; rfl⟩
  refine ⟨⟨h2.congr fun p => ?_, h3.congr fun p => ?_⟩,
    contMDiff_iff_contDiff.1 (h4.congr fun t => ?_)⟩
  · by_cases h0 : 0 ≤ p.1 <;> simp [h0]
  · by_cases h0 : 0 ≤ p.1 <;> simp [h0]
  · by_cases h0 : 0 ≤ t <;> simp [h0]

variable [MeasurableSpace Y] [BorelSpace Y] {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (x : Y) → TangentSpace (𝓡 3) x} {q : MonopoleFloer.Field Y → MonopoleFloer.Field Y}
  {γ : ℝ → BlownUp Y} {T : Set (ℝ → Tangent Y)}

include he in
omit [T2Space Y] in
/-- Sums of tangent paths of variations. -/
private theorem isTangentAlong_add (hc : ∀ t, IsConfiguration e (γ t)) {v w : ℝ → Tangent Y}
    (hv : IsTangentAlong e γ v) (hw : IsTangentAlong e γ w) :
    IsTangentAlong e γ fun t => v t + w t :=
  ⟨isSmoothTangentPath_add hv.1 hw.1, fun t => by
    simpa using isTangent_add_smul he (hc t) (hv.2 t) (hw.2 t) 1⟩

include he in
/-- **Asymptotic sums of tangent paths of variations.** -/
private theorem exists_isTangentAlong_eq_sum_add (hγ : IsSmoothTangentPath (coordinates γ))
    (hc : ∀ t, IsConfiguration e (γ t)) (hT : T = univ ∨ T = boundaryVariations)
    {c : ℕ → ℝ → Tangent Y} (hcT : ∀ k, c k ∈ T) (hct : ∀ k, IsTangentAlong e γ (c k)) :
    ∃ W ∈ T, IsTangentAlong e γ W ∧ ∀ n, ∃ R : ℝ → Tangent Y, IsSmoothTangentPath R ∧
      ∀ t, W t = ∑ k ∈ Finset.range n, t ^ k • c k t + t ^ n • R t := by
  have := nonempty_of_isConfiguration (hc 0)
  -- the normal component is kept or dropped
  obtain ⟨s, hs, hs'⟩ : ∃ s : ℝ, (∀ v : ℝ → Tangent Y, (∀ t, ∃ r, (v t).2.1 = s * r) → v ∈ T) ∧
      ∀ v ∈ T, ∀ t, s * (v t).2.1 = (v t).2.1 := by
    obtain rfl | rfl := hT
    · exact ⟨1, fun v _ => mem_univ v, fun v _ t => one_mul _⟩
    · exact ⟨0, fun v h t => (h t).elim fun r hr => hr.trans (zero_mul r),
        fun v h t => by rw [h t, mul_zero]⟩
  obtain ⟨W, hW, h⟩ := exists_isSmoothTangentPath_eq_sum_add fun k => (hct k).1
  have hP {v : ℝ → Tangent Y} (hv : IsSmoothTangentPath v) := isTangentAlong_proj he hγ hc
    (v := fun t => ((v t).1, s * (v t).2.1, (v t).2.2)) ⟨hv.1, contDiff_const.mul hv.2⟩
  refine ⟨_, hs _ fun t => ⟨_, rfl⟩, hP hW, fun n => ?_⟩
  obtain ⟨R, hR, hn⟩ := h n
  refine ⟨_, (hP hR).1, fun t => ?_⟩
  -- the partial sums are tangent
  have hS : IsTangentAlong e γ fun t => ∑ k ∈ Finset.range n, t ^ k • c k t := by
    clear hn
    induction n with
    | zero =>
      simp only [Finset.range_zero, Finset.sum_empty]
      exact ⟨⟨⟨contMDiff_const, contMDiff_const⟩, contDiff_const⟩, fun t =>
        ⟨⟨contMDiff_const, contMDiff_const⟩, by simp⟩⟩
    | succ n ih =>
      simp only [Finset.sum_range_succ]
      exact isTangentAlong_add (he := he) hc ih ((hct n).smul (contDiff_id.pow n))
  have hS' : s * (∑ k ∈ Finset.range n, t ^ k • c k t).2.1 =
      (∑ k ∈ Finset.range n, t ^ k • c k t).2.1 := by
    simp only [Prod.snd_sum, Prod.fst_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Prod.smul_snd, Prod.smul_fst, smul_eq_mul, mul_left_comm, hs' _ (hcT k)]
  have hφ := (hc t).1.2.continuous
  have i1 : Integrable (fun y => ⟪(γ t).spinor y, (∑ k ∈ Finset.range n, t ^ k • c k t).2.2 y⟫)
    (frameVolume e) := integrable_frameVolume he (hφ.inner (hS.2 t).1.2.continuous)
  have i2 : Integrable (fun y => ⟪(γ t).spinor y, (R t).2.2 y⟫) (frameVolume e) :=
    integrable_frameVolume he (hφ.inner (isSmoothField_slice hR.1 t).2.continuous)
  have h1 : ∫ y, ⟪(γ t).spinor y, (W t).2.2 y⟫ ∂frameVolume e =
      t ^ n * ∫ y, ⟪(γ t).spinor y, (R t).2.2 y⟫ ∂frameVolume e := by
    rw [hn]
    simp only [Prod.snd_add, Prod.smul_snd, Pi.add_apply, Pi.smul_apply, inner_add_right,
      real_inner_smul_right]
    rw [integral_add i1 (i2.const_mul _), integral_const_mul, (hS.2 t).2, zero_add]
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · simp only [hn t, Prod.fst_add, Prod.smul_fst]
  · simp only [hn t, Prod.snd_add, Prod.fst_add, Prod.smul_snd, Prod.smul_fst, mul_add, hS']
    rw [smul_eq_mul, smul_eq_mul, mul_left_comm]
  · simp only [h1]
    simp only [hn t, Prod.snd_add, Prod.smul_snd, smul_sub, smul_smul, add_sub_assoc]

omit [CompactSpace Y] [T2Space Y] in
/-- The linearised equation takes variations tangent to the boundary to such variations. -/
theorem linearisedFlow_mem
    (hT : T = univ ∨ (∀ t, (γ t).radius = 0) ∧ T = boundaryVariations) {v : ℝ → Tangent Y}
    (hv : v ∈ T) : linearisedFlow he u q γ v ∈ T := by
  obtain rfl | ⟨h0, rfl⟩ := hT
  · exact mem_univ _
  · intro t
    have h1 (t : ℝ) : (v t).2.1 = 0 := hv t
    simp [linearisedFlow, tangentTimeDeriv, hessian, blownGradient, BlownUp.move, h0, h1]

variable (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
    (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0) (hq : IsTame he u q)

include hu hu0 hq

/-- **Solutions to infinite order.**  Each tangent vector is the value at time zero of a path of
variations that solves the linearised equation to infinite order there. -/
private theorem exists_flat (hγ : IsSmoothTangentPath (coordinates γ))
    (hc : ∀ t, IsConfiguration e (γ t))
    (hf : ∀ t, tangentTimeDeriv (coordinates γ) t = -blownGradient he u q (γ t))
    (hT : T = univ ∨ (∀ t, (γ t).radius = 0) ∧ T = boundaryVariations) {w : Tangent Y}
    (hw : IsTangent e (γ 0) w) (hwT : (fun _ => w) ∈ T) :
    ∃ W ∈ T, IsTangentAlong e γ W ∧ W 0 = w ∧ ∀ n : ℕ, ∃ R : ℝ → Tangent Y,
      IsSmoothTangentPath R ∧ ∀ t, linearisedFlow he u q γ W t = t ^ n • R t := by
  have hT' : T = univ ∨ T = boundaryVariations := hT.imp_right And.right
  -- the coefficients
  let c (k : ℕ) : ℝ → Tangent Y := k.rec (fun t => (w.1, w.2.1, w.2.2 -
      (∫ y, ⟪(γ t).spinor y, w.2.2 y⟫ ∂frameVolume e) • (γ t).spinor))
    fun k v t => (-((k : ℝ) + 1)⁻¹) • linearisedFlow he u q γ v t
  have hct (k : ℕ) : IsTangentAlong e γ (c k) := by
    induction k with
    | zero =>
      exact isTangentAlong_proj he hγ hc (v := fun _ => w)
        ⟨⟨hw.1.1.comp contMDiff_snd, hw.1.2.comp contMDiff_snd⟩, contDiff_const⟩
    | succ k ih => exact (ih.linearisedFlow hu hu0 hq hγ hc hf).smul contDiff_const
  have hcT (k : ℕ) : c k ∈ T := by
    induction k with
    | zero =>
      obtain rfl | rfl := hT'
      · exact mem_univ _
      · exact hwT
    | succ k ih =>
      have h := linearisedFlow_mem (he := he) (u := u) (q := q) hT ih
      obtain rfl | rfl := hT'
      · exact mem_univ _
      · exact fun t => (congrArg (_ * ·) (h t)).trans (mul_zero _)
  obtain ⟨W, hWT, hW, h⟩ := exists_isTangentAlong_eq_sum_add (he := he) hγ hc hT' hcT hct
  have hs (t : ℝ) := (hc t).1
  have hcs (k : ℕ) : IsSmoothTangentPath fun t => t ^ k • c k t :=
    isSmoothTangentPath_smul (hct k).1 (contDiff_id.pow k)
  have hS (n : ℕ) : IsSmoothTangentPath fun t => ∑ k ∈ Finset.range n, t ^ k • c k t := by
    induction n with
    | zero =>
      simp only [Finset.range_zero, Finset.sum_empty]
      exact ⟨⟨contMDiff_const, contMDiff_const⟩, contDiff_const⟩
    | succ n ih =>
      simp only [Finset.sum_range_succ]
      exact isSmoothTangentPath_add ih (hcs n)
  have hd (n : ℕ) (v : ℝ → Tangent Y) (hv : IsSmoothTangentPath v) (t : ℝ) :
      linearisedFlow he u q γ (fun t => t ^ (n + 1) • v t) t =
        t ^ n • (((n : ℝ) + 1) • v t + t • linearisedFlow he u q γ v t) := by
    rw [linearisedFlow_smul γ (χ := fun t => t ^ (n + 1)) (contDiff_id.pow _) hv, deriv_pow_field,
      smul_add, smul_smul, smul_smul, pow_succ]
    push_cast
    simp [mul_comm]
  have key (n : ℕ) (t : ℝ) :
      linearisedFlow he u q γ (fun t => ∑ k ∈ Finset.range (n + 1), t ^ k • c k t) t =
        t ^ n • linearisedFlow he u q γ (c n) t := by
    induction n with
    | zero => simp
    | succ n ih =>
      simp only [Finset.sum_range_succ _ (n + 1)]
      rw [linearisedFlow_add hu hu0 hq hs (hS (n + 1)) (hcs (n + 1)), Pi.add_apply, ih,
        hd n _ (hct (n + 1)).1, ← smul_add, pow_succ, ← smul_smul]
      refine congrArg (t ^ n • ·) ?_
      have h1 : c (n + 1) t = (-((n : ℝ) + 1)⁻¹) • linearisedFlow he u q γ (c n) t := rfl
      rw [h1, smul_smul, mul_neg, mul_inv_cancel₀ (by positivity), neg_one_smul, ← add_assoc,
        add_neg_cancel, zero_add]
  refine ⟨W, hWT, hW, ?_, fun n => ?_⟩
  · obtain ⟨R, -, h1⟩ := h 1
    have h2 : c 0 0 = w := by
      refine Prod.ext rfl (Prod.ext rfl ?_)
      show w.2.2 - (∫ y, ⟪(γ 0).spinor y, w.2.2 y⟫ ∂frameVolume e) • (γ 0).spinor = w.2.2
      rw [hw.2, zero_smul, sub_zero]
    simp [h1, h2]
  · obtain ⟨R, hR, h1⟩ := h (n + 1)
    refine ⟨fun t => linearisedFlow he u q γ (c n) t +
      (((n : ℝ) + 1) • R t + t • linearisedFlow he u q γ R t), isSmoothTangentPath_add
        (isSmoothTangentPath_linearisedFlow hu hu0 hq hγ (hct n).1) (isSmoothTangentPath_add
          (isSmoothTangentPath_smul hR contDiff_const) (isSmoothTangentPath_smul
            (isSmoothTangentPath_linearisedFlow hu hu0 hq hγ hR) contDiff_id)), fun t => ?_⟩
    have h2 : IsSmoothTangentPath fun t => t ^ (n + 1) • R t :=
      isSmoothTangentPath_smul hR (contDiff_id.pow (n + 1))
    rw [funext h1, linearisedFlow_add hu hu0 hq hs (hS (n + 1)) h2, Pi.add_apply, key, hd n _ hR]
    exact (smul_add _ _ _).symm

/-- **Regular trajectories are transverse, linear form.**  Let the linearised equation along a
trajectory be solvable, in the blow-up or for a trajectory on the boundary in the boundary.  Then
each tangent vector at time zero is the sum of the values of a solution on `(-∞, 0]` and of a
solution on `[0, ∞)` that tend to tangents of the gauge orbits of the ends. -/
theorem exists_halfLine_add {a b : CriticalClass he u q} (hγ : IsTrajectory he u q a b γ)
    (hT : T = univ ∨ (∀ t, (γ t).radius = 0) ∧ T = boundaryVariations)
    (hr : IsRegularWithin he u q T γ) {w : Tangent Y} (hw : IsTangent e (γ 0) w)
    (hwT : T = boundaryVariations → w.2.1 = 0) :
    ∃ v ∈ T, ∃ v' ∈ T, IsHalfSolution he u q γ (Iic 0) atBot v ∧
      IsHalfSolution he u q γ (Ici 0) atTop v' ∧ w = v 0 + v' 0 := by
  have hwT' : (fun _ => w) ∈ T := by
    obtain rfl | ⟨-, rfl⟩ := hT
    · exact mem_univ _
    · exact fun _ => hwT rfl
  obtain ⟨W, hWT, hW, hW0, hflat⟩ :=
    exists_flat hu hu0 hq hγ.1 hγ.2.1 hγ.2.2.1 hT hw hwT'
  have hG := hW.linearisedFlow hu hu0 hq hγ.1 hγ.2.1 hγ.2.2.1
  set G := linearisedFlow he u q γ W
  have hG0 : G 0 = 0 := by
    obtain ⟨R, -, h⟩ := hflat 1
    simpa using h 0
  have hTs {v v' : ℝ → Tangent Y} (hv : v ∈ T) (hv' : v' ∈ T) (f g : ℝ → ℝ) :
      (fun t => f t • v t + g t • v' t) ∈ T := by
    obtain rfl | ⟨-, rfl⟩ := hT
    · exact mem_univ _
    · intro t
      simp [hv t, hv' t]
  have hGT : G ∈ T := linearisedFlow_mem hT hWT
  -- the right-hand side is cut off at time zero and after time one
  let θ (t : ℝ) : ℝ := if 0 ≤ t then 1 else 0
  let χ (t : ℝ) : ℝ := Real.smoothTransition (2 - t)
  have hχ : ContDiff ℝ ∞ χ := Real.smoothTransition.contDiff.comp (contDiff_const.sub contDiff_id)
  have hχ1 (t : ℝ) (ht : t ≤ 1) : χ t = 1 := Real.smoothTransition.one_of_one_le (by linarith)
  have hχ2 (t : ℝ) (ht : 2 ≤ t) : χ t = 0 := Real.smoothTransition.zero_of_nonpos (by linarith)
  have hχ' (t : ℝ) (ht : t < 1 ∨ 2 < t) : deriv χ t = 0 := by
    rcases ht with ht | ht
    · refine ((hasDerivAt_const t (1 : ℝ)).congr_of_eventuallyEq ?_).deriv
      filter_upwards [gt_mem_nhds ht] with s hs using hχ1 s hs.le
    · refine ((hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq ?_).deriv
      filter_upwards [lt_mem_nhds ht] with s hs using hχ2 s hs.le
  have hθG : IsTangentAlong e γ fun t => θ t • G t := by
    refine ⟨isSmoothTangentPath_ite hflat, fun t => ?_⟩
    have h := isTangent_add_smul he (hγ.2.1 t) (hG.2 t) (hG.2 t) (θ t - 1)
    rwa [sub_smul, one_smul, add_sub_cancel] at h
  have hg : IsTangentAlong e γ fun t => deriv χ t • W t + (χ t * θ t) • G t := by
    simp only [mul_smul]
    exact isTangentAlong_add (he := he) hγ.2.1 (hW.smul (contDiff_infty_iff_deriv.1 hχ).2)
      (hθG.smul hχ)
  obtain ⟨η, hηT, hη, hηg⟩ := hr _ (hTs hWT hGT _ _) hg ⟨3, fun t ht => by
    rcases le_abs.1 ht with h | h
    · simp [hχ' t (.inr (by linarith)), hχ2 t (by linarith)]
    · simp [hχ' t (.inl (by linarith)), θ, show ¬ 0 ≤ t by linarith]⟩
  have hχW := isSmoothTangentPath_smul hW.1 hχ
  have hη' : IsSmoothTangentPath fun t => (-1 : ℝ) • η t :=
    isSmoothTangentPath_smul hη.1.1 contDiff_const
  refine ⟨η, hηT, fun t => χ t • W t + (-1 : ℝ) • η t, hTs hWT hηT _ _,
    ⟨hη.1, fun t ht => ?_, hη.2.1⟩, ⟨isTangentAlong_add (he := he) hγ.2.1 (hW.smul hχ)
      (hη.1.smul contDiff_const), fun t ht => ?_, ?_⟩, ?_⟩
  · rw [hηg]
    show deriv χ t • W t + (χ t * θ t) • G t = 0
    have ht : t ≤ 0 := ht
    rw [hχ' t (.inl (by linarith)), zero_smul, zero_add]
    rcases ht.lt_or_eq with h | rfl
    · simp [θ, show ¬ 0 ≤ t by linarith]
    · rw [hG0, smul_zero]
  · rw [linearisedFlow_add hu hu0 hq (fun t => (hγ.2.1 t).1) hχW hη', Pi.add_apply,
      linearisedFlow_smul γ hχ hW.1, linearisedFlow_smul γ contDiff_const hη.1.1, hηg]
    simp only [θ, if_pos (show 0 ≤ t from ht), mul_one, deriv_const, zero_smul, zero_add,
      neg_one_smul]
    exact add_neg_cancel _
  · obtain ⟨c, z, hc, hz, h⟩ := hη.2.2
    refine ⟨c, -z, hc, hz.neg, tendsToTangent_congr (v := fun t => -η t) ?_
      ⟨tendsSmoothly_neg_map.2 h.1, h.2.1.neg, tendsSmoothly_neg_map.2 h.2.2⟩⟩
    filter_upwards [eventually_ge_atTop 2] with t ht
    rw [hχ2 t ht, zero_smul, zero_add, neg_one_smul]
  · simp [hχ1 0 zero_le_one, hW0]

end RefinedNotions
