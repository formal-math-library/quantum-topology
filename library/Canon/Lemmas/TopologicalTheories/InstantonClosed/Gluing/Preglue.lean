/-
Two trajectories with a common end, spliced.
-/
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Canon.Lemmas.InstantonFloer.Closed.HessianLinear
import Canon.Lemmas.SeibergWitten.ChernSimonsDirac

/-!
# The spliced path of two trajectories

Two trajectories through a common end are spliced by a cut-off after translations by a length.
The spliced path solves the flow equation outside one interval of time, and there its defect is
exponentially small in the length.

* `FarTopology.InstantonClosed.preglue`: the spliced path.
* `FarTopology.InstantonClosed.exists_norm_preglueDefect_le`: its defect is exponentially small.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Filter InstantonFloer.Closed

noncomputable section

namespace FarTopology.InstantonClosed

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {e : OrientedFrame o}

/-- The cut-off that is one before `-1` and zero after `1`. -/
def spliceCutOff (t : ℝ) : ℝ := Real.smoothTransition ((1 - t) / 2)

/-- The cut-off is smooth. -/
theorem contDiff_spliceCutOff : ContDiff ℝ ∞ spliceCutOff :=
  Real.smoothTransition.contDiff.comp ((contDiff_const.sub contDiff_id).div_const 2)

/-- The cut-off lies between zero and one. -/
theorem spliceCutOff_mem (t : ℝ) : spliceCutOff t ∈ Icc (0 : ℝ) 1 :=
  ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

/-- The cut-off is one before `-1`. -/
theorem spliceCutOff_of_le {t : ℝ} (ht : t ≤ -1) : spliceCutOff t = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

/-- The cut-off vanishes after `1`. -/
theorem spliceCutOff_of_ge {t : ℝ} (ht : 1 ≤ t) : spliceCutOff t = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)

/-- The path `A` translated back by `T` spliced to `A'` translated forward by `T` near their
common end `β`. -/
def preglue {V : Type*} [AddCommGroup V] [Module ℝ V] (β : V) (A A' : ℝ → V) (T t : ℝ) : V :=
  β + (spliceCutOff t • (A (t + T) - β) + (1 - spliceCutOff t) • (A' (t - T) - β))

omit [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] in
/-- Before `-1` the spliced path is the first one. -/
theorem preglue_of_le (β : Form M) (A A' : ℝ → Form M) (T : ℝ) {t : ℝ} (ht : t ≤ -1) :
    preglue β A A' T t = A (t + T) := by
  simp [preglue, spliceCutOff_of_le ht]

omit [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] in
/-- After `1` the spliced path is the second one. -/
theorem preglue_of_ge (β : Form M) (A A' : ℝ → Form M) (T : ℝ) {t : ℝ} (ht : 1 ≤ t) :
    preglue β A A' T t = A' (t - T) := by
  simp [preglue, spliceCutOff_of_ge ht]

omit [IsManifold (𝓡 3) ∞ M] in
/-- The spliced path consists of connections. -/
theorem isConnection_preglue {β : Form M} {A A' : ℝ → Form M} (hβ : IsConnection β)
    (hA : ∀ t, IsConnection (A t)) (hA' : ∀ t, IsConnection (A' t)) (T t : ℝ) :
    IsConnection (preglue β A A' T t) := by
  have hsub : ∀ {B : Form M}, IsConnection B → IsConnection (B - β) := fun hB => by
    simpa [sub_eq_add_neg] using hB.add (hβ.smul (-1))
  exact hβ.add (((hsub (hA _)).smul _).add ((hsub (hA' _)).smul _))

/-- The curvature along a sum is linear up to the bracket of the added form with itself. -/
theorem starCurvature_add_sub {A b : Form M} (hA : IsConnection A) (hb : IsConnection b)
    (a : Fin 3) (x : M) :
    starCurvature e (A + b) a x - starCurvature e A a x =
      e.deriv (a + 1) (b (a + 2)) x - e.deriv (a + 2) (b (a + 1)) x -
        ∑ k, Manifold.structureFunction e.isFrame (a + 1) (a + 2) k x • b k x +
        (⁅A (a + 1) x, b (a + 2) x⁆ + ⁅b (a + 1) x, A (a + 2) x⁆ +
          ⁅b (a + 1) x, b (a + 2) x⁆) := by
  have hd : ∀ c d, e.deriv c (A d + b d) x = e.deriv c (A d) x + e.deriv c (b d) x := fun c d =>
    e.deriv_fun_add c ((hA d).1.mdifferentiableAt (by simp))
      ((hb d).1.mdifferentiableAt (by simp))
  simp only [starCurvature, Pi.add_apply]
  simp only [hd, smul_add, Finset.sum_add_distrib, Ring.lie_def, mul_add, add_mul]
  abel

variable [MeasurableSpace M] [BorelSpace M] (P : PerturbationFamily e) (π : P.Element)

/-- The gradient of a perturbation is Lipschitz for the sup norm, uniformly in the connection. -/
theorem exists_norm_gradient_add_sub_le : ∃ K : ℝ, 0 ≤ K ∧ ∀ (A b : Form M) (R : ℝ),
    IsConnection A → IsConnection b → 0 < R → (∀ a x, ‖b a x‖ ≤ R) → ∀ a x,
      ‖P.gradient π (A + b) a x - P.gradient π A a x‖ ≤ K * R := by
  obtain ⟨K, hK0, hK⟩ := norm_iteratedDeriv_grad_le P 1
  obtain ⟨K', -, hK'⟩ := norm_iteratedDeriv_grad_le P 0
  refine ⟨K * ∑' i, P.weight i * |π.1 i|,
    mul_nonneg hK0 (tsum_nonneg fun i => mul_nonneg (P.weight_pos i).le (abs_nonneg _)),
    fun A b R hA hb hR hbR a x => ?_⟩
  have hsum : ∀ s : ℝ, Summable fun i => π.1 i • P.grad i (A + s • b) a x := fun s => by
    refine .of_norm_bounded (π.2.mul_left K') fun i => ?_
    have h := hK' i A b R hA hb hR hbR s a x
    simp only [iteratedDeriv_zero, pow_zero, mul_one] at h
    rw [norm_smul, Real.norm_eq_abs]
    exact (mul_le_mul_of_nonneg_left h (abs_nonneg _)).trans_eq (by ring)
  have hterm : ∀ i, ‖π.1 i • (P.grad i (A + b) a x - P.grad i A a x)‖ ≤
      K * R * (P.weight i * |π.1 i|) := fun i => by
    have hs := ((P.smooth_along i A b hA hb).2 a x).differentiable (by simp)
    have hm := Convex.norm_image_sub_le_of_norm_deriv_le (s := univ) (C := K * R * P.weight i)
      (f := fun r : ℝ => P.grad i (A + r • b) a x) (fun r _ => hs r) (fun r _ => by
        have h := hK i A b R hA hb hR hbR r a x
        rwa [iteratedDeriv_one, pow_one] at h)
      convex_univ (mem_univ (0 : ℝ)) (mem_univ (1 : ℝ))
    simp only [one_smul, zero_smul, add_zero, sub_zero, norm_one, mul_one] at hm
    rw [norm_smul, Real.norm_eq_abs]
    exact (mul_le_mul_of_nonneg_left hm (abs_nonneg _)).trans_eq (by ring)
  have h1 := hsum 1
  have h0 := hsum 0
  simp only [one_smul] at h1
  simp only [zero_smul, add_zero] at h0
  calc ‖P.gradient π (A + b) a x - P.gradient π A a x‖
      = ‖∑' i, π.1 i • (P.grad i (A + b) a x - P.grad i A a x)‖ := by
        simp only [PerturbationFamily.gradient, smul_sub]
        rw [h1.tsum_sub h0]
    _ ≤ ∑' i, K * R * (P.weight i * |π.1 i|) :=
        tsum_of_norm_bounded (π.2.mul_left _).hasSum hterm
    _ = _ := by rw [tsum_mul_left]; ring

/-- The vector field near a connection differs from its value there by the size of the added form
and of its first derivatives. -/
theorem exists_norm_vectorField_add_sub_le {A : Form M} (hA : IsConnection A) {R₀ : ℝ}
    (hR₀ : 0 ≤ R₀) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (b : Form M) (R : ℝ), IsConnection b → 0 < R → R ≤ R₀ →
      (∀ a x, ‖b a x‖ ≤ R) → (∀ c a x, ‖e.deriv c (b a) x‖ ≤ R) → ∀ a x,
        ‖vectorField P π (A + b) a x - vectorField P π A a x‖ ≤ K * R := by
  have := P.compactSpace
  obtain ⟨K, hK0, hK⟩ := exists_norm_gradient_add_sub_le P π
  obtain ⟨S, hS, hAS⟩ := hA.exists_norm_le
  have hcont : ∀ a b k, Continuous (Manifold.structureFunction e.isFrame a b k) := fun a b k =>
    (Manifold.contMDiff_structureFunction e.isFrame a b k).continuous
  choose C hC using fun a b k => isCompact_univ.exists_bound_of_continuousOn
    (hcont a b k).continuousOn
  let C' := ∑ a, ∑ b, ∑ k, |C a b k|
  have hCk : ∀ a b k x, ‖Manifold.structureFunction e.isFrame a b k x‖ ≤ C' := fun a b k x =>
    (hC a b k x (mem_univ x)).trans ((le_abs_self _).trans (le_trans (le_trans
      (Finset.single_le_sum (f := fun k => |C a b k|) (fun _ _ => abs_nonneg _)
        (Finset.mem_univ k))
      (Finset.single_le_sum (f := fun b => ∑ k, |C a b k|)
        (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ b)))
      (Finset.single_le_sum (f := fun a => ∑ b, ∑ k, |C a b k|)
        (fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _)
        (Finset.mem_univ a))))
  have hlie : ∀ p q : ℍ[ℝ], ‖⁅p, q⁆‖ ≤ 2 * (‖p‖ * ‖q‖) := fun p q => by
    rw [Ring.lie_def]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul, norm_mul]
    linarith [mul_comm ‖p‖ ‖q‖]
  refine ⟨2 + 3 * C' + 2 * S + 2 * S + 2 * R₀ + K, by positivity,
    fun b R hb hR hR1 hbR hdR a x => ?_⟩
  have hgr := hK A b R hA hb hR hbR a x
  have hC0 : 0 ≤ C' := (norm_nonneg _).trans (hCk 0 0 0 x)
  have hs : ‖∑ k, Manifold.structureFunction e.isFrame (a + 1) (a + 2) k x • b k x‖ ≤
      3 * (C' * R) := by
    refine (norm_sum_le_of_le _ (n := fun _ => C' * R) fun k _ => ?_).trans_eq (by simp)
    rw [norm_smul]
    exact mul_le_mul (hCk _ _ k x) (hbR k x) (norm_nonneg _) hC0
  have h1 : ‖⁅A (a + 1) x, b (a + 2) x⁆‖ ≤ 2 * (S * R) :=
    (hlie _ _).trans (by gcongr; exacts [hAS _ x, hbR _ x])
  have h2 : ‖⁅b (a + 1) x, A (a + 2) x⁆‖ ≤ 2 * (R * S) :=
    (hlie _ _).trans (by gcongr; exacts [hbR _ x, hAS _ x])
  have h3 : ‖⁅b (a + 1) x, b (a + 2) x⁆‖ ≤ 2 * (R * R₀) :=
    (hlie _ _).trans (by gcongr; exacts [hbR _ x, (hbR _ x).trans hR1])
  have hcur : ‖starCurvature e (A + b) a x - starCurvature e A a x‖ ≤
      R + R + 3 * (C' * R) + (2 * (S * R) + 2 * (R * S) + 2 * (R * R₀)) := by
    rw [starCurvature_add_sub hA hb]
    exact (norm_add_le _ _).trans (add_le_add ((norm_sub_le _ _).trans
      (add_le_add ((norm_sub_le _ _).trans (add_le_add (hdR _ _ x) (hdR _ _ x))) hs))
      ((norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add h1 h2)) h3)))
  rw [show vectorField P π (A + b) a x - vectorField P π A a x =
      (starCurvature e (A + b) a x - starCurvature e A a x) +
        (P.gradient π (A + b) a x - P.gradient π A a x) by simp [vectorField]; abel]
  exact (norm_add_le _ _).trans ((add_le_add hcur hgr).trans_eq (by ring))

/-- The defect of the spliced path in the flow equation. -/
def preglueDefect (β : Form M) (A A' : ℝ → Form M) (T t : ℝ) : Form M :=
  fun a x => deriv (fun s => preglue β A A' T s a x) t - vectorField P π (preglue β A A' T t) a x

variable {P π} {α β γ : Form M} {A A' : ℝ → Form M}

omit [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M] in
/-- The values of a smooth path at a point are differentiable in time. -/
theorem differentiable_path
    (hA : ∀ a, ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p : ℝ × M => A p.1 a p.2)
    (a : Fin 3) (x : M) : Differentiable ℝ fun s => A s a x :=
  mdifferentiable_iff_differentiable.1
    (((hA a).comp (contMDiff_id.prodMk contMDiff_const)).mdifferentiable (by simp))

/-- Outside the interval of splicing the spliced path solves the flow equation. -/
theorem preglueDefect_eq_zero (hA : IsFlowLine P π α β A) (hA' : IsFlowLine P π β γ A') (T : ℝ)
    {t : ℝ} (ht : 1 < |t|) : preglueDefect P π β A A' T t = 0 := by
  funext a x
  rcases lt_abs.1 ht with h | h
  · have he : (fun s => preglue β A A' T s a x) =ᶠ[𝓝 t] fun s => A' (s - T) a x :=
      (eventually_gt_nhds h).mono fun s hs => by simp only [preglue_of_ge β A A' T hs.le]
    rw [preglueDefect, he.deriv_eq, deriv_comp_sub_const (f := fun s => A' s a x),
      preglue_of_ge β A A' T h.le, hA'.2.2.1 (t - T) a x]
    simp
  · have h' : t < -1 := by linarith
    have he : (fun s => preglue β A A' T s a x) =ᶠ[𝓝 t] fun s => A (s + T) a x :=
      (eventually_lt_nhds h').mono fun s hs => by simp only [preglue_of_le β A A' T hs.le]
    rw [preglueDefect, he.deriv_eq, deriv_comp_add_const (f := fun s => A s a x),
      preglue_of_le β A A' T h'.le, hA.2.2.1 (t + T) a x]
    simp

omit [MeasurableSpace M] [BorelSpace M] in
/-- The form part of an exponentially small pair of a constant shift is small with its first
derivatives. -/
theorem exists_isExpSmall_bounds {S : Set ℝ} {η : Form M} {B : ℝ → Form M}
    (h : IsExpSmall e S fun t => (0, B t - η)) :
    ∃ C δ : ℝ, 0 ≤ C ∧ 0 < δ ∧ ∀ t ∈ S, ∀ a x,
      ‖B t a x - η a x‖ ≤ C * Real.exp (-δ * |t|) ∧
        (∀ c, ‖e.deriv c (B t a - η a) x‖ ≤ C * Real.exp (-δ * |t|)) ∧
          ‖deriv (fun s => B s a x) t‖ ≤ C * Real.exp (-δ * |t|) := by
  obtain ⟨δ, hδ, hb⟩ := h
  choose C hC using hb
  refine ⟨|C 0 []| + ∑ c, |C 0 [c]| + |C 1 []|, δ, by positivity, hδ, fun t ht a x => ?_⟩
  have hle : ∀ {v C' : ℝ}, v ≤ C' * Real.exp (-δ * |t|) →
      |C'| ≤ |C 0 []| + ∑ c, |C 0 [c]| + |C 1 []| →
      v ≤ (|C 0 []| + ∑ c, |C 0 [c]| + |C 1 []|) * Real.exp (-δ * |t|) := fun hv hC' =>
    hv.trans (mul_le_mul_of_nonneg_right ((le_abs_self _).trans hC') (Real.exp_pos _).le)
  have h0 : 0 ≤ ∑ c, |C 0 [c]| := Finset.sum_nonneg fun _ _ => abs_nonneg _
  refine ⟨hle ((hC 0 [] t ht x).2 a) ?_, fun c => hle ((hC 0 [c] t ht x).2 a) ?_,
    hle (C' := C 1 []) ?_ ?_⟩
  · linarith [abs_nonneg (C 1 [])]
  · linarith [abs_nonneg (C 1 []), abs_nonneg (C 0 []),
      Finset.single_le_sum (f := fun c => |C 0 [c]|) (fun _ _ => abs_nonneg _) (Finset.mem_univ c)]
  · have h1 := (hC 1 [] t ht x).2 a
    simp only [OrientedFrame.iteratedDeriv, List.foldr_nil, Function.iterate_one, timeDeriv,
      Pi.sub_apply, deriv_sub_const] at h1
    exact h1
  · linarith [abs_nonneg (C 0 [])]

/-- **The defect is exponentially small on the interval of splicing**, for any two smooth paths
which approach the common critical point exponentially with their first derivatives. -/
theorem exists_norm_preglueDefect_le_of_decay (hβ : β ∈ criticalSet P π)
    (hAc : ∀ t, IsConnection (A t))
    (hAs : ∀ a, ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p : ℝ × M => A p.1 a p.2)
    (hA'c : ∀ t, IsConnection (A' t))
    (hA's : ∀ a, ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p : ℝ × M => A' p.1 a p.2)
    {C₁ δ₁ C₂ δ₂ : ℝ} (hC₁ : 0 ≤ C₁) (hδ₁ : 0 < δ₁) (hC₂ : 0 ≤ C₂) (hδ₂ : 0 < δ₂)
    (h₁ : ∀ t ∈ Ici (0 : ℝ), ∀ a x, ‖A t a x - β a x‖ ≤ C₁ * Real.exp (-δ₁ * |t|) ∧
      (∀ c, ‖e.deriv c (A t a - β a) x‖ ≤ C₁ * Real.exp (-δ₁ * |t|)) ∧
        ‖deriv (fun s => A s a x) t‖ ≤ C₁ * Real.exp (-δ₁ * |t|))
    (h₂ : ∀ t ∈ Iic (0 : ℝ), ∀ a x, ‖A' t a x - β a x‖ ≤ C₂ * Real.exp (-δ₂ * |t|) ∧
      (∀ c, ‖e.deriv c (A' t a - β a) x‖ ≤ C₂ * Real.exp (-δ₂ * |t|)) ∧
        ‖deriv (fun s => A' s a x) t‖ ≤ C₂ * Real.exp (-δ₂ * |t|)) :
    ∃ C δ : ℝ, 0 ≤ C ∧ 0 < δ ∧ ∀ T, 2 ≤ T → ∀ t, |t| ≤ 1 → ∀ a x,
      ‖preglueDefect P π β A A' T t a x‖ ≤ C * Real.exp (-δ * T) := by
  obtain ⟨D, hD⟩ : ∃ D, ∀ t ∈ Icc (-1 : ℝ) 1, ‖deriv spliceCutOff t‖ ≤ D :=
    isCompact_Icc.exists_bound_of_continuousOn
      ((contDiff_spliceCutOff.continuous_deriv (by simp)).continuousOn)
  have hD0 : 0 ≤ D := (norm_nonneg _).trans (hD 0 (by norm_num))
  set δ := min δ₁ δ₂
  have hδ : 0 < δ := lt_min hδ₁ hδ₂
  set E := (C₁ + C₂ + 1) * Real.exp δ with hE
  have hE0 : 0 < E := mul_pos (by linarith) (Real.exp_pos _)
  obtain ⟨K, hK0, hK⟩ := exists_norm_vectorField_add_sub_le P π hβ.1 hE0.le
  refine ⟨(2 * D + 1 + K) * E, δ, by positivity, hδ, fun T hT t ht a x => ?_⟩
  obtain ⟨htl, htr⟩ := abs_le.1 ht
  set R := E * Real.exp (-δ * T) with hR
  have hR0 : 0 < R := mul_pos hE0 (Real.exp_pos _)
  have hRE : R ≤ E := mul_le_of_le_one_right hE0.le (Real.exp_le_one_iff.2 (by nlinarith))
  have hsmall : ∀ {C r δ' : ℝ}, 0 ≤ C → C ≤ C₁ + C₂ + 1 → δ ≤ δ' → T - 1 ≤ |r| →
      C * Real.exp (-δ' * |r|) ≤ R := fun hC0 hC hδ' hr => by
    rw [hR, hE, mul_assoc, ← Real.exp_add]
    exact mul_le_mul hC (Real.exp_le_exp.2 (by nlinarith)) (Real.exp_pos _).le (by linarith)
  have g₁ : ∀ a x, ‖A (t + T) a x - β a x‖ ≤ R ∧
      (∀ c, ‖e.deriv c (A (t + T) a - β a) x‖ ≤ R) ∧
        ‖deriv (fun s => A s a x) (t + T)‖ ≤ R := fun a x => by
    obtain ⟨u, v, w⟩ := h₁ (t + T) (mem_Ici.2 (by linarith)) a x
    have hle := hsmall hC₁ (by linarith) (min_le_left δ₁ δ₂)
      (r := t + T) (by rw [abs_of_nonneg (by linarith)]; linarith)
    exact ⟨u.trans hle, fun c => (v c).trans hle, w.trans hle⟩
  have g₂ : ∀ a x, ‖A' (t - T) a x - β a x‖ ≤ R ∧
      (∀ c, ‖e.deriv c (A' (t - T) a - β a) x‖ ≤ R) ∧
        ‖deriv (fun s => A' s a x) (t - T)‖ ≤ R := fun a x => by
    obtain ⟨u, v, w⟩ := h₂ (t - T) (mem_Iic.2 (by linarith)) a x
    have hle := hsmall hC₂ (by linarith) (min_le_right δ₁ δ₂)
      (r := t - T) (by rw [abs_of_nonpos (by linarith)]; linarith)
    exact ⟨u.trans hle, fun c => (v c).trans hle, w.trans hle⟩
  obtain ⟨hχ0, hχ1⟩ := spliceCutOff_mem t
  have hmix : ∀ {v v' : ℍ[ℝ]}, ‖v‖ ≤ R → ‖v'‖ ≤ R →
      ‖spliceCutOff t • v + (1 - spliceCutOff t) • v'‖ ≤ R := fun hv hv' => by
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hχ0,
      abs_of_nonneg (sub_nonneg.2 hχ1)]
    nlinarith
  set b : Form M :=
    spliceCutOff t • (A (t + T) - β) + (1 - spliceCutOff t) • (A' (t - T) - β) with hb
  have hsub : ∀ {B : Form M}, IsConnection B → IsConnection (B - β) := fun hB => by
    simpa [sub_eq_add_neg] using hB.add (hβ.1.smul (-1))
  have hbc : IsConnection b := ((hsub (hAc _)).smul _).add ((hsub (hA'c _)).smul _)
  have hbR : ∀ a x, ‖b a x‖ ≤ R := fun a x => hmix (g₁ a x).1 (g₂ a x).1
  have hdR : ∀ c a x, ‖e.deriv c (b a) x‖ ≤ R := fun c a x => by
    rw [show b a = (fun y => (spliceCutOff t • (A (t + T) a - β a)) y +
      ((1 - spliceCutOff t) • (A' (t - T) a - β a)) y) from rfl]
    have h₁' : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) (A (t + T) a - β a) x :=
      ((hsub (hAc _)) a).1.mdifferentiableAt (by simp)
    have h₂' : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) (A' (t - T) a - β a) x :=
      ((hsub (hA'c _)) a).1.mdifferentiableAt (by simp)
    rw [e.deriv_fun_add c (h₁'.const_smul (spliceCutOff t)) (h₂'.const_smul (1 - spliceCutOff t)),
      e.deriv_const_smul c _ h₁', e.deriv_const_smul c _ h₂']
    exact hmix ((g₁ a x).2.1 c) ((g₂ a x).2.1 c)
  have hv : ‖vectorField P π (preglue β A A' T t) a x‖ ≤ K * R := by
    simpa [congrFun (congrFun hβ.2 a) x, preglue, hb] using hK b R hbc hR0 hRE hbR hdR a x
  have hderiv : HasDerivAt (fun s => preglue β A A' T s a x)
      (deriv spliceCutOff t • (A (t + T) a x - β a x) +
        spliceCutOff t • deriv (fun s => A s a x) (t + T) +
        (-deriv spliceCutOff t • (A' (t - T) a x - β a x) +
          (1 - spliceCutOff t) • deriv (fun s => A' s a x) (t - T))) t := by
    have hχ := (contDiff_spliceCutOff.differentiable (by simp) t).hasDerivAt
    have hd₁ := ((differentiable_path hAs a x (t + T)).hasDerivAt.comp_add_const t T).sub_const
      (β a x)
    have hd₂ := ((differentiable_path hA's a x (t - T)).hasDerivAt.comp_sub_const t T).sub_const
      (β a x)
    refine (((hχ.smul hd₁).add ((hχ.const_sub 1).smul hd₂)).const_add (β a x)).congr_deriv ?_
    abel
  have hd : ‖deriv (fun s => preglue β A A' T s a x) t‖ ≤ (2 * D + 1) * R := by
    rw [hderiv.deriv, add_add_add_comm]
    refine (norm_add_le _ _).trans ((add_le_add ((norm_add_le _ _).trans (add_le_add ?_ ?_))
      (hmix (g₁ a x).2.2 (g₂ a x).2.2)).trans_eq (by ring : D * R + D * R + R = _))
    · rw [norm_smul]
      exact mul_le_mul (hD t ⟨htl, htr⟩) (g₁ a x).1 (norm_nonneg _) hD0
    · rw [norm_smul, norm_neg]
      exact mul_le_mul (hD t ⟨htl, htr⟩) (g₂ a x).1 (norm_nonneg _) hD0
  exact (norm_sub_le _ _).trans ((add_le_add hd hv).trans_eq (by rw [hR]; ring))

/-- **The defect of the spliced path is exponentially small in the length.** -/
theorem exists_norm_preglueDefect_le (hβ : β ∈ criticalSet P π) (hA : IsFlowLine P π α β A)
    (hA' : IsFlowLine P π β γ A') : ∃ C δ : ℝ, 0 < δ ∧ ∀ T, 2 ≤ T → ∀ t a x,
      ‖preglueDefect P π β A A' T t a x‖ ≤ C * Real.exp (-δ * T) := by
  obtain ⟨C₁, δ₁, hC₁, hδ₁, h₁⟩ := exists_isExpSmall_bounds hA.2.2.2.2
  obtain ⟨C₂, δ₂, hC₂, hδ₂, h₂⟩ := exists_isExpSmall_bounds hA'.2.2.2.1
  obtain ⟨C, δ, hC, hδ, h⟩ := exists_norm_preglueDefect_le_of_decay hβ hA.1 hA.2.1 hA'.1 hA'.2.1
    hC₁ hδ₁ hC₂ hδ₂ h₁ h₂
  refine ⟨C, δ, hδ, fun T hT t a x => ?_⟩
  rcases lt_or_ge 1 |t| with ht | ht
  · rw [preglueDefect_eq_zero hA hA' T ht]
    simpa using (by positivity : 0 ≤ C * Real.exp (-(δ * T)))
  · exact h T hT t ht a x

end FarTopology.InstantonClosed

end
