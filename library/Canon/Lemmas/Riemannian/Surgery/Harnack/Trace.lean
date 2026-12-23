/-
The trace Harnack inequality from the positivity of the Harnack tensor.
-/
import Canon.Lemmas.Riemannian.Surgery.Harnack.Positivity

/-!
# Hamilton's trace Harnack inequality

A nonnegative Harnack tensor, traced over the planes of space-time through a vector `(1, V)`, is
`(t²/2) (∂R + R / t + 2 ⟨dR, V⟩ + 2 Ric(V, V))` after replacing `V` by `t V`.

* `TensorCalc.IsNonnegOperator.trace_nonneg`: the trace of a nonnegative operator.
* `Riemannian.Coord.trace_harnack`: the inequality in coordinates.
* `Riemannian.Global.trace_harnack`, `Global.deriv_scal_add_div_nonneg`: on a manifold.
-/

open scoped Manifold ContDiff Topology
open Set Function Finset

namespace TensorCalc

variable {κ : Type*} [Fintype κ]

/-- **The trace of a nonnegative operator over the planes through a vector is nonnegative.** -/
theorem IsNonnegOperator.trace_nonneg {T : κ → κ → κ → κ → ℝ} (hT : IsNonnegOperator T)
    {H : κ → κ → ℝ} (hH : IsGram H) (X : κ → ℝ) :
    0 ≤ ∑ a, ∑ a', H a a' * ∑ b, ∑ q, T a b q a' * (X b * X q) := by
  obtain ⟨B, hB⟩ := hH.exists_frame
  rw [hB]
  refine sum_nonneg fun r _ => ?_
  let w : κ → ℝ := B r
  let F : (κ → ℝ) → (κ → ℝ) → (κ → ℝ) → (κ → ℝ) → ℝ := fun u₁ u₂ u₃ u₄ =>
    ∑ b, ∑ c, ∑ p, ∑ q, T b c p q * (u₁ b * u₂ c * (u₃ p * u₄ q))
  have hl : ∀ u₁ u₂ u₃ u₄, F u₂ u₁ u₃ u₄ = -F u₁ u₂ u₃ u₄ := fun u₁ u₂ u₃ u₄ => by
    simp only [F, ← sum_neg_distrib]
    rw [sum_comm]
    exact sum_congr rfl fun b _ => sum_congr rfl fun c _ => sum_congr rfl fun p _ =>
      sum_congr rfl fun q _ => by rw [hT.antisymm c b p q]; ring
  have hr : ∀ u₁ u₂ u₃ u₄, F u₁ u₂ u₄ u₃ = -F u₁ u₂ u₃ u₄ := fun u₁ u₂ u₃ u₄ => by
    simp only [F, ← sum_neg_distrib]
    refine sum_congr rfl fun b _ => sum_congr rfl fun c _ => ?_
    rw [sum_comm]
    exact sum_congr rfl fun p _ => sum_congr rfl fun q _ => by
      rw [hT.antisymm_right b c q p]; ring
  have hq : quadForm T (fun b c => w b * X c - X b * w c) = 4 * F w X X w := by
    have e : quadForm T (fun b c => w b * X c - X b * w c) =
        F w X X w - F w X w X - F X w X w + F X w w X := by
      simp only [quadForm, F, ← sum_sub_distrib, ← sum_add_distrib]
      exact sum_congr rfl fun b _ => sum_congr rfl fun c _ => sum_congr rfl fun p _ =>
        sum_congr rfl fun q _ => by ring
    rw [e, hr w X X w, hl w X X w, hl w X w X, hr w X X w]
    ring
  have h := hT.nonneg (fun b c => w b * X c - X b * w c) fun b c => by ring
  rw [hq] at h
  have hF : F w X X w =
      ∑ a, w a * ∑ a', w a' * ∑ b, ∑ q, T a b q a' * (X b * X q) := by
    simp only [F, mul_sum]
    refine sum_congr rfl fun a _ => ?_
    refine ((sum_congr rfl fun c _ => sum_comm).trans sum_comm).trans ?_
    exact sum_congr rfl fun q _ => sum_congr rfl fun c _ => sum_congr rfl fun p _ => by ring
  linarith

end TensorCalc

open TensorCalc

namespace Riemannian

namespace Coord

variable {n : ℕ} {G : ℝ → Space n → Space n →L[ℝ] Space n →L[ℝ] ℝ} {I : Set ℝ} {V : Set (Space n)}
  {t : ℝ} {y : Space n}

/-- **The trace Harnack inequality of one flow in coordinates**, from a nonnegative Harnack
tensor. -/
theorem FlowData.trace_harnack {α : FlowData n} (p : α.dom) (ht0 : 0 < p.1.1)
    (h : IsNonnegOperator (harnack α.G α.I p.1.1 p.1.2)) (v : Fin n → ℝ) :
    0 ≤ derivWithin (fun s => scal (α.G s) p.1.2) α.I p.1.1 + scal (α.G p.1.1) p.1.2 / p.1.1 +
      2 * ∑ i, v i * pd i (scal (α.G p.1.1)) p.1.2 +
      2 * ∑ i, ∑ j, v i * v j * ric (α.G p.1.1) i j p.1.2 := by
  set C := α.leviCivita
  set t := p.1.1
  set y := p.1.2
  let H : Option (Fin n) → Option (Fin n) → ℝ := fun a b => evalAt p (C.spaceG a b)
  let X : Option (Fin n) → ℝ := fun a => a.elim 1 fun i => t * v i
  have hH : IsGram H := isGram_option
    (isGram_of_posSemidef (G := fun i j => ginv (α.G t) i j y)
      (posDef_gram (α.isFlowOn.isMetricOn t) p.2.2).inv.posSemidef) le_rfl (fun _ _ => rfl)
    (map_zero (evalAt p)) (fun _ => map_zero (evalAt p)) fun _ => map_zero (evalAt p)
  let c : Option (Fin n) → Option (Fin n) → ℝ := fun b q =>
    evalAt p (∑ i, ∑ j, C.G i j * C.harnackTensor α.timeDeriv α.time (some i) b q (some j))
  have htr := h.trace_nonneg hH X
  have e : ∑ a, ∑ a', H a a' * ∑ b, ∑ q, harnack α.G α.I t y a b q a' * (X b * X q) =
      ∑ b, ∑ q, c b q * (X b * X q) := by
    have hS : ∀ a b q a', harnack α.G α.I t y a b q a' =
        evalAt p (C.harnackTensor α.timeDeriv α.time a b q a') := fun a b q a' =>
      (α.evalAt_harnackTensor p a b q a').symm
    have hn : ∀ a, H none a = 0 := fun a => by
      rcases a with _ | a <;> exact map_zero (evalAt p)
    have hn' : ∀ a, H (some a) none = 0 := fun a => map_zero (evalAt p)
    have hg : ∀ i j, H (some i) (some j) = evalAt p (C.G i j) := fun i j => rfl
    have e1 : ∑ a, ∑ a', H a a' * ∑ b, ∑ q, harnack α.G α.I t y a b q a' * (X b * X q) =
        ∑ i, ∑ j, evalAt p (C.G i j) *
          ∑ b, ∑ q, harnack α.G α.I t y (some i) b q (some j) * (X b * X q) := by
      rw [Fintype.sum_option]
      simp only [hn, zero_mul, sum_const_zero, zero_add, Fintype.sum_option (f := fun a' =>
        H (some _) a' * _), hn', hg]
    rw [e1]
    simp only [c, map_sum, map_mul, hS, mul_sum, sum_mul]
    refine ((sum_congr rfl fun i _ => sum_comm).trans sum_comm).trans (sum_congr rfl fun b _ => ?_)
    refine ((sum_congr rfl fun i _ => sum_comm).trans sum_comm).trans (sum_congr rfl fun q _ => ?_)
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
  rw [e] at htr
  have hd : ∀ i, evalAt p (C.d i C.scalar) = pd i (scal (α.G t)) y := fun i =>
    FlowData.evalAt_d (F := fun t => scal (α.G t)) (fun q => FlowData.evalAt_scalar q) i p
  have c0 : c none none = 1 / 2 * t ^ 2 * derivWithin (fun s => scal (α.G s) y) α.I t +
      1 / 2 * t * scal (α.G t) y := by
    have e0 := LeviCivita.sum_G_harnack_time (C := C) (D := α.timeDeriv) (τ := α.time)
      (FlowData.isFlow (α := α)) (FlowData.scal_eq (α := α))
    simp only [c, e0]
    rw [(FlowData.hasDerivWithinAt_evalAt (F := fun t => scal (α.G t))
      (fun q => FlowData.evalAt_scalar q) p).derivWithin (α.family.uniqueDiffWithinAt p.2.1)]
    simp only [map_add, map_mul, map_pow, AlgHom.commutes, Algebra.algebraMap_self,
      RingHom.id_apply, FlowData.evalAt_time]
    rw [show evalAt p C.scalar = scal (α.G t) y from FlowData.evalAt_scalar p]
  have c1 : ∀ i, c none (some i) = 1 / 2 * t * pd i (scal (α.G t)) y ∧
      c (some i) none = 1 / 2 * t * pd i (scal (α.G t)) y := fun i => by
    simp only [c, LeviCivita.sum_G_harnack_mixed, LeviCivita.sum_G_harnack_mixed', map_mul,
      AlgHom.commutes, Algebra.algebraMap_self, RingHom.id_apply, FlowData.evalAt_time, hd]
    exact ⟨rfl, rfl⟩
  have c2 : ∀ i j, c (some i) (some j) = ric (α.G t) i j y := fun i j => by
    simp only [c, LeviCivita.sum_G_harnack_space]
    exact FlowData.evalAt_ric p i j
  have hfin : ∑ b, ∑ q, c b q * (X b * X q) = t ^ 2 / 2 *
      (derivWithin (fun s => scal (α.G s) y) α.I t + scal (α.G t) y / t +
        2 * ∑ i, v i * pd i (scal (α.G t)) y + 2 * ∑ i, ∑ j, v i * v j * ric (α.G t) i j y) := by
    have h1 : ∀ i, c none (some i) * (X none * X (some i)) +
        c (some i) none * (X (some i) * X none) = t ^ 2 * (v i * pd i (scal (α.G t)) y) := fun i => by
      rw [(c1 i).1, (c1 i).2]
      simp only [X, Option.elim_none, Option.elim_some]
      ring
    have h2 : ∀ i j, c (some i) (some j) * (X (some i) * X (some j)) =
        t ^ 2 * (v i * v j * ric (α.G t) i j y) := fun i j => by
      rw [c2]
      simp only [X, Option.elim_some]
      ring
    have h0 : c none none * (X none * X none) = t ^ 2 / 2 *
        (derivWithin (fun s => scal (α.G s) y) α.I t + scal (α.G t) y / t) := by
      rw [c0]
      simp only [X, Option.elim_none]
      field_simp
    calc ∑ b, ∑ q, c b q * (X b * X q) = c none none * (X none * X none) +
          ∑ i, (c none (some i) * (X none * X (some i)) +
            c (some i) none * (X (some i) * X none)) +
          ∑ i, ∑ j, c (some i) (some j) * (X (some i) * X (some j)) := by
            simp only [Fintype.sum_option, sum_add_distrib]
            ring
      _ = _ := by
            simp only [h0, h1, h2, ← mul_sum]
            ring
  rw [hfin] at htr
  exact (mul_nonneg_iff_of_pos_left (by positivity)).1 htr

/-- **The trace Harnack inequality in coordinates**, from a nonnegative Harnack tensor. -/
theorem trace_harnack (hG : IsFlowOn G I V) (hI : I.OrdConnected) (hI' : I.Nontrivial)
    (ht : t ∈ I) (hy : y ∈ V) (ht0 : 0 < t) (h : IsNonnegOperator (harnack G I t y))
    (v : Fin n → ℝ) :
    0 ≤ derivWithin (fun s => scal (G s) y) I t + scal (G t) y / t +
      2 * ∑ i, v i * pd i (scal (G t)) y + 2 * ∑ i, ∑ j, v i * v j * ric (G t) i j y :=
  FlowData.trace_harnack (α := ⟨G, I, V, hI, hI', hG⟩) ⟨(t, y), ht, hy⟩ ht0 h v

end Coord

namespace Global

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M]
  {g : ℝ → Bundle.ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
    (fun x : M => TangentSpace (𝓡 n) x)} {I : Set ℝ} {t : ℝ}

/-- **Hamilton's trace Harnack inequality**, in the preferred chart at a point, from a nonnegative
Harnack tensor: `∂R + R / t + 2 dR(V) + 2 Ric(V, V) ≥ 0`. -/
theorem trace_harnack (hg : IsRicciFlowOn g I) (ht : t ∈ I) (ht0 : 0 < t) {x : M}
    (h : IsNonnegOperator (harnackAdd g I 0 t x)) (v : Fin n → ℝ) :
    0 ≤ derivWithin (fun s => scal (g s) x) I t + scal (g t) x / t +
      2 * ∑ i, v i * Coord.pd i (Coord.scal (chartG (g t) x)) (chartPt x) +
      2 * ∑ i, ∑ j, v i * v j * Coord.ric (chartG (g t) x) i j (chartPt x) := by
  have e : harnackAdd g I 0 t x = Coord.harnack (fun s => chartG (g s) x) I t (chartPt x) := by
    funext b c p q
    simp [harnackAdd, Coord.harnackAdd]
  exact Coord.trace_harnack (hg.isFlowOn_chart (chart_mem_atlas _ x)) hg.ordConnected hg.nontrivial
    ht (chartPt_mem x) ht0 (e ▸ h) v

/-- The case of the vector zero: `∂R + R / t ≥ 0`. -/
theorem deriv_scal_add_div_nonneg (hg : IsRicciFlowOn g I) (ht : t ∈ I) (ht0 : 0 < t) {x : M}
    (h : IsNonnegOperator (harnackAdd g I 0 t x)) :
    0 ≤ derivWithin (fun s => scal (g s) x) I t + scal (g t) x / t := by
  simpa using trace_harnack hg ht ht0 h 0

end Global

end Riemannian
