/-
Boxes between a turned box and the first one.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.PlugSides
import Canon.Lemmas.SeibergWitten.HeegaardPlug.SwapMatrix

/-!
# Turned boxes

A full turn of a handle carries the exchange of two copies of the plug to an exchange in a turned
box. The boxes between the first box and the turned one lead back to the first exchange.

## Main definition

* `SeibergWitten.HeegaardPlug.turnedBox`: the boxes.

## Main results

* `SeibergWitten.HeegaardPlug.AlignedField.IsFullTurn.coreFunction_turnedBox`: **the turn** carries
  a box to the turned one.
* `SeibergWitten.HeegaardPlug.AlignedField.contMDiff_coreFunction_family`: families of functions in
  the handles.
-/

open Manifold Metric Set
open scoped ContDiff Real

noncomputable section

namespace SeibergWitten.HeegaardPlug

/-- **The boxes between** the box `f` and the one that is turned by the angle `q.1`. -/
def turnedBox (f : EuclideanSpace ℝ (Fin 3) → ℝ) (q : ℝ × ℝ) (p : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  (1 - q.2) * f p + q.2 * f !₂[Real.cos q.1 * p 0 + Real.sin q.1 * p 1,
    Real.cos q.1 * p 1 - Real.sin q.1 * p 0, p 2]

section

variable {f : EuclideanSpace ℝ (Fin 3) → ℝ}

/-- A turn about the axis keeps the length. -/
private theorem norm_turn (α : ℝ) (p : EuclideanSpace ℝ (Fin 3)) :
    ‖(!₂[Real.cos α * p 0 + Real.sin α * p 1, Real.cos α * p 1 - Real.sin α * p 0, p 2] :
      EuclideanSpace ℝ (Fin 3))‖ = ‖p‖ := by
  refine (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 ?_
  rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three,
    Fin.sum_univ_three]
  simp only [Matrix.cons_val]
  linear_combination (p 0 ^ 2 + p 1 ^ 2) * Real.cos_sq_add_sin_sq α

theorem turnedBox_eq_self {q : ℝ × ℝ} (hq : q.1 = 0 ∨ q.1 = 2 * π ∨ q.2 = 0) :
    turnedBox f q = f := by
  funext p
  have h1 (h : Real.cos q.1 = 1 ∧ Real.sin q.1 = 0) : turnedBox f q p = f p := by
    have h2 : (!₂[Real.cos q.1 * p 0 + Real.sin q.1 * p 1,
        Real.cos q.1 * p 1 - Real.sin q.1 * p 0, p 2] : EuclideanSpace ℝ (Fin 3)) = p := by
      ext k
      fin_cases k <;> simp [h.1, h.2]
    rw [turnedBox, h2]
    ring
  obtain h | h | h := hq
  · exact h1 (by simp [h])
  · exact h1 (by simp [h])
  · rw [turnedBox, h]
    ring

theorem contDiff_turnedBox (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ fun x : (ℝ × ℝ) × EuclideanSpace ℝ (Fin 3) => turnedBox f x.1 x.2 := by
  have h1 (k : Fin 3) : ContDiff ℝ ∞ fun x : (ℝ × ℝ) × EuclideanSpace ℝ (Fin 3) => x.2 k :=
    (contDiff_euclidean.1 contDiff_snd) k
  have h2 : ContDiff ℝ ∞ fun x : (ℝ × ℝ) × EuclideanSpace ℝ (Fin 3) => x.1.1 :=
    contDiff_fst.comp contDiff_fst
  have h3 : ContDiff ℝ ∞ fun x : (ℝ × ℝ) × EuclideanSpace ℝ (Fin 3) => x.1.2 :=
    contDiff_snd.comp contDiff_fst
  refine ((contDiff_const.sub h3).mul (hf.comp contDiff_snd)).add
    (h3.mul (hf.comp (contDiff_euclidean.2 fun k => ?_)))
  fin_cases k
  · exact ((Real.contDiff_cos.comp h2).mul (h1 0)).add ((Real.contDiff_sin.comp h2).mul (h1 1))
  · exact ((Real.contDiff_cos.comp h2).mul (h1 1)).sub ((Real.contDiff_sin.comp h2).mul (h1 0))
  · exact h1 2

/-- Turned boxes have a common support. -/
theorem FineScale.IsBox.exists_turnedBox_eq_zero {w d : ℝ} {s : FineScale w d} (hf : s.IsBox f) :
    ∃ r < s.right + s.room, ∀ q, ∀ p ∉ ball 0 r, turnedBox f q p = 0 := by
  obtain ⟨r, hr, h1⟩ := exists_lt_subset_ball (isClosed_tsupport f) hf.tsupport_subset
  refine ⟨r, hr, fun q p hp => ?_⟩
  have h2 {p} (hp : p ∉ ball 0 r) : f p = 0 :=
    image_eq_zero_of_notMem_tsupport fun h => hp (h1 h)
  rw [turnedBox, h2 hp, h2, mul_zero, mul_zero, add_zero]
  rwa [mem_ball_zero_iff, norm_turn, ← mem_ball_zero_iff]

theorem FineScale.IsBox.turnedBox {w d : ℝ} {s : FineScale w d} (hf : s.IsBox f) (q : ℝ × ℝ) :
    s.IsBox (turnedBox f q) where
  contDiff := (contDiff_turnedBox hf.contDiff).comp (contDiff_const.prodMk contDiff_id)
  tsupport_subset := by
    obtain ⟨r, hr, h1⟩ := hf.exists_turnedBox_eq_zero
    refine (closure_minimal (t := closedBall 0 r) (fun p hp => ?_) isClosed_closedBall).trans
      (closedBall_subset_ball hr)
    by_contra h2
    exact hp (h1 q p fun h3 => h2 (ball_subset_closedBall h3))
  eq_one {p} hp := by
    rw [HeegaardPlug.turnedBox, hf.eq_one hp, hf.eq_one, mul_one, mul_one, sub_add_cancel]
    rwa [mem_ball_zero_iff, norm_turn, ← mem_ball_zero_iff]

end

/-- Boxes in two handles that are exchanged. -/
theorem update_box_eq {ι α : Type*} [DecidableEq ι] {i h k l : ι} (hkl : swapMatrix i h k l ≠ 0)
    (f b : α) : Function.update (fun _ => f) h b l = Function.update (fun _ => f) i b k := by
  have h1 : k = i ↔ l = h := by
    unfold swapMatrix at hkl
    split_ifs at hkl <;> aesop
  simp only [Function.update_apply, h1]

namespace AlignedField

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [TopologicalSpace S] [ChartedSpace ℂ S] {g : ℕ} {w d : ℝ}
  {o : Manifold.Orientation (𝓡 3) M} {ι : S → M} {a b : Fin g → Circle → S}
  {c : OpenPartialHomeomorph S ℂ} {T L : ℝ} {thin : Set (S × ℝ)} {F : PlugField o ι a b c thin T L}
  {A : Set M} {H : Handle w d} {P : Fin g ⊕ Fin g → ℂ → S} {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ}
  {ε δ μ B : ℝ} (N : AlignedField F A H P ν ε δ μ B)

/-- **Families of functions in the handles** are smooth, if they have a common support. -/
theorem contMDiff_coreFunction_family [T2Space M] {W : Type*} [NormedAddCommGroup W]
    [NormedSpace ℝ W] {f : W → Fin g ⊕ Fin g → EuclideanSpace ℝ (Fin 3) → ℝ}
    (hf : ∀ j, ContDiff ℝ ∞ fun x : W × EuclideanSpace ℝ (Fin 3) => f x.1 j x.2) {r : ℝ}
    (hr : r < B) (h0 : ∀ v j, ∀ p ∉ ball 0 r, f v j p = 0) :
    ContMDiff (𝓘(ℝ, W).prod (𝓡 3)) 𝓘(ℝ) ∞ fun x : W × M => N.coreFunction (f x.1) x.2 := by
  rintro ⟨v, x⟩
  have hs (j) : closedBall 0 r ⊆ (N.handle j).source :=
    (N.isScaled j).source_eq ▸ closedBall_subset_ball hr
  by_cases hx : ∃ j, x ∈ (N.handle j).target
  · obtain ⟨j, hx⟩ := hx
    have h1 : ContMDiffAt (𝓘(ℝ, W).prod (𝓡 3)) 𝓘(ℝ, W × EuclideanSpace ℝ (Fin 3)) ∞
        (fun q : W × M => (q.1, (N.handle j).symm q.2)) (v, x) :=
      contMDiffAt_fst.prodMk_space (((N.isScaled j).isSmoothChart.contMDiffOn_symm.contMDiffAt
        ((N.handle j).open_target.mem_nhds hx)).comp (v, x) contMDiffAt_snd)
    refine ((hf j).contMDiff.contMDiffAt.comp (v, x) h1).congr_of_eventuallyEq ?_
    filter_upwards [continuousAt_snd.eventually ((N.handle j).open_target.mem_nhds hx)] with q hq
    conv_lhs => rw [← (N.handle j).right_inv hq]
    exact N.coreFunction_handle ((N.isScaled j).source_eq ▸ (N.handle j).map_target hq)
  · push Not at hx
    have h1 : IsClosed (⋃ j, N.handle j '' closedBall 0 r) := isClosed_iUnion_of_finite fun j =>
      ((isCompact_closedBall 0 r).image_of_continuousOn
        ((N.handle j).continuousOn.mono (hs j))).isClosed
    have h2 : x ∉ ⋃ j, N.handle j '' closedBall 0 r := fun h => by
      obtain ⟨j, p, hp, rfl⟩ := mem_iUnion.1 h
      exact hx j ((N.handle j).map_source (hs j hp))
    refine (contMDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [continuousAt_snd.eventually (h1.isOpen_compl.mem_nhds h2)] with q hq
    by_cases hq' : ∃ j, q.2 ∈ (N.handle j).target
    · obtain ⟨j, hq'⟩ := hq'
      have h3 : (N.handle j).symm q.2 ∈ ball 0 B :=
        (N.isScaled j).source_eq ▸ (N.handle j).map_target hq'
      have h4 := N.coreFunction_handle (f := f q.1) (j := j) h3
      rw [(N.handle j).right_inv hq'] at h4
      refine h4.trans (h0 _ _ _ fun h5 => hq (mem_iUnion.2 ⟨j, _, ball_subset_closedBall h5, ?_⟩))
      exact (N.handle j).right_inv hq'
    · push Not at hq'
      exact N.coreFunction_eq_zero hq'

variable {N}

/-- **A turn of a handle carries the box** `f` to the turned box. -/
theorem IsFullTurn.coreFunction_turnedBox {j : Fin g ⊕ Fin g} {Φ Θ : ℝ → M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M}
    (h : N.IsFullTurn j Φ Θ) {f : EuclideanSpace ℝ (Fin 3) → ℝ} (hB : H.radius 0 ≤ B)
    (hf : ∀ p ∉ ball 0 (H.radius 0), f p = 0) (t : ℝ) (x : M) :
    N.coreFunction (Function.update (fun _ => f) j
      (turnedBox f (2 * π * Real.smoothTransition (1 - t), 1))) (Φ t x) =
        N.coreFunction (fun _ => f) x := by
  obtain ⟨α, hα⟩ : ∃ α, α = 2 * π * Real.smoothTransition (1 - t) := ⟨_, rfl⟩
  let R (p : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
    !₂[Real.cos α * p 0 - Real.sin α * p 1, Real.sin α * p 0 + Real.cos α * p 1, p 2]
  let R' (p : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
    !₂[Real.cos α * p 0 + Real.sin α * p 1, Real.cos α * p 1 - Real.sin α * p 0, p 2]
  have hR (p) : R' (R p) = p ∧ R (R' p) = p := by
    have h0 := Real.cos_sq_add_sin_sq α
    constructor <;> ext k <;> fin_cases k <;> simp [R, R'] <;>
      first | linear_combination p 0 * h0 | linear_combination p 1 * h0
  have hR' (p) : R p ∈ ball 0 (H.radius 0) ↔ p ∈ ball 0 (H.radius 0) := by
    rw [mem_ball_zero_iff, mem_ball_zero_iff, ← norm_turn α]
    exact iff_of_eq (congrArg (‖·‖ < _) (hR p).1)
  have h1 {p} (hp : p ∈ ball 0 (H.radius 0)) : Φ t (N.handle j p) = N.handle j (R p) := by
    have h2 := h.turn_handle t p hp
    dsimp only at h2
    rwa [← hα] at h2
  have h0 (p) : turnedBox f (α, 1) p = f (R' p) := by
    rw [turnedBox, sub_self, zero_mul, zero_add, one_mul]
  rw [← hα]
  have hs : ball 0 B ⊆ (N.handle j).source := (N.isScaled j).source_eq.ge
  have h2 {y} (hy : y ∈ (N.handle j).target) : ∃ p ∈ ball 0 B, N.handle j p = y :=
    ⟨_, (N.isScaled j).source_eq ▸ (N.handle j).map_target hy, (N.handle j).right_inv hy⟩
  by_cases hx : x ∈ (N.handle j).target
  · obtain ⟨p, hp, rfl⟩ := h2 hx
    rw [N.coreFunction_handle hp]
    by_cases hpr : p ∈ ball 0 (H.radius 0)
    · rw [h1 hpr, N.coreFunction_handle (ball_subset_ball hB ((hR' p).2 hpr)), Function.update_self,
        h0, (hR p).1]
    · rw [hf p hpr]
      have h3 : Φ t (N.handle j p) ∈ (N.handle j).target := by
        by_contra h4
        rw [(Φ t).injective ((h.eq_self _ h4).1 t)] at h4
        exact h4 hx
      obtain ⟨p', hp', h4⟩ := h2 h3
      rw [← h4, N.coreFunction_handle hp', Function.update_self, h0]
      refine hf _ fun h5 => hpr ?_
      rw [← (hR p').2, ← h1 h5] at h4
      have h6 := (N.handle j).injOn (hs (ball_subset_ball hB h5)) (hs hp) ((Φ t).injective h4)
      exact h6 ▸ h5
  · rw [(h.eq_self x hx).1 t]
    by_cases hx' : ∃ i, x ∈ (N.handle i).target
    · obtain ⟨i, hi⟩ := hx'
      have hij : i ≠ j := by
        rintro rfl
        exact hx hi
      have h3 : (N.handle i).symm x ∈ ball 0 B :=
        (N.isScaled i).source_eq ▸ (N.handle i).map_target hi
      rw [← (N.handle i).right_inv hi, N.coreFunction_handle h3, N.coreFunction_handle h3,
        Function.update_of_ne hij]
    · push Not at hx'
      rw [N.coreFunction_eq_zero hx', N.coreFunction_eq_zero hx']

end AlignedField

end SeibergWitten.HeegaardPlug
