/-
Signs continued along paths and around null-homotopic loops.
-/
import Canon.Lemmas.Surface.FlatCover.Parity.Glue
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Topology.Algebra.Module.LocallyConvex
import Mathlib.Topology.Connected.LocallyPathConnected

/-!
# Signs along paths

A sign along a parametrised curve is a pullback of local sides when near each parameter it is a
local side at the point, up to a constant. A path has the sign `ε` when every pullback along it
changes by `ε` from end to end. The signs multiply under concatenation, and a loop which contracts
in the union of the domains of the local sides has the sign `1`.

* `Parity.IsPullback`, `Parity.HasSign`: the notions.
* `Parity.exists_path_hasSign`: chains of curves.
* `Parity.HasSign.eq_one_of_homotopy`: loops.
-/

open Set Filter Topology
open scoped unitInterval

namespace Parity

variable {X ι : Type*} [TopologicalSpace X]

/-- Near each parameter of `S` the sign `v` is, off `L`, a constant times a local side at the
point. -/
def IsPullback (L : Set X) (U : ι → Set X) (s : ι → X → ℤˣ) (c : ℝ → X) (S : Set ℝ)
    (v : ℝ → ℤˣ) : Prop :=
  ∀ t ∈ S, ∃ i, c t ∈ U i ∧ ∃ τ : ℤˣ, ∀ᶠ r in 𝓝[S] t, c r ∉ L → v r = τ * s i (c r)

/-- Every pullback along the path changes by the factor `ε` from end to end. -/
def HasSign (L : Set X) (U : ι → Set X) (s : ι → X → ℤˣ) {x y : X} (γ : Path x y) (ε : ℤˣ) :
    Prop :=
  ∀ v, IsPullback L U s γ.extend (Icc 0 1) v → v 1 = ε * v 0

variable {L : Set X} {U : ι → Set X} {s : ι → X → ℤˣ} {c c' : ℝ → X} {S S' : Set ℝ} {v : ℝ → ℤˣ}
  {x y z : X} {ε ε' : ℤˣ} {γ : Path x y} {γ' : Path y z}

omit [TopologicalSpace X] in
/-- A change of the parameter pulls a pullback back. -/
theorem IsPullback.comp (h : IsPullback L U s c S v) {φ : ℝ → ℝ} (hφ : Continuous φ)
    (hm : MapsTo φ S' S) (heq : ∀ t ∈ S', c' t = c (φ t)) :
    IsPullback L U s c' S' (fun t => v (φ t)) := by
  intro t ht
  obtain ⟨i, hi, τ, hτ⟩ := h (φ t) (hm ht)
  refine ⟨i, (heq t ht).symm ▸ hi, τ, ?_⟩
  filter_upwards [(hφ.continuousWithinAt.tendsto_nhdsWithin hm).eventually hτ,
    self_mem_nhdsWithin] with r hr hrS
  rw [heq r hrS]
  exact hr

omit [TopologicalSpace X] in
/-- Along a constant curve off `L` a pullback is constant. -/
theorem IsPullback.eq_of_const (h : IsPullback L U s c S v) (hS : IsPreconnected S)
    (hc : ∀ t ∈ S, c t = x) (hx : x ∉ L) {a b : ℝ} (ha : a ∈ S) (hb : b ∈ S) : v a = v b := by
  refine hS.constant (fun t ht => tendsto_nhds_of_eventually_eq ?_) ha hb
  obtain ⟨i, -, τ, hτ⟩ := h t ht
  filter_upwards [hτ, self_mem_nhdsWithin] with r hr hrS
  rw [hr (hc r hrS ▸ hx), hτ.self_of_nhdsWithin ht (hc t ht ▸ hx), hc r hrS, hc t ht]

/-- The constant path off `L` has the sign `1`. -/
theorem HasSign.refl (hx : x ∉ L) : HasSign L U s (Path.refl x) 1 := fun v hv => by
  rw [one_mul]
  exact hv.eq_of_const isPreconnected_Icc (fun t ht => by simp) hx
    (right_mem_Icc.2 zero_le_one) (left_mem_Icc.2 zero_le_one)

/-- Signs multiply under concatenation. -/
theorem HasSign.trans (h : HasSign L U s γ ε) (h' : HasSign L U s γ' ε') :
    HasSign L U s (γ.trans γ') (ε * ε') := by
  intro v hv
  have e1 := h _ (hv.comp (φ := fun t => t / 2) (c' := γ.extend) (by fun_prop)
    (fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩) fun t ht => by
      rw [Path.extend_trans_of_le_half _ _ (by linarith [ht.2])]
      congr 1
      ring)
  have e2 := h' _ (hv.comp (φ := fun t => (1 + t) / 2) (c' := γ'.extend) (by fun_prop)
    (fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩) fun t ht => by
      rw [Path.extend_trans_of_half_le _ _ (by linarith [ht.1])]
      congr 1
      ring)
  norm_num at e1 e2
  rw [e2, e1]
  exact mul_left_comm _ _ _ |>.trans (mul_assoc _ _ _).symm

/-- A path backwards has the same sign. -/
theorem HasSign.symm (h : HasSign L U s γ ε) : HasSign L U s γ.symm ε := by
  intro v hv
  have e1 := h _ (hv.comp (φ := fun t => 1 - t) (c' := γ.extend) (by fun_prop)
    (fun t ht => ⟨by linarith [ht.2], by linarith [ht.1]⟩) fun t ht => by
      simp only [Path.extend_symm_apply, sub_sub_cancel])
  norm_num at e1
  rw [e1, ← mul_assoc, Int.units_mul_self, one_mul]

/-- A continuous curve on an interval from `0` to `b` as a path. -/
noncomputable def pathOfCurve (k : ℝ → X) {b : ℝ} (hb : 0 ≤ b) (hk : ContinuousOn k (Icc 0 b))
    (h0 : k 0 = x) (h1 : k b = y) : Path x y where
  toFun t := k (b * t)
  continuous_toFun := hk.comp_continuous (by fun_prop) fun t =>
    ⟨mul_nonneg hb t.2.1, mul_le_of_le_one_right hb t.2.2⟩
  source' := by simp [h0]
  target' := by simp [h1]

/-- The points of the path of a curve lie on the curve. -/
theorem range_pathOfCurve_subset {k : ℝ → X} {b : ℝ} (hb : 0 ≤ b)
    (hk : ContinuousOn k (Icc 0 b)) (h0 : k 0 = x) (h1 : k b = y) :
    range (pathOfCurve k hb hk h0 h1) ⊆ k '' Icc 0 b :=
  range_subset_iff.2 fun t =>
    ⟨b * t, ⟨mul_nonneg hb t.2.1, mul_le_of_le_one_right hb t.2.2⟩, rfl⟩

/-- The path of a curve has the sign by which the pullbacks along the curve change. -/
theorem hasSign_pathOfCurve {k : ℝ → X} {b : ℝ} (hb : 0 < b) (hk : ContinuousOn k (Icc 0 b))
    (h0 : k 0 = x) (h1 : k b = y)
    (h : ∀ w : ℝ → ℤˣ, IsPullback L U s k (Icc 0 b) w → w b = ε * w 0) :
    HasSign L U s (pathOfCurve k hb.le hk h0 h1) ε := by
  intro v hv
  have hm : MapsTo (fun r => r / b) (Icc 0 b) (Icc 0 1) := fun r hr =>
    ⟨div_nonneg hr.1 hb.le, (div_le_one hb).2 hr.2⟩
  have := h _ (hv.comp (c' := k) (by fun_prop) hm fun r hr => by
    rw [Path.extend_apply _ (hm hr)]
    exact congrArg k (mul_div_cancel₀ r hb.ne').symm)
  simpa [hb.ne'] using this

/-- **Chains.** A chain of curves is followed by a path which has a sign wherever the curves
have. -/
theorem exists_path_hasSign {n : ℕ} (k : Fin n → ℝ → X) (b : Fin n → ℝ) (vs : Fin (n + 1) → X)
    (hb : ∀ j, 0 < b j) (hk : ∀ j, ContinuousOn (k j) (Icc 0 (b j)))
    (hjoin : ∀ j, k j 0 = vs j.castSucc ∧ k j (b j) = vs j.succ) :
    ∃ γ : Path (vs 0) (vs (Fin.last n)), range γ ⊆ insert (vs 0) (⋃ j, k j '' Icc 0 (b j)) ∧
      ∀ {κ : Type*} (L : Set X) (U : κ → Set X) (s : κ → X → ℤˣ), vs 0 ∉ L →
        (∀ j, ∃ ε, ∀ w, IsPullback L U s (k j) (Icc 0 (b j)) w → w (b j) = ε * w 0) →
          ∃ ε, HasSign L U s γ ε := by
  refine Fin.induction ?_ (fun j hj => ?_) (Fin.last n)
  · exact ⟨Path.refl _, by simp, fun L U s h0 _ => ⟨1, HasSign.refl h0⟩⟩
  · obtain ⟨γ, hγ, hsign⟩ := hj
    refine ⟨γ.trans (pathOfCurve (k j) (hb j).le (hk j) (hjoin j).1 (hjoin j).2), ?_,
      fun L U s h0 h => ?_⟩
    · rw [Path.trans_range]
      exact union_subset hγ ((range_pathOfCurve_subset _ _ _ _).trans
        ((subset_iUnion (fun j => k j '' Icc 0 (b j)) j).trans (subset_insert _ _)))
    · obtain ⟨ε, hε⟩ := hsign L U s h0 h
      obtain ⟨ε', hε'⟩ := h j
      exact ⟨ε * ε', hε.trans (hasSign_pathOfCurve (hb j) (hk j) _ _ hε')⟩

/-- **Loops.** A loop which contracts inside the union of the domains of the local sides, which
agree up to sign on common points, has no sign but `1`. -/
theorem HasSign.eq_one_of_homotopy (hU : ∀ i, IsOpen (U i)) (hdense : Dense Lᶜ)
    (hcompat : ∀ i j, ∀ p ∈ U i ∩ U j, SameSide L (s i) (s j) p) (hx : x ∉ L)
    {γ : Path x x} (H : γ.Homotopy (Path.refl x)) (hcov : ∀ p, ∃ i, H p ∈ U i)
    (h : HasSign L U s γ ε) : ε = 1 := by
  have : ContractibleSpace I := (convex_Icc (0 : ℝ) 1).contractibleSpace ⟨0, by simp⟩
  have : LocallyPathConnectedSpace I := (convex_Icc (0 : ℝ) 1).locallyPathConnectedSpace
  obtain ⟨w, hw⟩ := exists_pullback_side hU hdense hcompat H.toContinuousMap hcov
  -- the four edges of the square
  have edge : ∀ (φ : ℝ → I × I) (c : ℝ → X), Continuous φ → (∀ t ∈ Icc (0 : ℝ) 1, H (φ t) = c t) →
      IsPullback L U s c (Icc 0 1) (fun t => w (φ t)) := by
    intro φ c hφ hc t ht
    obtain ⟨i, hi⟩ := hcov (φ t)
    obtain ⟨τ, hτ⟩ := hw i (φ t) hi
    refine ⟨i, hc t ht ▸ hi, τ, ?_⟩
    filter_upwards [((hφ.tendsto t).mono_left nhdsWithin_le_nhds).eventually hτ,
      self_mem_nhdsWithin] with r hr hrS hrL
    rw [← hc r hrS] at hrL ⊢
    exact hr hrL
  have key : ∀ {φ : ℝ → I × I}, Continuous φ → (∀ t ∈ Icc (0 : ℝ) 1, H (φ t) = x) →
      w (φ 1) = w (φ 0) := fun {φ} hφ hc =>
    (edge φ (fun _ => x) hφ hc).eq_of_const isPreconnected_Icc (fun _ _ => rfl) hx
      (right_mem_Icc.2 zero_le_one) (left_mem_Icc.2 zero_le_one)
  let P : ℝ → I := projIcc 0 1 zero_le_one
  have hP : Continuous P := continuous_projIcc
  have hbot := h _ (edge (fun t => (0, P t)) γ.extend (by fun_prop) fun t ht => by
    rw [H.apply_zero]
    rfl)
  have hright := key (φ := fun t => (P t, 1)) (by fun_prop) fun t _ => H.target _
  have hleft := key (φ := fun t => (P t, 0)) (by fun_prop) fun t _ => H.source _
  have htop := key (φ := fun t => (1, P t)) (by fun_prop) fun t _ => by
    rw [H.apply_one]
    rfl
  have h0 : P 0 = 0 := projIcc_left _
  have h1 : P 1 = 1 := projIcc_right _
  simp only [h0, h1] at hbot hright hleft htop
  rw [← hright, htop, hleft, eq_comm] at hbot
  exact mul_eq_right.1 hbot

end Parity
