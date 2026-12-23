/-
The entry of normal maps along a path on which the only monopole with a label moves continuously.
-/
import Canon.Lemmas.MonopoleFloer.Levels.MovingLimits
import Canon.Lemmas.MonopoleFloer.Levels.ReferenceNear
import Canon.Lemmas.MonopoleFloer.Lines.FineNets
import Canon.Lemmas.MonopoleFloer.Lines.SignedGenerators
import Canon.Lemmas.MonopoleFloer.Lines.StepEntries

/-!
# The entry of a resting leg

Let the data move along a path, such that their stationary pairs form clusters, and let the only
monopole with a given label move continuously.  Normal maps between late data at the ends of the
path have an entry between the generators near this monopole.  It is a product of two signs, one for
each end: that of an operator which leads from a reference to the monopole.

## Main result

* `FurtherProofs.MonopoleKnot.DataPath.HasClusters.exists_hasEntry`
-/

open Filter Manifold MeasureTheory MonopoleFloer Set UniformSpace
open scoped ContDiff Manifold Topology

noncomputable section

set_option maxSynthPendingDepth 3

namespace FurtherProofs.MonopoleKnot

open InstantonKnot

open SliceDatum

/-- Invertible operators lead from a complex linear limit to the limit `x`. -/
private theorem SliceDatum.IsPathLine.exists_isInvertible {D : SliceDatum} {x : D.Limit}
    {ρ : D.LimitSigns} {τ : D.PathSigns} (h : IsPathLine x.term ρ τ) :
    ∃ (y : D.ComplexTerm) (p q : ℕ) (S : SquarePaths (Completion (SmoothSection D.pairs)) ×
      (Fin p → ℝ) →L[ℝ] SquarePaths (Completion (SmoothSection D.pairs)) × (Fin q → ℝ)),
      corner S ∈ greenOperators (-1) (D.green x.term) (y.1 - x.term) 0 ∧ S.IsInvertible ∧
        τ (.inr y) x S * τ (.inr y) x S = 1 := by
  obtain ⟨y⟩ := (inferInstance : Nonempty D.ComplexTerm)
  have h0 := h.isGreenLine
  obtain ⟨p, q, S, hS, iS⟩ := (h0.isGreen.isOperatorClass (σ := -1) (by norm_num)
    (h0.isInvertible (.inr y)) (h0.isInvertible x)).exists_isInvertible
  have h1 := (h0.isSignedLine.orients (.inr y) x).mul_self (subset_hull _ hS) iS
  rw [sub_self] at hS
  exact ⟨y, p, q, S, hS, iS, h1⟩

private theorem mul_signs {A T K k μ : ℤ} (hK : K * K = 1) (h : A * T = k) :
    μ * (T * K) * (K * A) = k * μ := by
  rw [← h]
  linear_combination μ * A * T * hK

private theorem mul_self_signs {A B C : ℤ} (hA : A * A = 1) (hB : B * B = 1) (hC : C * C = 1) :
    A * B * C * (A * B * C) = 1 := by
  linear_combination (B * C) ^ 2 * hA + C ^ 2 * hB + hC

namespace DataPath

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y] [ConnectedSpace Y] {P : DataPath Y}
  {Λ : Type*} {A : Λ → ℝ} {lab : GradedLabel A → Set (MonopoleFloer.Field Y)} {a : ℝ}

private theorem tendsto_transfer_sub [MeasurableSpace Y] [BorelSpace Y]
    {z : ℝ → MonopoleFloer.Field Y} (hz : ∀ p ∈ Icc (0 : ℝ) 1, IsSmoothField (z p))
    (t : unitInterval) (hzt : ∀ k, Tendsto (fun p => fieldNorm (P.datum 0).frame k (z p - z t))
      (𝓝[Icc 0 1] t) (𝓝 0)) (k : ℕ) :
    Tendsto (fun v : unitInterval => fieldNorm (P.frame t) k (P.transfer v t (z v) - z t)) (𝓝 t)
      (𝓝 0) := by
  obtain rfl := BorelSpace.measurable_eq (α := Y)
  let : MeasurableSpace Y := borel Y
  have : BorelSpace Y := ⟨rfl⟩
  have h0 (k : ℕ) : Tendsto (fun p : unitInterval => fieldNorm (P.frame 0) k (z p - z t)) (𝓝 t)
      (𝓝 0) := (tendsto_nhdsWithin_iff_subtype t.2 _ _).1 (hzt k)
  have h1 := P.tendsto_fieldNorm_transfer (P.isLocalFrameOn t) (t := fun _ => (t : ℝ))
    continuous_subtype_val.continuousAt tendsto_const_nhds (fun p : unitInterval => hz p p.2)
    (hz t t.2) (tendsto_fieldNorm_of_frame (P.isLocalFrameOn 0) (P.isLocalFrameOn t)
      (fun p : unitInterval => hz p p.2) (hz t t.2) h0) k
  rwa [P.transfer_self] at h1

section Leg

variable [MeasurableSpace Y] [BorelSpace Y] {κ' γ η E i : ℝ} {b' : ℝ → ℝ}
  (h : P.HasClusters (Icc 0 1) lab a κ' b' γ η E i) {l : Λ} (hl : A l ≤ a)
  {z : ℝ → MonopoleFloer.Field Y} (hz : ∀ p ∈ Icc (0 : ℝ) 1, (P.datum p).IsNondegenerate (z p) ∧
    (∃ m, z p ∈ lab m ∧ m.label = l) ∧ ∀ y, IsStationary (P.isLocalFrameOn p) (P.datum p).field
      (P.datum p).perturbation y → ∀ m, y ∈ lab m → m.label = l → ∃ g ∈ gaugeGroup Y,
        gaugeField (P.isLocalFrameOn p) (P.datum p).field g (z p) = y)
  (hzt : ∀ t ∈ Icc (0 : ℝ) 1, ∀ k,
    Tendsto (fun p => fieldNorm (P.datum 0).frame k (z p - z t)) (𝓝[Icc 0 1] t) (𝓝 0))
  {x s : ∀ v : unitInterval, (P.datum v).Limit}
  (hx : ∀ v : unitInterval, (P.datum v).IsLimitAt (P.form v) (z v) (x v))
  (hs : P.IsMovingLimit (fun v : unitInterval => (v : ℝ)) s)
  {u : ∀ v : unitInterval, (P.datum v).LimitSigns → ℤ}
  (hu : P.IsReferenceSign (fun v : unitInterval => (v : ℝ)) s u) {m n : ℕ}
  {T : ∀ v : unitInterval, SquarePaths (Completion (SmoothSection (P.datum v).pairs)) ×
    (Fin m → ℝ) →L[ℝ] SquarePaths (Completion (SmoothSection (P.datum v).pairs)) × (Fin n → ℝ)}
  (hT : P.IsMovingOperator (fun v : unitInterval => (v : ℝ)) s x T)
  {ρ : ∀ v : unitInterval, (P.datum v).LimitSigns}
  {κ : ∀ v : unitInterval, (P.datum v).LimitPath → ℤ}
  {τ : ∀ v : unitInterval, (P.datum v).PathSigns}
  (hρ : ∀ v : unitInterval, (P.datum v).IsLimitLine (ρ v))
  (hκ : ∀ v : unitInterval, IsPathSign (ρ v) (κ v))
  (hτ : ∀ v : unitInterval, IsPathLine (s v).term (ρ v) (τ v))
include h hl hz hzt hx hs hu hT hρ hκ hτ

/-- The signs of late generators at near times. -/
private theorem exists_hasNearSigns_leg (t : unitInterval) :
    ∃ (y : (P.datum t).ComplexTerm) (p q : ℕ)
      (S : SquarePaths (Completion (SmoothSection (P.datum t).pairs)) × (Fin p → ℝ) →L[ℝ]
        SquarePaths (Completion (SmoothSection (P.datum t).pairs)) × (Fin q → ℝ)) (k : ℤˣ),
      corner S ∈ greenOperators (-1) ((P.datum t).green (x t).term) (y.1 - (x t).term) 0 ∧
      S.IsInvertible ∧ ∀ δ > 0, ∀ᶠ v : unitInterval in 𝓝 t, ∃ r > 0, HasNearSigns (z t) y.1 S δ k l
        fun (X : (P.datum v).LabelledDatum lab a) g μ => X.HasSign (ρ v) (κ v) r (P.form v) g
          (μ * (τ v (s v) (x v) (T v) * u v (ρ v) * κ v (.const (x v)))) := by
  choose ς hς using fun v : unitInterval => (hρ v).exists_isPathLine (x v).isInvertible_line
  obtain ⟨y, p, q, S, hS, iS, h1⟩ := (hς t).exists_isInvertible
  have h2 (v : unitInterval) : τ v (s v) (x v) (T v) * τ v (s v) (x v) (T v) = 1 :=
    ((hτ v).isGreenLine.isSignedLine.orients _ _).mul_self (by
      rw [sub_self]
      exact hT.corner_mem v) (hT.isInvertible v)
  let k : ℤ := ς t (.inr y) (x t) S * (τ t (s t) (x t) (T t) * u t (ρ t))
  have hk : k * k = 1 := by
    simp only [k]
    linear_combination (τ t (s t) (x t) (T t) * u t (ρ t)) ^ 2 * h1 + (u t (ρ t)) ^ 2 * h2 t +
      hu.mul_self (hρ t)
  have hsm (p : ℝ) (hp : p ∈ Icc (0 : ℝ) 1) : IsSmoothField (z p) := (hz p hp).1.1.smooth
  refine ⟨y, p, q, S, ⟨k, k, hk, hk⟩, hS, iS, fun δ hδ => ?_⟩
  have h3 := hu.eventually_exists_mul_eq (isMovingLimit_of_tendsto hzt hx) hs hT t y hS iS
    (half_pos hδ)
  have h4 := (tendsto_transfer_sub hsm t (hzt t t.2) 7).eventually_lt_const hδ
  refine (h3.and h4).mono fun v h5 => ?_
  obtain ⟨⟨b, S', h5, h6, h7, h8, h9⟩, h10⟩ := h5
  have h11 := h9 (hρ v) (hρ t) (hτ v) (hς v) (hτ t) (hς t)
  obtain ⟨h12, h13, h14⟩ := hz v v.2
  obtain ⟨r, hr, h15⟩ := exists_hasNearSigns (h.isClusterLabelling v.2) hl h12 h13 h14 (hx v)
    (hρ v) (hκ v) (hς v) h6 h7 (hsm t t.2) (y := y.1) (S := S) h10 (h5.trans (half_le_self hδ.le))
    (h8.trans_lt (half_lt_self hδ))
  refine ⟨r, hr, fun {w} hw => (h15 hw.1).mono fun j h15 X g μ hX hg hμ => ?_⟩
  obtain ⟨B, hB, hBx, hBe⟩ := h15 X g _ hX ((hg g).2 rfl) hμ
  exact ⟨B, hB, hBx, Eq.subst (motive := HasNearSign y.1 S δ X.isRegular X.orientation B)
    (mul_signs ((hκ v).mul_self _) h11) hBe⟩

/-- The same for times in the line. -/
private theorem exists_hasNearSigns_real {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    ∃ (x' : MonopoleFloer.Field Y) (hx' : (P.datum t).IsNondegenerate x')
      (y : (P.datum t).ComplexTerm) (p q : ℕ)
      (S : SquarePaths (Completion (SmoothSection (P.datum t).pairs)) × (Fin p → ℝ) →L[ℝ]
        SquarePaths (Completion (SmoothSection (P.datum t).pairs)) × (Fin q → ℝ)) (k : ℤˣ),
      corner S ∈ greenOperators (-1) ((P.datum t).green ((P.datum t).limitTerm hx'.1.smooth))
        (y.1 - (P.datum t).limitTerm hx'.1.smooth) 0 ∧ S.IsInvertible ∧
      ∀ δ > 0, ∀ᶠ v in 𝓝[Icc 0 1] t, ∃ r > 0, HasNearSigns x' y.1 S δ k l
        fun (X : (P.datum v).LabelledDatum lab a) g μ => ∃ hv : v ∈ Icc 0 1, X.HasSign (ρ ⟨v, hv⟩)
          (κ ⟨v, hv⟩) r (P.form v) g (μ * (τ ⟨v, hv⟩ (s ⟨v, hv⟩) (x ⟨v, hv⟩) (T ⟨v, hv⟩) *
            u ⟨v, hv⟩ (ρ ⟨v, hv⟩) * κ ⟨v, hv⟩ (.const (x ⟨v, hv⟩)))) := by
  obtain ⟨y, p, q, S, k, hS, iS, h1⟩ := exists_hasNearSigns_leg h hl hz hzt hx hs hu hT hρ hκ hτ
    ⟨t, ht⟩
  have h2 : (x ⟨t, ht⟩).term = (P.datum t).limitTerm (hz t ht).1.1.smooth := by
    obtain ⟨_, _, T, hT, h2⟩ := hx ⟨t, ht⟩
    exact (congrArg Limit.term h2).trans (congrArg Prod.snd hT)
  rw [h2] at hS
  refine ⟨z t, (hz t ht).1, y, p, q, S, k, hS, iS, fun δ hδ => ?_⟩
  rw [nhdsWithin_eq_map_subtype_coe ht, eventually_map]
  exact (h1 δ hδ).mono fun v ⟨r, hr, h3⟩ => ⟨r, hr, fun {w} hw => (h3 hw).mono
    fun j h4 X g μ hX hg ⟨_, hμ⟩ => h4 X g μ hX hg hμ⟩

/-- The entries between late data at two times, for each net. -/
private theorem exists_hasEntryOn_leg {t t' : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    (ht' : t' ∈ Icc (0 : ℝ) 1) : ∃ r > 0, ∀ N : P.Net (Icc 0 1),
      HasEntryOn N i l (fun (X : (P.datum t).LabelledDatum lab a) g μ =>
        X.HasSign (ρ ⟨t, ht⟩) (κ ⟨t, ht⟩) r (P.form t) g (μ * (τ ⟨t, ht⟩ (s ⟨t, ht⟩) (x ⟨t, ht⟩)
          (T ⟨t, ht⟩) * u ⟨t, ht⟩ (ρ ⟨t, ht⟩) * κ ⟨t, ht⟩ (.const (x ⟨t, ht⟩)))))
        fun (X : (P.datum t').LabelledDatum lab a) g μ =>
          X.HasSign (ρ ⟨t', ht'⟩) (κ ⟨t', ht'⟩) r (P.form t') g (μ * (τ ⟨t', ht'⟩ (s ⟨t', ht'⟩)
            (x ⟨t', ht'⟩) (T ⟨t', ht'⟩) * u ⟨t', ht'⟩ (ρ ⟨t', ht'⟩) *
              κ ⟨t', ht'⟩ (.const (x ⟨t', ht'⟩)))) := by
  have h1 := h.exists_pos_forall_hasEntryOn (l := l)
    (σ := fun r v (X : (P.datum v).LabelledDatum lab a) g μ => ∃ hv : v ∈ Icc 0 1,
      X.HasSign (ρ ⟨v, hv⟩) (κ ⟨v, hv⟩) r (P.form v) g (μ * (τ ⟨v, hv⟩ (s ⟨v, hv⟩) (x ⟨v, hv⟩)
        (T ⟨v, hv⟩) * u ⟨v, hv⟩ (ρ ⟨v, hv⟩) * κ ⟨v, hv⟩ (.const (x ⟨v, hv⟩)))))
    isPreconnected_Icc (h.exists_isFine isCompact_Icc (convex_Icc 0 1)) hl
    (fun hr _ _ _ _ ⟨hv, x, s, e, h1, h2, h3, h4, h5⟩ =>
      ⟨hv, x, s, e, h1, h2, h3, h4, h5.mono hr⟩) (fun v hv r hr => ?_)
    (fun t ht => exists_hasNearSigns_real h hl hz hzt hx hs hu hT hρ hκ hτ ht) ht ht'
  · obtain ⟨r, hr, h1⟩ := h1
    exact ⟨r, hr, fun N => (h1 N).imp (fun h => ⟨ht, h⟩) fun h => ⟨ht', h⟩⟩
  · obtain ⟨h2, ⟨m, hm, rfl⟩, h3⟩ := hz v hv
    have h4 : τ ⟨v, hv⟩ (s ⟨v, hv⟩) (x ⟨v, hv⟩) (T ⟨v, hv⟩) *
        τ ⟨v, hv⟩ (s ⟨v, hv⟩) (x ⟨v, hv⟩) (T ⟨v, hv⟩) = 1 :=
      ((hτ ⟨v, hv⟩).isGreenLine.isSignedLine.orients _ _).mul_self (by
        rw [sub_self]
        exact hT.corner_mem ⟨v, hv⟩) (hT.isInvertible ⟨v, hv⟩)
    have h5 := mul_self_signs h4 (hu.mul_self (hρ ⟨v, hv⟩))
      ((hκ ⟨v, hv⟩).mul_self (.const (x ⟨v, hv⟩)))
    obtain ⟨q, hq, h6⟩ := h.exists_labelledDatum hv
    refine ⟨q, hq, ?_⟩
    filter_upwards [h6, (h.isClusterLabelling hv).eventually_exists_hasSign (t := 0)
      ⟨le_rfl, zero_le_one⟩ hq.1 h2 hm hl (fun {y l} hy hyl hlm => by
        obtain ⟨g, hg, rfl⟩ := h3 y hy l hyl hlm
        exact ⟨_, inv_mem_gaugeGroup hg, gaugeField_inv_gaugeField (P.datum v).field_ne_zero hg _⟩)
      (hρ ⟨v, hv⟩) (hκ ⟨v, hv⟩) hr, (h.isClusterLabelling hv).eventually_exists_label_eq_iff
        (t := 0) ⟨le_rfl, zero_le_one⟩ hq.1 h2 hm h3 hl] with k ⟨X, hX⟩ h6 h7
    obtain ⟨g, hg⟩ := h7 X hX
    obtain ⟨μ, hμ⟩ := h6 X hX g ((hg g).2 rfl)
    exact ⟨X, g, μ * ⟨_, _, h5, h5⟩, hX, hg, hv, by rwa [Units.val_mul, mul_assoc, h5, mul_one]⟩

end Leg

/-- Entries for all nets, between signs beside given factors. -/
private theorem hasEntry_of_forall {C : Set ℝ} {i : ℝ} {l : Λ} {p p' : ℝ} {c c' : ℤ}
    {σ₀ : GeneratorSigns (P.datum p) lab a} {σ₁ : GeneratorSigns (P.datum p') lab a}
    (h : ∀ N : P.Net C, HasEntryOn N i l (fun X g μ => σ₀ X g (μ * c)) fun X g μ => σ₁ X g (μ * c'))
    (hc : c * c = 1) (hc' : c' * c' = 1) {σ : SignSystem A a}
    (h0 : ∀ {X g μ}, σ (P.datum p) lab X g μ → σ₀ X g μ)
    (h1 : ∀ {X g μ}, σ (P.datum p') lab X g μ → σ₁ X g μ) :
    P.HasEntry C i lab l σ p p' (c * c') := by
  intro N q q' hq hq'
  refine (h N q q' hq hq').mono fun k h X X' g g' μ μ' hX hX' hg hg' hμ hμ' => ?_
  obtain ⟨G, hG, hGc, hGe⟩ := h X X' g g' (μ * c) (μ' * c') hX hX' hg hg'
    (by beta_reduce; rw [mul_assoc, hc, mul_one]; exact h0 hμ)
    (by beta_reduce; rw [mul_assoc, hc', mul_one]; exact h1 hμ')
  exact ⟨G, hG, hGc, hGe.trans (by ring)⟩

/-- **The entry of a resting leg.**  The factors at its ends do not depend on the leg: they are the
signs of operators from the reference `r` to the monopole. -/
theorem HasClusters.exists_hasEntry {κ γ η E i : ℝ} {b : ℝ → ℝ}
    (h : P.HasClusters (Icc 0 1) lab a κ b γ η E i) {l : Λ} (hl : A l ≤ a)
    {z : ℝ → MonopoleFloer.Field Y} (hz : ∀ p ∈ Icc (0 : ℝ) 1, (P.datum p).IsNondegenerate (z p) ∧
      (∃ m, z p ∈ lab m ∧ m.label = l) ∧ ∀ y, IsStationary (P.isLocalFrameOn p) (P.datum p).field
        (P.datum p).perturbation y → ∀ m, y ∈ lab m → m.label = l → ∃ g ∈ gaugeGroup Y,
          gaugeField (P.isLocalFrameOn p) (P.datum p).field g (z p) = y)
    (hzt : ∀ t ∈ Icc (0 : ℝ) 1, ∀ k,
      Tendsto (fun p => fieldNorm (P.datum 0).frame k (z p - z t)) (𝓝[Icc 0 1] t) (𝓝 0))
    {x r : ∀ v : unitInterval, (P.datum v).Limit}
    (hx : ∀ v : unitInterval, (P.datum v).IsLimitAt (P.form v) (z v) (x v))
    (hr : P.IsMovingLimit (fun v : unitInterval => (v : ℝ)) r)
    {u : ∀ v : unitInterval, (P.datum v).LimitSigns → ℤ}
    (hu : P.IsReferenceSign (fun v : unitInterval => (v : ℝ)) r u) {m n : ℕ}
    {T : ∀ v : unitInterval, SquarePaths (Completion (SmoothSection (P.datum v).pairs)) ×
      (Fin m → ℝ) →L[ℝ] SquarePaths (Completion (SmoothSection (P.datum v).pairs)) × (Fin n → ℝ)}
    (hT : P.IsMovingOperator (fun v : unitInterval => (v : ℝ)) r x T)
    {ρ₀ : (P.datum 0).LimitSigns} {κ₀ : (P.datum 0).LimitPath → ℤ} {τ₀ : (P.datum 0).PathSigns}
    (hρ₀ : (P.datum 0).IsLimitLine ρ₀) (hκ₀ : IsPathSign ρ₀ κ₀) (hτ₀ : IsPathLine (r 0).term ρ₀ τ₀)
    {ρ₁ : (P.datum 1).LimitSigns} {κ₁ : (P.datum 1).LimitPath → ℤ} {τ₁ : (P.datum 1).PathSigns}
    (hρ₁ : (P.datum 1).IsLimitLine ρ₁) (hκ₁ : IsPathSign ρ₁ κ₁)
    (hτ₁ : IsPathLine (r 1).term ρ₁ τ₁) : ∃ r₁ > 0, ∀ σ : SignSystem A a,
      (∀ {X g μ}, σ (P.datum 0) lab X g μ → X.HasSign ρ₀ κ₀ r₁ (P.form 0) g μ) →
      (∀ {X g μ}, σ (P.datum 1) lab X g μ → X.HasSign ρ₁ κ₁ r₁ (P.form 1) g μ) →
      P.HasEntry (Icc 0 1) i lab l σ 0 1 ((τ₀ (r 0) (x 0) (T 0) * u 0 ρ₀ * κ₀ (.const (x 0))) *
        (τ₁ (r 1) (x 1) (T 1) * u 1 ρ₁ * κ₁ (.const (x 1)))) := by
  borelize Y
  let O (v : unitInterval) := {f : (P.datum v).LimitSigns × ((P.datum v).LimitPath → ℤ) ×
    (P.datum v).PathSigns // (P.datum v).IsLimitLine f.1 ∧ IsPathSign f.1 f.2.1 ∧
      IsPathLine (r v).term f.1 f.2.2}
  obtain ⟨f, hf0, hf1⟩ : ∃ f : ∀ v, O v, f 0 = ⟨(ρ₀, κ₀, τ₀), hρ₀, hκ₀, hτ₀⟩ ∧
      f 1 = ⟨(ρ₁, κ₁, τ₁), hρ₁, hκ₁, hτ₁⟩ := by
    classical
    have h1 (v : unitInterval) : Nonempty (O v) := by
      obtain ⟨ρ, hρ⟩ := (P.datum v).exists_isLimitLine
      obtain ⟨κ, hκ⟩ := SliceDatum.exists_isPathSign hρ
      obtain ⟨τ, hτ⟩ := hρ.exists_isPathLine (r v).isInvertible_line
      exact ⟨⟨(ρ, κ, τ), hρ, hκ, hτ⟩⟩
    exact ⟨Function.update (Function.update (fun v => (h1 v).some) 0
      ⟨(ρ₀, κ₀, τ₀), hρ₀, hκ₀, hτ₀⟩) 1 ⟨(ρ₁, κ₁, τ₁), hρ₁, hκ₁, hτ₁⟩,
        by simp [Function.update_of_ne], by simp⟩
  obtain ⟨r₁, hr₁, h1⟩ := exists_hasEntryOn_leg h hl hz hzt hx hr hu hT
    (ρ := fun v => (f v).1.1) (κ := fun v => (f v).1.2.1) (τ := fun v => (f v).1.2.2)
    (fun v => (f v).2.1) (fun v => (f v).2.2.1) (fun v => (f v).2.2.2) (left_mem_Icc.2 zero_le_one)
    (right_mem_Icc.2 zero_le_one)
  have h4 {X : (P.datum 0).LabelledDatum lab a} {g} {μ : ℤ} (h : X.HasSign ρ₀ κ₀ r₁ (P.form 0) g
      (μ * (τ₀ (r 0) (x 0) (T 0) * u 0 ρ₀ * κ₀ (.const (x 0))))) :
      X.HasSign (f 0).1.1 (f 0).1.2.1 r₁ (P.form 0) g (μ * ((f 0).1.2.2 (r 0) (x 0) (T 0) *
        u 0 (f 0).1.1 * (f 0).1.2.1 (.const (x 0)))) := by
    rw [hf0]
    exact h
  have h5 {X : (P.datum 1).LabelledDatum lab a} {g} {μ : ℤ} (h : X.HasSign ρ₁ κ₁ r₁ (P.form 1) g
      (μ * (τ₁ (r 1) (x 1) (T 1) * u 1 ρ₁ * κ₁ (.const (x 1))))) :
      X.HasSign (f 1).1.1 (f 1).1.2.1 r₁ (P.form 1) g (μ * ((f 1).1.2.2 (r 1) (x 1) (T 1) *
        u 1 (f 1).1.1 * (f 1).1.2.1 (.const (x 1)))) := by
    rw [hf1]
    exact h
  have h6 (v : unitInterval) (f : O v) : f.1.2.2 (r v) (x v) (T v) * u v f.1.1 *
      f.1.2.1 (.const (x v)) *
        (f.1.2.2 (r v) (x v) (T v) * u v f.1.1 * f.1.2.1 (.const (x v))) = 1 :=
    mul_self_signs ((f.2.2.2.isGreenLine.isSignedLine.orients (r v) (x v)).mul_self (by
      rw [sub_self]
      exact hT.corner_mem v) (hT.isInvertible v)) (hu.mul_self f.2.1) (f.2.2.1.mul_self _)
  exact ⟨r₁, hr₁, fun σ h2 h3 => hasEntry_of_forall (fun N => (h1 N).imp h4 h5)
    (h6 0 ⟨(ρ₀, κ₀, τ₀), hρ₀, hκ₀, hτ₀⟩) (h6 1 ⟨(ρ₁, κ₁, τ₁), hρ₁, hκ₁, hτ₁⟩) h2 h3⟩

end DataPath

end FurtherProofs.MonopoleKnot
