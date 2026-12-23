import Canon.Other.Proofs.Lemmas.FiniteType.KZMonodromy.Configuration
import Canon.Other.Proofs.Lemmas.FiniteType.KZMonodromy.MergeFamily

/-!
# The KZ form near a collision of clusters

A monotone map `f` of the points gathers them in clusters, the fibres. The KZ form is the sum of
the part inside clusters and the cross part between them; the cross part is continuous where the
clusters are apart and is, at a collision, the form of the merged family.
-/

noncomputable section

open Set Filter Topology

namespace Canon.NilpotentODE

open IsInfinitesimalBraidFamily (merge)

variable {n m : ℕ}

/-- Configurations in which the clusters of `f` follow each other in increasing order. -/
def clusterDomain (f : Fin n → Fin m) : Set (Fin n → ℝ) :=
  {x | ∀ a b, f a < f b → x a < x b}

variable {f : Fin n → Fin m}

/-- The cluster domain is open. -/
theorem isOpen_clusterDomain : IsOpen (clusterDomain f) := by
  have : clusterDomain f = ⋂ p : {p : Fin n × Fin n // f p.1 < f p.2}, {x | x p.1.1 < x p.1.2} := by
    ext x
    simp [clusterDomain]
  rw [this]
  exact isOpen_iInter_of_finite fun p => isOpen_lt (continuous_apply _) (continuous_apply _)

/-- The cluster domain is convex. -/
theorem convex_clusterDomain : Convex ℝ (clusterDomain f) := by
  intro x hx y hy a b ha hb hab i j hij
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  rcases ha.lt_or_eq with ha | rfl
  · exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left (hx i j hij) ha)
      (mul_le_mul_of_nonneg_left (hy i j hij).le hb)
  · simpa [show b = 1 by simpa using hab] using hy i j hij

/-- Collapsed configurations lie in the cluster domain. -/
theorem comp_mem_clusterDomain {p : Fin m → ℝ} (hp : p ∈ orderedConfigs m) :
    p ∘ f ∈ clusterDomain f :=
  fun _ _ h => hp h

/-- Ordered configurations lie in the cluster domain of a monotone map. -/
theorem orderedConfigs_subset_clusterDomain (hf : Monotone f) :
    orderedConfigs n ⊆ clusterDomain f :=
  fun _ hx _ _ h => hx (lt_of_not_ge fun hba => (hf hba).not_gt h)

/-- Points of distinct clusters are distinct in the cluster domain. -/
theorem sub_ne_zero_of_mem_clusterDomain {x : Fin n → ℝ} (hx : x ∈ clusterDomain f) {a b : Fin n}
    (h : f a ≠ f b) : x a - x b ≠ 0 := by
  rcases h.lt_or_gt with h | h
  · exact sub_ne_zero.2 (hx a b h).ne
  · exact sub_ne_zero.2 (hx b a h).ne'

variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℂ 𝔸]

/-- Half the sum, over ordered pairs of points in distinct clusters, of multiples of the chords. -/
def crossSum (f : Fin n → Fin m) (T : Fin n → Fin n → 𝔸) (c : Fin n → Fin n → ℝ) : 𝔸 :=
  (2 : ℝ)⁻¹ • ∑ a, ∑ b, if f a = f b then 0 else c a b • T a b

/-- The cross part of the KZ form at `x` on the vector `v`. -/
def crossForm (f : Fin n → Fin m) (T : Fin n → Fin n → 𝔸) (x v : Fin n → ℝ) : 𝔸 :=
  crossSum f T fun a b => dlogSub x a b v

/-- The part of the KZ form inside the clusters. -/
def innerForm (f : Fin n → Fin m) (T : Fin n → Fin n → 𝔸) (x v : Fin n → ℝ) : 𝔸 :=
  (2 : ℝ)⁻¹ • ∑ a, ∑ b, if f a = f b then dlogSub x a b v • T a b else 0

variable {T : Fin n → Fin n → 𝔸}

/-- The form is its part inside clusters plus its cross part. -/
theorem configForm_eq_inner_add_cross (f : Fin n → Fin m) (T : Fin n → Fin n → 𝔸)
    (x v : Fin n → ℝ) : configForm T x v = innerForm f T x v + crossForm f T x v := by
  simp only [configForm_apply, innerForm, crossForm, crossSum, ← smul_add,
    ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  split_ifs <;> simp

/-- Cross sums lie in any space containing the family. -/
theorem crossSum_mem {I : Submodule ℂ 𝔸} (hI : ∀ a b, T a b ∈ I) (c : Fin n → Fin n → ℝ) :
    crossSum f T c ∈ I := by
  refine Submodule.smul_of_tower_mem I _ (I.sum_mem fun a _ => I.sum_mem fun b _ => ?_)
  split_ifs
  · exact I.zero_mem
  · exact Submodule.smul_of_tower_mem I _ (hI a b)

/-- Cross sums with continuous weights are continuous. -/
theorem continuousOn_crossSum {X : Type*} [TopologicalSpace X] {s : Set X}
    {c : X → Fin n → Fin n → ℝ} (hc : ∀ a b, f a ≠ f b → ContinuousOn (fun x => c x a b) s) :
    ContinuousOn (fun x => crossSum f T (c x)) s := by
  refine ContinuousOn.const_smul ?_ _
  refine continuousOn_finsetSum _ fun a _ => continuousOn_finsetSum _ fun b _ => ?_
  by_cases h : f a = f b
  · simp only [if_pos h]
    exact continuousOn_const
  · simp only [if_neg h]
    exact (hc a b h).smul continuousOn_const

/-- The cross part is continuous on the cluster domain. -/
theorem continuousOn_crossForm (v : Fin n → ℝ) :
    ContinuousOn (fun x => crossForm f T x v) (clusterDomain f) :=
  continuousOn_crossSum fun a b h => continuousOn_const.div
    ((continuous_apply a).sub (continuous_apply b)).continuousOn
    fun _ hx => sub_ne_zero_of_mem_clusterDomain hx h

/-- The rate at which the cross part changes along the segment from `x` to `y = x + w • η`. -/
def crossSlope (f : Fin n → Fin m) (T : Fin n → Fin n → 𝔸) (η v x y : Fin n → ℝ) : 𝔸 :=
  crossSum f T fun a b => -((v a - v b) * (η a - η b)) / ((x a - x b) * (y a - y b))

/-- The change of the cross part along a segment is the slope times its length. -/
theorem crossForm_add_smul_sub {x η : Fin n → ℝ} {w : ℝ} (hx : x ∈ clusterDomain f)
    (hy : x + w • η ∈ clusterDomain f) (v : Fin n → ℝ) :
    crossForm f T (x + w • η) v - crossForm f T x v = w • crossSlope f T η v x (x + w • η) := by
  simp only [crossForm, crossSlope, crossSum]
  rw [← smul_sub, smul_comm w (2 : ℝ)⁻¹, ← Finset.sum_sub_distrib, Finset.smul_sum (r := w)]
  congr 1
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← Finset.sum_sub_distrib, Finset.smul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  by_cases h : f a = f b
  · simp [if_pos h]
  · simp only [if_neg h, ← sub_smul, smul_smul]
    congr 1
    have h₁ := sub_ne_zero_of_mem_clusterDomain hx h
    have h₂ := sub_ne_zero_of_mem_clusterDomain hy h
    simp only [dlogSub, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h₂ ⊢
    field_simp
    ring

/-- The slope of the cross part is continuous. -/
theorem continuousOn_crossSlope (η v : Fin n → ℝ) :
    ContinuousOn (fun q : (Fin n → ℝ) × (Fin n → ℝ) => crossSlope f T η v q.1 q.2)
      (clusterDomain f ×ˢ clusterDomain f) :=
  continuousOn_crossSum fun a b h => continuousOn_const.div
    ((((continuous_apply a).comp continuous_fst).sub ((continuous_apply b).comp continuous_fst)).mul
      (((continuous_apply a).comp continuous_snd).sub
        ((continuous_apply b).comp continuous_snd))).continuousOn
    fun _ hq => mul_ne_zero (sub_ne_zero_of_mem_clusterDomain hq.1 h)
      (sub_ne_zero_of_mem_clusterDomain hq.2 h)

/-- Where the clusters are collapsed, the cross part is the form of the merged family. -/
theorem crossForm_comp (f : Fin n → Fin m) (T : Fin n → Fin n → 𝔸) (p u : Fin m → ℝ) :
    crossForm f T (p ∘ f) (u ∘ f) = configForm (merge f T) p u := by
  simp only [crossForm, crossSum, configForm_apply]
  congr 1
  rw [← Finset.sum_fiberwise (g := f)]
  refine Finset.sum_congr rfl fun A _ => ?_
  calc ∑ a with f a = A, ∑ b, (if f a = f b then 0 else dlogSub (p ∘ f) a b (u ∘ f) • T a b)
      = ∑ a with f a = A, ∑ B, ∑ b with f b = B,
          (if A = B then 0 else dlogSub p A B u • T a b) := by
        refine Finset.sum_congr rfl fun a ha => ?_
        rw [← Finset.sum_fiberwise (g := f)]
        refine Finset.sum_congr rfl fun B _ => Finset.sum_congr rfl fun b hb => ?_
        rw [(Finset.mem_filter.1 ha).2, (Finset.mem_filter.1 hb).2]
        simp [dlogSub, (Finset.mem_filter.1 ha).2, (Finset.mem_filter.1 hb).2]
    _ = _ := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun B _ => ?_
        by_cases h : A = B
        · simp [h, merge]
        · simp [merge, h, Finset.smul_sum]

end Canon.NilpotentODE
