/-
The complex with one generator for each cluster.
-/
import Canon.Lemmas.MonopoleFloer.Levels.Chains
import Canon.Lemmas.MonopoleFloer.Levels.Clusters

/-!
# The complex with one generator for each cluster

Let the generators of a monopole complex of levels at most `a` form clusters with the homology of
one generator. Then the complex is close to one with a single generator for each cluster.

## Main definition

* `MonopoleFloer.LevelComplex.reducedComplex hr`: the smaller complex.

## Main result

* `MonopoleFloer.LevelComplex.IsClustered.isClose_reducedComplex`
-/

open Finsupp

noncomputable section

namespace MonopoleFloer.LevelComplex

variable {N : ℕ} {R : Type*} {Λ : Type} [CommRing R] {A : Λ → ℝ} {a η : ℝ} {d : Λ → ZMod N}
  {S : Set ℤ} {K : LevelComplex N R} {lab : K.Generator → Λ} {deg : K.Generator → ℤ}
  {D : Module.End R (ReducedGenerator A a lab →₀ R)}
  {I : (ReducedGenerator A a lab →₀ R) →ₗ[R] (K.Generator →₀ R)}
  {P : (K.Generator →₀ R) →ₗ[R] (ReducedGenerator A a lab →₀ R)}
  {H : Module.End R (K.Generator →₀ R)} (hr : IsReduction A a d K lab D I P H) {κ : ZMod N} {b : ℝ}
include hr

private theorem inclusion_mem {v : ReducedGenerator A a lab →₀ R}
    (hv : v ∈ supported R R {q | reducedDegree A a d K lab q = κ}) :
    I v ∈ supported R R {x | K.degree x = κ} := by
  refine map_mem_supported (fun q hq => ?_) hv
  obtain rfl : reducedDegree A a d K lab q = κ := hq
  obtain l | x := q
  · exact supported_mono (fun x hx => hx.1) (hr.inclusion_inl l)
  · rw [← sub_add_cancel (I _) (single x.1 1)]
    exact add_mem (supported_mono (fun x hx => hx.1) (hr.inclusion_inr x))
      (single_mem_supported R 1 rfl)

private theorem projection_mem {v : K.Generator →₀ R}
    (hv : v ∈ supported R R {x | K.degree x = κ}) :
    P v ∈ supported R R {q | reducedDegree A a d K lab q = κ} := by
  refine map_mem_supported (fun x hx => ?_) hv
  obtain rfl : K.degree x = κ := hx
  obtain h1 | h1 := le_or_gt (A (lab x)) a
  · refine supported_mono ?_ (hr.projection_of_le h1)
    rintro _ ⟨l, rfl, hl, -⟩
    exact hl
  · rw [hr.projection_of_lt h1]
    exact single_mem_supported R 1 rfl

private theorem homotopy_mem {k : ℤ} {v : K.Generator →₀ R} (hv : v ∈ K.chains k) :
    H v ∈ K.chains (k + 1) := by
  refine map_mem_supported (fun x hx => ?_) hv
  obtain h1 | h1 := le_or_gt (A (lab x)) a
  · refine supported_mono ?_ (hr.homotopy_of_le h1)
    rintro y ⟨hy, -⟩
    have h2 : K.degree x = k := hx
    change K.degree y = (k + 1 : ℤ)
    rw [hy, h2, Int.cast_add, Int.cast_one]
  · rw [hr.homotopy_of_lt h1]
    exact zero_mem _

/-- The complex with one generator for each cluster. -/
abbrev reducedComplex : LevelComplex N R where
  Generator := ReducedGenerator A a lab
  degree := reducedDegree A a d K lab
  level := Sum.elim (fun l _ => A l) fun x => K.level x
  differential := D
  action := P ∘ₗ K.action ∘ₗ I
  differential_mem := hr.differential_single
  action_mem q := projection_mem hr (map_mem_supported
    (s := {x | K.degree x = reducedDegree A a d K lab q})
    (fun x hx => (hx : K.degree x = _) ▸ K.action_mem x)
    (inclusion_mem hr (single_mem_supported R 1 rfl)))
  differential_differential v := congr($hr.comp_self v)
  action_differential v := by
    have h1 : K.differential (I v) = I (D v) := congr($hr.differential_comp_inclusion v)
    have h2 : P (K.differential (K.action (I v))) = D (P (K.action (I v))) :=
      congr($hr.projection_comp_differential _)
    rw [LinearMap.comp_apply, LinearMap.comp_apply, ← h1, K.action_differential, h2]
    rfl

variable {k : ℤ} (hk : k ∈ S) (hK : IsClustered A d S a η K lab deg) (hη : 0 ≤ η)
include hk hK

omit hr in
private theorem mem_chainsBelow (hb : b ≤ a) {v : K.Generator →₀ R}
    (hv : v ∈ supported R R {x | K.degree x = k ∧ A (lab x) ≤ b}) : v ∈ K.chainsBelow k (b + η) :=
  fun x hx => by
    obtain ⟨h1, h2⟩ := hv hx
    exact ⟨h1, by linarith [le_of_abs_le (hK.abs_level_sub_le (h2.trans hb) hk h1)]⟩

private theorem homotopy_mem_chainsBelow (hk' : k + 1 ∈ S) {v : K.Generator →₀ R}
    (hv : v ∈ K.chainsBelow k b) : H v ∈ K.chainsBelow (k + 1) (b + 2 * η) := by
  refine map_mem_supported (fun x hx => ?_) hv
  obtain ⟨h0, h0'⟩ := hx
  obtain h1 | h1 := le_or_gt (A (lab x)) a
  · refine K.chainsBelow_mono _ ?_ (mem_chainsBelow (b := A (lab x)) hk' hK h1 ?_)
    · linarith [neg_le_of_abs_le (hK.abs_level_sub_le h1 hk h0)]
    · rw [Int.cast_add, Int.cast_one, ← h0]
      exact hr.homotopy_of_le h1
  · rw [hr.homotopy_of_lt h1]
    exact zero_mem _

private theorem comp_mem_chainsBelow {v : ReducedGenerator A a lab →₀ R}
    (hv : v ∈ (reducedComplex hr).chainsBelow k b) :
    P (H (I v)) ∈ (reducedComplex hr).chainsBelow (k + 1) b := by
  refine map_mem_supported (f := P ∘ₗ H ∘ₗ I) (fun q hq => ?_) hv
  have h1 {c} (hc : c ≤ a) {v} (hv : v ∈ supported R R {x | A (lab x) ≤ c}) :
      P (H v) ∈ supported R R (Sum.inl '' {l : {l // A l ≤ a} | A l ≤ c}) :=
    hr.projection_mem_of_le hc (map_mem_supported (fun x hx => supported_mono
      (fun y hy => hy.2.trans hx) (hr.homotopy_of_le (le_trans hx hc))) hv)
  have h2 : P (H (I (single q 1))) ∈ (reducedComplex hr).chains (k + 1) :=
    projection_mem hr (homotopy_mem hr (inclusion_mem hr (single_mem_supported R 1 hq.1)))
  suffices ∃ c ≤ b, P (H (I (single q 1))) ∈
      supported R R (Sum.inl '' {l : {l // A l ≤ a} | A l ≤ c}) by
    obtain ⟨c, hc, h3⟩ := this
    intro r hr'
    obtain ⟨l, hl, rfl⟩ := h3 hr'
    exact ⟨h2 hr', le_trans hl hc⟩
  obtain l | x := q
  · exact ⟨A l, hq.2, h1 l.2 (supported_mono (fun x hx => hx.2) (hr.inclusion_inl l))⟩
  · refine ⟨a, (hK.lt_level x.2 hk hq.1).le.trans hq.2, ?_⟩
    rw [← sub_add_cancel (I _) (single x.1 1), map_add, hr.homotopy_of_lt x.2, add_zero]
    exact h1 le_rfl (supported_mono (fun y hy => hy.2) (hr.inclusion_inr x))

include hη

private theorem inclusion_mem_chainsBelow {v : ReducedGenerator A a lab →₀ R}
    (hv : v ∈ (reducedComplex hr).chainsBelow k b) : I v ∈ K.chainsBelow k (b + η) := by
  refine map_mem_supported (fun q hq => ?_) hv
  obtain l | x := q
  · obtain ⟨h1, h2⟩ : d l = k ∧ A l ≤ b := hq
    exact K.chainsBelow_mono k (by linarith)
      (mem_chainsBelow hk hK l.2 (h1 ▸ hr.inclusion_inl l))
  · obtain ⟨h1, h2⟩ : K.degree x = k ∧ K.level x k ≤ b := hq
    rw [← sub_add_cancel (I _) (single x.1 1)]
    exact add_mem (K.chainsBelow_mono k (by linarith [hK.lt_level x.2 hk h1])
      (mem_chainsBelow hk hK le_rfl (h1 ▸ hr.inclusion_inr x)))
      (single_mem_supported R 1 ⟨h1, by linarith⟩)

private theorem projection_mem_chainsBelow {v : K.Generator →₀ R} (hv : v ∈ K.chainsBelow k b) :
    P v ∈ (reducedComplex hr).chainsBelow k (b + η) := by
  refine map_mem_supported (fun x hx => ?_) hv
  obtain ⟨h0, h0'⟩ := hx
  obtain h1 | h1 := le_or_gt (A (lab x)) a
  · refine supported_mono ?_ (hr.projection_of_le h1)
    rintro _ ⟨l, rfl, hl, hl'⟩
    exact ⟨hl.trans h0, show A l ≤ b + η by
      linarith [neg_le_of_abs_le (hK.abs_level_sub_le h1 hk h0)]⟩
  · rw [hr.projection_of_lt h1]
    exact single_mem_supported R 1 ⟨h0, show K.level x k ≤ b + η by linarith⟩

omit hk in
/-- **One generator for each cluster.** The complex is close to the smaller one. -/
theorem IsClustered.isClose_reducedComplex (c : ℝ) : IsClose S c η K (reducedComplex hr) := by
  have hIP (v) : I (P v) - v = K.differential (H v) + H (K.differential v) :=
    congr($hr.inclusion_comp_projection v)
  refine ⟨P, I, H, P ∘ₗ H ∘ₗ I, ?_, ?_, ?_, ?_⟩
  · refine ⟨fun _ _ hv => projection_mem hr hv,
      fun _ _ v _ => congr($hr.projection_comp_differential v), fun {k} _ _ _ v hv => ?_,
      fun {k} hk b _ v hv => projection_mem_chainsBelow hr hk hK hη hv⟩
    refine ⟨-P (K.action (H v)), neg_mem ?_, ?_⟩
    · have h1 := K.action_mem_chains (homotopy_mem hr hv.2)
      rw [show k + 1 - 2 = k - 1 by ring] at h1
      exact projection_mem hr h1
    · have h1 : P (K.differential (K.action (H v))) = D (P (K.action (H v))) :=
        congr($hr.projection_comp_differential _)
      have h2 : K.differential v = 0 := hv.1
      have h3 := congr(P (K.action $(hIP v)))
      rw [h2, map_zero, add_zero, K.action_differential, h1, map_sub, map_sub] at h3
      change P (K.action v) - P (K.action (I (P v))) = D (-P (K.action (H v)))
      rw [map_neg, ← h3, neg_sub]
  · refine ⟨fun _ _ hv => inclusion_mem hr hv,
      fun _ _ v _ => congr($hr.differential_comp_inclusion.symm v), fun {k} _ _ _ v hv => ?_,
      fun {k} hk b _ v hv => inclusion_mem_chainsBelow hr hk hK hη hv⟩
    refine ⟨H (K.action (I v)), ?_, ?_⟩
    · have h1 := homotopy_mem hr (K.action_mem_chains (inclusion_mem hr hv.2))
      rwa [show k - 2 + 1 = k - 1 by ring] at h1
    · have h1 : K.differential (I v) = I (D v) := congr($hr.differential_comp_inclusion v)
      have h2 : D v = 0 := hv.1
      have h3 := hIP (K.action (I v))
      rwa [← K.action_differential, h1, h2, map_zero, map_zero, map_zero, add_zero] at h3
  · exact ⟨fun {k} _ _ v hv => homotopy_mem hr hv, fun _ _ _ v _ => hIP v,
      fun {k} hk hk' b _ v hv => homotopy_mem_chainsBelow hr hk hK hk' hv⟩
  · refine ⟨fun {k} _ _ v hv => projection_mem hr (homotopy_mem hr (inclusion_mem hr hv)),
      fun _ _ _ v _ => congr($hr.projection_comp_inclusion v), fun {k} hk hk' b _ v hv => ?_⟩
    exact (reducedComplex hr).chainsBelow_mono _ (by linarith) (comp_mem_chainsBelow hr hk hK hv)

end MonopoleFloer.LevelComplex
