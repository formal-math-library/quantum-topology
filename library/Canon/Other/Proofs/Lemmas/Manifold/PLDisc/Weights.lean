import Canon.Other.Proofs.Lemmas.Manifold.PLDisc.Basic
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.Positivity

/-!
# Weights on the vertices of embedded triangles

A set of triangles is embedded exactly when the map from weights carried by a triangle to points
is injective. This is the form in which embeddings are composed with subdivisions and maps.

## Main results

* `Canon.PLDisc.IsEmbedded.weight_eq`: equal points have equal weights.
* `Canon.PLDisc.IsEmbedded.of_weight_eq`: the converse.
-/

namespace Canon.PLDisc

open Finset TriangleSurface

variable {α E : Type*} [AddCommGroup E] [Module ℝ E] {x : α → E}

/-- A nonnegative function of total mass one carried by a finite set. -/
structure IsWeight (t : Finset α) (w : α → ℝ) : Prop where
  nonneg : ∀ v, 0 ≤ w v
  eq_zero : ∀ v, v ∉ t → w v = 0
  sum_eq : ∑ v ∈ t, w v = 1

namespace IsWeight

variable {t u : Finset α} {w : α → ℝ}

/-- The unit mass at a point of the set. -/
theorem single [DecidableEq α] {v : α} (hv : v ∈ t) : IsWeight t (Pi.single v 1) where
  nonneg u := by rcases eq_or_ne u v with rfl | h <;> simp [*]
  eq_zero u hu := Pi.single_eq_of_ne (fun e : u = v => hu (e.symm ▸ hv)) _
  sum_eq := by rw [sum_pi_single', if_pos hv]

/-- A weight carried by a set is carried by every larger one, with the same point. -/
theorem mono (h : IsWeight t w) (htu : t ⊆ u) :
    IsWeight u w ∧ ∑ v ∈ u, w v • x v = ∑ v ∈ t, w v • x v := by
  refine ⟨⟨h.nonneg, fun v hv => h.eq_zero v fun e => hv (htu e), ?_⟩,
    (sum_subset htu fun v _ hv => by rw [h.eq_zero v hv, zero_smul]).symm⟩
  rw [← h.sum_eq]
  exact (sum_subset htu fun v _ hv => h.eq_zero v hv).symm

/-- A weight that vanishes outside a smaller set is carried by it, with the same point. -/
theorem restrict (h : IsWeight t w) (hut : u ⊆ t) (h0 : ∀ v ∈ t, v ∉ u → w v = 0) :
    IsWeight u w ∧ ∑ v ∈ u, w v • x v = ∑ v ∈ t, w v • x v := by
  refine ⟨⟨h.nonneg, fun v hv => ?_, ?_⟩,
    sum_subset hut fun v hvt hv => by rw [h0 v hvt hv, zero_smul]⟩
  · by_cases hvt : v ∈ t
    exacts [h0 v hvt hv, h.eq_zero v hvt]
  · rw [← h.sum_eq]
    exact sum_subset hut h0

/-- A weight carried by a set gives a point of its hull. -/
theorem sum_mem_convexHull (h : IsWeight t w) (x : α → E) :
    ∑ v ∈ t, w v • x v ∈ convexHull ℝ (x '' (t : Set α)) :=
  (convex_convexHull ℝ _).sum_mem (fun v _ => h.nonneg v) h.sum_eq
    fun v hv => subset_convexHull ℝ _ ⟨v, hv, rfl⟩

end IsWeight

/-- The hull of the images of a finite set consists of the points of its weights. -/
theorem exists_weight_of_mem_convexHull [DecidableEq α] {t : Finset α} {z : E}
    (hz : z ∈ convexHull ℝ (x '' (t : Set α))) :
    ∃ w, IsWeight t w ∧ ∑ v ∈ t, w v • x v = z := by
  refine convexHull_min (t := {z | ∃ w, IsWeight t w ∧ ∑ v ∈ t, w v • x v = z}) ?_ ?_ hz
  · rintro _ ⟨v, hv, rfl⟩
    refine ⟨Pi.single v 1, IsWeight.single hv, ?_⟩
    rw [sum_eq_single_of_mem v hv fun u _ hu => by rw [Pi.single_eq_of_ne hu, zero_smul],
      Pi.single_eq_same, one_smul]
  · rintro _ ⟨w, hw, rfl⟩ _ ⟨w', hw', rfl⟩ a b ha hb hab
    refine ⟨fun v => a * w v + b * w' v, ⟨fun v => ?_, fun v hv => ?_, ?_⟩, ?_⟩
    · exact add_nonneg (mul_nonneg ha (hw.nonneg v)) (mul_nonneg hb (hw'.nonneg v))
    · rw [hw.eq_zero v hv, hw'.eq_zero v hv, mul_zero, mul_zero, add_zero]
    · rw [sum_add_distrib, ← mul_sum, ← mul_sum, hw.sum_eq, hw'.sum_eq, mul_one, mul_one, hab]
    · simp only [add_smul, mul_smul, sum_add_distrib, ← smul_sum]

/-- Affinely independent vertices have one weight for each point. -/
theorem weight_eq_of_affineIndependent {t : Finset α}
    (ht : AffineIndependent ℝ fun v : t => x v) {w w' : α → ℝ} (hw : IsWeight t w)
    (hw' : IsWeight t w') (e : ∑ v ∈ t, w v • x v = ∑ v ∈ t, w' v • x v) : w = w' := by
  funext v
  by_cases hv : v ∈ t
  · refine sub_eq_zero.1 (affineIndependent_iff.1 ht Finset.univ (fun u : t => w u - w' u) ?_ ?_
      ⟨v, hv⟩ (mem_univ _))
    · simp [sum_sub_distrib, sum_attach t w, sum_attach t w', hw.sum_eq, hw'.sum_eq]
    · simp [sub_smul, sum_sub_distrib, sum_attach t fun v => w v • x v,
        sum_attach t fun v => w' v • x v, e]
  · rw [hw.eq_zero v hv, hw'.eq_zero v hv]

/-- Vertices are affinely independent when each point has one weight. -/
theorem affineIndependent_of_weight_eq {t : Finset α}
    (h : ∀ w w' : α → ℝ, IsWeight t w → IsWeight t w' →
      ∑ v ∈ t, w v • x v = ∑ v ∈ t, w' v • x v → w = w') :
    AffineIndependent ℝ fun v : t => x v := by
  classical
  refine (affineIndependent_iff_of_fintype ℝ _).2 fun c hc hcx i => ?_
  -- a dependency, scaled small and added to the barycentre, gives a second weight
  rw [Finset.weightedVSub_eq_linear_combination _ hc] at hcx
  have hn : (0 : ℝ) < t.card := Nat.cast_pos.2 (card_pos.2 ⟨i, i.2⟩)
  let d : α → ℝ := fun v => if hv : v ∈ t then c ⟨v, hv⟩ else 0
  have hd : ∑ v ∈ t, d v = 0 := by
    rw [← sum_coe_sort t d, ← hc]
    exact sum_congr rfl fun v _ => by simp [d, v.2]
  have hdx : ∑ v ∈ t, d v • x v = 0 := by
    rw [← sum_coe_sort t fun v => d v • x v, ← hcx]
    exact sum_congr rfl fun v _ => by simp [d, v.2]
  let M := 1 + ∑ v ∈ t, |d v|
  have hM : 0 < M := add_pos_of_pos_of_nonneg one_pos (sum_nonneg fun v _ => abs_nonneg _)
  let b : α → ℝ := fun v => if v ∈ t then 1 / t.card else 0
  have hb : IsWeight t b := ⟨fun v => by simp only [b]; split_ifs <;> positivity,
    fun v hv => if_neg hv, by rw [sum_congr rfl fun v hv => if_pos hv]; simp [hn.ne']⟩
  have hb' : IsWeight t fun v => b v + d v / (t.card * M) := by
    refine ⟨fun v => ?_, fun v hv => by simp [b, d, hv], ?_⟩
    · by_cases hv : v ∈ t
      · have h1 := (abs_le.1 ((single_le_sum (fun u _ => abs_nonneg (d u)) hv).trans
          (le_add_of_nonneg_left zero_le_one) : |d v| ≤ M)).1
        have : -(1 / t.card : ℝ) ≤ d v / (t.card * M) := by
          rw [le_div_iff₀ (by positivity)]
          calc -(1 / t.card : ℝ) * (t.card * M) = -M := by field_simp
            _ ≤ d v := h1
        simp only [b, if_pos hv]
        linarith
      · simp [b, d, hv]
    · rw [sum_add_distrib, hb.sum_eq, ← sum_div, hd, zero_div, add_zero]
  have key := congrFun (h b _ hb hb' (by
    simp only [add_smul, sum_add_distrib]
    simp only [div_eq_inv_mul, mul_smul, ← smul_sum, hdx, smul_zero, add_zero])) i.1
  have hdi : d i = 0 := by simpa [hM.ne', hn.ne'] using key
  simpa [d, i.2] using hdi

variable [DecidableEq α] {T : Finset (Finset α)}

/-- In an embedded set of triangles a point has one weight. -/
theorem IsEmbedded.weight_eq (h : IsEmbedded T x) {s t : Finset α} (hs : s ∈ T) (ht : t ∈ T)
    {w w' : α → ℝ} (hw : IsWeight s w) (hw' : IsWeight t w')
    (e : ∑ v ∈ s, w v • x v = ∑ v ∈ t, w' v • x v) : w = w' := by
  obtain ⟨u, hu, hue⟩ := exists_weight_of_mem_convexHull (h.convexHull_inter s hs t ht
    ⟨hw.sum_mem_convexHull x, e ▸ hw'.sum_mem_convexHull x⟩)
  obtain ⟨hus, hes⟩ := hu.mono (x := x) (inter_subset_left (s₂ := t))
  obtain ⟨hut, het⟩ := hu.mono (x := x) (inter_subset_right (s₁ := s))
  exact (weight_eq_of_affineIndependent (h.affineIndependent s hs) hw hus
    (by rw [hes, hue])).trans
      (weight_eq_of_affineIndependent (h.affineIndependent t ht) hut hw' (by rw [het, hue, e]))

/-- Triangles on which points have one weight are embedded. -/
theorem IsEmbedded.of_weight_eq (h3 : ∀ t ∈ T, t.card = 3)
    (h : ∀ s ∈ T, ∀ t ∈ T, ∀ w w' : α → ℝ, IsWeight s w → IsWeight t w' →
      ∑ v ∈ s, w v • x v = ∑ v ∈ t, w' v • x v → w = w') : IsEmbedded T x := by
  refine ⟨h3, fun t ht => affineIndependent_of_weight_eq (h t ht t ht), ?_⟩
  rintro s hs t ht z ⟨hzs, hzt⟩
  obtain ⟨w, hw, rfl⟩ := exists_weight_of_mem_convexHull hzs
  obtain ⟨w', hw', e⟩ := exists_weight_of_mem_convexHull hzt
  obtain rfl := h s hs t ht w w' hw hw' e.symm
  obtain ⟨hu, hue⟩ := hw.restrict (x := x) (inter_subset_left (s₂ := t))
    fun v _ hv => hw'.eq_zero v fun hvt => hv (mem_inter.2 ⟨by assumption, hvt⟩)
  exact hue ▸ hu.sum_mem_convexHull x

/-- A map that is affine on each triangle and injective on their union keeps them embedded. -/
theorem IsEmbedded.map {F : Type*} [AddCommGroup F] [Module ℝ F] (h : IsEmbedded T x) {f : E → F}
    (haff : ∀ t ∈ T, ∀ w, IsWeight t w → f (∑ v ∈ t, w v • x v) = ∑ v ∈ t, w v • f (x v))
    (hinj : ∀ s ∈ T, ∀ t ∈ T, ∀ a ∈ convexHull ℝ (x '' (s : Set α)),
      ∀ b ∈ convexHull ℝ (x '' (t : Set α)), f a = f b → a = b) :
    IsEmbedded T (f ∘ x) :=
  .of_weight_eq h.card_eq fun s hs t ht _ _ hw hw' e =>
    h.weight_eq hs ht hw hw' (hinj s hs t ht _ (hw.sum_mem_convexHull x) _
      (hw'.sum_mem_convexHull x) ((haff s hs _ hw).trans (e.trans (haff t ht _ hw').symm)))

end Canon.PLDisc
