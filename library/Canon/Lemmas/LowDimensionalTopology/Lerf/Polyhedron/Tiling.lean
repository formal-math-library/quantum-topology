/-
Simplicial cone tilings in Euclidean 3-space.
-/
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.LinearIndependent.Basic
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Simplicial cone tilings

A family of triples of independent vectors of Euclidean 3-space whose cones cover an open set of
directions, meet in common faces and are locally finite.

## Main definitions

* `LowDimensionalTopology.Polyhedron.coneHull`
* `LowDimensionalTopology.Polyhedron.IsConeTiling`

## Main results

* `LowDimensionalTopology.Polyhedron.IsConeTiling.existsUnique_other`: two triangles at each edge.
-/

open Set Topology

noncomputable section

namespace LowDimensionalTopology.Polyhedron

variable {α : Type*}

/-- The cone spanned by the vectors of the points of a finite set. -/
def coneHull (v : α → EuclideanSpace ℝ (Fin 3)) (t : Finset α) : Set (EuclideanSpace ℝ (Fin 3)) :=
  {u | ∃ w : α → ℝ, (∀ a ∈ t, 0 ≤ w a) ∧ u = ∑ a ∈ t, w a • v a}

/-- The cones of the triples `T` tile the open set `Ω` of vectors: they cover it, lie in it apart
from their apex, are locally finite in it, and two of them give a vector the same coordinates. -/
structure IsConeTiling (v : α → EuclideanSpace ℝ (Fin 3)) (Ω : Set (EuclideanSpace ℝ (Fin 3)))
    (T : Set (Finset α)) : Prop where
  isOpen : IsOpen Ω
  zero_notMem : (0 : EuclideanSpace ℝ (Fin 3)) ∉ Ω
  card_eq : ∀ t ∈ T, t.card = 3
  linearIndepOn : ∀ t ∈ T, LinearIndepOn ℝ v (t : Set α)
  coneHull_subset : ∀ t ∈ T, coneHull v t ⊆ insert 0 Ω
  exists_mem_coneHull : ∀ u ∈ Ω, ∃ t ∈ T, u ∈ coneHull v t
  locally_finite : ∀ u ∈ Ω, ∃ U ∈ 𝓝 u, {t ∈ T | (coneHull v t ∩ U).Nonempty}.Finite
  coord_eq : ∀ t ∈ T, ∀ t' ∈ T, ∀ w w' : α → ℝ, (∀ a ∈ t, 0 ≤ w a) → (∀ a ∈ t', 0 ≤ w' a) →
    ∑ a ∈ t, w a • v a = ∑ a ∈ t', w' a • v a → ∀ a ∈ t, 0 < w a → a ∈ t' ∧ w' a = w a

/-- A vector of a cone is one of its combinations. -/
theorem vec_mem_coneHull (v : α → EuclideanSpace ℝ (Fin 3)) {t : Finset α} {a : α} (ha : a ∈ t) :
    v a ∈ coneHull v t := by
  classical
  refine ⟨fun b => if b = a then 1 else 0, fun b _ => ite_nonneg zero_le_one le_rfl, ?_⟩
  rw [Finset.sum_eq_single_of_mem a ha fun b _ hb => by simp [hb]]
  simp

/-- The cone of independent vectors is closed. -/
theorem isClosed_coneHull {v : α → EuclideanSpace ℝ (Fin 3)} {t : Finset α}
    (h : LinearIndepOn ℝ v (t : Set α)) :
    IsClosed (coneHull v t) := by
  classical
  set f : (↥t → ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3) :=
    Fintype.linearCombination ℝ fun a => v a with hf
  have hinj : LinearMap.ker f = ⊥ := by
    rw [LinearMap.ker_eq_bot]
    exact (linearIndependent_iff_injective_fintypeLinearCombination).1 h
  have he : coneHull v t = f '' {w | ∀ a, 0 ≤ w a} := by
    ext u
    constructor
    · rintro ⟨w, hw, rfl⟩
      refine ⟨fun a => w a, fun a => hw a a.2, ?_⟩
      simp only [hf, Fintype.linearCombination_apply]
      exact Finset.sum_coe_sort t fun a => w a • v a
    · rintro ⟨w, hw, rfl⟩
      refine ⟨fun a => if ha : a ∈ t then w ⟨a, ha⟩ else 0, fun a ha => by simp [ha, hw _], ?_⟩
      simp only [hf, Fintype.linearCombination_apply]
      rw [← Finset.sum_coe_sort t]
      exact Finset.sum_congr rfl fun a _ => by simp
  rw [he]
  refine (LinearMap.isClosedEmbedding_of_injective hinj).isClosedMap _ ?_
  simp only [Set.ofPred_forall]
  exact isClosed_iInter fun a => isClosed_le continuous_const (continuous_apply a)

namespace IsConeTiling

variable {v : α → EuclideanSpace ℝ (Fin 3)} {Ω : Set (EuclideanSpace ℝ (Fin 3))}
  {T : Set (Finset α)}

/-- The vectors of a triangle are not zero. -/
theorem vec_ne_zero (h : IsConeTiling v Ω T) {t : Finset α} (ht : t ∈ T) {a : α} (ha : a ∈ t) :
    v a ≠ 0 :=
  (h.linearIndepOn t ht).ne_zero (by simpa using ha)

/-- Nonzero vectors of the cone of a triangle lie in the tiled set. -/
theorem mem_of_mem_coneHull (h : IsConeTiling v Ω T) {t : Finset α} (ht : t ∈ T)
    {u : EuclideanSpace ℝ (Fin 3)}
    (hu : u ∈ coneHull v t) (hu0 : u ≠ 0) : u ∈ Ω :=
  (h.coneHull_subset t ht hu).resolve_left hu0

/-- Near a vector of the tiled set only the cones of finitely many triangles occur, all through
that vector. -/
theorem exists_nhds_coneHull (h : IsConeTiling v Ω T) {u : EuclideanSpace ℝ (Fin 3)} (hu : u ∈ Ω) :
    ∃ U ∈ 𝓝 u, {t ∈ T | (coneHull v t ∩ U).Nonempty}.Finite ∧
      ∀ t ∈ T, (coneHull v t ∩ U).Nonempty → u ∈ coneHull v t := by
  obtain ⟨U, hU, hfin⟩ := h.locally_finite u hu
  set F := {t ∈ T | (coneHull v t ∩ U).Nonempty ∧ u ∉ coneHull v t}
  have hF : F.Finite := hfin.subset fun t ht => ⟨ht.1, ht.2.1⟩
  have hcl : IsClosed (⋃ t ∈ F, coneHull v t) :=
    hF.isClosed_biUnion fun t ht => isClosed_coneHull (h.linearIndepOn t ht.1)
  have hV : U ∩ (⋃ t ∈ F, coneHull v t)ᶜ ∈ 𝓝 u := Filter.inter_mem hU <| hcl.isOpen_compl.mem_nhds
    fun hmem => by
      obtain ⟨t, ht, htu⟩ := mem_iUnion₂.1 hmem
      exact ht.2.2 htu
  refine ⟨_, hV, hfin.subset fun t ht => ⟨ht.1, ht.2.mono fun y hy => ⟨hy.1, hy.2.1⟩⟩,
    fun t ht ⟨y, hy, hyU, hyF⟩ => ?_⟩
  by_contra hut
  exact hyF (mem_iUnion₂.2 ⟨t, ⟨ht, ⟨y, hy, hyU⟩, hut⟩, hy⟩)

/-- Two triangles on one side of a common edge coincide. -/
theorem eq_of_same_side [DecidableEq α] (h : IsConeTiling v Ω T) {s : Finset α} {d d' : α}
    (hd : d ∉ s) (hd' : d' ∉ s) (ht : insert d s ∈ T) (ht' : insert d' s ∈ T) (β : α → ℝ) {r : ℝ}
    (hr : 0 < r) (he : v d' = ∑ x ∈ s, β x • v x + r • v d) : d' = d := by
  set ε : ℝ := (1 + ∑ x ∈ s, |β x|)⁻¹ with hε
  have hsum : (0 : ℝ) ≤ ∑ x ∈ s, |β x| := Finset.sum_nonneg fun x _ => abs_nonneg _
  have hε0 : 0 < ε := by positivity
  have hpos : ∀ x ∈ s, 0 ≤ 1 + ε * β x := fun x hx => by
    have h1 : |β x| ≤ ∑ x ∈ s, |β x| := Finset.single_le_sum (fun x _ => abs_nonneg (β x)) hx
    have h2 : ε * |β x| ≤ 1 := by
      rw [hε, inv_mul_le_iff₀ (by positivity), mul_one]
      linarith
    nlinarith [neg_abs_le (β x), abs_nonneg (β x)]
  have key := h.coord_eq _ ht' _ ht (fun x => if x = d' then ε else 1)
    (fun x => if x = d then ε * r else 1 + ε * β x)
    (fun x _ => ite_nonneg hε0.le zero_le_one) ?_ ?_ d' (Finset.mem_insert_self _ _)
    (by simp [hε0])
  · exact (Finset.mem_insert.1 key.1).resolve_right hd'
  · intro x hx
    rcases Finset.mem_insert.1 hx with rfl | hx
    · simp only [if_true]; positivity
    · rw [if_neg fun h : x = d => hd (h ▸ hx)]
      exact hpos x hx
  · rw [Finset.sum_insert hd', Finset.sum_insert hd, if_pos rfl, if_pos rfl, he, smul_add,
      Finset.smul_sum, mul_smul]
    have e1 : ∀ x ∈ s, (if x = d' then ε else (1 : ℝ)) • v x = v x := fun x hx => by
      rw [if_neg fun h : x = d' => hd' (h ▸ hx), one_smul]
    have e2 : ∀ x ∈ s, (if x = d then ε * r else 1 + ε * β x) • v x = v x + ε • β x • v x :=
      fun x hx => by rw [if_neg fun h : x = d => hd (h ▸ hx), add_smul, one_smul, mul_smul]
    rw [Finset.sum_congr rfl e1, Finset.sum_congr rfl e2, Finset.sum_add_distrib]
    abel

/-- **Each edge lies in exactly two triangles.** -/
theorem existsUnique_other [DecidableEq α] (h : IsConeTiling v Ω T) {t : Finset α} (ht : t ∈ T)
    {c : α} (hc : c ∈ t) : ∃! t', t' ∈ T ∧ t' ≠ t ∧ t.erase c ⊆ t' := by
  have hli := h.linearIndepOn t ht
  set s := t.erase c
  have hcs : c ∉ s := Finset.notMem_erase _ _
  have hst : insert c s = t := Finset.insert_erase hc
  have hs2 : s.card = 2 := by rw [Finset.card_erase_of_mem hc, h.card_eq t ht]
  set m := ∑ x ∈ s, v x
  have hmsum : m = ∑ x ∈ t, (if x = c then (0 : ℝ) else 1) • v x := by
    rw [← hst, Finset.sum_insert hcs, if_pos rfl, zero_smul, zero_add]
    exact Finset.sum_congr rfl fun x hx => by
      rw [if_neg fun h : x = c => hcs (h ▸ hx), one_smul]
  have hm0 : m ≠ 0 := fun h0 => by
    obtain ⟨x, hx⟩ : s.Nonempty := Finset.card_pos.1 (by omega)
    have := linearIndepOn_finset_iff.1 hli _ (hmsum.symm.trans h0) x (Finset.mem_of_mem_erase hx)
    simp [show x ≠ c from fun h => hcs (h ▸ hx)] at this
  have hmt : m ∈ coneHull v t := ⟨_, fun x _ => ite_nonneg le_rfl zero_le_one, hmsum⟩
  obtain ⟨U, hU, hfin, hUm⟩ := h.exists_nhds_coneHull (h.mem_of_mem_coneHull ht hmt hm0)
  -- a vector just beyond the edge
  obtain ⟨ε, hε, hεU, hεΩ⟩ : ∃ ε > (0 : ℝ), m - ε • v c ∈ U ∧ m - ε • v c ∈ Ω := by
    have hlim : Filter.Tendsto (fun ε : ℝ => m - ε • v c) (𝓝[>] 0) (𝓝 m) := by
      refine Filter.Tendsto.mono_left ?_ nhdsWithin_le_nhds
      exact (Continuous.tendsto' (by fun_prop) 0 m (by simp))
    have hpos : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < ε := self_mem_nhdsWithin
    obtain ⟨ε, hε, h1, h2⟩ := (hpos.and ((hlim.eventually_mem hU).and (hlim.eventually_mem
      (h.isOpen.mem_nhds (h.mem_of_mem_coneHull ht hmt hm0))))).exists
    exact ⟨ε, hε, h1, h2⟩
  obtain ⟨t', ht', hεt'⟩ := h.exists_mem_coneHull _ hεΩ
  have hmt' := hUm t' ht' ⟨_, hεt', hεU⟩
  have hst' : s ⊆ t' := fun x hx => by
    obtain ⟨w', hw', hm'⟩ := hmt'
    exact (h.coord_eq t ht t' ht' _ w' (fun x _ => ite_nonneg le_rfl zero_le_one) hw'
      (hmsum.symm.trans hm') x (Finset.mem_of_mem_erase hx)
      (by simp [show x ≠ c from fun h => hcs (h ▸ hx)])).1
  have hne : t' ≠ t := fun e => by
    subst e
    obtain ⟨w, hw, he⟩ := hεt'
    have h0 : ∑ x ∈ t', ((if x = c then -ε else 1) - w x) • v x = 0 := by
      simp only [sub_smul, Finset.sum_sub_distrib, ← he]
      rw [← hst, Finset.sum_insert hcs, if_pos rfl, neg_smul, sub_eq_zero]
      rw [Finset.sum_congr rfl fun x hx => by
        rw [if_neg fun h : x = c => hcs (h ▸ hx), one_smul]]
      exact (neg_add_eq_sub _ _)
    have := linearIndepOn_finset_iff.1 hli _ h0 c hc
    simp only [if_true] at this
    linarith [hw c hc]
  refine ⟨t', ⟨ht', hne, hst'⟩, fun t₂ ⟨ht₂, hne₂, hst₂⟩ => ?_⟩
  -- both other triangles lie opposite to `c`
  have hspan : ∀ d : α, ∃ γ : α → ℝ, v d = ∑ x ∈ s, γ x • v x + γ c • v c := fun d => by
    have htop : Submodule.span ℝ (v '' (t : Set α)) = ⊤ := by
      rw [Set.image_eq_range]
      refine LinearIndependent.span_eq_top_of_card_eq_finrank' hli ?_
      simp [h.card_eq t ht]
    obtain ⟨γ, hγ⟩ := (Submodule.mem_span_image_finset_iff_exists_fun ℝ).1
      (htop ▸ Submodule.mem_top : v d ∈ Submodule.span ℝ (v '' (t : Set α)))
    refine ⟨fun x => if hx : x ∈ t then γ ⟨x, hx⟩ else 0, ?_⟩
    rw [← hγ, Finset.sum_coe_sort_eq_attach, add_comm,
      ← Finset.sum_insert (f := fun x => (if hx : x ∈ t then γ ⟨x, hx⟩ else 0) • v x) hcs, hst,
      ← Finset.sum_attach t]
    exact Finset.sum_congr rfl fun x _ => by simp [x.2]
  have hdecomp : ∀ t₁ ∈ T, t₁ ≠ t → s ⊆ t₁ → ∃ d ∉ s, insert d s = t₁ ∧
      ∃ γ : α → ℝ, γ c < 0 ∧ v d = ∑ x ∈ s, γ x • v x + γ c • v c := by
    intro t₁ ht₁ hne₁ hs₁
    obtain ⟨d, hd⟩ : ∃ d, t₁ \ s = {d} := Finset.card_eq_one.1
      (by rw [Finset.card_sdiff_of_subset hs₁, h.card_eq t₁ ht₁, hs2])
    have hdt : insert d s = t₁ := by
      rw [Finset.insert_eq, ← hd, Finset.sdiff_union_of_subset hs₁]
    replace hd : d ∉ s := (Finset.mem_sdiff.1 (hd ▸ Finset.mem_singleton_self d)).2
    have hdc : d ≠ c := fun e => hne₁ (by rw [← hdt, e, hst])
    obtain ⟨γ, hγ⟩ := hspan d
    refine ⟨d, hd, hdt, γ, ?_, hγ⟩
    rcases lt_trichotomy (γ c) 0 with hg | hg | hg
    · exact hg
    · exfalso
      have h0 : ∑ x ∈ t₁, (if x = d then (-1 : ℝ) else γ x) • v x = 0 := by
        rw [← hdt, Finset.sum_insert hd, if_pos rfl, Finset.sum_congr rfl fun x hx => by
          rw [if_neg fun h : x = d => hd (h ▸ hx)], hγ, hg, zero_smul, add_zero, neg_one_smul,
          neg_add_cancel]
      have := linearIndepOn_finset_iff.1 (h.linearIndepOn t₁ ht₁) _ h0 d
        (hdt ▸ Finset.mem_insert_self _ _)
      simp at this
    · exact absurd (h.eq_of_same_side hcs hd (hst ▸ ht) (hdt ▸ ht₁) γ hg hγ) hdc
  obtain ⟨d₁, hd₁, e₁, γ₁, hg₁, hv₁⟩ := hdecomp t' ht' hne hst'
  obtain ⟨d₂, hd₂, e₂, γ₂, hg₂, hv₂⟩ := hdecomp t₂ ht₂ hne₂ hst₂
  set r := γ₂ c / γ₁ c
  have := h.eq_of_same_side hd₁ hd₂ (e₁ ▸ ht') (e₂ ▸ ht₂) (fun x => γ₂ x - r * γ₁ x)
    (div_pos_of_neg_of_neg hg₂ hg₁) (by
      rw [hv₁, hv₂, smul_add, Finset.smul_sum, smul_smul, div_mul_cancel₀ _ hg₁.ne,
        ← add_assoc, ← Finset.sum_add_distrib]
      congr 1
      exact Finset.sum_congr rfl fun x _ => by rw [smul_smul, ← add_smul, sub_add_cancel])
  rw [← e₁, ← e₂, this]

end IsConeTiling

end LowDimensionalTopology.Polyhedron
