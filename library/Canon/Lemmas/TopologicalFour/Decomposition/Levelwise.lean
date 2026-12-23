/-
Nested decompositions placed in a closed set of levels of a product.
-/
import Canon.Lemmas.TopologicalFour.Decomposition.Nested
import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Topology.UrysohnsLemma

/-!
# Nested decompositions on a closed set of levels

In a product `X × L` the decomposition by nested stages of `X` is placed in each level of a closed
set `C` of `L`, every other point being an element by itself.  If the deep stages can be made
small by isotopies supported in earlier stages, then this decomposition meets Bing's condition by
homeomorphisms that preserve the levels and are supported near `C` in any given stage: the
isotopy is run to a time that falls to zero away from `C`.

* `TopologicalFour.exists_metric_quotient_of_levels`: the decomposition space;
* `TopologicalFour.exists_homeomorph_shrink_of_levels`: Bing's condition.
-/

open Metric Set

namespace TopologicalFour

universe u

variable {X L : Type u} [MetricSpace X] [CompactSpace X] [MetricSpace L] [CompactSpace L]
  {T : ℕ → Set X} {C : Set L}

omit [CompactSpace L] in
/-- Sharing, in one of the given levels, a component of a given stage is a closed relation. -/
theorem isClosed_rel_level {S : Set X} (hS : IsClosed S) {K : Set L} (hK : IsClosed K) :
    IsClosed {pq : (X × L) × (X × L) | pq.1.2 = pq.2.2 ∧ pq.1.2 ∈ K ∧ pq.1.1 ∈ S ∧
      pq.2.1 ∈ connectedComponentIn S pq.1.1} :=
  (isClosed_eq (continuous_snd.comp continuous_fst) (continuous_snd.comp continuous_snd)).inter
    ((hK.preimage (continuous_snd.comp continuous_fst)).inter
      ((isClosed_rel_componentIn hS.isCompact).preimage
        ((continuous_fst.comp continuous_fst).prodMk (continuous_fst.comp continuous_snd))))

/-- The space of the decomposition by nested stages in each level of a closed set: two points are
identified exactly when they are equal or lie in one such level and share a component of every
stage. -/
theorem exists_metric_quotient_of_levels (hT : ∀ k, IsClosed (T k)) (hC : IsClosed C) :
    ∃ (Y : Type u) (_ : MetricSpace Y) (_ : CompactSpace Y) (f : X × L → Y),
      Continuous f ∧ Function.Surjective f ∧ ∀ p q, f p = f q ↔ p = q ∨
        ∀ k, p.2 = q.2 ∧ p.2 ∈ C ∧ p.1 ∈ T k ∧ q.1 ∈ connectedComponentIn (T k) p.1 := by
  let R : X × L → X × L → Prop := fun p q => p = q ∨
    ∀ k, p.2 = q.2 ∧ p.2 ∈ C ∧ p.1 ∈ T k ∧ q.1 ∈ connectedComponentIn (T k) p.1
  have hsymm : ∀ {p q}, R p q → R q p := fun {p q} h => h.imp Eq.symm fun h k => by
    obtain ⟨h1, h2, h3, h4⟩ := h k
    exact ⟨h1.symm, h1 ▸ h2, connectedComponentIn_subset _ _ h4,
      by rw [← connectedComponentIn_eq h4]; exact mem_connectedComponentIn h3⟩
  have htrans : ∀ {p q z}, R p q → R q z → R p z := fun {p q z} h h' => by
    rcases h with rfl | h
    · exact h'
    rcases h' with rfl | h'
    · exact Or.inr h
    exact Or.inr fun k => ⟨(h k).1.trans (h' k).1, (h k).2.1, (h k).2.2.1, by
      rw [connectedComponentIn_eq (h k).2.2.2]; exact (h' k).2.2.2⟩
  let r : Setoid (X × L) := ⟨R, fun _ => Or.inl rfl, hsymm, htrans⟩
  refine exists_metric_quotient r ?_
  have : {pq : (X × L) × (X × L) | r pq.1 pq.2} = {pq | pq.1 = pq.2} ∪
      ⋂ k, {pq | pq.1.2 = pq.2.2 ∧ pq.1.2 ∈ C ∧ pq.1.1 ∈ T k ∧
        pq.2.1 ∈ connectedComponentIn (T k) pq.1.1} := by
    ext pq
    simp only [mem_ofPred_eq, mem_union, mem_iInter]
    exact Iff.rfl
  rw [this]
  exact (isClosed_eq continuous_fst continuous_snd).union
    (isClosed_iInter fun k => isClosed_rel_level (hT k) hC)

/-- Bing's condition for nested stages on a closed set of levels: if for every stage and bound
some isotopy supported in the stage makes all components of a deeper stage smaller than the
bound, then a map with those components in the levels of `C` for fibres can be shrunk by
level-preserving homeomorphisms supported in any given stage over any neighbourhood of `C`. -/
theorem exists_homeomorph_shrink_of_levels {Y : Type*} [MetricSpace Y] (hT : ∀ k, IsClosed (T k))
    (hanti : Antitone T) (hC : IsClosed C) {f : X × L → Y} (hf : Continuous f)
    (hfib : ∀ p q, f p = f q ↔ p = q ∨
      ∀ k, p.2 = q.2 ∧ p.2 ∈ C ∧ p.1 ∈ T k ∧ q.1 ∈ connectedComponentIn (T k) p.1)
    (hsh : ∀ k, ∀ ε > 0, ∃ H : unitInterval → X → X,
      Continuous (fun p : unitInterval × X => H p.1 p.2) ∧ (∀ s, Function.Bijective (H s)) ∧
      H 0 = id ∧ (∀ s x, x ∉ T k → H s x = x) ∧
      ∃ m, ∀ x ∈ T m, diam (H 1 '' connectedComponentIn (T m) x) < ε)
    (k₀ : ℕ) {W : Set L} (hW : IsOpen W) (hCW : C ⊆ W) {ε : ℝ} (hε : 0 < ε) :
    ∃ h : X × L ≃ₜ X × L, (∀ p, p.1 ∉ T k₀ ∨ p.2 ∉ W → h p = p) ∧ (∀ p, (h p).2 = p.2) ∧
      (∀ p, dist (f (h p)) (f p) < ε) ∧ ∀ y, diam (h '' (f ⁻¹' {y})) < ε := by
  obtain ⟨j, hj⟩ := exists_forall_dist_lt_of_antitone hf
    (R := fun j => {pq | pq.1.2 = pq.2.2 ∧ pq.1.2 ∈ cthickening (1 / ((j : ℝ) + 1)) C ∧
      pq.1.1 ∈ T j ∧ pq.2.1 ∈ connectedComponentIn (T j) pq.1.1})
    (fun j => isClosed_rel_level (hT j) isClosed_cthickening)
    (fun i j hij pq hp => ⟨hp.1, cthickening_mono (Nat.one_div_le_one_div hij) _ hp.2.1,
      hanti hij hp.2.2.1, connectedComponentIn_mono _ (hanti hij) hp.2.2.2⟩)
    (fun pq hp => (hfib _ _).2 (Or.inr fun k => ⟨(hp k).1, by
      rw [← hC.closure_eq, closure_eq_iInter_cthickening C, mem_iInter₂]
      intro δ hδ
      obtain ⟨i, hi⟩ := exists_nat_one_div_lt hδ
      exact cthickening_mono hi.le _ (hp i).2.1, (hp k).2.2⟩)) hε
  obtain ⟨H, hH, hbij, h0, hfix, m, hm⟩ := hsh (max j k₀) ε hε
  set V := thickening (1 / ((j : ℝ) + 1)) C ∩ W with hV
  obtain ⟨φ, hφ0, hφ1, hφI⟩ := exists_continuous_zero_one_of_isClosed
    (isOpen_thickening.inter hW : IsOpen V).isClosed_compl hC (disjoint_left.2 fun t ht htC =>
      ht ⟨self_subset_thickening (by positivity) _ htC, hCW htC⟩)
  let τ : L → unitInterval := fun t => ⟨φ t, hφI t⟩
  have hτ : Continuous τ := φ.continuous.subtype_mk _
  have hτ0 : ∀ t ∉ V, τ t = 0 := fun t ht => Subtype.ext (hφ0 ht)
  have hτ1 : ∀ t ∈ C, τ t = 1 := fun t ht => Subtype.ext (hφ1 ht)
  let e : X × L ≃ X × L := Equiv.ofBijective (fun p => (H (τ p.2) p.1, p.2))
    ⟨fun p q e => by
      obtain ⟨e1, e2⟩ := Prod.mk.inj e
      rw [e2] at e1
      exact Prod.ext ((hbij _).1 e1) e2, fun p => by
      obtain ⟨x, hx⟩ := (hbij (τ p.2)).2 p.1
      exact ⟨(x, p.2), Prod.ext hx rfl⟩⟩
  have he : Continuous e :=
    (hH.comp ((hτ.comp continuous_snd).prodMk continuous_fst)).prodMk continuous_snd
  have hstay : ∀ p : X × L, p.1 ∉ T (max j k₀) ∨ p.2 ∉ V → e p = p := by
    rintro p (hp | hp) <;> change (H (τ p.2) p.1, p.2) = p
    · rw [hfix _ _ hp]
    · rw [hτ0 _ hp, h0, id]
  refine ⟨he.homeoOfEquivCompactToT2, fun p hp => hstay p (hp.imp
    (fun h h' => h (hanti (le_max_right _ _) h')) fun h h' => h h'.2), fun p => rfl,
    fun p => ?_, fun y => ?_⟩
  · change dist (f (e p)) (f p) < ε
    by_cases hp : p.1 ∈ T (max j k₀) ∧ p.2 ∈ V
    · rw [dist_comm]
      exact hj (p, e p) ⟨rfl, thickening_subset_cthickening _ _ hp.2.1,
        hanti (le_max_left _ _) hp.1, connectedComponentIn_mono _ (hanti (le_max_left _ _))
          (apply_mem_connectedComponentIn_of_isotopy hH (fun s => (hbij s).1) h0 hfix hp.1 _)⟩
    · simpa [hstay p (not_and_or.1 hp)] using hε
  · change diam (e '' (f ⁻¹' {y})) < ε
    by_cases hy : (e '' (f ⁻¹' {y})).Subsingleton
    · rwa [diam_subsingleton hy]
    obtain ⟨-, ⟨a, ha, rfl⟩, -, ⟨b, hb, rfl⟩, hab⟩ := not_subsingleton_iff.1 hy
    have hab' := ((hfib a b).1 ((mem_singleton_iff.1 ha).trans hb.symm)).resolve_left
      fun e => hab (e ▸ rfl)
    have hsub : e '' (f ⁻¹' {y}) ⊆
        (H 1 '' connectedComponentIn (T m) a.1) ×ˢ ({a.2} : Set L) := by
      rintro - ⟨z, hz, rfl⟩
      have h2 : z.1 ∈ connectedComponentIn (T m) a.1 ∧ z.2 = a.2 := by
        rcases (hfib a z).1 ((mem_singleton_iff.1 ha).trans (mem_singleton_iff.1 hz).symm) with e | e
        · exact e ▸ ⟨mem_connectedComponentIn (hab' m).2.2.1, rfl⟩
        · exact ⟨(e m).2.2.2, (e m).1.symm⟩
      refine ⟨⟨z.1, h2.1, ?_⟩, h2.2⟩
      change H 1 z.1 = H (τ z.2) z.1
      rw [h2.2, hτ1 _ (hab' m).2.1]
    refine lt_of_le_of_lt (diam_le_of_forall_dist_le diam_nonneg ?_) (hm a.1 (hab' m).2.2.1)
    intro p hp q hq
    obtain ⟨hp1, hp2⟩ := hsub hp
    obtain ⟨hq1, hq2⟩ := hsub hq
    rw [Prod.dist_eq, mem_singleton_iff.1 hp2, mem_singleton_iff.1 hq2, dist_self,
      max_eq_left dist_nonneg]
    exact dist_le_diam_of_mem (Bornology.IsBounded.all _) hp1 hq1

end TopologicalFour
