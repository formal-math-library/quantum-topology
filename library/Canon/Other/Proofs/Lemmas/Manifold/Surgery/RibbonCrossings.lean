import Canon.Other.Proofs.Lemmas.Manifold.Surgery.FieldDegree.Sweep

/-!
# The sweeps of segments as crossings with ribbons

Let a chain be a combination of ribbons and a chain off all segments between the points of
incident faces. Then its sweeps along the segments are the same combination of the crossings with
each ribbon, which add on squares of incidences and vanish where the segment misses the ribbon.

## Main results

* `Canon.FieldDegree.sweepDegree_sum_zsmul`
* `Canon.FieldDegree.exists_crossings`
-/

noncomputable section

open Set

namespace Canon.FieldDegree

/-- The sweep along edges is linear in chains with boundary off the edges. -/
theorem sweepDegree_sum_zsmul {A K : Set (EuclideanSpace ℝ (Fin 3))}
    {η : singularChains (EuclideanSpace ℝ (Fin 3)) 1}
    (hη : η ∈ chainsOf (IsSweepEdge A K)) {ι : Type*} [Fintype ι] (n : ι → ℤ)
    {R : ι → singularChains (EuclideanSpace ℝ (Fin 3)) 2} (hR : ∀ l, R l ∈ chainsWithin A 2)
    (hRK : ∀ l, singularBoundary (EuclideanSpace ℝ (Fin 3)) 1 (R l) ∈ chainsWithin K 1) :
    sweepDegree (∑ l, n l • R l) η = ∑ l, n l * sweepDegree (R l) η := by
  let P : AddSubgroup (singularChains (EuclideanSpace ℝ (Fin 3)) 2) :=
    chainsWithin A 2 ⊓ (chainsWithin K 1).comap (singularBoundary (EuclideanSpace ℝ (Fin 3)) 1)
  let φ : P →+ ℤ := AddMonoidHom.mk' (fun S => sweepDegree S.1 η) fun S S' =>
    sweepDegree_add_left S.2.1 S.2.2 S'.2.1 S'.2.2 hη
  calc sweepDegree (∑ l, n l • R l) η = φ (∑ l, n l • ⟨R l, hR l, hRK l⟩) := by
        show sweepDegree _ η = sweepDegree (P.subtype _) η
        rw [map_sum]
        rfl
    _ = ∑ l, n l * φ ⟨R l, hR l, hRK l⟩ := by
      rw [map_sum]
      exact Finset.sum_congr rfl fun l _ => (map_zsmul φ _ _).trans (smul_eq_mul _ _)
    _ = _ := rfl

/-- The sweeps of segments of a combination of ribbons and a chain that they avoid are that
combination of crossings, which add on squares and vanish where a segment misses the ribbon. -/
theorem exists_crossings {σ ι : Type*} [Fintype ι] {N : ℕ} (d : σ → σ → ℤ)
    (p : ι → σ → Prop) (e : σ → σ → SingularSimplex (EuclideanSpace ℝ (Fin 3)) 1)
        {A : ι → Set (EuclideanSpace ℝ (Fin 3))} {A₀ : Fin N → Set (EuclideanSpace ℝ (Fin 3))}
    {V : Set (EuclideanSpace ℝ (Fin 3))} {R : ι → singularChains (EuclideanSpace ℝ (Fin 3)) 2}
        (hR : ∀ l, R l ∈ chainsWithin (A l) 2)
    (hRV : ∀ l, singularBoundary (EuclideanSpace ℝ (Fin 3)) 1 (R l) ∈ chainsWithin V 1)
    {S₀ : Fin N → singularChains (EuclideanSpace ℝ (Fin 3)) 2}
        (hS₀ : ∀ i, S₀ i ∈ chainsWithin (A₀ i) 2)
    (hS₀V : ∀ i, singularBoundary (EuclideanSpace ℝ (Fin 3)) 1 (S₀ i) ∈ chainsWithin V 1)
    (he : ∀ r s, d r s ≠ 0 → (∀ t, e r s t ∉ V) ∧ (∀ l, e r s (stdSimplex.vertex 0) ∉ A l ∧
      e r s (stdSimplex.vertex 1) ∉ A l) ∧ ∀ i t, e r s t ∉ A₀ i)
    (hmiss : ∀ l r s, d r s ≠ 0 → (p l r ↔ p l s) → ∀ t, e r s t ∉ A l)
    (htri : ∀ r t s, d r t ≠ 0 → d t s ≠ 0 → ∃ w : SingularSimplex (EuclideanSpace ℝ (Fin 3)) 2,
      w.face 2 = e r t ∧ w.face 0 = e t s ∧ w.face 1 = e r s ∧
        (∀ j l, w (stdSimplex.vertex j) ∉ A l) ∧ ∀ x, w x ∉ V)
    (n : ι → Fin N → ℤ) :
    ∃ χ : ι → σ → σ → ℤ,
      (∀ l r t t' s, d r t ≠ 0 → d t s ≠ 0 → d r t' ≠ 0 → d t' s ≠ 0 →
        χ l r t + χ l t s = χ l r t' + χ l t' s) ∧
      (∀ l r s, d r s ≠ 0 → (p l r ↔ p l s) → χ l r s = 0) ∧
      ∀ r s, d r s ≠ 0 → ∀ i, sweepDegree (∑ l, n l i • R l + S₀ i) (e r s).toChain =
        (∑ l, χ l r s • n l) i := by
  refine ⟨fun l r s => sweepDegree (R l) (e r s).toChain, fun l r t t' s h₁ h₂ h₃ h₄ => ?_,
    fun l r s h hp => ?_, fun r s h i => ?_⟩
  · have key : ∀ t, d r t ≠ 0 → d t s ≠ 0 → sweepDegree (R l) (e r t).toChain +
        sweepDegree (R l) (e t s).toChain = sweepDegree (R l) (e r s).toChain := fun t h₁ h₂ => by
      obtain ⟨w, hw₂, hw₀, hw₁, hwA, hwV⟩ := htri r t s h₁ h₂
      have h0 := sweepDegree_boundary (hR l) (hRV l) (w := w.toChain)
        (toChain_mem_chainsOf ⟨fun j => hwA j l, hwV⟩)
      rw [singularBoundary_toChain, Fin.sum_univ_three, hw₀, hw₁, hw₂] at h0
      simp only [Fin.val_zero, Fin.val_one, Fin.val_two, map_add, map_zsmul] at h0
      norm_num [← sub_eq_add_neg, -sweepDegree_toChain] at h0
      linarith
    rw [key t h₁ h₂, key t' h₃ h₄]
  · exact sweepDegree_eq_zero_of_avoid (A := ∅) (chainsWithin_mono subset_union_left (hR l))
      (toChain_mem_chainsOf (P := IsSweepEdge ∅ (A l ∪ V))
        ⟨id, id, fun t ht => ht.elim (hmiss l r s h hp t) ((he r s h).1 t)⟩)
  · obtain ⟨hV, hA, hA₀⟩ := he r s h
    have hη : (e r s).toChain ∈ chainsOf (IsSweepEdge ((⋃ l, A l) ∪ A₀ i) V) :=
      toChain_mem_chainsOf ⟨fun h0 => h0.elim (fun h0 => (mem_iUnion.1 h0).elim fun l => (hA l).1)
          (hA₀ i _), fun h0 => h0.elim (fun h0 => (mem_iUnion.1 h0).elim fun l => (hA l).2)
          (hA₀ i _), hV⟩
    have hR' : ∀ l, R l ∈ chainsWithin ((⋃ l, A l) ∪ A₀ i) 2 := fun l =>
      chainsWithin_mono ((subset_iUnion A l).trans subset_union_left) (hR l)
    rw [sweepDegree_add_left (sum_mem fun l _ => zsmul_mem (hR' l) _)
        (by
          rw [map_sum]
          exact sum_mem fun l _ => (map_zsmul (singularBoundary (EuclideanSpace ℝ (Fin 3)) 1) _
              _).symm ▸
            zsmul_mem (hRV l) _)
        (chainsWithin_mono subset_union_right (hS₀ i)) (hS₀V i) hη,
      sweepDegree_sum_zsmul hη _ hR' hRV,
      sweepDegree_eq_zero_of_avoid (A := ∅) (chainsWithin_mono subset_union_left (hS₀ i))
        (toChain_mem_chainsOf (P := IsSweepEdge ∅ (A₀ i ∪ V))
          ⟨id, id, fun t ht => ht.elim (hA₀ i t) (hV t)⟩), add_zero, Finset.sum_apply]
    exact Finset.sum_congr rfl fun l _ => mul_comm _ _

end Canon.FieldDegree
