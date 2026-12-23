/-
The two open sides of a separating bicollared sphere.
-/
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Topology.Connected.Clopen

/-!
# Separating spheres

* `Manifold3.exists_open_sides`: if a bicollared sphere of a connected Hausdorff space has a
  complement that is not connected, then that complement is the union of two disjoint open sets,
  one containing the upper half of the bicollar and the other the lower half.
-/

open Set Metric Topology

namespace Manifold3

/-- A bicollared sphere with disconnected complement in a connected Hausdorff space has two open
sides, each containing one half of the bicollar. -/
theorem exists_open_sides {X : Type*} [TopologicalSpace X] [T2Space X] [PreconnectedSpace X]
    {c : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × ℝ → X} (hc : IsOpenEmbedding c)
    (hsep : ¬ IsPreconnected (range fun v => c (v, 0))ᶜ) :
    ∃ U V : Set X, IsOpen U ∧ IsOpen V ∧ Disjoint U V ∧ U ∪ V = (range fun v => c (v, 0))ᶜ ∧
      (∀ v t, 0 < t → c (v, t) ∈ U) ∧ ∀ v t, t < 0 → c (v, t) ∈ V := by
  have hpre : IsPreconnected (univ : Set (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)) :=
    isPreconnected_iff_preconnectedSpace.1 (isPreconnected_sphere
      (by rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]; norm_num) 0 1)
      |>.isPreconnected_univ
  obtain ⟨v₀⟩ : Nonempty (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    (NormedSpace.sphere_nonempty.2 zero_le_one).to_subtype
  set S := range fun v => c (v, 0) with hS
  have hSc : IsClosed S :=
    (isCompact_range (hc.continuous.comp (continuous_id.prodMk continuous_const))).isClosed
  rw [IsPreconnected] at hsep
  push Not at hsep
  obtain ⟨A, B, hA, hB, hAB, ⟨a, ha⟩, ⟨b, hb⟩, hdisj⟩ := hsep
  have key : ∀ t : ℝ, t ≠ 0 → ∀ v, c (v, t) ∈ Sᶜ := fun t ht v ⟨w, hw⟩ =>
    ht (congrArg Prod.snd (hc.injective hw)).symm
  have half : ∀ J : Set ℝ, IsPreconnected J → (∀ t ∈ J, t ≠ 0) →
      c '' univ ×ˢ J ⊆ A ∩ Sᶜ ∨ c '' univ ×ˢ J ⊆ B ∩ Sᶜ := by
    intro J hJ hJ0
    refine ((hpre.prod hJ).image c hc.continuous.continuousOn).subset_or_subset
      (hA.inter hSc.isOpen_compl) (hB.inter hSc.isOpen_compl) ?_ ?_
    · exact disjoint_left.2 fun x hx hx' => hdisj.subset ⟨hx.2, hx.1, hx'.1⟩
    · rintro _ ⟨⟨v, t⟩, ⟨-, ht⟩, rfl⟩
      exact (hAB (key t (hJ0 t ht) v)).imp (⟨·, key t (hJ0 t ht) v⟩) (⟨·, key t (hJ0 t ht) v⟩)
  -- if both halves lay in one part, that part with the collar would be clopen
  have both : ∀ U V : Set X, IsOpen U → IsOpen V → Disjoint U V → U ∪ V = Sᶜ →
      (∀ v t, t ≠ 0 → c (v, t) ∈ U) → ∀ x, x ∉ V := by
    intro U V hU hV hUV hu hc' x hx
    have hd : Disjoint (U ∪ range c) V := disjoint_left.2 fun y hy hyV => by
      rcases hy with hy | ⟨⟨v, t⟩, rfl⟩
      · exact disjoint_left.1 hUV hy hyV
      · rcases eq_or_ne t 0 with rfl | ht
        · exact hu.subset (Or.inr hyV) ⟨v, rfl⟩
        · exact disjoint_left.1 hUV (hc' v t ht) hyV
    rcases isPreconnected_univ.subset_or_subset (hU.union hc.isOpen_range) hV hd (fun y _ => by
        by_cases hy : y ∈ S
        · obtain ⟨v, rfl⟩ := hy
          exact Or.inl (Or.inr (mem_range_self _))
        · exact (hu.ge hy).imp Or.inl id) with h | h
    · exact disjoint_left.1 hd (h (mem_univ x)) hx
    · exact disjoint_left.1 hd (Or.inr (mem_range_self (v₀, 0))) (h (mem_univ _))
  have hU := hA.inter hSc.isOpen_compl
  have hV := hB.inter hSc.isOpen_compl
  have hd : Disjoint (A ∩ Sᶜ) (B ∩ Sᶜ) :=
    disjoint_left.2 fun x hx hx' => hdisj.subset ⟨hx.2, hx.1, hx'.1⟩
  have hu : A ∩ Sᶜ ∪ B ∩ Sᶜ = Sᶜ := by
    rw [← union_inter_distrib_right, inter_eq_right.2 hAB]
  have hp : ∀ (J : Set ℝ) {U : Set X}, c '' univ ×ˢ J ⊆ U → ∀ v, ∀ t ∈ J, c (v, t) ∈ U :=
    fun J U h v t ht => h ⟨(v, t), ⟨mem_univ _, ht⟩, rfl⟩
  rcases half (Ioi 0) isPreconnected_Ioi (fun t ht => ne_of_gt ht) with h₁ | h₁ <;>
    rcases half (Iio 0) isPreconnected_Iio (fun t ht => ne_of_lt ht) with h₂ | h₂
  · exact absurd ⟨hb.2, hb.1⟩ (both _ _ hU hV hd hu (fun v t ht =>
      ht.lt_or_gt.elim (hp _ h₂ v t) (hp _ h₁ v t)) b)
  · exact ⟨_, _, hU, hV, hd, hu, fun v t => hp _ h₁ v t, fun v t => hp _ h₂ v t⟩
  · exact ⟨_, _, hV, hU, hd.symm, by rw [union_comm, hu], fun v t => hp _ h₁ v t,
      fun v t => hp _ h₂ v t⟩
  · exact absurd ⟨ha.2, ha.1⟩ (both _ _ hV hU hd.symm (by rw [union_comm, hu]) (fun v t ht =>
      ht.lt_or_gt.elim (hp _ h₂ v t) (hp _ h₁ v t)) a)

end Manifold3
