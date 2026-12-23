/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.FurtherTheory.GraphHQFT.Gluing.Isomorphism

/-!
# The framing along the arcs of a ribbon graph

## Main definitions

* `Supplements.GraphHQFT.framing`: the tangent vectors in the direction of the framing.

## Main results

* `Supplements.GraphHQFT.eventually_exists_line`: near the end of an arc the graph consists of the
  points of a curve that runs along the arc from this end.
-/

open Set Topology Filter Function RibbonGraphB
open scoped Manifold ContDiff

noncomputable section

namespace Supplements.GraphHQFT

open FurtherTheory.GraphHQFT (RibbonGraph IsThick velocity within)
open FieldTheoryResults.SurgeryHQFT (box)

variable {V W : HQFT.Cobordism.{0} 2} {Γ : RibbonGraph V}

/-- The tangent vectors at `w` in the direction of the framing of an arc through `w`. -/
def framing (Γ : RibbonGraph V) (w : V.W) : Set (EuclideanSpace ℝ (Fin (2 + 1))) :=
  {v | v ≠ 0 ∧ ∃ r, ∃ t ∈ Icc (0 : ℝ) 1, Γ.arc r (1 / 2, t, 0) = w ∧
    SameRay ℝ (velocity fun z => Γ.arc r (1 / 2, t, z)) v}

/-- The points of the middle line of a box. -/
theorem mem_box {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : ((1 / 2, t, 0) : ℝ × ℝ × ℝ) ∈ box :=
  ⟨by norm_num, ht, by norm_num⟩

theorem mem_framing_arc {r : Fin Γ.arcs} {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    {v : EuclideanSpace ℝ (Fin (2 + 1))} : v ∈ framing Γ (Γ.arc r (1 / 2, t, 0)) ↔
      v ≠ 0 ∧ SameRay ℝ (velocity fun z => Γ.arc r (1 / 2, t, z)) v := by
  refine ⟨fun ⟨hv, r', t', ht', he, hr⟩ => ⟨hv, ?_⟩, fun ⟨hv, hr⟩ => ⟨hv, r, t, ht, rfl, hr⟩⟩
  obtain rfl : r' = r := by_contra fun hn => disjoint_left.1 (Γ.arc_disjoint _ _ hn)
    (mem_image_of_mem _ (mem_box ht')) (he ▸ mem_image_of_mem _ (mem_box ht))
  obtain rfl : t' = t := congrArg (fun p : ℝ × ℝ × ℝ => p.2.1)
    (Γ.injOn_thick (.inl r') (mem_box ht') (mem_box ht) he)
  exact hr

/-- **Near the end of an arc** the arcs of the graph consist of the points of a curve that runs
along this arc from its end. -/
theorem eventually_exists_line {j : V.W → W.W} (hj : Continuous j) (hji : Injective j)
    {r : Fin Γ.arcs} {e : Bool} {d : ℝ → W.W} {S : Set ℝ} (hS : IsPreconnected S)
    (hd : ContinuousOn d S)
    (hl : ∀ u ∈ S, ∃ t ∈ Icc (0 : ℝ) 1, j (Γ.arc r (1 / 2, t, 0)) = d u)
    {u₀ u₁ : ℝ} (h₀ : u₀ ∈ S) (h₁ : u₁ ∈ S) (hne : d u₁ ≠ d u₀)
    (he : j (Γ.arc r (1 / 2, level e, 0)) = d u₀) :
    ∀ᶠ w in 𝓝 (Γ.arc r (1 / 2, level e, 0)), ∀ r', ∀ t ∈ Icc (0 : ℝ) 1,
      Γ.arc r' (1 / 2, t, 0) = w → ∃ u ∈ S, j w = d u := by
  let γ : Fin Γ.arcs → unitInterval → V.W := fun r t => Γ.arc r (1 / 2, (t : ℝ), 0)
  have hγ : ∀ r, Continuous (γ r) := fun r => (Γ.continuousOn_thick (.inl r)).comp_continuous
    (f := fun t : unitInterval => (1 / 2, (t : ℝ), 0)) (by fun_prop) fun t => mem_box t.2
  have hγi : Injective (γ r) := fun t t' h => Subtype.ext (congrArg (fun p : ℝ × ℝ × ℝ => p.2.1)
    (Γ.injOn_thick (.inl r) (mem_box t.2) (mem_box t'.2) h))
  let t₀ : unitInterval := ⟨level e, RibbonGraph.level_mem e⟩
  set K : Set unitInterval := (j ∘ γ r) ⁻¹' (d '' S)
  have hK : IsPreconnected K := (hS.image d hd).preimage_of_isClosedMap (hji.comp hγi)
    (hj.comp (hγ r)).isClosedMap (by
      rintro _ ⟨u, hu, rfl⟩
      obtain ⟨t, ht, h⟩ := hl u hu
      exact ⟨⟨t, ht⟩, h⟩)
  have ht₀ : t₀ ∈ K := ⟨u₀, h₀, he.symm⟩
  obtain ⟨t₁, ht₁, hne'⟩ : ∃ t₁ ∈ K, t₁ ≠ t₀ := by
    obtain ⟨t, ht, h⟩ := hl u₁ h₁
    exact ⟨⟨t, ht⟩, ⟨u₁, h₁, h.symm⟩,
      fun h' => hne (h.symm.trans ((congrArg (j ∘ γ r) h').trans he))⟩
  have hKn : K ∈ 𝓝 t₀ := by
    have ho := hK.ordConnected
    cases e
    · have h₂ : t₀ = 0 := rfl
      rw [h₂] at hne' ht₀ ⊢
      filter_upwards [Iio_mem_nhds (unitInterval.pos_iff_ne_zero.2 hne')] with t ht
      exact ho.out ht₀ ht₁ ⟨t.2.1, le_of_lt ht⟩
    · have h₂ : t₀ = 1 := rfl
      rw [h₂] at hne' ht₀ ⊢
      filter_upwards [Ioi_mem_nhds (unitInterval.lt_one_iff_ne_one.2 hne')] with t ht
      exact ho.out ht₁ ht₀ ⟨le_of_lt ht, t.2.2⟩
  have h₂ : ∀ r', ∀ᶠ w in 𝓝 (γ r t₀), r' ≠ r → w ∉ range (γ r') := fun r' => by
    by_cases h : r' = r
    · exact .of_forall fun _ h' => (h' h).elim
    · refine mem_of_superset ((isCompact_range (hγ r')).isClosed.isOpen_compl.mem_nhds ?_)
        fun w hw _ => hw
      rintro ⟨t, ht⟩
      exact (Γ.arc_disjoint _ _ h).ne_of_mem (mem_image_of_mem _ (mem_box t.2))
        (mem_image_of_mem _ (mem_box t₀.2)) ht
  have h₃ : (γ r '' (interior K)ᶜ)ᶜ ∈ 𝓝 (γ r t₀) := by
    refine (isOpen_interior.isClosed_compl.isCompact.image (hγ r)).isClosed.isOpen_compl.mem_nhds ?_
    rintro ⟨t, ht, h⟩
    exact ht (hγi h ▸ mem_interior_iff_mem_nhds.2 hKn)
  filter_upwards [eventually_all.2 h₂, h₃] with w h₂ h₃ r' t ht h
  obtain rfl : r' = r := by_contra fun hn => h₂ r' hn ⟨⟨t, ht⟩, h⟩
  obtain ⟨u, hu, h'⟩ := interior_subset (by_contra fun hn => h₃ ⟨⟨t, ht⟩, hn, h⟩)
  exact ⟨u, hu, (congrArg j h).symm.trans h'.symm⟩

end Supplements.GraphHQFT
