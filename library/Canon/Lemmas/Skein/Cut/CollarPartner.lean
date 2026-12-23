/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.Cut.Local
import Canon.Lemmas.Skein.Cut.States
import Canon.Lemmas.Skein.Wall.WallChart
import Canon.Lemmas.Skein.Wall.WallDisc
import Canon.Lemmas.Skein.Wall.StrandParam
import Canon.Lemmas.Skein.TangleStates
import Canon.Lemmas.Skein.Height

/-!
# The partner of an end over the wall

Let `j : S₁ → S` cut the surface `S` along the wall `W`, and let a tangle of the cut surface
sweep out the preimage of a set `B` of `S × ℝ`.  An end of this tangle over the wall is a
vertical segment over a boundary point `x` of `S₁`.  The wall point `j x` has a second preimage
`x'`, and the vertical segment over `x'` with the same heights consists of boundary points of the
tangle: it is an end of the tangle as well, the *partner* of the given end.  Near the common
image of the two ends the set `B` consists of the images of the parts of the two rectangles next
to these ends.

## Main results

* `Skein.IsWallCut.exists_ne_of_mem_wall`: a point of the cut surface over the wall is one of
  two points with the same image.
* `Skein.IsWallCut.exists_partner_endSegment`: the partner of an end over the wall, and the
  neighbourhood of the common image of the two ends in which `B` is the image of the two end
  parts.
-/

open scoped Manifold ContDiff Topology
open Set Function

namespace Skein

universe u

variable {S₁ S : Type u} [TopologicalSpace S₁] [ChartedSpace (EuclideanHalfSpace 2) S₁]
  [IsManifold (𝓡∂ 2) ∞ S₁] [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S]
  {o₁ : Manifold.Orientation (𝓡∂ 2) S₁} {o : Manifold.Orientation (𝓡∂ 2) S}
  {j : S₁ → S} {W : Set S}

/-- **Two points over a wall point.**  A point of the cut surface whose image lies on the wall
is one of two different points with this image. -/
theorem IsWallCut.exists_ne_of_mem_wall (h : IsWallCut o₁ o j W) {x : S₁} (hx : j x ∈ W) :
    ∃ x' : S₁, x' ≠ x ∧ j x' = j x := by
  have hE : Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2 := by simp
  obtain ⟨ec, ψ, hψ, hsrc⟩ := h.isWallCurve.exists_isWallChart hE o (j x) hx
  obtain ⟨g, -, hg, -, -⟩ := h.isCutMap.exists_section
  have hb : ec (j x) 0 = 0 := (hψ.mem_wall_iff (j x) hsrc).1 hx
  obtain ⟨y₁, y₂, hne, hy₁, hy₂, -, -⟩ :=
    h.isCutMap.exists_tendsto_of_wall hψ.isOrientedWallDisc hg hb
  rw [ec.left_inv hsrc] at hy₁ hy₂
  by_cases h1 : y₁ = x
  · exact ⟨y₂, fun h2 => hne (h1.trans h2.symm), hy₂⟩
  · exact ⟨y₁, h1, hy₁⟩

/-- The distance from an end is a continuous function of the parameter. -/
theorem KRel.continuous_fromEnd (e : Bool) : Continuous (KRel.fromEnd e) := by
  cases e
  · exact continuous_id
  · exact continuous_const.sub continuous_id

/-- **The partner of an end over the wall.**  Let `j` cut the surface `S` along the wall `W`, let
the tangle `(c₁, a₁)` of the cut surface sweep out the preimage of the set `B`, and let the end
`e` of a rectangle of this tangle lie over the wall.  Then there is an end `e'` over the other
point of the cut surface above the same wall point, the two ends have the same image, and for
every `δ > 0` the common image has an open neighbourhood `N` such that every point of `B` in `N`
is the image of a point of one of the two rectangles at a distance less than `δ` from the end
`e`, respectively `e'`. -/
theorem IsWallCut.exists_partner_endSegment [T2Space S₁] (h : IsWallCut o₁ o j W) {n₁ m₁ : ℕ}
    {c₁ : Fin n₁ → ℝ × ℝ → S₁ × ℝ} {a₁ : Fin m₁ → ℝ × ℝ → S₁ × ℝ}
    (h₁ : IsTangleParam (𝓡∂ 2) ((𝓡∂ 2).boundary S₁) c₁ a₁) {B : Set (S × ℝ)}
    (hset : bandSystemSet c₁ a₁ = Prod.map j id ⁻¹' B) (e : Fin m₁ × Bool)
    (he : j (a₁ e.1 (endParam e.2, 0)).1 ∈ W) :
    ∃ e' : Fin m₁ × Bool, (a₁ e'.1 (endParam e'.2, 0)).1 ≠ (a₁ e.1 (endParam e.2, 0)).1 ∧
      j (a₁ e'.1 (endParam e'.2, 0)).1 = j (a₁ e.1 (endParam e.2, 0)).1 ∧
      Prod.map j id '' endSegment a₁ e' = Prod.map j id '' endSegment a₁ e ∧
      ∀ δ > 0, ∃ N : Set (S × ℝ), IsOpen N ∧ Prod.map j id '' endSegment a₁ e ⊆ N ∧
        ∀ q ∈ N ∩ B, ∃ t ∈ Ico (0 : ℝ) δ, ∃ s ∈ Icc (-1 : ℝ) 1,
          ((KRel.fromEnd e.2 t, s) ∈ bandRect ∧
            q = Prod.map j id (a₁ e.1 (KRel.fromEnd e.2 t, s))) ∨
          ((KRel.fromEnd e'.2 t, s) ∈ bandRect ∧
            q = Prod.map j id (a₁ e'.1 (KRel.fromEnd e'.2 t, s))) := by
  have hj := h.isCutMap
  have hT2 : T2Space S := hj.t2Space
  set x : S₁ := (a₁ e.1 (endParam e.2, 0)).1 with hx
  obtain ⟨x', hne, hx'⟩ := h.exists_ne_of_mem_wall he
  -- the vertical segment over a second point above the wall consists of boundary points
  have key : ∀ (y y' : S₁), j y' = j y → j y ∈ W → ∀ e₀ : Fin m₁ × Bool,
      (a₁ e₀.1 (endParam e₀.2, 0)).1 = y →
      (fun p : S₁ × ℝ => (y', p.2)) '' endSegment a₁ e₀ ⊆
        bandSystemSet c₁ a₁ ∩ ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)).boundary (S₁ × ℝ) := by
    rintro y y' hyy hyW e₀ he₀ _ ⟨p, hp, rfl⟩
    have hp1 : p.1 = y := (h₁.fst_eq_of_mem_endSegment hp).trans he₀
    have hpB : Prod.map j id p ∈ B := by
      have := (h₁.endSegment_subset e₀ hp).1
      rwa [hset] at this
    refine ⟨?_, Height.mem_boundary_prod_real_iff.2 ((hj.mem_wall_iff y').1 (hyy ▸ hyW)).1⟩
    rw [hset]
    change Prod.map j id (y', p.2) ∈ B
    have : Prod.map j id (y', p.2) = Prod.map j id p := by
      ext
      · simp [hyy, hp1]
      · rfl
    rwa [this]
  have hcont : ∀ y : S₁, Continuous fun p : S₁ × ℝ => (y, p.2) := fun y => by fun_prop
  set p₀ : S₁ × ℝ := a₁ e.1 (endParam e.2, 0) with hp₀
  have hp₀e : p₀ ∈ endSegment a₁ e := ⟨0, ⟨by norm_num, by norm_num⟩, rfl⟩
  -- the segment over `x'` lies in one end
  have hV' := key x x' hx' he e rfl
  have hp₀' : (x', p₀.2) ∈ (fun p : S₁ × ℝ => (x', p.2)) '' endSegment a₁ e := ⟨p₀, hp₀e, rfl⟩
  obtain ⟨e', he'⟩ := h₁.exists_mem_endSegment (hV' hp₀').1 (hV' hp₀').2
  have hV'e' := h₁.subset_endSegment_of_isPreconnected
    ((h₁.isPreconnected_endSegment e).image _ (hcont x').continuousOn) hV' hp₀' he'
  have hx'e' : (a₁ e'.1 (endParam e'.2, 0)).1 = x' := (h₁.fst_eq_of_mem_endSegment he').symm
  -- and back
  have hV := key x' x hx'.symm (hx' ▸ he) e' hx'e'
  have hp₀V : p₀ ∈ (fun p : S₁ × ℝ => (x, p.2)) '' endSegment a₁ e' := ⟨(x', p₀.2), he', rfl⟩
  have hVe := h₁.subset_endSegment_of_isPreconnected
    ((h₁.isPreconnected_endSegment e').image _ (hcont x).continuousOn) hV hp₀V hp₀e
  have himg : Prod.map j id '' endSegment a₁ e' = Prod.map j id '' endSegment a₁ e := by
    apply Subset.antisymm
    · rintro _ ⟨p, hp, rfl⟩
      refine ⟨(x, p.2), hVe ⟨p, hp, rfl⟩, ?_⟩
      have hp1 : p.1 = x' := (h₁.fst_eq_of_mem_endSegment hp).trans hx'e'
      ext
      · simp [hp1, hx']
      · rfl
    · rintro _ ⟨p, hp, rfl⟩
      refine ⟨(x', p.2), hV'e' ⟨p, hp, rfl⟩, ?_⟩
      have hp1 : p.1 = x := h₁.fst_eq_of_mem_endSegment hp
      ext
      · simp [hp1, hx']
      · rfl
  refine ⟨e', hx'e'.trans_ne hne, (congrArg j hx'e').trans hx', himg, fun δ hδ => ?_⟩
  -- the parts of the rectangles at a distance at least `δ` from the two ends
  set R : Fin m₁ → Set (ℝ × ℝ) := fun k => {p | p ∈ bandRect ∧
    (k = e.1 → δ ≤ KRel.fromEnd e.2 p.1) ∧ (k = e'.1 → δ ≤ KRel.fromEnd e'.2 p.1)} with hR
  have hRc : ∀ k, IsCompact (R k) := by
    intro k
    have hcl : ∀ e₀ : Fin m₁ × Bool,
        IsClosed {p : ℝ × ℝ | k = e₀.1 → δ ≤ KRel.fromEnd e₀.2 p.1} := by
      intro e₀
      by_cases hk : k = e₀.1
      · simp only [hk, forall_const]
        exact isClosed_le continuous_const ((KRel.continuous_fromEnd e₀.2).comp continuous_fst)
      · simp [hk]
    have : R k = bandRect ∩ ({p : ℝ × ℝ | k = e.1 → δ ≤ KRel.fromEnd e.2 p.1} ∩
        {p : ℝ × ℝ | k = e'.1 → δ ≤ KRel.fromEnd e'.2 p.1}) := by
      ext p
      exact ⟨fun hp => ⟨hp.1, hp.2.1, hp.2.2⟩, fun hp => ⟨hp.1, hp.2.1, hp.2.2⟩⟩
    rw [this]
    exact (isCompact_Icc.prod isCompact_Icc : IsCompact bandRect).inter_right
      ((hcl e).inter (hcl e'))
  set C : Set (S₁ × ℝ) := bandSet c₁ ∪ ⋃ k, a₁ k '' R k with hC
  have hCc : IsCompact C := by
    refine IsCompact.union ?_ (isCompact_iUnion fun k => ?_)
    · rw [bandSet_eq_iUnion]
      exact isCompact_iUnion fun i => h₁.1.1.isCompact_band i
    · exact (hRc k).image_of_continuousOn ((h₁.1.continuousOn_arc k).mono fun p hp => hp.1)
  have hjc : Continuous (Prod.map j (id : ℝ → ℝ)) := hj.continuous.prodMap continuous_id
  have hend0 : ∀ b : Bool, KRel.fromEnd b (endParam b) = 0 := fun b => by
    rw [← KRel.fromEnd_zero, KRel.fromEnd_fromEnd]
  -- a point of an end is not in `C`
  have hnotC : ∀ e₀ : Fin m₁ × Bool, e₀ = e ∨ e₀ = e' → ∀ q ∈ endSegment a₁ e₀, q ∉ C := by
    rintro e₀ he₀ _ ⟨s, hs, rfl⟩ hq
    rcases hq with hq | hq
    · exact Set.disjoint_left.1 h₁.1.2.2.2.2.2 hq
        (mem_iUnion.2 ⟨e₀.1, _, endParam_mem_bandRect e₀.2 hs, rfl⟩)
    · obtain ⟨k, p', hp', hpq⟩ := mem_iUnion.1 hq
      obtain ⟨hk, hpp⟩ := h₁.1.2.2.2.1 k e₀.1 p' hp'.1 _ (endParam_mem_bandRect e₀.2 hs) hpq
      have h0 : KRel.fromEnd e₀.2 p'.1 = 0 := by rw [hpp]; exact hend0 e₀.2
      rcases he₀ with rfl | rfl
      · have := hp'.2.1 hk
        rw [h0] at this
        exact absurd this (not_le.2 hδ)
      · have := hp'.2.2 hk
        rw [h0] at this
        exact absurd this (not_le.2 hδ)
  refine ⟨(Prod.map j id '' C)ᶜ, (hCc.image hjc).isClosed.isOpen_compl, ?_, ?_⟩
  · rintro _ ⟨p, hp, rfl⟩ ⟨q, hqC, hqp⟩
    have hp1 : p.1 = x := h₁.fst_eq_of_mem_endSegment hp
    have hq1 : j q.1 = j x := by
      have := congrArg Prod.fst hqp
      simpa [hp1] using this
    have hq2 : q.2 = p.2 := by simpa using congrArg Prod.snd hqp
    rcases hj.fibre_le_two q.1 x x' hq1 hx'.symm with hqx | hxx | hqx
    · have : q = p := Prod.ext (hqx.trans hp1.symm) hq2
      exact hnotC e (Or.inl rfl) q (this ▸ hp) hqC
    · exact hne hxx.symm
    · have : q = (x', p.2) := Prod.ext hqx hq2
      exact hnotC e' (Or.inr rfl) q (this ▸ hV'e' ⟨p, hp, rfl⟩) hqC
  · rintro q ⟨hqN, hqB⟩
    obtain ⟨y, hy⟩ := hj.surjective q.1
    have hq : Prod.map j id (y, q.2) = q := Prod.ext hy rfl
    have hmem : (y, q.2) ∈ bandSystemSet c₁ a₁ := by
      rw [hset]
      change Prod.map j id (y, q.2) ∈ B
      rwa [hq]
    have hnC : (y, q.2) ∉ C := fun hC' => hqN ⟨_, hC', hq⟩
    rcases hmem with hb | ha
    · exact absurd (Or.inl hb) hnC
    · obtain ⟨k, p', hp', hpq⟩ := mem_iUnion.1 ha
      have hnR : p' ∉ R k := fun hR' => hnC (Or.inr (mem_iUnion.2 ⟨k, p', hR', hpq⟩))
      have hcases : (k = e.1 ∧ KRel.fromEnd e.2 p'.1 < δ) ∨
          (k = e'.1 ∧ KRel.fromEnd e'.2 p'.1 < δ) := by
        by_contra hcon
        push Not at hcon
        exact hnR ⟨hp', hcon.1, hcon.2⟩
      rcases hcases with ⟨hk, hlt⟩ | ⟨hk, hlt⟩
      · refine ⟨KRel.fromEnd e.2 p'.1, ⟨(KRel.fromEnd_mem_Icc e.2 hp'.1).1, hlt⟩, p'.2, hp'.2,
          Or.inl ?_⟩
        rw [KRel.fromEnd_fromEnd]
        exact ⟨hp', by rw [← hk, hpq, hq]⟩
      · refine ⟨KRel.fromEnd e'.2 p'.1, ⟨(KRel.fromEnd_mem_Icc e'.2 hp'.1).1, hlt⟩, p'.2, hp'.2,
          Or.inr ?_⟩
        rw [KRel.fromEnd_fromEnd]
        exact ⟨hp', by rw [← hk, hpq, hq]⟩

end Skein
