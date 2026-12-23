/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.Cut.Collar
import Canon.Lemmas.Skein.Cut.DiffeotopyLift
import Canon.Lemmas.Skein.Cut.Glue
import Canon.Lemmas.Skein.Cut.Matched
import Canon.Lemmas.Skein.Cut.WallHeights
import Canon.Lemmas.Skein.StatedAlgebra
import Canon.Lemmas.Skein.TangleDisjointSum
import Canon.Lemmas.Skein.TangleStates
import Canon.Lemmas.Skein.Wall.TangentShear
import Canon.Skein.Splitting

/-!
# A stated tangle with a lift is isotopic to a transverse tangle with the same lifts

Let `j : S₁ → S` cut the oriented surface `S` along the wall curve `W` (`Skein.IsWallCut`).  The
lifts of a stated tangle `K` of `S` (`Skein.IsSplittingHom.lifts`) are the stated tangles of the
cut surface which sweep out the preimage of `K` and whose states agree over the wall.  A stated
tangle with a lift need not be transverse to the wall: an end of a tangle may be tangent to the
boundary, and two such ends are glued to a smooth band which touches the wall, as the band over
the curve `x = y ^ 3` does at the wall `x = 0`.  The cut theorem, on the other hand, speaks of
the stated tangles transverse to the wall.

This file closes the difference: a stated tangle with a lift is isotopic to a stated tangle
transverse to the wall, and the lifts of the two correspond, each to an isotopic one.

## Route

* The tangle has a parametrisation in which the points over the wall are the transversal
  segments `t = const`, vertical, run through upwards, and the lengthwise curves cross the wall
  there from one side to the other (`Skein.IsStraightCrossing`): the pieces of a lift have two
  sided collars at the wall (`Skein.IsWallCut.exists_collar`), so their images are a matched
  system of cut bands (`Skein.IsCutMap.exists_isMatchedCutBandSystem_of_collar`), which is glued
  to a parametrisation (`Skein.IsMatchedCutBandSystem.exists_isTangleParam`).
* An interior diffeotopy of `S × ℝ` which fixes the points of the tangle over the wall and
  creates no new ones makes the lengthwise curves transverse to the wall
  (`Skein.exists_isInteriorDiffeotopy_isTransverseAtB`).
* The diffeotopy lifts to the cut surface, the ends staying where they are
  (`Skein.IsCutMap.exists_lift_isInteriorDiffeotopy`), and the points of the tangle over a
  component of the wall have distinct heights (`Skein.IsWallCut.eq_of_wall_heights`).

## Main statements

* `Skein.IsWallCut.exists_isTangleParam_isStraightCrossing`: the straight parametrisation.
* `Skein.IsWallCut.exists_isotopicB_isWallTransverse_bijOn_lifts`: a stated tangle with a lift is
  isotopic to one transverse to the wall, with a bijection of the lifts to isotopic lifts.
* `Skein.IsWallCut.apply_mk_eq_finsum_lifts_of_nonempty`: a linear map which sends the transverse
  stated tangles to the sum of their lifts sends every stated tangle with a lift to the sum of
  its lifts.
-/

open scoped Manifold ContDiff Topology
open Set Function

universe u

namespace Skein

variable {S₁ S : Type u} [TopologicalSpace S₁] [ChartedSpace (EuclideanHalfSpace 2) S₁]
  [IsManifold (𝓡∂ 2) ∞ S₁] [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S]
  {o₁ : Manifold.Orientation (𝓡∂ 2) S₁} {o : Manifold.Orientation (𝓡∂ 2) S}
  {j : S₁ → S} {W : Set S}

/-! ### The straight parametrisation -/

/-- **The pieces of a lift are a matched system of cut bands.**  Let the tangle `(c₁, a₁)` of
the cut surface sweep out the preimage of the tangle `(cl₀, a₀)` of `S`.  Then the tangle of `S`
is swept out by a matched system of bands cut along the wall, with the numbers of closed bands
and of rectangles of the tangle upstairs. -/
theorem IsWallCut.exists_isMatchedCutBandSystem [T2Space S₁] (h : IsWallCut o₁ o j W)
    {n₁ m₁ n₀ m₀ : ℕ} {c₁ : Fin n₁ → ℝ × ℝ → S₁ × ℝ} {a₁ : Fin m₁ → ℝ × ℝ → S₁ × ℝ}
    (h₁ : IsTangleParam (𝓡∂ 2) ((𝓡∂ 2).boundary S₁) c₁ a₁)
    {cl₀ : Fin n₀ → ℝ × ℝ → S × ℝ} {a₀ : Fin m₀ → ℝ × ℝ → S × ℝ}
    (h₀ : IsTangleParam (𝓡∂ 2) ((𝓡∂ 2).boundary S) cl₀ a₀)
    (hset : bandSystemSet c₁ a₁ = Prod.map j id ⁻¹' bandSystemSet cl₀ a₀) :
    ∃ (c : Fin n₁ → ℝ × ℝ → S × ℝ) (A : Fin m₁ → ℝ × ℝ → S × ℝ),
      IsMatchedCutBandSystem W c A ∧ bandSystemSet c A = bandSystemSet cl₀ a₀ :=
  h.isCutMap.exists_isMatchedCutBandSystem_of_collar h₁ hset fun k e hk =>
    h.exists_collar h₁ h₀ hset k e hk


/-- **The straight parametrisation.**  A tangle of `S` whose preimage in the cut surface is a
tangle has a parametrisation which crosses the wall straight: its points over the wall are
whole transversal segments, vertical and run through upwards, at which the lengthwise curves
cross the wall from one side to the other. -/
theorem IsWallCut.exists_isTangleParam_isStraightCrossing [T2Space S₁]
    (h : IsWallCut o₁ o j W) {n₁ m₁ n₀ m₀ : ℕ}
    {c₁ : Fin n₁ → ℝ × ℝ → S₁ × ℝ} {a₁ : Fin m₁ → ℝ × ℝ → S₁ × ℝ}
    (h₁ : IsTangleParam (𝓡∂ 2) ((𝓡∂ 2).boundary S₁) c₁ a₁)
    {cl₀ : Fin n₀ → ℝ × ℝ → S × ℝ} {a₀ : Fin m₀ → ℝ × ℝ → S × ℝ}
    (h₀ : IsTangleParam (𝓡∂ 2) ((𝓡∂ 2).boundary S) cl₀ a₀)
    (hset : bandSystemSet c₁ a₁ = Prod.map j id ⁻¹' bandSystemSet cl₀ a₀) :
    ∃ (n m : ℕ) (cl : Fin n → ℝ × ℝ → S × ℝ) (a : Fin m → ℝ × ℝ → S × ℝ),
      IsTangleParam (𝓡∂ 2) ((𝓡∂ 2).boundary S) cl a ∧
      bandSystemSet cl a = bandSystemSet cl₀ a₀ ∧
      (∀ i, ∀ p : ℝ × ℝ, p.2 ∈ Icc (-1 : ℝ) 1 → (cl i p).1 ∈ W →
        IsStraightCrossing W (cl i) p) ∧
      ∀ k, ∀ p ∈ bandRect, (a k p).1 ∈ W → IsStraightCrossing W (a k) p := by
  have := h.isCutMap.t2Space
  obtain ⟨c, A, hA, hcA⟩ := h.exists_isMatchedCutBandSystem h₁ h₀ hset
  obtain ⟨n, m, cl, a, hp, hB, hcl, ha⟩ := hA.exists_isTangleParam h.isWallCurve
    (by rw [hcA]; exact h₀.2.2.2)
  exact ⟨n, m, cl, a, hp, hB.trans hcA, hcl, ha⟩


/-! ### The transverse tangle and its lifts -/

/-- The labelled ends of a family of rectangles depend only on the ends of the rectangles. -/
theorem bandEnds_eq_of_ends_eq {M : Type*} {L : Type*} {m : ℕ} {a a' : Fin m → ℝ × ℝ → M}
    (h : ∀ k, ∀ t ∈ ({0, 1} : Set ℝ), ∀ s ∈ Icc (-1 : ℝ) 1, a k (t, s) = a' k (t, s))
    (σ : Fin m → Bool → L) : bandEnds a σ = bandEnds a' σ := by
  have h0 : (0 : ℝ) ∈ ({0, 1} : Set ℝ) := Or.inl rfl
  have h1 : (1 : ℝ) ∈ ({0, 1} : Set ℝ) := Or.inr rfl
  funext l
  ext p
  simp only [bandEnds, mem_ofPred_eq]
  refine exists_congr fun k => exists_congr fun s => and_congr_right fun hs => ?_
  rw [h k 0 h0 s hs, h k 1 h1 s hs]

/-- **A stated tangle with a lift is isotopic to a transverse one with the same lifts.**  If the
stated tangle `K` of `S` has a lift to the cut surface, there is a stated tangle `K'` of `S`,
isotopic to `K` and transverse to the wall, and a bijection from the lifts of `K` onto the lifts
of `K'` which sends every lift to an isotopic one. -/
theorem IsWallCut.exists_isotopicB_isWallTransverse_bijOn_lifts [T2Space S₁]
    (h : IsWallCut o₁ o j W) (K : StatedSurfaceTangle (𝓡∂ 2) S)
    (hK : (IsSplittingHom.lifts j K).Nonempty) :
    ∃ K' : StatedSurfaceTangle (𝓡∂ 2) S, K.IsotopicB K' ∧ K'.IsWallTransverse W ∧
      ∃ e : StatedSurfaceTangle (𝓡∂ 2) S₁ → StatedSurfaceTangle (𝓡∂ 2) S₁,
        BijOn e (IsSplittingHom.lifts j K) (IsSplittingHom.lifts j K') ∧
        ∀ L ∈ IsSplittingHom.lifts j K, L.IsotopicB (e L) := by
  classical
  have hT2 : T2Space S := h.isCutMap.t2Space
  have h01 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have h11 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  -- a lift, and parametrisations of it and of `K`
  obtain ⟨L₀, hL₀⟩ := hK
  have hL₀set : L₀.1.1 = Prod.map j id ⁻¹' K.1.1 := hL₀.1 ()
  obtain ⟨n₁, m₁, c₁, a₁, σ₁, h₁, hB₁, -⟩ := L₀.2
  obtain ⟨n₀, m₀, cl₀, a₀, σ₀, h₀, hB₀, -⟩ := K.2
  have hset₀ : bandSystemSet c₁ a₁ = Prod.map j id ⁻¹' bandSystemSet cl₀ a₀ := by
    rw [← hB₁, ← hB₀]
    exact hL₀set
  -- a straight parametrisation of `K`
  obtain ⟨n, m, cl, a, hp, hB, hcl, ha⟩ := h.exists_isTangleParam_isStraightCrossing h₁ h₀ hset₀
  have hKB : K.1.1 = bandSystemSet cl a := hB₀.trans hB.symm
  have hset : bandSystemSet c₁ a₁ = Prod.map j id ⁻¹' bandSystemSet cl a := by
    rw [hB]
    exact hset₀
  -- the shear and its lift
  obtain ⟨Φ, hΦ, hfix, hnew, htcl, hta⟩ :=
    exists_isInteriorDiffeotopy_isTransverseAtB o h.isWallCurve hp hcl ha
  obtain ⟨C, A, hsm, htp, hC0, hC1, hends⟩ :=
    h.isCutMap.exists_lift_isInteriorDiffeotopy h₁ hset hΦ hfix hnew
  have hht := h.eq_of_wall_heights h₁ hset
  -- the sheared tangle
  obtain ⟨K', hiso, hK'set, hK'ends⟩ := K.exists_isotopicB_image hΦ
  have hp' : IsTangleParam (𝓡∂ 2) ((𝓡∂ 2).boundary S) (fun i => Φ 1 ∘ cl i)
      (fun k => Φ 1 ∘ a k) := hp.comp_diffeotopy hΦ h11
  have hK'B : K'.1.1 = bandSystemSet (fun i => Φ 1 ∘ cl i) (fun k => Φ 1 ∘ a k) := by
    rw [TangleStack.bandSystemSet_comp, hK'set, hKB]
  have hK'img : K'.1.1 = Φ 1 '' bandSystemSet cl a := by rw [hK'set, hKB]
  obtain ⟨σ', hσ'⟩ := K'.exists_labels_of_bands_eq hp' hK'B
  -- the points of the bands over the wall do not move
  have hclmem : ∀ i (p : ℝ × ℝ), p.2 ∈ Icc (-1 : ℝ) 1 → cl i p ∈ bandSystemSet cl a :=
    fun i p hp2 => Or.inl ⟨i, p.1, p.2, abs_le.2 hp2, rfl⟩
  have hamem : ∀ k, ∀ p ∈ bandRect, a k p ∈ bandSystemSet cl a :=
    fun k p hpR => Or.inr (mem_iUnion.2 ⟨k, p, hpR, rfl⟩)
  have htrans : K'.IsWallTransverse W := by
    refine ⟨n, m, _, _, σ', hp', Prod.ext hK'B hσ', fun i p hp2 hW => ?_, fun k p hpR hW => ?_,
      ?_⟩
    · have hW0 : (cl i p).1 ∈ W := hnew 1 h11 _ (hclmem i p hp2) hW
      obtain ⟨hv, hmono, -⟩ := hcl i p hp2 hW0
      have hfixs : ∀ s ∈ Icc (-1 : ℝ) 1, Φ 1 (cl i (p.1, s)) = cl i (p.1, s) := fun s hs =>
        hfix 1 h11 _ (hclmem i (p.1, s) hs) (by rw [hv s hs]; exact hW0)
      have hpp : Φ 1 (cl i p) = cl i p := hfix 1 h11 _ (hclmem i p hp2) hW0
      refine ⟨fun s hs => ?_, ?_, htcl i p hp2 hW0⟩
      · show (Φ 1 (cl i (p.1, s))).1 = (Φ 1 (cl i p)).1
        rw [hfixs s hs, hpp]
        exact hv s hs
      · refine hmono.congr fun s hs => ?_
        show (cl i (p.1, s)).2 = (Φ 1 (cl i (p.1, s))).2
        rw [hfixs s hs]
    · have hW0 : (a k p).1 ∈ W := hnew 1 h11 _ (hamem k p hpR) hW
      obtain ⟨hv, hmono, -⟩ := ha k p hpR hW0
      have hfixs : ∀ s ∈ Icc (-1 : ℝ) 1, Φ 1 (a k (p.1, s)) = a k (p.1, s) := fun s hs =>
        hfix 1 h11 _ (hamem k (p.1, s) ⟨hpR.1, hs⟩) (by rw [hv s hs]; exact hW0)
      have hpp : Φ 1 (a k p) = a k p := hfix 1 h11 _ (hamem k p hpR) hW0
      refine ⟨fun s hs => ?_, ?_, hta k p hpR hW0⟩
      · show (Φ 1 (a k (p.1, s))).1 = (Φ 1 (a k p)).1
        rw [hfixs s hs, hpp]
        exact hv s hs
      · refine hmono.congr fun s hs => ?_
        show (a k (p.1, s)).2 = (Φ 1 (a k (p.1, s))).2
        rw [hfixs s hs]
    · intro p hpK q hqK hpW hqW hcomp hpq
      rw [hK'img] at hpK hqK
      obtain ⟨p₀, hp₀, rfl⟩ := hpK
      obtain ⟨q₀, hq₀, rfl⟩ := hqK
      have hp₀W : p₀.1 ∈ W := hnew 1 h11 p₀ hp₀ hpW
      have hq₀W : q₀.1 ∈ W := hnew 1 h11 q₀ hq₀ hqW
      rw [hfix 1 h11 p₀ hp₀ hp₀W] at hcomp hpq ⊢
      rw [hfix 1 h11 q₀ hq₀ hq₀W] at hcomp hpq ⊢
      exact hht p₀ hp₀ q₀ hq₀ hp₀W hq₀W hcomp hpq
  -- the ends of the lifted family are the ends of the lift
  have hendsA : ∀ u ∈ Icc (0 : ℝ) 1, ∀ σ : Fin m₁ → Bool → ℤˣ, bandEnds (A u) σ = bandEnds a₁ σ :=
    fun u hu σ => bandEnds_eq_of_ends_eq (hends u hu) σ
  have hC1' : bandSystemSet (C 1) (A 1) = Prod.map j id ⁻¹' K'.1.1 := by rw [hC1, hK'img]
  have hc₁K : bandSystemSet c₁ a₁ = Prod.map j id ⁻¹' K.1.1 := by rw [hset, hKB]
  -- the map of the lifts
  set e : StatedSurfaceTangle (𝓡∂ 2) S₁ → StatedSurfaceTangle (𝓡∂ 2) S₁ := fun L =>
    if hL : ∃ L' : StatedSurfaceTangle (𝓡∂ 2) S₁, L'.1 = (bandSystemSet (C 1) (A 1), L.1.2)
    then hL.choose else L with he
  have hlift : ∀ L ∈ IsSplittingHom.lifts j K, ∃ σ : Fin m₁ → Bool → ℤˣ,
      L.1 = (bandSystemSet c₁ a₁, bandEnds a₁ σ) := by
    intro L hL
    have hLset : L.1.1 = bandSystemSet c₁ a₁ := (hL.1 ()).trans hc₁K.symm
    obtain ⟨σ, hσ⟩ := L.exists_labels_of_bands_eq h₁ hLset
    exact ⟨σ, Prod.ext hLset hσ⟩
  have heL : ∀ L ∈ IsSplittingHom.lifts j K, (e L).1 = (bandSystemSet (C 1) (A 1), L.1.2) := by
    intro L hL
    obtain ⟨σ, hσ⟩ := hlift L hL
    have hex : ∃ L' : StatedSurfaceTangle (𝓡∂ 2) S₁,
        L'.1 = (bandSystemSet (C 1) (A 1), L.1.2) :=
      ⟨⟨(bandSystemSet (C 1) (A 1), L.1.2), n₁, m₁, C 1, A 1, σ, htp 1 h11, rfl, by
        rw [hendsA 1 h11 σ, hσ]⟩, rfl⟩
    simp only [he, dif_pos hex]
    exact hex.choose_spec
  have hmaps : ∀ L ∈ IsSplittingHom.lifts j K, e L ∈ IsSplittingHom.lifts j K' := by
    intro L hL
    have h1 := heL L hL
    have hs : (e L).1.1 = bandSystemSet (C 1) (A 1) := by rw [h1]
    have hl : (e L).1.2 = L.1.2 := by rw [h1]
    refine ⟨fun _ => hs.trans hC1', fun f l p hp => ?_, fun f g l p q hpq hh => ?_⟩
    · show p ∈ (e L).1.2 l ↔ (j p.1, p.2) ∈ K'.1.2 l
      rw [hl, hK'ends]
      exact hL.2.1 f l p hp
    · show p ∈ (e L).1.2 l ↔ q ∈ (e L).1.2 l
      rw [hl]
      exact hL.2.2 f g l p q hpq hh
  refine ⟨K', hiso, htrans, e, ⟨hmaps, fun L hL L' hL' hLL' => ?_, fun L'' hL'' => ?_⟩,
    fun L hL => ?_⟩
  · have h1 : L.1.2 = L'.1.2 := by
      have h2 : (e L).1.2 = L.1.2 := by rw [heL L hL]
      have h3 : (e L').1.2 = L'.1.2 := by rw [heL L' hL']
      rw [← h2, ← h3, hLL']
    exact Subtype.ext (Prod.ext ((hL.1 ()).trans (hL'.1 ()).symm) h1)
  · have hL''set : L''.1.1 = bandSystemSet (C 1) (A 1) := (hL''.1 ()).trans hC1'.symm
    obtain ⟨σ, hσ⟩ := L''.exists_labels_of_bands_eq (htp 1 h11) hL''set
    have hσ' : L''.1.2 = bandEnds a₁ σ := by rw [hσ, hendsA 1 h11 σ]
    set L : StatedSurfaceTangle (𝓡∂ 2) S₁ :=
      ⟨(bandSystemSet c₁ a₁, L''.1.2), n₁, m₁, c₁, a₁, σ, h₁, rfl, hσ'⟩ with hLdef
    have hL : L ∈ IsSplittingHom.lifts j K := by
      refine ⟨fun _ => hc₁K, fun f l p hp => ?_, fun f g l p q hpq hh => ?_⟩
      · show p ∈ L''.1.2 l ↔ (j p.1, p.2) ∈ K.1.2 l
        rw [← hK'ends]
        exact hL''.2.1 f l p hp
      · exact hL''.2.2 f g l p q hpq hh
    refine ⟨L, hL, Subtype.ext ?_⟩
    rw [heL L hL]
    exact Prod.ext hL''set.symm rfl
  · obtain ⟨σ, hσ⟩ := hlift L hL
    refine ⟨n₁, m₁, C, A, σ, hsm, htp, ?_, ?_⟩
    · rw [hσ, hC0, hendsA 0 h01 σ]
    · have h2 : L.1.2 = bandEnds a₁ σ := by rw [hσ]
      rw [heL L hL, hendsA 1 h11 σ, h2]

/-- **The state sum of a tangle with a lift.**  A linear map which sends the class of every
stated tangle transverse to the wall to the sum of the classes of its lifts, as the map of the
cut theorem does, sends the class of every stated tangle with a lift to the sum of the classes
of its lifts. -/
theorem IsWallCut.apply_mk_eq_finsum_lifts_of_nonempty [T2Space S₁] {R : Type*} [CommRing R]
    {r : Rˣ} (h : IsWallCut o₁ o j W) (θ : StatedSkein o R r →ₗ[R] StatedSkein o₁ R r)
    (hθ : ∀ T : StatedSurfaceTangle (𝓡∂ 2) S, T.IsWallTransverse W →
      θ (StatedSkein.mk o R r T) =
        ∑ᶠ T₁ ∈ IsSplittingHom.lifts j T, StatedSkein.mk o₁ R r T₁)
    (K : StatedSurfaceTangle (𝓡∂ 2) S) (hK : (IsSplittingHom.lifts j K).Nonempty) :
    θ (StatedSkein.mk o R r K) =
      ∑ᶠ T₁ ∈ IsSplittingHom.lifts j K, StatedSkein.mk o₁ R r T₁ := by
  obtain ⟨K', hiso, htr, e, hbij, he⟩ := h.exists_isotopicB_isWallTransverse_bijOn_lifts K hK
  rw [StatedSkein.mk_eq_of_isotopic hiso, hθ K' htr]
  exact (finsum_mem_eq_of_bijOn e hbij fun L hL => StatedSkein.mk_eq_of_isotopic (he L hL)).symm

end Skein
