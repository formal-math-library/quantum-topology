/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.Cut.AddEnds
import Canon.Lemmas.Skein.Cut.CapLift
import Canon.Lemmas.Skein.Cut.HalfClosed
import Canon.Lemmas.Skein.Cut.HalfPictures
import Canon.Lemmas.Skein.Cut.Local
import Canon.Lemmas.Skein.TangleBands

/-!
# The lifts of a cup move in normal form through a cut

Let `j` cut the oriented surface `S` along the wall `W`, and let the stated tangles `T` and `T'`
be the two members of a cup move in normal form (`Skein.StatedTangle.IsWallCapMove`): in a chart
of the wall, `T` is a cap beside the wall and `T'` the cap pushed through it.  The tangle `T'`
has the wall ends of `T` and two more, the two vertical segments in which the legs of the finger
cross the wall.  So the lifts of `T'` are the lifts of `T` with a pair of states for the two new
wall ends, and in the two halves of the chart, lifted to the cut surface, a lift of `T` and the
corresponding lifts of `T'` form the configuration `Skein.IsCapMoveLift`.

## Main statements

* `Skein.IsOrientedWallDisc.wallEnds_eq_of_wallCapFinger`: the wall ends of the two members.
* `Skein.IsWallCut.exists_isCapMoveLift`: the lifts of the two members of a cup move in normal
  form, and the sum over the lifts of the second as a sum over the lifts of the first and the
  pairs of states.
-/

open scoped Manifold ContDiff Topology
open Set

universe u

namespace Skein

/-! ### The two wall ends of the finger -/

/-- The higher wall end of the cap pushed through the wall: the vertical segment of heights
`[3/4, 5/4]` over the point `(0, ε)` of the wall. -/
abbrev wallEndUpper (ε : ℝ) : Set (EuclideanSpace ℝ (Fin 2) × ℝ) :=
  {p | p.1 0 = 0 ∧ p.1 1 = ε ∧ |p.2 - 1| ≤ 1 / 4}

/-- The lower wall end of the cap pushed through the wall: the vertical segment of heights
`[-1/4, 1/4]` over the point `(0, -ε)` of the wall. -/
abbrev wallEndLower (ε : ℝ) : Set (EuclideanSpace ℝ (Fin 2) × ℝ) :=
  {p | p.1 0 = 0 ∧ p.1 1 = -ε ∧ |p.2| ≤ 1 / 4}

/-- The two wall ends of the cap pushed through the wall lie in the box. -/
theorem wallEndUpper_union_wallEndLower_subset {ε : ℝ} (hε : ε = 1 ∨ ε = -1) :
    wallEndUpper ε ∪ wallEndLower ε ⊆ wallBall := by
  have hk : ∀ p : EuclideanSpace ℝ (Fin 2) × ℝ, p.1 0 = 0 → (p.1 1 = ε ∨ p.1 1 = -ε) →
      p.1 ∈ wallDisc := by
    intro p h0 h1 k
    fin_cases k
    · change |p.1 0| ≤ 3
      rw [h0]
      norm_num
    · change |p.1 1| ≤ 3
      rcases h1 with h1 | h1 <;> rcases hε with rfl | rfl <;> rw [h1] <;> norm_num
  rintro p (⟨h0, h, h2⟩ | ⟨h0, h, h2⟩)
  · rw [abs_le] at h2
    exact ⟨hk p h0 (Or.inl h), by constructor <;> linarith⟩
  · rw [abs_le] at h2
    exact ⟨hk p h0 (Or.inr h), by constructor <;> linarith⟩

/-- The higher wall end, read in the half `x₀ ≤ 0` after the half turn, is the higher end of the
returning arc of the opposite sign. -/
theorem setOf_neg_mem_wallEndUpper (ε : ℝ) :
    {p : EuclideanHalfSpace 2 × ℝ |
      ((-p.1.1, p.2) : EuclideanSpace ℝ (Fin 2) × ℝ) ∈ wallEndUpper ε} = turnEndUpper (-ε) := by
  ext p
  change -(p.1.1 0) = 0 ∧ -(p.1.1 1) = ε ∧ _ ↔ p.1.1 0 = 0 ∧ p.1.1 1 = -ε ∧ _
  rw [neg_eq_zero, neg_eq_iff_eq_neg]

/-- The lower wall end, read in the half `x₀ ≤ 0` after the half turn, is the lower end of the
returning arc of the opposite sign. -/
theorem setOf_neg_mem_wallEndLower (ε : ℝ) :
    {p : EuclideanHalfSpace 2 × ℝ |
      ((-p.1.1, p.2) : EuclideanSpace ℝ (Fin 2) × ℝ) ∈ wallEndLower ε} = turnEndLower (-ε) := by
  ext p
  change -(p.1.1 0) = 0 ∧ -(p.1.1 1) = -ε ∧ _ ↔ p.1.1 0 = 0 ∧ p.1.1 1 = - -ε ∧ _
  rw [neg_eq_zero, neg_eq_iff_eq_neg]

/-- A vertical segment of the thickened plane over a point, seen through a product map, is the
image of its set of heights under a map of the line. -/
theorem image_prodMap_setOf_eq_and_eq {M : Type*} (ψ : EuclideanSpace ℝ (Fin 2) → M) (f : ℝ → ℝ)
    (a b : ℝ) (J : Set ℝ) :
    Prod.map ψ f '' {p : EuclideanSpace ℝ (Fin 2) × ℝ | p.1 0 = a ∧ p.1 1 = b ∧ p.2 ∈ J} =
      (fun t : ℝ => (ψ !₂[a, b], f t)) '' J := by
  ext q
  constructor
  · rintro ⟨p, ⟨h0, h1, h2⟩, rfl⟩
    have hp : p.1 = !₂[a, b] := by
      ext k
      fin_cases k
      · simpa using h0
      · simpa using h1
    exact ⟨p.2, h2, by rw [← hp]; rfl⟩
  · rintro ⟨t, ht, rfl⟩
    exact ⟨(!₂[a, b], t), ⟨by simp, by simp, ht⟩, rfl⟩

variable {S₁ S : Type u} [TopologicalSpace S₁] [ChartedSpace (EuclideanHalfSpace 2) S₁]
  [IsManifold (𝓡∂ 2) ∞ S₁] [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] {o₁ : Manifold.Orientation (𝓡∂ 2) S₁}
  {o : Manifold.Orientation (𝓡∂ 2) S} {j : S₁ → S} {W : Set S}

/-! ### The wall ends of the two members of the move -/

section WallEnds

variable {ψ : EuclideanSpace ℝ (Fin 2) → S} {f : ℝ → ℝ} {T T' : StatedSurfaceTangle (𝓡∂ 2) S}

/-- A stated tangle which is the cap beside the wall in the box of a wall chart has no wall end
in the box. -/
theorem IsOrientedWallDisc.disjoint_wallEnds_of_wallCap (hψ : IsOrientedWallDisc o W ψ)
    (hT : T.1.1 ∩ Prod.map ψ f '' wallBall = Prod.map ψ f '' (wallCap ∩ wallBall)) :
    Disjoint (Prod.map ψ f '' wallBall) (wallEnds W T) := by
  have h := hψ.wall_inter_image_wallBall hT
  have h0 : {p : EuclideanSpace ℝ (Fin 2) × ℝ | p ∈ wallCap ∧ p.1 0 = 0} = ∅ := by
    rw [eq_empty_iff_forall_notMem]
    rintro p ⟨hp, hp0⟩
    exact notMem_wallCap (⟨p.1, hp0.ge⟩, p.2) hp
  rw [h0, empty_inter, image_empty] at h
  rw [Set.disjoint_left]
  intro q hqB hq
  have hq' : q ∈ {q | q ∈ T.1.1 ∧ q.1 ∈ W} ∩ Prod.map ψ f '' wallBall := ⟨hq, hqB⟩
  rw [h] at hq'
  exact hq'

/-- A stated tangle which is the cap pushed through the wall in the box of a wall chart has two
wall ends in the box. -/
theorem IsOrientedWallDisc.wallEnds_inter_of_wallCapFinger (hψ : IsOrientedWallDisc o W ψ)
    {ε : ℝ} (hε : ε = 1 ∨ ε = -1)
    (hT : T.1.1 ∩ Prod.map ψ f '' wallBall = Prod.map ψ f '' (wallCapFinger ε ∩ wallBall)) :
    wallEnds W T ∩ Prod.map ψ f '' wallBall =
      Prod.map ψ f '' wallEndUpper ε ∪ Prod.map ψ f '' wallEndLower ε := by
  have h := hψ.wall_inter_image_wallBall hT
  have h0 : {p : EuclideanSpace ℝ (Fin 2) × ℝ | p ∈ wallCapFinger ε ∧ p.1 0 = 0} =
      wallEndUpper ε ∪ wallEndLower ε := by
    ext p
    exact mem_wallCapFinger_wall_iff hε p
  rw [h0, inter_eq_left.2 (wallEndUpper_union_wallEndLower_subset hε), image_union] at h
  exact h

/-- **The wall ends of the two members of a cup move in normal form.**  The cap pushed through
the wall has the wall ends of the cap beside the wall and two more: the two vertical segments in
which its legs cross the wall. -/
theorem IsOrientedWallDisc.wallEnds_eq_of_wallCapFinger (hψ : IsOrientedWallDisc o W ψ)
    {ε : ℝ} (hε : ε = 1 ∨ ε = -1)
    (hT : T.1.1 ∩ Prod.map ψ f '' wallBall = Prod.map ψ f '' (wallCap ∩ wallBall))
    (hT' : T'.1.1 ∩ Prod.map ψ f '' wallBall = Prod.map ψ f '' (wallCapFinger ε ∩ wallBall))
    (hout : T.1.1 \ Prod.map ψ f '' wallBall = T'.1.1 \ Prod.map ψ f '' wallBall) :
    wallEnds W T' = wallEnds W T ∪ Prod.map ψ f '' wallEndUpper ε ∪
      Prod.map ψ f '' wallEndLower ε := by
  have h1 := hψ.disjoint_wallEnds_of_wallCap hT
  have h2 := hψ.wallEnds_inter_of_wallCapFinger hε hT'
  rw [union_assoc, ← h2]
  ext q
  constructor
  · intro hq
    by_cases hqB : q ∈ Prod.map ψ f '' wallBall
    · exact Or.inr ⟨hq, hqB⟩
    · have hq' : q ∈ T.1.1 \ Prod.map ψ f '' wallBall := by
        rw [hout]
        exact ⟨hq.1, hqB⟩
      exact Or.inl ⟨hq'.1, hq.2⟩
  · rintro (hq | hq)
    · have hqB : q ∉ Prod.map ψ f '' wallBall := fun hqB => Set.disjoint_left.1 h1 hqB hq
      have hq' : q ∈ T'.1.1 \ Prod.map ψ f '' wallBall := by
        rw [← hout]
        exact ⟨hq.1, hqB⟩
      exact ⟨hq'.1, hq.2⟩
    · exact hq.1

end WallEnds

/-! ### The lifts -/

open IsSplittingHom

/-- The part of the cap pushed through the wall on the side `x₀ ≥ 0` lies in the open box. -/
theorem abs_lt_three_of_mem_wallCapFinger {ε : ℝ} {p : EuclideanSpace ℝ (Fin 2) × ℝ}
    (hp : p ∈ wallCapFinger ε) (h0 : 0 ≤ p.1 0) :
    (∀ k, |p.1 k| < 3) ∧ |p.2| < 3 := by
  obtain ⟨h1, h2⟩ := hp
  have hs0 := Real.smoothTransition.nonneg (p.1 0)
  have hx1 : p.1 1 * p.1 1 ≤ 1 := by linarith
  have hx0 : p.1 0 < 1 := by
    by_contra hc
    rw [Real.smoothTransition.one_of_one_le (not_lt.1 hc)] at h1
    nlinarith [mul_self_nonneg (p.1 1)]
  refine ⟨fun k => ?_, ?_⟩
  · fin_cases k
    · change |p.1 0| < 3
      rw [abs_lt]
      constructor <;> linarith
    · change |p.1 1| < 3
      rw [abs_lt]
      constructor <;> nlinarith
  · have ha := Real.smoothTransition.nonneg (1 + p.1 0)
    have ha' := Real.smoothTransition.le_one (1 + p.1 0)
    have hb := Real.smoothTransition.nonneg (1 / 2 + ε * p.1 1)
    have hb' := Real.smoothTransition.le_one (1 / 2 + ε * p.1 1)
    have hab : Real.smoothTransition (1 + p.1 0) * Real.smoothTransition (1 / 2 + ε * p.1 1) ≤ 1 :=
      mul_le_one₀ ha' hb hb'
    have hab0 : 0 ≤ Real.smoothTransition (1 + p.1 0) *
        Real.smoothTransition (1 / 2 + ε * p.1 1) := mul_nonneg ha hb
    rw [abs_le] at h2
    rw [abs_lt]
    constructor <;> linarith

/-- **The lifts of a cup move in normal form.**  Let `j` cut the oriented surface `S` along the
wall `W`, and let `T`, `T'` be the two members of a cup move in normal form of sign `ε`, both
transverse to the wall.  With the two lifted halves `ψp`, `ψm` of the chart of the move, every
lift `T₁` of `T` comes with lifts `Y T₁ μ ν` of `T'`, one for every pair of states of the two
new wall ends, such that `T₁` and the `Y T₁ μ ν` form the configuration `Skein.IsCapMoveLift`,
and a sum over the lifts of `T'` is a sum over the lifts of `T` and the pairs of states. -/
theorem IsWallCut.exists_isCapMoveLift [T2Space S₁] (h : IsWallCut o₁ o j W) {ε : ℝ}
    (hε : ε = 1 ∨ ε = -1) {T T' : StatedSurfaceTangle (𝓡∂ 2) S} (hT : T.IsWallTransverse W)
    (hT' : T'.IsWallTransverse W) (hm : StatedTangle.IsWallCapMove o W ε T T') :
    ∃ (ψp ψm : EuclideanHalfSpace 2 → S₁) (f : ℝ → ℝ)
      (Y : StatedSurfaceTangle (𝓡∂ 2) S₁ → ℤˣ → ℤˣ → StatedSurfaceTangle (𝓡∂ 2) S₁),
      (∀ T₁ ∈ lifts j T, IsCapMoveLift o₁ ψp ψm f ε T₁ (Y T₁)) ∧
      ∀ {N : Type*} [AddCommMonoid N] (g : StatedSurfaceTangle (𝓡∂ 2) S₁ → N),
        ∑ᶠ T₁' ∈ lifts j T', g T₁' = ∑ᶠ T₁ ∈ lifts j T, ∑ μ : ℤˣ, ∑ ν : ℤˣ, g (Y T₁ μ ν) := by
  obtain ⟨ψ, f, hψ, hf, hTin, hT'in, hout, hst, hno⟩ := hm
  have hj := h.isCutMap
  have hS : T2Space S := hj.t2Space
  have hfinj : Function.Injective f := (strictMono_of_deriv_pos hf.2).injective
  have hfc : Continuous f := hf.1.continuous
  obtain ⟨ψp, ψm, hψp, hψm, hp, hmm, hne, hcov⟩ := h.exists_halfDisc_lifts hψ
  -- the two new wall ends
  have he := hψ.wallEnds_eq_of_wallCapFinger hε hTin hT'in hout
  have hdisj := hψ.disjoint_wallEnds_of_wallCap hTin
  have hUB : Prod.map ψ f '' wallEndUpper ε ⊆ Prod.map ψ f '' wallBall :=
    image_mono (subset_union_left.trans (wallEndUpper_union_wallEndLower_subset hε))
  have hVB : Prod.map ψ f '' wallEndLower ε ⊆ Prod.map ψ f '' wallBall :=
    image_mono (subset_union_right.trans (wallEndUpper_union_wallEndLower_subset hε))
  have hJU : {t : ℝ | |t - 1| ≤ 1 / 4} = Icc (3 / 4) (5 / 4) := by
    ext t
    rw [mem_ofPred_eq, abs_le, mem_Icc]
    constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
  have hJV : {t : ℝ | |t| ≤ 1 / 4} = Icc (-1 / 4) (1 / 4) := by
    ext t
    rw [mem_ofPred_eq, abs_le, mem_Icc]
    constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
  have hU : Prod.map ψ f '' wallEndUpper ε =
      (fun t : ℝ => (ψ !₂[0, ε], f t)) '' Icc (3 / 4) (5 / 4) := by
    rw [← hJU]
    exact image_prodMap_setOf_eq_and_eq ψ f 0 ε {t | |t - 1| ≤ 1 / 4}
  have hV : Prod.map ψ f '' wallEndLower ε =
      (fun t : ℝ => (ψ !₂[0, -ε], f t)) '' Icc (-1 / 4) (1 / 4) := by
    rw [← hJV]
    exact image_prodMap_setOf_eq_and_eq ψ f 0 (-ε) {t | |t| ≤ 1 / 4}
  have hcont : ∀ x : EuclideanSpace ℝ (Fin 2), Continuous fun t : ℝ => (ψ x, f t) := fun x =>
    continuous_const.prodMk hfc
  have hUV : Disjoint (Prod.map ψ f '' wallEndUpper ε) (Prod.map ψ f '' wallEndLower ε) := by
    rw [Set.disjoint_left]
    rintro _ ⟨p, ⟨-, -, hp2⟩, rfl⟩ ⟨q, ⟨-, -, hq2⟩, hq⟩
    have hpq : q.2 = p.2 := hfinj (congrArg Prod.snd hq)
    rw [hpq] at hq2
    rw [abs_le] at hp2 hq2
    linarith
  obtain ⟨Y, hY, hsum⟩ := hj.exists_lifts_addEnds hT hT'
    (hU ▸ (isPreconnected_Icc.image _ (hcont _).continuousOn))
    (hV ▸ (isPreconnected_Icc.image _ (hcont _).continuousOn))
    (hU ▸ (isCompact_Icc.image (hcont _)).isClosed)
    (hV ▸ (isCompact_Icc.image (hcont _)).isClosed)
    (hU ▸ (nonempty_Icc.2 (by norm_num)).image _)
    (hV ▸ (nonempty_Icc.2 (by norm_num)).image _) hUV
    (hdisj.mono_left hUB) (hdisj.mono_left hVB) he hst
  refine ⟨ψp, ψm, f, Y, fun T₁ hT₁ => ?_, hsum⟩
  -- the pictures of the preimages
  obtain ⟨hTp, hTm, hTo⟩ := hψ.preimage_inter_image_halfDisc_lifts hp hmm hcov hfinj hTin
  obtain ⟨hT'p, hT'm, hT'o⟩ := hψ.preimage_inter_image_halfDisc_lifts hp hmm hcov hfinj hT'in
  have hX : T₁.1.1 = Prod.map j (id : ℝ → ℝ) ⁻¹' T.1.1 := hT₁.1 ()
  have hYb : ∀ μ ν, (Y T₁ μ ν).1.1 = Prod.map j (id : ℝ → ℝ) ⁻¹' T'.1.1 := fun μ ν =>
    (hY T₁ hT₁ μ ν).1.1 ()
  -- the heights over a boundary component which goes to the wall component of the chart
  have hheights : ∀ y : S₁, y ∈ (𝓡∂ 2).boundary S₁ → j y = ψ 0 → ∀ p ∈ T₁.1.1,
      p.1 ∈ (𝓡∂ 2).boundary S₁ →
      connectedComponentIn ((𝓡∂ 2).boundary S₁) p.1 =
        connectedComponentIn ((𝓡∂ 2).boundary S₁) y → p.2 ∉ f '' Icc (-1 / 4) (5 / 4) := by
    intro y hy hjy p hpX hpb hcomp
    have hyW : j y ∈ W := by
      rw [hjy]
      exact (hψ.2.2.2 0).2 rfl
    have hsub : j '' connectedComponentIn ((𝓡∂ 2).boundary S₁) y ⊆ W :=
      (hj.image_connectedComponentIn_boundary hy).resolve_right fun hc =>
        Set.disjoint_left.1 hj.disjoint_wall_boundary hyW
          (connectedComponentIn_subset _ _ (hc (mem_image_of_mem j (mem_connectedComponentIn hy))))
    have hpre : IsPreconnected (j '' connectedComponentIn ((𝓡∂ 2).boundary S₁) y) :=
      isPreconnected_connectedComponentIn.image j hj.continuous.continuousOn
    have hmem : j p.1 ∈ connectedComponentIn W (ψ 0) := by
      rw [← hjy]
      refine hpre.subset_connectedComponentIn
        (mem_image_of_mem j (mem_connectedComponentIn hy)) hsub (mem_image_of_mem j ?_)
      rw [← hcomp]
      exact mem_connectedComponentIn hpb
    rw [hX] at hpX
    exact hno (Prod.map j id p) hpX hmem
  have hp0 : j (ψp 0) = ψ 0 := hp 0
  have hm0 : j (ψm 0) = ψ 0 := by
    rw [hmm 0]
    exact congrArg ψ neg_zero
  exact
    { isOrientedHalfDisc_pos := hψp
      isOrientedHalfDisc_neg := hψm
      isHeightChange := hf
      ne := hne
      disjoint_pos := by
        rw [Set.disjoint_left]
        intro q hq hqX
        have hq' : q ∈ Prod.map j (id : ℝ → ℝ) ⁻¹' T.1.1 ∩ Prod.map ψp f '' standardHalfBall :=
          ⟨hX ▸ hqX, hq⟩
        rw [hTp] at hq'
        obtain ⟨p, ⟨hpP, -⟩, -⟩ := hq'
        exact notMem_wallCap p hpP
      inter_neg := by
        rw [hX, hTm]
        exact congrArg (fun A => Prod.map ψm f '' (A ∩ standardHalfBall))
          (Set.ext fun p => mem_wallCap_neg_iff p)
      inter_pos' := fun μ ν => by
        rw [hYb, hT'p]
        exact congrArg (fun A => Prod.map ψp f '' (A ∩ standardHalfBall))
          (Set.ext fun p => mem_wallCapFinger_iff ε p)
      isClosed_diff := fun μ ν => by
        rw [hYb]
        exact hψ.isClosed_preimage_diff_image_halfBall hj.continuous hψm.1.continuous hp hcov
          hne hf T'.isClosed hT'in fun p hp h0 => abs_lt_three_of_mem_wallCapFinger hp.1 h0
      inter_neg' := fun μ ν => by rw [hYb, hT'm]
      diff_eq := fun μ ν => by rw [hX, hYb, hTo, hT'o, hout]
      snd_eq := fun μ ν => by
        rw [(hY T₁ hT₁ μ ν).2, preimage_image_prodMap_of_lifts hp hmm hcov f (wallEndUpper ε),
          preimage_image_prodMap_of_lifts hp hmm hcov f (wallEndLower ε),
          setOf_neg_mem_wallEndUpper, setOf_neg_mem_wallEndLower]
        rfl
      notMem_heights := by
        rintro p hpX hpb (hc | hc)
        · exact hheights (ψp 0) ((hψp.2.2.2 0).2 rfl) hp0 p hpX hpb hc
        · exact hheights (ψm 0) ((hψm.2.2.2 0).2 rfl) hm0 p hpX hpb hc }

end Skein
