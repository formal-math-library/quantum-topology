/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.Cut.CapReduce
import Canon.Lemmas.Skein.Cut.EndExchangeLift
import Canon.Lemmas.Skein.Cut.PairLabelling
import Canon.Lemmas.Skein.Cut.WallHeights
import Canon.Lemmas.Skein.Wall.ArcOff

/-!
# The lifts of a height exchange in normal form through a cut

Let `j` cut the oriented surface `S` along the wall `W`, and let the stated tangles `T` and `T'`
be the two members of a height exchange in normal form
(`Skein.StatedTangle.IsWallEndExchange`): in a chart of the wall, both are two straight strands
through the wall, which cross it in two vertical segments, the higher one over the point `(0, 1)`
of the wall for `T` and over the point `(0, -1)` for `T'`.  The two tangles have the same other
wall ends.  So the lifts of `T` and the lifts of `T'` are both indexed by the labellings of the
other wall ends and a pair of states, and in the two halves of the chart, lifted to the cut
surface, the lifts with a given labelling of the other wall ends form the configuration
`Skein.IsEndExchangeLift`.  The second tangle is treated as the first, in the chart turned by a
half turn.

## Main statements

* `Skein.IsOrientedWallDisc.wallEnds_eq_of_wallEndStrands`,
  `Skein.IsOrientedWallDisc.isClosed_wallEnds_diff`: the wall ends of two strands through the
  wall.
* `Skein.IsCutMap.noEndBetween_of_wall`: ends which are consecutive on a side of the wall.
* `Skein.IsWallCut.lift_wallEndStrands`: a lift of two strands through the wall, in the two
  lifted halves of the chart.
* `Skein.IsWallCut.finsum_lifts_eq_of_isWallEndExchange_of_forall`: the sums over the lifts of
  the two members of a height exchange in normal form agree as soon as the sums over the four
  lifts agree in every configuration `Skein.IsEndExchangeLift`.
-/

open scoped Manifold ContDiff Topology
open Set

universe u

namespace Skein

/-! ### The wall ends of the strands through the wall -/

/-- The image of the higher wall end under a product map is the image of an interval. -/
theorem image_prodMap_wallEndUpper {M : Type*} (ψ : EuclideanSpace ℝ (Fin 2) → M) (f : ℝ → ℝ)
    (ε : ℝ) : Prod.map ψ f '' wallEndUpper ε =
      (fun t : ℝ => (ψ !₂[0, ε], f t)) '' Icc (3 / 4) (5 / 4) := by
  rw [← image_prodMap_setOf_eq_and_eq]
  congr 1
  ext p
  simp only [mem_ofPred_eq, mem_Icc, abs_le]
  constructor <;> rintro ⟨h0, h1, h2, h3⟩ <;> exact ⟨h0, h1, by linarith, by linarith⟩

/-- The image of the lower wall end under a product map is the image of an interval. -/
theorem image_prodMap_wallEndLower {M : Type*} (ψ : EuclideanSpace ℝ (Fin 2) → M) (f : ℝ → ℝ)
    (ε : ℝ) : Prod.map ψ f '' wallEndLower ε =
      (fun t : ℝ => (ψ !₂[0, -ε], f t)) '' Icc (-(1 / 4)) (1 / 4) := by
  rw [← image_prodMap_setOf_eq_and_eq]
  congr 1
  ext p
  simp only [mem_ofPred_eq, mem_Icc, abs_le]

section Images

variable {M : Type*} [TopologicalSpace M] (ψ : EuclideanSpace ℝ (Fin 2) → M) {f : ℝ → ℝ}

/-- The image of the higher wall end under a product map is compact. -/
theorem isCompact_image_wallEndUpper (hf : Continuous f) (ε : ℝ) :
    IsCompact (Prod.map ψ f '' wallEndUpper ε) := by
  rw [image_prodMap_wallEndUpper]
  exact isCompact_Icc.image (continuous_const.prodMk hf)

/-- The image of the lower wall end under a product map is compact. -/
theorem isCompact_image_wallEndLower (hf : Continuous f) (ε : ℝ) :
    IsCompact (Prod.map ψ f '' wallEndLower ε) := by
  rw [image_prodMap_wallEndLower]
  exact isCompact_Icc.image (continuous_const.prodMk hf)

/-- The image of the higher wall end under a product map is connected. -/
theorem isPreconnected_image_wallEndUpper (hf : Continuous f) (ε : ℝ) :
    IsPreconnected (Prod.map ψ f '' wallEndUpper ε) := by
  rw [image_prodMap_wallEndUpper]
  exact isPreconnected_Icc.image _ (continuous_const.prodMk hf).continuousOn

/-- The image of the lower wall end under a product map is connected. -/
theorem isPreconnected_image_wallEndLower (hf : Continuous f) (ε : ℝ) :
    IsPreconnected (Prod.map ψ f '' wallEndLower ε) := by
  rw [image_prodMap_wallEndLower]
  exact isPreconnected_Icc.image _ (continuous_const.prodMk hf).continuousOn

end Images

/-- The image of the higher wall end under a product map is not empty. -/
theorem image_wallEndUpper_nonempty {M : Type*} (ψ : EuclideanSpace ℝ (Fin 2) → M) (f : ℝ → ℝ)
    (ε : ℝ) : (Prod.map ψ f '' wallEndUpper ε).Nonempty := by
  rw [image_prodMap_wallEndUpper]
  exact (nonempty_Icc.2 (by norm_num)).image _

/-- The image of the lower wall end under a product map is not empty. -/
theorem image_wallEndLower_nonempty {M : Type*} (ψ : EuclideanSpace ℝ (Fin 2) → M) (f : ℝ → ℝ)
    (ε : ℝ) : (Prod.map ψ f '' wallEndLower ε).Nonempty := by
  rw [image_prodMap_wallEndLower]
  exact (nonempty_Icc.2 (by norm_num)).image _

/-- The images of a higher and of a lower wall end are disjoint: their heights differ. -/
theorem disjoint_image_wallEndUpper_wallEndLower {X : Type*} {ψ : EuclideanSpace ℝ (Fin 2) → X}
    {f : ℝ → ℝ} (hf : Function.Injective f) (ε ε' : ℝ) :
    Disjoint (Prod.map ψ f '' wallEndUpper ε) (Prod.map ψ f '' wallEndLower ε') := by
  rw [Set.disjoint_left]
  rintro _ ⟨p, ⟨-, -, hp⟩, rfl⟩ ⟨q, ⟨-, -, hq⟩, he⟩
  have h : q.2 = p.2 := hf (congrArg Prod.snd he)
  rw [abs_le] at hp hq
  linarith

/-- The points over the wall line of the two strands through the wall are the two wall ends. -/
theorem wallEndStrands_inter_wall {ε : ℝ} (hε : ε = 1 ∨ ε = -1) :
    {p | p ∈ wallEndStrands ε ∧ p.1 0 = 0} ∩ wallBall = wallEndUpper ε ∪ wallEndLower ε := by
  ext p
  constructor
  · rintro ⟨⟨⟨h1, h2⟩ | ⟨h1, h2⟩, h0⟩, -⟩
    · rw [h0, add_zero, sub_zero, Real.smoothTransition.one, one_mul] at h2
      exact Or.inl ⟨h0, h1, h2⟩
    · exact Or.inr ⟨h0, h1, h2⟩
  · intro hp
    refine ⟨⟨?_, ?_⟩, wallEndUpper_union_wallEndLower_subset hε hp⟩
    · rcases hp with ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩
      · refine Or.inl ⟨h1, ?_⟩
        rw [h0, add_zero, sub_zero, Real.smoothTransition.one, one_mul]
        exact h2
      · exact Or.inr ⟨h1, h2⟩
    · rcases hp with ⟨h0, -, -⟩ | ⟨h0, -, -⟩ <;> exact h0

/-- The lower end of the returning arc of sign `-1` is the lower end of the standard
pictures. -/
theorem turnEndLower_neg_one : turnEndLower (-1) = lowerEnd := by
  ext p
  simp only [mem_ofPred_eq, neg_neg]

/-! ### The half turn -/

/-- The half turn of the thickened plane about the vertical axis preserves the standard box. -/
theorem image_neg_wallBall :
    (fun p : EuclideanSpace ℝ (Fin 2) × ℝ => (-p.1, p.2)) '' wallBall = wallBall := by
  ext p
  constructor
  · rintro ⟨q, hq, rfl⟩
    exact ⟨fun k => by simpa using hq.1 k, hq.2⟩
  · intro hp
    exact ⟨(-p.1, p.2), ⟨fun k => by simpa using hp.1 k, hp.2⟩, by simp⟩

/-- The half turn of the thickened plane about the vertical axis exchanges the two pictures of
strands through the wall. -/
theorem image_neg_wallEndStrands_one :
    (fun p : EuclideanSpace ℝ (Fin 2) × ℝ => (-p.1, p.2)) '' (wallEndStrands 1 ∩ wallBall) =
      wallEndStrands (-1) ∩ wallBall := by
  have key : ∀ p : EuclideanSpace ℝ (Fin 2) × ℝ,
      ((-p.1, p.2) : EuclideanSpace ℝ (Fin 2) × ℝ) ∈ wallEndStrands 1 ↔
        p ∈ wallEndStrands (-1) := by
    intro p
    simp only [mem_ofPred_eq, mem_union, PiLp.neg_apply, sub_neg_eq_add, neg_inj, neg_neg]
    rw [← sub_eq_add_neg, mul_comm, neg_eq_iff_eq_neg]
  ext p
  constructor
  · rintro ⟨q, ⟨hq, hqB⟩, rfl⟩
    refine ⟨(key _).1 ?_, fun k => by simpa using hqB.1 k, hqB.2⟩
    simpa using hq
  · rintro ⟨hp, hpB⟩
    exact ⟨(-p.1, p.2), ⟨(key p).2 hp, fun k => by simpa using hpB.1 k, hpB.2⟩, by simp⟩

/-! ### Wall charts -/

/-- A change of heights is an open map. -/
theorem IsHeightChange.isOpenMap {f : ℝ → ℝ} (hf : IsHeightChange f) : IsOpenMap f :=
  isOpenMap_of_hasStrictDerivAt (fun _ => hf.1.hasStrictDerivAt (by simp)) fun x => (hf.2 x).ne'

section WallChart

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S]
  [IsManifold I ∞ S] {o : Manifold.Orientation I S} {W : Set S}
  {ψ : EuclideanSpace ℝ (Fin 2) → S} {f : ℝ → ℝ} {ε : ℝ} {T : StatedSurfaceTangle I S}

/-- **The wall ends of two strands through the wall.**  The wall ends of a stated tangle which
is, in the box of a wall chart, the two strands through the wall of the normal form are its wall
ends outside the box and the two wall ends of the strands. -/
theorem IsOrientedWallDisc.wallEnds_eq_of_wallEndStrands (hψ : IsOrientedWallDisc o W ψ)
    (hε : ε = 1 ∨ ε = -1)
    (hTB : T.1.1 ∩ Prod.map ψ f '' wallBall = Prod.map ψ f '' (wallEndStrands ε ∩ wallBall)) :
    wallEnds W T = wallEnds W T \ Prod.map ψ f '' wallBall ∪ Prod.map ψ f '' wallEndUpper ε ∪
      Prod.map ψ f '' wallEndLower ε := by
  have h := hψ.wall_inter_image_wallBall hTB
  rw [wallEndStrands_inter_wall hε, image_union] at h
  rw [union_assoc, ← h]
  exact (sdiff_union_inter _ _).symm

/-- The wall ends outside the box of a stated tangle which is, in the box of a wall chart, the
two strands through the wall of the normal form, form a closed set when all the wall ends do:
the two strands cross the wall inside the open box. -/
theorem IsOrientedWallDisc.isClosed_wallEnds_diff [CompleteSpace E]
    (hψ : IsOrientedWallDisc o W ψ) (hf : IsHeightChange f) (hε : ε = 1 ∨ ε = -1)
    (hTB : T.1.1 ∩ Prod.map ψ f '' wallBall = Prod.map ψ f '' (wallEndStrands ε ∩ wallBall))
    (hc : IsClosed (wallEnds W T)) : IsClosed (wallEnds W T \ Prod.map ψ f '' wallBall) := by
  set U : Set (EuclideanSpace ℝ (Fin 2) × ℝ) := {x | |x 0| < 3 ∧ |x 1| < 3} ×ˢ Ioo (-3) 3 with hU
  have hUo : IsOpen U := by
    have h0 : Continuous fun x : EuclideanSpace ℝ (Fin 2) => |x 0| := by fun_prop
    have h1 : Continuous fun x : EuclideanSpace ℝ (Fin 2) => |x 1| := by fun_prop
    exact ((isOpen_lt h0 continuous_const).inter (isOpen_lt h1 continuous_const)).prod isOpen_Ioo
  have hUB : U ⊆ wallBall := by
    rintro p ⟨⟨h0, h1⟩, h2⟩
    refine ⟨fun k => ?_, h2.1.le, h2.2.le⟩
    fin_cases k
    · exact h0.le
    · exact h1.le
  have hO : IsOpen (Prod.map ψ f '' U) := (hψ.isOpenMap.prodMap hf.isOpenMap) U hUo
  have hε' : |ε| < 3 ∧ |-ε| < 3 := by
    rcases hε with rfl | rfl <;> norm_num
  have hends : wallEndUpper ε ∪ wallEndLower ε ⊆ U := by
    rintro p (⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩)
    · rw [abs_le] at h2
      exact ⟨⟨by simp [h0], by simpa [h1] using hε'.1⟩, by linarith, by linarith⟩
    · rw [abs_le] at h2
      exact ⟨⟨by simp [h0], by simpa [h1] using hε'.2⟩, by linarith, by linarith⟩
  have heq : wallEnds W T \ Prod.map ψ f '' wallBall = wallEnds W T \ Prod.map ψ f '' U := by
    refine Subset.antisymm (sdiff_subset_sdiff_right (image_mono hUB))
      fun p hp => ⟨hp.1, fun hB => ?_⟩
    have h := hψ.wall_inter_image_wallBall hTB
    rw [wallEndStrands_inter_wall hε] at h
    have hp' : p ∈ Prod.map ψ f '' (wallEndUpper ε ∪ wallEndLower ε) := by
      rw [← h]
      exact ⟨hp.1, hB⟩
    exact hp.2 (image_mono hends hp')
  rw [heq]
  exact hc.sdiff hO

end WallChart


/-! ### The lifts of two strands through the wall -/

variable {S₁ S : Type u} [TopologicalSpace S₁] [ChartedSpace (EuclideanHalfSpace 2) S₁]
  [IsManifold (𝓡∂ 2) ∞ S₁] [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] {o₁ : Manifold.Orientation (𝓡∂ 2) S₁}
  {o : Manifold.Orientation (𝓡∂ 2) S} {j : S₁ → S} {W : Set S}
  {ψ : EuclideanSpace ℝ (Fin 2) → S} {ψp ψm : EuclideanHalfSpace 2 → S₁} {f : ℝ → ℝ}

open IsSplittingHom

/-- The preimage of a state with two more ends, when the preimage of each of the two ends
consists of two parts. -/
private theorem preimage_addEnds_union {α β L : Type*} (g : α → β) (Λ T : L → Set β)
    {A B : Set β} {Up Um Vp Vm : Set α} (hA : g ⁻¹' A = Up ∪ Um) (hB : g ⁻¹' B = Vp ∪ Vm)
    (μ ν : L) :
    (fun l => g ⁻¹' (addEnds Λ A B μ ν l ∪ T l)) =
      addEnds (addEnds (fun l => g ⁻¹' (Λ l ∪ T l)) Um Vm μ ν) Up Vp μ ν := by
  funext l
  ext p
  have hpA : g p ∈ A ↔ p ∈ Up ∨ p ∈ Um := by
    rw [← mem_preimage, hA]
    rfl
  have hpB : g p ∈ B ↔ p ∈ Vp ∨ p ∈ Vm := by
    rw [← mem_preimage, hB]
    rfl
  simp only [addEnds, mem_preimage, mem_union, mem_ofPred_eq, hpA, hpB]
  tauto

/-- **Consecutive ends on a side of the wall.**  Let `ψp`, `ψm` be the lifts of the two halves
of a wall chart `ψ` to the cut surface, and let `A` be a set of the thickened surface no point
of which outside the box of the chart, over the connected component of the wall through the
chart, has its height in `f '' [a, b]`.  Then no boundary point of the preimage of `A` outside
the half-box of `ψp`, over the boundary component of `ψp`, has its height between `f a` and
`f b`: the boundary component of `ψp` lies over one connected component of the wall, and meets
the half-box of `ψm` nowhere. -/
theorem IsCutMap.noEndBetween_of_wall (hj : IsCutMap j W) (hψ : IsOrientedWallDisc o W ψ)
    (hψp : IsOrientedHalfDisc o₁ ψp) (hf : IsHeightChange f) (hp : ∀ x, j (ψp x) = ψ x.1)
    (hne : ∀ x ∈ standardHalfDisc, ∀ y ∈ standardHalfDisc, ψp x ≠ ψm y)
    (hcov : ∀ (w : S₁) (x : EuclideanSpace ℝ (Fin 2)), j w = ψ x →
      (∃ hx : 0 ≤ x 0, w = ψp ⟨x, hx⟩) ∨ ∃ hx : 0 ≤ (-x) 0, w = ψm ⟨-x, hx⟩)
    {A : Set (S × ℝ)} {a b : ℝ}
    (hwin : ∀ p ∈ A \ Prod.map ψ f '' wallBall, p.1 ∈ connectedComponentIn W (ψ 0) →
      p.2 ∉ f '' Icc a b)
    {V U : Set (S₁ × ℝ)} (hV : ∀ q ∈ V, f a ≤ q.2) (hU : ∀ q ∈ U, q.2 ≤ f b) :
    NoEndBetween (𝓡∂ 2) (Prod.map j (id : ℝ → ℝ) ⁻¹' A \ Prod.map ψp f '' standardHalfBall)
      (ψp 0) V U := by
  intro p hpA hpb hcomp q hq q' hq' hmem
  have hmono : StrictMono f := strictMono_of_deriv_pos hf.2
  have h0b : ψp 0 ∈ (𝓡∂ 2).boundary S₁ := (hψp.2.2.2 0).2 rfl
  have h1 : p.1 ∈ connectedComponentIn ((𝓡∂ 2).boundary S₁) (ψp 0) := by
    rw [← hcomp]
    exact mem_connectedComponentIn hpb
  have hψ0 : j (ψp 0) = ψ 0 := hp 0
  have hW0 : j (ψp 0) ∈ W := by
    rw [hψ0]
    exact (hψ.2.2.2 0).2 rfl
  have hsubW : j '' connectedComponentIn ((𝓡∂ 2).boundary S₁) (ψp 0) ⊆ W :=
    (hj.image_connectedComponentIn_boundary h0b).resolve_right fun h =>
      Set.disjoint_left.1 hj.disjoint_wall_boundary hW0
        (connectedComponentIn_subset _ _ (h (mem_image_of_mem j (mem_connectedComponentIn h0b))))
  have h2 : j p.1 ∈ connectedComponentIn W (ψ 0) := by
    have hpre : IsPreconnected (j '' connectedComponentIn ((𝓡∂ 2).boundary S₁) (ψp 0)) :=
      isPreconnected_connectedComponentIn.image j hj.continuous.continuousOn
    have hsub := hpre.subset_connectedComponentIn
      (mem_image_of_mem j (mem_connectedComponentIn h0b)) hsubW
    rw [hψ0] at hsub
    exact hsub (mem_image_of_mem j h1)
  by_cases hbox : Prod.map j (id : ℝ → ℝ) p ∈ Prod.map ψ f '' wallBall
  · obtain ⟨⟨x, s⟩, hxs, he⟩ := hbox
    have hjx : j p.1 = ψ x := (congrArg Prod.fst he).symm
    have hs : f s = p.2 := congrArg Prod.snd he
    rcases hcov p.1 x hjx with ⟨hx, hpx⟩ | ⟨hx, hpx⟩
    · exact hpA.2 ⟨(⟨x, hx⟩, s), ⟨hxs.1, hxs.2⟩, Prod.ext hpx.symm hs⟩
    · -- the point lies on the boundary line of the second chart
      have hxW : x 0 = 0 := by
        refine (hψ.2.2.2 x).1 ?_
        rw [← hjx]
        exact hsubW (mem_image_of_mem j h1)
      have hy : ψp ⟨x, hxW.ge⟩ ∈ connectedComponentIn ((𝓡∂ 2).boundary S₁) (ψp 0) :=
        hψp.mem_connectedComponentIn_boundary hxW
      have he' : ψp ⟨x, hxW.ge⟩ = p.1 := by
        refine hj.eq_of_mem_component _ _ ?_ ?_
        · rw [hp, hjx]
        · rw [← connectedComponentIn_eq hy]
          exact h1
      refine hne ⟨x, hxW.ge⟩ hxs.1 ⟨-x, hx⟩ (fun k => ?_) (he'.trans hpx)
      simpa using hxs.1 k
  · refine hwin (Prod.map j id p) ⟨hpA.1, hbox⟩ h2 ?_
    have hab : a ≤ b :=
      hmono.le_iff_le.1 (((hV q hq).trans hmem.1).trans (hmem.2.trans (hU q' hq')))
    exact intermediate_value_Icc hab hf.1.continuous.continuousOn
      ⟨(hV q hq).trans hmem.1, hmem.2.trans (hU q' hq')⟩


/-- **The lifts of two strands through the wall.**  Let `ψp`, `ψm` be the lifts of the two
halves of a wall chart `ψ` to the cut surface, and let the stated tangle `T`, transverse to the
wall, be in the box of the chart the two strands through the wall of the normal form, the strand
over `x₁ = 1` being the higher one on the wall.  Then a lift of `T` whose states over the wall
are `Λ₀` outside the box, `μ` on the higher and `ν` on the lower wall end of the strands, is the
pair of mirrored strands in the half-box of `ψp` and the pair of standard strands in the half-box
of `ψm`; outside the two half-boxes it is the preimage of `T`; its states are those of `T` and
`Λ₀`, with `μ` on the two higher and `ν` on the two lower ends in the half-boxes; and its two
ends in the half-box of `ψp` are consecutive, if no other point of `T` over the connected
component of the wall through the chart has its height between those of the two wall ends. -/
theorem IsWallCut.lift_wallEndStrands [T2Space S₁] (h : IsWallCut o₁ o j W)
    (hψ : IsOrientedWallDisc o W ψ) (hf : IsHeightChange f) (hψp : IsOrientedHalfDisc o₁ ψp)
    (hp : ∀ x, j (ψp x) = ψ x.1) (hm : ∀ x, j (ψm x) = ψ (-x.1))
    (hne : ∀ x ∈ standardHalfDisc, ∀ y ∈ standardHalfDisc, ψp x ≠ ψm y)
    (hcov : ∀ (w : S₁) (x : EuclideanSpace ℝ (Fin 2)), j w = ψ x →
      (∃ hx : 0 ≤ x 0, w = ψp ⟨x, hx⟩) ∨ ∃ hx : 0 ≤ (-x) 0, w = ψm ⟨-x, hx⟩)
    {T : StatedSurfaceTangle (𝓡∂ 2) S} (hT : T.IsWallTransverse W)
    (hTB : T.1.1 ∩ Prod.map ψ f '' wallBall = Prod.map ψ f '' (wallEndStrands 1 ∩ wallBall))
    (hwin : ∀ p ∈ T.1.1 \ Prod.map ψ f '' wallBall, p.1 ∈ connectedComponentIn W (ψ 0) →
      p.2 ∉ f '' Icc (-1 / 4) (5 / 4))
    {Λ₀ : ℤˣ → Set (S × ℝ)} {μ ν : ℤˣ} {T₁ : StatedSurfaceTangle (𝓡∂ 2) S₁}
    (hT₁ : T₁ ∈ lifts j T)
    (hlab : wallLabels (fun _ : Unit => j) W (fun _ => T₁) =
      addEnds Λ₀ (Prod.map ψ f '' wallEndUpper 1) (Prod.map ψ f '' wallEndLower 1) μ ν) :
    T₁.1.1 ∩ Prod.map ψp f '' standardHalfBall =
        Prod.map ψp f '' (endStrandsNeg ∩ standardHalfBall) ∧
      T₁.1.1 ∩ Prod.map ψm f '' standardHalfBall =
        Prod.map ψm f '' (endStrands ∩ standardHalfBall) ∧
      T₁.1.1 \ (Prod.map ψp f '' standardHalfBall ∪ Prod.map ψm f '' standardHalfBall) =
        Prod.map j (id : ℝ → ℝ) ⁻¹' (T.1.1 \ Prod.map ψ f '' wallBall) ∧
      T₁.1.2 = addEnds (addEnds (fun l => Prod.map j (id : ℝ → ℝ) ⁻¹' (Λ₀ l ∪ T.1.2 l))
          (Prod.map ψm f '' upperEnd) (Prod.map ψm f '' lowerEnd) μ ν)
        (Prod.map ψp f '' turnEndUpper 1) (Prod.map ψp f '' turnEndLower 1) μ ν ∧
      NoEndBetween (𝓡∂ 2) (T₁.1.1 \ Prod.map ψp f '' standardHalfBall) (ψp 0)
        (Prod.map ψp f '' turnEndLower 1) (Prod.map ψp f '' turnEndUpper 1) := by
  have hj := h.isCutMap
  have hmono : StrictMono f := strictMono_of_deriv_pos hf.2
  have hΛ : IsWallLabelling (wallEnds W T)
      (addEnds Λ₀ (Prod.map ψ f '' wallEndUpper 1) (Prod.map ψ f '' wallEndLower 1) μ ν) := by
    rw [← hlab]
    exact hj.isWallLabelling_wallLabels hT hT₁
  have hT₁eq := hj.eq_preimage_of_mem_lifts hT hΛ hT₁ hlab
  have h1 : T₁.1.1 = Prod.map j (id : ℝ → ℝ) ⁻¹' T.1.1 := congrArg Prod.fst hT₁eq
  have h2 : T₁.1.2 = fun l => Prod.map j (id : ℝ → ℝ) ⁻¹'
      (addEnds Λ₀ (Prod.map ψ f '' wallEndUpper 1) (Prod.map ψ f '' wallEndLower 1) μ ν l ∪
        T.1.2 l) := congrArg Prod.snd hT₁eq
  obtain ⟨hPp, hPm, hPd⟩ := hψ.preimage_inter_image_halfDisc_lifts hp hm hcov hmono.injective hTB
  have e1 : {p : EuclideanHalfSpace 2 × ℝ |
      ((p.1.1, p.2) : EuclideanSpace ℝ (Fin 2) × ℝ) ∈ wallEndStrands 1} = endStrandsNeg :=
    Set.ext mem_wallEndStrands_one_iff
  have e2 : {p : EuclideanHalfSpace 2 × ℝ |
      ((-p.1.1, p.2) : EuclideanSpace ℝ (Fin 2) × ℝ) ∈ wallEndStrands 1} = endStrands :=
    Set.ext mem_wallEndStrands_one_neg_iff
  rw [e1] at hPp
  rw [e2] at hPm
  refine ⟨by rw [h1]; exact hPp, by rw [h1]; exact hPm, by rw [h1]; exact hPd, ?_, ?_⟩
  · have hA := preimage_image_prodMap_of_lifts hp hm hcov f (wallEndUpper 1)
    have hB := preimage_image_prodMap_of_lifts hp hm hcov f (wallEndLower 1)
    have eA : {p : EuclideanHalfSpace 2 × ℝ |
        ((-p.1.1, p.2) : EuclideanSpace ℝ (Fin 2) × ℝ) ∈ wallEndUpper 1} = upperEnd :=
      setOf_neg_mem_wallEndUpper 1
    have eB : {p : EuclideanHalfSpace 2 × ℝ |
        ((-p.1.1, p.2) : EuclideanSpace ℝ (Fin 2) × ℝ) ∈ wallEndLower 1} = lowerEnd := by
      rw [← turnEndLower_neg_one]
      exact setOf_neg_mem_wallEndLower 1
    rw [eA] at hA
    rw [eB] at hB
    rw [h2]
    exact preimage_addEnds_union _ _ _ hA hB μ ν
  · rw [h1]
    refine hj.noEndBetween_of_wall hψ hψp hf hp hne hcov hwin ?_ ?_
    · rintro _ ⟨q, ⟨-, -, hq⟩, rfl⟩
      exact hmono.monotone (by linarith [(abs_le.1 hq).1])
    · rintro _ ⟨q, ⟨-, -, hq⟩, rfl⟩
      exact hmono.monotone (by linarith [(abs_le.1 hq).2])


/-- **The state sums of a height exchange in normal form, reduced to the lifts.**  Let `j` cut
the oriented surface `S` along the wall `W`, and let the stated tangles `T` and `T'`, transverse
to the wall, be the two members of a height exchange in normal form.  Then the sum of a function
`g` over the lifts of `T` equals its sum over the lifts of `T'` as soon as, for every
configuration of lifts of a height exchange in normal form (`Skein.IsEndExchangeLift`) in the
cut surface, the sum of `g` over the four lifts of the first tangle equals its sum over the four
lifts of the second. -/
theorem IsWallCut.finsum_lifts_eq_of_isWallEndExchange_of_forall [T2Space S₁]
    (h : IsWallCut o₁ o j W) {T T' : StatedSurfaceTangle (𝓡∂ 2) S} (hT : T.IsWallTransverse W)
    (hT' : T'.IsWallTransverse W) (hm : StatedTangle.IsWallEndExchange o W T T')
    {M : Type*} [AddCommMonoid M] (g : StatedSurfaceTangle (𝓡∂ 2) S₁ → M)
    (key : ∀ (ψp ψm : EuclideanHalfSpace 2 → S₁) (f : ℝ → ℝ) (E : ℤˣ → Set (S₁ × ℝ))
      (X Y : ℤˣ → ℤˣ → StatedSurfaceTangle (𝓡∂ 2) S₁), IsEndExchangeLift o₁ ψp ψm f E X Y →
      ∑ μ, ∑ ν, g (X μ ν) = ∑ μ, ∑ ν, g (Y μ ν)) :
    ∑ᶠ T₁ ∈ lifts j T, g T₁ = ∑ᶠ T₁ ∈ lifts j T', g T₁ := by
  have hj := h.isCutMap
  have := hj.t2Space
  obtain ⟨ψ, f, hψ, hf, hTB, hTB', hout, hst, hwin⟩ := hm
  obtain ⟨ψp, ψm, hψp, hψm, hp, hm', hne, hcov⟩ := h.exists_halfDisc_lifts hψ
  have hmono : StrictMono f := strictMono_of_deriv_pos hf.2
  have hfc : Continuous f := hf.1.continuous
  have hε : (1 : ℝ) = 1 ∨ (1 : ℝ) = -1 := Or.inl rfl
  -- the half turn of the chart, in which the second tangle is the picture of the first
  have hψ' : IsOrientedWallDisc o W fun x => ψ (-x) := hψ.comp_neg
  have himg : ∀ X : Set (EuclideanSpace ℝ (Fin 2) × ℝ), Prod.map (fun x => ψ (-x)) f '' X =
      Prod.map ψ f '' ((fun p : EuclideanSpace ℝ (Fin 2) × ℝ => (-p.1, p.2)) '' X) :=
    fun X => by
      rw [image_image]
      rfl
  have hBox : Prod.map (fun x => ψ (-x)) f '' wallBall = Prod.map ψ f '' wallBall := by
    rw [himg, image_neg_wallBall]
  have hTB'' : T'.1.1 ∩ Prod.map (fun x => ψ (-x)) f '' wallBall =
      Prod.map (fun x => ψ (-x)) f '' (wallEndStrands 1 ∩ wallBall) := by
    rw [hBox, himg, image_neg_wallEndStrands_one]
    exact hTB'
  have hp' : ∀ x, j (ψp x) = (fun x => ψ (-x)) (-x.1) := fun x => by
    rw [hp x]
    exact (congrArg ψ (neg_neg _)).symm
  have hne' : ∀ x ∈ standardHalfDisc, ∀ y ∈ standardHalfDisc, ψm x ≠ ψp y :=
    fun x hx y hy => (hne y hy x hx).symm
  have hcov' : ∀ (w : S₁) (x : EuclideanSpace ℝ (Fin 2)), j w = (fun x => ψ (-x)) x →
      (∃ hx : 0 ≤ x 0, w = ψm ⟨x, hx⟩) ∨ ∃ hx : 0 ≤ (-x) 0, w = ψp ⟨-x, hx⟩ := by
    intro w x hw
    rcases hcov w (-x) hw with ⟨hx, e⟩ | ⟨hx, e⟩
    · exact Or.inr ⟨hx, e⟩
    · refine Or.inl ⟨by simpa using hx, ?_⟩
      rw [e]
      congr 1
      exact Subtype.ext (neg_neg x)
  -- the windows of heights
  have hwin₁ : ∀ p ∈ T.1.1 \ Prod.map ψ f '' wallBall, p.1 ∈ connectedComponentIn W (ψ 0) →
      p.2 ∉ f '' Icc (-1 / 4) (5 / 4) := fun p hp hc hmem =>
    hwin p hp hc (image_mono (Icc_subset_Icc (by norm_num) (by norm_num)) hmem)
  have hwin₂ : ∀ p ∈ T'.1.1 \ Prod.map (fun x => ψ (-x)) f '' wallBall,
      p.1 ∈ connectedComponentIn W ((fun x => ψ (-x)) 0) →
      p.2 ∉ f '' Icc (-1 / 4) (5 / 4) := by
    intro p hp hc
    rw [hBox, ← hout] at hp
    refine hwin₁ p hp ?_
    simpa using hc
  -- the wall ends
  have hE₀ : wallEnds W T' \ Prod.map (fun x => ψ (-x)) f '' wallBall =
      wallEnds W T \ Prod.map ψ f '' wallBall := by
    rw [hBox]
    ext p
    have hiff : p ∈ T.1.1 \ Prod.map ψ f '' wallBall ↔ p ∈ T'.1.1 \ Prod.map ψ f '' wallBall := by
      rw [hout]
    exact ⟨fun hp => ⟨⟨(hiff.2 ⟨hp.1.1, hp.2⟩).1, hp.1.2⟩, hp.2⟩,
      fun hp => ⟨⟨(hiff.1 ⟨hp.1.1, hp.2⟩).1, hp.1.2⟩, hp.2⟩⟩
  have hW := hψ.wallEnds_eq_of_wallEndStrands hε hTB
  have hW' := hψ'.wallEnds_eq_of_wallEndStrands hε hTB''
  rw [hE₀] at hW'
  have hsubU : Prod.map ψ f '' wallEndUpper 1 ⊆ Prod.map ψ f '' wallBall :=
    image_mono (subset_union_left.trans (wallEndUpper_union_wallEndLower_subset hε))
  have hsubL : Prod.map ψ f '' wallEndLower 1 ⊆ Prod.map ψ f '' wallBall :=
    image_mono (subset_union_right.trans (wallEndUpper_union_wallEndLower_subset hε))
  have hsubU' : Prod.map (fun x => ψ (-x)) f '' wallEndUpper 1 ⊆ Prod.map ψ f '' wallBall := by
    rw [← hBox]
    exact image_mono (subset_union_left.trans (wallEndUpper_union_wallEndLower_subset hε))
  have hsubL' : Prod.map (fun x => ψ (-x)) f '' wallEndLower 1 ⊆ Prod.map ψ f '' wallBall := by
    rw [← hBox]
    exact image_mono (subset_union_right.trans (wallEndUpper_union_wallEndLower_subset hε))
  have hdisj : ∀ {A : Set (S × ℝ)}, A ⊆ Prod.map ψ f '' wallBall →
      Disjoint A (wallEnds W T \ Prod.map ψ f '' wallBall) := fun hA =>
    Set.disjoint_left.2 fun p hp hp' => hp'.2 (hA hp)
  refine hj.finsum_lifts_eq_of_addEnds hT hT' hW hW'
    (hψ.isClosed_wallEnds_diff hf hε hTB (hj.isClosed_wallEnds hT))
    (isCompact_image_wallEndUpper _ hfc 1).isClosed (isPreconnected_image_wallEndUpper _ hfc 1)
    (image_wallEndUpper_nonempty _ f 1) (isCompact_image_wallEndLower _ hfc 1).isClosed
    (isPreconnected_image_wallEndLower _ hfc 1) (image_wallEndLower_nonempty _ f 1)
    (disjoint_image_wallEndUpper_wallEndLower hmono.injective 1 1) (hdisj hsubU) (hdisj hsubL)
    (isCompact_image_wallEndUpper _ hfc 1).isClosed (isPreconnected_image_wallEndUpper _ hfc 1)
    (image_wallEndUpper_nonempty _ f 1) (isCompact_image_wallEndLower _ hfc 1).isClosed
    (isPreconnected_image_wallEndLower _ hfc 1) (image_wallEndLower_nonempty _ f 1)
    (disjoint_image_wallEndUpper_wallEndLower hmono.injective 1 1) (hdisj hsubU') (hdisj hsubL')
    g g ?_
  intro Λ₀ hΛ₀ L L' hL hL'
  have hX := fun μ ν => h.lift_wallEndStrands hψ hf hψp hp hm' hne hcov hT hTB hwin₁
    (hL μ ν).1 (hL μ ν).2
  have hY := fun μ ν => h.lift_wallEndStrands hψ' hf hψm hm' hp' hne' hcov' hT' hTB'' hwin₂
    (hL' μ ν).1 (hL' μ ν).2
  refine key ψp ψm f (fun l => Prod.map j (id : ℝ → ℝ) ⁻¹' (Λ₀ l ∪ T.1.2 l)) L L'
    ⟨hψp, hψm, hf, hne, fun μ ν => (hX μ ν).1, fun μ ν => (hX μ ν).2.1,
      fun μ ν => (hY μ ν).2.1, fun μ ν => (hY μ ν).1, fun μ ν μ' ν' => ?_, fun l => ?_,
      fun μ ν => (hX μ ν).2.2.2.1, fun μ ν => ?_, fun μ ν => (hX μ ν).2.2.2.2,
      fun μ ν => (hY μ ν).2.2.2.2⟩
  · rw [(hX μ ν).2.2.1, union_comm, (hY μ' ν').2.2.1, hBox, hout]
  · rw [Set.disjoint_left]
    intro q hq hbox
    have hqBox : Prod.map j (id : ℝ → ℝ) q ∈ Prod.map ψ f '' wallBall := by
      rcases hbox with ⟨p, hpB, rfl⟩ | ⟨p, hpB, rfl⟩
      · exact ⟨(p.1.1, p.2), ⟨hpB.1, hpB.2⟩, Prod.ext (hp p.1).symm rfl⟩
      · exact ⟨(-p.1.1, p.2), ⟨fun k => by simpa using hpB.1 k, hpB.2⟩,
          Prod.ext (hm' p.1).symm rfl⟩
    rcases hq with hq | hq
    · exact (hΛ₀.1 l hq).2 hqBox
    · obtain ⟨x, -, he⟩ := hqBox
      have hb : j q.1 ∈ (𝓡∂ 2).boundary S := T.fst_mem_of_mem_ends hq
      have he' : ψ x.1 = j q.1 := congrArg Prod.fst he
      rw [← he'] at hb
      exact Set.disjoint_left.1 (𝓡∂ 2).disjoint_interior_boundary (hψ.isInteriorPoint x.1) hb
  · rw [(hY μ ν).2.2.2.1, hst]

end Skein
