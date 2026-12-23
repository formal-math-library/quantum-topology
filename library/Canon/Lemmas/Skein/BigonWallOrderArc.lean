/-
The order of the ends on a wall of the strip, for a union with a trivial arc.
-/
import Canon.Lemmas.Skein.BigonWallOrder
import Canon.Lemmas.Skein.BigonWallOrderBounds

/-!
# The ends on the wall of a trivial arc, in order

A union of a stated tangle of the strip `[0, 1] × ℝ` with a trivial arc at a wall is moved, member
by member, by one shear along the walls (`Skein.Bigon.wallMove`) to a union with the same
picture in which the ends of the tangle on the wall of the arc are in order
(`Skein.Bigon.IsWallOrdered`) and the half-ball of the picture lies in a gap of these ends
(`Skein.Bigon.IsWallGap`).

The heights of the half-ball are first shrunk to a little more than the heights `[-1/4, 5/4]` of
the picture (`Skein.Bigon.exists_heightShrink_of_notMem`), so that no end on the wall has a
height of the half-ball; the shear (`Skein.Bigon.exists_wallOrder_shear`) is then the identity
at these heights, and neither the picture nor the chart changes.

## Main results

* `Skein.Bigon.snd_mem_Icc_of_mem_returnArc`: the standard trivial arc lies at the heights
  `[-1/4, 5/4]`.
* `Skein.Bigon.exists_wallOrdered_of_isTrivialArcUnion`: the union with a trivial arc with the
  ends on its wall in order and its half-ball in a gap.
-/

open scoped Manifold ContDiff
open Set Function

noncomputable section

namespace Skein

namespace Bigon

/-! ### The heights of the standard trivial arc -/

/-- The standard trivial arc lies at the heights `[-1/4, 5/4]`. -/
theorem snd_mem_Icc_of_mem_returnArc {q : EuclideanHalfSpace 2 × ℝ} (hq : q ∈ returnArc) :
    q.2 ∈ Icc (-1 / 4 : ℝ) (5 / 4) := by
  obtain ⟨h1, h2⟩ := hq
  have h0 : 0 ≤ q.1.1 0 := q.1.2
  have h3 : |q.1.1 1| ≤ 1 := abs_le_one_iff_mul_self_le_one.2 (by nlinarith)
  rw [abs_le] at h2 h3
  constructor <;> linarith [h2.1, h2.2, h3.1, h3.2]

/-! ### The union with a trivial arc -/

/-- **The ends on the wall of a trivial arc, in order.**  A union with a trivial arc is
isotopic, member by member, to one whose tangle `T₁` has a parametrisation with the ends on the
wall of the picture in order and the half-ball of the picture in a gap of these ends. -/
theorem exists_wallOrdered_of_isTrivialArcUnion {μ ν : ℤˣ}
    {T T' : StatedSurfaceTangle ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)) (Icc (0 : ℝ) 1 × ℝ)}
    (hT : StatedTangle.IsTrivialArcUnion orientation μ ν T T') :
    ∃ (T₁ T₁' : StatedSurfaceTangle ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)) (Icc (0 : ℝ) 1 × ℝ))
      (ψ : EuclideanHalfSpace 2 → Icc (0 : ℝ) 1 × ℝ) (f : ℝ → ℝ)
      (n m : ℕ) (c : Fin n → ℝ × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ)
      (a : Fin m → ℝ × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ) (σ : Fin m → Bool → ℤˣ)
      (hc : IsTangleParam ((𝓡∂ 1).prod 𝓘(ℝ, ℝ))
        (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ)) c a),
      T.IsotopicB T₁ ∧ T'.IsotopicB T₁' ∧ T₁ = StatedTangle.ofParam hc σ ∧
      IsOrientedHalfDisc orientation ψ ∧ IsHeightChange f ∧
      Disjoint (Prod.map ψ f '' standardHalfBall) T₁.1.1 ∧
      T₁'.1.1 = T₁.1.1 ∪ Prod.map ψ f '' returnArc ∧
      T₁'.1.2 = addEnds T₁.1.2 (Prod.map ψ f '' upperEnd) (Prod.map ψ f '' lowerEnd) μ ν ∧
      IsWallOrdered a ((ψ 0).1 : ℝ) ∧ IsWallGap a ψ f := by
  obtain ⟨ψ, f, hψ, hf, hdisj, hno, hB', he'⟩ := hT
  obtain ⟨n, m, c, a, σ, hc, hB, he⟩ := T.2
  obtain ⟨n', m', c', a', σ', hc', hB₁, he₁⟩ := T'.2
  have hTeq : T = StatedTangle.ofParam hc σ := Subtype.ext (Prod.ext hB he)
  have hTeq' : T' = StatedTangle.ofParam hc' σ' := Subtype.ext (Prod.ext hB₁ he₁)
  have hfm : StrictMono f := strictMono_of_deriv_pos hf.2
  -- the wall of the picture
  have hψ0 : ψ 0 ∈ ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ) := (hψ.2.2.2 0).2 rfl
  have hw : ((ψ 0).1 : ℝ) = 0 ∨ ((ψ 0).1 : ℝ) = 1 := (mem_boundary_strip_iff (ψ 0)).1 hψ0
  -- no end on this wall has a height of the picture
  have hfree : ∀ e : Fin m × Bool, ((a e.1 (endParam e.2, 0)).1.1 : ℝ) = ((ψ 0).1 : ℝ) →
      ∀ p ∈ endSegment a e, p.2 ∉ Icc (f (-1 / 4)) (f (5 / 4)) := by
    intro e he0 p hp
    have hp' := hc.endSegment_subset e hp
    have hpX : p.1 ∈ ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ) :=
      TangleStack.mem_boundary_prod_real_iff.1 hp'.2
    have hp1 : (p.1.1 : ℝ) = ((ψ 0).1 : ℝ) := by
      obtain ⟨s, hs, rfl⟩ := hp
      have h1 := (hc.2.1 e.1 _ (endParam_mem e.2) s hs).2
      show ((a e.1 (endParam e.2, s)).1.1 : ℝ) = ((ψ 0).1 : ℝ)
      rw [h1]
      exact he0
    have hcomp :
        connectedComponentIn (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ)) p.1 =
          connectedComponentIn (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ)) (ψ 0) := by
      rw [connectedComponentIn_boundary_strip hpX, connectedComponentIn_boundary_strip hψ0, hp1]
    have hlow : Prod.map ψ f (HalfPlaneBoundary.bpt 1, -1 / 4) ∈ Prod.map ψ f '' lowerEnd :=
      mem_image_of_mem _ ⟨HalfPlaneBoundary.bpt_val_zero 1, HalfPlaneBoundary.bpt_val_one 1,
        by norm_num [abs_le]⟩
    have hup : Prod.map ψ f (HalfPlaneBoundary.bpt (-1), 5 / 4) ∈ Prod.map ψ f '' upperEnd :=
      mem_image_of_mem _ ⟨HalfPlaneBoundary.bpt_val_zero (-1),
        HalfPlaneBoundary.bpt_val_one (-1), by norm_num [abs_le]⟩
    exact hno p (hB ▸ hp'.1) hpX hcomp _ hlow _ hup
  -- the heights of the half-ball, shrunk
  obtain ⟨κ, hκ, hκd, hκid, hκa, hκb, hfreeκ⟩ := exists_heightShrink_of_notMem hc _ hf hfree
  have hκm : StrictMono κ := strictMono_of_deriv_pos hκd
  have hf' : IsHeightChange (f ∘ κ) := by
    refine ⟨hf.1.comp hκ, fun t => ?_⟩
    rw [deriv_comp t (hf.1.differentiable (by simp) _) (hκ.differentiable (by simp) _)]
    exact mul_pos (hf.2 _) (hκd t)
  have hmid : ∀ t ∈ Icc (-1 / 4 : ℝ) (5 / 4), f t ∈ Icc (f (κ (-3))) (f (κ 3)) := by
    intro t ht
    have h1 : κ (-3) < κ (-1 / 4) := hκm (by norm_num)
    have h2 : κ (5 / 4) < κ 3 := hκm (by norm_num)
    rw [hκid (-1 / 4) ⟨le_rfl, by norm_num⟩] at h1
    rw [hκid (5 / 4) ⟨by norm_num, le_rfl⟩] at h2
    exact ⟨hfm.monotone (by linarith [ht.1]), hfm.monotone (by linarith [ht.2])⟩
  -- the shear
  obtain ⟨Ylo, Yhi, hY, hYb⟩ := exists_bounds_snd_of_isOrientedHalfDisc hψ
  have hαβ : f (κ (-3)) ≤ f (κ 3) := (hfm (hκm (by norm_num))).le
  obtain ⟨B, hBs, hB0, hBend, hord, hgap⟩ := exists_wallOrder_shear hc hw hαβ hY hfreeκ
  have hΦ : ∀ p : (Icc (0 : ℝ) 1 × ℝ) × ℝ, p.2 ∈ Icc (f (κ (-3))) (f (κ 3)) →
      wallMove B (fun _ _ => 0) 1 p = p := by
    intro p hp
    show ((p.1.1, p.1.2 + 1 * B p.1.1 p.2), p.2 + 1 * 0) = p
    rw [hB0 _ _ hp]
    simp
  have hΦ2 : ∀ p : (Icc (0 : ℝ) 1 × ℝ) × ℝ, (wallMove B (fun _ _ => 0) 1 p).2 = p.2 := by
    intro p
    show p.2 + 1 * 0 = p.2
    simp
  have hfix : ∀ A : Set ((Icc (0 : ℝ) 1 × ℝ) × ℝ),
      (∀ p ∈ A, wallMove B (fun _ _ => 0) 1 p = p) → wallMove B (fun _ _ => 0) 1 '' A = A :=
    fun A hA => (image_congr hA).trans (image_id' A)
  have hend := hBend hc fun p hp _ => Or.inr hp
  have hend' := hBend hc' fun p hp _ => by
    rw [← hB₁, hB', hB] at hp
    rcases hp with hp | ⟨q, hq, rfl⟩
    · exact Or.inr hp
    · exact Or.inl (hmid _ (snd_mem_Icc_of_mem_returnArc hq))
  -- the picture of the new chart is the old one
  have hR : Prod.map ψ (f ∘ κ) '' returnArc = Prod.map ψ f '' returnArc :=
    image_prodMap_comp_heightShrink hκid fun _ => snd_mem_Icc_of_mem_returnArc
  have hU : Prod.map ψ (f ∘ κ) '' upperEnd = Prod.map ψ f '' upperEnd :=
    image_prodMap_comp_heightShrink hκid fun _ => snd_mem_Icc_of_mem_upperEnd
  have hV : Prod.map ψ (f ∘ κ) '' lowerEnd = Prod.map ψ f '' lowerEnd :=
    image_prodMap_comp_heightShrink hκid fun _ => snd_mem_Icc_of_mem_lowerEnd
  refine ⟨StatedTangle.ofParam (IsTangleParam.comp_wallShear hc hBs hend 1) σ,
    StatedTangle.ofParam (IsTangleParam.comp_wallShear hc' hBs hend' 1) σ', ψ, f ∘ κ, n, m, _, _,
    σ, IsTangleParam.comp_wallShear hc hBs hend 1, ?_, ?_, rfl, hψ, hf', ?_, ?_, ?_, hord, ?_⟩
  · rw [hTeq]
    exact IsTangleParam.isotopicB_wallMove hc hBs hend σ
  · rw [hTeq']
    exact IsTangleParam.isotopicB_wallMove hc' hBs hend' σ'
  · rw [Set.disjoint_left]
    rintro _ ⟨⟨x, t⟩, ⟨hx, ht⟩, rfl⟩ hmem
    have hmem' : Prod.map ψ (f ∘ κ) (x, t) ∈
        wallMove B (fun _ _ => 0) 1 '' bandSystemSet c a := by
      rw [← TangleStack.bandSystemSet_comp]
      exact hmem
    obtain ⟨q, hq, hqe⟩ := hmem'
    have hκt : κ t ∈ Icc (κ (-3)) (κ 3) := ⟨hκm.monotone ht.1, hκm.monotone ht.2⟩
    have hq2 : q.2 = f (κ t) := by
      rw [← hΦ2 q, hqe]
      rfl
    have hh : q.2 ∈ Icc (f (κ (-3))) (f (κ 3)) := by
      rw [hq2]
      exact ⟨hfm.monotone hκt.1, hfm.monotone hκt.2⟩
    rw [hΦ q hh] at hqe
    refine Set.disjoint_left.1 hdisj ?_ (hB ▸ hq)
    exact ⟨(x, κ t), ⟨hx, ⟨by linarith [hκt.1], by linarith [hκt.2]⟩⟩, hqe.symm⟩
  · show bandSystemSet (fun i => wallMove B (fun _ _ => 0) 1 ∘ c' i)
        (fun j => wallMove B (fun _ _ => 0) 1 ∘ a' j) =
      bandSystemSet (fun i => wallMove B (fun _ _ => 0) 1 ∘ c i)
        (fun j => wallMove B (fun _ _ => 0) 1 ∘ a j) ∪ Prod.map ψ (f ∘ κ) '' returnArc
    rw [TangleStack.bandSystemSet_comp, TangleStack.bandSystemSet_comp, ← hB₁, hB', image_union,
      ← hB, hR, hfix (Prod.map ψ f '' returnArc)]
    rintro _ ⟨q, hq, rfl⟩
    exact hΦ _ (hmid _ (snd_mem_Icc_of_mem_returnArc hq))
  · funext l
    show bandEnds (fun j => wallMove B (fun _ _ => 0) 1 ∘ a' j) σ' l =
      addEnds (bandEnds (fun j => wallMove B (fun _ _ => 0) 1 ∘ a j) σ)
        (Prod.map ψ (f ∘ κ) '' upperEnd) (Prod.map ψ (f ∘ κ) '' lowerEnd) μ ν l
    have hσ : bandEnds (fun j => wallMove B (fun _ _ => 0) 1 ∘ a j) σ =
        fun l => wallMove B (fun _ _ => 0) 1 '' T.1.2 l := by
      funext l
      rw [TangleStack.bandEnds_comp, he]
    rw [TangleStack.bandEnds_comp, ← he₁, he', hU, hV, hσ]
    refine image_addEnds_of_fix T.1.2 ?_ ?_ μ ν l
    · rintro _ ⟨q, hq, rfl⟩
      exact hΦ _ (hmid _ (snd_mem_Icc_of_mem_upperEnd hq))
    · rintro _ ⟨q, hq, rfl⟩
      exact hΦ _ (hmid _ (snd_mem_Icc_of_mem_lowerEnd hq))
  · intro j b hjb
    rcases hgap j b hjb with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · refine Or.inl ⟨?_, fun x hx0 hx1 => h2.trans (hYb x hx0 (abs_le.1 hx1)).1⟩
      show (wallMove B (fun _ _ => 0) 1 (a j (endParam b, 0))).2 < f (κ (-3))
      rw [hΦ2]
      exact h1
    · refine Or.inr ⟨?_, fun x hx0 hx1 => (hYb x hx0 (abs_le.1 hx1)).2.trans h2⟩
      show f (κ 3) < (wallMove B (fun _ _ => 0) 1 (a j (endParam b, 0))).2
      rw [hΦ2]
      exact h1

end Bigon

end Skein
