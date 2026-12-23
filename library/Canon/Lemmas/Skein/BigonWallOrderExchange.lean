/-
An exchange of states at a wall of the strip with the ends on the wall in order.
-/
import Canon.Lemmas.Skein.BigonWallOrder
import Canon.Lemmas.Skein.TwoPunctures
import Canon.Skein.Bigon

/-!
# The order of the ends on the wall of an exchange of states

The three members of an exchange of states (`Skein.StatedTangle.IsStateExchange`) at a wall of
the strip are isotopic, member by member, to the members of an exchange of states whose third
tangle, the one with the cap, has its ends on the wall of the picture in order, with the
half-ball of the picture in a gap of these ends.  The heights of the half-ball are first shrunk
to a little more than the heights of the picture, so that no end on the wall has a height of the
half-ball; then one shear along the walls, the identity at the heights of the half-ball, is
applied to the three members.

## Main result

* `Skein.Bigon.exists_wallOrdered_of_isStateExchange`
-/

open scoped Manifold ContDiff
open Set Function

noncomputable section

namespace Skein

namespace Bigon

/-- **The order of the ends on the wall of an exchange of states.**  An exchange of states of
the strip is isotopic, member by member, to one whose third tangle (the one with the cap) has a
parametrisation with the ends on the wall of the picture in order and the half-ball in a gap. -/
theorem exists_wallOrdered_of_isStateExchange {μ ν : ℤˣ}
    {T₁ T₂ T₃ : StatedSurfaceTangle ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)) (Icc (0 : ℝ) 1 × ℝ)}
    (hT : StatedTangle.IsStateExchange orientation μ ν T₁ T₂ T₃) :
    ∃ (T₁' T₂' T₃' : StatedSurfaceTangle ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)) (Icc (0 : ℝ) 1 × ℝ))
      (ψ : EuclideanHalfSpace 2 → Icc (0 : ℝ) 1 × ℝ) (f : ℝ → ℝ) (n m : ℕ)
      (c : Fin n → ℝ × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ)
      (a : Fin m → ℝ × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ) (σ : Fin m → Bool → ℤˣ)
      (hc : IsTangleParam ((𝓡∂ 1).prod 𝓘(ℝ, ℝ))
        (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ)) c a),
      T₁.IsotopicB T₁' ∧ T₂.IsotopicB T₂' ∧ T₃.IsotopicB T₃' ∧
      T₃' = StatedTangle.ofParam hc σ ∧ IsOrientedHalfDisc orientation ψ ∧ IsHeightChange f ∧
      T₁'.1.1 ∩ Prod.map ψ f '' standardHalfBall =
        Prod.map ψ f '' (endStrands ∩ standardHalfBall) ∧
      T₃'.1.1 ∩ Prod.map ψ f '' standardHalfBall =
        Prod.map ψ f '' (endCap ∩ standardHalfBall) ∧
      T₁'.1.1 \ Prod.map ψ f '' standardHalfBall = T₃'.1.1 \ Prod.map ψ f '' standardHalfBall ∧
      T₂'.1.1 = T₁'.1.1 ∧
      T₁'.1.2 = addEnds T₃'.1.2 (Prod.map ψ f '' upperEnd) (Prod.map ψ f '' lowerEnd) μ ν ∧
      T₂'.1.2 = addEnds T₃'.1.2 (Prod.map ψ f '' upperEnd) (Prod.map ψ f '' lowerEnd) ν μ ∧
      IsWallOrdered a ((ψ 0).1 : ℝ) ∧ IsWallGap a ψ f := by
  obtain ⟨ψ, f, hψ, hf, h1, h3, hout, h21, hno, hs1, hs2⟩ := hT
  obtain ⟨n₁, m₁, c₁, a₁, σ₁, hp₁, hB₁, hE₁⟩ := T₁.2
  obtain ⟨n₂, m₂, c₂, a₂, σ₂, hp₂, hB₂, hE₂⟩ := T₂.2
  obtain ⟨n₃, m₃, c₃, a₃, σ₃, hp₃, hB₃, hE₃⟩ := T₃.2
  have hT₁ : T₁ = StatedTangle.ofParam hp₁ σ₁ := Subtype.ext (Prod.ext hB₁ hE₁)
  have hT₂ : T₂ = StatedTangle.ofParam hp₂ σ₂ := Subtype.ext (Prod.ext hB₂ hE₂)
  have hT₃ : T₃ = StatedTangle.ofParam hp₃ σ₃ := Subtype.ext (Prod.ext hB₃ hE₃)
  have h0 : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  -- the wall of the picture
  have hψ0 : ψ 0 ∈ ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ) :=
    (hψ.2.2.2 0).2 rfl
  have hw : ((ψ 0).1 : ℝ) = 0 ∨ ((ψ 0).1 : ℝ) = 1 := (mem_boundary_strip_iff (ψ 0)).1 hψ0
  have hfm : StrictMono f := strictMono_of_deriv_pos hf.2
  -- no end of the third tangle on the wall has a height of the picture
  have hfree0 : ∀ e : Fin m₃ × Bool, ((a₃ e.1 (endParam e.2, 0)).1.1 : ℝ) = ((ψ 0).1 : ℝ) →
      ∀ p ∈ endSegment a₃ e, p.2 ∉ Icc (f (-1 / 4)) (f (5 / 4)) := by
    intro e he p hp hmem
    have hpB := hp₃.endSegment_subset e hp
    have hpX : p.1 ∈ ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ) :=
      TangleStack.mem_boundary_prod_real_iff.1 hpB.2
    have hpw : (p.1.1 : ℝ) = ((ψ 0).1 : ℝ) := by
      obtain ⟨s, hs, rfl⟩ := hp
      rw [← he]
      show ((a₃ e.1 (endParam e.2, s)).1.1 : ℝ) = _
      rw [(hp₃.2.1 e.1 _ (endParam_mem e.2) s hs).2]
    have hlow : ((⟨!₂[0, 1], by simp⟩ : EuclideanHalfSpace 2), (-1 / 4 : ℝ)) ∈ lowerEnd := by
      refine ⟨by simp, by simp, ?_⟩
      rw [abs_le]
      constructor <;> norm_num
    have hupp : ((⟨!₂[0, -1], by simp⟩ : EuclideanHalfSpace 2), (5 / 4 : ℝ)) ∈ upperEnd := by
      refine ⟨by simp, by simp, ?_⟩
      rw [abs_le]
      constructor <;> norm_num
    refine hno p (by rw [hB₃]; exact hpB.1) hpX ?_ _ ⟨_, hlow, rfl⟩ _ ⟨_, hupp, rfl⟩ hmem
    rw [connectedComponentIn_boundary_strip hpX, connectedComponentIn_boundary_strip hψ0, hpw]
  -- the heights of the half-ball shrunk
  obtain ⟨κ, hκ, hκd, hκid, hκm3, hκ3, hfree⟩ :=
    exists_heightShrink_of_notMem hp₃ ((ψ 0).1 : ℝ) hf hfree0
  have hκm : StrictMono κ := strictMono_of_deriv_pos hκd
  have hf' : IsHeightChange (f ∘ κ) := by
    refine ⟨hf.1.comp hκ, fun t => ?_⟩
    rw [deriv_comp t (hf.1.differentiable (by simp) _) (hκ.differentiable (by simp) _)]
    exact mul_pos (hf.2 _) (hκd t)
  have hf'm : StrictMono (f ∘ κ) := hfm.comp hκm
  have hκmaps : MapsTo κ (Icc (-3) 3) (Icc (-3) 3) := fun t ht =>
    ⟨hκm3.le.trans (hκm.monotone ht.1), (hκm.monotone ht.2).trans hκ3.le⟩
  have h1' := inter_image_heightShrink hψ.2.2.1 hfm.injective hκm.injective hκid hκmaps
    (fun p hp => snd_mem_Icc_of_mem_endStrands hp) h1
  have h3' := inter_image_heightShrink hψ.2.2.1 hfm.injective hκm.injective hκid hκmaps
    (fun p hp => snd_mem_Icc_of_mem_endCap hp) h3
  have hout' := diff_image_heightShrink (ψ := ψ) (f := f) hκid
    (fun p hp => snd_mem_Icc_of_mem_endStrands hp) (fun p hp => snd_mem_Icc_of_mem_endCap hp)
    h1 h3 hout
  have hU : Prod.map ψ (f ∘ κ) '' upperEnd = Prod.map ψ f '' upperEnd :=
    image_prodMap_comp_heightShrink hκid fun p hp => snd_mem_Icc_of_mem_upperEnd hp
  have hV : Prod.map ψ (f ∘ κ) '' lowerEnd = Prod.map ψ f '' lowerEnd :=
    image_prodMap_comp_heightShrink hκid fun p hp => snd_mem_Icc_of_mem_lowerEnd hp
  -- the bounds of the second coordinate on the half-disc
  have hcomp : IsCompact ((fun x => (ψ x).2) '' standardHalfDisc) :=
    TwoPunctures.isCompact_standardHalfDisc.image (continuous_snd.comp hψ.1.continuous)
  obtain ⟨Ylo, hYlo⟩ := hcomp.bddBelow
  obtain ⟨Yhi, hYhi⟩ := hcomp.bddAbove
  have hdisc : ∀ x : EuclideanHalfSpace 2, x.1 0 = 0 → |x.1 1| ≤ 3 → x ∈ standardHalfDisc := by
    intro x hx0 hx1 k
    fin_cases k
    · show |x.1 0| ≤ 3
      rw [hx0]
      norm_num
    · exact hx1
  -- the shear
  have hαβ : (f ∘ κ) (-3) ≤ (f ∘ κ) 3 := hf'm.monotone (by norm_num)
  obtain ⟨B, hB, hB0, hBend, hord, hgap⟩ := exists_wallOrder_shear hp₃ hw hαβ
    (min_le_max : min Ylo Yhi ≤ max Ylo Yhi) hfree
  have hfix : ∀ p : (Icc (0 : ℝ) 1 × ℝ) × ℝ, p.2 ∈ Icc ((f ∘ κ) (-3)) ((f ∘ κ) 3) →
      wallMove B (fun _ _ => 0) 1 p = p := by
    intro p hp
    show ((p.1.1, p.1.2 + 1 * B p.1.1 p.2), p.2 + 1 * 0) = p
    rw [hB0 _ _ hp, mul_zero, add_zero, add_zero]
  have hht : ∀ p : (Icc (0 : ℝ) 1 × ℝ) × ℝ, (wallMove B (fun _ _ => 0) 1 p).2 = p.2 := by
    intro p
    show p.2 + 1 * 0 = p.2
    rw [mul_zero, add_zero]
  have hBx : ∀ p ∈ Prod.map ψ (f ∘ κ) '' standardHalfBall,
      p.2 ∈ Icc ((f ∘ κ) (-3)) ((f ∘ κ) 3) := by
    rintro _ ⟨p, hp, rfl⟩
    exact ⟨hf'm.monotone hp.2.1, hf'm.monotone hp.2.2⟩
  have hfixU : ∀ p ∈ Prod.map ψ (f ∘ κ) '' upperEnd, wallMove B (fun _ _ => 0) 1 p = p :=
    fun p hp => hfix p (hBx p (image_mono upperEnd_subset_standardHalfBall hp))
  have hfixV : ∀ p ∈ Prod.map ψ (f ∘ κ) '' lowerEnd, wallMove B (fun _ _ => 0) 1 p = p :=
    fun p hp => hfix p (hBx p (image_mono lowerEnd_subset_standardHalfBall hp))
  -- the shear is constant along the ends of the three members
  have hend₃ := hBend hp₃ fun p hp _ => Or.inr hp
  have hsub₁ : ∀ p ∈ T₁.1.1, p.2 ∈ Icc ((f ∘ κ) (-3)) ((f ∘ κ) 3) ∨ p ∈ bandSystemSet c₃ a₃ := by
    intro p hp
    by_cases hpx : p ∈ Prod.map ψ (f ∘ κ) '' standardHalfBall
    · exact Or.inl (hBx p hpx)
    · have h2 : p ∈ T₃.1.1 \ Prod.map ψ (f ∘ κ) '' standardHalfBall := by
        rw [← hout']
        exact ⟨hp, hpx⟩
      exact Or.inr (hB₃ ▸ h2.1)
  have hend₁ := hBend hp₁ fun p hp _ => hsub₁ p (by rw [hB₁]; exact hp)
  have hend₂ := hBend hp₂ fun p hp _ => hsub₁ p (by rw [← h21, hB₂]; exact hp)
  -- the sets of the moved tangles
  have e₁ : bandSystemSet (fun i => wallMove B (fun _ _ => 0) 1 ∘ c₁ i)
      (fun j => wallMove B (fun _ _ => 0) 1 ∘ a₁ j) = wallMove B (fun _ _ => 0) 1 '' T₁.1.1 := by
    rw [TangleStack.bandSystemSet_comp, hB₁]
  have e₂ : bandSystemSet (fun i => wallMove B (fun _ _ => 0) 1 ∘ c₂ i)
      (fun j => wallMove B (fun _ _ => 0) 1 ∘ a₂ j) = wallMove B (fun _ _ => 0) 1 '' T₁.1.1 := by
    rw [TangleStack.bandSystemSet_comp, ← hB₂, h21]
  have e₃ : bandSystemSet (fun i => wallMove B (fun _ _ => 0) 1 ∘ c₃ i)
      (fun j => wallMove B (fun _ _ => 0) 1 ∘ a₃ j) = wallMove B (fun _ _ => 0) 1 '' T₃.1.1 := by
    rw [TangleStack.bandSystemSet_comp, hB₃]
  have hstate : ∀ (m' : ℕ) (a' : Fin m' → ℝ × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ)
      (σ' : Fin m' → Bool → ℤˣ) (μ' ν' : ℤˣ),
      bandEnds a' σ' = addEnds T₃.1.2 (Prod.map ψ f '' upperEnd) (Prod.map ψ f '' lowerEnd)
        μ' ν' →
      bandEnds (fun j => wallMove B (fun _ _ => 0) 1 ∘ a' j) σ' =
        addEnds (bandEnds (fun j => wallMove B (fun _ _ => 0) 1 ∘ a₃ j) σ₃)
          (Prod.map ψ (f ∘ κ) '' upperEnd) (Prod.map ψ (f ∘ κ) '' lowerEnd) μ' ν' := by
    intro m' a' σ' μ' ν' hst
    funext l
    rw [TangleStack.bandEnds_comp, hst, ← hU, ← hV, image_addEnds_of_fix _ hfixU hfixV]
    congr 1
    funext l'
    rw [TangleStack.bandEnds_comp, hE₃]
  refine ⟨StatedTangle.ofParam (IsTangleParam.comp_wallShear hp₁ hB hend₁ 1) σ₁,
    StatedTangle.ofParam (IsTangleParam.comp_wallShear hp₂ hB hend₂ 1) σ₂,
    StatedTangle.ofParam (IsTangleParam.comp_wallShear hp₃ hB hend₃ 1) σ₃, ψ, f ∘ κ, n₃, m₃,
    fun i => wallMove B (fun _ _ => 0) 1 ∘ c₃ i, fun j => wallMove B (fun _ _ => 0) 1 ∘ a₃ j,
    σ₃, IsTangleParam.comp_wallShear hp₃ hB hend₃ 1, ?_, ?_, ?_, rfl, hψ, hf', ?_, ?_, ?_, ?_,
    ?_, ?_, hord, ?_⟩
  · rw [hT₁]
    exact IsTangleParam.isotopicB_wallMove hp₁ hB hend₁ σ₁
  · rw [hT₂]
    exact IsTangleParam.isotopicB_wallMove hp₂ hB hend₂ σ₂
  · rw [hT₃]
    exact IsTangleParam.isotopicB_wallMove hp₃ hB hend₃ σ₃
  · show bandSystemSet _ _ ∩ _ = _
    rw [e₁, image_inter_of_fix hfix hht hBx, h1']
  · show bandSystemSet _ _ ∩ _ = _
    rw [e₃, image_inter_of_fix hfix hht hBx, h3']
  · show bandSystemSet _ _ \ _ = bandSystemSet _ _ \ _
    rw [e₁, e₃, image_diff_of_fix hfix hht hBx, image_diff_of_fix hfix hht hBx, hout']
  · show bandSystemSet _ _ = bandSystemSet _ _
    rw [e₂, e₁]
  · exact hstate m₁ a₁ σ₁ μ ν (hE₁ ▸ hs1)
  · exact hstate m₂ a₂ σ₂ ν μ (hE₂ ▸ hs2)
  · intro j b hj
    rcases hgap j b hj with ⟨hlt, hy⟩ | ⟨hlt, hy⟩
    · refine Or.inl ⟨?_, fun x hx0 hx1 => ?_⟩
      · show (a₃ j (endParam b, 0)).2 + 1 * 0 < (f ∘ κ) (-3)
        rw [mul_zero, add_zero]
        exact hlt
      · have h2 := hYlo ⟨x, hdisc x hx0 hx1, rfl⟩
        exact lt_of_lt_of_le hy ((min_le_left _ _).trans h2)
    · refine Or.inr ⟨?_, fun x hx0 hx1 => ?_⟩
      · show (f ∘ κ) 3 < (a₃ j (endParam b, 0)).2 + 1 * 0
        rw [mul_zero, add_zero]
        exact hlt
      · have h2 := hYhi ⟨x, hdisc x hx0 hx1, rfl⟩
        exact lt_of_le_of_lt (h2.trans (le_max_right _ _)) hy

end Bigon

end Skein
