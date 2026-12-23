/-
Necks in node coordinates.
-/
import Canon.Lemmas.StableMappingClass.Moduli.CommonCharts.Branches
import Canon.Lemmas.StableMappingClass.Moduli.Compact.Assemble

/-!
# Necks in node coordinates

The part `‖u‖ ≤ r`, `‖v‖ ≤ r` of a nodal curve `u v = t` is an annulus if `t ≠ 0` and consists of
two discs meeting in a node if `t = 0`.

## Main results

* `StableMappingClass.Moduli.isMarkedDisc_image`: discs round a special point.
* `StableMappingClass.Moduli.IsNodeCoordinate.isNeck`: necks.
-/

open Function Set Metric Topology
open scoped Manifold ContDiff

noncomputable section

namespace StableMappingClass.Moduli

variable {g n : ℕ} {D : StableNodalCurve g n}

/-- The image of a closed disc is a marked disc if just the centre is special. -/
theorem isMarkedDisc_image {f : ℂ → D.carrier} {r : ℝ} (hr : 0 < r)
    (hc : ContinuousOn f (closedBall 0 r)) (hi : InjOn f (closedBall 0 r))
    (hs : f '' closedBall 0 r ∩ (D.branchSet ∪ range D.mark) = {f 0}) :
    IsMarkedDisc D (f '' sphere 0 r) (f 0) (f '' closedBall 0 r) := by
  have hn : ∀ w : ℂ, ‖r * w‖ = r * ‖w‖ := fun w => by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.le]
  have hmem : ∀ w : closedBall (0 : ℂ) 1, r * (w : ℂ) ∈ closedBall (0 : ℂ) r := fun w =>
    mem_closedBall_zero_iff.2 <| (hn w).trans_le <|
      mul_le_of_le_one_right hr.le (mem_closedBall_zero_iff.1 w.2)
  have hr0 : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hr.ne'
  have hlift : ∀ v ∈ closedBall (0 : ℂ) r, ∃ w : closedBall (0 : ℂ) 1, r * (w : ℂ) = v :=
    fun v hv => ⟨⟨v / r, mem_closedBall_zero_iff.2 <| le_of_mul_le_mul_left (by
      rwa [← hn, mul_div_cancel₀ v hr0, mul_one, ← mem_closedBall_zero_iff]) hr⟩,
      mul_div_cancel₀ v hr0⟩
  refine ⟨⟨fun w => f (r * w), hc.comp_continuous (by fun_prop) hmem⟩, fun v w h =>
    Subtype.ext (mul_left_cancel₀ hr0 (hi (hmem v) (hmem w) h)), ?_, ?_, by simp, hs⟩
  · refine Subset.antisymm (range_subset_iff.2 fun w => mem_image_of_mem f (hmem w)) ?_
    rintro _ ⟨v, hv, rfl⟩
    exact (hlift v hv).imp fun w hw => congrArg f hw
  · ext y
    constructor
    · rintro ⟨w, hw, rfl⟩
      exact ⟨_, by rw [mem_sphere_zero_iff_norm, hn, show ‖(w : ℂ)‖ = 1 from hw, mul_one], rfl⟩
    · rintro ⟨v, hv, rfl⟩
      obtain ⟨w, rfl⟩ := hlift v (sphere_subset_closedBall hv)
      exact ⟨w, mul_left_cancel₀ hr.ne' (by rw [← hn, mem_sphere_zero_iff_norm.1 hv, mul_one]), rfl⟩

/-- The ends of a neck lie in it. -/
theorem IsNeck.union_subset {A B N : Set D.carrier} (hN : IsNeck D A B N) : A ∪ B ⊆ N := by
  obtain ⟨a, -, rfl, rfl, rfl, -⟩ |
    ⟨p, q, P, Q, -, -, rfl, ⟨a, -, rfl, rfl, -⟩, b, -, rfl, rfl, -⟩ := hN
  exacts [Set.union_subset (image_subset_range _ _) (image_subset_range _ _),
    union_subset_union (image_subset_range _ _) (image_subset_range _ _)]

variable {E : Type*} [TopologicalSpace E] {j : D.carrier → E} {O : Set E} {u : Bool → E → ℂ} {t : ℂ}
  {ψ : Bool → OpenPartialHomeomorph D.carrier ℂ}

omit [TopologicalSpace E] in
/-- The point with a given node coordinate. -/
theorem IsBranchChart.apply_symm (hψ : IsBranchChart j O u t ψ) {β : Bool} {w : ℂ}
    (hw : w ∈ (ψ β).target) : j ((ψ β).symm w) ∈ O ∧ u β (j ((ψ β).symm w)) = w := by
  obtain ⟨h1, h2⟩ := hψ.apply_eq β _ ((ψ β).map_target hw)
  exact ⟨h1, h2.symm.trans ((ψ β).right_inv hw)⟩

omit [TopologicalSpace E] in
/-- A point is the point with its node coordinate. -/
theorem IsBranchChart.symm_apply (hψ : IsBranchChart j O u t ψ) {β : Bool} {y : D.carrier}
    (hy : y ∈ (ψ β).source) : (ψ β).symm (u β (j y)) = y := by
  rw [← (hψ.apply_eq β y hy).2, (ψ β).left_inv hy]

omit [TopologicalSpace E] in
/-- The points with node coordinate in a given set off zero. -/
theorem IsBranchChart.image_symm (hψ : IsBranchChart j O u t ψ) {β : Bool} {S : Set ℂ}
    (hS : S ⊆ (ψ β).target) (h0 : 0 ∉ S) : (ψ β).symm '' S = {y | j y ∈ O ∧ u β (j y) ∈ S} := by
  ext y
  constructor
  · rintro ⟨w, hw, rfl⟩
    obtain ⟨h1, h2⟩ := hψ.apply_symm (hS hw)
    exact ⟨h1, by rwa [h2]⟩
  · rintro ⟨hy, hyS⟩
    exact ⟨_, hyS, hψ.symm_apply (hψ.mem_source β y hy (ne_of_mem_of_not_mem hyS h0))⟩

namespace IsNodeCoordinate

variable (h : IsNodeCoordinate j O u t)

include h

/-- A point where a node coordinate does not vanish is no branch. -/
theorem notMem_branchSet {β : Bool} {y : D.carrier} (hy : j y ∈ O) (h0 : u β (j y) ≠ 0) :
    y ∉ D.branchSet := fun hb => by
  obtain ⟨_, hz, y', rfl⟩ := mem_branchSet_iff.1 hb
  have he : j y = j y' := (h.apply_eq_iff _ _).2 (toGlued_eq_of_mem_nodePairs hz)
  exact not_isDiag_of_mem_nodePairs hz
    (h.injOn β ⟨hy, h0⟩ ⟨he ▸ hy, he ▸ h0⟩ (congrArg (u β) he))

/-- If `t = 0`, then on each branch of the node the other coordinate vanishes. -/
theorem apply_not_eq_zero (hψ : IsBranchChart j O u t ψ) (ht : t = 0) {β : Bool} {w : ℂ}
    (hw : ‖w‖ ≤ 1) : u (!β) (j ((ψ β).symm w)) = 0 := by
  have hT : ∀ β (w : ℂ), ‖w‖ ≤ 1 → w ∈ (ψ β).target := fun β w => hψ.mem_target β w (by simp [ht])
  by_cases hw0 : w = 0
  · rw [hw0]
    have he := (h.apply_eq_iff _ _).2 (toGlued_eq_of_mem_nodePairs (hψ.mem_nodePairs ht))
    have h1 := fun β => (hψ.apply_symm (hT β 0 (by simp))).2
    cases β
    exacts [he ▸ h1 true, he ▸ h1 false]
  · obtain ⟨h1, h2⟩ := hψ.apply_symm (hT β w hw)
    exact (mul_eq_zero.1 ((h.mul_not_eq β h1).trans ht)).resolve_left (by rwa [h2])

/-- **Necks.**  The part of a nodal curve where the node coordinates are at most `r` is a neck. -/
theorem isNeck (hψ : IsBranchChart j O u t ψ) {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1)
    (ht : ‖t‖ < r ^ 2) (hmark : ∀ m, j (D.mark m) ∉ O) :
    IsNeck D ((ψ false).symm '' sphere 0 r) ((ψ true).symm '' sphere 0 r)
      {y | j y ∈ O ∧ ∀ β, ‖u β (j y)‖ ≤ r} := by
  by_cases h0 : t = 0
  · have hsub : ∀ β, closedBall 0 r ⊆ (ψ β).target := fun β w hw => hψ.mem_target β w (by simp [h0])
      ((mem_closedBall_zero_iff.1 hw).trans hr1)
    have hp := hψ.mem_nodePairs h0
    have hother : ∀ β, ∀ w ∈ closedBall 0 r, u (!β) (j ((ψ β).symm w)) = 0 := fun β w hw =>
      h.apply_not_eq_zero hψ h0 ((mem_closedBall_zero_iff.1 hw).trans hr1)
    have hdisc : ∀ β, (ψ β).symm 0 ∈ D.branchSet → IsMarkedDisc D ((ψ β).symm '' sphere 0 r)
        ((ψ β).symm 0) ((ψ β).symm '' closedBall 0 r) := fun β hb => by
      refine isMarkedDisc_image hr ((ψ β).continuousOn_symm.mono (hsub β))
        ((ψ β).symm.injOn.mono (hsub β)) (Subset.antisymm ?_ (singleton_subset_iff.2
          ⟨mem_image_of_mem _ (mem_closedBall_self hr.le), .inl hb⟩))
      rintro _ ⟨⟨w, hw, rfl⟩, hs⟩
      obtain ⟨h1, h2⟩ := hψ.apply_symm (hsub β hw)
      rcases hs with hs | ⟨m, hm⟩
      · by_contra hne
        exact h.notMem_branchSet (β := β) h1 (fun h3 => hne (by rw [← h2, h3]; rfl)) hs
      · exact (hmark m (hm ▸ h1)).elim
    refine .inr ⟨_, _, _, _, hp, disjoint_left.2 ?_, ?_,
      hdisc false (mem_branchSet_iff.2 ⟨_, hp, Sym2.mem_mk_left _ _⟩),
      hdisc true (mem_branchSet_iff.2 ⟨_, hp, Sym2.mem_mk_right _ _⟩)⟩
    · rintro _ ⟨w, hw, rfl⟩ ⟨w', hw', he⟩
      have h1 : u true _ = 0 := hother false w hw
      have h2 : u false _ = 0 := hother true w' hw'
      rw [← he, (hψ.apply_symm (hsub true hw')).2] at h1
      rw [he, (hψ.apply_symm (hsub false hw)).2] at h2
      rw [h1, h2] at he
      exact not_isDiag_of_mem_nodePairs hp he.symm
    · ext y
      constructor
      · have key : ∀ β, ∀ w ∈ closedBall (0 : ℂ) r, j ((ψ β).symm w) ∈ O ∧
            ∀ β', ‖u β' (j ((ψ β).symm w))‖ ≤ r := fun β w hw => by
          obtain ⟨h1, h2⟩ := hψ.apply_symm (hsub β hw)
          refine ⟨h1, fun β' => ?_⟩
          obtain rfl | rfl : β' = β ∨ β' = !β := by cases β <;> cases β' <;> simp
          · rwa [h2, ← mem_closedBall_zero_iff]
          · rw [hother β w hw, norm_zero]
            exact hr.le
        rintro (⟨w, hw, rfl⟩ | ⟨w, hw, rfl⟩)
        exacts [key false w hw, key true w hw]
      · rintro ⟨hy, hyr⟩
        obtain ⟨β, hβ⟩ := hψ.cover y hy
        have h1 : y ∈ (ψ β).symm '' closedBall 0 r :=
          ⟨_, mem_closedBall_zero_iff.2 (hyr β), hψ.symm_apply hβ⟩
        cases β
        exacts [.inl h1, .inr h1]
  · have hn : 0 < ‖t‖ := norm_pos_iff.2 h0
    have htr : ‖t‖ ≤ ‖t‖ / r := (le_div_iff₀ hr).2 (mul_le_of_le_one_right hn.le hr1)
    have hne : ∀ β y, j y ∈ O → u β (j y) ≠ 0 := fun β y hy h1 =>
      h0 (by rw [← h.mul_not_eq β hy, h1, zero_mul])
    have hnorm : ∀ y, j y ∈ O → ‖u false (j y)‖ = ‖t‖ / ‖u true (j y)‖ := fun y hy => by
      rw [eq_div_iff (norm_ne_zero_iff.2 (hne true y hy)), ← norm_mul, h.mul_eq y hy]
    have hsub : ∀ β w, ‖t‖ / r ≤ ‖w‖ → ‖w‖ ≤ r → w ∈ (ψ β).target := fun β w h1 h2 =>
      hψ.mem_target β w (htr.trans h1) (h2.trans hr1)
    have hlt : ‖t‖ / r < r := by rwa [div_lt_iff₀ hr, ← sq]
    have hpos : 0 < ‖t‖ / r := div_pos hn hr
    obtain ⟨a, ha, har, ha0, ha1⟩ := exists_cylinder_image hpos hlt
      ((ψ false).continuousOn_symm.mono fun w hw => hsub _ w hw.1 hw.2)
      ((ψ false).symm.injOn.mono fun w hw => hsub _ w hw.1 hw.2)
    refine .inl ⟨a, ha, har.trans ?_, ha0, ha1.trans ?_, disjoint_left.2 fun y hy => ?_⟩
    · rw [hψ.image_symm (fun w hw => hsub _ w hw.1 hw.2)
        fun h1 => hpos.not_ge (by simpa using h1.1)]
      ext y
      refine and_congr_right fun hy => ?_
      rw [Bool.forall_bool, mem_ofPred, hnorm y hy, and_comm,
        div_le_div_iff_of_pos_left hn hr (norm_pos_iff.2 (hne true y hy))]
    · rw [hψ.image_symm (fun w hw => hsub _ w (mem_sphere_zero_iff_norm.1 hw).ge
          ((mem_sphere_zero_iff_norm.1 hw).trans_le hlt.le)) fun h1 => hpos.ne (by simpa using h1),
        hψ.image_symm (fun w hw => hsub _ w ((mem_sphere_zero_iff_norm.1 hw).symm ▸ hlt.le)
          (mem_sphere_zero_iff_norm.1 hw).le) fun h1 => hr.ne (by simpa using h1)]
      ext y
      refine and_congr_right fun hy => ?_
      rw [mem_sphere_zero_iff_norm, mem_sphere_zero_iff_norm, hnorm y hy, div_eq_div_iff_comm,
        div_left_inj' hn.ne']
    · rintro (hb | ⟨m, rfl⟩)
      exacts [h.notMem_branchSet hy.1 (hne false y hy.1) hb, hmark m hy.1]

end IsNodeCoordinate

end StableMappingClass.Moduli
