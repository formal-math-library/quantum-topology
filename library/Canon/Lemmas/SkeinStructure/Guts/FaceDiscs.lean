/-
A region of the plane whose boundary curves are joined off it is a disc.
-/
import Canon.Lemmas.Jordan.Components
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# Faces of a connected plane figure

An open connected set of the plane whose frontier is made of finitely many disjoint Jordan curves,
given by homeomorphisms of the plane, all lying in one connected set off the open set, has one
boundary curve and is the inside or the outside of it.

## Main results

* `SkeinStructure.Guts.exists_homeomorph_face`
-/

open Set Metric Filter Topology

noncomputable section

namespace SkeinStructure.Guts

/-- The two sides of the unit circle. -/
def circleSide (b : Bool) : Set ℂ :=
  if b then ball 0 1 else (closedBall 0 1)ᶜ

/-- The sides of the circle are open. -/
theorem isOpen_circleSide (b : Bool) : IsOpen (circleSide b) := by
  cases b
  · exact isClosed_closedBall.isOpen_compl
  · exact isOpen_ball

/-- The sides are apart. -/
theorem disjoint_circleSide (b : Bool) : Disjoint (circleSide b) (circleSide !b) := by
  have h : Disjoint (ball (0 : ℂ) 1) (closedBall 0 1)ᶜ :=
    disjoint_left.2 fun z hz hz' => hz' (ball_subset_closedBall hz)
  cases b
  exacts [h.symm, h]

/-- The circle and its sides fill the plane. -/
theorem circleSide_union (b : Bool) :
    circleSide b ∪ (circleSide (!b) ∪ sphere 0 1) = univ := by
  ext z
  cases b <;> simp [circleSide] <;>
    grind

/-- A side with the circle is connected. -/
theorem isPreconnected_circleSide_union (b : Bool) :
    IsPreconnected (circleSide b ∪ sphere 0 1) := by
  cases b
  · have h : (closedBall (0 : ℂ) 1)ᶜ ∪ sphere 0 1 = closure (closedBall (0 : ℂ) 1)ᶜ := by
      rw [closure_compl, interior_closedBall _ one_ne_zero]
      ext z
      simp
      grind
    simpa [circleSide, h] using (Jordan.isPreconnected_compl_closedBall 0 1).closure
  · simpa [circleSide, ball_union_sphere] using (convex_closedBall (0 : ℂ) 1).isPreconnected

/-- The closure of a side adds only the circle. -/
theorem closure_circleSide_subset (b : Bool) :
    closure (circleSide b) ⊆ circleSide b ∪ sphere 0 1 := by
  cases b
  · rintro z hz
    simp only [circleSide, Bool.false_eq_true, if_false, closure_compl,
      interior_closedBall _ one_ne_zero, mem_compl_iff, mem_ball_zero_iff, not_lt] at hz ⊢
    rcases eq_or_lt_of_le hz with h | h
    · exact .inr (mem_sphere_zero_iff_norm.2 h.symm)
    · exact .inl (by simpa using h)
  · simpa [circleSide, ball_union_sphere] using closure_ball_subset_closedBall

/-- Near a point of the circle each side is connected. -/
theorem exists_halfNhd (b : Bool) {w : ℂ} (hw : ‖w‖ = 1) {U : Set ℂ} (hU : U ∈ 𝓝 w) :
    ∃ N ∈ 𝓝 w, ∃ S, S ⊆ U ∩ circleSide b ∧ IsPreconnected S ∧ N ∩ circleSide b ⊆ S := by
  have hw0 : w ≠ 0 := fun h => by simp [h] at hw
  let f : ℝ × ℝ → ℂ := fun x => (x.1 : ℂ) * Complex.exp (x.2 * Complex.I) * w
  have hf : Continuous f := by fun_prop
  obtain ⟨e, he, hball⟩ := Metric.mem_nhds_iff.1
    (hf.continuousAt (x := (1, 0)) |>.preimage_mem_nhds (t := U) (by simpa [f] using hU))
  set a := min e 1 with ha
  have ha0 : 0 < a := lt_min he one_pos
  let I : Set ℝ := if b then Ioo (1 - a) 1 else Ioo 1 (1 + a)
  have hI : IsPreconnected I := by
    cases b <;> simp only [I, Bool.false_eq_true, if_false, if_true] <;> exact isPreconnected_Ioo
  have hIa : ∀ r ∈ I, |r - 1| < a ∧ 0 < r ∧ ((r : ℂ) * 1 ∈ circleSide b) := by
    intro r hr
    have : a ≤ 1 := min_le_right _ _
    cases b <;> simp only [I, Bool.false_eq_true, if_false, if_true] at hr <;>
      refine ⟨abs_lt.2 ⟨by linarith [hr.1, hr.2], by linarith [hr.1, hr.2]⟩,
        by linarith [hr.1, hr.2], ?_⟩ <;>
      simp [circleSide, abs_of_pos (show 0 < r by linarith [hr.1, hr.2])] <;>
      linarith [hr.1, hr.2]
  refine ⟨{z | |‖z‖ - 1| < a ∧ |Complex.arg (z / w)| < a}, ?_, f '' (I ×ˢ Ioo (-a) a), ?_,
    (hI.prod isPreconnected_Ioo).image f hf.continuousOn, ?_⟩
  · refine Filter.inter_mem ?_ ?_
    · exact (continuous_norm.sub continuous_const).abs.continuousAt.preimage_mem_nhds
        (Iio_mem_nhds (by simpa [hw] using ha0))
    · have h1 : ContinuousAt (fun z => Complex.arg (z / w)) w :=
        (Complex.continuousAt_arg (by simp [div_self hw0])).comp
          (f := fun z => z / w) (continuous_id.div_const w).continuousAt
      exact h1.abs.preimage_mem_nhds (Iio_mem_nhds (by simpa [div_self hw0] using ha0))
  · rintro _ ⟨⟨r, θ⟩, ⟨hr, hθ⟩, rfl⟩
    obtain ⟨h1, h2, h3⟩ := hIa r hr
    refine ⟨hball ?_, ?_⟩
    · rw [mem_ball, Prod.dist_eq, Real.dist_eq, Real.dist_eq, sub_zero]
      exact max_lt (h1.trans_le (min_le_left _ _)) ((abs_lt.2 hθ).trans_le (min_le_left _ _))
    · have hn : ‖f (r, θ)‖ = ‖(r : ℂ) * 1‖ := by
        simp [f, hw, Complex.norm_exp_ofReal_mul_I]
      cases b <;> simp only [circleSide, Bool.false_eq_true, if_false, if_true, mem_compl_iff,
        mem_closedBall_zero_iff, mem_ball_zero_iff] at h3 ⊢ <;> rwa [hn]
  · rintro z ⟨⟨h1, h2⟩, h3⟩
    refine ⟨(‖z‖, Complex.arg (z / w)), ⟨?_, abs_lt.1 h2⟩, ?_⟩
    · cases b <;> simp only [I, circleSide, Bool.false_eq_true, if_false, if_true,
        mem_compl_iff, mem_closedBall_zero_iff, mem_ball_zero_iff, not_le] at h3 ⊢ <;>
        constructor <;> linarith [abs_lt.1 h1]
    · have h4 := Complex.norm_mul_exp_arg_mul_I (z / w)
      rw [norm_div, hw, div_one] at h4
      simp only [f]
      rw [h4, div_mul_cancel₀ _ hw0]

variable {ι : Type*} [Finite ι]

/-- **A face of a connected figure is a disc.** The open connected set `K` with its frontier on
finitely many disjoint Jordan curves, which lie in a preconnected set off `K`, is one side of a
single one of them. -/
theorem exists_homeomorph_face (h : ι → ℂ ≃ₜ ℂ)
    (hd : Pairwise fun i j => Disjoint (h i '' sphere 0 1) (h j '' sphere 0 1)) {K : Set ℂ}
    (hKo : IsOpen K) (hKc : IsConnected K) (hne : K ≠ univ)
    (hfr : frontier K = ⋃ i, h i '' sphere 0 1) {Γ : Set ℂ} (hΓ : IsPreconnected Γ)
    (hfΓ : frontier K ⊆ Γ) (hdis : Disjoint Γ K) :
    ∃ (H : ℂ ≃ₜ ℂ) (b : Bool), K = H '' circleSide b ∧ frontier K = H '' sphere 0 1 := by
  classical
  have hKJ : Disjoint K (frontier K) := by
    rw [hKo.frontier_eq]; exact disjoint_sdiff_right
  -- the side of `K` at each curve
  have hside : ∀ i, ∃ b, K ⊆ h i '' circleSide b := by
    intro i
    have hsub : K ⊆ h i '' circleSide true ∪ h i '' circleSide false := fun z hz => by
      obtain ⟨w, rfl⟩ := (h i).surjective z
      rcases (circleSide_union true).ge (mem_univ w) with hw | hw | hw
      · exact .inl (mem_image_of_mem _ hw)
      · exact .inr (mem_image_of_mem _ hw)
      · exact absurd (hfr.ge (mem_iUnion.2 ⟨i, mem_image_of_mem _ hw⟩))
          (disjoint_left.1 hKJ hz)
    have hdd : Disjoint (h i '' circleSide true) (h i '' circleSide false) :=
      (disjoint_image_iff (h i).injective).2 (disjoint_circleSide true)
    exact (hKc.isPreconnected.subset_or_subset
      ((h i).isOpenMap _ (isOpen_circleSide _)) ((h i).isOpenMap _ (isOpen_circleSide _)) hdd
      hsub).elim (fun hA => ⟨true, hA⟩) fun hB => ⟨false, hB⟩
  choose b hb using hside
  set W : Set ℂ := ⋂ i, h i '' circleSide (b i) with hW
  -- the region is all that is on its side of every curve
  have hWK : W = K := by
    refine Subset.antisymm (fun x hx => ?_) (subset_iInter hb)
    by_contra hxK
    set Q := W \ closure K
    have hQo : IsOpen Q :=
      (isOpen_iInter_of_finite fun i => (h i).isOpenMap _ (isOpen_circleSide _)).sdiff
        isClosed_closure
    have hxQ : x ∈ Q := ⟨hx, fun hc => by
      rcases mem_iUnion.1 (hfr.le ⟨hc, by rwa [hKo.interior_eq]⟩) with ⟨i, w, hw, rfl⟩
      obtain ⟨w', hw', e⟩ := mem_iInter.1 hx i
      obtain rfl := (h i).injective e
      cases hbi : b i <;> simp [hbi, circleSide, mem_sphere_zero_iff_norm.1 hw] at hw'⟩
    obtain ⟨y, hy⟩ : (frontier Q).Nonempty := by
      refine nonempty_frontier_iff.2 ⟨⟨x, hxQ⟩, fun hQ => ?_⟩
      obtain ⟨k, hk⟩ := hKc.nonempty
      exact (hQ.ge (mem_univ k)).2 (subset_closure hk)
    have hyJ : ∃ i, y ∈ h i '' sphere 0 1 := by
      by_contra hyJ
      push Not at hyJ
      have hyW : y ∈ W := mem_iInter.2 fun i => by
        have hcl : y ∈ h i '' closure (circleSide (b i)) := by
          rw [(h i).image_closure]
          exact closure_mono (sdiff_subset.trans (iInter_subset _ i)) hy.1
        obtain ⟨w, hw, rfl⟩ := hcl
        exact mem_image_of_mem _ ((closure_circleSide_subset _ hw).resolve_right
          fun hs => hyJ i (mem_image_of_mem _ hs))
      by_cases hyK : y ∈ closure K
      · by_cases hyK' : y ∈ K
        · obtain ⟨z, hz, hz'⟩ := mem_closure_iff.1 hy.1 K hKo hyK'
          exact hz'.2 (subset_closure hz)
        · obtain ⟨i, hi⟩ := mem_iUnion.1 (hfr.le ⟨hyK, by rwa [hKo.interior_eq]⟩)
          exact hyJ i hi
      · exact hy.2 (by rw [hQo.interior_eq]; exact ⟨hyW, hyK⟩)
    obtain ⟨i, w, hw, rfl⟩ := hyJ
    have hU : (⋃ j ∈ {j | j ≠ i}, h j '' sphere 0 1)ᶜ ∈ 𝓝 (h i w) := by
      refine ((Set.toFinite _).isClosed_biUnion fun j _ =>
        ((isCompact_sphere 0 1).image (h j).continuous).isClosed).isOpen_compl.mem_nhds ?_
      simp only [mem_compl_iff, mem_iUnion, not_exists]
      exact fun j hj => disjoint_left.1 (hd (Ne.symm hj)) (mem_image_of_mem _ hw)
    obtain ⟨N, hN, S, hSU, hS, hNS⟩ := exists_halfNhd (b i) (mem_sphere_zero_iff_norm.1 hw)
      ((h i).continuous.continuousAt.preimage_mem_nhds hU)
    -- the half neighbourhood is in `K`
    have hyK : h i w ∈ closure K := (hfr.ge (mem_iUnion.2 ⟨i, mem_image_of_mem _ hw⟩)).1
    have hmeet : ∀ {T : Set ℂ}, T ⊆ h i '' circleSide (b i) → h i w ∈ closure T →
        (T ∩ h i '' S).Nonempty := fun {T} hT hc => by
      obtain ⟨z, hzN, hzT⟩ := mem_closure_iff_nhds.1 hc (h i '' N) ((h i).isOpenMap.image_mem_nhds hN)
      obtain ⟨v, hv, rfl⟩ := hzN
      obtain ⟨v', hv', e⟩ := hT hzT
      exact ⟨h i v, hzT, mem_image_of_mem _ (hNS ⟨hv, (h i).injective e ▸ hv'⟩)⟩
    have hSK : h i '' S ⊆ K := by
      refine (hS.image _ (h i).continuous.continuousOn).subset_of_closure_inter_subset hKo
        (by obtain ⟨z, h1, h2⟩ := hmeet (hb i) hyK; exact ⟨z, h2, h1⟩) ?_
      rintro z ⟨hzc, hzS⟩
      by_contra hzK
      obtain ⟨j, hj⟩ := mem_iUnion.1 (hfr.le ⟨hzc, by rwa [hKo.interior_eq]⟩)
      obtain ⟨v, hv, rfl⟩ := hzS
      by_cases hji : j = i
      · subst hji
        obtain ⟨v', hv', e⟩ := hj
        obtain rfl := (h j).injective e
        have := (hSU hv).2
        cases hbi : b j <;> simp [hbi, circleSide, mem_sphere_zero_iff_norm.1 hv'] at this
      · exact (hSU hv).1 (mem_biUnion (show j ∈ {j | j ≠ i} from hji) hj)
    obtain ⟨z, hzQ, hzS⟩ := hmeet (sdiff_subset.trans (iInter_subset _ i)) hy.1
    exact hzQ.2 (subset_closure (hSK hzS))
  -- the other sides are apart, so there is one curve
  obtain ⟨i₀⟩ : Nonempty ι := by
    by_contra hι
    rw [not_nonempty_iff] at hι
    exact hne (hWK ▸ by simp [hW])
  set E : ι → Set ℂ := fun i => h i '' (circleSide (!b i) ∪ sphere 0 1)
  have hall : ∀ i, i = i₀ := by
    intro j
    by_contra hji
    have hEd : ∀ i k, i ≠ k → Disjoint (E i) (E k) := by
      intro i k hik
      have hsub : ∀ {i k}, i ≠ k → h k '' sphere 0 1 ⊆ h i '' circleSide (b i) := by
        intro i k hik z hz
        have hzK : z ∈ closure K := (hfr.ge (mem_iUnion.2 ⟨k, hz⟩)).1
        have : z ∈ h i '' closure (circleSide (b i)) := by
          rw [(h i).image_closure]
          exact closure_mono (hb i) hzK
        obtain ⟨w, hw, rfl⟩ := this
        exact mem_image_of_mem _ ((closure_circleSide_subset _ hw).resolve_right fun hs =>
          disjoint_left.1 (hd hik) (mem_image_of_mem _ hs) hz)
      -- the other side at `k` lies on this side at `i`
      have hk : E k ⊆ h i '' circleSide (b i) ∪ h i '' circleSide (!b i) := by
        intro z hz
        obtain ⟨w, rfl⟩ := (h i).surjective z
        rcases (circleSide_union (b i)).ge (mem_univ w) with hw | hw | hw
        · exact .inl (mem_image_of_mem _ hw)
        · exact .inr (mem_image_of_mem _ hw)
        · obtain ⟨v, hv | hv, e⟩ := hz
          · obtain ⟨v', hv', e'⟩ := hsub (Ne.symm hik) (mem_image_of_mem _ hw)
            obtain rfl := (h k).injective (e.trans e'.symm)
            exact absurd hv (disjoint_left.1 (disjoint_circleSide _) hv')
          · exact absurd ⟨v, hv, e⟩
              (disjoint_left.1 (hd hik) (mem_image_of_mem _ hw))
      have hEk : E k ⊆ h i '' circleSide (b i) := by
        refine ((isPreconnected_circleSide_union _).image _
          (h k).continuous.continuousOn).subset_left_of_subset_union
          ((h i).isOpenMap _ (isOpen_circleSide _)) ((h i).isOpenMap _ (isOpen_circleSide _))
          ((disjoint_image_iff (h i).injective).2 (disjoint_circleSide _)) hk ?_
        exact ⟨h k 1, ⟨1, .inr (by simp), rfl⟩, hsub hik ⟨1, by simp, rfl⟩⟩
      refine disjoint_left.2 fun z hzi hzk => ?_
      obtain ⟨w, hw, rfl⟩ := hzi
      obtain ⟨v, hv, e⟩ := hEk hzk
      obtain rfl := (h i).injective e
      rcases hw with hw | hw
      · exact disjoint_left.1 (disjoint_circleSide _) hv hw
      · cases hbi : b i <;> simp [hbi, circleSide, mem_sphere_zero_iff_norm.1 hw] at hv
    have hEc : ∀ i, IsClosed (E i) := fun i => by
      have hc : circleSide (!b i) ∪ sphere 0 1 = (circleSide (b i))ᶜ := by
        refine (eq_compl_iff_isCompl.2 (IsCompl.of_eq ?_ ?_)).symm.symm
        · refine disjoint_iff.1 (disjoint_union_left.2 ⟨(disjoint_circleSide _).symm, ?_⟩)
          exact disjoint_left.2 fun z hz hz' => by
            cases hbi : b i <;> simp [hbi, circleSide, mem_sphere_zero_iff_norm.1 hz] at hz'
        · rw [sup_comm]
          exact circleSide_union _
      exact (h i).isClosedMap _ (hc ▸ (isOpen_circleSide _).isClosed_compl)
    have hcover : Γ ⊆ E i₀ ∪ ⋃ i ∈ {i | i ≠ i₀}, E i := by
      intro z hz
      have hzW : z ∉ W := hWK ▸ disjoint_left.1 hdis hz
      rw [hW, mem_iInter, not_forall] at hzW
      obtain ⟨i, hi⟩ := hzW
      obtain ⟨w, rfl⟩ := (h i).surjective z
      have hwE : h i w ∈ E i := mem_image_of_mem _
        (((circleSide_union (b i)).ge (mem_univ w)).resolve_left fun hw =>
          hi (mem_image_of_mem _ hw))
      by_cases hii : i = i₀
      · exact .inl (hii ▸ hwE)
      · exact .inr (mem_biUnion (show i ∈ {i | i ≠ i₀} from hii) hwE)
    have h1 : ∀ i, (Γ ∩ E i).Nonempty := fun i =>
      ⟨h i 1, hfΓ (hfr.ge (mem_iUnion.2 ⟨i, 1, by simp, rfl⟩)), 1, .inr (by simp), rfl⟩
    obtain ⟨z, -, hz1, hz2⟩ := isPreconnected_closed_iff.1 hΓ (E i₀)
      (⋃ i ∈ {i | i ≠ i₀}, E i) (hEc _) ((Set.toFinite _).isClosed_biUnion fun i _ => hEc i)
      hcover (h1 i₀) ((h1 j).mono (inter_subset_inter_right _
        (subset_biUnion_of_mem (u := E) (show j ∈ {i | i ≠ i₀} from hji))))
    obtain ⟨i, hi, hz3⟩ := mem_iUnion₂.1 hz2
    exact disjoint_left.1 (hEd i₀ i (Ne.symm hi)) hz1 hz3
  refine ⟨h i₀, b i₀, ?_, ?_⟩
  · rw [← hWK, hW]
    exact Subset.antisymm (iInter_subset _ i₀) (subset_iInter fun i => by rw [hall i])
  · rw [hfr]
    exact Subset.antisymm (iUnion_subset fun i => by rw [hall i])
      (subset_iUnion (fun i => h i '' sphere 0 1) i₀)

end SkeinStructure.Guts

end
