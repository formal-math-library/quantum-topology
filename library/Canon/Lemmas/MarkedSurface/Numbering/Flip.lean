/-
Numberings and a loop that bounds a disc.
-/
import Canon.Lemmas.MarkedSurface.Numbering.Models
import Canon.Lemmas.MarkedSurface.WindingParity

/-!
# Numberings and a loop that bounds a disc

Let the boundary circle `C` of a closed disc `B` lie on `K`, let `K` not meet the rest of the
disc, and let `K` be a line near each point of `C` that is not marked.  A numbering of the
complement of `K` is constant on the open disc `B \ C`, with a value `v`, and it has one other
value `c` just outside the disc, all along `C`.  Replacing `v` by the third value gives another
numbering, and this is an involution without fixed points that does not change the numbering
outside the disc.  So weighted counts of the numberings of `K`, with weights read off outside
the disc, vanish modulo `2`: `MarkedSurface.sum_numbering_eq_zero_of_isDisk`.  This covers a
loop that bounds a disc without marked points, where `C` is a component of `K`, and a monogon,
where `C` passes through one marked point.

* `MarkedSurface.PlanarAt.exists_sides`: the two sides of a line point.
* `MarkedSurface.isDisk_diff_eq`, `MarkedSurface.isPreconnected_isDisk_diff`,
  `MarkedSurface.isDisk_subset_closure_diff`: the open disc `B \ C` is the image of the open
  unit disc, it is preconnected, and the points of `C` are limits of its points.
-/

open Topology Filter Set

namespace MarkedSurface

variable {S : Type*} [TopologicalSpace S] {M K : Set S} {χ : S → ZMod 3}

/-- **The two sides of a line point.**  If `K` is a line in a chart at `z`, there are two
preconnected sets off `K` whose closures contain `z` and which together contain all points off
`K` near `z`. -/
theorem PlanarAt.exists_sides {z : S} (h : PlanarAt K z {u | u.im = 0}) :
    ∃ P Q : Set S, IsPreconnected P ∧ IsPreconnected Q ∧ (∀ w ∈ P, w ∉ K) ∧ (∀ w ∈ Q, w ∉ K) ∧
      z ∈ closure P ∧ z ∈ closure Q ∧ ∀ᶠ w in 𝓝 z, w ∉ K → w ∈ P ∨ w ∈ Q := by
  obtain ⟨e, hz, hz0, hKe⟩ := h
  rw [image_inter_source_eq_iff] at hKe
  have h0t : (0 : ℂ) ∈ e.target := hz0 ▸ e.map_source hz
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 e.open_target 0 h0t
  have hzs : e.symm 0 = z := by rw [← hz0, e.left_inv hz]
  have side : ∀ σ : ℝ, |σ| = 1 →
      IsPreconnected (e.symm '' (Metric.ball 0 r ∩ {u : ℂ | 0 < 0 * u.re + σ * u.im})) ∧
      (∀ w ∈ e.symm '' (Metric.ball 0 r ∩ {u : ℂ | 0 < 0 * u.re + σ * u.im}), w ∉ K) ∧
      z ∈ closure (e.symm '' (Metric.ball 0 r ∩ {u : ℂ | 0 < 0 * u.re + σ * u.im})) := by
    intro σ hσ
    have hsub : Metric.ball 0 r ∩ {u : ℂ | 0 < 0 * u.re + σ * u.im} ⊆ e.target :=
      inter_subset_left.trans hball
    refine ⟨(((convex_ball 0 r).inter (convex_setOf_lt_re_im 0 σ 0)).isPreconnected).image _
      (e.continuousOn_symm.mono hsub), ?_, ?_⟩
    · rintro _ ⟨u, hu, rfl⟩ hK
      have h1 := (hKe _ (e.map_target (hsub hu))).1 hK
      rw [e.right_inv (hsub hu)] at h1
      have h2 : 0 < 0 * u.re + σ * u.im := hu.2
      have h3 : u.im = 0 := h1
      rw [h3] at h2
      simp at h2
    · rw [← hzs]
      refine ContinuousWithinAt.mem_closure_image (e.continuousOn_symm.continuousWithinAt h0t |>.mono
        hsub) ?_
      rw [mem_closure_iff_frequently]
      refine frequently_nhds_of_forall_add_smul 0 ⟨0, σ⟩ hr fun s hs0 hs1 => ⟨?_, ?_⟩
      · refine mem_ball_of_abs_re_add_abs_im_lt ?_
        rw [sub_zero, add_smul_re, add_smul_im]
        simp only [Complex.zero_re, Complex.zero_im, zero_add, mul_zero, abs_zero, abs_mul, hσ,
          mul_one, abs_of_pos hs0]
        exact hs1
      · change 0 < 0 * (0 + s • (⟨0, σ⟩ : ℂ)).re + σ * (0 + s • (⟨0, σ⟩ : ℂ)).im
        rw [add_smul_im, Complex.zero_im, zero_add, zero_mul, zero_add]
        have : σ * (0 + s * σ) = s * σ ^ 2 := by ring
        rw [this, ← sq_abs, hσ]
        simpa using hs0
  obtain ⟨hP1, hP2, hP3⟩ := side 1 abs_one
  obtain ⟨hQ1, hQ2, hQ3⟩ := side (-1) (by rw [abs_neg, abs_one])
  refine ⟨_, _, hP1, hQ1, hP2, hQ2, hP3, hQ3, ?_⟩
  have hopen : IsOpen (e.source ∩ e ⁻¹' Metric.ball 0 r) :=
    e.isOpen_inter_preimage Metric.isOpen_ball
  filter_upwards [hopen.mem_nhds ⟨hz, by rw [mem_preimage, hz0]; exact Metric.mem_ball_self hr⟩]
    with w hw hwK
  have him : (e w).im ≠ 0 := fun h' => hwK ((hKe w hw.1).2 h')
  rcases lt_or_gt_of_ne him with h1 | h1
  · exact Or.inr ⟨e w, ⟨hw.2, by
      change 0 < 0 * (e w).re + -1 * (e w).im
      linarith⟩, e.left_inv hw.1⟩
  · exact Or.inl ⟨e w, ⟨hw.2, by
      change 0 < 0 * (e w).re + 1 * (e w).im
      linarith⟩, e.left_inv hw.1⟩

/-- A closed disc without its boundary circle is the image of the open unit disc. -/
theorem isDisk_diff_eq {B C : Set S} (hD : IsDisk B C) :
    ∃ f : Metric.closedBall (0 : ℂ) 1 → S, Continuous f ∧ B \ C = f '' {z | ‖(z : ℂ)‖ < 1} ∧
      C = f '' {z | ‖(z : ℂ)‖ = 1} := by
  obtain ⟨f, hf, rfl, rfl⟩ := hD
  exact ⟨f, hf.continuous, range_diff_image_sphere hf.injective, rfl⟩

/-- The open unit disc, as a subset of the closed unit disc, is the preimage of the open ball. -/
theorem image_val_setOf_norm_lt_one :
    ((↑) : Metric.closedBall (0 : ℂ) 1 → ℂ) '' {z | ‖(z : ℂ)‖ < 1} = Metric.ball 0 1 := by
  ext z
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact mem_ball_zero_iff.2 hx
  · intro hz
    exact ⟨⟨z, Metric.ball_subset_closedBall hz⟩, mem_ball_zero_iff.1 hz, rfl⟩

/-- A closed disc without its boundary circle is preconnected. -/
theorem isPreconnected_isDisk_diff {B C : Set S} (hD : IsDisk B C) : IsPreconnected (B \ C) := by
  obtain ⟨f, hf, hI, -⟩ := isDisk_diff_eq hD
  rw [hI]
  refine IsPreconnected.image ?_ _ hf.continuousOn
  rw [← Topology.IsInducing.subtypeVal.isPreconnected_image, image_val_setOf_norm_lt_one]
  exact (convex_ball (0 : ℂ) 1).isPreconnected

/-- A closed disc without its boundary circle is not empty. -/
theorem nonempty_isDisk_diff {B C : Set S} (hD : IsDisk B C) : (B \ C).Nonempty := by
  obtain ⟨f, -, hI, -⟩ := isDisk_diff_eq hD
  rw [hI]
  exact ⟨f ⟨0, by simp⟩, ⟨0, by simp⟩, by simp, rfl⟩

/-- The points of the boundary circle of a closed disc are limits of points of the disc off the
circle. -/
theorem isDisk_subset_closure_diff {B C : Set S} (hD : IsDisk B C) : C ⊆ closure (B \ C) := by
  obtain ⟨f, hf, hI, rfl⟩ := isDisk_diff_eq hD
  rw [hI]
  rintro _ ⟨u, -, rfl⟩
  refine image_closure_subset_closure_image hf (mem_image_of_mem f ?_)
  rw [closure_subtype, image_val_setOf_norm_lt_one, closure_ball (0 : ℂ) one_ne_zero]
  exact u.2

/-- The third element of `ZMod 3`, for two different elements. -/
theorem third_value : ∀ v c : ZMod 3, v ≠ c → -v - c ≠ v ∧ -v - c ≠ c ∧ -(-v - c) - c = v := by
  decide

/-- Every element of `ZMod 3` is one of `c`, `c + 1`, `c + 2`, and these are different. -/
theorem zmod_three_cases : ∀ a c : ZMod 3, (a = c ∨ a = c + 1 ∨ a = c + 2) ∧ c ≠ c + 1 ∧
    c ≠ c + 2 := by
  decide

/-- **A loop that bounds a disc kills the count of numberings.**  Let `B` be a closed disc in a
Hausdorff surface whose boundary circle `C` lies on `K` while the open disc `B \ C` is open and
does not meet `K`; let `K` be a line in a chart at each point of `C` that is not marked, and let
the part of `C` off the marked points be preconnected and not empty.  Let the weight `wt` of a
function depend only on its values on a set `X₀` of points off the open disc, among them the
base point `b`.  In a commutative monoid in which `r + r = 0`, the weighted count of the
numberings of `K` vanishes. -/
theorem sum_numbering_eq_zero_of_isDisk [T2Space S] {R : Type*} [AddCommMonoid R]
    (h2 : ∀ r : R, r + r = 0) {B C : Set S} (hD : IsDisk B C) (hCK : C ⊆ K) (hBK : B ∩ K ⊆ C)
    (hopen : IsOpen (B \ C)) (hline : ∀ z ∈ C, z ∉ M → PlanarAt K z {u | u.im = 0})
    (hconn : IsPreconnected (C \ M)) (hne : (C \ M).Nonempty) {X₀ : Set S}
    (hX₀ : ∀ x ∈ X₀, x ∉ B \ C) {b : S} (hb : b ∈ X₀) (wt : (S → ZMod 3) → R)
    (hwt : ∀ χ χ' : S → ZMod 3, (∀ x ∈ X₀, χ x = χ' x) → wt χ = wt χ')
    (hf : {χ | IsNumbering M K b χ}.Finite) : ∑ χ ∈ hf.toFinset, wt χ = 0 := by
  classical
  set I : Set S := B \ C with hI
  have hIK : ∀ w ∈ I, w ∉ K := fun w hw hwK => hw.2 (hBK ⟨hw.1, hwK⟩)
  have hIc : IsPreconnected I := isPreconnected_isDisk_diff hD
  obtain ⟨y₀, hy₀⟩ := nonempty_isDisk_diff hD
  obtain ⟨z₀, hz₀⟩ := hne
  have hBc : IsClosed B := by
    obtain ⟨f, hf, rfl, -⟩ := hD
    have : CompactSpace (Metric.closedBall (0 : ℂ) 1) :=
      isCompact_iff_compactSpace.1 (isCompact_closedBall 0 1)
    exact (isCompact_range hf.continuous).isClosed
  have hcl : C ⊆ closure I := isDisk_subset_closure_diff hD
  -- the value just outside the disc, and the involution
  let cOut : (S → ZMod 3) → ZMod 3 := fun χ =>
    Classical.epsilon fun c : ZMod 3 => ∃ᶠ w in 𝓝 z₀, w ∉ K ∧ w ∉ I ∧ χ w = c
  let τ : (S → ZMod 3) → S → ZMod 3 := fun χ w => if w ∈ I then -(χ y₀) - cOut χ else χ w
  have key : ∀ χ : S → ZMod 3, (∀ z, IsNumberingAt M K χ z) →
      (∀ w ∈ I, χ w = χ y₀) ∧ χ y₀ ≠ cOut χ ∧ ∀ z ∈ C, z ∉ M →
        (∀ᶠ w in 𝓝 z, w ∉ K → w ∉ I → χ w = cOut χ) ∧ ∃ᶠ w in 𝓝 z, w ∉ K ∧ w ∉ I := by
    intro χ hχ
    have hconst : ∀ w ∈ I, χ w = χ y₀ := fun w hw =>
      eq_of_isNumberingAt hIc hIK (fun w _ => hχ w) hw hy₀
    -- the value on the outer side of a point of the circle
    have hloc : ∀ z ∈ C, z ∉ M → ∃ a, a ≠ χ y₀ ∧
        (∀ᶠ w in 𝓝 z, w ∉ K → w ∉ I → χ w = a) ∧ ∃ᶠ w in 𝓝 z, w ∉ K ∧ w ∉ I := by
      intro z hzC hzM
      obtain ⟨P, Q, hP, hQ, hPK, hQK, hzP, hzQ, hev⟩ := (hline z hzC hzM).exists_sides
      have hside : ∀ P : Set S, IsPreconnected P → (∀ w ∈ P, w ∉ K) → P ⊆ I ∨ P ⊆ Bᶜ := by
        intro P hP hPK
        refine IsPreconnected.subset_or_subset hopen hBc.isOpen_compl ?_ ?_ hP
        · exact disjoint_left.2 fun w hw hw' => hw' hw.1
        · intro w hw
          by_cases hwB : w ∈ B
          · exact Or.inl ⟨hwB, fun hwC => hPK w hw (hCK hwC)⟩
          · exact Or.inr hwB
      have hnc := (hχ z).not_eventually_const (hCK hzC) hzM
      have aux : ∀ P Q : Set S, IsPreconnected Q → (∀ w ∈ Q, w ∉ K) → z ∈ closure Q →
          (∀ᶠ w in 𝓝 z, w ∉ K → w ∈ P ∨ w ∈ Q) → P ⊆ I → Q ⊆ Bᶜ → ∃ a, a ≠ χ y₀ ∧
            (∀ᶠ w in 𝓝 z, w ∉ K → w ∉ I → χ w = a) ∧ ∃ᶠ w in 𝓝 z, w ∉ K ∧ w ∉ I := by
        intro P Q hQ hQK hzQ hev hPI hQB
        obtain ⟨w₀, hw₀⟩ : Q.Nonempty := closure_nonempty_iff.1 ⟨z, hzQ⟩
        have hQc : ∀ w ∈ Q, χ w = χ w₀ := fun w hw =>
          eq_of_isNumberingAt hQ hQK (fun w _ => hχ w) hw hw₀
        refine ⟨χ w₀, fun ha => hnc ⟨χ y₀, ?_⟩, ?_, ?_⟩
        · filter_upwards [hev] with w hw hwK
          rcases hw hwK with h | h
          · exact hconst w (hPI h)
          · rw [hQc w h, ha]
        · filter_upwards [hev] with w hw hwK hwI
          rcases hw hwK with h | h
          · exact absurd (hPI h) hwI
          · exact hQc w h
        · exact (mem_closure_iff_frequently.1 hzQ).mono fun w hw =>
            ⟨hQK w hw, fun hwI => hQB hw hwI.1⟩
      obtain ⟨w, hwI, hw⟩ :=
        ((mem_closure_iff_frequently.1 (hcl hzC)).and_eventually hev).exists
      rcases hside P hP hPK with hPin | hPout <;> rcases hside Q hQ hQK with hQin | hQout
      · exfalso
        refine hnc ⟨χ y₀, ?_⟩
        filter_upwards [hev] with w hw hwK
        rcases hw hwK with h | h
        · exact hconst w (hPin h)
        · exact hconst w (hQin h)
      · exact aux P Q hQ hQK hzQ hev hPin hQout
      · exact aux Q P hP hPK hzP (hev.mono fun w hw hwK => (hw hwK).symm) hQin hPout
      · exfalso
        rcases hw (hIK w hwI) with h | h
        · exact hPout h hwI.1
        · exact hQout h hwI.1
    -- the outer value at the base point of the circle is the value of `cOut`
    obtain ⟨c, hc, hcout, hcfreq⟩ := hloc z₀ hz₀.1 hz₀.2
    have hcOut : cOut χ = c := by
      have hex : ∃ a, ∃ᶠ w in 𝓝 z₀, w ∉ K ∧ w ∉ I ∧ χ w = a :=
        ⟨c, (hcfreq.and_eventually hcout).mono fun w hw => ⟨hw.1.1, hw.1.2, hw.2 hw.1.1 hw.1.2⟩⟩
      obtain ⟨w, ⟨hwK, hwI, hw⟩, hw'⟩ :=
        ((Classical.epsilon_spec hex).and_eventually hcout).exists
      exact hw.symm.trans (hw' hwK hwI)
    rw [hcOut]
    refine ⟨hconst, hc.symm, fun z hzC hzM => ?_⟩
    -- the outer value is the same along the circle
    set Uc : ZMod 3 → Set S := fun a => {z | ∀ᶠ w in 𝓝 z, w ∉ K → w ∉ I → χ w = a} with hUc
    have hUo : ∀ a, IsOpen (Uc a) := fun a => isOpen_setOfPred_eventually_nhds
    have hsub : C \ M ⊆ Uc c ∪ (Uc (c + 1) ∪ Uc (c + 2)) := by
      intro z hz
      obtain ⟨a, -, ha, -⟩ := hloc z hz.1 hz.2
      rcases (zmod_three_cases a c).1 with rfl | rfl | rfl
      exacts [Or.inl ha, Or.inr (Or.inl ha), Or.inr (Or.inr ha)]
    have hdisj : (C \ M) ∩ (Uc c ∩ (Uc (c + 1) ∪ Uc (c + 2))) = ∅ := by
      rw [eq_empty_iff_forall_notMem]
      rintro z ⟨hz, hzc, hz'⟩
      obtain ⟨a, -, -, hafreq⟩ := hloc z hz.1 hz.2
      have hzc' : ∀ᶠ w in 𝓝 z, w ∉ K → w ∉ I → χ w = c := hzc
      rcases hz' with h | h
      · have h' : ∀ᶠ w in 𝓝 z, w ∉ K → w ∉ I → χ w = c + 1 := h
        obtain ⟨w, ⟨hwK, hwI⟩, h1, h2⟩ := (hafreq.and_eventually (hzc'.and h')).exists
        exact (zmod_three_cases c c).2.1 ((h1 hwK hwI).symm.trans (h2 hwK hwI))
      · have h' : ∀ᶠ w in 𝓝 z, w ∉ K → w ∉ I → χ w = c + 2 := h
        obtain ⟨w, ⟨hwK, hwI⟩, h1, h2⟩ := (hafreq.and_eventually (hzc'.and h')).exists
        exact (zmod_three_cases c c).2.2 ((h1 hwK hwI).symm.trans (h2 hwK hwI))
    rcases (isPreconnected_iff_subset_of_disjoint.1 hconn) (Uc c) (Uc (c + 1) ∪ Uc (c + 2)) (hUo c)
      ((hUo _).union (hUo _)) hsub hdisj with h | h
    · obtain ⟨a, -, -, hafreq⟩ := hloc z hzC hzM
      exact ⟨h ⟨hzC, hzM⟩, hafreq⟩
    · exfalso
      have h1 : z₀ ∈ (C \ M) ∩ (Uc c ∩ (Uc (c + 1) ∪ Uc (c + 2))) := ⟨hz₀, hcout, h hz₀⟩
      rw [hdisj] at h1
      exact h1
  have hτmem : ∀ χ : S → ZMod 3, IsNumbering M K b χ → IsNumbering M K b (τ χ) := by
    intro χ hχ
    obtain ⟨hconst, hvc, hC⟩ := key χ hχ.2
    obtain ⟨t1, t2, -⟩ := third_value _ _ hvc
    refine ⟨(if_neg (hX₀ b hb)).trans hχ.1, fun z => ?_⟩
    by_cases hzI : z ∈ I
    · refine isNumberingAt_of_notMem (hIK z hzI) ?_
      filter_upwards [hopen.mem_nhds hzI] with w hw
      change (if w ∈ I then -(χ y₀) - cOut χ else χ w) = if z ∈ I then -(χ y₀) - cOut χ else χ z
      rw [if_pos hw, if_pos hzI]
    by_cases hzB : z ∈ B
    · have hzC : z ∈ C := by
        by_contra h
        exact hzI ⟨hzB, h⟩
      refine ⟨fun _ => (if_neg hzI).trans ((hχ.2 z).1 (hCK hzC)), fun h => absurd (hCK hzC) h,
        fun _ hzM => Or.inl ⟨hline z hzC hzM, ?_⟩⟩
      rintro ⟨a₀, ha₀⟩
      obtain ⟨hout, hfreq⟩ := hC z hzC hzM
      obtain ⟨w, hwI, hw⟩ :=
        ((mem_closure_iff_frequently.1 (hcl hzC)).and_eventually ha₀).exists
      have e1 : -(χ y₀) - cOut χ = a₀ := by
        have h1 : (if w ∈ I then -(χ y₀) - cOut χ else χ w) = a₀ := hw (hIK w hwI)
        rwa [if_pos hwI] at h1
      obtain ⟨w', ⟨hw'K, hw'I⟩, hw'1, hw'2⟩ := (hfreq.and_eventually (ha₀.and hout)).exists
      have e2 : cOut χ = a₀ := by
        have h1 : (if w' ∈ I then -(χ y₀) - cOut χ else χ w') = a₀ := hw'1 hw'K
        rw [if_neg hw'I] at h1
        rw [← h1]
        exact (hw'2 hw'K hw'I).symm
      exact t2 (e1.trans e2.symm)
    · exact (hχ.2 z).congr hBc.isOpen_compl hzB rfl fun w hw => if_neg fun h => hw h.1
  have hcOutτ : ∀ χ : S → ZMod 3, cOut (τ χ) = cOut χ := by
    intro χ
    have hpred : (fun c : ZMod 3 => ∃ᶠ w in 𝓝 z₀, w ∉ K ∧ w ∉ I ∧ τ χ w = c) =
        fun c : ZMod 3 => ∃ᶠ w in 𝓝 z₀, w ∉ K ∧ w ∉ I ∧ χ w = c := by
      funext c
      refine propext (frequently_congr (Eventually.of_forall fun w => ?_))
      refine and_congr_right fun _ => and_congr_right fun hwI => ?_
      change (if w ∈ I then -(χ y₀) - cOut χ else χ w) = c ↔ χ w = c
      rw [if_neg hwI]
    change Classical.epsilon _ = Classical.epsilon _
    rw [hpred]
  refine Finset.sum_involution (fun χ _ => τ χ) ?_ ?_ ?_ ?_
  · intro χ hχ
    have h1 : wt (τ χ) = wt χ := hwt _ _ fun x hx => if_neg (hX₀ x hx)
    rw [h1, h2]
  · intro χ hχ _ heq
    rw [Set.Finite.mem_toFinset] at hχ
    obtain ⟨-, hvc, -⟩ := key χ hχ.2
    have h1 : τ χ y₀ = χ y₀ := congrFun heq y₀
    have h3 : (if y₀ ∈ I then -(χ y₀) - cOut χ else χ y₀) = χ y₀ := h1
    rw [if_pos hy₀] at h3
    exact (third_value _ _ hvc).1 h3
  · intro χ hχ
    rw [Set.Finite.mem_toFinset] at hχ ⊢
    exact hτmem χ hχ
  · intro χ hχ
    rw [Set.Finite.mem_toFinset] at hχ
    obtain ⟨hconst, hvc, -⟩ := key χ hχ.2
    funext w
    change (if w ∈ I then -(τ χ y₀) - cOut (τ χ) else τ χ w) = χ w
    rw [hcOutτ]
    by_cases hw : w ∈ I
    · have h1 : τ χ y₀ = -(χ y₀) - cOut χ := if_pos hy₀
      rw [if_pos hw, h1, (third_value _ _ hvc).2.2, hconst w hw]
    · rw [if_neg hw]
      exact if_neg hw

end MarkedSurface
