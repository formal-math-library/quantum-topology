/-
Slides of the nodes of the proof are slides of attaching links.
-/
import Canon.Lemmas.Links5.Proofs.Cerf.Isotopies
import Canon.Lemmas.Links5.Proofs.Cerf.Normals
import Canon.Lemmas.Links5.Proofs.Cerf.WrapIsotopy
import Canon.Lemmas.Links5.Proofs.Cerf.WrapSlide

/-!
# Slides of the proof are slides of attaching links

A slide of the proof moves a tube across the circle of another tube in a chart of the level.  Up to
isotopies the moved tube is a band sum with a parallel of that circle.

## Main results

* `Links5.Cerf.exists_published_isSlide`.
-/

open Set Filter Function Metric Manifold HandleCalculus HandleCalculus.Cerf
open scoped Manifold ContDiff Topology Real

noncomputable section

namespace Links5.Cerf

variable {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]

omit [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M] in
/-- Parts of tubes over compact sets of normal coordinates are closed. -/
theorem isClosed_image_prod {T : ℝ × ℂ → M} (hT : Continuous T)
    (hper : ∀ t w, T (t + 2 * π, w) = T (t, w)) {D : Set ℝ} (hD : IsClosed D)
    (hDper : ∀ t ∈ D, ∀ n : ℤ, t - n * (2 * π) ∈ D) {C : Set ℂ} (hC : IsCompact C) :
    IsClosed (T '' D ×ˢ C) := by
  have e : T '' D ×ˢ C = T '' (D ∩ Icc 0 (2 * π)) ×ˢ C := by
    refine Subset.antisymm ?_ (image_mono (prod_mono inter_subset_left Subset.rfl))
    rintro _ ⟨⟨t, w⟩, ⟨ht, hw⟩, rfl⟩
    obtain ⟨n, hn⟩ := exists_sub_period_mem t
    refine ⟨(t - n * (2 * π), w), ⟨⟨hDper t ht n, hn⟩, hw⟩, ?_⟩
    have h := apply_add_int hper n (t - n * (2 * π)) w
    rw [sub_add_cancel] at h
    exact h.symm
  rw [e]
  exact (((isCompact_Icc.inter_left hD).prod hC).image hT).isClosed

variable [IsManifold (𝓡 4) ∞ M] [CompactSpace M] {A B : Node M}
  {N N' : Published5.Cerf.AttachingLink M}

/-- **Slides of the proof are slides of attaching links**, up to isotopies. -/
theorem exists_published_isSlide (hA : Shows A N) (hB : Shows B N') (h : A.IsSlide B) :
    ∃ N₁ N₂, Relation.EqvGen IsIsotopy N N₁ ∧ N₁.IsSlide N₂ ∧
      Relation.EqvGen IsIsotopy N₂ N' := by
  obtain ⟨hlow, hlev, e, i, j, Φ, hne, hΦ, hinj, himm, hmem, hdis, hkeep, hj, hwin, hline, hout⟩ :=
    h
  set S : Set M := {x | N.cut x = 0} with hS
  have hAS : A.level = S := hA.level_eq
  have hreg : ∀ x, N.cut x = 0 → mfderiv (𝓡 4) 𝓘(ℝ, ℝ) N.cut x ≠ 0 := by
    obtain ⟨C, hC, hCN⟩ := exists_shows N
    exact hCN ▸ hC.isRegular.mfderiv_ne_zero
  have hTA : IsTubeSystem S A.tube := hAS ▸ hA.isRegular.isTubeSystem
  have hTB : IsTubeSystem S fun k => B.tube (e k) :=
    hAS ▸ hlev ▸ hB.isRegular.isTubeSystem.reindex e
  -- the tubes in the normal coordinates of the slide
  let a : Fin A.count → ℂ := fun k => if k = i then Complex.I / 8 else
    if k = j then 3 * Complex.I / 8 else 1
  let b : Fin A.count → ℂ := fun k => if k = j then -(Complex.I / 4) else 0
  let r : Fin A.count → ℝ := fun k => if k = j then 1 / 4 else 1
  have ha : ∀ k, a k ≠ 0 := fun k => by
    simp only [a]
    split_ifs <;> simp
  have hr : ∀ k, 0 < r k ∧ r k ≤ 1 := fun k => by
    simp only [r]
    split_ifs <;> norm_num
  set T₁ : Fin A.count → ℝ × ℂ → M := fun k p => A.tube k (p.1, a k * p.2 + b k) with hT₁
  set T : Fin A.count → ℝ × ℂ → M := fun k p => B.tube (e k) (p.1, a k * r k * p.2 + b k) with hT
  have h₁ : AreIsotopicTubes S A.tube T₁ := areIsotopicTubes_comp_affine hTA ha b
  have h₂ : AreIsotopicTubes S (fun k => B.tube (e k)) T :=
    areIsotopicTubes_comp_affine hTB (fun k => mul_ne_zero (ha k)
      (by exact_mod_cast (hr k).1.ne')) b
  have hTk : ∀ k, k ≠ i → ∀ t (w : ℂ), T k (t, w) = T₁ k (t, r k * w) := fun k hk t w => by
    simp only [hT, hT₁, hkeep k hk, mul_assoc]
  have hTi : ∀ t (w : ℂ), T i (t, w) = B.tube (e i) (t, Complex.I / 8 * w) := fun t w => by
    simp [hT, a, b, r, hne]
  have hT₁i : ∀ t (w : ℂ), T₁ i (t, w) = A.tube i (t, Complex.I / 8 * w) := fun t w => by
    simp [hT₁, a, b, hne]
  have hT₁j : ∀ t (w : ℂ), ‖w‖ ≤ 1 → T₁ j (t, w) =
      Φ (((1 - 3 * w.im / 64 : ℝ) : ℂ) * Circle.exp t, (3 * w.re - 2) / 64) := fun t w hw => by
    have h1 := abs_le.1 ((Complex.abs_re_le_norm w).trans hw)
    have h2 := abs_le.1 ((Complex.abs_im_le_norm w).trans hw)
    have e1 : a j * w + b j = ⟨-3 * w.im / 8, (3 * w.re - 2) / 8⟩ := by
      simp only [a, b, if_neg hne.symm, if_true]
      refine Complex.ext ?_ ?_ <;> simp <;> ring
    have e2 : ‖a j * w + b j‖ ≤ 1 := by
      rw [e1]
      refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
      show |-3 * w.im / 8| + |(3 * w.re - 2) / 8| ≤ 1
      have h3 : |-3 * w.im / 8| ≤ 3 / 8 := abs_le.2 ⟨by linarith, by linarith⟩
      have h4 : |(3 * w.re - 2) / 8| ≤ 5 / 8 := abs_le.2 ⟨by linarith, by linarith⟩
      linarith
    show A.tube j (t, a j * w + b j) = _
    rw [hj t _ e2, e1, planarTube]
    refine congrArg Φ (Prod.ext ?_ ?_)
    · refine congrArg (fun c : ℝ => (c : ℂ) * (Circle.exp t : ℂ)) ?_
      show 1 + -3 * w.im / 8 / 8 = 1 - 3 * w.im / 64
      ring
    · show (3 * w.re - 2) / 8 / 8 = (3 * w.re - 2) / 64
      ring
  have hmiss : ∀ k, k ≠ i → k ≠ j → ∀ t (w : ℂ), ‖w‖ ≤ 1 → T₁ k (t, w) ∉ Φ '' slideDomain :=
    fun k hk hkj t w hw h => Set.disjoint_left.1 (hdis k hk hkj) h
      ⟨(t, w), ⟨mem_univ t, mem_closedBall_zero_iff.2 hw⟩, by simp [hT₁, a, b, hk, hkj]⟩
  -- the strip of parallels of the moved tube
  have hI : ∀ u : ℝ, Complex.I / 8 * u = ⟨0, u / 8⟩ := fun u => by
    refine Complex.ext ?_ ?_
    · simp
    · simp
      ring
  have hIn : ∀ u ∈ Icc (0 : ℝ) 1, ‖Complex.I / 8 * (u : ℂ)‖ ≤ 1 := fun u hu => by
    rw [hI]
    refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
    show |(0 : ℝ)| + |u / 8| ≤ 1
    rw [abs_zero, zero_add, abs_le]
    constructor <;> linarith [hu.1, hu.2]
  have hline' : ∀ x : ℝ, |x| < 8 → ∀ u ∈ Icc (0 : ℝ) 1,
      T₁ i (x / 16, u) = Φ (⟨x, -3⟩, u / 64) ∧ T i (x / 16, u) = Φ (⟨x, slideGraph x⟩, u / 64) :=
    fun x hx u hu => by
      obtain ⟨h1, h2⟩ := hline x _ hx (hIn u hu)
      rw [hT₁i, hTi, h1, h2, hI]
      have e1 : u / 8 / 8 = u / 64 := by ring
      simp [e1]
  have hwin' : ∀ t : ℝ, ∀ u ∈ Icc (0 : ℝ) 1, T₁ i (t, u) ∈ Φ '' slideDomain →
      ∃ (x : ℝ) (n : ℤ), |x| < 8 ∧ t = x / 16 + n * (2 * π) := fun t u hu h =>
    hwin t _ (hIn u hu) (hT₁i t u ▸ h)
  let D : Set ℝ := {t | ∀ n : ℤ, 15 / 32 ≤ |t - n * (2 * π)|}
  have hD : ∀ t, (¬ ∃ (x : ℝ) (n : ℤ), |x| < 15 / 2 ∧ t = x / 16 + n * (2 * π)) → t ∈ D :=
    fun t ht n => by
      by_contra! h
      refine ht ⟨16 * (t - n * (2 * π)), n, ?_, by ring⟩
      rw [abs_mul]
      norm_num
      linarith
  have hkeep' : ∀ t ∈ D, ∀ u ∈ Icc (0 : ℝ) 1, T i (t, u) = T₁ i (t, u) := fun t ht u hu => by
    rw [hTi, hT₁i]
    exact hout t _ (hIn u hu) fun n => by linarith [ht n]
  -- everything else stays
  let Z : Set M := (⋃ k, ⋃ _ : k ≠ i, T k '' univ ×ˢ closedBall (0 : ℂ) 1) ∪
    T i '' D ×ˢ ((fun u : ℝ => (u : ℂ)) '' Icc 0 1)
  have hZ : IsClosed Z := by
    refine (isClosed_iUnion_of_finite fun k => isClosed_iUnion_of_finite fun _ =>
      isClosed_image_prod (h₂.right.contMDiff k).continuous (h₂.right.periodic k) isClosed_univ
        (fun _ _ _ => mem_univ _) (isCompact_closedBall _ _)).union
      (isClosed_image_prod (h₂.right.contMDiff i).continuous (h₂.right.periodic i) ?_ ?_
        (isCompact_Icc.image Complex.continuous_ofReal))
    · simp only [D, ofPred_forall]
      exact isClosed_iInter fun n => isClosed_le continuous_const (by fun_prop)
    · intro t ht m n
      have h := ht (m + n)
      push_cast at h
      rwa [add_mul, ← sub_sub] at h
  obtain ⟨g, hg, hgZ, hgT⟩ := exists_wrap_isotopy N.contMDiff_cut hreg hΦ hinj himm
    (fun p hp => hAS.subset (hmem hp)) (ε := 1 / 64) (by norm_num) hZ fun p hp h7 hh => by
      rintro (h | ⟨⟨t, _⟩, ⟨ht, ⟨u, hu, rfl⟩⟩, h⟩)
      · obtain ⟨k, h⟩ := mem_iUnion.1 h
        obtain ⟨hk, ⟨t, w⟩, ⟨-, hw⟩, h⟩ := mem_iUnion.1 h
        rw [mem_closedBall_zero_iff] at hw
        rw [hTk k hk] at h
        rcases eq_or_ne k j with rfl | hkj
        · have hw' : ‖(r k : ℂ) * w‖ ≤ 1 := by
            rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hr k).1.le]
            exact mul_le_one₀ (hr k).2 (norm_nonneg w) hw
          rw [hT₁j t _ hw'] at h
          have h1 := congrArg Prod.snd (hinj (circle_mem_slideDomain t hw') hp h)
          have h2 : ((r k : ℂ) * w).re = w.re / 4 := by simp [r]; ring
          have h3 := (le_abs_self _).trans ((Complex.abs_re_le_norm w).trans hw)
          rw [h2] at h1
          have h4 : (3 * (w.re / 4) - 2) / 64 = p.2 := h1
          linarith [hh.1]
        · exact hmiss k hk hkj t _ (by simpa [r, hkj] using hw) ⟨p, hp, h.symm⟩
      · rw [hkeep' t ht u hu] at h
        obtain ⟨x, n, hx, rfl⟩ := hwin' t u hu (h ▸ ⟨p, hp, rfl⟩)
        rw [apply_add_int (h₁.right.periodic i), (hline' x hx u hu).1] at h
        have h1 : x = p.1.re :=
          congrArg (fun q : ℂ × ℝ => q.1.re) (hinj (line_mem_slideDomain hx hu) hp h)
        have h2 := ht n
        rw [add_sub_cancel_right, abs_div, h1] at h2
        norm_num at h2
        linarith
  have h₃ : AreIsotopicTubes S T fun k p => g (T k p) := hgT _ T h₂.right
  have hstay : ∀ k, k ≠ i → ∀ t (w : ℂ), ‖w‖ ≤ 1 → g (T k (t, w)) = T k (t, w) := fun k hk t w hw =>
    hgZ _ (.inl (mem_iUnion.2 ⟨k, mem_iUnion.2 ⟨hk, (t, w),
      ⟨mem_univ t, mem_closedBall_zero_iff.2 hw⟩, rfl⟩⟩))
  -- the two attaching links
  let A₁ : Node M := ⟨A.cut, A.count, T₁⟩
  let B₁ : Node M := ⟨A.cut, A.count, fun k p => g (T k p)⟩
  let N₁ := withTube N (isTubeFamily_of_isTubeSystem h₁.right)
  let N₂ := withTube N (isTubeFamily_of_isTubeSystem h₃.right)
  have hA₁ : Shows A₁ N₁ := ⟨⟨hA.isRegular.contMDiff_cut, hA.isRegular.mfderiv_ne_zero,
    (hAS ▸ h₁.right : IsTubeSystem A.level T₁)⟩, hA.low_eq, hAS, Equiv.refl _, fun _ _ _ _ => rfl⟩
  have hB₁ : Shows B₁ N₂ := ⟨⟨hA.isRegular.contMDiff_cut, hA.isRegular.mfderiv_ne_zero,
    (hAS ▸ h₃.right : IsTubeSystem A.level fun k p => g (T k p))⟩, hA.low_eq, hAS, Equiv.refl _,
      fun _ _ _ _ => rfl⟩
  refine ⟨N₁, N₂, (eqvGen_isIsotopy_iff hA hA₁).2 (.rel _ _ ⟨hA.isRegular, hA₁.isRegular,
    .inr (.inl (isTubeIsotopy_of_areIsotopicTubes rfl rfl (Equiv.refl _) (Equiv.refl _)
      (hAS ▸ h₁)))⟩), ?_, (eqvGen_isIsotopy_iff hB₁ hB).2 (.symm _ _ (.rel _ _ ⟨hB.isRegular,
        hB₁.isRegular, .inr (.inl (isTubeIsotopy_of_areIsotopicTubes hlow.symm hlev.symm e
          (Equiv.refl _) (hlev ▸ hAS ▸ h₂.trans h₃)))⟩))⟩
  refine isSlide_of_chart (N₁ := N₁) (N₂ := N₂) (e := Equiv.refl _) (i := i) (j := j) hne rfl
    (fun k hk => ⟨r k, (hr k).1, (hr k).2, fun t w hw => ?_⟩) hΦ hinj himm
    (fun p hp => hAS.subset (hmem hp)) hwin' (fun x hx u hu => ?_) hT₁j
    hmiss (fun x hx u hu => ?_) fun t u hu ht => ?_
  · exact (hstay k hk t w hw).trans (hTk k hk t w)
  · exact (hline' x hx u hu).1
  · show g (T i ((x / 16 : ℝ), u)) = _
    rw [(hline' x (by linarith) u hu).2]
    exact hg x hx.le _ ⟨by linarith [hu.1], by linarith [hu.2]⟩
  · exact (hgZ _ (.inr ⟨(t, u), ⟨hD t ht, u, hu, rfl⟩, rfl⟩)).trans (hkeep' t (hD t ht) u hu)

end Links5.Cerf
