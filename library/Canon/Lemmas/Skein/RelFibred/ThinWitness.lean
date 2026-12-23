/-
Back from the thin germ: the visible parameters of a rectangle are germs of its thin loop.
-/
import Canon.Lemmas.Skein.RelFibred.ThinClean
import Canon.Lemmas.Skein.RelFibred.CollarShadow
import Canon.Lemmas.Skein.FiniteGeneration.EdgeStrip

/-!
# Back from the thin germ

The thin germ of a parametrised relative link (`Skein.RelFibred.thinGerm`) replaces every
rectangle `a j` by a closed loop inside it: on the first half of its period the loop is the
straight strip `(s, t) ↦ a j (stadiumLam δ s, w t / (1 + t²))` along the centre line of the
rectangle, between the depths `δ / 2` from its two ends.  This file goes back from such a closed
system to the rectangles.  It is written for any closed system `g` whose last `m` germs are, on
the first half of the period, the straight strips of rectangles `a j`: the thin germ itself, its
images under diffeomorphisms, and the hybrids of a family, in which the time depends on the
parameter along the centre line.

## Main results

* `Skein.RelFibred.isGermOf_of_stadium`: at a parameter of depth between `δ / 2` and `1 - δ / 2`
  a rectangle is the closed system run through with other parameters.
* `Skein.RelFibred.germsOver_compl_zone_of_stadium`: off the zone of the collars the germs of the
  closed curves and the rectangles are germs of the closed system.
* `Skein.RelFibred.isRelBandGerm_of_isBandGerm_of_stadium`: if the closed system is a band germ
  and no point of it lies over the zone except the collar points, then the closed curves and the
  rectangles form a relative band germ.
-/

open scoped Manifold ContDiff Topology
open Set

noncomputable section

namespace Real

/-- The transverse coordinate `t ↦ w t / (1 + t²)` of the straight strip of the stadium is
smooth. -/
theorem contDiff_mul_div_one_add_sq (w : ℝ) : ContDiff ℝ ∞ fun t : ℝ => w * t / (1 + t ^ 2) :=
  (contDiff_const.mul contDiff_id).div (contDiff_const.add (contDiff_id.pow 2))
    fun t => by positivity

/-- The transverse coordinate `t ↦ w t / (1 + t²)` of the straight strip of the stadium has the
derivative `w` at `0`. -/
theorem hasDerivAt_mul_div_one_add_sq (w : ℝ) :
    HasDerivAt (fun t : ℝ => w * t / (1 + t ^ 2)) w 0 := by
  have h1 : HasDerivAt (fun t : ℝ => w * t) w 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).const_mul w
  have h2 : HasDerivAt (fun t : ℝ => 1 + t ^ 2) 0 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).pow 2).const_add 1
  have h3 : HasDerivAt (fun t : ℝ => w * t / (1 + t ^ 2))
      ((w * (1 + 0 ^ 2) - w * 0 * 0) / (1 + 0 ^ 2) ^ 2) 0 := h1.div h2 (by norm_num)
  simpa using h3

/-- Every depth between `δ / 2` and `1 - δ / 2` is the depth of a point of the centre line of
the stadium on the first half of its period. -/
theorem exists_mem_Icc_stadiumLam_eq (δ : ℝ) {σ : ℝ} (hσ : σ ∈ Icc (δ / 2) (1 - δ / 2)) :
    ∃ s ∈ Icc (0 : ℝ) (1 / 2), stadiumLam δ s = σ := by
  have hc : ContinuousOn (stadiumLam δ) (Icc 0 (1 / 2)) :=
    (contDiff_stadiumLam δ).continuous.continuousOn
  have h := intermediate_value_Icc (by norm_num : (0 : ℝ) ≤ 1 / 2) hc
  rw [stadiumLam_zero, stadiumLam_half] at h
  exact h hσ

/-- Every depth strictly between `δ / 2` and `1 - δ / 2` is the depth of a point of the centre
line of the stadium in the interior of the first half of its period. -/
theorem exists_mem_Ioo_stadiumLam_eq (δ : ℝ) {σ : ℝ} (hσ : σ ∈ Ioo (δ / 2) (1 - δ / 2)) :
    ∃ s ∈ Ioo (0 : ℝ) (1 / 2), stadiumLam δ s = σ := by
  obtain ⟨s, hs, hsσ⟩ := exists_mem_Icc_stadiumLam_eq δ (Ioo_subset_Icc_self hσ)
  refine ⟨s, ⟨lt_of_le_of_ne hs.1 ?_, lt_of_le_of_ne hs.2 ?_⟩, hsσ⟩
  · rintro rfl
    rw [stadiumLam_zero] at hsσ
    exact hσ.1.ne hsσ
  · rintro rfl
    rw [stadiumLam_half] at hsσ
    exact hσ.2.ne hsσ.symm

end Real

namespace Skein.RelFibred

open Skein.Fibred

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {W : Type*} [TopologicalSpace W] [ChartedSpace H W]
  [IsManifold I ∞ W] {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]
  [IsManifold (𝓡∂ 2) ∞ F] {p : W → F} {s : F → W} {k : ℕ} {ξ : Fin k → ℝ → W}
  {χ : Fin k → OpenPartialHomeomorph F (EuclideanHalfSpace 2)} {n m : ℕ} {δ δ₀ ζ w : ℝ}
  {g : Fin (n + m) → ℝ × ℝ → W} {a : Fin m → ℝ × ℝ → W}

/-! ### The visible parameters -/

omit [TopologicalSpace W] in
/-- **The visible parameters of a rectangle are germs of the closed system.**  Let the closed
germ `g (natAdd n j)` be, on the first half of its period, the straight strip
`(s, t) ↦ a j (stadiumLam δ s, w t / (1 + t²))` of the rectangle `a j`.  Then at the parameter
`stadiumLam δ s₀`, `0 < s₀ < 1/2`, of its centre line the rectangle is the closed germ run
through with the local inverses of the two changes of parameters. -/
theorem isGermOf_of_stadium (hδ : 0 < δ) (hδ' : δ < 1 / 2) (hw : 0 < w)
    (hvis : ∀ j, ∀ σ ∈ Icc (0 : ℝ) (1 / 2), ∀ t,
      g (Fin.natAdd n j) (σ, t) = a j (Real.stadiumLam δ σ, w * t / (1 + t ^ 2)))
    (j : Fin m) {s₀ : ℝ} (hs₀ : s₀ ∈ Ioo (0 : ℝ) (1 / 2)) :
    IsGermOf (relGerm (fun i => g (Fin.castAdd m i)) a) (relPer n m) (Fin.natAdd n j)
      (Real.stadiumLam δ s₀) g (Fin.natAdd n j) s₀ := by
  have hd : deriv (Real.stadiumLam δ) s₀ ≠ 0 :=
    (Real.deriv_stadiumLam_pos hδ hδ' (Ioo_subset_Icc_self hs₀)).ne'
  obtain ⟨θ, hθ, hθ0, hθd, hθev, -⟩ := exists_contDiff_localInverse (f := Real.stadiumLam δ)
    isOpen_Ioo (Real.contDiff_stadiumLam δ).contDiffOn hs₀ hd
  have hκd : deriv (fun t : ℝ => w * t / (1 + t ^ 2)) 0 = w :=
    (Real.hasDerivAt_mul_div_one_add_sq w).deriv
  obtain ⟨φ, hφ, hφ0, hφd, hφev, -⟩ := exists_contDiff_localInverse
    (f := fun t : ℝ => w * t / (1 + t ^ 2)) isOpen_univ
    (Real.contDiff_mul_div_one_add_sq w).contDiffOn (mem_univ 0) (by rw [hκd]; exact hw.ne')
  simp only [mul_zero, zero_div] at hφ0 hφd hφev
  refine ⟨θ, φ, hθ.contDiffAt, ?_, hθ0, hφ.contDiffAt, ?_, hφ0, ?_⟩
  · rw [hθd]
    exact inv_ne_zero hd
  · rw [hφd, hκd]
    exact inv_ne_zero hw.ne'
  · refine Filter.Eventually.filter_mono nhdsWithin_le_nhds ?_
    filter_upwards [hθev] with σ hσ
    filter_upwards [hφev] with t ht
    rw [relGerm_natAdd, hvis j (θ σ) (Ioo_subset_Icc_self hσ.1) (φ t), hσ.2.1, ht.2.1]

omit [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace 2) F] [IsManifold (𝓡∂ 2) ∞ F] in
/-- **Off the zone of the collars the germs of the rectangles are germs of the closed system.**
Let the last `m` germs of the closed system `g` be, on the first half of their period, the
straight strips of the rectangles `a j`, collared of size `δ₀`, and let `δ / 2 ≤ ζ ≤ δ₀`.  Then
every parameter of the system of the first `n` closed germs and the rectangles whose point does
not lie over the zone of size `ζ` is, as a germ, a parameter of `g`. -/
theorem germsOver_compl_zone_of_stadium (hps : ∀ y, p (s y) = y) (hδ : 0 < δ)
    (hδ' : δ < 1 / 2) (hw : 0 < w) (hcol : IsCollared s χ δ₀ a) (hδζ : δ / 2 ≤ ζ)
    (hζ : ζ ≤ δ₀)
    (hvis : ∀ j, ∀ σ ∈ Icc (0 : ℝ) (1 / 2), ∀ t,
      g (Fin.natAdd n j) (σ, t) = a j (Real.stadiumLam δ σ, w * t / (1 + t ^ 2))) :
    GermsOver p (zone χ ζ)ᶜ (relGerm (fun i => g (Fin.castAdd m i)) a) (relPer n m) g
      fun _ => true := by
  intro x σ hσ hx
  induction x using Fin.addCases with
  | left i =>
    refine ⟨Fin.castAdd m i, σ, by rw [window_eq_univ rfl]; exact mem_univ σ, id, id,
      contDiffAt_id, by simp, rfl, contDiffAt_id, by simp, rfl, ?_⟩
    exact Filter.Eventually.of_forall fun s => Filter.Eventually.of_forall fun t => by
      rw [relGerm_castAdd]
      rfl
  | right j =>
    rw [window_eq_Icc (relPer_natAdd j)] at hσ
    rw [relGerm_natAdd] at hx
    obtain ⟨i, i', hc⟩ := hcol.2.2 j
    have h0 : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
    have hσv : σ ∈ Ioo (δ / 2) (1 - δ / 2) := by
      by_contra hcon
      apply hx
      rw [zone]
      rcases not_and_or.1 hcon with h | h
      · have hσ' : σ ≤ δ / 2 := not_lt.1 h
        rw [(hc σ ⟨hσ.1, by linarith⟩ 0 h0).1, proj_collarBand hps]
        refine mem_iUnion.2 ⟨i, _, ⟨?_, ?_⟩, rfl⟩
        · change max σ 0 ≤ ζ
          rw [max_eq_left hσ.1]
          linarith
        · change |(-0 : ℝ)| ≤ 1
          norm_num
      · have hσ' : 1 - δ / 2 ≤ σ := not_lt.1 h
        have e1 := (hc (1 - σ) ⟨by linarith [hσ.2], by linarith⟩ 0 h0).2
        rw [sub_sub_cancel] at e1
        rw [e1, proj_collarBand hps]
        refine mem_iUnion.2 ⟨i', _, ⟨?_, ?_⟩, rfl⟩
        · change max (1 - σ) 0 ≤ ζ
          rw [max_eq_left (by linarith [hσ.2])]
          linarith
        · change |(0 : ℝ)| ≤ 1
          norm_num
    obtain ⟨s₀, hs₀, rfl⟩ := Real.exists_mem_Ioo_stadiumLam_eq δ hσv
    exact ⟨Fin.natAdd n j, s₀, by rw [window_eq_univ rfl]; exact mem_univ s₀,
      isGermOf_of_stadium hδ hδ' hw hvis j hs₀⟩

/-! ### The relative band germ of a closed band germ -/

omit [IsManifold I ∞ W] [IsManifold (𝓡∂ 2) ∞ F] in
/-- **Back from a closed band germ to a relative band germ.**  Let `g` be a closed band germ
whose last `m` germs are, on the first half of their period, the straight strips
`(s, t) ↦ a j (stadiumLam δ s, w t / (1 + t²))` of rectangles `a j` which are smooth, collared of
size `δ` at standard ends, with pairwise different end points, every chart carrying an end.  If
the only points of the centre lines of `g` over the zone of size `δ` are points of these strips
at depth at most `δ` from an end, then the first `n` germs of `g` and the rectangles form a
relative band germ. -/
theorem isRelBandGerm_of_isBandGerm_of_stadium (hps : IsSectioned I (𝓡∂ 2) p s)
    (hst : IsStandardEnds s ξ χ) (hw : 0 < w) (hg : IsBandGerm I g)
    (ha : ∀ j, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I ∞ (a j) (Icc 0 1 ×ˢ Icc (-1) 1))
    (hcol : IsCollared s χ δ a)
    (hsurj : ∀ i, ∃ j, a j (0, 0) = collarBand s (χ i) (0, 0) ∨
      a j (1, 0) = collarBand s (χ i) (0, 0))
    (hends : ∀ j j', ∀ ε ∈ ({0, 1} : Set ℝ), ∀ ε' ∈ ({0, 1} : Set ℝ),
      a j (ε, 0) = a j' (ε', 0) → j = j' ∧ ε = ε')
    (hvis : ∀ j, ∀ σ ∈ Icc (0 : ℝ) (1 / 2), ∀ t,
      g (Fin.natAdd n j) (σ, t) = a j (Real.stadiumLam δ σ, w * t / (1 + t ^ 2)))
    (hzone : ∀ x σ, p (g x (σ, 0)) ∈ zone χ δ → ∃ j, x = Fin.natAdd n j ∧
      ((Real.stadium δ w (σ, 0)).1 ≤ δ ∨ 1 - δ ≤ (Real.stadium δ w (σ, 0)).1)) :
    IsRelBandGerm I s χ δ (fun i => g (Fin.castAdd m i)) a := by
  have hδ : 0 < δ := hcol.1
  have hδ' : δ < 1 / 2 := hcol.2.1
  have h0 : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have h0' : |(0 : ℝ)| ≤ 1 := by simp
  have hps' := hps.proj_section
  have hne : ∀ (i : Fin n) (j : Fin m), Fin.castAdd m i ≠ Fin.natAdd n j := by
    intro i j h
    have := congrArg Fin.val h
    simp only [Fin.val_castAdd, Fin.val_natAdd] at this
    omega
  -- the visible part of a rectangle is a part of the closed germ
  have hvis0 : ∀ j, ∀ s₀ ∈ Icc (0 : ℝ) (1 / 2),
      a j (Real.stadiumLam δ s₀, 0) = g (Fin.natAdd n j) (s₀, 0) := by
    intro j s₀ hs₀
    have h := hvis j s₀ hs₀ 0
    simp only [mul_zero, zero_div] at h
    exact h.symm
  -- the points of the collars
  have hC : ∀ j, ∀ σ ∈ Icc (0 : ℝ) 1, σ ≤ δ ∨ 1 - δ ≤ σ →
      ∃ i, ∃ τ ∈ Icc (0 : ℝ) δ, ∃ ε ∈ ({0, 1} : Set ℝ),
        a j (σ, 0) = collarBand s (χ i) (τ, 0) ∧ a j (ε, 0) = collarBand s (χ i) (0, 0) ∧
          σ = τ + ε * (1 - 2 * τ) := by
    intro j σ hσ hσc
    obtain ⟨i, i', hc⟩ := hcol.2.2 j
    rcases hσc with h | h
    · refine ⟨i, σ, ⟨hσ.1, h⟩, 0, by simp, ?_, ?_, by ring⟩
      · simpa using (hc σ ⟨hσ.1, h⟩ 0 h0).1
      · simpa using (hc 0 ⟨le_rfl, hδ.le⟩ 0 h0).1
    · refine ⟨i', 1 - σ, ⟨by linarith [hσ.2], by linarith⟩, 1, by simp, ?_, ?_, by ring⟩
      · have e1 := (hc (1 - σ) ⟨by linarith [hσ.2], by linarith⟩ 0 h0).2
        rwa [sub_sub_cancel] at e1
      · simpa using (hc 0 ⟨le_rfl, hδ.le⟩ 0 h0).2
  -- collar points lie over the zone
  have hCz : ∀ i, ∀ τ ∈ Icc (0 : ℝ) δ, p (collarBand s (χ i) (τ, 0)) ∈ zone χ δ := by
    intro i τ hτ
    rw [proj_collarBand hps', zone]
    refine mem_iUnion.2 ⟨i, _, ⟨?_, h0'⟩, rfl⟩
    change max τ 0 ≤ δ
    rw [max_eq_left hτ.1]
    exact hτ.2
  -- two collar points which coincide have the same chart and the same depth
  have hCeq : ∀ i i', ∀ τ ∈ Icc (0 : ℝ) δ, ∀ τ' ∈ Icc (0 : ℝ) δ,
      collarBand s (χ i) (τ, 0) = collarBand s (χ i') (τ', 0) → i = i' ∧ τ = τ' := by
    intro i i' τ hτ τ' hτ' h
    have h1 := congrArg p h
    rw [proj_collarBand hps', proj_collarBand hps'] at h1
    obtain ⟨h2, h3, -⟩ := hst.eq_of_symm_halfPoint_eq (x := τ) (y := 0) (x' := τ') (y' := 0)
      ⟨hτ.1, by linarith [hτ.2]⟩ (by norm_num) ⟨hτ'.1, by linarith [hτ'.2]⟩ (by norm_num) h1
    exact ⟨h2, h3⟩
  -- a visible parameter over the zone is a parameter of a collar
  have hV : ∀ j, ∀ σ ∈ Icc (δ / 2) (1 - δ / 2), p (a j (σ, 0)) ∈ zone χ δ →
      σ ≤ δ ∨ 1 - δ ≤ σ := by
    intro j σ hσ hz
    obtain ⟨s₀, hs₀, rfl⟩ := Real.exists_mem_Icc_stadiumLam_eq δ hσ
    rw [hvis0 j s₀ hs₀] at hz
    obtain ⟨-, -, h⟩ := hzone _ _ hz
    rwa [Real.stadium_apply_zero] at h
  have hmid : ∀ σ : ℝ, ¬ (σ ≤ δ ∨ 1 - δ ≤ σ) → σ ∈ Icc (δ / 2) (1 - δ / 2) := by
    intro σ h
    rw [not_or, not_le, not_le] at h
    exact ⟨by linarith [h.1], by linarith [h.2]⟩
  refine ⟨?_, ha, ?_, ?_, ?_, ?_, hcol, hsurj⟩
  · -- the closed components
    exact ⟨fun i => hg.1 _, fun i σ t => hg.2.1 _ σ t, fun i σ => hg.2.2.1 _ σ,
      fun i i' σ σ' h => by
        obtain ⟨hii, hk⟩ := hg.2.2.2.1 _ _ σ σ' h
        exact ⟨Fin.castAdd_injective n m hii, hk⟩,
      fun i σ => hg.2.2.2.2 _ σ⟩
  · -- the rectangles are immersed along their centre lines
    intro j σ hσ
    have hR : ((σ, 0) : ℝ × ℝ) ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1 := ⟨hσ, h0⟩
    have huR : UniqueMDiffWithinAt 𝓘(ℝ, ℝ × ℝ) (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) (σ, 0) :=
      (((uniqueDiffOn_Icc zero_lt_one).prod (uniqueDiffOn_Icc (by norm_num))) _
        hR).uniqueMDiffWithinAt
    obtain ⟨i, i', hc⟩ := hcol.2.2 j
    by_cases h1 : σ < δ
    · -- the collar at the end `0`
      have hU : {r : ℝ × ℝ | r.1 < δ} ∈ 𝓝 ((σ, 0) : ℝ × ℝ) :=
        (isOpen_lt continuous_fst continuous_const).mem_nhds h1
      rw [← mfderivWithin_inter hU]
      have hform : ∀ r ∈ (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) ∩ {r : ℝ × ℝ | r.1 < δ},
          a j r = collarBand s (χ i) (r.1, -r.2) := fun r hr =>
        (hc r.1 ⟨hr.1.1.1, (show r.1 < δ from hr.2).le⟩ r.2 hr.1.2).1
      have hx : p (a j (σ, 0)) ∈ (χ i).source := by
        rw [hform _ ⟨hR, h1⟩, proj_collarBand hps']
        exact hst.symm_halfPoint_mem_source i hσ.2 (by simp)
      refine injective_mfderivWithin_of_leftInvOn
        (g := fun x => ((collarCoord p (χ i) x).1, -(collarCoord p (χ i) x).2)) ⟨hR, h1⟩
        (((ha j).mono inter_subset_left _ ⟨hR, h1⟩).mdifferentiableWithinAt (by simp)) ?_
        (fun r hr => ?_) (huR.inter hU)
      · have hL : ContDiff ℝ ∞ fun q : ℝ × ℝ => (q.1, -q.2) :=
          contDiff_fst.prodMk contDiff_snd.neg
        exact (hL.contMDiff.contMDiffAt.comp _
          (contMDiffAt_collarCoord hps.contMDiff_proj (hst.isSmoothChart i) hx)).mdifferentiableAt
          (by simp)
      · show ((collarCoord p (χ i) (a j r)).1, -(collarCoord p (χ i) (a j r)).2) = r
        have hm : halfPoint r.1 (-r.2) ∈ (χ i).target :=
          hst.halfPoint_mem_target i hr.1.1.2 (by rw [abs_neg]; exact abs_le.2 hr.1.2)
        rw [hform r hr, collarCoord_collarBand (q := (r.1, -r.2)) hps' hr.1.1.1 hm]
        exact Prod.ext rfl (neg_neg r.2)
    by_cases h2 : 1 - δ < σ
    · -- the collar at the end `1`
      have hU : {r : ℝ × ℝ | 1 - δ < r.1} ∈ 𝓝 ((σ, 0) : ℝ × ℝ) :=
        (isOpen_lt continuous_const continuous_fst).mem_nhds h2
      rw [← mfderivWithin_inter hU]
      have hform : ∀ r ∈ (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) ∩ {r : ℝ × ℝ | 1 - δ < r.1},
          a j r = collarBand s (χ i') (1 - r.1, r.2) := fun r hr => by
        have e1 := (hc (1 - r.1) ⟨by linarith [hr.1.1.2],
          by linarith [(show 1 - δ < r.1 from hr.2)]⟩ r.2 hr.1.2).2
        rwa [sub_sub_cancel] at e1
      have hx : p (a j (σ, 0)) ∈ (χ i').source := by
        rw [hform _ ⟨hR, h2⟩, proj_collarBand hps']
        exact hst.symm_halfPoint_mem_source i' (by linarith [hσ.1]) (by simp)
      refine injective_mfderivWithin_of_leftInvOn
        (g := fun x => (1 - (collarCoord p (χ i') x).1, (collarCoord p (χ i') x).2)) ⟨hR, h2⟩
        (((ha j).mono inter_subset_left _ ⟨hR, h2⟩).mdifferentiableWithinAt (by simp)) ?_
        (fun r hr => ?_) (huR.inter hU)
      · have hL : ContDiff ℝ ∞ fun q : ℝ × ℝ => (1 - q.1, q.2) :=
          (contDiff_const.sub contDiff_fst).prodMk contDiff_snd
        exact (hL.contMDiff.contMDiffAt.comp _
          (contMDiffAt_collarCoord hps.contMDiff_proj (hst.isSmoothChart i') hx)).mdifferentiableAt
          (by simp)
      · show (1 - (collarCoord p (χ i') (a j r)).1, (collarCoord p (χ i') (a j r)).2) = r
        have hm : halfPoint (1 - r.1) r.2 ∈ (χ i').target :=
          hst.halfPoint_mem_target i' (by linarith [hr.1.1.1]) (abs_le.2 hr.1.2)
        have hnn : (0 : ℝ) ≤ 1 - r.1 := by linarith [hr.1.1.2]
        rw [hform r hr, collarCoord_collarBand (q := (1 - r.1, r.2)) hps' hnn hm]
        exact Prod.ext (sub_sub_cancel 1 r.1) rfl
    -- the visible part
    have hσv : σ ∈ Ioo (δ / 2) (1 - δ / 2) :=
      ⟨by linarith [not_lt.1 h1], by linarith [not_lt.1 h2]⟩
    obtain ⟨s₀, hs₀, rfl⟩ := Real.exists_mem_Ioo_stadiumLam_eq δ hσv
    have hint : Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1 ∈ 𝓝 ((Real.stadiumLam δ s₀, 0) : ℝ × ℝ) :=
      prod_mem_nhds (Icc_mem_nhds (by linarith [hσv.1]) (by linarith [hσv.2]))
        (Icc_mem_nhds (by norm_num) (by norm_num))
    rw [mfderivWithin_of_mem_nhds hint]
    set S : ℝ × ℝ → ℝ × ℝ := fun q => (Real.stadiumLam δ q.1, w * q.2 / (1 + q.2 ^ 2)) with hS
    have hS0 : S (s₀, 0) = (Real.stadiumLam δ s₀, 0) := by simp [hS]
    have hlam : 0 < deriv (Real.stadiumLam δ) s₀ :=
      Real.deriv_stadiumLam_pos hδ hδ' (Ioo_subset_Icc_self hs₀)
    set L : ℝ × ℝ →L[ℝ] ℝ × ℝ :=
      (deriv (Real.stadiumLam δ) s₀ • ContinuousLinearMap.fst ℝ ℝ ℝ).prod
        (w • ContinuousLinearMap.snd ℝ ℝ ℝ) with hL
    have hSd : HasFDerivAt S L (s₀, 0) := by
      have e1 : HasFDerivAt (fun q : ℝ × ℝ => Real.stadiumLam δ q.1)
          (deriv (Real.stadiumLam δ) s₀ • ContinuousLinearMap.fst ℝ ℝ ℝ) ((s₀, 0) : ℝ × ℝ) := by
        have hd : HasDerivAt (Real.stadiumLam δ) (deriv (Real.stadiumLam δ) s₀)
            ((s₀, 0) : ℝ × ℝ).1 :=
          ((Real.contDiff_stadiumLam δ).differentiable (by simp) s₀).hasDerivAt
        exact hd.comp_hasFDerivAt ((s₀, 0) : ℝ × ℝ) hasFDerivAt_fst
      have e2 : HasFDerivAt (fun q : ℝ × ℝ => w * q.2 / (1 + q.2 ^ 2))
          (w • ContinuousLinearMap.snd ℝ ℝ ℝ) ((s₀, 0) : ℝ × ℝ) := by
        have hd : HasDerivAt (fun t : ℝ => w * t / (1 + t ^ 2)) w ((s₀, 0) : ℝ × ℝ).2 :=
          Real.hasDerivAt_mul_div_one_add_sq w
        exact hd.comp_hasFDerivAt ((s₀, 0) : ℝ × ℝ) hasFDerivAt_snd
      exact e1.prodMk e2
    have ha' : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) I (a j) (S (s₀, 0)) := by
      rw [hS0]
      exact ((ha j).contMDiffAt hint).mdifferentiableAt (by simp)
    have heq : g (Fin.natAdd n j) =ᶠ[𝓝 ((s₀, 0) : ℝ × ℝ)] a j ∘ S := by
      have hnb : Ioo (0 : ℝ) (1 / 2) ×ˢ (univ : Set ℝ) ∈ 𝓝 ((s₀, 0) : ℝ × ℝ) :=
        prod_mem_nhds (isOpen_Ioo.mem_nhds hs₀) Filter.univ_mem
      filter_upwards [hnb] with q hq
      exact hvis j q.1 (Ioo_subset_Icc_self hq.1) q.2
    have hchain : mfderiv 𝓘(ℝ, ℝ × ℝ) I (g (Fin.natAdd n j)) (s₀, 0) =
        (mfderiv 𝓘(ℝ, ℝ × ℝ) I (a j) (S (s₀, 0))).comp L := by
      rw [heq.mfderiv_eq, mfderiv_comp (s₀, 0) ha' hSd.differentiableAt.mdifferentiableAt,
        mfderiv_eq_fderiv, hSd.fderiv]
      rfl
    have hchain' : ∀ u : ℝ × ℝ, mfderiv 𝓘(ℝ, ℝ × ℝ) I (g (Fin.natAdd n j)) (s₀, 0) u =
        mfderiv 𝓘(ℝ, ℝ × ℝ) I (a j) (S (s₀, 0)) (L u) := fun u => by
      rw [hchain]
      rfl
    have key : ∀ v v' : ℝ × ℝ, mfderiv 𝓘(ℝ, ℝ × ℝ) I (a j) (S (s₀, 0)) v =
        mfderiv 𝓘(ℝ, ℝ × ℝ) I (a j) (S (s₀, 0)) v' → v = v' := by
      intro v v' hvv'
      have hLs : ∀ u : ℝ × ℝ, L (u.1 / deriv (Real.stadiumLam δ) s₀, u.2 / w) = u := by
        intro u
        refine Prod.ext ?_ ?_
        · change deriv (Real.stadiumLam δ) s₀ * (u.1 / deriv (Real.stadiumLam δ) s₀) = u.1
          field_simp
        · change w * (u.2 / w) = u.2
          field_simp
      have e1 := hchain' (v.1 / deriv (Real.stadiumLam δ) s₀, v.2 / w)
      have e2 := hchain' (v'.1 / deriv (Real.stadiumLam δ) s₀, v'.2 / w)
      rw [hLs v] at e1
      rw [hLs v'] at e2
      have e3 := hg.2.2.1 (Fin.natAdd n j) s₀ (e1.trans (hvv'.trans e2.symm))
      rw [← hLs v, ← hLs v', e3]
    rw [hS0] at key
    exact fun v v' h => key v v' h
  · -- the centre lines of the rectangles are embedded and pairwise disjoint
    intro j j' σ hσ σ' hσ' heq
    by_cases hc : σ ≤ δ ∨ 1 - δ ≤ σ
    · have hc' : σ' ≤ δ ∨ 1 - δ ≤ σ' := by
        by_contra hcon
        obtain ⟨i, τ, hτ, -, -, hpt, -, -⟩ := hC j σ hσ hc
        exact hcon (hV j' σ' (hmid σ' hcon) (by rw [← heq, hpt]; exact hCz i τ hτ))
      obtain ⟨i, τ, hτ, ε, hε, hpt, hend, hστ⟩ := hC j σ hσ hc
      obtain ⟨i', τ', hτ', ε', hε', hpt', hend', hστ'⟩ := hC j' σ' hσ' hc'
      obtain ⟨rfl, rfl⟩ := hCeq i i' τ hτ τ' hτ' (by rw [← hpt, ← hpt', heq])
      obtain ⟨rfl, rfl⟩ := hends j j' ε hε ε' hε' (by rw [hend, hend'])
      exact ⟨rfl, by rw [hστ, hστ']⟩
    · have hc' : ¬ (σ' ≤ δ ∨ 1 - δ ≤ σ') := by
        intro hcon
        obtain ⟨i, τ, hτ, -, -, hpt, -, -⟩ := hC j' σ' hσ' hcon
        exact hc (hV j σ (hmid σ hc) (by rw [heq, hpt]; exact hCz i τ hτ))
      obtain ⟨s₀, hs₀, rfl⟩ := Real.exists_mem_Icc_stadiumLam_eq δ (hmid σ hc)
      obtain ⟨s₀', hs₀', rfl⟩ := Real.exists_mem_Icc_stadiumLam_eq δ (hmid σ' hc')
      rw [hvis0 j s₀ hs₀, hvis0 j' s₀' hs₀'] at heq
      obtain ⟨hjj, z, hz⟩ := hg.2.2.2.1 _ _ _ _ heq
      have hz0 : z = 0 := by
        have h1 : (z : ℝ) < 1 := by linarith [hs₀.1, hs₀'.2]
        have h2 : (-1 : ℝ) < z := by linarith [hs₀.2, hs₀'.1]
        have h3 : z < 1 := by exact_mod_cast h1
        have h4 : -1 < z := by exact_mod_cast h2
        omega
      rw [hz0, Int.cast_zero, add_zero] at hz
      exact ⟨Fin.natAdd_injective m n hjj, by rw [hz]⟩
  · -- the centre lines of the rectangles miss the closed curves
    intro i j t σ hσ heq
    by_cases hc : σ ≤ δ ∨ 1 - δ ≤ σ
    · obtain ⟨i', τ, hτ, -, -, hpt, -, -⟩ := hC j σ hσ hc
      obtain ⟨j', hj', -⟩ := hzone (Fin.castAdd m i) t (by rw [heq, hpt]; exact hCz i' τ hτ)
      exact hne i j' hj'
    · obtain ⟨s₀, hs₀, rfl⟩ := Real.exists_mem_Icc_stadiumLam_eq δ (hmid σ hc)
      rw [hvis0 j s₀ hs₀] at heq
      exact hne i j (hg.2.2.2.1 _ _ _ _ heq).1
  · -- interior points
    intro j σ hσ
    obtain ⟨i, i', hc⟩ := hcol.2.2 j
    by_cases h1 : σ ≤ δ
    · have e1 := (hc σ ⟨hσ.1.le, h1⟩ 0 h0).1
      rw [neg_zero] at e1
      rw [e1]
      exact isInteriorPoint_collarBand hps (hst.isSmoothChart i) (q := (σ, 0)) hσ.1
        (hst.halfPoint_mem_target i hσ.2.le h0')
    by_cases h2 : 1 - δ ≤ σ
    · have e1 := (hc (1 - σ) ⟨by linarith [hσ.2], by linarith⟩ 0 h0).2
      rw [sub_sub_cancel] at e1
      rw [e1]
      exact isInteriorPoint_collarBand hps (hst.isSmoothChart i') (q := (1 - σ, 0))
        (by change 0 < 1 - σ; linarith [hσ.2])
        (hst.halfPoint_mem_target i' (by linarith [hσ.1]) h0')
    obtain ⟨s₀, hs₀, rfl⟩ := Real.exists_mem_Icc_stadiumLam_eq δ
      (hmid σ (by rw [not_or]; exact ⟨h1, h2⟩))
    rw [hvis0 j s₀ hs₀]
    exact hg.2.2.2.2 _ s₀

end Skein.RelFibred
