import Canon.Lemmas.Cluster.Scattering.Mutation.PositiveChamber
import Canon.Models.Published5.ClusterScattering.DiagramConsistency
import Canon.Models.Published5.ClusterScattering.FamilyCrossings
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Paths from the positive to the negative chamber

No hyperplane `n ^⊥` with `n` in `N⁺` meets the interior of the chambers `C⁺` and `C⁻`.  So the path
that runs from `C⁺` to `C⁻` may be moved at its ends without a change of its crossings, and for a
consistent family of wall functions its path-ordered product depends neither on the path nor on its
end points.
-/

open Filter Topology Cluster MeasureTheory
open scoped ContDiff

namespace Published5.Scattering

variable {ι : Type*} [Fintype ι] {ex : Finset ι} {B : Matrix ι ex ℤ} {k : Type*} [CommRing k]

/-- No hyperplane `n ^⊥` meets the interior of the positive chamber. -/
theorem notMem_wallHyperplane_of_pos {n : ex →₀ ℕ} (hn : Finset.univ.gcd n = 1) {x : ι → ℝ}
    (hx : ∀ j ∈ ex, 0 < x j) : x ∉ wallHyperplane n := fun h =>
  (intPairing_wallNormal_pos hx fun h0 => one_ne_zero (hn.symm.trans
    (Finset.gcd_eq_zero_iff.2 fun j _ => DFunLike.congr_fun h0 j))).ne' h

/-- No hyperplane `n ^⊥` meets the interior of the negative chamber. -/
theorem notMem_wallHyperplane_of_neg {n : ex →₀ ℕ} (hn : Finset.univ.gcd n = 1) {x : ι → ℝ}
    (hx : ∀ j ∈ ex, x j < 0) : x ∉ wallHyperplane n := fun h =>
  notMem_wallHyperplane_of_pos hn (x := -x) (fun j hj => neg_pos.2 (hx j hj))
    ((wallSubspace n).neg_mem h)

/-- Two paths that agree where they cross walls have the same crossings. -/
theorem WallFamily.IsCrossingList.congr_path {F : WallFamily B k} {γ γ' : ℝ → ι → ℝ} {N : ℕ}
    {l : List (ℝ × Wall B k)} (hl : F.IsCrossingList γ N l)
    (h : ∀ t : ℝ, 0 < t → t < 1 → γ' t = γ t ∨ ∀ n : ex →₀ ℕ, Finset.univ.gcd n = 1 →
      γ t ∉ wallHyperplane n ∧ γ' t ∉ wallHyperplane n) : F.IsCrossingList γ' N l := by
  refine ⟨hl.1, fun a => (hl.2 a).trans (and_congr_right fun h0 => and_congr_right fun h1 => ?_)⟩
  rcases h a.1 h0 h1 with h | h
  · rw [h]
  · exact iff_of_false (fun ⟨n, hn, _, hx, _⟩ => (h n hn).1 hx)
      fun ⟨n, hn, _, hx, _⟩ => (h n hn).2 hx

/-- **Moving the ends of a path between the chambers.**  Between two points of `C⁺` and of `C⁻`, and
between points that lie further inside the chambers, there are generic paths that agree outside the
interior of the chambers. -/
theorem exists_isGenericPath_chamber (hex : ex.Nonempty) {a b s u : ι → ℝ} (ha : ∀ j ∈ ex, 0 < a j)
    (hb : ∀ j ∈ ex, b j < 0) (hs : ∀ j ∈ ex, a j ≤ s j) (hu : ∀ j ∈ ex, u j ≤ b j)
    (ha' : ∀ n : ι → ℤ, n ≠ 0 → intPairing n a ≠ 0) (hb' : ∀ n : ι → ℤ, n ≠ 0 → intPairing n b ≠ 0)
    (hs' : ∀ n : ι → ℤ, n ≠ 0 → intPairing n s ≠ 0)
    (hu' : ∀ n : ι → ℤ, n ≠ 0 → intPairing n u ≠ 0) :
    ∃ γ γ' : ℝ → ι → ℝ, IsGenericPath (rationalHyperplanes ι) γ ∧
      IsGenericPath (rationalHyperplanes ι) γ' ∧ (γ 0 = a ∧ γ 1 = b) ∧ (γ' 0 = s ∧ γ' 1 = u) ∧
      ∀ t : ℝ, 0 < t → t < 1 → γ' =ᶠ[𝓝 t] γ ∨ (∀ j ∈ ex, 0 < γ t j ∧ 0 < γ' t j) ∨
        ∀ j ∈ ex, γ t j < 0 ∧ γ' t j < 0 := by
  obtain ⟨j₀, hj₀⟩ := hex
  set L : ℝ → ι → ℝ := fun t => a + t • (b - a) with hL
  have hL1 : L 1 = b := by simp [hL]
  have hLd : ∀ t, HasDerivAt L (b - a) t := fun t =>
    (((hasDerivAt_id t).smul_const (b - a)).const_add a).congr_deriv (one_smul _ _)
  have hcont : Continuous fun p : (ι → ℝ) × ℝ => push L p.1 p.2 := by
    unfold push
    fun_prop
  -- the ends of the straight path stay in the chambers after a small push
  have hU : ∀ᶠ p : (ι → ℝ) × ℝ in 𝓝 (0, 0), ∀ j ∈ ex, 0 < push L p.1 p.2 j :=
    (eventually_all_finset ex).2 fun j hj =>
      ((continuous_apply j).comp hcont).continuousAt.eventually_const_lt (by
        simpa [push, hL] using ha j hj)
  have hV : ∀ᶠ p : (ι → ℝ) × ℝ in 𝓝 (0, 1), ∀ j ∈ ex, push L p.1 p.2 j < 0 :=
    (eventually_all_finset ex).2 fun j hj =>
      ((continuous_apply j).comp hcont).continuousAt.eventually_lt_const (by
        simpa [push, hL] using hb j hj)
  rw [nhds_prod_eq, eventually_prod_iff] at hU hV
  obtain ⟨p, hp, q, hq, hpq⟩ := hU
  obtain ⟨p', hp', q', hq', hpq'⟩ := hV
  obtain ⟨r, hr, hrq⟩ := Metric.eventually_nhds_iff.1 hq
  obtain ⟨r', hr', hrq'⟩ := Metric.eventually_nhds_iff.1 hq'
  obtain ⟨ε, hε, hεr⟩ := exists_between (lt_min (lt_min hr hr') one_half_pos)
  rw [lt_min_iff, lt_min_iff] at hεr
  -- functions that vanish off the ends
  have hD : ∀ t, HasDerivAt expNegInvGlue (deriv expNegInvGlue t) t := fun t =>
    ((expNegInvGlue.contDiff (n := 1)).differentiable one_ne_zero t).hasDerivAt
  have hD0 : ∀ t, 0 ≤ deriv expNegInvGlue t := fun t => expNegInvGlue.monotone.deriv_nonneg
  have he : 0 < expNegInvGlue ε := expNegInvGlue.pos_of_pos hε
  set v := (expNegInvGlue ε)⁻¹ • (s - a) with hv
  set w := (expNegInvGlue ε)⁻¹ • (u - b) with hw
  have hv0 : ∀ j ∈ ex, 0 ≤ v j := fun j hj =>
    mul_nonneg (inv_nonneg.2 he.le) (sub_nonneg.2 (hs j hj))
  have hw0 : ∀ j ∈ ex, w j ≤ 0 := fun j hj =>
    mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.2 he.le) (sub_nonpos.2 (hu j hj))
  set M : ℝ → ι → ℝ := fun t =>
    L t + expNegInvGlue (ε - t) • v + expNegInvGlue (t - (1 - ε)) • w with hM
  have hMd : ∀ t, HasDerivAt M (b - a + (-deriv expNegInvGlue (ε - t)) • v +
      deriv expNegInvGlue (t - (1 - ε)) • w) t := fun t => by
    have h1 := ((hD (ε - t)).comp_const_sub ε t).smul_const v
    have h2 := ((hD (t - (1 - ε))).comp_sub_const t (1 - ε)).smul_const w
    exact ((hLd t).add h1).add h2
  have hM0 : M 0 = s := by
    simp [hM, hL, hv, he.ne', (by linarith : ε ≤ 1)]
  have hM1 : M 1 = u := by
    simp [hM, hL1, hw, he.ne', expNegInvGlue.zero_of_nonpos (by linarith : ε - 1 ≤ 0)]
  have hLs : ContDiff ℝ ∞ L := contDiff_const.add (contDiff_id.smul contDiff_const)
  have hMs : ContDiff ℝ ∞ M :=
    (hLs.add ((expNegInvGlue.contDiff.comp (contDiff_const.sub contDiff_id)).smul
      contDiff_const)).add ((expNegInvGlue.contDiff.comp (contDiff_id.sub contDiff_const)).smul
        contDiff_const)
  have hab : (b - a) j₀ < 0 := sub_neg.2 ((hb j₀ hj₀).trans (ha j₀ hj₀))
  obtain ⟨δ, hδ, hδL⟩ := exists_ae_isGenericPath_push hLs (fun t _ h => by
    rw [(hLd t).deriv] at h
    exact hab.ne (congrFun h j₀)) (by simpa [hL] using ha') (by simpa [hL1] using hb')
  obtain ⟨δ', hδ', hδM⟩ := exists_ae_isGenericPath_push hMs (fun t _ h => by
    rw [(hMd t).deriv] at h
    have h1 := mul_nonneg (hD0 (ε - t)) (hv0 j₀ hj₀)
    have h2 := mul_nonpos_of_nonneg_of_nonpos (hD0 (t - (1 - ε))) (hw0 j₀ hj₀)
    have h3 : (b - a) j₀ + -deriv expNegInvGlue (ε - t) * v j₀ +
      deriv expNegInvGlue (t - (1 - ε)) * w j₀ = 0 := congrFun h j₀
    linarith) (by rwa [hM0]) (by rwa [hM1])
  obtain ⟨c, ⟨hcL, hcM⟩, hcp, hcp', hc⟩ := (Measure.dense_of_ae (hδL.and hδM)).inter_nhds_nonempty
    (hp.and (hp'.and (Metric.ball_mem_nhds 0 (lt_min hδ hδ'))))
  rw [dist_zero_right, lt_min_iff] at hc
  have hML : ∀ t, push M c t = push L c t + expNegInvGlue (ε - t) • v +
      expNegInvGlue (t - (1 - ε)) • w := fun t => by
    simp only [push, hM]
    abel
  refine ⟨push L c, push M c, hcL hc.1, hcM hc.2, ⟨by simp [push_zero, hL], by rw [push_one, hL1]⟩,
    ⟨by rw [push_zero, hM0], by rw [push_one, hM1]⟩, fun t ht0 ht1 => ?_⟩
  rcases le_or_gt t ε with h | h
  · refine Or.inr (Or.inl fun j hj => ?_)
    have h1 : 0 < push L c t j := hpq hcp (hrq (y := t) (by
      rw [Real.dist_eq, sub_zero, abs_of_pos ht0]
      linarith)) j hj
    refine ⟨h1, ?_⟩
    rw [hML, expNegInvGlue.zero_of_nonpos (by linarith : t - (1 - ε) ≤ 0), zero_smul, add_zero]
    exact add_pos_of_pos_of_nonneg h1 (mul_nonneg (expNegInvGlue.nonneg _) (hv0 j hj))
  rcases le_or_gt (1 - ε) t with h' | h'
  · refine Or.inr (Or.inr fun j hj => ?_)
    have h1 : push L c t j < 0 := hpq' hcp' (hrq' (y := t) (by
      rw [Real.dist_eq, abs_sub_comm, abs_of_pos (sub_pos.2 ht1)]
      linarith)) j hj
    refine ⟨h1, ?_⟩
    rw [hML, expNegInvGlue.zero_of_nonpos (by linarith : ε - t ≤ 0), zero_smul, add_zero]
    exact add_neg_of_neg_of_nonpos h1
      (mul_nonpos_of_nonneg_of_nonpos (expNegInvGlue.nonneg _) (hw0 j hj))
  · refine Or.inl ?_
    filter_upwards [Ioo_mem_nhds h h'] with x hx
    rw [hML, expNegInvGlue.zero_of_nonpos (by linarith [hx.1] : ε - x ≤ 0),
      expNegInvGlue.zero_of_nonpos (by linarith [hx.2] : x - (1 - ε) ≤ 0), zero_smul, zero_smul,
      add_zero, add_zero]

/-- Two paths that agree outside the interior of the chambers have the same crossings and the same
path-ordered product. -/
theorem WallFamily.IsCrossingList.of_chambers [DecidableEq ι] {F : WallFamily B k}
    {γ γ' : ℝ → ι → ℝ} {N : ℕ} {l : List (ℝ × Wall B k)} (hl : F.IsCrossingList γ N l)
    (h : ∀ t : ℝ, 0 < t → t < 1 → γ' =ᶠ[𝓝 t] γ ∨ (∀ j ∈ ex, 0 < γ t j ∧ 0 < γ' t j) ∨
      ∀ j ∈ ex, γ t j < 0 ∧ γ' t j < 0) (q : kˣ) :
    F.IsCrossingList γ' N l ∧ pathOrderedProduct q γ' l = pathOrderedProduct q γ l := by
  have key : ∀ t : ℝ, 0 < t → t < 1 → γ' =ᶠ[𝓝 t] γ ∨ ∀ n : ex →₀ ℕ, Finset.univ.gcd n = 1 →
      γ t ∉ wallHyperplane n ∧ γ' t ∉ wallHyperplane n := fun t h0 h1 =>
    (h t h0 h1).imp_right fun h n hn => h.elim
      (fun h => ⟨notMem_wallHyperplane_of_pos hn fun j hj => (h j hj).1,
        notMem_wallHyperplane_of_pos hn fun j hj => (h j hj).2⟩)
      fun h => ⟨notMem_wallHyperplane_of_neg hn fun j hj => (h j hj).1,
        notMem_wallHyperplane_of_neg hn fun j hj => (h j hj).2⟩
  refine ⟨hl.congr_path fun t h0 h1 => (key t h0 h1).imp_left EventuallyEq.eq_of_nhds, ?_⟩
  have hmap := pathOrderedProduct_map q (γ := γ) (γ' := γ') (τ := id) l fun a ha => by
    obtain ⟨h0, h1, n, hn, -, hx, -⟩ := (hl.2 a).1 ha
    rw [id, ((key a.1 h0 h1).resolve_right fun h => (h n hn).1 hx).deriv_eq]
  simpa using hmap

/-- Above two points with positive coordinates at the exchangeable indices there is a point on no
rational hyperplane. -/
theorem exists_ge_of_pos {x y : ι → ℝ} (hx : ∀ j ∈ ex, 0 < x j) (hy : ∀ j ∈ ex, 0 < y j) :
    ∃ s : ι → ℝ, (∀ n : ι → ℤ, n ≠ 0 → intPairing n s ≠ 0) ∧ ∀ j ∈ ex, x j ≤ s j ∧ y j ≤ s j := by
  have h : ∀ᶠ c : ι → ℝ in 𝓝 0, ∀ j ∈ ex, 0 < x j + c j ∧ 0 < y j + c j :=
    (eventually_all_finset ex).2 fun j hj =>
      ((continuous_const.add (continuous_apply j)).continuousAt.eventually_const_lt
        (by simpa using hx j hj)).and
      ((continuous_const.add (continuous_apply j)).continuousAt.eventually_const_lt
        (by simpa using hy j hj))
  obtain ⟨c, hc, hc'⟩ :=
    (Measure.dense_of_ae (ae_intPairing_add_ne_zero (x + y))).inter_nhds_nonempty h
  refine ⟨x + y + c, hc, fun j hj => ⟨?_, ?_⟩⟩ <;> simp only [Pi.add_apply] <;>
    linarith [(hc' j hj).1, (hc' j hj).2]

/-- **The path-ordered product from `C⁺` to `C⁻`.**  For a consistent family it depends neither on
the path nor on its end points in the chambers. -/
theorem WallFamily.IsQuantumConsistent.coeff_eq_of_chambers [DecidableEq ι] {F : WallFamily B k}
    {q : kˣ} (hF : F.IsQuantumConsistent q) {γ γ' : ℝ → ι → ℝ}
    (hγ : IsGenericPath (rationalHyperplanes ι) γ)
    (hγ' : IsGenericPath (rationalHyperplanes ι) γ') (h0 : γ 0 ∈ positiveChamber ex)
    (h0' : γ' 0 ∈ positiveChamber ex) (h1 : -γ 1 ∈ positiveChamber ex)
    (h1' : -γ' 1 ∈ positiveChamber ex) {ν : ex →₀ ℕ} {l l' : List (ℝ × Wall B k)}
    (hl : F.IsCrossingList γ ν.degree l) (hl' : F.IsCrossingList γ' ν.degree l') (m : ι → ℤ) :
    MvPowerSeries.coeff ν (pathOrderedProduct q γ l m) =
      MvPowerSeries.coeff ν (pathOrderedProduct q γ' l' m) := by
  have hne : ∀ {x : ι → ℝ}, (∀ n : ι → ℤ, n ≠ 0 → intPairing n x ≠ 0) → ∀ j, x j ≠ 0 := by
    intro x hx j
    simpa [intPairing, dotProduct, Pi.single_apply] using hx (Pi.single j 1) (by simp)
  obtain ⟨-, -, hg0, hg1, -⟩ := isGenericPath_rationalHyperplanes_iff.1 hγ
  obtain ⟨-, -, hg0', hg1', -⟩ := isGenericPath_rationalHyperplanes_iff.1 hγ'
  rcases ex.eq_empty_or_nonempty with rfl | hex
  · have hnil : ∀ {γ : ℝ → ι → ℝ} {l : List (ℝ × Wall B k)}, F.IsCrossingList γ ν.degree l →
        l = [] := fun hl => List.eq_nil_iff_forall_not_mem.2 fun a ha => by
      obtain ⟨-, -, n, hn, -⟩ := (hl.2 a).1 ha
      simp [Finset.univ_eq_empty] at hn
    rw [hnil hl, hnil hl']
    rfl
  have hneg : ∀ {x : ι → ℝ}, (∀ n : ι → ℤ, n ≠ 0 → intPairing n x ≠ 0) →
      ∀ n : ι → ℤ, n ≠ 0 → intPairing n (-x) ≠ 0 := fun hx n hn h => hx n hn
    (neg_eq_zero.1 ((dotProduct_neg _ _).symm.trans h))
  have hpos : ∀ {x : ι → ℝ}, (∀ n : ι → ℤ, n ≠ 0 → intPairing n x ≠ 0) → x ∈ positiveChamber ex →
      ∀ j ∈ ex, 0 < x j := fun hx h j hj => (h j hj).lt_of_ne' (hne hx j)
  obtain ⟨s, hs, hs'⟩ := exists_ge_of_pos (hpos hg0 h0) (hpos hg0' h0')
  obtain ⟨u, hu, hu'⟩ := exists_ge_of_pos (hpos (hneg hg1) h1) (hpos (hneg hg1') h1')
  obtain ⟨γ₁, γ₂, h₁, h₂, ⟨e₁, e₁'⟩, ⟨e₂, e₂'⟩, h₁₂⟩ := exists_isGenericPath_chamber hex
    (hpos hg0 h0) (fun j hj => neg_pos.1 (hpos (hneg hg1) h1 j hj)) (fun j hj => (hs' j hj).1)
    (fun j hj => neg_le.1 (hu' j hj).1) hg0 hg1 hs (hneg hu)
  obtain ⟨γ₃, γ₄, h₃, h₄, ⟨e₃, e₃'⟩, ⟨e₄, e₄'⟩, h₃₄⟩ := exists_isGenericPath_chamber hex
    (hpos hg0' h0') (fun j hj => neg_pos.1 (hpos (hneg hg1') h1' j hj)) (fun j hj => (hs' j hj).2)
    (fun j hj => neg_le.1 (hu' j hj).2) hg0' hg1' hs (hneg hu)
  obtain ⟨l₁, hl₁⟩ := h₁.exists_isCrossingList F ν.degree
  obtain ⟨l₃, hl₃⟩ := h₃.exists_isCrossingList F ν.degree
  obtain ⟨hl₂, hp⟩ := hl₁.of_chambers h₁₂ q
  obtain ⟨hl₄, hp'⟩ := hl₃.of_chambers h₃₄ q
  rw [hF γ γ₁ hγ h₁ e₁.symm e₁'.symm ν l l₁ hl hl₁ m, ← hp,
    hF γ₂ γ₄ h₂ h₄ (e₂.trans e₄.symm) (e₂'.trans e₄'.symm) ν l₁ l₃ hl₂ hl₄ m, hp',
    hF γ₃ γ' h₃ hγ' e₃ e₃' ν l₃ l' hl₃ hl' m]

end Published5.Scattering
