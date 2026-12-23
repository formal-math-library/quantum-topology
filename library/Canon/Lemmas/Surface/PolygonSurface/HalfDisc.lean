/-
Polygons on a half disc.
-/
import Canon.Lemmas.Surface.PolygonSurface.Basic
import Canon.Lemmas.Topology.BallGluing
import Mathlib.Analysis.Complex.ReImTopology

/-!
# A polygon as a half disc

The disc is carried onto a convex body so that its boundary follows a given loop.  In particular
a polygon is a half disc with some consecutive sides on the diameter.

* `Surface.exists_disc_loop`: the maps onto a convex body.
* `Surface.semiLoop`, `Surface.exists_upperHalfDisc_model`: the polygon on the half disc.
-/

open Set Metric
open scoped Real

namespace Surface

/-- Whole rounds of the half period are the squares. -/
theorem rim_two_mul (k : ℕ) (t : ℝ) : rim (2 * k) (2 * t) = rim k t := by
  simp only [rim]
  congr 2
  push_cast
  rw [show 2 * π * (2 * t) = 2 * (2 * π * t) by ring, mul_div_mul_left _ _ (two_ne_zero' ℝ)]

/-- The square of a point of the half rim. -/
theorem rim_two_mul_sq (k : ℕ) (t : ℝ) : rim (2 * k) t ^ 2 = rim k t := by
  rw [pow_two, ← rim_add, ← two_mul, rim_two_mul]

/-- The height of a point of the rim. -/
theorem im_rim (n : ℕ) (t : ℝ) : (rim n t).im = Real.sin (2 * π * t / n) := by
  simp only [rim, Circle.coe_exp, Complex.exp_ofReal_mul_I_im]

/-- Half a round leads to the opposite point. -/
theorem rim_two_mul_add {k : ℕ} (hk : k ≠ 0) (t : ℝ) :
    rim (2 * k) (k + t) = -rim (2 * k) t := by
  have hk' : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hk
  rw [rim_add, rim, show 2 * π * (k : ℝ) / ((2 * k : ℕ) : ℝ) = π by push_cast; field_simp,
    Circle.coe_exp, Complex.exp_pi_mul_I, neg_one_mul]

/-- The circle starts at one. -/
theorem rim_zero (n : ℕ) : rim n 0 = 1 := by
  simp [rim]

/-- A closed convex body is the disc, with a given loop for the boundary. -/
theorem exists_disc_loop {K : Set ℂ} (hK : Convex ℝ K) (hKc : IsCompact K)
    (hKi : (interior K).Nonempty) {n : ℕ} (hn : n ≠ 0) {γ : ℝ → ℂ}
    (hγ : ContinuousOn γ (Icc (0 : ℝ) n)) (h0 : γ 0 = γ n) (hinj : InjOn γ (Ico (0 : ℝ) n))
    (himg : γ '' Icc (0 : ℝ) n = frontier K) :
    ∃ f g : ℂ → ℂ, ContinuousOn f (closedBall 0 1) ∧ MapsTo f (closedBall 0 1) K ∧
      ContinuousOn g K ∧ MapsTo g K (closedBall 0 1) ∧
      (∀ z ∈ closedBall (0 : ℂ) 1, g (f z) = z) ∧ (∀ w ∈ K, f (g w) = w) ∧
      (∀ z ∈ closedBall (0 : ℂ) 1, f z ∈ frontier K ↔ ‖z‖ = 1) ∧
      ∀ t ∈ Icc (0 : ℝ) n, f (rim n t) = γ t := by
  classical
  obtain ⟨e₀, he₀⟩ := Convex.exists_homeomorph_of_finrank_eq (E := ℂ) (F := ℂ) rfl
    (convex_closedBall (0 : ℂ) 1) (isCompact_closedBall 0 1)
    ⟨0, by simp [interior_closedBall (0 : ℂ) one_ne_zero]⟩ hK hKc hKi
  have he₀' : ∀ x : closedBall (0 : ℂ) 1, ‖(x : ℂ)‖ = 1 ↔ (e₀ x : ℂ) ∈ frontier K := fun x => by
    rw [← he₀ x, frontier_closedBall (0 : ℂ) one_ne_zero, mem_sphere_zero_iff_norm]
  have hT : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
  have hmem : ∀ t ∈ Icc (0 : ℝ) n, γ t ∈ K := fun t ht =>
    hKc.isClosed.frontier_subset (himg ▸ mem_image_of_mem γ ht)
  set F : ℝ → ℂ := fun t => if h : γ t ∈ K then (e₀.symm ⟨γ t, h⟩ : ℂ) else 0 with hF
  have hFc : ContinuousOn F (Icc (0 : ℝ) n) := by
    rw [continuousOn_iff_continuous_domRestrict]
    refine ((continuous_subtype_val.comp e₀.symm.continuous).comp
      ((continuousOn_iff_continuous_domRestrict.1 hγ).subtype_mk fun t => hmem _ t.2)).congr fun t => ?_
    simp [hF, dif_pos (hmem _ t.2)]
  have hFn : ∀ t ∈ Icc (0 : ℝ) n, ‖F t‖ = 1 := fun t ht => by
    rw [hF]
    simp only [dif_pos (hmem t ht)]
    rw [he₀', e₀.apply_symm_apply, ← himg]
    exact mem_image_of_mem γ ht
  have : Fact (0 < (n : ℝ)) := ⟨hT⟩
  have hF0 : F 0 = F n := by simp only [hF, h0]
  let toS : Circle ≃ₜ sphere (0 : ℂ) 1 :=
    { toFun := fun z => ⟨(z : ℂ), mem_sphere_zero_iff_norm.2 (Circle.norm_coe z)⟩
      invFun := fun z => ⟨(z : ℂ), z.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := continuous_subtype_val.subtype_mk _
      continuous_invFun := continuous_subtype_val.subtype_mk _ }
  let φ : sphere (0 : ℂ) 1 → ℂ := fun z =>
    AddCircle.liftIco (n : ℝ) 0 F ((AddCircle.homeomorphCircle hT.ne').symm (toS.symm z))
  have hφc : Continuous φ :=
    (AddCircle.liftIco_zero_continuous hF0 hFc).comp
      ((AddCircle.homeomorphCircle hT.ne').symm.continuous.comp toS.symm.continuous)
  have hsymm : ∀ t : ℝ, (AddCircle.homeomorphCircle hT.ne').symm
      (toS.symm ⟨rim n t, by simp⟩) = (t : AddCircle (n : ℝ)) := fun t => by
    rw [Homeomorph.symm_apply_eq, AddCircle.homeomorphCircle_apply, AddCircle.toCircle_apply_mk]
    apply Subtype.ext
    change rim n t = _
    rw [rim]
    congr 2
    ring
  have hval : ∀ t ∈ Ico (0 : ℝ) n, φ ⟨rim n t, by simp⟩ = F t := fun t ht => by
    simp only [φ, hsymm]
    exact AddCircle.liftIco_coe_apply (by simpa using ht)
  have hφn : ∀ z, ‖φ z‖ = 1 := fun z => by
    obtain ⟨t, ht, htz⟩ := exists_rim_eq hn (mem_sphere_zero_iff_norm.1 z.2)
    rw [show z = ⟨rim n t, by simp⟩ from Subtype.ext htz.symm, hval t ht]
    exact hFn t (Ico_subset_Icc_self ht)
  let ψ : sphere (0 : ℂ) 1 → sphere (0 : ℂ) 1 := fun z =>
    ⟨φ z, mem_sphere_zero_iff_norm.2 (hφn z)⟩
  have hψi : Function.Injective ψ := by
    intro x y h
    obtain ⟨t, ht, htx⟩ := exists_rim_eq hn (mem_sphere_zero_iff_norm.1 x.2)
    obtain ⟨u, hu, huy⟩ := exists_rim_eq hn (mem_sphere_zero_iff_norm.1 y.2)
    obtain rfl : x = ⟨rim n t, by simp⟩ := Subtype.ext htx.symm
    obtain rfl : y = ⟨rim n u, by simp⟩ := Subtype.ext huy.symm
    have h' : φ _ = φ _ := congrArg Subtype.val h
    rw [hval t ht, hval u hu, hF] at h'
    simp only [dif_pos (hmem t (Ico_subset_Icc_self ht)),
      dif_pos (hmem u (Ico_subset_Icc_self hu))] at h'
    have := e₀.symm.injective (Subtype.ext h')
    simp only [Subtype.mk.injEq] at this
    exact Subtype.ext (by rw [hinj ht hu this])
  have hψs : Function.Surjective ψ := by
    intro y
    have hy := (he₀' ⟨y, sphere_subset_closedBall y.2⟩).1 (mem_sphere_zero_iff_norm.1 y.2)
    rw [← himg] at hy
    obtain ⟨t, ht, htγ⟩ := hy
    obtain ⟨t', ht', htt⟩ : ∃ t' ∈ Ico (0 : ℝ) n, γ t' = γ t := by
      rcases eq_or_lt_of_le ht.2 with rfl | h
      · exact ⟨0, ⟨le_rfl, hT⟩, h0⟩
      · exact ⟨t, ⟨ht.1, h⟩, rfl⟩
    refine ⟨⟨rim n t', by simp⟩, Subtype.ext ?_⟩
    change φ _ = _
    rw [hval t' ht', hF]
    simp only [dif_pos (hmem t' (Ico_subset_Icc_self ht'))]
    have : (⟨γ t', hmem t' (Ico_subset_Icc_self ht')⟩ : K) =
        e₀ ⟨y, sphere_subset_closedBall y.2⟩ := Subtype.ext (htt.trans htγ)
    rw [this, e₀.symm_apply_apply]
  let Ψ : sphere (0 : ℂ) 1 ≃ₜ sphere (0 : ℂ) 1 :=
    Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective ψ ⟨hψi, hψs⟩)
      (hφc.subtype_mk _)
  let e := (Homeomorph.radialExtensionClosedBall Ψ).trans e₀
  refine ⟨fun z => if h : z ∈ closedBall (0 : ℂ) 1 then (e ⟨z, h⟩ : ℂ) else 0,
    fun w => if h : w ∈ K then (e.symm ⟨w, h⟩ : ℂ) else 0, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    exact (continuous_subtype_val.comp e.continuous).congr fun z => by
      simp only [Set.domRestrict_apply, dif_pos z.2, Function.comp_apply]
  · intro z hz
    simp only [dif_pos hz]
    exact (e ⟨z, hz⟩).2
  · rw [continuousOn_iff_continuous_domRestrict]
    exact (continuous_subtype_val.comp e.symm.continuous).congr fun w => by
      simp only [Set.domRestrict_apply, dif_pos w.2, Function.comp_apply]
  · intro w hw
    simp only [dif_pos hw]
    exact (e.symm ⟨w, hw⟩).2
  · intro z hz
    simp only [dif_pos hz, dif_pos (e ⟨z, hz⟩).2, e.symm_apply_apply]
  · intro w hw
    simp only [dif_pos hw, dif_pos (e.symm ⟨w, hw⟩).2, e.apply_symm_apply]
  · intro z hz
    simp only [dif_pos hz]
    change (e₀ _ : ℂ) ∈ frontier K ↔ _
    rw [← he₀']
    exact Iff.of_eq (congrArg (· = 1) (Homeomorph.norm_radialExtension Ψ z))
  · intro t ht
    simp only [dif_pos (rim_mem_closedBall n t)]
    change (e₀ _ : ℂ) = _
    obtain ⟨t', ht', htt, hrim⟩ : ∃ t' ∈ Ico (0 : ℝ) n, γ t' = γ t ∧ rim n t' = rim n t := by
      rcases eq_or_lt_of_le ht.2 with rfl | h
      · exact ⟨0, ⟨le_rfl, hT⟩, h0, (rim_eq_rim_iff hn).2 ⟨-1, by push_cast; ring⟩⟩
      · exact ⟨t, ⟨ht.1, h⟩, rfl, rfl⟩
    have hγ' := hmem t' (Ico_subset_Icc_self ht')
    have : Homeomorph.radialExtensionClosedBall Ψ ⟨rim n t, rim_mem_closedBall n t⟩ =
        e₀.symm ⟨γ t', hγ'⟩ := by
      apply Subtype.ext
      refine (Homeomorph.radialExtension_of_mem_sphere Ψ ⟨rim n t, by simp⟩).trans ?_
      change φ _ = _
      simp only [← hrim, hval t' ht', hF, dif_pos hγ']
    refine (congrArg (fun x => (e₀ x : ℂ)) this).trans ?_
    rw [e₀.apply_symm_apply]
    exact htt

/-- The upper half of the closed disc. -/
def upperHalfDisc : Set ℂ :=
  closedBall 0 1 ∩ {z | 0 ≤ z.im}

/-- The half disc is compact. -/
theorem isCompact_upperHalfDisc : IsCompact upperHalfDisc :=
  (isCompact_closedBall 0 1).inter_right (isClosed_le continuous_const Complex.continuous_im)

/-- The half disc is convex. -/
theorem convex_upperHalfDisc : Convex ℝ upperHalfDisc :=
  (convex_closedBall 0 1).inter (convex_halfSpace_ge Complex.imLm.isLinear 0)

/-- The interior of the half disc. -/
theorem interior_upperHalfDisc : interior upperHalfDisc = ball (0 : ℂ) 1 ∩ {z | 0 < z.im} := by
  rw [upperHalfDisc, interior_inter, interior_closedBall (0 : ℂ) one_ne_zero,
    Complex.interior_setOfPred_le_im]

/-- The boundary of the half disc. -/
theorem mem_frontier_upperHalfDisc {z : ℂ} :
    z ∈ frontier upperHalfDisc ↔ z ∈ upperHalfDisc ∧ (‖z‖ = 1 ∨ z.im = 0) := by
  rw [isCompact_upperHalfDisc.isClosed.frontier_eq, mem_sdiff, interior_upperHalfDisc]
  refine and_congr_right fun h => ?_
  simp only [mem_inter_iff, mem_ball_zero_iff, mem_ofPred_eq, not_and_or, not_lt]
  exact ⟨fun h' => h'.imp (fun h₁ => le_antisymm (mem_closedBall_zero_iff.1 h.1) h₁)
    (fun h₂ => le_antisymm h₂ h.2), fun h' => h'.imp (fun h₁ => h₁.ge) fun h₂ => h₂.le⟩

/-- The boundary of the half disc as a loop: `k` equal arcs, then `j` equal segments. -/
noncomputable def semiLoop (k j : ℕ) (t : ℝ) : ℂ :=
  if t ≤ k then rim (2 * k) t else ((2 * (t - k) / j - 1 : ℝ) : ℂ)

/-- The loop on the segments. -/
theorem semiLoop_of_le {k : ℕ} (hk : k ≠ 0) (j : ℕ) {t : ℝ} (ht : (k : ℝ) ≤ t) :
    semiLoop k j t = ((2 * (t - k) / j - 1 : ℝ) : ℂ) := by
  rcases eq_or_lt_of_le ht with rfl | ht
  · rw [semiLoop, if_pos le_rfl, ← add_zero (k : ℝ), rim_two_mul_add hk, rim_zero]
    simp
  · rw [semiLoop, if_neg (not_le.2 ht)]

/-- The loop is continuous. -/
theorem continuous_semiLoop {k : ℕ} (hk : k ≠ 0) (j : ℕ) : Continuous (semiLoop k j) := by
  refine Continuous.if_le (continuous_rim _)
    (Complex.continuous_ofReal.comp (by fun_prop)) continuous_id continuous_const ?_
  intro t ht
  obtain rfl : t = k := ht
  rw [← semiLoop_of_le hk j le_rfl, semiLoop, if_pos le_rfl]

/-- The height of a point of the half rim. -/
theorem im_rim_two_mul {k : ℕ} (hk : k ≠ 0) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) k) :
    0 ≤ (rim (2 * k) t).im := by
  have hk' : (0 : ℝ) < k := by exact_mod_cast Nat.pos_of_ne_zero hk
  rw [im_rim]
  push_cast
  rw [mul_assoc, mul_div_mul_left _ _ two_ne_zero]
  exact Real.sin_nonneg_of_nonneg_of_le_pi (div_nonneg (mul_nonneg Real.pi_pos.le ht.1) hk'.le)
    ((div_le_iff₀ hk').2 (mul_le_mul_of_nonneg_left ht.2 Real.pi_pos.le))

/-- The upper half circle is the half rim. -/
theorem exists_rim_two_mul_eq {k : ℕ} (hk : k ≠ 0) {z : ℂ} (hz : ‖z‖ = 1) (him : 0 ≤ z.im) :
    ∃ t ∈ Icc (0 : ℝ) k, rim (2 * k) t = z := by
  have hk' : (0 : ℝ) < k := by exact_mod_cast Nat.pos_of_ne_zero hk
  obtain ⟨t, ht, rfl⟩ := exists_rim_eq (n := 2 * k) (by omega) hz
  refine ⟨t, ⟨ht.1, ?_⟩, rfl⟩
  by_contra h
  have h2 : t < 2 * k := by simpa using ht.2
  rw [show t = (k : ℝ) + (t - k) by ring, rim_two_mul_add hk, Complex.neg_im, im_rim] at him
  have : 0 < Real.sin (2 * π * (t - k) / ((2 * k : ℕ) : ℝ)) := by
    push_cast
    rw [mul_assoc, mul_div_mul_left _ _ two_ne_zero]
    refine Real.sin_pos_of_pos_of_lt_pi
      (div_pos (mul_pos Real.pi_pos (by linarith)) hk') ?_
    rw [div_lt_iff₀ hk']
    exact mul_lt_mul_of_pos_left (by linarith) Real.pi_pos
  linarith

/-- A polygon with `k + j` sides is the half disc, `j` of its sides along the diameter. -/
theorem exists_upperHalfDisc_model {n k j : ℕ} (hk : k ≠ 0) (hj : j ≠ 0) (hn : n = k + j) (c : ℝ) :
    ∃ f g : ℂ → ℂ, ContinuousOn f (closedBall 0 1) ∧ MapsTo f (closedBall 0 1) upperHalfDisc ∧
      ContinuousOn g upperHalfDisc ∧ MapsTo g upperHalfDisc (closedBall 0 1) ∧
      (∀ z ∈ closedBall (0 : ℂ) 1, g (f z) = z) ∧ (∀ w ∈ upperHalfDisc, f (g w) = w) ∧
      (∀ z ∈ closedBall (0 : ℂ) 1, f z ∈ frontier upperHalfDisc ↔ ‖z‖ = 1) ∧
      ∀ t ∈ Icc (0 : ℝ) n, f (rim n (c + t)) = semiLoop k j t := by
  have hj' : (0 : ℝ) < j := by exact_mod_cast Nat.pos_of_ne_zero hj
  have hn' : (n : ℝ) = k + j := by exact_mod_cast hn
  have hend : semiLoop k j n = 1 := by
    rw [semiLoop_of_le hk j (by linarith), hn',
      show 2 * ((k : ℝ) + j - k) / j - 1 = 1 by field_simp; ring, Complex.ofReal_one]
  have himg : semiLoop k j '' Icc (0 : ℝ) n = frontier upperHalfDisc := by
    ext z
    rw [mem_frontier_upperHalfDisc]
    constructor
    · rintro ⟨t, ht, rfl⟩
      by_cases htk : t ≤ k
      · rw [semiLoop, if_pos htk]
        exact ⟨⟨rim_mem_closedBall _ _, im_rim_two_mul hk ⟨ht.1, htk⟩⟩, Or.inl (norm_rim _ _)⟩
      · rw [semiLoop_of_le hk j (not_le.1 htk).le]
        refine ⟨⟨?_, by simp⟩, Or.inr (Complex.ofReal_im _)⟩
        rw [mem_closedBall_zero_iff, Complex.norm_real, Real.norm_eq_abs, abs_le]
        constructor
        · linarith [div_nonneg (show (0 : ℝ) ≤ 2 * (t - k) by linarith) hj'.le]
        · linarith [(div_le_iff₀ hj').2 (show 2 * (t - k) ≤ 2 * j by linarith [ht.2])]
    · rintro ⟨⟨hz1, him⟩, hz | hz⟩
      · obtain ⟨t, ht, rfl⟩ := exists_rim_two_mul_eq hk hz him
        exact ⟨t, ⟨ht.1, by linarith [ht.2]⟩, by rw [semiLoop, if_pos ht.2]⟩
      · have hre : z = ((z.re : ℝ) : ℂ) := Complex.ext rfl (by simp [hz])
        rw [mem_closedBall_zero_iff, hre, Complex.norm_real, Real.norm_eq_abs, abs_le] at hz1
        refine ⟨k + j * (z.re + 1) / 2, ⟨by nlinarith [Nat.cast_nonneg (α := ℝ) k], by
          nlinarith⟩, ?_⟩
        rw [semiLoop_of_le hk j (by nlinarith), hre]
        congr 1
        field_simp
        simp only [Complex.ofReal_re]
        ring
  have hinj : InjOn (semiLoop k j) (Ico (0 : ℝ) n) := by
    intro t ht u hu h
    by_cases htk : t ≤ k <;> by_cases huk : u ≤ k
    · rw [semiLoop, semiLoop, if_pos htk, if_pos huk] at h
      obtain ⟨m, hm⟩ := (rim_eq_rim_iff (by omega)).1 h
      push_cast at hm
      have hm0 : m = 0 := by
        have hk' : (0 : ℝ) < k := by exact_mod_cast Nat.pos_of_ne_zero hk
        rcases lt_trichotomy m 0 with h0 | h0 | h0
        · have : (m : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt h0
          nlinarith [ht.1]
        · exact h0
        · have : (1 : ℝ) ≤ m := by exact_mod_cast h0
          nlinarith [hu.1]
      simpa [hm0] using hm
    · exfalso
      rw [semiLoop, semiLoop, if_pos htk, if_neg huk] at h
      have h1 := congrArg norm h
      rw [norm_rim, Complex.norm_real, Real.norm_eq_abs] at h1
      have h2 : |2 * (u - k) / j - 1| < 1 := by
        rw [abs_lt]
        constructor
        · linarith [div_pos (show (0 : ℝ) < 2 * (u - k) by linarith) hj']
        · linarith [(div_lt_iff₀ hj').2 (show 2 * (u - k) < 2 * j by linarith [hu.2])]
      linarith
    · exfalso
      rw [semiLoop, semiLoop, if_neg htk, if_pos huk] at h
      have h1 := congrArg norm h
      rw [norm_rim, Complex.norm_real, Real.norm_eq_abs] at h1
      have h2 : |2 * (t - k) / j - 1| < 1 := by
        rw [abs_lt]
        constructor
        · linarith [div_pos (show (0 : ℝ) < 2 * (t - k) by linarith) hj']
        · linarith [(div_lt_iff₀ hj').2 (show 2 * (t - k) < 2 * j by linarith [ht.2])]
      linarith
    · rw [semiLoop, semiLoop, if_neg htk, if_neg huk, Complex.ofReal_inj] at h
      field_simp at h
      linarith
  have hi : (interior upperHalfDisc).Nonempty := by
    refine ⟨Complex.I / 2, ?_⟩
    rw [interior_upperHalfDisc]
    constructor
    · rw [mem_ball_zero_iff]; simp; norm_num
    · norm_num
  obtain ⟨f, g, hf, hfm, hg, hgm, hgf, hfg, hfr, hft⟩ :=
    exists_disc_loop convex_upperHalfDisc isCompact_upperHalfDisc hi (n := n) (by omega)
      (continuous_semiLoop hk j).continuousOn
      (by rw [hend, semiLoop, if_pos (Nat.cast_nonneg k), rim_zero]) hinj himg
  have hn0 : n ≠ 0 := by omega
  have hrot : MapsTo (fun z => rim n (-c) * z) (closedBall (0 : ℂ) 1) (closedBall 0 1) :=
    fun z hz => by simpa [mem_closedBall_zero_iff] using hz
  have hone : rim n c * rim n (-c) = 1 := by rw [← rim_add, add_neg_cancel, rim_zero]
  refine ⟨fun z => f (rim n (-c) * z), fun w => rim n c * g w,
    hf.comp (by fun_prop) hrot, hfm.comp hrot, continuousOn_const.mul hg, ?_, ?_, ?_, ?_, ?_⟩
  · intro w hw
    simpa [mem_closedBall_zero_iff] using hgm hw
  · intro z hz
    simp only [hgf _ (hrot hz)]
    rw [← mul_assoc, hone, one_mul]
  · intro w hw
    simp only
    rw [← mul_assoc, mul_comm (rim n (-c)), hone, one_mul, hfg w hw]
  · intro z hz
    rw [hfr _ (hrot hz), norm_mul, norm_rim, one_mul]
  · intro t ht
    simp only
    rw [← rim_add, neg_add_cancel_left]
    exact hft t ht

end Surface
