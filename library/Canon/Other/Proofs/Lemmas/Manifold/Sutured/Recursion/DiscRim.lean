import Canon.Other.Proofs.Lemmas.Manifold.ConvexBody
import Canon.Other.Proofs.Lemmas.Manifold.Surface.NullhomotopicCurve
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.CutGlue.ProductCut
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Piece.PartsRetreat
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Recursion.AnnulusRim
import Canon.Other.Proofs.Lemmas.Topology.InverseOn

/-!
# The rim of a product disc

The rim of a disc sheet with a class that is not zero bounds no disc in the edge, in a simply
connected space. If the disc crosses the sutures twice in a taut piece, the rim is then normal: a
bigon with the sutures would move it into one part of the edge, where it would bound a disc.

## Main results

* `Canon.Sutured.Piece.IsSheet.exists_disc_param`
* `Canon.Sutured.Piece.IsSheet.image_sphere_ne_rim`
* `Canon.Sutured.Piece.IsSheet.hasNormalRim_disc`
-/

noncomputable section

open Set Metric Function Filter Topology
open scoped Manifold ContDiff Real unitInterval

namespace Canon.Sutured.Piece

variable {N : Type} [TopologicalSpace N] [T2Space N] [SigmaCompactSpace N]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N] {P : Piece N} {φ : N → ℂ}

/-- A disc sheet is parametrised by the closed unit disc, its rim by the circle. -/
theorem IsSheet.exists_disc_param (hφ : P.IsSheet φ)
    (hdisc : Nonempty (P.sheet φ ≃ₜ closedBall (0 : ℂ) 1)) :
    ∃ f : ℂ → N, ContinuousOn f (closedBall 0 1) ∧ InjOn f (closedBall 0 1) ∧
      MapsTo f (closedBall 0 1) P.side ∧ f '' sphere 0 1 = P.rim φ := by
  obtain ⟨e⟩ := hdisc
  obtain ⟨-, hB⟩ := hφ.isTopologicalManifoldWithBoundary_sheet
  set f : ℂ → N := fun z =>
    (e.symm ⟨Chartwise.discRetraction z, Chartwise.discRetraction_mem z⟩ : N)
  have hf : ∀ w : closedBall (0 : ℂ) 1, f w = (e.symm w : N) := fun w => by
    simp only [f, Chartwise.discRetraction_of_mem w.2]
  have hc : Continuous f := continuous_subtype_val.comp
    (e.symm.continuous.comp (Chartwise.continuous_discRetraction.subtype_mk _))
  have hbd : ∀ w : closedBall (0 : ℂ) 1, P.height (e.symm w : N) = 0 ↔ ‖(w : ℂ)‖ = 1 := fun w => by
    rw [← mem_manifoldBoundary_closedDisc_iff, ← e.symm.injective.mem_set_image,
      image_manifoldBoundary, hB]
    rfl
  refine ⟨f, hc.continuousOn, fun z hz w hw h => ?_, fun z _ => (e.symm _).2.1,
    Set.ext fun y => ⟨?_, fun hy => ?_⟩⟩
  · rw [hf ⟨z, hz⟩, hf ⟨w, hw⟩] at h
    exact congrArg Subtype.val (e.symm.injective (Subtype.ext h))
  · rintro ⟨z, hz, rfl⟩
    rw [hf ⟨z, sphere_subset_closedBall hz⟩]
    exact ⟨(hbd _).2 (mem_sphere_zero_iff_norm.1 hz), (e.symm _).2.2⟩
  · set w := e ⟨y, hy.1.ge, hy.2⟩
    have hwy : (e.symm w : N) = y := by rw [e.symm_apply_apply]
    exact ⟨w, mem_sphere_zero_iff_norm.2 ((hbd w).1 (by rw [hwy]; exact hy.1)),
      (hf w).trans hwy⟩

omit [SigmaCompactSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N] in
/-- A connected set in an arc that contains both ends of it is the arc. -/
private theorem image_Icc_subset {c : ℝ → N} {a b : ℝ} (hab : a ≤ b)
    (hc : ContinuousOn c (Icc a b)) (hi : InjOn c (Icc a b)) {u : Set N} (hu : IsPreconnected u)
    (hsub : u ⊆ c '' Icc a b) (ha : c a ∈ u) (hb : c b ∈ u) : c '' Icc a b ⊆ u := by
  have hR := (continuousOn_invFunOn isCompact_Icc hc hi).mono hsub
  rintro _ ⟨t, ht, rfl⟩
  obtain ⟨y, hy, hyt⟩ := (hu.image _ hR).ordConnected.out (mem_image_of_mem _ ha)
    (mem_image_of_mem _ hb) (show t ∈ Icc (invFunOn c (Icc a b) (c a))
      (invFunOn c (Icc a b) (c b)) by
      rw [hi.leftInvOn_invFunOn (left_mem_Icc.2 hab), hi.leftInvOn_invFunOn (right_mem_Icc.2 hab)]
      exact ht)
  rw [← hyt, invFunOn_eq (hsub hy)]
  exact hy

omit [SigmaCompactSpace N] in
/-- Of a bigon of the rim of a disc with two crossings with the sutures, the upper arc is all of
the rim on one side of the sutures. -/
private theorem exists_side_bigon (hφ : P.IsSheet φ) {f : ℂ → N}
    (hf : ContinuousOn f (closedBall 0 1)) (hfi : InjOn f (closedBall 0 1))
    (hfr : f '' sphere 0 1 = P.rim φ) (htwo : (P.rim φ ∩ P.sutures).ncard = 2) {g : ℂ → N}
    (hg : IsBigon (P.rim φ) P.sutures g) :
    ∃ s : ℝ, (s = 1 ∨ s = -1) ∧
      (∀ y ∈ P.rim φ, y ∈ g '' {z | ‖z‖ = 1 ∧ 0 ≤ z.im} ∨ s * P.sign y ≤ 0) ∧
      ∀ z, ‖z‖ = 1 → 0 ≤ z.im → s * P.sign (g z) ≤ 0 → z.im = 0 := by
  set e : ℝ → ℂ := fun t => (Circle.exp t : ℂ) with he
  have hec : Continuous e := continuous_subtype_val.comp Circle.exp.continuous
  have hen : ∀ t, ‖e t‖ = 1 := fun t => Circle.norm_coe _
  have heim : ∀ t, (e t).im = Real.sin t := fun t => by
    show ((Circle.exp t : Circle) : ℂ).im = _
    rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_im]
  have hein : ∀ t, e t ∈ closedBall (0 : ℂ) 1 := fun t => mem_closedBall_zero_iff.2 (hen t).le
  have hupe : ∀ z : ℂ, ‖z‖ = 1 → 0 ≤ z.im → ∃ t ∈ Icc (0 : ℝ) π, e t = z := fun z hz hi =>
    ⟨Complex.arg z, ⟨Complex.arg_nonneg_iff.2 hi, Complex.arg_le_pi z⟩, by
      have h := Complex.norm_mul_exp_arg_mul_I z
      rw [hz, Complex.ofReal_one, one_mul] at h
      rw [he]
      exact (Circle.coe_exp _).trans h⟩
  have hup : ∀ t ∈ Icc (0 : ℝ) π, g (e t) ∈ P.rim φ := fun t ht =>
    hg.upper ⟨hen t, (heim t).ge.trans' (Real.sin_nonneg_of_mem_Icc ht)⟩
  set p := g 1
  set q := g (-1)
  have h1 : (1 : ℂ) ∈ closedBall (0 : ℂ) 1 := mem_closedBall_zero_iff.2 norm_one.le
  have h1' : (-1 : ℂ) ∈ closedBall (0 : ℂ) 1 := mem_closedBall_zero_iff.2 (by simp)
  have hpq : p ≠ q := fun h => by
    have := congrArg Complex.re (hg.isDiscMap.injOn h1 h1' h)
    norm_num at this
  have hpm : p ∈ P.rim φ ∩ P.sutures := ⟨hg.upper ⟨norm_one, by simp⟩,
    hg.lower ⟨norm_one, by simp⟩⟩
  have hqm : q ∈ P.rim φ ∩ P.sutures := ⟨hg.upper ⟨by simp, by simp⟩,
    hg.lower ⟨by simp, by simp⟩⟩
  have hset : ({p, q} : Set N) = P.rim φ ∩ P.sutures :=
    eq_of_subset_of_ncard_le (insert_subset hpm (singleton_subset_iff.2 hqm))
      (by rw [htwo, ncard_pair hpq]) (finite_of_ncard_ne_zero (htwo.trans_ne two_ne_zero))
  have hzero : ∀ y ∈ P.rim φ, P.sign y = 0 → y = p ∨ y = q := fun y hy h0 => by
    have h : y ∈ ({p, q} : Set N) := hset.ge ⟨hy, hy.1, h0⟩
    simpa using h
  -- inside the upper arc the suture function has no zero, so one sign
  have hopen : ∀ t ∈ Ioo (0 : ℝ) π, P.sign (g (e t)) ≠ 0 := fun t ht h0 => by
    have hs : 0 < (e t).im := (heim t).symm ▸ Real.sin_pos_of_mem_Ioo ht
    rcases hzero _ (hup t (Ioo_subset_Icc_self ht)) h0 with h | h
    · rw [hg.isDiscMap.injOn (hein t) h1 h] at hs
      simp at hs
    · rw [hg.isDiscMap.injOn (hein t) h1' h] at hs
      simp at hs
  have hπ : π / 2 ∈ Ioo (0 : ℝ) π := ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have hge : ContinuousOn (fun t => g (e t)) univ :=
    hg.isDiscMap.continuousOn.comp hec.continuousOn fun t _ => hein t
  obtain ⟨s, hs, hpos⟩ : ∃ s : ℝ, (s = 1 ∨ s = -1) ∧
      ∀ t ∈ Ioo (0 : ℝ) π, 0 < s * P.sign (g (e t)) := by
    obtain ⟨s, hs, h0⟩ : ∃ s : ℝ, (s = 1 ∨ s = -1) ∧ 0 < s * P.sign (g (e (π / 2))) := by
      rcases (hopen _ hπ).lt_or_gt with h | h
      · exact ⟨-1, Or.inr rfl, by linarith⟩
      · exact ⟨1, Or.inl rfl, by linarith⟩
    refine ⟨s, hs, fun t ht => ?_⟩
    by_contra! hle
    obtain ⟨r, hr, hr0⟩ := isPreconnected_Ioo.intermediate_value ht hπ
      (f := fun t => s * P.sign (g (e t)))
      (continuousOn_const.mul (P.continuous_sign.comp_continuousOn (hge.mono (subset_univ _))))
      ⟨hle, h0.le⟩
    rcases hs with rfl | rfl <;>
      exact hopen r hr (by simpa using hr0)
  have hs0 : s ≠ 0 := by rcases hs with rfl | rfl <;> norm_num
  refine ⟨s, hs, fun y hy => ?_, fun z hz hzi hle => ?_⟩
  swap
  · obtain ⟨t, ht, rfl⟩ := hupe z hz hzi
    rw [heim]
    rcases ht.1.eq_or_lt with h | h
    · rw [← h, Real.sin_zero]
    rcases ht.2.eq_or_lt with h' | h'
    · rw [h', Real.sin_pi]
    exact absurd (hpos t ⟨h, h'⟩) hle.not_gt
  by_contra! hyu
  obtain ⟨hyu, hys⟩ := hyu
  -- the rim as a loop from one crossing
  obtain ⟨z₀, hz₀, hz₀p⟩ := hfr.ge hpm.1
  obtain ⟨α, hα⟩ : ∃ α, e α = z₀ := ⟨Complex.arg z₀, by
    have h := Complex.norm_mul_exp_arg_mul_I z₀
    rw [mem_sphere_zero_iff_norm.1 hz₀, Complex.ofReal_one, one_mul] at h
    exact (Circle.coe_exp _).trans h⟩
  set c : ℝ → N := fun t => f (e (t + α))
  have hcc : Continuous c := hf.comp_continuous (hec.comp (continuous_add_const α)) fun t => hein _
  have hcr : ∀ t, c t ∈ P.rim φ := fun t =>
    hfr.le (mem_image_of_mem f (mem_sphere_zero_iff_norm.2 (hen _)))
  have hper : c (2 * π) = c 0 := by
    simp only [c, zero_add, he]
    rw [add_comm, Circle.exp_add, Circle.exp_two_pi, mul_one]
  have hinj : ∀ {t t' : ℝ}, c t = c t' → ∃ n : ℤ, t = t' + n * (2 * π) := fun {t t'} h => by
    obtain ⟨n, hn⟩ := Circle.exp_eq_exp.1 (Subtype.ext (hfi (hein _) (hein _) h) :
      Circle.exp (t + α) = Circle.exp (t' + α))
    exact ⟨n, by linarith⟩
  have hc0 : c 0 = p := by simp only [c, zero_add, hα, hz₀p]
  have hcov : ∀ v ∈ P.rim φ, ∃ t ∈ Ico (0 : ℝ) (2 * π), c t = v := fun v hv => by
    obtain ⟨z, hz, rfl⟩ := hfr.ge hv
    refine ⟨toIcoMod Real.two_pi_pos 0 (Complex.arg z - α),
      ⟨(toIcoMod_mem_Ico Real.two_pi_pos _ _).1, by
        simpa using (toIcoMod_mem_Ico Real.two_pi_pos 0 (Complex.arg z - α)).2⟩, ?_⟩
    refine congrArg f ?_
    have hexp : Circle.exp (toIcoMod Real.two_pi_pos 0 (Complex.arg z - α) + α) =
        Circle.exp (Complex.arg z) := Circle.exp_eq_exp.2
      ⟨-toIcoDiv Real.two_pi_pos 0 (Complex.arg z - α), by
        rw [toIcoMod, zsmul_eq_mul]
        push_cast
        ring⟩
    have h := Complex.norm_mul_exp_arg_mul_I z
    rw [mem_sphere_zero_iff_norm.1 hz, Complex.ofReal_one, one_mul] at h
    exact (congrArg Subtype.val hexp).trans ((Circle.coe_exp _).trans h)
  obtain ⟨b, hb, hcb⟩ := hcov q hqm.1
  have hb0 : 0 < b := hb.1.lt_of_ne fun h => hpq (by rw [← hcb, ← h, hc0])
  have hinjIcc : ∀ a₀ a₁ : ℝ, a₁ - a₀ < 2 * π → InjOn c (Icc a₀ a₁) :=
    fun a₀ a₁ hlt t ht t' ht' h => by
      obtain ⟨n, hn⟩ := hinj h
      obtain rfl : n = 0 := by
        have hlt₁ : (n : ℝ) * (2 * π) < 1 * (2 * π) := by linarith [ht.2, ht'.1]
        have hlt₂ : (-1 : ℝ) * (2 * π) < (n : ℝ) * (2 * π) := by linarith [ht.1, ht'.2]
        have h₁ : n < 1 := by exact_mod_cast lt_of_mul_lt_mul_right hlt₁ (by positivity)
        have h₂ : -1 < n := by exact_mod_cast lt_of_mul_lt_mul_right hlt₂ (by positivity)
        omega
      simpa using hn
  have hne : ∀ t ∈ Ico (0 : ℝ) (2 * π), t ≠ 0 → t ≠ b → P.sign (c t) ≠ 0 := fun t ht h0 hb' h => by
    have hi : InjOn c (Icc (min t b) (max t b)) := hinjIcc _ _ (by
      linarith [max_lt ht.2 hb.2, le_min ht.1 hb.1])
    rcases hzero _ (hcr t) h with h' | h'
    · exact h0 (hinjIcc 0 t (by linarith [ht.2]) (right_mem_Icc.2 ht.1) (left_mem_Icc.2 ht.1)
        (h'.trans hc0.symm))
    · exact hb' (hi ⟨min_le_left _ _, le_max_left _ _⟩ ⟨min_le_right _ _, le_max_right _ _⟩
        (h'.trans hcb.symm))
  -- each of the two arcs of the loop has one sign
  have hconst : ∀ a₀ a₁ : ℝ, (∀ t ∈ Ioo a₀ a₁, P.sign (c t) ≠ 0) → ∀ t ∈ Ioo a₀ a₁,
      0 < s * P.sign (c t) → ∀ t' ∈ Ioo a₀ a₁, 0 < s * P.sign (c t') :=
    fun a₀ a₁ hnz t ht h t' ht' => by
      by_contra! hle
      obtain ⟨r, hr, hr0⟩ := isPreconnected_Ioo.intermediate_value ht' ht
        (f := fun t => s * P.sign (c t))
        (continuousOn_const.mul (P.continuous_sign.comp hcc).continuousOn) ⟨hle, h.le⟩
      exact hnz r hr ((mul_eq_zero.1 hr0).resolve_left hs0)
  have hnz₁ : ∀ t ∈ Ioo 0 b, P.sign (c t) ≠ 0 := fun t ht =>
    hne t ⟨ht.1.le, ht.2.trans hb.2⟩ ht.1.ne' ht.2.ne
  have hnz₂ : ∀ t ∈ Ioo b (2 * π), P.sign (c t) ≠ 0 := fun t ht =>
    hne t ⟨(hb0.trans ht.1).le, ht.2⟩ (hb0.trans ht.1).ne' ht.1.ne'
  have hcases : ∀ v ∈ P.rim φ, P.sign v ≠ 0 →
      (∃ t ∈ Ioo 0 b, c t = v) ∨ ∃ t ∈ Ioo b (2 * π), c t = v := fun v hv hv0 => by
    obtain ⟨t, ht, rfl⟩ := hcov v hv
    rcases ht.1.eq_or_lt with h | h
    · exact absurd (by rw [← h, hc0]; exact hpm.2.2) hv0
    rcases lt_trichotomy t b with h' | h' | h'
    · exact Or.inl ⟨t, ⟨h, h'⟩, rfl⟩
    · exact absurd (by rw [h', hcb]; exact hqm.2.2) hv0
    · exact Or.inr ⟨t, ⟨h', ht.2⟩, rfl⟩
  -- at the crossing the suture function takes both signs on the rim
  obtain ⟨w, hw, hwn⟩ : ∃ w ∈ P.rim φ, s * P.sign w < 0 := by
    obtain ⟨W, -, hpW, hWU, -, -, hbox⟩ := exists_submersion_box
      (P.isCompactSide.contMDiff.prodMk_space (P.contMDiff_sign.prodMk_space
        (Complex.imCLM.contDiff.contMDiff.comp hφ.contMDiff)))
      (hφ.transverse_sutures p hpm.1.1 hpm.2.2 hpm.1.2)
      ((isOpen_lt continuous_const (Complex.continuous_re.comp hφ.contMDiff.continuous)).mem_nhds
        (show 0 < (φ p).re by simp [hpm.1.2]))
    set K : Set (ℝ × ℝ × ℝ) := ({0} : Set ℝ) ×ˢ ({r : ℝ | s * r < 0} ×ˢ ({0} : Set ℝ))
    have hK : Convex ℝ K := (convex_singleton 0).prod
      (((convex_Iio (0 : ℝ)).linear_preimage (LinearMap.mulLeft ℝ s)).prod (convex_singleton 0))
    have hcl : (P.height p, P.sign p, (φ p).im) ∈ closure K := by
      rw [hpm.1.1, hpm.2.2, hpm.1.2, Complex.one_im]
      simp only [K, closure_prod_eq, closure_singleton]
      refine ⟨rfl, mem_closure_iff_seq_limit.2 ⟨fun n : ℕ => -s * (1 / (n + 1)), fun n => ?_, ?_⟩,
        rfl⟩
      · have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
        show s * (-s * (1 / ((n : ℝ) + 1))) < 0
        nlinarith [mul_self_pos.2 hs0]
      · simpa using tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (-s)
    obtain ⟨w, hwW, hw0, hws, hwi⟩ := closure_nonempty_iff.1 ⟨p, (hbox K hK).2 p hpW hcl⟩
    exact ⟨w, ⟨hw0, hφ.eq_one_of_im_eq_zero (edge_subset_side hw0) hwi (le_of_lt (hWU hwW))⟩,
      hws⟩
  -- so the arc of `y` is the upper arc
  have key : ∀ a₀ a₁ : ℝ, a₀ < a₁ → a₁ - a₀ < 2 * π →
      ((c a₀ = p ∧ c a₁ = q) ∨ (c a₀ = q ∧ c a₁ = p)) →
      (∀ v ∈ P.rim φ, 0 < s * P.sign v → ∃ t ∈ Ioo a₀ a₁, c t = v) → False :=
    fun a₀ a₁ hlt hlen hends hall => by
      set u := g '' {z | ‖z‖ = 1 ∧ 0 ≤ z.im}
      have hu : IsPreconnected u := by
        have hsc : u = (fun t => g (e t)) '' Icc 0 π := Set.ext fun v => ⟨fun ⟨z, hz, hv⟩ => by
          obtain ⟨t, ht, rfl⟩ := hupe z hz.1 hz.2
          exact ⟨t, ht, hv⟩, fun ⟨t, ht, hv⟩ =>
            ⟨e t, ⟨hen t, (heim t).ge.trans' (Real.sin_nonneg_of_mem_Icc ht)⟩, hv⟩⟩
        rw [hsc]
        exact isPreconnected_Icc.image _ (hge.mono (subset_univ _))
      have hpu : p ∈ u := ⟨1, ⟨norm_one, by simp⟩, rfl⟩
      have hqu : q ∈ u := ⟨-1, ⟨by simp, by simp⟩, rfl⟩
      have hsub : u ⊆ c '' Icc a₀ a₁ := by
        rintro _ ⟨z, hz, rfl⟩
        obtain ⟨t, ht, rfl⟩ := hupe z hz.1 hz.2
        have hend : ∀ v, (v = p ∨ v = q) → v ∈ c '' Icc a₀ a₁ := fun v hv => by
          rcases hv with rfl | rfl <;> rcases hends with ⟨h₀, h₁⟩ | ⟨h₀, h₁⟩
          exacts [⟨a₀, left_mem_Icc.2 hlt.le, h₀⟩, ⟨a₁, right_mem_Icc.2 hlt.le, h₁⟩,
            ⟨a₁, right_mem_Icc.2 hlt.le, h₁⟩, ⟨a₀, left_mem_Icc.2 hlt.le, h₀⟩]
        rcases ht.1.eq_or_lt with h | h
        · exact hend _ (Or.inl (by rw [← h]; simp [e, p]))
        rcases ht.2.eq_or_lt with h' | h'
        · exact hend _ (Or.inr (by rw [h']; simp [e, q]))
        obtain ⟨r, hr, hrv⟩ := hall _ (hup t ht) (hpos t ⟨h, h'⟩)
        exact ⟨r, Ioo_subset_Icc_self hr, hrv⟩
      have hends' : c a₀ ∈ u ∧ c a₁ ∈ u := by
        rcases hends with ⟨h₀, h₁⟩ | ⟨h₀, h₁⟩ <;> rw [h₀, h₁]
        exacts [⟨hpu, hqu⟩, ⟨hqu, hpu⟩]
      obtain ⟨t, ht, rfl⟩ := hall y hy hys
      exact hyu (image_Icc_subset hlt.le hcc.continuousOn (hinjIcc _ _ hlen) hu hsub hends'.1
        hends'.2 (mem_image_of_mem c (Ioo_subset_Icc_self ht)))
  rcases hcases w hw (fun h => by simp [h] at hwn) with ⟨r, hr, rfl⟩ | ⟨r, hr, rfl⟩
  · refine key b (2 * π) hb.2 (by linarith) (Or.inr ⟨hcb, hper.trans hc0⟩) fun v hv hvp => ?_
    rcases hcases v hv (fun h => by simp [h] at hvp) with ⟨t, ht, rfl⟩ | h
    · exact absurd (hconst 0 b hnz₁ t ht hvp r hr) hwn.not_gt
    · exact h
  · refine key 0 b hb0 (by linarith [hb.2]) (Or.inl ⟨hc0, hcb⟩) fun v hv hvp => ?_
    rcases hcases v hv (fun h => by simp [h] at hvp) with h | ⟨t, ht, rfl⟩
    · exact h
    · exact absurd (hconst b (2 * π) hnz₂ t ht hvp r hr) hwn.not_gt

variable [NormalSpace N] [SimplyConnectedSpace N] [LocallyPathConnectedSpace N]

omit [SigmaCompactSpace N] in
/-- In a simply connected space the rim of a sheet with a class that is not zero is not the
boundary of a disc of the edge. -/
theorem IsSheet.image_sphere_ne_rim (hφ : P.IsSheet φ) (hne : ¬ IsNullSheet P φ) {g : ℂ → N}
    (hg : IsDiscMap g) (hgE : MapsTo g (closedBall 0 1) P.edge) :
    g '' sphere 0 1 ≠ P.rim φ := fun hgr => by
  obtain ⟨θ, hθ, hθe⟩ := HasLiftOn.side_of_edge P.continuous_height hφ.continuousOn_sheetClass
    (hφ.hasLiftOn_edge_of_discs (g := fun _ : Unit => g) (fun _ => hg) (fun _ => hgE)
      (fun _ z hz => hgr.le (mem_image_of_mem g hz))
      (fun _ z hz h => by
        obtain ⟨w, hw, hwz⟩ := hgr.ge ⟨hgE (ball_subset_closedBall hz), h⟩
        rw [hg.injOn (sphere_subset_closedBall hw) (ball_subset_closedBall hz) hwz] at hw
        exact (mem_ball_zero_iff.1 hz).ne (mem_sphere_zero_iff_norm.1 hw))
      (fun i j h => absurd (Subsingleton.elim i j) h)
      fun y hy => mem_iUnion.2 ⟨(), hgr.ge hy⟩)
  exact hne ⟨θ, hθ, fun y hy => by
    rw [← Circle.coe_exp, hθe y hy, coe_sheetClass (hφ.norm_eq_one y hy)]⟩

/-- In a simply connected space a disc that crosses the sutures of a taut piece twice has a normal
rim when its class is not zero. -/
theorem IsSheet.hasNormalRim_disc (hN : IsOrientableManifold 3 N) (hP : P.IsTaut)
    (hφ : P.IsSheet φ) (hdisc : Nonempty (P.sheet φ ≃ₜ closedBall (0 : ℂ) 1))
    (htwo : (P.rim φ ∩ P.sutures).ncard = 2) (hne : ¬ IsNullSheet P φ) :
    P.HasNormalRim φ := by
  classical
  obtain ⟨f, hf, hfi, hfs, hfr⟩ := hφ.exists_disc_param hdisc
  have hfS : ∀ z : Circle, (z : ℂ) ∈ sphere (0 : ℂ) 1 := fun z =>
    mem_sphere_zero_iff_norm.2 (Circle.norm_coe z)
  have hrim : ∀ z : Circle, f z ∈ P.rim φ := fun z => hfr.le (mem_image_of_mem f (hfS z))
  refine ⟨fun g hg hgE hgS => ?_, ?_, fun x hx => ?_⟩
  · refine hφ.image_sphere_ne_rim hne hg (fun z hz => (hgE hz).1) (hgS.image_subset.antisymm ?_)
    set R := invFunOn f (closedBall 0 1)
    have hR : ContinuousOn R (f '' closedBall 0 1) :=
      continuousOn_invFunOn (isCompact_closedBall _ _) hf hfi
    have hRS : ∀ v ∈ P.rim φ, R v ∈ sphere (0 : ℂ) 1 ∧ f (R v) = v := fun v hv => by
      obtain ⟨z, hz, rfl⟩ := hfr.ge hv
      rw [show R (f z) = z from hfi.leftInvOn_invFunOn (sphere_subset_closedBall hz)]
      exact ⟨hz, rfl⟩
    let k : Circle → Circle := fun v => ⟨R (g v), (hRS _ (hgS (hfS v))).1⟩
    have hk : Continuous k := (hR.comp_continuous (hg.continuousOn.comp_continuous
      continuous_subtype_val fun v => sphere_subset_closedBall (hfS v)) fun v =>
        image_mono sphere_subset_closedBall (hfr.ge (hgS (hfS v)))).subtype_mk _
    have hki : Injective k := fun a b hab => Circle.ext <| hg.injOn
      (sphere_subset_closedBall (hfS a)) (sphere_subset_closedBall (hfS b)) <| by
        rw [← (hRS _ (hgS (hfS a))).2, ← (hRS _ (hgS (hfS b))).2]
        exact congrArg f (congrArg Subtype.val hab)
    intro y hy
    obtain ⟨v, hv⟩ := surjective_of_injective_circle hk hki ⟨R y, (hRS y hy).1⟩
    refine ⟨v, hfS v, ?_⟩
    rw [← (hRS _ (hgS (hfS v))).2, ← (hRS y hy).2]
    exact congrArg f (congrArg Subtype.val hv)
  swap
  · obtain ⟨hxr, c, -, -, -, hc0, -, hcs⟩ := hx
    obtain ⟨p, hp, hps⟩ := nonempty_of_ncard_ne_zero (htwo.trans_ne two_ne_zero)
    obtain ⟨⟨θ, t⟩, ⟨-, ht⟩, hθ⟩ := hc0.ge
      ((hφ.isPreconnected_rim hdisc).subset_connectedComponentIn hxr subset_rfl hp)
    obtain rfl : t = 0 := ht
    exact absurd (hθ.symm ▸ hps.2) (hcs θ 0 ⟨le_rfl, one_pos⟩)
  rintro ⟨g, hg, hgU⟩
  obtain ⟨s, hs, hside, hzim⟩ := exists_side_bigon hφ hf hfi hfr htwo
    (hg.mono subset_rfl sdiff_subset)
  set u := g '' {z | ‖z‖ = 1 ∧ 0 ≤ z.im}
  set R := invFunOn g (closedBall 0 1)
  have hR : ContinuousOn R (g '' closedBall 0 1) :=
    continuousOn_invFunOn (isCompact_closedBall _ _) hg.isDiscMap.continuousOn hg.isDiscMap.injOn
  have hRu : ∀ v ∈ u, ‖R v‖ = 1 ∧ 0 ≤ (R v).im ∧ g (R v) = v := by
    rintro _ ⟨z, hz, rfl⟩
    rw [show R (g z) = z from
      hg.isDiscMap.injOn.leftInvOn_invFunOn (mem_closedBall_zero_iff.2 hz.1.le)]
    exact ⟨hz.1, hz.2, rfl⟩
  -- slide the upper arc across the bigon
  set L : ℂ → ℝ → ℂ := fun z t => ⟨z.re, (1 - 2 * t) * z.im⟩
  have hL : ∀ z, ‖z‖ = 1 → ∀ t : I, ‖L z t‖ ≤ 1 := fun z hz t => by
    have h : ‖L z t‖ ^ 2 ≤ ‖z‖ ^ 2 := by
      rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
      show z.re * z.re + (1 - 2 * (t : ℝ)) * z.im * ((1 - 2 * (t : ℝ)) * z.im) ≤ _
      nlinarith [mul_nonneg (mul_nonneg t.2.1 (sub_nonneg.2 t.2.2)) (mul_self_nonneg z.im)]
    rw [hz] at h
    nlinarith [norm_nonneg (L z t)]
  have hLc : Continuous fun p : ℂ × ℝ => L p.1 p.2 := by
    refine Continuous.congr (f := fun p : ℂ × ℝ =>
      (p.1.re : ℂ) + (((1 - 2 * p.2) * p.1.im : ℝ) : ℂ) * Complex.I) (by fun_prop) fun p => ?_
    exact Complex.ext (by simp [L]) (by simp [L])
  set F : Circle × I → N := fun p => if f p.1 ∈ u then g (L (R (f p.1)) p.2) else f p.1
  have hfc : Continuous fun p : Circle × I => f p.1 :=
    hf.comp_continuous (continuous_subtype_val.comp continuous_fst) fun p =>
      sphere_subset_closedBall (hfS p.1)
  have huc : IsClosed u := by
    refine (IsCompact.image_of_continuousOn ?_
      (hg.isDiscMap.continuousOn.mono fun z hz => mem_closedBall_zero_iff.2 hz.1.le)).isClosed
    exact (isCompact_closedBall (0 : ℂ) 1).of_isClosed_subset
      ((isClosed_eq continuous_norm continuous_const).inter
        (isClosed_le continuous_const Complex.continuous_im))
      fun z hz => mem_closedBall_zero_iff.2 hz.1.le
  have hstay : ∀ (z : Circle) (t : I), s * P.sign (f z) ≤ 0 → F (z, t) = f z := fun z t h => by
    by_cases hu : f z ∈ u
    · obtain ⟨h1, h2, h3⟩ := hRu _ hu
      simp only [F, if_pos hu]
      have hi := hzim _ h1 h2 (h3.symm ▸ h)
      rw [show L (R (f z)) t = R (f z) from Complex.ext rfl (by simp [L, hi]), h3]
    · simp only [F, if_neg hu]
  have hF : Continuous F := by
    refine continuousOn_univ.1 (ContinuousOn.mono (ContinuousOn.union_of_isClosed ?_ ?_
      (huc.preimage hfc) (isClosed_le ((continuous_const.mul P.continuous_sign).comp hfc)
        continuous_const)) fun p _ => hside _ (hrim p.1))
    · refine ContinuousOn.congr ?_ fun p hp => if_pos hp
      refine hg.isDiscMap.continuousOn.comp
        (hLc.comp_continuousOn ((hR.comp hfc.continuousOn fun p hp => ?_).prodMk
          (continuous_subtype_val.comp continuous_snd).continuousOn)) fun p hp => ?_
      · obtain ⟨z, hz, hzf⟩ := hp
        exact ⟨z, mem_closedBall_zero_iff.2 hz.1.le, hzf⟩
      · exact mem_closedBall_zero_iff.2 (hL _ (hRu _ hp).1 p.2)
    · exact hfc.continuousOn.congr fun p hp => hstay p.1 p.2 hp
  have hFm : ∀ p, F p ∈ P.edge \ P.filled := fun p => by
    by_cases hu : f p.1 ∈ u
    · simp only [F, if_pos hu]
      exact hgU (mem_closedBall_zero_iff.2 (hL _ (hRu _ hu).1 p.2))
    · simp only [F, if_neg hu]
      exact ⟨(hrim p.1).1, fun h => hφ.ne_one_of_filled _ h (hrim p.1).2⟩
  have hF0 : ∀ z, F (z, 0) = f z := fun z => by
    by_cases hu : f z ∈ u
    · simp only [F, if_pos hu]
      rw [show L (R (f z)) (0 : I) = R (f z) from Complex.ext rfl (by simp [L]), (hRu _ hu).2.2]
    · simp only [F, if_neg hu]
  have hF1 : ∀ z, s * P.sign (F (z, 1)) ≤ 0 := fun z => by
    rcases hside _ (hrim z) with hu | h
    · simp only [F, if_pos hu]
      obtain ⟨h1, h2, -⟩ := hRu _ hu
      rw [show L (R (f z)) (1 : I) = starRingEnd ℂ (R (f z)) from
        Complex.ext (by simp [L]) (by simp [L]; ring)]
      rw [(hg.lower (show ‖starRingEnd ℂ (R (f z))‖ = 1 ∧ (starRingEnd ℂ (R (f z))).im ≤ 0 from
        ⟨by rw [Complex.norm_conj, h1], by rw [Complex.conj_im]; linarith⟩)).1.2, mul_zero]
    · rwa [hstay z 1 h]
  -- the slid rim lies in one part and bounds in the piece, so in the part
  obtain ⟨T, hTR, hT, hTs⟩ : ∃ T : Set N, T ⊆ P.edge ∧
      Chartwise.DiscsRetreat P.side (T \ P.filled) ∧
      ∀ y ∈ P.edge, s * P.sign y ≤ 0 → y ∈ T := by
    have hsut : P.sutures.Nonempty :=
      (nonempty_of_ncard_ne_zero (htwo.trans_ne two_ne_zero)).mono inter_subset_right
    rcases hs with rfl | rfl
    · exact ⟨P.rMinus, fun y hy => hy.1, hP.discsRetreat_rMinus_diff_filled hN hsut,
        fun y hy h => ⟨hy, by linarith⟩⟩
    · exact ⟨P.rPlus, fun y hy => hy.1, hP.discsRetreat_rPlus_diff_filled hN hsut,
        fun y hy h => ⟨hy, by linarith⟩⟩
  let toSide : C(↥(P.edge \ P.filled), P.side) :=
    ⟨inclusion fun y hy => edge_subset_side hy.1, continuous_inclusion _⟩
  let γ : I → C(Circle, ↥(P.edge \ P.filled)) := fun t =>
    ⟨fun z => ⟨F (z, t), hFm _⟩, (hF.comp (Continuous.prodMk_left t)).subtype_mk _⟩
  have hhom : (γ 0).Homotopic (γ 1) := ⟨
    { toFun := fun p => ⟨F (p.2, p.1), hFm _⟩
      continuous_toFun := (hF.comp (continuous_snd.prodMk continuous_fst)).subtype_mk _
      map_zero_left := fun _ => rfl
      map_one_left := fun _ => rfl }⟩
  obtain ⟨y₀, hy₀⟩ : ContinuousMap.Nullhomotopic (toSide.comp (γ 0)) :=
    Chartwise.nullhomotopic_of_disc hf hfs _ fun z => hF0 z
  have h1S : ∀ z, F (z, 1) ∈ T \ P.filled := fun z =>
    ⟨hTs _ (hFm _).1 (hF1 z), (hFm _).2⟩
  let γT : C(Circle, ↥(T \ P.filled)) :=
    ⟨fun z => ⟨F (z, 1), h1S z⟩, (hF.comp (Continuous.prodMk_left 1)).subtype_mk _⟩
  obtain ⟨y₁, hy₁⟩ := hT.nullhomotopic γT (toSide.comp (γ 1)) (fun _ => rfl)
    ⟨y₀, (((ContinuousMap.Homotopic.refl toSide).comp hhom)).symm.trans hy₀⟩
  let toEdge : C(↥(T \ P.filled), ↥(P.edge \ P.filled)) :=
    ⟨inclusion (sdiff_subset_sdiff_left hTR), continuous_inclusion _⟩
  obtain ⟨D, hD, hDE, hDf⟩ := Chartwise.exists_disc_of_nullhomotopic (γ 0) ⟨toEdge y₁,
    hhom.trans ((ContinuousMap.Homotopic.refl toEdge).comp hy₁)⟩
  have hDf' : ∀ z ∈ sphere (0 : ℂ) 1, D z = f z := fun z hz =>
    (hDf ⟨z, mem_sphere_zero_iff_norm.2 (mem_sphere_zero_iff_norm.1 hz)⟩).trans (hF0 _)
  let D' : ℂ → P.edge := fun z =>
    if h : D z ∈ P.edge then ⟨D z, h⟩ else ⟨f 1, (hrim 1).1⟩
  have hD' : ∀ z ∈ closedBall (0 : ℂ) 1, (D' z : N) = D z := fun z hz => by
    simp only [D', dif_pos (hDE hz).1]
  obtain ⟨G, hG, hGs⟩ := exists_isDiscMap_of_injOn_sphere P.hasPlaneCharts_edge
    (IsInducing.subtypeVal.continuousOn_iff.2 (hD.congr hD'))
    (F := D') fun z hz w hw h => hfi (sphere_subset_closedBall hz) (sphere_subset_closedBall hw) (by
      rw [← hDf' z hz, ← hDf' w hw, ← hD' z (sphere_subset_closedBall hz),
        ← hD' w (sphere_subset_closedBall hw), h])
  refine hφ.image_sphere_ne_rim hne (g := fun z => (G z : N))
    ⟨continuous_subtype_val.comp_continuousOn hG.continuousOn,
      fun z hz w hw h => hG.injOn hz hw (Subtype.ext h)⟩ (fun z _ => (G z).2) ?_
  rw [← image_image (fun y : P.edge => (y : N)) G, hGs, image_image, ← hfr]
  exact image_congr fun z hz => (hD' z (sphere_subset_closedBall hz)).trans (hDf' z hz)

end Canon.Sutured.Piece

end
