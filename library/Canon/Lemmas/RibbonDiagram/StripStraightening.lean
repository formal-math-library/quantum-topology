/-
Motions that carry a compact set between two planes into the open cube and embedded squares in it
to upright squares.
-/
import Canon.Lemmas.RibbonDiagram.StripGraph
import Canon.Lemmas.RibbonGraph.EvalLaws.MotionDeformable
import Canon.Lemmas.RibbonGraph.HeightMaps
import Canon.Lemmas.RibbonGraph.LineSqueeze
import Canon.Lemmas.RibbonGraph.Surface.DiscValue.GermMotion

/-!
# Straightening squares between two planes

A ribbon graph between the planes of height `0` and `1` may have coupons in any position and may
leave the unit cube. A motion with compact support between the planes carries it into the cube
and turns its coupons upright.

## Main statements

* `RibbonGraphB.exists_squeezeMotion`: the motion into the cube.
* `RibbonGraphB.exists_uprightMotion`: the motion that turns squares in an open set upright.
* `RibbonGraphB.exists_straightening`: the two together.
* `RibbonGraphB.StripGraph.exists_straightening`: the motion for a ribbon graph in the strip.
-/

open CategoryTheory MonoidalCategory Set Filter
open scoped ContDiff Topology Quaternion

universe v u

noncomputable section

namespace RibbonGraphB

/-- A smooth family of injective maps of space with positive Jacobian that starts at the identity
and moves only points of a compact set is an isotopy. -/
theorem isIsotopy_of_injective {G : ℝ → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} {K : Set (ℝ × ℝ × ℝ)}
    (hG : ContDiff ℝ ∞ fun z : ℝ × ℝ × ℝ × ℝ => G z.1 z.2) (hK : IsCompact K)
    (h0 : ∀ x, G 0 x = x) (hid : ∀ t, ∀ x ∉ K, G t x = x) (hinj : ∀ t, Function.Injective (G t))
    (hdet : ∀ t x, 0 < det3 (fderiv ℝ (G t) x (1, 0, 0)) (fderiv ℝ (G t) x (0, 1, 0))
      (fderiv ℝ (G t) x (0, 0, 1))) : CompactFamily.IsIsotopy K G :=
  have hd : ∀ t x, 0 < (fderiv ℝ (G t) x).det := fun t x =>
    (hdet t x).trans_eq (clm_det_eq_det3 _).symm
  ⟨hG, h0, hK, hid, fun t => ⟨hinj t, CompactFamily.surjective_of_eq_self (contDiff_slice hG t)
    (fun x => (hd t x).ne') hK (hid t)⟩, hd⟩

/-- **Squeezing into the cube.** A compact set between the planes of height `0` and `1` that meets
them only in the open unit square is carried by a motion between the planes into the open cube,
but for its points on the planes. -/
theorem exists_squeezeMotion {S : Set (ℝ × ℝ × ℝ)} (hS : IsCompact S)
    (hends : ∀ p ∈ S, p.2.2 ∉ Ioo (0 : ℝ) 1 → (p.1, p.2.1) ∈ openSquare) :
    ∃ (K : Set (ℝ × ℝ × ℝ)) (G : ℝ → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ), CompactFamily.IsIsotopy K G ∧
      (∀ p ∈ K, p.2.2 ∈ Ioo (0 : ℝ) 1) ∧ ∀ p ∈ S, p.2.2 ∈ Ioo (0 : ℝ) 1 → G 1 p ∈ openCube := by
  obtain ⟨η, hη, hSη⟩ : ∃ η > 0, ∀ p ∈ S, (p.1, p.2.1) ∉ openSquare →
      η < min p.2.2 (1 - p.2.2) := by
    have hopen : IsOpen {p : ℝ × ℝ × ℝ | (p.1, p.2.1) ∈ openSquare} :=
      (isOpen_Ioo.prod isOpen_Ioo).preimage (by fun_prop)
    obtain ⟨η, hη, h⟩ := Diagram.exists_pos_lt_of_isCompact (hS.diff hopen)
      (f := fun p => min p.2.2 (1 - p.2.2)) (by fun_prop) fun p hp => by
        have := not_not.1 (mt (hends p hp.1) hp.2)
        exact lt_min this.1 (by linarith [this.2])
    exact ⟨η, hη, fun p hp hps => h p ⟨hp, hps⟩⟩
  obtain ⟨M, hM⟩ := hS.isBounded.exists_norm_le
  set e : ℝ := min η (1 / 4) with he
  have he0 : 0 < e := lt_min hη (by norm_num)
  have he4 : e ≤ 1 / 4 := min_le_right _ _
  have heη : e ≤ η := min_le_left _ _
  set m : ℝ := max M 1 with hm
  have hm1 : 1 ≤ m := le_max_right _ _
  set a : ℝ × ℝ × ℝ := (-m, -m, e) with ha
  set b : ℝ × ℝ × ℝ := (m, m, 1 - e) with hb
  set c : ℝ × ℝ × ℝ := (1 / 2, 1 / 2, 1 / 2) with hc
  set r : ℝ := e / 2 with hr_def
  have hr : 0 < r := half_pos he0
  have hac : a.1 ≤ c.1 ∧ a.2.1 ≤ c.2.1 ∧ a.2.2 ≤ c.2.2 := by
    simp only [ha, hc]
    refine ⟨?_, ?_, ?_⟩ <;> linarith
  have hcb : c.1 ≤ b.1 ∧ c.2.1 ≤ b.2.1 ∧ c.2.2 ≤ b.2.2 := by
    simp only [hb, hc]
    refine ⟨?_, ?_, ?_⟩ <;> linarith
  set s : ℝ := 1 - 1 / (4 * m) with hs_def
  have h4m : 1 / (4 * m) ≤ 1 / 4 := by gcongr; linarith
  have h4m0 : 0 < 1 / (4 * m) := by positivity
  have hs : ∀ t, s * Real.smoothTransition t ∈ Ico (0 : ℝ) 1 := fun t =>
    ⟨mul_nonneg (by linarith) (Real.smoothTransition.nonneg t),
      lt_of_le_of_lt (mul_le_of_le_one_right (by linarith) (Real.smoothTransition.le_one t))
        (by linarith)⟩
  refine ⟨Icc (a.1 - r) (b.1 + r) ×ˢ Icc (a.2.1 - r) (b.2.1 + r) ×ˢ Icc (a.2.2 - r) (b.2.2 + r),
    fun t => boxSqueeze r a b c (s * Real.smoothTransition t), isIsotopy_of_injective
      ((contDiff_boxSqueeze r a b c).comp
        ((contDiff_const.mul (Real.smoothTransition.contDiff.comp contDiff_fst)).prodMk
          contDiff_snd))
      (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)) (fun x => ?_) (fun t x hx => ?_)
      (fun t => boxSqueeze_injective hr hac hcb (hs t))
      (fun t x => det3_fderiv_boxSqueeze_pos hr hac hcb (hs t) x), ?_, fun p hp hp1 => ?_⟩
  · show boxSqueeze r a b c (s * Real.smoothTransition 0) x = x
    rw [Real.smoothTransition.zero_of_nonpos le_rfl, mul_zero, boxSqueeze_zero]
  · refine boxSqueeze_eq_self hr fun h => hx ?_
    exact ⟨Ioo_subset_Icc_self h.1, Ioo_subset_Icc_self h.2.1, Ioo_subset_Icc_self h.2.2⟩
  · rintro ⟨x, y, z⟩ ⟨-, -, hz⟩
    simp only [ha, hb, mem_Icc] at hz
    exact ⟨by linarith [hz.1], by linarith [hz.2]⟩
  have hs1 : s * Real.smoothTransition 1 = s := by
    rw [Real.smoothTransition.one_of_one_le le_rfl, mul_one]
  have hs' : s ∈ Ico (0 : ℝ) 1 := hs1 ▸ hs 1
  have hpm : |p.1| ≤ m ∧ |p.2.1| ≤ m := by
    have h := (hM p hp).trans (le_max_left M 1)
    rw [Prod.norm_def, Prod.norm_def, max_le_iff, max_le_iff] at h
    exact ⟨h.1, h.2.1⟩
  set z := squeezeLine r a.2.2 b.2.2 c.2.2 s p.2.2 with hz
  have hmono := strictMono_squeezeLine hr hac.2.2 hcb.2.2 hs'.1 hs'.2
  have hz01 : z ∈ Ioo (0 : ℝ) 1 := by
    have e0 : squeezeLine r a.2.2 b.2.2 c.2.2 s 0 = 0 :=
      squeezeLine_eq_self hr (Or.inl (by simp only [ha, hr_def]; linarith))
    have e1 : squeezeLine r a.2.2 b.2.2 c.2.2 s 1 = 1 :=
      squeezeLine_eq_self hr (Or.inr (by simp only [hb, hr_def]; linarith))
    exact ⟨e0 ▸ hmono hp1.1, lt_of_lt_of_eq (hmono hp1.2) e1⟩
  set k := s * plateau r a.2.2 b.2.2 z with hk
  have hk0 : 0 ≤ k := mul_nonneg hs'.1 (plateau_nonneg _ _ _ _)
  have hk1 : k < 1 := lt_of_le_of_lt (mul_le_of_le_one_right hs'.1 (plateau_le_one _ _ _ _)) hs'.2
  have key : ∀ x, |x| ≤ m → ((p.1, p.2.1) ∈ openSquare → x ∈ Ioo (0 : ℝ) 1) →
      1 / 2 + (1 - k) * (x - 1 / 2) ∈ Ioo (0 : ℝ) 1 := fun x hx hx1 => by
    by_cases h : (p.1, p.2.1) ∈ openSquare
    · obtain ⟨h1, h2⟩ := hx1 h
      constructor <;> nlinarith
    · have h' := lt_min_iff.1 (hSη p hp h)
      have hzb : z ∈ Icc a.2.2 b.2.2 := by
        rw [hz, squeezeLine_eq hr (by simp only [ha]; linarith) (by simp only [hb]; linarith)]
        simp only [ha, hb, hc]
        constructor <;> nlinarith [hs'.1, hs'.2]
      have hk2 : 1 - k = 1 / (4 * m) := by
        rw [hk, plateau_eq_one hr hzb.1 hzb.2, mul_one, hs_def, sub_sub_cancel]
      obtain ⟨h3, h4⟩ := abs_le.1 hx
      have h5 : 1 / (4 * m) * m = 1 / 4 := by field_simp
      rw [hk2]
      constructor <;> nlinarith
  show boxSqueeze r a b c (s * Real.smoothTransition 1) p ∈ openCube
  rw [hs1, boxSqueeze_eq_of_mem_square hr ⟨hac.1, hcb.1⟩ hs' (abs_le.1 hpm.1) (abs_le.1 hpm.2)]
  exact ⟨⟨key p.1 hpm.1 fun h => h.1, key p.2.1 hpm.2 fun h => h.2⟩, hz01⟩

/-- **Turning squares upright.** Finitely many disjoint embedded squares in an open set of space are
made upright by a motion with compact support in the open set. -/
theorem exists_uprightMotion {ι : Type*} [Fintype ι] {κ : ι → ℝ × ℝ → ℝ × ℝ × ℝ}
    (hκ : ∀ c, ContDiff ℝ ∞ (κ c))
    (himm : ∀ c, ∀ q ∈ unitSquare, Function.Injective (fderiv ℝ (κ c) q))
    (hinj : ∀ c c', ∀ q ∈ unitSquare, ∀ q' ∈ unitSquare, κ c q = κ c' q' → c = c' ∧ q = q')
    {N : Set (ℝ × ℝ × ℝ)} (hN : IsOpen N) (hκN : ∀ c, ∀ q ∈ unitSquare, κ c q ∈ N) :
    ∃ (K : Set (ℝ × ℝ × ℝ)) (G : ℝ → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ), CompactFamily.IsIsotopy K G ∧
      K ⊆ N ∧
      ∀ c, ∀ q ∈ unitSquare, 0 < (fderiv ℝ (G 1) (κ c q) (fderiv ℝ (κ c) q (0, 1))).2.2 := by
  set mid : ℝ × ℝ := (1 / 2, 1 / 2) with hmid
  have hmids : mid ∈ unitSquare := by norm_num [hmid, unitSquare]
  choose g a ha hpath hturn using fun c => exists_turn_onto (n := fderiv ℝ (κ c) mid (0, 1))
    fun h => by simpa using himm c mid hmids (h.trans (map_zero _).symm)
  set r : ℝ × ℝ → ℝ := fun p => Real.smoothTransition p.2 * Real.smoothTransition (1 - p.1) with hr
  have hr01 : ∀ p, r p ∈ Icc (0 : ℝ) 1 := fun p =>
    ⟨mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _),
      mul_le_one₀ (Real.smoothTransition.le_one _) (Real.smoothTransition.nonneg _)
        (Real.smoothTransition.le_one _)⟩
  have hrs : ContDiff ℝ ∞ r :=
    (Real.smoothTransition.contDiff.comp contDiff_snd).mul
      (Real.smoothTransition.contDiff.comp (contDiff_const.sub contDiff_fst))
  set H : ι → ℝ × ℝ → ℍ[ℝ] := fun c p => (1 - r p) • (1 : ℍ[ℝ]) + r p • star (g c) with hH
  obtain ⟨R, KR, hRs, hKRc, hKR, hRid, hRend, hRinj, hRdet, hRnear⟩ := exists_turn_family
    (c₀ := fun c => κ c mid) (H := H) (fun c c' h => (hinj c c' mid hmids mid hmids h).1) hN
    (fun c => hκN c mid hmids)
    (fun c => ((contDiff_const.sub hrs).smul contDiff_const).add (hrs.smul contDiff_const))
    (fun c p h => hpath c (r p) (hr01 p) (by simpa [hH] using congrArg star h))
    (fun c u τ h => by simp [hH, hr, Real.smoothTransition.zero_of_nonpos h])
    (fun c u τ h => by
      simp [hH, hr, Real.smoothTransition.zero_of_nonpos (show 1 - u ≤ 0 by linarith)])
  have hH1 : ∀ c, H c (4 * (1 / 2) - 2, moveTime (1 / 2)) = star (g c) := fun c => by
    have h1 : Real.smoothTransition (1 : ℝ) = 1 := Real.smoothTransition.one_of_one_le le_rfl
    have e : r (4 * (1 / 2) - 2, moveTime (1 / 2)) = 1 := by
      simp only [hr, moveTime]
      norm_num [h1]
    show (1 - r _) • (1 : ℍ[ℝ]) + r _ • star (g c) = _
    rw [e, sub_self, zero_smul, one_smul, zero_add]
  have hnear : ∀ᶠ p in 𝓝 mid, ∀ c,
      R (1 / 2) (κ c p) = κ c mid + quatTurn (star (g c)) (κ c p - κ c mid) ∧
      0 < (quatTurn (star (g c)) (fderiv ℝ (κ c) p (0, 1))).2.2 := by
    refine eventually_all.2 fun c => (((hκ c).continuous.tendsto mid).eventually
      ((hRnear c).mono fun x hx => by simpa only [hH1] using hx (1 / 2))).and ?_
    have hd : ContDiff ℝ ∞ fun p => fderiv ℝ (κ c) p (0, 1) :=
      ((hκ c).fderiv_right (m := ∞) le_rfl).clm_apply contDiff_const
    have hq : Continuous fun p => quatTurn (star (g c)) (fderiv ℝ (κ c) p (0, 1)) :=
      (LinearMap.continuous_of_finiteDimensional
        { toFun := quatTurn (star (g c)), map_add' := quatTurn_add _,
          map_smul' := quatTurn_smul _ }).comp hd.continuous
    refine continuousAt_const.eventually_lt
      (continuous_snd.comp (continuous_snd.comp hq)).continuousAt ?_
    simpa [hturn] using ha c
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 hnear
  set m₀ : ℝ := min (1 / 2) ε with hm₀
  have hm0 : 0 < m₀ := lt_min (by norm_num) hε
  have hm2 : m₀ ≤ 1 / 2 := min_le_left _ _
  set w : ℝ → ℝ := fun t => (1 - m₀) * Real.smoothTransition t with hwdef
  have hw1 : 1 - w 1 = m₀ := by
    simp [hwdef, Real.smoothTransition.one_of_one_le (le_refl (1 : ℝ))]
  have hw01 : ∀ t, w t ∈ Ico (0 : ℝ) 1 := fun t =>
    ⟨mul_nonneg (by linarith) (Real.smoothTransition.nonneg t),
      lt_of_le_of_lt (mul_le_of_le_one_right (by linarith) (Real.smoothTransition.le_one t))
        (by linarith)⟩
  obtain ⟨P, KP, hPs, hKPc, hKP, hPid, hP0, hPinj, hPdet, hPq⟩ := exists_squaresContraction hκ himm
    hinj hN hκN (contDiff_const.mul Real.smoothTransition.contDiff) hw01
  have hRd : ∀ t, Differentiable ℝ (R t) := fun t =>
    (contDiff_slice hRs t).differentiable (by simp)
  have hPd : ∀ t, Differentiable ℝ (P t) := fun t =>
    (contDiff_slice hPs t).differentiable (by simp)
  refine ⟨KR ∪ KP, fun t x => R (t / 2) (P t x), isIsotopy_of_injective
    (hRs.comp ((contDiff_fst.div_const 2).prodMk hPs)) (hKRc.union hKPc) (fun x => ?_)
    (fun t x hx => ?_) (fun t => (hRinj _).comp (hPinj t)) (fun t x =>
      Pushdown.det3_fderiv_comp_pos (hRd _) (hPd t) x (hPdet _ _) (hRdet _ _)),
    union_subset hKR hKP, fun c q hq => ?_⟩
  · show R (0 / 2) (P 0 x) = x
    rw [hP0 0 (by simp), hRend _ (Or.inl (by norm_num))]
  · simp only [mem_union, not_or] at hx
    show R (t / 2) (P t x) = x
    rw [hPid t x hx.2, hRid _ x hx.1]
  set φ : ℝ × ℝ → ℝ × ℝ := fun p => mid + m₀ • (p - mid) with hφ
  have hφε : ∀ p ∈ unitSquare, dist (φ p) mid < ε := fun p ⟨⟨p1, p2⟩, p3, p4⟩ => by
    have hle : m₀ ≤ ε := min_le_right _ _
    simp only [hφ, Prod.dist_eq, max_lt_iff, Real.dist_eq, abs_lt, Prod.fst_add, Prod.snd_add,
      Prod.smul_fst, Prod.smul_snd, Prod.fst_sub, Prod.snd_sub, smul_eq_mul, add_sub_cancel_left,
      hmid]
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> nlinarith
  set L : (ℝ × ℝ × ℝ) →L[ℝ] ℝ × ℝ × ℝ := LinearMap.toContinuousLinearMap
    { toFun := quatTurn (star (g c)), map_add' := quatTurn_add _, map_smul' := quatTurn_smul _ }
    with hL
  have hφd : HasFDerivAt φ (m₀ • ContinuousLinearMap.id ℝ (ℝ × ℝ)) q :=
    (((hasFDerivAt_id q).sub_const mid).const_smul m₀).const_add mid
  have hκd := (hκ c).differentiable (n := ∞) (by simp)
  have hin : HasFDerivAt (fun p => κ c mid + L (κ c (φ p) - κ c mid))
      (L.comp ((fderiv ℝ (κ c) (φ q)).comp (m₀ • ContinuousLinearMap.id ℝ _))) q :=
    (L.hasFDerivAt.comp q (((hκd (φ q)).hasFDerivAt.comp q hφd).sub_const (κ c mid))).const_add _
  have heq : ∀ p ∈ unitSquare, R (1 / 2) (P 1 (κ c p)) = κ c mid + L (κ c (φ p) - κ c mid) :=
    fun p hp => by
      rw [hPq 1 c p hp, hw1]
      exact (hball (hφε p hp) c).1
  have hu : UniqueDiffWithinAt ℝ unitSquare q :=
    ((uniqueDiffOn_Icc zero_lt_one).prod (uniqueDiffOn_Icc zero_lt_one)) q hq
  have hG : Differentiable ℝ fun x => R (1 / 2) (P 1 x) := (hRd _).comp (hPd _)
  rw [← fderiv_comp_space (hG _) (hκd q),
    show (fun p => R (1 / 2) (P 1 (κ c p))) = (fun x => R (1 / 2) (P 1 x)) ∘ κ c from rfl,
    hu.eq (hG.comp hκd q).hasFDerivAt.hasFDerivWithinAt
      (hin.hasFDerivWithinAt.congr heq (heq q hq))]
  simp only [ContinuousLinearMap.comp_apply, smul_apply,
    ContinuousLinearMap.id_apply, map_smul, Prod.smul_snd, smul_eq_mul]
  exact mul_pos hm0 (hball (hφε q hq) c).2

/-- **Straightening squares between two planes.** Let a compact set meet the planes of height `0`
and `1` only in the open unit square. A motion between the planes carries the points of the set
between them into the open cube and turns given disjoint embedded squares of the set upright. -/
theorem exists_straightening {ι : Type*} [Fintype ι] {S : Set (ℝ × ℝ × ℝ)} (hS : IsCompact S)
    (hends : ∀ p ∈ S, p.2.2 ∉ Ioo (0 : ℝ) 1 → (p.1, p.2.1) ∈ openSquare)
    {κ : ι → ℝ × ℝ → ℝ × ℝ × ℝ} (hκ : ∀ c, ContDiff ℝ ∞ (κ c))
    (himm : ∀ c, ∀ q ∈ unitSquare, Function.Injective (fderiv ℝ (κ c) q))
    (hinj : ∀ c c', ∀ q ∈ unitSquare, ∀ q' ∈ unitSquare, κ c q = κ c' q' → c = c' ∧ q = q')
    (hκS : ∀ c, ∀ q ∈ unitSquare, κ c q ∈ S ∧ (κ c q).2.2 ∈ Ioo (0 : ℝ) 1) :
    ∃ (K : Set (ℝ × ℝ × ℝ)) (G : ℝ → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ), CompactFamily.IsIsotopy K G ∧
      (∀ p ∈ K, p.2.2 ∈ Ioo (0 : ℝ) 1) ∧
      (∀ p ∈ S, p.2.2 ∈ Ioo (0 : ℝ) 1 → G 1 p ∈ openCube) ∧
      ∀ c, ∀ q ∈ unitSquare, 0 < (fderiv ℝ (G 1) (κ c q) (fderiv ℝ (κ c) q (0, 1))).2.2 := by
  obtain ⟨K, G, hG, hK, hGS⟩ := exists_squeezeMotion hS hends
  have hGs := hG.contDiff_apply 1
  have hGd : Differentiable ℝ (G 1) := hGs.differentiable (by simp)
  have hκd : ∀ c q v, fderiv ℝ (G 1 ∘ κ c) q v = fderiv ℝ (G 1) (κ c q) (fderiv ℝ (κ c) q v) :=
    fun c q v => by
      rw [fderiv_comp q (hGd _) ((hκ c).differentiable (by simp) q)]
      rfl
  obtain ⟨K', G', hG', hK', hup⟩ := exists_uprightMotion (κ := fun c => G 1 ∘ κ c)
    (fun c => hGs.comp (hκ c))
    (fun c q hq u v h => by
      rw [hκd, hκd] at h
      exact himm c q hq (injective_of_det3_pos _ ((hG.det_pos 1 _).trans_eq (clm_det_eq_det3 _)) h))
    (fun c c' q hq q' hq' h => hinj c c' q hq q' hq' ((hG.bijective 1).1 h)) isOpen_openCube'
    fun c q hq => hGS _ (hκS c q hq).1 (hκS c q hq).2
  refine ⟨K' ∪ K, _, hG'.comp hG, fun p hp => hp.elim (fun h => (hK' h).2) (hK p), fun p hp hp1 =>
    ?_, fun c q hq => ?_⟩
  · by_contra h
    exact h ((hG'.eq_self 1 (G 1 p) fun hh => h (hK' (hG'.apply_mem hh))).symm ▸ hGS p hp hp1)
  · have h := hup c q hq
    rw [hκd] at h
    rwa [show (fun p => G' 1 (G 1 p)) = G' 1 ∘ G 1 from rfl,
      fderiv_comp _ ((hG'.contDiff_apply 1).differentiable (by simp) _) (hGd _)]

/-- **Straightening a ribbon graph in the strip.** A motion between the two planes carries a ribbon
graph in the strip, but for its free bases, into the open cube and turns its coupons upright. -/
theorem StripGraph.exists_straightening {C : Type u} [Category.{v} C] [MonoidalCategory C]
    [RightRigidCategory C] {A B : Boundary C} (E : StripGraph A B) :
    ∃ (K : Set (ℝ × ℝ × ℝ)) (G : ℝ → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ), CompactFamily.IsIsotopy K G ∧
      (∀ p ∈ K, p.2.2 ∈ Ioo (0 : ℝ) 1) ∧
      (∀ r, ∀ s ∈ Icc (0 : ℝ) 1, (E.strand r s).2.2 ∈ Ioo (0 : ℝ) 1 →
        G 1 (E.strand r s) ∈ openCube) ∧
      (∀ c, ∀ q ∈ unitSquare, G 1 (E.plaque c q) ∈ openCube) ∧
      ∀ c, ∀ q ∈ unitSquare,
        0 < (fderiv ℝ (G 1) (E.plaque c q) (fderiv ℝ (E.plaque c) q (0, 1))).2.2 := by
  set S : Set (ℝ × ℝ × ℝ) :=
    (⋃ r, E.strand r '' Icc 0 1) ∪ ⋃ c, E.plaque c '' unitSquare with hS
  have hSr : ∀ r, ∀ s ∈ Icc (0 : ℝ) 1, E.strand r s ∈ S := fun r s hs =>
    Or.inl (mem_iUnion.2 ⟨r, s, hs, rfl⟩)
  have hSc : ∀ c, ∀ q ∈ unitSquare, E.plaque c q ∈ S := fun c q hq =>
    Or.inr (mem_iUnion.2 ⟨c, q, hq, rfl⟩)
  have hSk : IsCompact S :=
    (isCompact_iUnion fun r => isCompact_Icc.image (E.strand_contDiff r).continuous).union
      (isCompact_iUnion fun c => (isCompact_Icc.prod isCompact_Icc).image
        (E.plaque_contDiff c).continuous)
  have hends : ∀ p ∈ S, p.2.2 ∉ Ioo (0 : ℝ) 1 → (p.1, p.2.1) ∈ openSquare := by
    rintro p (hp | hp) hp1
    · obtain ⟨r, s, hs, rfl⟩ := mem_iUnion.1 hp
      obtain ⟨e, he, rfl⟩ : ∃ e, E.graph.IsFree (r, e) ∧ s = level e := by
        by_contra h
        exact hp1 (E.strand_height r s hs fun e he hse => h ⟨e, he, hse⟩)
      obtain ⟨top, a, ha, -, -, h, -⟩ := E.free_end (r, e) he
      rw [h]
      cases top
      · exact A.mem_openSquare a ha
      · exact B.mem_openSquare a ha
    · obtain ⟨c, q, hq, rfl⟩ := mem_iUnion.1 hp
      exact absurd (E.plaque_height c q hq) hp1
  obtain ⟨K, G, hG, hK, hGS, hup⟩ := RibbonGraphB.exists_straightening hSk hends
    E.plaque_contDiff E.plaque_immersion
    (fun c c' q hq q' hq' h => E.plaque_injective c c' q q' hq hq' h)
    fun c q hq => ⟨hSc c q hq, E.plaque_height c q hq⟩
  exact ⟨K, G, hG, hK, fun r s hs h => hGS _ (hSr r s hs) h,
    fun c q hq => hGS _ (hSc c q hq) (E.plaque_height c q hq), hup⟩

end RibbonGraphB

end
