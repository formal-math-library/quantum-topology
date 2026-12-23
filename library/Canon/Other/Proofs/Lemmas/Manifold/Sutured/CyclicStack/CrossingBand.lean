import Canon.Other.Proofs.Lemmas.Manifold.LevelSurfaceEuler
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.CyclicStack.Basic
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.CyclicStack.DiscBand

/-!
# A band about a level crossed by a turn

Let the compact level `G = 0` of an open set be crossed by the integer levels of `Θ`. Short
orbits of a flow that raises `G` make a band about it, on which `Θ` keeps its value where it is
near an integer and otherwise stays on the same side of each integer.

The turns of points of the circle are also given as smooth functions of the whole plane.

## Main definitions

* `Canon.Sutured.CrossingBand`
* `Canon.Sutured.nearTurn`, `Canon.Sutured.farTurn`

## Main results

* `Canon.Sutured.nonempty_crossingBand`
* `Canon.Sutured.IsCircleSheet.exists_width`
-/

noncomputable section

open Set Filter Function Topology Real
open scoped Manifold ContDiff

namespace Canon.Sutured

/-- The signed turn, cut off to a smooth function of the plane. -/
def nearTurn (z : ℂ) : ℝ := smoothTransition (8 * z.re - 1) * signedTurn z

/-- The turn, cut off at squared distance `δ` from one to a smooth function of the plane. -/
def farTurn (δ : ℝ) (z : ℂ) : ℝ :=
  smoothTransition ((2 - 2 * z.re) * (2 / δ) - 1) * sheetTurn z

theorem nearTurn_eq {z : ℂ} (hz : 1 / 4 ≤ z.re) : nearTurn z = signedTurn z := by
  rw [nearTurn, smoothTransition.one_of_one_le (by linarith), one_mul]

theorem farTurn_eq {δ : ℝ} (hδ : 0 < δ) {z : ℂ} (hn : ‖z‖ = 1)
    (hz : δ ≤ Complex.normSq (z - 1)) : farTurn δ z = sheetTurn z := by
  rw [normSq_sub_one hn] at hz
  rw [farTurn, smoothTransition.one_of_one_le, one_mul]
  rw [le_sub_iff_add_le, mul_div_assoc', le_div_iff₀ hδ]
  linarith

theorem contDiff_nearTurn : ContDiff ℝ ∞ nearTurn := contDiff_iff_contDiffAt.2 fun z => by
  rcases lt_or_ge z.re (1 / 8) with h | h
  · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [(isOpen_lt Complex.continuous_re continuous_const).mem_nhds h] with w hw
    rw [nearTurn, smoothTransition.zero_of_nonpos (by linarith [show w.re < 1 / 8 from hw]),
      zero_mul]
  · exact (smoothTransition.contDiff.contDiffAt.comp z
      ((contDiffAt_const.mul Complex.reCLM.contDiff.contDiffAt).sub contDiffAt_const)).mul
      (contDiffAt_signedTurn (by linarith))

theorem contDiff_farTurn (δ : ℝ) : ContDiff ℝ ∞ (farTurn δ) :=
  contDiff_iff_contDiffAt.2 fun z => by
  rcases lt_or_ge ((2 - 2 * z.re) * (2 / δ)) 1 with h | h
  · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [(isOpen_lt ((continuous_const.sub (continuous_const.mul
      Complex.continuous_re)).mul continuous_const) continuous_const).mem_nhds h] with w hw
    rw [farTurn, smoothTransition.zero_of_nonpos
      (by linarith [show (2 - 2 * w.re) * (2 / δ) < 1 from hw]), zero_mul]
  · have hre : z.re ≠ 1 := fun e => by norm_num [e] at h
    exact (smoothTransition.contDiff.contDiffAt.comp z (((contDiffAt_const.sub
      (contDiffAt_const.mul Complex.reCLM.contDiff.contDiffAt)).mul contDiffAt_const).sub
      contDiffAt_const)).mul (contDiffAt_sheetTurn hre)

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N]

/-- A band of short orbits about the level `G = 0` of `U`, adapted to the integer levels of
`Θ`. -/
structure CrossingBand (U : Set N) (G Θ : N → ℝ) where
  /-- The flow. -/
  flow : ℝ → N → N
  /-- Its field. -/
  field : N → EuclideanSpace ℝ (Fin 3)
  /-- The band. -/
  band : Set N
  /-- The radius of the band. -/
  radius : ℝ
  /-- So near an integer `Θ` is constant along the orbits. -/
  margin : ℝ
  isFlowOf : IsFlowOf flow field
  radius_pos : 0 < radius
  margin_pos : 0 < margin
  margin_lt : margin < 1 / 4
  isOpen_band : IsOpen band
  band_subset : band ⊆ U
  mem_band : ∀ p ∈ U, G p = 0 → ∀ t, |t| < radius → flow t p ∈ band ∧ G (flow t p) = t
  abs_lt : ∀ z ∈ band, |G z| < radius
  foot_mem : ∀ z ∈ band, levelFoot flow G z ∈ U ∧ G (levelFoot flow G z) = 0
  field_fst : ∀ z ∈ band, mfderiv (𝓡 3) 𝓘(ℝ, ℝ) G z (field z) = (1 : ℝ)
  field_snd : ∀ z ∈ band, ∀ n : ℤ, |Θ (levelFoot flow G z) + n| < margin →
    mfderiv (𝓡 3) 𝓘(ℝ, ℝ) Θ z (field z) = (0 : ℝ)
  eq_of_small : ∀ z ∈ band, ∀ n : ℤ, |Θ (levelFoot flow G z) + n| < margin →
    Θ z = Θ (levelFoot flow G z)
  same_sign : ∀ z ∈ band, ∀ n : ℤ, margin ≤ |Θ (levelFoot flow G z) + n| →
    0 < (Θ z + n) * (Θ (levelFoot flow G z) + n)
  half_margin_le : ∀ z ∈ band, ∀ n : ℤ, margin ≤ |Θ (levelFoot flow G z) + n| →
    margin / 2 ≤ |Θ z + n|

namespace CrossingBand

variable {U : Set N} {G Θ : N → ℝ} (b : CrossingBand U G Θ)

/-- The foot of a point of the band. -/
def foot (z : N) : N := levelFoot b.flow G z

theorem flow_foot (z : N) : b.flow (G z) (b.foot z) = z := by
  show b.flow (G z) (b.flow (-G z) z) = z
  rw [← b.isFlowOf.map_add, add_neg_cancel, b.isFlowOf.map_zero]

theorem foot_flow {p : N} (hp : p ∈ U) (h0 : G p = 0) {t : ℝ} (ht : |t| < b.radius) :
    b.foot (b.flow t p) = p := by
  show b.flow (-G (b.flow t p)) (b.flow t p) = p
  rw [(b.mem_band p hp h0 t ht).2, ← b.isFlowOf.map_add, neg_add_cancel, b.isFlowOf.map_zero]

theorem mem_band_zero {p : N} (hp : p ∈ U) (h0 : G p = 0) : p ∈ b.band ∧ b.foot p = p := by
  have hr : |(0 : ℝ)| < b.radius := by simpa using b.radius_pos
  have h := (b.mem_band p hp h0 0 hr).1
  rw [b.isFlowOf.map_zero] at h
  exact ⟨h, by simpa [b.isFlowOf.map_zero] using b.foot_flow hp h0 hr⟩

/-- The graph of a time over a part of the level. -/
theorem image_graph {P : Set N} (hP : ∀ p ∈ P, p ∈ U ∧ G p = 0) {τ : N → ℝ}
    (hτ : ∀ p ∈ P, |τ p| < b.radius) :
    (fun p => b.flow (τ p) p) '' P = {z | z ∈ b.band ∧ b.foot z ∈ P ∧ G z = τ (b.foot z)} := by
  ext z
  constructor
  · rintro ⟨p, hp, rfl⟩
    obtain ⟨h1, h2⟩ := b.mem_band p (hP p hp).1 (hP p hp).2 _ (hτ p hp)
    have hf := b.foot_flow (hP p hp).1 (hP p hp).2 (hτ p hp)
    exact ⟨h1, hf.symm ▸ hp, by rw [hf, h2]⟩
  · rintro ⟨-, hp, hz⟩
    exact ⟨_, hp, by show b.flow (τ (b.foot z)) (b.foot z) = z; rw [← hz, b.flow_foot]⟩

theorem injOn_graph {P : Set N} (hP : ∀ p ∈ P, p ∈ U ∧ G p = 0) {τ : N → ℝ}
    (hτ : ∀ p ∈ P, |τ p| < b.radius) : InjOn (fun p => b.flow (τ p) p) P := fun p hp q hq h => by
  rw [← b.foot_flow (hP p hp).1 (hP p hp).2 (hτ p hp),
    ← b.foot_flow (hP q hq).1 (hP q hq).2 (hτ q hq)]
  exact congrArg b.foot h

theorem continuousOn_graph {P : Set N} {τ : N → ℝ} (hτ : ContinuousOn τ P) :
    ContinuousOn (fun p => b.flow (τ p) p) P :=
  b.isFlowOf.contMDiff.continuous.comp_continuousOn (hτ.prodMk continuousOn_id)

/-- A graph over a compact part of the level is a copy of it. -/
theorem nonempty_homeomorph_graph [T2Space N] {P : Set N} (hPc : IsCompact P)
    (hP : ∀ p ∈ P, p ∈ U ∧ G p = 0) {τ : N → ℝ} (hτc : ContinuousOn τ P)
    (hτ : ∀ p ∈ P, |τ p| < b.radius) :
    Nonempty (↥{z | z ∈ b.band ∧ b.foot z ∈ P ∧ G z = τ (b.foot z)} ≃ₜ P) := by
  have := isCompact_iff_compactSpace.1 hPc
  rw [← b.image_graph hP hτ]
  let e := Equiv.Set.imageOfInjOn _ P (b.injOn_graph hP hτ)
  have he : Continuous e :=
    (continuousOn_iff_continuous_domRestrict.1 (b.continuousOn_graph hτc)).subtype_mk _
  exact ⟨(he.homeoOfEquivCompactToT2 (f := e)).symm⟩

/-- Where `Θ` is near an integer and regular, it is transversal to `G`. -/
theorem surjective_pair {z : N} (hz : z ∈ b.band) {n : ℤ} (hn : |Θ (b.foot z) + n| < b.margin)
    (hG : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) G z) (hΘ : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) Θ z)
    (hd : mfderiv (𝓡 3) 𝓘(ℝ, ℝ) Θ z ≠ 0) :
    Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun y => (G y, Θ y)) z) := by
  intro w
  let A : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := mfderiv (𝓡 3) 𝓘(ℝ, ℝ) G z
  let B : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := mfderiv (𝓡 3) 𝓘(ℝ, ℝ) Θ z
  obtain ⟨v, hv⟩ := surjective_mfderiv_of_ne_zero hd (show ℝ × ℝ from w).2
  let v' : EuclideanSpace ℝ (Fin 3) := v
  let X : EuclideanSpace ℝ (Fin 3) := b.field z
  refine ⟨(((show ℝ × ℝ from w).1 - A v') • X + v' : EuclideanSpace ℝ (Fin 3)),
    (mfderiv_pair_apply hG hΘ _).trans (Prod.ext ?_ ?_)⟩
  · show A (_ • X + v') = _
    rw [map_add, map_smul, show A X = 1 from b.field_fst z hz, smul_eq_mul, mul_one,
      sub_add_cancel]
  · show B (_ • X + v') = _
    rw [map_add, map_smul, show B X = 0 from b.field_snd z hz n hn, smul_zero, zero_add]
    exact hv

end CrossingBand

variable [T2Space N] [SigmaCompactSpace N]

/-- The band exists. -/
theorem nonempty_crossingBand {U : Set N} {G Θ : N → ℝ} (hU : IsOpen U)
    (hG : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ G) (hΘ : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ Θ)
    (hR : IsCompact {x | x ∈ U ∧ G x = 0})
    (hreg : ∀ x ∈ U, G x = 0 → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) G x ≠ 0)
    (htr : ∀ x ∈ U, G x = 0 → ∀ n : ℤ, Θ x = n →
      Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun y => (G y, Θ y)) x)) :
    Nonempty (CrossingBand U G Θ) := by
  set K : Set N := {x | x ∈ U ∧ G x = 0}
  set Ω : Set N := interior
    {x | Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun y => (G y, Θ y)) x)}
  set c : N → ℝ := fun x => cos (2 * π * Θ x)
  have hc : Continuous c := continuous_cos.comp (continuous_const.mul hΘ.continuous)
  have hΩ : ∀ x ∈ K, c x = 1 → x ∈ Ω := fun x hx h1 => by
    obtain ⟨n, hn⟩ := (cos_eq_one_iff _).1 h1
    exact mem_interior_iff_mem_nhds.2 (eventually_surjective_mfderiv (hG.prodMk_space hΘ)
      (htr x hx.1 hx.2 n (mul_right_cancel₀ two_pi_pos.ne' (by linarith))))
  obtain ⟨m, hm, hm4, hmΩ⟩ : ∃ m > 0, m < 1 / 4 ∧
      ∀ x ∈ K, cos (2 * π * (2 * m)) ≤ c x → x ∈ Ω := by
    obtain ⟨M, hM, hMle⟩ : ∃ M < (1 : ℝ), ∀ x ∈ K \ Ω, c x ≤ M := by
      rcases (K \ Ω).eq_empty_or_nonempty with he | hne
      · exact ⟨0, one_pos, fun x hx => absurd (he.subset hx) (notMem_empty x)⟩
      obtain ⟨y, hy, hmax⟩ :=
        (hR.diff isOpen_interior).exists_isMaxOn hne hc.continuousOn
      exact ⟨c y, lt_of_le_of_ne (cos_le_one _) fun h => hy.2 (hΩ y hy.1 h),
        fun x hx => isMaxOn_iff.1 hmax x hx⟩
    have hev : ∀ᶠ m in 𝓝[>] (0 : ℝ), M < cos (2 * π * (2 * m)) ∧ m < 1 / 4 := by
      refine nhdsWithin_le_nhds (((show Continuous fun m : ℝ => cos (2 * π * (2 * m)) by
        fun_prop).tendsto 0).eventually (eventually_gt_nhds ?_) |>.and
        (eventually_lt_nhds (by norm_num)))
      simpa using hM
    obtain ⟨m, ⟨h1, h2⟩, h3⟩ := (hev.and self_mem_nhdsWithin).exists
    exact ⟨m, h3, h2, fun x hx hle => by_contra fun h => by linarith [hMle x ⟨hx, h⟩]⟩
  obtain ⟨Φ, X, V, hΦ, hV, hKV, hGX, hΘX⟩ := exists_crossing_flow hG hΘ hR
    (C := {x | cos (2 * π * (2 * m)) ≤ c x}) (isClosed_le continuous_const hc)
    (fun x hx => hreg x hx.1 hx.2) fun x hx => interior_subset (hmΩ x hx.1 hx.2)
  have hnearC : ∀ (x : N) (n : ℤ), |Θ x + n| ≤ 2 * m → cos (2 * π * (2 * m)) ≤ c x := by
    intro x n h
    have he : c x = cos (2 * π * |Θ x + n|) := by
      rw [show (2 * π * |Θ x + n| : ℝ) = |2 * π * (Θ x + n)| by
        rw [abs_mul, abs_of_pos two_pi_pos], cos_abs, mul_add,
        show (2 * π * n : ℝ) = n * (2 * π) by ring, cos_add_int_mul_two_pi]
    rw [he]
    exact cos_le_cos_of_nonneg_of_le_pi (by positivity) (by nlinarith [pi_pos]) (by gcongr)
  obtain ⟨V₁, ε₀, hV₁, hKV₁, hε₀, hlin⟩ := exists_radius_flow hΦ hG hR (hV.inter hU)
    (subset_inter hKV fun x hx => hx.1) fun y hy => hGX y hy.1
  obtain ⟨ε₁, hε₁, hshort⟩ := exists_pos_forall_abs_le ((eventually_forall_mem_flow hΦ hR hV₁
    hKV₁).and (eventually_forall_abs_sub_lt hΦ hR hΘ.continuous (half_pos hm)))
  set ε := min ε₀ ε₁
  have hε : 0 < ε := lt_min hε₀ hε₁
  set r := levelFoot Φ G
  have hconst : ∀ p ∈ K, ∀ n : ℤ, ∀ t, |t| ≤ ε →
      (|Θ p + n| < m → Θ (Φ t p) = Θ p) ∧
      (m ≤ |Θ p + n| → 0 < (Θ (Φ t p) + n) * (Θ p + n) ∧ m / 2 ≤ |Θ (Φ t p) + n|) := by
    intro p hp n t ht
    have hnear : ∀ s, |s| ≤ |t| → Φ s p ∈ V ∧ |Θ (Φ s p) - Θ p| < m / 2 := fun s hs =>
      ⟨(hlin p (hKV₁ hp) s ((hs.trans ht).trans (min_le_left _ _))).1.1,
        (hshort s ((hs.trans ht).trans (min_le_right _ _))).2 p hp⟩
    refine ⟨fun hsmall => ?_, fun hbig => ?_⟩
    · simpa using hΦ.apply_eq_add_mul hΘ (c := 0) fun s hs => by
        obtain ⟨hs1, hs2⟩ := hnear s (abs_le_abs_of_mem_uIcc_zero hs)
        refine hΘX _ hs1 (hnearC _ n ?_)
        have h3 : |Θ (Φ s p) + n| ≤ |Θ (Φ s p) - Θ p| + |Θ p + n| :=
          (congrArg abs (by ring : Θ (Φ s p) + n = (Θ (Φ s p) - Θ p) + (Θ p + n))).trans_le
            (abs_add_le _ _)
        linarith
    · have h2 := abs_lt.1 (hnear t le_rfl).2
      rcases le_abs'.1 hbig with h | h
      · exact ⟨mul_pos_of_neg_of_neg (by linarith) (by linarith), le_abs'.2 (Or.inl (by linarith))⟩
      · exact ⟨mul_pos (by linarith) (by linarith), le_abs'.2 (Or.inr (by linarith))⟩
  set B : Set N := V₁ ∩ {z | |G z| < ε} ∩ r ⁻¹' U
  have hr : Continuous r :=
    hΦ.contMDiff.continuous.comp (hG.continuous.neg.prodMk continuous_id)
  have hB : IsOpen B := (hV₁.inter (isOpen_lt hG.continuous.abs continuous_const)).inter
    (hU.preimage hr)
  have hfoot : ∀ z ∈ B, G (r z) = 0 ∧ Φ (G z) (r z) = z := fun z hz =>
    ⟨by rw [show r z = Φ (-G z) z from rfl, (hlin z hz.1.1 (-G z) (by
        rw [abs_neg]; exact hz.1.2.le.trans (min_le_left _ _))).2, add_neg_cancel], by
      show Φ (G z) (Φ (-G z) z) = z
      rw [← hΦ.map_add, add_neg_cancel, hΦ.map_zero]⟩
  have hBV : ∀ z ∈ B, z ∈ V ∩ U := fun z hz => by
    have := (hlin z hz.1.1 0 (by simp [hε₀.le])).1
    rwa [hΦ.map_zero] at this
  have heq : ∀ z ∈ B, ∀ n : ℤ, |Θ (r z) + n| < m → Θ z = Θ (r z) := fun z hz n hs => by
    obtain ⟨h0, he⟩ := hfoot z hz
    conv_lhs => rw [← he]
    exact (hconst _ ⟨hz.2, h0⟩ n _ hz.1.2.le).1 hs
  refine ⟨⟨Φ, X, B, ε, m, hΦ, hε, hm, hm4, hB, fun z hz => (hBV z hz).2,
    fun p hp h0 t ht => ?_, fun z hz => hz.1.2, fun z hz => ⟨hz.2, (hfoot z hz).1⟩,
    fun z hz => hGX z (hBV z hz).1, fun z hz n hs => ?_, heq, fun z hz n hs => ?_,
    fun z hz n hs => ?_⟩⟩
  · have hGt : G (Φ t p) = t := by
      rw [(hlin p (hKV₁ ⟨hp, h0⟩) t (ht.le.trans (min_le_left _ _))).2, h0, zero_add]
    refine ⟨⟨⟨(hshort t (ht.le.trans (min_le_right _ _))).1 p ⟨hp, h0⟩,
      show |G (Φ t p)| < ε by rwa [hGt]⟩, ?_⟩, hGt⟩
    show Φ (-G (Φ t p)) (Φ t p) ∈ U
    rwa [hGt, ← hΦ.map_add, neg_add_cancel, hΦ.map_zero]
  · refine hΘX z (hBV z hz).1 (hnearC z n ?_)
    rw [heq z hz n hs]
    exact le_trans hs.le (by linarith)
  · obtain ⟨h0, he⟩ := hfoot z hz
    have := ((hconst _ ⟨hz.2, h0⟩ n _ hz.1.2.le).2 hs).1
    rwa [he] at this
  · obtain ⟨h0, he⟩ := hfoot z hz
    have := ((hconst _ ⟨hz.2, h0⟩ n _ hz.1.2.le).2 hs).2
    rwa [he] at this

omit [IsManifold (𝓡 3) ∞ N] [T2Space N] [SigmaCompactSpace N] in
/-- An open set about a sheet contains a slab about it. -/
theorem IsCircleSheet.exists_width {φ : N → ℂ} [CompactSpace N] (hφ : IsCircleSheet φ)
    {O : Set N} (hO : IsOpen O) (hRO : ∀ x, φ x = 1 → x ∈ O) :
    ∃ δ > 0, ∀ x, Complex.normSq (φ x - 1) ≤ δ → x ∈ O := by
  have hn : Continuous fun x => Complex.normSq (φ x - 1) :=
    Complex.continuous_normSq.comp (hφ.contMDiff.continuous.sub continuous_const)
  rcases Oᶜ.eq_empty_or_nonempty with he | hne
  · exact ⟨1, one_pos, fun x _ => by_contra fun h => he.subset h⟩
  obtain ⟨y, hy, hmin⟩ := hO.isClosed_compl.isCompact.exists_isMinOn hne hn.continuousOn
  have hpos : 0 < Complex.normSq (φ y - 1) :=
    Complex.normSq_pos.2 (sub_ne_zero.2 fun h => hy (hRO y h))
  exact ⟨_, half_pos hpos, fun x hx => by_contra fun h => by
    linarith [isMinOn_iff.1 hmin x h]⟩

end Canon.Sutured

end
