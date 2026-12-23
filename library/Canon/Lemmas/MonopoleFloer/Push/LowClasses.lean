/-
Critical classes of low degree near low hills.
-/
import Canon.Lemmas.MonopoleFloer.Levels.CheckPart
import Canon.Lemmas.MonopoleFloer.Levels.LowClasses
import Canon.Lemmas.MonopoleFloer.Limits.HillFamily
import Canon.Lemmas.MonopoleFloer.Lines.HillData
import Canon.Lemmas.MonopoleFloer.Push.Entries
import Canon.Lemmas.MonopoleFloer.Push.EqualLifts
import Canon.Lemmas.MonopoleFloer.Push.Perturbation

/-!
# Critical classes of low degree near low hills

Suppose that the first Chern class is torsion and that the reducible critical points of a datum have
large degrees.  Then the critical classes of low degree of the data with a low hill are those of the
datum without the hill: the unstable reducible critical points do not meet the hill, and the lifts
of the stable ones have large degrees.

## Main result

* `FurtherProofs.MonopoleKnot.SliceDatum.Push.exists_isLowPart`
-/

open scoped Manifold ContDiff Topology
open Set Manifold Filter MonopoleFloer MeasureTheory
open FarTopology.InstantonClosed (zero_mem_symmOps)

noncomputable section

namespace FurtherProofs.MonopoleKnot

namespace SliceDatum

variable {D : SliceDatum} {p : D.Slice} {k : ℝ → ℝ} {C K : ℝ}

/-- **Values near small hills** tend to those without hills. -/
theorem Push.eventually_abs_value_sub_lt {σ : BlownUp D.Slice → ℂ} (hk : IsHillProfile k C K)
    (P : D.Push p σ k) {x : MonopoleFloer.Field D.Slice} (hx : IsSmoothField x) {ε : ℝ}
    (hε : 0 < ε) : ∀ᶠ n in atTop, ∀ j, |(P.datum n).value x j - D.value x j| < ε := by
  have he := D.isLocalFrameOn
  have h := P.tendsToPerturbation hk
  obtain ⟨A, hA⟩ := P.family.exists_fieldNorm_le
  obtain ⟨B, hB⟩ := h.exists_fieldNorm_radialTerm_le
  set r : ℕ → ℝ := fun n => |A| * ‖P.small n‖ + |B| * P.radius n
  have hr0 (n : ℕ) : 0 ≤ r n :=
    add_nonneg (by positivity) (mul_nonneg (abs_nonneg B) (P.isPush.pos n).le)
  have hr : Tendsto r atTop (𝓝 0) := by
    simpa using (P.tendsto_small.norm.const_mul |A|).add (P.isPush.tendsto.const_mul |B|)
  have h1 : Tendsto (fun n => r n * (fieldNorm D.frame 0 x + 1) * fieldNorm D.frame 0 x) atTop
      (𝓝 0) := by
    simpa using (hr.mul_const (fieldNorm D.frame 0 x + 1)).mul_const (fieldNorm D.frame 0 x)
  filter_upwards [h1.eventually_lt_const hε] with n hn j
  refine (abs_value_perturb_sub_le (P.isTame n) (hr0 n) (fun x hx => ?_) hx j).trans_lt hn
  have h2 := isSmoothField_apply (P.family.isTame (P.small n)).smooth hx
  have h3 : IsSmoothField (radialTerm D.frame (fun x => k (x / P.radius n ^ 2)) x) :=
    isSmoothField_apply (isSmoothMap_radialTerm he (κ := fun x => k (x / P.radius n ^ 2))
      (hk.contDiff.comp (contDiff_id.div_const _))) hx
  have h4 : (P.hill n + P.family.map (P.small n)) x - D.perturbation x =
      P.family.map (P.small n) x + radialTerm D.frame (fun x => k (x / P.radius n ^ 2)) x := by
    rw [show P.hill n + P.family.map (P.small n) = _ from h.eq_add n]
    simp only [Pi.add_apply]
    abel
  rw [h4]
  have h5 : 0 ≤ √(∫ y, ‖x.2 y‖ ^ 2 ∂frameVolume D.frame) := Real.sqrt_nonneg _
  refine (fieldNorm_add_le he 0 h2 h3).trans ((add_le_add (hA _ x hx) (hB n x)).trans ?_)
  rw [add_mul]
  refine add_le_add (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self A)
    (norm_nonneg _)) (by positivity)) ((mul_le_mul_of_nonneg_right (le_abs_self B)
      (P.isPush.pos n).le).trans (le_mul_of_one_le_right ?_ (by linarith)))
  exact mul_nonneg (abs_nonneg B) (P.isPush.pos n).le

/-- If a datum is regular in degrees up to `m`, then its reducible classes have larger degrees. -/
theorem IsRegular.lt_degree {m k₀ : ℤ} (hr : (D.upTo m).IsRegular)
    (hf : HasFlatConnection D.isLocalFrameOn D.field) (hk₀ : D.HasFlow 0 k₀) {a : D.BlownUpClass}
    (ha : a ∉ irreducibleClasses _ _ _) : m < D.degree a + k₀ := by
  by_contra! h
  obtain ⟨c, hc⟩ : ∃ c, a.IsRepresentedBy _ _ _ c := ⟨_, (Quot.out a).2, Quot.out_eq a⟩
  have h0 : c.radius = 0 := (hc.1.1.2.1.eq_or_lt.resolve_right fun h0 => ha ⟨c, hc, h0⟩).symm
  refine hr.spinor_ne_zero (x := c.blowDown) ⟨_, const_mem_gaugeGroup norm_one, _, h, ?_⟩
    (isStationary_blowDown D.contMDiff_field D.field_ne_zero D.isTame hc.1) ?_
  · rw [gaugeField_one]
    exact hasDegree_blowDown hf hk₀ hc
  · change c.radius • c.spinor = 0
    rw [h0, zero_smul]

/-- An irreducible critical point represents the first lifts of its class. -/
theorem Push.IsFirstLift.eventually_isRepresentedBy {σ : BlownUp D.Slice → ℂ} {P : D.Push p σ k}
    (ha : IsAdmissiblePerturbation D.isLocalFrameOn D.field D.perturbation) (hk : D.IsHillFor 0 k)
    {x : ∀ n, (P.datum n).BlownUpClass} {a : D.BlownUpClass} (hx : P.IsFirstLift x a)
    {c : BlownUp D.Slice} (hc : a.IsRepresentedBy _ _ _ c) (hr : 0 < c.radius) :
    ∀ᶠ n in atTop, (x n).IsRepresentedBy _ _ _ c := by
  obtain ⟨C, K, -, -, hk'⟩ := hk.exists_isHillProfile
  have hcP (n : ℕ) : IsCriticalPoint D.isLocalFrameOn D.field (P.datum n).perturbation c :=
    (P.isCriticalPoint_iff n c).2 (P.isCriticalPoint_hill hk' hc.1 n)
  let y (n : ℕ) : (P.datum n).BlownUpClass := Quot.mk _ ⟨c, hcP n⟩
  have hy (n : ℕ) : (y n).IsRepresentedBy _ _ _ c := ⟨hcP n, rfl⟩
  have h1 : P.IsLiftIn (Ici (1 / 2)) y a := by
    refine ⟨fun _ => c, c, hc, tendsToPair_const (he := D.isLocalFrameOn) hc.1.1.1, ?_⟩
    filter_upwards [P.isPush.tendsto.eventually_lt_const hr] with n hn
    have := P.isPush.pos n
    refine ⟨hy n, ?_⟩
    rw [mem_Ici, le_div_iff₀ (pow_pos this 2)]
    nlinarith
  have h2 : a ∉ stableClasses _ _ _ := fun ⟨c', hc', hr', _⟩ =>
    hr.ne' ((hc'.rate_eq D.contMDiff_field D.field_ne_zero D.isTame hc).1.trans hr')
  rw [Push.IsFirstLift, if_neg h2] at hx
  exact ((hx.mono Ioi_subset_Ici_self).eventually_eq ha hk (.inr rfl) h1).mono
    fun n hn => hn ▸ hy n

/-- **The complex near a low hill** is that of the datum without the hill in low degrees. -/
theorem Push.exists_isLowPart (hf : HasFlatConnection D.isLocalFrameOn D.field)
    (ha : IsAdmissiblePerturbation D.isLocalFrameOn D.field D.perturbation) {m : ℤ}
    (hr : (D.upTo m).IsRegular) (d : D.OrientationData) (hk : D.IsHillFor 0 k)
    (hU : ∀ c, IsCriticalPoint D.isLocalFrameOn D.field D.perturbation c → c.radius = 0 →
      rate D.isLocalFrameOn D.field D.perturbation c ∉ Ioo (-k (1 / 2)) 0)
    {σ : BlownUp D.Slice → ℂ}
    (hσ : IsGenericSection D.isLocalFrameOn D.field D.perturbation p σ)
    (P : D.Push p σ k) {η : ℝ} (hη : 0 < η) :
    ∃ (d' : ∀ n, (P.datum n).OrientationData)
      (f : ∀ n, (D.upTo m).CriticalClass → (P.datum n).BlownUpClass),
      (∀ᶠ n in atTop, ∀ {R L : ℝ} {A : Set (P.datum n).BlownUpClass} (h : P.IsClosedRange R L A),
        0 ≤ R → ∃ i, (∀ a, (i a).1 = f n a) ∧
          (hr.counted d).IsLowPart (h.counted (d' n)) m η i) ∧
      ∀ {p' : D.Slice}
        (τ : {τ // IsGenericSection D.isLocalFrameOn D.field D.perturbation p' τ}),
        ∃ τ' : ∀ n, {τ // IsGenericSection (P.datum n).isLocalFrameOn (P.datum n).field
            (P.datum n).perturbation p' τ},
          ∀ᶠ n in atTop, ∀ a b, integralCut (d' n) (τ' n) (f n a) (f n b) =
            integralCut d τ a.1 b.1 := by
  obtain ⟨C, K, -, -, hk'⟩ := hk.exists_isHillProfile
  obtain ⟨Q, i, j, hQ, hQ', hall⟩ := P.exists_isLiftFamily ha hk
  obtain ⟨deg, hdeg, hlift⟩ := exists_isDegree_lifts hf ha
  have hdeg' := degree_le_of_isFirstLift hf ha fun P x a hk h => (hlift P x a hk).1 h
  obtain ⟨k₀, hk₀⟩ : ∃ k₀, D.HasFlow 0 k₀ := exists_hasFlow zero_mem_symmOps
  obtain ⟨d', hd⟩ := Push.exists_forall_isOriented ha hk d hQ
  have hrate {a : D.BlownUpClass} {c c' : BlownUp D.Slice} (h : a.IsRepresentedBy _ _ _ c)
      (h' : a.IsRepresentedBy _ _ _ c') := h.rate_eq D.contMDiff_field D.field_ne_zero D.isTame h'
  have hQU {a : D.BlownUpClass} (haQ : a ∈ Q) : a ∉ unstableClasses _ _ _ := by
    rintro ⟨c, hc, h0, h1⟩
    obtain ⟨c', hc', h2⟩ := (hQ' a).1 haQ
    obtain ⟨h3, h4⟩ := hrate hc hc'
    exact hU c hc.1 h0 ⟨h4 ▸ (h2 (h3.trans h0)).1, h1⟩
  have hO {a : D.BlownUpClass} (h : a ∈ irreducibleClasses _ _ _) : a ∈ Q :=
    let ⟨c, hc, h0⟩ := h
    (hQ' a).2 ⟨c, hc, fun h => absurd h h0.ne'⟩
  let r (a : D.BlownUpClass) : BlownUp D.Slice := (Quot.out a).1
  have hr' (a : D.BlownUpClass) : a.IsRepresentedBy _ _ _ (r a) := ⟨(Quot.out a).2, Quot.out_eq a⟩
  have hpos {a : D.BlownUpClass} (h : a ∈ irreducibleClasses _ _ _) : 0 < (r a).radius :=
    let ⟨c, hc, h0⟩ := h
    h0.trans_eq (hrate (hr' a) hc).1
  have hS {a : D.BlownUpClass} (haQ : a ∈ Q) (h : a ∉ irreducibleClasses _ _ _) :
      a ∈ stableClasses _ _ _ := by
    have h0 : (r a).radius = 0 :=
      ((hr' a).1.1.2.1.eq_or_lt.resolve_right fun h0 => h ⟨_, hr' a, h0⟩).symm
    rcases ((ha.1 _ (hr' a).1).rate_ne_zero D.contMDiff_field D.field_ne_zero D.isTame
      h0).lt_or_gt with h1 | h1
    · exact absurd ⟨_, hr' a, h0, h1⟩ (hQU haQ)
    · exact ⟨_, hr' a, h0, h1⟩
  have h1 : ∀ᶠ n in atTop, ∀ a ∈ Q, (P.datum n).degree (i n a) = deg a :=
    hQ.finite.eventually_all.2 fun a haQ => (hlift P _ a hk).1 (hQ.isFirstLift haQ)
  have h2 : ∀ᶠ n in atTop, ∀ a ∈ Q, a ∈ irreducibleClasses _ _ _ →
      (i n a).IsRepresentedBy _ _ _ (r a) :=
    hQ.finite.eventually_all.2 fun a haQ => by
      by_cases h : a ∈ irreducibleClasses _ _ _
      · exact ((hQ.isFirstLift haQ).eventually_isRepresentedBy ha hk (hr' a) (hpos h)).mono
          fun n hn _ => hn
      · exact .of_forall fun n h' => absurd h' h
  have h3 : ∀ᶠ n in atTop, ∀ a ∈ Q, ∀ l,
      |(P.datum n).value (r a).blowDown l - D.value (r a).blowDown l| < η :=
    hQ.finite.eventually_all.2 fun a haQ =>
      P.eventually_abs_value_sub_lt hk' (isSmoothField_blowDown (hr' a).1.1.1) hη
  have h4 {p' : D.Slice}
      (τ : {τ // IsGenericSection D.isLocalFrameOn D.field D.perturbation p' τ}) :
      ∃ τ' : ∀ n, {τ // IsGenericSection (P.datum n).isLocalFrameOn (P.datum n).field
          (P.datum n).perturbation p' τ},
        ∀ᶠ n in atTop, ∀ a ∈ Q, ∀ b ∈ Q,
          a ∈ irreducibleClasses _ _ _ → b ∈ irreducibleClasses _ _ _ →
          integralRigid (d' n) (i n a) (i n b) = integralRigid d a b ∧
          integralCut (d' n) (τ' n) (i n a) (i n b) = integralCut d τ a b := by
    obtain ⟨S, κ, hS, h0, hκ, hP⟩ := P.exists_sections τ.2
    refine ⟨fun n => ⟨_, hP n⟩, ?_⟩
    let P' := P.withSections hS h0 hκ hP
    have hd' : P'.IsOriented d d' Q i j := hd τ.2 hS h0 hκ hP
    refine hQ.finite.eventually_all.2 fun a haQ => hQ.finite.eventually_all.2 fun b hbQ => ?_
    by_cases h : a ∈ irreducibleClasses _ _ _
    · exact (Push.eventually_entries_eq (P := P') hf ha τ.2 hk hdeg hd' haQ hbQ
          ((hlift P _ a hk).1 (hQ.isFirstLift haQ)) ((disjoint_classes D).1.notMem_of_mem_left h)
          (hQU hbQ) (hQ.isFirstLift haQ) (hQ.isFirstLift hbQ)
          ((hlift P _ b hk).1 (hQ.isFirstLift hbQ))).mono fun n hn _ _ => hn
    · exact .of_forall fun n h' => absurd h' h
  have hmem (a : (D.upTo m).CriticalClass) := a.mem_irreducibleClasses
  obtain ⟨_, h4'⟩ := h4 ⟨σ, hσ⟩
  refine ⟨d', fun n a => i n a.1, ?_, fun τ => (h4 τ).imp fun τ' h5 => h5.mono fun n hn a b =>
    (hn a.1 (hO (hmem a)) b.1 (hO (hmem b)) (hmem a) (hmem b)).2⟩
  filter_upwards [h1, h2, h3, h4', hall, hQ.eventually_injOn] with n h1 h2 h3 h4 hall hinj R L A h
    hR
  have hA : A ⊆ irreducibleClasses (P.datum n).isLocalFrameOn (P.datum n).field
      (P.datum n).perturbation := fun x hx =>
    let ⟨c, hc, hr⟩ := (h.isRange x).2 hx
    ⟨c, hc, (half_pos (P.isPush.pos n)).trans_le hr⟩
  have hmemA {a : D.BlownUpClass} (haO : a ∈ irreducibleClasses _ _ _) : i n a ∈ A := by
    refine (h.isRange _).1 ⟨r a, h2 a (hO haO) haO, ?_, ?_⟩
    · linarith [P.isPush.pos n, P.radius_le n _ (hr' a).1 (hpos haO)]
    · have h5 : rate D.isLocalFrameOn D.field D.perturbation (r a) * (r a).radius = 0 :=
        congrArg (fun v => v.2.1) (hr' a).1.2
      exact ((mul_eq_zero.1 h5).resolve_right (hpos haO).ne').trans_le hR
  let N' := h.counted (d' n)
  let f (a : (D.upTo m).CriticalClass) : N'.CriticalClass :=
    ⟨i n a.1, (exists_isRepresentedBy_iff hA).2 (hmemA (hmem a))⟩
  have hf1 (a : (D.upTo m).CriticalClass) : a.IsRepresentedBy (r a.1).blowDown :=
    a.isRepresentedBy_blowDown (hr' a.1)
  have hf2 (a : (D.upTo m).CriticalClass) : (f a).IsRepresentedBy (r a.1).blowDown :=
    (f a).isRepresentedBy_blowDown (h2 a.1 (hO (hmem a)) (hmem a))
  have hd1 (a : (D.upTo m).CriticalClass) : D.HasDegree (r a.1).blowDown (D.degree a.1 + k₀) :=
    hasDegree_of_isRepresentedBy hf hk₀ (hf1 a)
  have hd2 (a : (D.upTo m).CriticalClass) :
      (P.datum n).HasDegree (r a.1).blowDown (D.degree a.1 + k₀) := by
    have h5 := hasDegree_of_isRepresentedBy (D := P.datum n) hf hk₀ (hf2 a)
    rwa [show (P.datum n).degree (f a).1 = D.degree a.1 from (h1 a.1 (hO (hmem a))).trans
      ((hdeg' a.1).1 (hmem a))] at h5
  have hv (a : (D.upTo m).CriticalClass) :
      (P.datum n).value (r a.1).blowDown 0 ≤ D.value (r a.1).blowDown 0 + η ∧
        D.value (r a.1).blowDown 0 ≤ (P.datum n).value (r a.1).blowDown 0 + η := by
    have h5 := abs_lt.1 (h3 a.1 (hO (hmem a)) 0)
    constructor <;> linarith
  refine ⟨f, fun a => rfl, fun a b hab => Subtype.ext (hinj.1 (hO (hmem a)) (hO (hmem b))
    (congrArg (fun a => a.1) hab)), fun {b y l} hy hl hlm => ?_, fun a => ?_, fun a => ?_,
      fun a => ?_, fun a b => (h4 a.1 (hO (hmem a)) b.1 (hO (hmem b)) (hmem a) (hmem b)).1⟩
  · have h6 : (P.datum n).degree b.1 + k₀ = l :=
      (hasDegree_of_isRepresentedBy (D := P.datum n) hf hk₀ hy).eq hl
    obtain ⟨a, haQ, hab⟩ | ⟨a, haQ, -⟩ := hall b.1
      ((h.isRange _).2 ((exists_isRepresentedBy_iff hA).1 b.2))
    · rw [← hab, h1 a haQ] at h6
      by_cases haO : a ∈ irreducibleClasses _ _ _
      · refine ⟨⟨a, (exists_mem_allowed_iff hf hk₀ haO).2 ?_⟩, Subtype.ext hab⟩
        rw [← (hdeg' a).1 haO]
        omega
      · have h7 := hr.lt_degree hf hk₀ haO
        have h8 := (hdeg' a).2 (hS haQ haO)
        omega
    · exact absurd haQ.2 (hQU haQ.1)
  · exact ⟨_, _, hf2 a, hd2 a, (exists_mem_allowed_iff hf hk₀ (hmem a)).1 a.2⟩
  · exact ⟨⟨_, (hf1 a).isGenerator⟩, ⟨_, (hf2 a).isGenerator⟩, _,
      (Monopole.isRepresentedBy _).eq (hf1 a), (Monopole.isRepresentedBy _).eq (hf2 a), hd1 a,
      (add_zero (D.degree a.1 + k₀)).symm ▸ hd2 a,
      (hv a).1⟩
  · exact ⟨⟨_, (hf2 a).isGenerator⟩, ⟨_, (hf1 a).isGenerator⟩, _,
      (Monopole.isRepresentedBy _).eq (hf2 a), (Monopole.isRepresentedBy _).eq (hf1 a), hd2 a,
      (add_zero (D.degree a.1 + k₀)).symm ▸ hd1 a,
      (hv a).2⟩

end SliceDatum

end FurtherProofs.MonopoleKnot
