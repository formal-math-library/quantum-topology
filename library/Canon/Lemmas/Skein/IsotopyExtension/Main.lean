/-
Isotopy extension for families of annuli and Möbius bands in a three-manifold.
-/
import Canon.Lemmas.Skein.IsotopyExtension.Step
import Canon.Lemmas.Skein.IsotopyExtension.BandChart
import Canon.Lemmas.Skein.IsotopyExtension.TwistedThin
import Canon.Lemmas.Skein.SubBand

/-!
# Isotopy extension for bands

A smooth one-parameter family of families of pairwise disjoint embedded annuli and Möbius bands
in a Hausdorff three-manifold is induced by an ambient isotopy with compact support, which
carries each point of each band to the point with the same parameters
(`Skein.IsotopyCarries`); the band sets at the two ends are then ambient isotopic in the sense
of `Skein.AmbientIsotopic` (`Skein.IsotopyCarries.ambientIsotopic`).

The proof uses no flows of vector fields.  Near a time `u₀` the compact band set is covered by
finitely many charts in which the band of the time `u₀` is a plane
(`Skein.exists_bandChart`), with bump functions `ρ_c`.  The functions
`T_s = 1 - ∏_{c ∈ s} (1 - ρ_c)` on the manifold, for the finite sets `s` of charts, interpolate
between `0` and a function equal to `1` on the band set, and the bands
`x ↦ G (u₀ + v * T_s (G u₀ x)) x` change only inside one chart when one chart is added to `s`:
this is the step `Skein.isotopyCarries_step`.  The times near which the band is carried from the
time `0` form an open and closed subset of `[0, 1]`.

## Main results

* `Skein.isotopyCarries_family`: the isotopy, with the points it carries.
* `Skein.IsTwistedBandFamily.thinBand`, `Skein.isotopyCarries_thinBand`: a family of bands is
  carried to the family of thinner bands.
-/

open scoped Manifold ContDiff Topology

open Set Metric

noncomputable section

namespace Skein

open BallStandard Fibred

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [T2Space M] [IsManifold I ∞ M]

omit [IsManifold I ∞ M] in
/-- A bump function on `M` read through an injective local diffeomorphism `χ : ℝ³ → M`: a
smooth function with values in `[0, 1]` which is `1` on the image of the unit ball and `0`
outside the image of the ball of radius `2`. -/
theorem exists_contMDiff_chartBump {χ : E3 → M} (hinj : Function.Injective χ)
    (hloc : IsLocalDiffeomorph 𝓘(ℝ, E3) I ∞ χ) :
    ∃ ρ : M → ℝ, ContMDiff I 𝓘(ℝ, ℝ) ∞ ρ ∧ (∀ x, ρ x ∈ Icc (0 : ℝ) 1) ∧
      (∀ y : E3, ‖y‖ ≤ 1 → ρ (χ y) = 1) ∧ ∀ x, x ∉ χ '' closedBall 0 2 → ρ x = 0 := by
  let β : ContDiffBump (0 : E3) := ⟨1, 2, by norm_num, by norm_num⟩
  obtain ⟨ρ, hρs, hρχ, hρ0⟩ := exists_contMDiff_extend (I := I) hinj hloc (F := β) β.contDiff
    (isCompact_closedBall 0 2) (fun y hy => β.zero_of_le_dist (by
      rw [mem_closedBall, not_le] at hy
      exact hy.le))
  refine ⟨ρ, hρs, fun x => ?_, fun y hy => ?_, hρ0⟩
  · by_cases hx : x ∈ range χ
    · obtain ⟨y, rfl⟩ := hx
      rw [hρχ]
      exact ⟨β.nonneg, β.le_one⟩
    · rw [hρ0 x fun ⟨y, _, hy⟩ => hx ⟨y, hy⟩]
      exact ⟨le_refl 0, zero_le_one⟩
  · rw [hρχ]
    exact β.one_of_mem_closedBall (mem_closedBall_zero_iff.2 hy)

/-- **Isotopy extension near one time.**  For a smooth family of families of bands, the band of
a time `u₀ ∈ [0, 1]` is carried to the band of every nearby time of `[0, 1]` by an ambient
isotopy. -/
theorem eventually_isotopyCarries_family (hE : Module.finrank ℝ E = 3) {n : ℕ}
    {G : ℝ → Fin n → ℝ × ℝ → M}
    (hG : ∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) I ∞ fun p : ℝ × ℝ × ℝ => G p.1 i p.2)
    (hband : ∀ u ∈ Icc (0 : ℝ) 1, IsTwistedBandFamily I (G u)) {u₀ : ℝ}
    (hu₀ : u₀ ∈ Icc (0 : ℝ) 1) :
    ∀ᶠ v in 𝓝 (0 : ℝ), u₀ + v ∈ Icc (0 : ℝ) 1 →
      IsotopyCarries I {x : Fin n × ℝ × ℝ | |x.2.2| ≤ 1} (fun x => G u₀ x.1 x.2)
        (fun x => G (u₀ + v) x.1 x.2) := by
  classical
  have hnf := exists_mem_Ico_forall_apply_eq hG hband
  -- the closed fundamental domain
  obtain ⟨C, hCdef⟩ : ∃ C : Set (Fin n × ℝ × ℝ),
      C = (univ : Set (Fin n)) ×ˢ (Icc (0 : ℝ) (2 * Real.pi) ×ˢ Icc (-1 : ℝ) 1) := ⟨_, rfl⟩
  have hCc : IsCompact C := by
    rw [hCdef]
    exact isCompact_univ.prod (isCompact_Icc.prod isCompact_Icc)
  have hG0c : Continuous fun x : Fin n × ℝ × ℝ => G u₀ x.1 x.2 :=
    continuous_prod_of_discrete_left.2 fun i =>
      (hG i).continuous.comp (continuous_const.prodMk continuous_id)
  -- a chart and a bump function at every point of the domain
  have key : ∀ c : C, ∃ (i₀ : Fin n) (χ : E3 → M) (κ : ℝ × ℝ → ℝ × ℝ) (ρ : M → ℝ),
      Function.Injective χ ∧ IsLocalDiffeomorph 𝓘(ℝ, E3) I ∞ χ ∧ ContDiff ℝ ∞ κ ∧
      (∀ a : ℝ × ℝ, χ (planeIncl a) = G u₀ i₀ (κ a)) ∧
      (∀ (i : Fin n) (q : ℝ × ℝ), |q.2| ≤ 1 → G u₀ i q ∈ range χ →
        ∃ a : ℝ × ℝ, G u₀ i q = χ (planeIncl a) ∧
          ∀ u ∈ Icc (0 : ℝ) 1, G u i q = G u i₀ (κ a)) ∧
      ContMDiff I 𝓘(ℝ, ℝ) ∞ ρ ∧ (∀ x, ρ x ∈ Icc (0 : ℝ) 1) ∧
      (∀ x, x ∉ χ '' closedBall 0 2 → ρ x = 0) ∧ (∀ y : E3, ‖y‖ ≤ 1 → ρ (χ y) = 1) ∧
      χ 0 = G u₀ c.1.1 c.1.2 := by
    rintro ⟨⟨i, q⟩, hc⟩
    rw [hCdef] at hc
    obtain ⟨-, -, hq2⟩ := hc
    obtain ⟨q₁, hq₁, hq₁', hq₁eq⟩ := hnf i q (abs_le.2 hq2)
    obtain ⟨χ, κ, h1, h2, h3, h4, h5, h6⟩ := exists_bandChart hE hG hband hu₀ i q₁ hq₁ hq₁'
    obtain ⟨ρ, hρ1, hρ2, hρ3, hρ4⟩ := exists_contMDiff_chartBump (I := I) h1 h2
    exact ⟨i, χ, κ, ρ, h1, h2, h3, h5, h6, hρ1, hρ2, hρ4, hρ3, by rw [h4, hq₁eq u₀ hu₀]⟩
  choose i₀ χ κ ρ hχinj hχloc hκ hflat hsep hρs hρ01 hρ0 hρ1 hχ0 using key
  -- a finite subcover
  obtain ⟨t, ht⟩ := hCc.elim_nhds_subcover'
    (fun c hc => (fun x : Fin n × ℝ × ℝ => G u₀ x.1 x.2) ⁻¹' (χ ⟨c, hc⟩ '' ball 0 1))
    (fun c hc => (((hχloc ⟨c, hc⟩).isOpenMap _ isOpen_ball).preimage hG0c).mem_nhds
      ⟨0, mem_ball_self one_pos, hχ0 ⟨c, hc⟩⟩)
  -- the bands with the time functions of the finite sets of charts
  have step : ∀ s : Finset C,
      ContMDiff I 𝓘(ℝ, ℝ) ∞ (fun x => 1 - ∏ c ∈ s, (1 - ρ c x)) ∧
      (∀ x, (1 - ∏ c ∈ s, (1 - ρ c x)) ∈ Icc (0 : ℝ) 1) ∧
      ∀ᶠ v in 𝓝 (0 : ℝ), u₀ + v ∈ Icc (0 : ℝ) 1 →
        IsotopyCarries I {x : Fin n × ℝ × ℝ | |x.2.2| ≤ 1} (fun x => G u₀ x.1 x.2)
          (fun x => G (u₀ + v * (1 - ∏ c ∈ s, (1 - ρ c (G u₀ x.1 x.2)))) x.1 x.2) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      refine ⟨?_, fun x => ?_, Filter.Eventually.of_forall fun v _ => ?_⟩
      · simp only [Finset.prod_empty, sub_self]
        exact contMDiff_const
      · simp only [Finset.prod_empty, sub_self]
        exact ⟨le_refl 0, zero_le_one⟩
      · simp only [Finset.prod_empty, sub_self, mul_zero, add_zero]
        exact IsotopyCarries.refl _ _
    | insert c s hcs ih =>
      obtain ⟨ihs, ih01, ihev⟩ := ih
      have hprod : ∀ x, (1 - ∏ c' ∈ insert c s, (1 - ρ c' x)) =
          (1 - ∏ c' ∈ s, (1 - ρ c' x)) + ρ c x * (1 - (1 - ∏ c' ∈ s, (1 - ρ c' x))) := by
        intro x
        rw [Finset.prod_insert hcs]
        ring
      have hs' : ContMDiff I 𝓘(ℝ, ℝ) ∞ (fun x => 1 - ∏ c' ∈ insert c s, (1 - ρ c' x)) := by
        have e : (fun x => 1 - ∏ c' ∈ insert c s, (1 - ρ c' x)) = fun x =>
            (1 - ∏ c' ∈ s, (1 - ρ c' x)) + ρ c x * (1 - (1 - ∏ c' ∈ s, (1 - ρ c' x))) :=
          funext hprod
        rw [e]
        exact ihs.add ((hρs c).mul (contMDiff_const.sub ihs))
      have h01' : ∀ x, (1 - ∏ c' ∈ insert c s, (1 - ρ c' x)) ∈ Icc (0 : ℝ) 1 := by
        intro x
        rw [hprod]
        obtain ⟨a0, a1⟩ := ih01 x
        obtain ⟨b0, b1⟩ := hρ01 c x
        constructor
        · nlinarith
        · nlinarith
      refine ⟨hs', h01', ?_⟩
      have hstep := isotopyCarries_step hG hnf hu₀ (hχinj c) (hχloc c) (hκ c) (hflat c) (hsep c)
        ihs hs' ih01 h01' (fun x hx => by rw [hprod, hρ0 c x hx]; ring)
      filter_upwards [ihev, hstep] with v h1 h2 huv
      exact (h1 huv).trans (h2 huv)
  obtain ⟨-, -, hev⟩ := step t
  filter_upwards [hev] with v hv huv
  refine (hv huv).congr_right ?_
  rintro ⟨i, q⟩ hq
  have hq' : |q.2| ≤ 1 := hq
  obtain ⟨q₁, hq₁, hq₁', hq₁eq⟩ := hnf i q hq'
  have hmemC : ((i, q₁) : Fin n × ℝ × ℝ) ∈ C := by
    rw [hCdef]
    exact ⟨mem_univ _, ⟨hq₁.1, hq₁.2.le⟩, abs_le.1 hq₁'⟩
  obtain ⟨c, hct, hc⟩ := mem_iUnion₂.1 (ht hmemC)
  obtain ⟨y, hy, hyx⟩ := hc
  have hyx' : χ c y = G u₀ i q₁ := hyx
  have h1 : ρ c (G u₀ i q) = 1 := by
    rw [hq₁eq u₀ hu₀, ← hyx']
    exact hρ1 c y (mem_ball_zero_iff.1 hy).le
  have h2 : ∏ c' ∈ t, (1 - ρ c' (G u₀ i q)) = 0 :=
    Finset.prod_eq_zero hct (by rw [h1, sub_self])
  change G (u₀ + v * (1 - ∏ c' ∈ t, (1 - ρ c' (G u₀ i q)))) i q = G (u₀ + v) i q
  rw [h2, sub_zero, mul_one]

/-- **Isotopy extension for bands, in the form which keeps track of the points.**  For a smooth
family of families of bands `G u`, `u ∈ [0, 1]`, the band `G 0` is carried to the band `G 1` by
an ambient isotopy. -/
theorem isotopyCarries_family (hE : Module.finrank ℝ E = 3) {n : ℕ}
    {G : ℝ → Fin n → ℝ × ℝ → M}
    (hG : ∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) I ∞ fun p : ℝ × ℝ × ℝ => G p.1 i p.2)
    (hband : ∀ u ∈ Icc (0 : ℝ) 1, IsTwistedBandFamily I (G u)) :
    IsotopyCarries I {x : Fin n × ℝ × ℝ | |x.2.2| ≤ 1} (fun x => G 0 x.1 x.2)
      (fun x => G 1 x.1 x.2) := by
  -- around every time the band is carried to the bands of the nearby times
  have hloc : ∀ u₀ ∈ Icc (0 : ℝ) 1, ∀ᶠ u in 𝓝 u₀, u ∈ Icc (0 : ℝ) 1 →
      IsotopyCarries I {x : Fin n × ℝ × ℝ | |x.2.2| ≤ 1} (fun x => G u₀ x.1 x.2)
        (fun x => G u x.1 x.2) := by
    intro u₀ hu₀
    have h := eventually_isotopyCarries_family hE hG hband hu₀
    have ht : Filter.Tendsto (fun u : ℝ => u - u₀) (𝓝 u₀) (𝓝 0) := by
      have h1 : Filter.Tendsto (fun u : ℝ => u - u₀) (𝓝 u₀) (𝓝 (u₀ - u₀)) :=
        (continuous_id.sub continuous_const : Continuous fun u : ℝ => u - u₀).tendsto u₀
      rwa [sub_self] at h1
    filter_upwards [ht.eventually h] with u hu huI
    have e : u₀ + (u - u₀) = u := add_sub_cancel _ _
    rw [e] at hu
    exact hu huI
  have hsub : Icc (0 : ℝ) 1 ⊆ {u | IsotopyCarries I {x : Fin n × ℝ × ℝ | |x.2.2| ≤ 1}
      (fun x => G 0 x.1 x.2) (fun x => G u x.1 x.2)} := by
    refine IsClosed.Icc_subset_of_forall_exists_gt ?_ (IsotopyCarries.refl _ _) ?_
    · refine closure_subset_iff_isClosed.1 fun u hu => ?_
      have huI : u ∈ Icc (0 : ℝ) 1 := closure_minimal inter_subset_right isClosed_Icc hu
      obtain ⟨u', hu'1, hu'2⟩ := (mem_closure_iff_nhds.1 hu) _ (hloc u huI)
      exact ⟨IsotopyCarries.trans hu'2.1 (hu'1 hu'2.2).symm, huI⟩
    · rintro x ⟨hxS, hxI⟩ y hy
      have hxI' : x ∈ Icc (0 : ℝ) 1 := ⟨hxI.1, hxI.2.le⟩
      obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 (hloc x hxI')
      have h1 : x < min (x + ε / 2) (min y 1) := lt_min
          (lt_add_of_pos_right _ (div_pos hε zero_lt_two)) (lt_min hy hxI.2)
      have h2 : min (x + ε / 2) (min y 1) ≤ y := (min_le_right _ _).trans (min_le_left _ _)
      have h3 : min (x + ε / 2) (min y 1) ≤ 1 := (min_le_right _ _).trans (min_le_right _ _)
      have h4 : dist (min (x + ε / 2) (min y 1)) x < ε := by
        rw [Real.dist_eq, abs_of_pos (sub_pos.2 h1)]
        have := min_le_left (x + ε / 2) (min y 1)
        linarith
      exact ⟨_, IsotopyCarries.trans hxS (hball h4 ⟨by linarith [hxI.1], h3⟩), h1, h2⟩
  exact hsub ⟨zero_le_one, le_refl 1⟩

/-- Thinner bands of a family of pairwise disjoint embedded annuli and Möbius bands form such a
family. -/
theorem IsTwistedBandFamily.thinBand {n : ℕ} {b : Fin n → ℝ × ℝ → M}
    (hb : IsTwistedBandFamily I b) {w : ℝ} (hw : 0 < w) (hw1 : w ≤ 1) :
    IsTwistedBandFamily I fun i q => b i (q.1, w * q.2) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := hb
  have habs : ∀ t ∈ Icc (-1 : ℝ) 1, w * t ∈ Icc (-1 : ℝ) 1 := fun t ht => by
    refine abs_le.1 ?_
    rw [abs_mul, abs_of_pos hw]
    exact (mul_le_of_le_one_right hw.le (abs_le.2 ht)).trans hw1
  have hcomp : ∀ i, (fun q : ℝ × ℝ => b i (q.1, w * q.2)) = fun q => b i (widthAffine 0 w q) := by
    intro i
    funext q
    simp [widthAffine]
  refine ⟨fun i => ?_, fun i => ?_, fun i s t ht => ?_, ?_, fun i s t ht => h5 i s _ (habs t ht)⟩
  · show ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ fun q : ℝ × ℝ => b i (q.1, w * q.2)
    rw [hcomp i]
    exact (h1 i).comp (contDiff_widthAffine 0 w).contMDiff
  · rcases h2 i with h | h
    · exact Or.inl fun s t => h s (w * t)
    · refine Or.inr fun s t => ?_
      show b i (s + 2 * Real.pi, w * t) = b i (s, w * -t)
      rw [mul_neg]
      exact h s (w * t)
  · show Function.Injective
      (mfderiv 𝓘(ℝ, ℝ × ℝ) I (fun q : ℝ × ℝ => b i (q.1, w * q.2)) (s, t))
    rw [hcomp i]
    refine injective_mfderiv_comp_widthAffine (h1 i) 0 hw.ne' (s, t) ?_
    rw [widthAffine_apply, zero_add]
    exact h3 i s (w * t) (habs t ht)
  · rintro ⟨i, s, t⟩ ⟨hs, ht⟩ ⟨j, s', t'⟩ ⟨hs', ht'⟩ heq
    have heq' : b i (s, w * t) = b j (s', w * t') := heq
    have := @h4 (i, s, w * t) ⟨hs, habs t ht⟩ (j, s', w * t') ⟨hs', habs t' ht'⟩ heq'
    simp only [Prod.mk.injEq] at this ⊢
    exact ⟨this.1, this.2.1, mul_left_cancel₀ hw.ne' this.2.2⟩

/-- A family of pairwise disjoint embedded annuli and Möbius bands in a Hausdorff three-manifold
is carried by an ambient isotopy to the family of the thinner bands of any width `0 < w ≤ 1`,
the point with the parameters `(s, t)` to the point with the parameters `(s, w * t)`: the width
shrinks linearly. -/
theorem isotopyCarries_thinBand (hE : Module.finrank ℝ E = 3) {n : ℕ}
    {b : Fin n → ℝ × ℝ → M} (hb : IsTwistedBandFamily I b) {w : ℝ} (hw : 0 < w) (hw1 : w ≤ 1) :
    IsotopyCarries I {x : Fin n × ℝ × ℝ | |x.2.2| ≤ 1} (fun x => b x.1 x.2)
      (fun x => b x.1 (x.2.1, w * x.2.2)) := by
  have h := isotopyCarries_family hE
    (G := fun l i q => b i (q.1, (1 - l * (1 - w)) * q.2))
    (fun i => by
      have h1 : ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ => (p.2.1, (1 - p.1 * (1 - w)) * p.2.2) :=
        contDiff_snd.fst.prodMk
          ((contDiff_const.sub (contDiff_fst.mul contDiff_const)).mul contDiff_snd.snd)
      exact (hb.1 i).comp h1.contMDiff)
    (fun l hl => hb.thinBand (by nlinarith [hl.1, hl.2]) (by nlinarith [hl.1, hl.2]))
  refine (h.congr_left fun x _ => ?_).congr_right fun x _ => ?_
  · simp
  · simp

end Skein
