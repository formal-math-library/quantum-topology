import Canon.Other.Proofs.Lemmas.Knot.Cobordism.Nice.Defs
import Canon.Other.Proofs.Lemmas.Knot.Picture.Trivial.LevelParam
import Canon.Other.Proofs.Lemmas.Knot.Picture.Trivial.LocalPiece

/-!
# The piece of the slices through a regular point over a small disc

Near a regular point of a cobordism at which a stopping projected slice turns back, the slices at
nearby times meet every small disc about the place of the point in one arc, which crosses the rim
transversally and either projects injectively or is monotone in height.
-/

noncomputable section

open Set Filter Topology
open scoped ContDiff

namespace Canon.LinkCobordism

variable {L₀ L₁ : Link} (T : LinkCobordism L₀ L₁)

/-- The projection of space to the plane. -/
private def planeMap : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ × ℝ :=
  (EuclideanSpace.proj (0 : Fin 3)).prod (EuclideanSpace.proj (1 : Fin 3))

private lemma planeMap_apply (v : EuclideanSpace ℝ (Fin 3)) : planeMap v = (v 0, v 1) := rfl

/-- The partial derivative of a map followed by a linear map. -/
private lemma partialParam_linear {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (P : E →L[ℝ] F) {f : ℝ × ℝ → E} {z : ℝ × ℝ}
    (hf : DifferentiableAt ℝ f z) : partialParam (fun y => P (f y)) z = P (partialParam f z) := by
  have h : fderiv ℝ (fun y => P (f y)) z = _ := (P.hasFDerivAt.comp z hf.hasFDerivAt).fderiv
  rw [partialParam, h]
  rfl

private lemma two_le_infty : (2 : WithTop ℕ∞) ≤ ∞ := by
  simpa using WithTop.coe_le_coe.2 (le_top (a := (2 : ℕ∞)))

variable {p : SpaceTime}

/-- A regular curve in the slice, where its projection stops, has its projection turn back. -/
private lemma cusp_of_levelCurve {f : ℝ × ℝ → EuclideanSpace ℝ (Fin 3)}
    (hf : ContDiffAt ℝ ∞ f (p.2, 0)) (hf0 : f (p.2, 0) = p.1)
    (hne : partialParam f (p.2, 0) ≠ 0)
    (hmem : ∀ᶠ z in 𝓝 (p.2, (0 : ℝ)), z.1 ∈ Icc (0 : ℝ) 1 → (f z, z.1) ∈ T.carrier)
    (ht : p.2 ∈ Icc (0 : ℝ) 1)
    (hcusp : ∀ c, T.IsLevelCurveAt p 2 c → shadowPoint (deriv c 0) = 0 →
      shadowPoint (iteratedDeriv 2 c 0) ≠ 0) :
    partialParam (fun y => planeMap (f y)) (p.2, 0) ≠ 0 ∨
      partialParam (partialParam fun y => planeMap (f y)) (p.2, 0) ≠ 0 := by
  set t := p.2
  have hline : ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {g : ℝ × ℝ → E} {s : ℝ},
      DifferentiableAt ℝ g (t, s) → HasDerivAt (fun u => g (t, u)) (partialParam g (t, s)) s :=
    fun hg => hg.hasFDerivAt.comp_hasDerivAt _ ((hasDerivAt_const _ _).prodMk (hasDerivAt_id _))
  have hlim : Tendsto (fun s : ℝ => (t, s)) (𝓝 0) (𝓝 (t, 0)) :=
    Continuous.tendsto' (by fun_prop) 0 (t, 0) rfl
  have hdiff : ∀ᶠ z in 𝓝 (t, (0 : ℝ)), DifferentiableAt ℝ f z :=
    ((hf.of_le (m := 1) (by simp)).eventually (by simp)).mono fun z hz =>
      hz.differentiableAt (by simp)
  have hpf : ContDiffAt ℝ 1 (partialParam f) (t, 0) :=
    ((hf.of_le (m := 2) two_le_infty).fderiv_right (by norm_num)).clm_apply
      contDiffAt_const
  set c : ℝ → SpaceTime := fun s => (f (t, s), t)
  have hc : ∀ᶠ s in 𝓝 0, HasDerivAt c (partialParam f (t, s), 0) s :=
    (hlim.eventually hdiff).mono fun s hs => (hline hs).prodMk (hasDerivAt_const s t)
  have hc2 : iteratedDeriv 2 c 0 = (partialParam (partialParam f) (t, 0), 0) := by
    rw [iteratedDeriv_succ, iteratedDeriv_one]
    exact (((hline (hpf.differentiableAt (by simp))).prodMk
      (hasDerivAt_const (0 : ℝ) (0 : ℝ))).congr_of_eventuallyEq
        (hc.mono fun s hs => hs.deriv)).deriv
  have hlevel : T.IsLevelCurveAt p 2 c := by
    refine ⟨(hf.comp (0 : ℝ) (contDiff_const.prodMk contDiff_id).contDiffAt).prodMk
      contDiffAt_const, Prod.ext hf0 rfl, ?_,
      (hlim.eventually hmem).mono fun s hs => hs ht, fun j h₁ h₂ => ?_⟩
    · rw [hc.self_of_nhds.deriv]
      exact fun h => hne (congrArg Prod.fst h)
    · interval_cases j
      · rw [iteratedDeriv_one, hc.self_of_nhds.deriv]
      · rw [hc2]
  refine or_iff_not_imp_left.2 fun h h' => ?_
  rw [not_not, partialParam_linear _ hdiff.self_of_nhds] at h
  refine hcusp c hlevel (by rw [hc.self_of_nhds.deriv]; exact h) ?_
  rw [hc2]
  show planeMap (partialParam (partialParam f) (t, 0)) = 0
  rw [← partialParam_linear _ (hpf.differentiableAt (by simp)), ← h']
  exact congrArg (fun g : ℝ × ℝ →L[ℝ] ℝ × ℝ => g (0, 1))
    (Filter.EventuallyEq.fderiv_eq (hdiff.mono fun z hz => (partialParam_linear _ hz).symm))

/-- The slices near a regular point over a small disc about its place: one arc at each nearby
time, transversal to the rim, without critical points, projecting injectively or monotone in
height, and at heights near that of the point. -/
theorem exists_regularPiece (hp : p ∈ T.carrier)
    (hreg : ¬ T.IsCriticalPoint p)
    (hcusp : ∀ c, T.IsLevelCurveAt p 2 c → shadowPoint (deriv c 0) = 0 →
      shadowPoint (iteratedDeriv 2 c 0) ≠ 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ U ∈ 𝓝 p, (∀ q ∈ U, q ∈ T.carrier → q.2 = p.2 → shadowPoint q = shadowPoint p → q = p) ∧
      ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ᶠ τ in 𝓝[Icc (0 : ℝ) 1] p.2, ∃ γ : ℝ → EuclideanSpace ℝ (Fin 3),
      ContinuousOn γ (Icc 0 1) ∧ InjOn γ (Icc 0 1) ∧
      {y | (y, τ) ∈ T.carrier ∧ (y, τ) ∈ U ∧ (y 0, y 1) ∈ roundDisc (shadowPoint p) r} =
        γ '' Icc 0 1 ∧
      (∀ s ∈ ({0, 1} : Set ℝ),
        (γ s 0 - p.1 0) ^ 2 + (γ s 1 - p.1 1) ^ 2 = r ^ 2) ∧
      ((InjOn (fun s => (γ s 0, γ s 1)) (Icc 0 1) ∧
          ∀ s ∈ Icc (0 : ℝ) 1, T.HasNoVerticalTangent (γ s, τ)) ∨
        (StrictMonoOn (fun s => γ s 2) (Icc 0 1) ∨ StrictAntiOn (fun s => γ s 2) (Icc 0 1)) ∧
          ∀ s ∈ Icc (0 : ℝ) 1, ∀ v ∈ tangentSpan T.carrier (γ s, τ), v.2 = 0 → v.1 2 = 0 →
            v = 0) ∧
      (∀ s ∈ Icc (0 : ℝ) 1, |γ s 2 - p.1 2| < ε ∧ ¬ T.IsCriticalPoint (γ s, τ) ∧
        ((γ s 0 - p.1 0) ^ 2 + (γ s 1 - p.1 1) ^ 2 = r ^ 2 →
          ∀ v ∈ tangentSpan T.carrier (γ s, τ), v.2 = 0 →
            (γ s 0 - p.1 0) * v.1 0 + (γ s 1 - p.1 1) * v.1 1 = 0 → v = 0)) := by
  obtain ⟨f, hf', hf0, hne, hmem, hcov, hspan⟩ := T.exists_levelParam hp hreg
  have hf := hf'.self_of_nhds
  set t := p.2
  set w : ℝ × ℝ → ℝ × ℝ := fun y => planeMap (f y) with hw
  set z : ℝ × ℝ → ℝ := fun y => EuclideanSpace.proj (2 : Fin 3) (f y) with hz
  have hf2 : ContDiffAt ℝ 2 f (t, 0) := hf.of_le two_le_infty
  have hw2 : ContDiffAt ℝ 2 w (t, 0) := planeMap.contDiff.contDiffAt.comp _ hf2
  have hz2 : ContDiffAt ℝ 2 z (t, 0) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff.contDiffAt.comp _ hf2
  have hdiff : ∀ᶠ y in 𝓝 (t, (0 : ℝ)), DifferentiableAt ℝ f y :=
    (hf2.eventually (by simp)).mono fun y hy => hy.differentiableAt (by norm_num)
  have hnonzero : partialParam w (t, 0) ≠ 0 ∨ partialParam z (t, 0) ≠ 0 := by
    rw [hw, hz, partialParam_linear _ hdiff.self_of_nhds, partialParam_linear _ hdiff.self_of_nhds]
    refine not_and_or.1 fun h => hne ?_
    obtain ⟨h₁, h₂⟩ := h
    rw [planeMap_apply, Prod.mk_eq_zero] at h₁
    have h₂' : partialParam f (t, 0) 2 = 0 := h₂
    ext i
    fin_cases i <;> simp [h₁.1, h₁.2, h₂']
  have hheight : ∀ᶠ y in 𝓝 (t, (0 : ℝ)), |f y 2 - p.1 2| < ε := by
    have : ContinuousAt (fun y => |f y 2 - p.1 2|) (t, 0) :=
      ((hz2.continuousAt).sub continuousAt_const).abs
    exact this.eventually (gt_mem_nhds (by simpa [hf0] using hε))
  obtain ⟨A, hA, B, hB, hAB⟩ :=
    mem_nhds_prod_iff.1 (hmem.and (hspan.and (hheight.and hdiff)))
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1 hB
  have harcs := eventually_exists_arc hw2 (T.cusp_of_levelCurve hf hf0 hne hmem
    (T.mem_slab p hp) hcusp)
  obtain ⟨η, hη, harc, hηmem⟩ := ((eventually_injOn_or_strictMonoOn hw2 hz2 hnonzero).and
    (harcs.and (Ioo_mem_nhdsGT hδ))).exists
  refine ⟨{y | y ∈ T.carrier → ∃ s, |s| < η ∧ f (y.2, s) = y.1},
    mem_nhdsWithin_iff_eventually.1 (hcov η hηmem.1), fun q hqU hq hqt hqx => ?_, ?_⟩
  · -- the parameter of another point over the same place would lie in arcs that shrink to zero
    obtain ⟨s, hs, hfs⟩ := hqU hq
    rw [hqt] at hfs
    rcases eq_or_ne s 0 with rfl | hs0
    · exact Prod.ext (hfs.symm.trans hf0) hqt
    obtain ⟨η', harc', hη'⟩ := (harcs.and (Ioo_mem_nhdsGT (abs_pos.2 hs0))).exists
    obtain ⟨r, hr, hr'⟩ := (harc.and harc').exists
    obtain ⟨S₁, S₂, -, -, -, hset, -, -⟩ := hr.self_of_nhds
    obtain ⟨S₁', S₂', h₁', h₂', h₃', hset', -, -⟩ := hr'.self_of_nhds
    have hqw : w (t, s) = w (t, 0) := by
      show planeMap (f (t, s)) = planeMap (f (t, 0))
      rw [hfs, hf0]
      exact hqx
    have hmemI : ∀ u ∈ Icc (-η') η', u ∈ Icc (-η) η := fun u hu =>
      ⟨by linarith [hu.1, hη'.2, hs], by linarith [hu.2, hη'.2, hs]⟩
    have h0 : (0 : ℝ) ∈ Icc S₁ S₂ := hset ▸ ⟨⟨by linarith [hηmem.1], hηmem.1.le⟩,
      by simpa using sq_nonneg r⟩
    have hsS : s ∈ Icc S₁ S₂ := hset ▸ ⟨⟨(abs_lt.1 hs).1.le, (abs_lt.1 hs).2.le⟩, by
      simpa [hqw] using sq_nonneg r⟩
    -- both ends of the shorter window lie outside its interval
    have hout : ∀ u ∈ ({-η', η'} : Set ℝ), u ∉ Icc S₁ S₂ := fun u hu huS => by
      have huI : u ∈ Icc (-η') η' := by
        rcases hu with rfl | rfl <;> constructor <;> linarith [hη'.1]
      rw [← hset] at huS
      have h1 : u ∈ Icc S₁' S₂' := hset' ▸ ⟨huI, huS.2⟩
      rcases hu with rfl | rfl <;> linarith [h1.1, h1.2]
    rcases abs_choice s with h | h
    · exact absurd (⟨by linarith [h0.1, hη'.1], by linarith [hsS.2, hη'.2]⟩ : η' ∈ Icc S₁ S₂)
        (hout η' (.inr rfl))
    · exact absurd (⟨by linarith [hsS.1, hη'.2], by linarith [h0.2, hη'.1]⟩ : -η' ∈ Icc S₁ S₂)
        (hout (-η') (.inl rfl))
  filter_upwards [harc] with r hr
  filter_upwards [mem_nhdsWithin_of_mem_nhds hr, mem_nhdsWithin_of_mem_nhds hη,
    mem_nhdsWithin_of_mem_nhds hA, self_mem_nhdsWithin]
    with τ ⟨S₁, S₂, h₁, h₂, h₃, hset, hends, hlt⟩ hself hτ hτI
  have hwmem : ∀ s ∈ Icc (-η) η, _ := fun s hs => hAB (mk_mem_prod hτ (hball (by
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_lt]
    exact ⟨by linarith [hs.1, hηmem.2], by linarith [hs.2, hηmem.2]⟩ : s ∈ Metric.ball 0 δ)))
  set σ : ℝ → ℝ := fun u => S₁ + u * (S₂ - S₁)
  have hσ : ∀ u ∈ Icc (0 : ℝ) 1, σ u ∈ Icc S₁ S₂ := fun u hu =>
    ⟨by nlinarith [hu.1], by nlinarith [hu.2]⟩
  have hσI : ∀ u ∈ Icc (0 : ℝ) 1, σ u ∈ Icc (-η) η := fun u hu =>
    ⟨by linarith [(hσ u hu).1], by linarith [(hσ u hu).2]⟩
  have hσinj : Function.Injective σ := fun a b h => by
    simpa [σ, (sub_ne_zero.2 h₂.ne')] using h
  have hw_apply : ∀ y, w y = (f y 0, f y 1) := fun y => rfl
  have hx : w (t, 0) = (p.1 0, p.1 1) := by rw [hw_apply, hf0]
  simp only [hw_apply, hf0] at hset hends
  refine ⟨fun u => f (τ, σ u), fun u hu => ?_, ?_, ?_, ?_, ?_, fun u hu => ?_⟩
  · exact ((hwmem _ (hσI u hu)).2.2.2.continuousAt.comp (x := u)
      (f := fun u => (τ, σ u)) (by fun_prop)).continuousWithinAt
  · intro a ha b hb hab
    rcases hself with ⟨h, -⟩ | ⟨h | h, -⟩
    · exact hσinj (h (hσI a ha) (hσI b hb) (congrArg planeMap hab))
    · exact hσinj (h.injOn (hσI a ha) (hσI b hb) (congrArg (EuclideanSpace.proj (2 : Fin 3)) hab))
    · exact hσinj (h.injOn (hσI a ha) (hσI b hb) (congrArg (EuclideanSpace.proj (2 : Fin 3)) hab))
  · ext y
    constructor
    · rintro ⟨hyS, hyU, hdisc⟩
      obtain ⟨s, hs, hfs⟩ := hyU hyS
      replace hfs : f (τ, s) = y := hfs
      have hsI : s ∈ Icc S₁ S₂ := hset ▸ ⟨⟨(abs_lt.1 hs).1.le, (abs_lt.1 hs).2.le⟩, by
        simpa [hfs, roundDisc, shadowPoint] using hdisc⟩
      refine ⟨(s - S₁) / (S₂ - S₁), ⟨div_nonneg (by linarith [hsI.1]) (by linarith),
        (div_le_one (by linarith)).2 (by linarith [hsI.2])⟩, ?_⟩
      simp only [σ, div_mul_cancel₀ _ (sub_ne_zero.2 h₂.ne'), add_sub_cancel, hfs]
    · rintro ⟨u, hu, rfl⟩
      have hin := hσ u hu
      rw [← hset] at hin
      exact ⟨(hwmem _ (hσI u hu)).1 hτI, fun _ => ⟨σ u, abs_lt.2
        ⟨by linarith [(hσ u hu).1], by linarith [(hσ u hu).2]⟩, rfl⟩,
        by simpa [roundDisc, shadowPoint] using hin.2⟩
  · rintro s (rfl | rfl)
    · simpa [σ] using (hends S₁ (.inl rfl)).1
    · simpa [σ] using (hends S₂ (.inr rfl)).1
  · have hmono : StrictMonoOn σ (Icc 0 1) := fun a _ b _ hab => by
      simp only [σ]; nlinarith
    have hker : ∀ u ∈ Icc (0 : ℝ) 1, partialParam w (τ, σ u) ≠ 0 →
        ∀ v ∈ tangentSpan T.carrier (f (τ, σ u), τ), v.2 = 0 → planeMap v.1 = 0 → v = 0 :=
      fun u hu hne' v hv hv2 hg => by
      obtain ⟨-, hcs, -, hd⟩ := hwmem _ (hσI u hu)
      obtain ⟨-, hsp⟩ := hcs hτI
      obtain ⟨c, hc⟩ := hsp v hv hv2
      rw [hw, partialParam_linear _ hd] at hne'
      rw [hc, map_smul] at hg
      refine Prod.ext ?_ hv2
      rw [hc, (smul_eq_zero.1 hg).resolve_right hne', zero_smul]
      rfl
    rcases hself with ⟨h, h'⟩ | ⟨h, h'⟩
    · exact .inl ⟨fun a ha b hb hab => hσinj (h (hσI a ha) (hσI b hb) hab),
        fun u hu v hv hv2 hv0 => hker u hu (h' _ (hσI u hu)) v hv hv2 hv0⟩
    · refine .inr ⟨h.imp (fun h a ha b hb hab => h (hσI a ha) (hσI b hb) (hmono ha hb hab))
        (fun h a ha b hb hab => h (hσI a ha) (hσI b hb) (hmono ha hb hab)),
        fun u hu v hv hv2 hv0 => ?_⟩
      obtain ⟨-, hcs, -, hd⟩ := hwmem _ (hσI u hu)
      obtain ⟨-, hsp⟩ := hcs hτI
      obtain ⟨c, hc⟩ := hsp v hv hv2
      have hne' := h' _ (hσI u hu)
      rw [hz, partialParam_linear _ hd] at hne'
      refine Prod.ext ?_ hv2
      rw [hc] at hv0
      rw [hc, (mul_eq_zero.1
        (show c * (partialParam f (τ, σ u) 2) = 0 from hv0)).resolve_right hne', zero_smul]
      rfl
  · obtain ⟨-, hcs, hh, hd⟩ := hwmem _ (hσI u hu)
    obtain ⟨hcr, hsp⟩ := hcs hτI
    refine ⟨hh, hcr, fun hrim v hv hv2 hrad => ?_⟩
    obtain ⟨c, hc⟩ := hsp v hv hv2
    have hσend : σ u ∈ ({S₁, S₂} : Set ℝ) := by
      rcases (hσ u hu).1.eq_or_lt with e | e
      · exact .inl e.symm
      · rcases (hσ u hu).2.eq_or_lt with e' | e'
        · exact .inr e'
        · exact absurd hrim (by

            exact (by simpa [hw_apply, hf0] using hlt (σ u) ⟨e, e'⟩ : _ < r ^ 2).ne)
    refine Prod.ext ?_ hv2
    rcases eq_or_ne c 0 with rfl | hc0
    · simpa using hc
    refine absurd ?_ (hends _ hσend).2
    rw [show partialParam w (τ, σ u) = planeMap (partialParam f (τ, σ u)) from
      partialParam_linear planeMap hd, planeMap_apply]
    refine (mul_eq_zero.1 (?_ : c * _ = 0)).resolve_left hc0
    rw [hc] at hrad
    simpa [mul_add, mul_left_comm] using hrad

end Canon.LinkCobordism
