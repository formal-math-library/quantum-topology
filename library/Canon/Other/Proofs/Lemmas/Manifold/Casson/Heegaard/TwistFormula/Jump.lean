import Canon.Other.Proofs.Lemmas.Manifold.Casson.Heegaard.TwistFormula.LocalJump
import Canon.Other.Proofs.Lemmas.Manifold.Casson.Heegaard.TwistFormula.RotationPath

/-!
# The jump of the gauge degree under the squeezed twist

The squeezed twist of the second map is moved to a rotation which differs from a constant only
where the commutator of the first map is near a regular value next to `-1`. There it contributes
twice the degree of the handle map of the difference; elsewhere the degree is that of the two maps.

## Main results

* `Canon.CassonHeegaard.exists_generic_target`
* `Canon.CassonHeegaard.tupleDegree_squeeze_split`
* `Canon.CassonHeegaard.tupleDegree_gaugeSystem_squeezedTwist`
-/

noncomputable section

open Matrix Set Filter Topology Function
open scoped ContDiff commutatorElement

namespace Canon.CassonHeegaard

variable {g : ℕ} {i₀ : Fin g} {d : ℝ}
  {F R : SUTwoTuple (Fin g × Fin 2) → SUTwoTuple (Fin g × Fin 2)}

theorem gaugeRegion_self (F : SUTwoTuple (Fin g × Fin 2) → SUTwoTuple (Fin g × Fin 2)) :
    gaugeRegion i₀ d F F = {z | halfTrace ⁅F z (i₀, 0), F z (i₀, 1)⁆ < d - 1 ∧
      0 < (firstRow (F z (i₀, 0))).1.im ∧ 0 < (firstRow (F z (i₀, 1))).2.re} := by
  ext z
  simp [gaugeRegion]

theorem isCompact_closedGaugeRegion {H : SUTwoTuple (Fin g × Fin 2) → SUTwoTuple (Fin g × Fin 2)}
    (hF : Continuous F) (hH : Continuous H) : IsCompact (closedGaugeRegion i₀ d F H) := by
  have := CharacterVariety.compactSpace_suTwo
  have hF' : Continuous (Function.uncurry fun _ : Unit => F) := hF.comp continuous_snd
  have hH' : Continuous (Function.uncurry fun _ : Unit => H) := hH.comp continuous_snd
  have h := (isClosed_closedGaugeRegion (F := fun _ : Unit => F) (H := fun _ => H) (d := d)
    (i₀ := i₀) hF' hH').preimage (Continuous.prodMk_right ())
  exact (by simpa using h : IsClosed (closedGaugeRegion i₀ d F H)).isCompact

theorem isOpen_gaugeRegion_self (hF : Continuous F) : IsOpen (gaugeRegion i₀ d F F) := by
  have hF' : Continuous (Function.uncurry fun _ : Unit => F) := hF.comp continuous_snd
  have h := (isOpen_gaugeRegion (F := fun _ : Unit => F) (H := fun _ => F) (d := d) (i₀ := i₀)
    hF' hF').preimage (Continuous.prodMk_right ())
  simpa using h

/-- Paths to `1` by squeezes of a single member stay in a neighbourhood of `1`. -/
theorem eventually_forall_squeeze_mem_single {U : Set SUTwoGroup} (hU : U ∈ 𝓝 1) :
    ∀ᶠ x : SUTwoGroup in 𝓝 1, ∀ s ∈ Icc (0 : ℝ) 1, squeeze 1 one_mem_radius s x ∈ U := by
  have h1 : {y : SUTwoTuple Unit | y () ∈ U} ∈ 𝓝 (1 : SUTwoTuple Unit) :=
    (continuous_apply ()).continuousAt.preimage_mem_nhds hU
  exact ((continuous_pi fun _ : Unit => continuous_id).tendsto' (1 : SUTwoGroup)
    (1 : SUTwoTuple Unit) rfl).eventually (eventually_forall_squeeze_mem h1)

/-- Left factors near `1` keep the sphere of radius `d` outside the ball of radius `d / 2`. -/
theorem eventually_halfTrace_mul_ge (hd : 0 < d) :
    ∀ᶠ w : SUTwoGroup in 𝓝 1, ∀ C, halfTrace C = d - 1 → d / 2 - 1 ≤ halfTrace (w * C) := by
  have := CharacterVariety.compactSpace_suTwo
  have hP : ∀ C ∈ (univ : Set SUTwoGroup), ∀ᶠ p : SUTwoGroup × SUTwoGroup in 𝓝 (1, C),
      halfTrace p.2 = d - 1 → d / 2 - 1 ≤ halfTrace (p.1 * p.2) := fun C _ => by
    by_cases h : halfTrace C = d - 1
    · have hlt : d / 2 - 1 < halfTrace (1 * C) := by rw [one_mul, h]; linarith
      filter_upwards [((isOpen_lt continuous_const
        (continuous_halfTrace.comp continuous_mul)).mem_nhds
          (show ((1 : SUTwoGroup), C) ∈ {p : SUTwoGroup × SUTwoGroup |
            d / 2 - 1 < halfTrace (p.1 * p.2)} from hlt))] with p hp _
      exact le_of_lt hp
    · filter_upwards [(isClosed_eq (continuous_halfTrace.comp continuous_snd)
        continuous_const).isOpen_compl.mem_nhds (show ((1 : SUTwoGroup), C) ∈
          {p : SUTwoGroup × SUTwoGroup | halfTrace p.2 = d - 1}ᶜ from h)] with p hp hp'
      exact absurd hp' hp
  exact (isCompact_univ.eventually_forall_of_forall_eventually hP).mono
    fun w hw C => hw C (mem_univ C)

/-- A regular target next to commutator `-1`, and a rotation next to `1` which carries none of its
solutions into the gauge. -/
theorem exists_generic_target (hi₀ : (i₀ : ℕ) = 0) (hd : 0 < d ∧ d ≤ 1)
    (hF : IsSmoothFamily fun _ => F) (hR : IsSmoothFamily fun _ => R)
    (hFr : ∀ z, relatorValue (F z) = 1) (hRr : ∀ z, relatorValue (R z) = 1)
    (hfr : ∀ z ∈ closedGaugeRegion i₀ d F R, gaugeSystem F R z = 1 →
      halfTrace ⁅F z (i₀, 0), F z (i₀, 1)⁆ ≠ d - 1) :
    ∃ (κ w : SUTwoGroup) (τ η : SUTwoTuple (Fin g × Fin 2)),
      η = update τ (i₀, 1) 1 ∧ w * τ (i₀, 1) = negOne ∧
      0 ≤ halfTrace κ ∧ 0 ≤ halfTrace w ∧ (∀ j, 0 ≤ halfTrace (η j)) ∧
      (∀ s ∈ Icc (0 : ℝ) 1, IsGoodTarget i₀ d F R (squeeze 1 one_mem_radius s κ)
        fun j => squeeze 1 one_mem_radius s (η j)) ∧
      (∀ s ∈ Icc (0 : ℝ) 1, ∀ C, halfTrace C = d - 1 →
        d / 2 - 1 ≤ halfTrace (squeeze 1 one_mem_radius s w * C)) ∧
      ∃ P : Finset (SUTwoTuple (Fin g × Fin 2)),
        (∀ p, p ∈ P ↔ p ∈ closedGaugeRegion i₀ d F F ∧
          handleMap (differenceMap F R p) = τ) ∧
        (∀ p ∈ P, p ∈ gaugeRegion i₀ d F F ∧
          (differentialMatrix (fun z => handleMap (differenceMap F R z)) p).det ≠ 0 ∧
          ¬Commute (R p (i₀, 0)) (R p (i₀, 1)) ∧
          ¬(gauge (conjHandle κ (R p) (i₀, 0)) (conjHandle κ (R p) (i₀, 1)) = 1 ∧
            0 ≤ (firstRow (conjHandle κ (R p) (i₀, 0))).1.im ∧
            0 ≤ (firstRow (conjHandle κ (R p) (i₀, 1))).2.re)) ∧
        tupleDegree (fun z => handleMap (differenceMap F R z)) (gaugeRegion i₀ d F F)
            (update 1 (i₀, 1) negOne) =
          ∑ p ∈ P, (SignType.sign
            (differentialMatrix (fun z => handleMap (differenceMap F R z)) p).det : ℤ) := by
  classical
  have := CharacterVariety.compactSpace_suTwo
  set B := fun z => handleMap (differenceMap F R z) with hBdef
  set τ₀ : SUTwoTuple (Fin g × Fin 2) := update 1 (i₀, 1) negOne with hτ₀
  have hB : IsSmoothFamily fun _ => B :=
    IsSmoothFamily.comp isSmoothFamily_handleMap (IsSmoothFamily.differenceMap hF hR)
  have hBb : ∀ z, B z (i₀, 1) = ⁅F z (i₀, 0), F z (i₀, 1)⁆ := fun z => by
    simp [hBdef, handleMap, differenceMap, hi₀]
  have hBo : ∀ z j, (j : Fin g × Fin 2).1.val ≠ 0 → B z j = (R z j)⁻¹ * F z j := fun z j hj => by
    simp [hBdef, handleMap, differenceMap, hj]
  have hcl := isCompact_closedGaugeRegion (i₀ := i₀) (d := d) hF.continuous hF.continuous
  have hopen := isOpen_gaugeRegion_self (i₀ := i₀) (d := d) hF.continuous
  have hneg : ∀ z, B z = τ₀ → ⁅F z (i₀, 0), F z (i₀, 1)⁆ = negOne := fun z h => by
    rw [← hBb, h, hτ₀, update_self]
  have hsol : ∀ z ∈ closedGaugeRegion i₀ d F F, B z = τ₀ → z ∈ gaugeRegion i₀ d F F := by
    intro z hz h
    have hC := hneg z h
    have e0 : gauge (F z (i₀, 0)) (F z (i₀, 1)) = 1 := by
      simpa [hBdef, hτ₀, handleMap, differenceMap, hi₀] using congrFun h (i₀, 0)
    have hI := inGauge_of_nonneg e0 hz.2.1.1 hz.2.1.2 (halfTrace_commutator_ne_one hd.2 hz.1)
    refine ⟨?_, ⟨hI.2.1, hI.2.2⟩, hI.2.1, hI.2.2⟩
    rw [hC, halfTrace_neg_one coe_negOne]
    linarith [hd.1]
  have hdeg := eventually_tupleDegree_eq_of_compact hopen hB hcl
    (gaugeRegion_subset_closedGaugeRegion d _ _) hsol
  have hcomm : ∀ᶠ τ in 𝓝 τ₀, ∀ z ∈ closedGaugeRegion i₀ d F F, B z = τ →
      ⁅R z (i₀, 0), R z (i₀, 1)⁆ ≠ 1 := by
    have hRc : Continuous fun z => ⁅R z (i₀, 0), R z (i₀, 1)⁆ := by
      have h := fun j : Fin g × Fin 2 => (continuous_apply j).comp hR.continuous
      simp only [commutatorElement_def]
      exact (((h (i₀, 0)).mul (h (i₀, 1))).mul (h (i₀, 0)).inv).mul (h (i₀, 1)).inv
    set S := closedGaugeRegion i₀ d F F ∩ {z | ⁅R z (i₀, 0), R z (i₀, 1)⁆ = 1}
    have hS : IsClosed (B '' S) :=
      ((hcl.inter_right (isClosed_eq hRc continuous_const)).image hB.continuous).isClosed
    have hτ₀S : τ₀ ∈ (B '' S)ᶜ := by
      rintro ⟨z, ⟨hz, h⟩, e⟩
      refine halfTrace_commutator_ne_one hd.2 hz.1 ?_
      rw [commutator_eq_of_gaugeSystem hi₀ (hFr z) (hRr z) fun j hj => by
        rw [← hBo z j hj, e, hτ₀]
        exact update_of_ne (fun h => hj (by rw [h]; exact hi₀)) _ _]
      exact h
    filter_upwards [hS.isOpen_compl.mem_nhds hτ₀S] with τ hτ z hz e h
    exact hτ ⟨z, ⟨hz, h⟩, e⟩
  have hside := eventually_inGaugeSides (d := d) hi₀ hd.2 hF.continuous hR.continuous hFr hRr
  obtain ⟨U, hU, N, hN, hUN⟩ :=
    mem_nhds_prod_iff.1 (eventually_halfTrace_ne hF.continuous hR.continuous hfr)
  have hη : ∀ᶠ η in 𝓝 (1 : SUTwoTuple (Fin g × Fin 2)), (∀ j, 0 < halfTrace (η j)) ∧
      ∀ s ∈ Icc (0 : ℝ) 1, (fun j => squeeze 1 one_mem_radius s (η j)) ∈ N ∩
        {η | ∀ k, ∀ z, z ∈ closedGaugeRegion i₀ d F (fun z => conjHandle k (R z)) →
          gaugeSystem F (fun z => conjHandle k (R z)) z = η →
          ((0 < (firstRow (F z (i₀, 0))).1.im ∧ 0 < (firstRow (F z (i₀, 1))).2.re) ∧
            0 < (firstRow (conjHandle k (R z) (i₀, 0))).1.im ∧
            0 < (firstRow (conjHandle k (R z) (i₀, 1))).2.re) ∧
          ⁅R z (i₀, 0), R z (i₀, 1)⁆ ≠ 1} := by
    refine (eventually_all.2 fun j => ?_).and (eventually_forall_squeeze_mem (inter_mem hN hside))
    exact (isOpen_lt continuous_const
      (continuous_halfTrace.comp (continuous_apply j))).mem_nhds
        (show (0 : ℝ) < halfTrace ((1 : SUTwoTuple (Fin g × Fin 2)) j) by simp [halfTrace_one])
  have hw : ∀ᶠ w in 𝓝 (1 : SUTwoGroup), 0 < halfTrace w ∧ ∀ s ∈ Icc (0 : ℝ) 1,
      squeeze 1 one_mem_radius s w ∈
        {w | ∀ C, halfTrace C = d - 1 → d / 2 - 1 ≤ halfTrace (w * C)} :=
    Eventually.and ((isOpen_lt continuous_const continuous_halfTrace).mem_nhds
      (show (0 : ℝ) < halfTrace (1 : SUTwoGroup) by simp [halfTrace_one]))
      (eventually_forall_squeeze_mem_single (eventually_halfTrace_mul_ge hd.1))
  have hηc : Tendsto (fun τ : SUTwoTuple (Fin g × Fin 2) => update τ (i₀, 1) (1 : SUTwoGroup))
      (𝓝 τ₀) (𝓝 1) :=
    (continuous_id.update (i₀, 1) continuous_const).tendsto' _ _ (by simp [hτ₀])
  have hwc : Tendsto (fun τ : SUTwoTuple (Fin g × Fin 2) => negOne * (τ (i₀, 1))⁻¹)
      (𝓝 τ₀) (𝓝 1) :=
    (continuous_const.mul (continuous_apply (i₀, 1)).inv).tendsto' _ _ (by simp [hτ₀])
  obtain ⟨τ, ⟨⟨⟨hτsol, hτdeg⟩, hτcomm⟩, ⟨hηpos, hηpath⟩, hwpos, hwpath⟩, hreg⟩ :=
    exists_regular_near (c := τ₀) hopen hB
      ((hdeg.and hcomm).and ((hηc.eventually hη).and (hwc.eventually hw)))
  have hcpt : IsCompact (gaugeRegion i₀ d F F ∩ B ⁻¹' {τ}) := by
    convert hcl.inter_right (isClosed_singleton.preimage hB.continuous) using 1
    ext z
    exact ⟨fun h => ⟨gaugeRegion_subset_closedGaugeRegion d _ _ h.1, h.2⟩,
      fun h => ⟨hτsol z h.1 h.2, h.2⟩⟩
  obtain ⟨hfin, hsum⟩ := tupleDegree_eq_finsum hopen hB hcpt hreg
  have hnc : ∀ p ∈ gaugeRegion i₀ d F F ∩ B ⁻¹' {τ}, ¬Commute (R p (i₀, 0)) (R p (i₀, 1)) :=
    fun p hp hc => hτcomm p (gaugeRegion_subset_closedGaugeRegion d _ _ hp.1) hp.2
      (commutatorElement_eq_one_iff_commute.2 hc)
  obtain ⟨κ, hκ, hκbad⟩ := exists_mem_notMem_of_mem_nhds_one
    (Eventually.and ((isOpen_lt continuous_const continuous_halfTrace).mem_nhds
      (show (0 : ℝ) < halfTrace (1 : SUTwoGroup) by simp [halfTrace_one]))
      (eventually_forall_squeeze_mem_single hU))
    (hfin.biUnion fun p hp => finite_setOf_conj_gauge (hnc p hp))
  refine ⟨κ, _, τ, _, rfl, by simp, hκ.1.le, hwpos.le, fun j => (hηpos j).le,
    fun s hs => ⟨fun l z hz e => ((hηpath s hs).2 l z hz e).1,
      fun z hz e => hUN (mk_mem_prod (hκ.2 s hs) (hηpath s hs).1) z hz e⟩,
    hwpath, hfin.toFinset, fun p => ?_, fun p hp => ?_, ?_⟩
  · rw [Finite.mem_toFinset]
    exact ⟨fun h => ⟨gaugeRegion_subset_closedGaugeRegion d _ _ h.1, h.2⟩,
      fun h => ⟨hτsol p h.1 h.2, h.2⟩⟩
  · rw [Finite.mem_toFinset] at hp
    refine ⟨hp.1, hreg p hp.1 hp.2, hnc p hp, fun h => hκbad (mem_biUnion hp ?_)⟩
    simpa [conjHandle, hi₀] using h
  · rw [← hτdeg, hsum, finsum_mem_eq_finite_toFinset_sum _ hfin]

/-- The rotation squeezed near a regular target splits into the constant rotation and the local
jumps. -/
theorem tupleDegree_squeeze_split (hi₀ : (i₀ : ℕ) = 0) (hd : 0 < d ∧ d ≤ 1)
    (hF : IsSmoothFamily fun _ => F) (hR : IsSmoothFamily fun _ => R)
    {κ w : SUTwoGroup} {τ η : SUTwoTuple (Fin g × Fin 2)} (hητ : η = update τ (i₀, 1) 1)
    (hwτ : w * τ (i₀, 1) = negOne) (hgood : IsGoodTarget i₀ d F R κ η)
    (hout : ∀ C, halfTrace C = d - 1 → d / 2 - 1 ≤ halfTrace (w * C))
    {P : Finset (SUTwoTuple (Fin g × Fin 2))}
    (hP : ∀ p, p ∈ P ↔ p ∈ closedGaugeRegion i₀ d F F ∧ handleMap (differenceMap F R p) = τ)
    (hκ : ∀ p ∈ P, ¬(gauge (conjHandle κ (R p) (i₀, 0)) (conjHandle κ (R p) (i₀, 1)) = 1 ∧
      0 ≤ (firstRow (conjHandle κ (R p) (i₀, 0))).1.im ∧
      0 ≤ (firstRow (conjHandle κ (R p) (i₀, 1))).2.re))
    {n : SUTwoTuple (Fin g × Fin 2) → ℤ}
    (hloc : ∀ p ∈ P, ∃ V, IsOpen V ∧ p ∈ V ∧ ∀ V', IsOpen V' → p ∈ V' → V' ⊆ V →
      ∃ ε > 0, ∀ d' (hd' : 0 < d' ∧ d' ≤ 1), d' < ε →
        tupleDegree
          (gaugeSystem F fun z =>
            conjHandle (κ * squeeze d' hd' 1 (w * ⁅F z (i₀, 0), F z (i₀, 1)⁆)) (R z))
          (V' ∩ gaugeRegion i₀ d F fun z =>
            conjHandle (κ * squeeze d' hd' 1 (w * ⁅F z (i₀, 0), F z (i₀, 1)⁆)) (R z)) η = n p) :
    ∃ (d' : ℝ) (hd' : 0 < d' ∧ d' ≤ 1), d' ≤ d / 2 ∧
      tupleDegree
          (gaugeSystem F fun z =>
            conjHandle (κ * squeeze d' hd' 1 (w * ⁅F z (i₀, 0), F z (i₀, 1)⁆)) (R z))
          (gaugeRegion i₀ d F fun z =>
            conjHandle (κ * squeeze d' hd' 1 (w * ⁅F z (i₀, 0), F z (i₀, 1)⁆)) (R z)) η =
        tupleDegree (gaugeSystem F fun z => conjHandle κ (R z))
          (gaugeRegion i₀ d F fun z => conjHandle κ (R z)) η + ∑ p ∈ P, n p := by
  classical
  have := CharacterVariety.compactSpace_suTwo
  set B := fun z => handleMap (differenceMap F R z) with hBdef
  set f := fun z => halfTrace (w * ⁅F z (i₀, 0), F z (i₀, 1)⁆) with hfdef
  have hB : Continuous B :=
    (IsSmoothFamily.comp isSmoothFamily_handleMap
      (IsSmoothFamily.differenceMap hF hR)).continuous
  have hCc : Continuous fun z => ⁅F z (i₀, 0), F z (i₀, 1)⁆ :=
    continuous_of_isSmoothValue ((hF (i₀, 0)).commutator (hF (i₀, 1)))
  have hfc : Continuous f := continuous_halfTrace.comp (continuous_const.mul hCc)
  have hf1 : ∀ z ∈ closedGaugeRegion i₀ d F F,
      B z = update τ (i₀, 1) ⁅F z (i₀, 0), F z (i₀, 1)⁆ → z ∉ P → -1 < f z := by
    intro z hz e hzP
    refine lt_of_le_of_ne (halfTrace_mem_Icc _).1 fun h => hzP ((hP z).2 ⟨hz, ?_⟩)
    have hC : ⁅F z (i₀, 0), F z (i₀, 1)⁆ = τ (i₀, 1) :=
      mul_left_cancel ((eq_negOne_of_halfTrace_eq h.symm).trans hwτ.symm)
    rw [hC, update_eq_self] at e
    exact e
  have hsys : ∀ {k : SUTwoGroup} {z}, gaugeSystem F (fun z => conjHandle k (R z)) z = η →
      B z = update τ (i₀, 1) ⁅F z (i₀, 0), F z (i₀, 1)⁆ ∧
        gauge (conjHandle k (R z) (i₀, 0)) (conjHandle k (R z) (i₀, 1)) = 1 := fun {k z} e => by
    simpa [hητ, update_idem, hBdef] using (gaugeSystem_eq_iff hi₀).1 e
  -- the solutions for the constant rotation keep away from the jump
  set K₀ := {z | z ∈ closedGaugeRegion i₀ d F (fun z => conjHandle κ (R z)) ∧
    gaugeSystem F (fun z => conjHandle κ (R z)) z = η}
  have hcκ : Continuous fun z => conjHandle κ (R z) :=
    continuous_conjHandle continuous_const hR.continuous
  have hK₀ : IsCompact K₀ := by
    refine (isCompact_closedGaugeRegion hF.continuous hcκ).inter_right (isClosed_eq ?_
      continuous_const)
    exact (hF.gaugeSystem (IsSmoothFamily.conjHandle (isSmoothValue_const κ) hR)).continuous
  obtain ⟨a, ha, haK⟩ := hK₀.exists_forall_le' (a := (-1 : ℝ)) hfc.continuousOn fun z hz =>
    hf1 z ⟨hz.1.1, hz.1.2.1, hz.1.2.1⟩ (hsys hz.2).1
      fun h => hκ z h ⟨(hsys hz.2).2, hz.1.2.2⟩
  set e := min (d / 2) ((a + 1) / 2) with hedef
  have he : 0 < e := lt_min (by linarith [hd.1]) (by linarith)
  have hea : e - 1 < a := by linarith [min_le_right (d / 2) ((a + 1) / 2)]
  -- neighbourhoods of the jump
  obtain ⟨U, hU, hUd⟩ := P.finite_toSet.t2_separation
  choose! V hVo hpV hV using hloc
  set V' := fun p => V p ∩ U p ∩ f ⁻¹' Iio (e - 1) with hV'def
  have hin : IsOpen (f ⁻¹' Iio (e - 1)) := isOpen_Iio.preimage hfc
  have hV'o : ∀ p ∈ P, IsOpen (V' p) := fun p hp => ((hVo p hp).inter (hU p).2).inter hin
  have hfP : ∀ p ∈ P, f p = -1 := fun p hp => by
    have h : ⁅F p (i₀, 0), F p (i₀, 1)⁆ = τ (i₀, 1) := by
      have h := congrFun ((hP p).1 hp).2 (i₀, 1)
      simpa [handleMap, differenceMap, hi₀] using h
    simp only [hfdef, h, hwτ, halfTrace_neg_one coe_negOne]
  have hpV' : ∀ p ∈ P, p ∈ V' p := fun p hp =>
    ⟨⟨hpV p hp, (hU p).1⟩, show f p < e - 1 by rw [hfP p hp]; linarith⟩
  choose! ε hε hdeg using fun p hp =>
    hV p hp (V' p) (hV'o p hp) (hpV' p hp) fun z hz => hz.1.1
  set U' := ⋃ p ∈ P, V' p with hU'def
  have hU'o : IsOpen U' := isOpen_biUnion hV'o
  have hK₁ : IsCompact ((closedGaugeRegion i₀ d F F ∩
      {z | B z = update τ (i₀, 1) ⁅F z (i₀, 0), F z (i₀, 1)⁆}) \ U') :=
    ((isCompact_closedGaugeRegion hF.continuous hF.continuous).inter_right
      (isClosed_eq hB (continuous_const.update (i₀, 1) hCc))).diff hU'o
  obtain ⟨b, hb, hbK⟩ := hK₁.exists_forall_le' (a := (-1 : ℝ)) hfc.continuousOn fun z hz =>
    hf1 z hz.1.1 hz.1.2 fun h => hz.2 (mem_iUnion₂.2 ⟨z, h, hpV' z h⟩)
  obtain ⟨d', ⟨hde, hdb, hdε⟩, hd0⟩ : ∃ d' : ℝ,
      (d' ≤ e ∧ d' ≤ b + 1 ∧ ∀ p ∈ P, d' < ε p) ∧ 0 < d' :=
    ((((eventually_le_nhds he).and ((eventually_le_nhds (by linarith)).and
      ((P.finite_toSet.eventually_all).2 fun p hp => eventually_lt_nhds (hε p hp)))).filter_mono
        nhdsWithin_le_nhds).and (eventually_mem_nhdsWithin (s := Ioi (0 : ℝ)))).exists
  have hd2 : d' ≤ d / 2 := hde.trans (min_le_left _ _)
  have hd' : 0 < d' ∧ d' ≤ 1 := ⟨hd0, by linarith [hd.2]⟩
  refine ⟨d', hd', hd2, ?_⟩
  set k := fun z => κ * squeeze d' hd' 1 (w * ⁅F z (i₀, 0), F z (i₀, 1)⁆) with hkdef
  have hk : IsSmoothValue fun _ => k :=
    (isSmoothValue_const κ).mul (((isSmoothValue_const w).mul
      ((hF (i₀, 0)).commutator (hF (i₀, 1)))).squeeze contDiff_const contDiff_const fun _ => hd')
  have hkκ : ∀ z, d' - 1 ≤ f z → k z = κ := fun z h => by
    simp only [hkdef]
    rw [squeeze_eq_one h, mul_one]
  set W := gaugeRegion i₀ d F fun z => conjHandle (k z) (R z) with hWdef
  set φ := gaugeSystem F fun z => conjHandle (k z) (R z) with hφdef
  set Wκ := gaugeRegion i₀ d F fun z => conjHandle κ (R z) with hWκdef
  set φκ := gaugeSystem F fun z => conjHandle κ (R z) with hφκdef
  have hφ : IsSmoothFamily fun _ => φ := hF.gaugeSystem (IsSmoothFamily.conjHandle hk hR)
  have hφκ : IsSmoothFamily fun _ => φκ :=
    hF.gaugeSystem (IsSmoothFamily.conjHandle (isSmoothValue_const κ) hR)
  have hW : IsOpen W :=
    isOpen_gaugeRegion_conjHandle hF.continuous hR.continuous (continuous_of_isSmoothValue hk)
  have hWκ : IsOpen Wκ :=
    isOpen_gaugeRegion_conjHandle hF.continuous hR.continuous continuous_const
  have htoK₀ : ∀ z, d' - 1 ≤ f z → z ∈ closedGaugeRegion i₀ d F (fun z => conjHandle (k z) (R z)) →
      φ z = η → z ∈ K₀ := fun z h hz hzη => by
    have hkz := hkκ z h
    refine ⟨⟨hz.1, hz.2.1, by simpa [hkz] using hz.2.2⟩, ?_⟩
    exact (gaugeSystem_congr rfl (by rw [hkz])).trans hzη
  obtain ⟨hc, -⟩ := isCompact_gaugeRegion_solutions hF.continuous hR.continuous
    (continuous_of_isSmoothValue hk) hgood.side fun z hz hzη h => by
      have hz₀ := htoK₀ z ((by linarith : d' - 1 ≤ d / 2 - 1).trans (hout _ h)) hz hzη
      exact hgood.frame z hz₀.1 hz₀.2 h
  obtain ⟨hcκ', -⟩ := isCompact_gaugeRegion_solutions (k := fun _ => κ) hF.continuous hR.continuous
    continuous_const hgood.side hgood.frame
  set out := f ⁻¹' Ioi (e - 1) with houtdef
  have houto : IsOpen out := isOpen_Ioi.preimage hfc
  have hzero : W ∩ φ ⁻¹' {η} ⊆ out ∪ U' := fun z hz => by
    rcases le_or_gt (d' - 1) (f z) with h | h
    · exact Or.inl (hea.trans_le (haK z
        (htoK₀ z h (gaugeRegion_subset_closedGaugeRegion d _ _ hz.1) hz.2)))
    · refine Or.inr (by_contra fun hzU => ?_)
      have h' := hbK z ⟨⟨⟨hz.1.1.le, ⟨hz.1.2.1.1.le, hz.1.2.1.2.le⟩, hz.1.2.1.1.le,
        hz.1.2.1.2.le⟩, (hsys ((gaugeSystem_conjHandle_apply k z).trans hz.2)).1⟩, hzU⟩
      linarith
  have hdisj : Disjoint (W ∩ out) (W ∩ U') := disjoint_left.2 fun z hzo hzu => by
    obtain ⟨p, -, hzp⟩ := mem_iUnion₂.1 hzu.2
    exact lt_irrefl (f z) ((show f z < e - 1 from hzp.2).trans hzo.2)
  have hout' : tupleDegree φ (W ∩ out) η = tupleDegree φκ Wκ η := by
    have hreg : W ∩ out = Wκ ∩ out := by
      ext z
      refine and_congr_left fun hz => ?_
      simp only [hWdef, hWκdef, gaugeRegion, mem_ofPred_eq,
        hkκ z (by linarith [show e - 1 < f z from hz])]
    rw [hreg, tupleDegree_mono hWκ (hWκ.inter houto) inter_subset_left hφκ hcκ' fun z hz =>
      ⟨hz.1, hea.trans_le (haK z ⟨gaugeRegion_subset_closedGaugeRegion d _ _ hz.1, hz.2⟩)⟩]
    exact tupleDegree_congr (hWκ.inter houto) fun z hz =>
      gaugeSystem_congr rfl (by rw [hkκ z (by linarith [show e - 1 < f z from hz.2])])
  have hcU : IsCompact ((W ∩ U') ∩ φ ⁻¹' {η}) := by
    have : (W ∩ U') ∩ φ ⁻¹' {η} = (W ∩ φ ⁻¹' {η}) \ out := by
      ext z
      refine ⟨fun hz => ⟨⟨hz.1.1, hz.2⟩, fun ho => ?_⟩, fun hz => ⟨⟨hz.1.1,
        (hzero hz.1).resolve_left hz.2⟩, hz.1.2⟩⟩
      exact disjoint_left.1 hdisj ⟨hz.1.1, ho⟩ hz.1
    rw [this]
    exact hc.diff houto
  have hin' : tupleDegree φ (W ∩ U') η = ∑ p ∈ P, n p := by
    have hWU : W ∩ U' = ⋃ p ∈ P, V' p ∩ W := by
      rw [hU'def, inter_comm, iUnion₂_inter]
    rw [hWU, tupleDegree_biUnion P (fun p hp => (hV'o p hp).inter hW) ?_ hφ (hWU ▸ hcU)]
    · exact Finset.sum_congr rfl fun p hp => hdeg p hp d' hd' (hdε p hp)
    · exact fun p hp q hq hpq =>
        (hUd hp hq hpq).mono (fun z hz => hz.1.1.2) fun z hz => hz.1.1.2
  have hWsub : W ∩ out ∪ W ∩ U' ⊆ W := union_subset inter_subset_left inter_subset_left
  rw [tupleDegree_mono hW ((hW.inter houto).union (hW.inter hU'o)) hWsub hφ hc
      fun z hz => (hzero hz).elim (fun h => .inl ⟨hz.1, h⟩) fun h => .inr ⟨hz.1, h⟩,
    tupleDegree_union (hW.inter houto) (hW.inter hU'o) hdisj hφ ?_, hout', hin']
  convert hc using 1
  ext z
  exact ⟨fun hz => ⟨hWsub hz.1, hz.2⟩, fun hz => ⟨(hzero hz).elim (fun h => .inl ⟨hz.1, h⟩)
    fun h => .inr ⟨hz.1, h⟩, hz.2⟩⟩

/-- The squeezed twist adds twice the degree of the handle map of the difference. -/
theorem tupleDegree_gaugeSystem_squeezedTwist (hi₀ : (i₀ : ℕ) = 0) (hd : 0 < d ∧ d ≤ 1)
    (hF : IsSmoothFamily fun _ => F) (hR : IsSmoothFamily fun _ => R)
    (hFr : ∀ z, relatorValue (F z) = 1) (hRr : ∀ z, relatorValue (R z) = 1)
    (hfr : ∀ z ∈ closedGaugeRegion i₀ d F R, gaugeSystem F R z = 1 →
      halfTrace ⁅F z (i₀, 0), F z (i₀, 1)⁆ ≠ d - 1) :
    tupleDegree (gaugeSystem F fun z => squeezedTwist d hd 1 (R z))
        (gaugeRegion i₀ d F fun z => squeezedTwist d hd 1 (R z)) 1 =
      tupleDegree (gaugeSystem F R) (gaugeRegion i₀ d F R) 1 +
        2 * tupleDegree (fun z => handleMap (differenceMap F R z))
          {z | halfTrace ⁅F z (i₀, 0), F z (i₀, 1)⁆ < d - 1 ∧
            0 < (firstRow (F z (i₀, 0))).1.im ∧ 0 < (firstRow (F z (i₀, 1))).2.re}
          (update 1 (i₀, 1) negOne) := by
  obtain ⟨κ, w, τ, η, hητ, hwτ, hκ, hw, hη, hgood, hout, P, hP, hPp, hdegB⟩ :=
    exists_generic_target hi₀ hd hF hR hFr hRr hfr
  have h0 : ∀ x : SUTwoGroup, squeeze 1 one_mem_radius 0 x = x := squeeze_zero
  have hgood0 : IsGoodTarget i₀ d F R κ η := by simpa [h0] using hgood 0 (by simp)
  have hloc : ∀ p ∈ P, ∃ V, IsOpen V ∧ p ∈ V ∧ ∀ V', IsOpen V' → p ∈ V' → V' ⊆ V →
      ∃ ε > 0, ∀ d' (hd' : 0 < d' ∧ d' ≤ 1), d' < ε →
        tupleDegree
          (gaugeSystem F fun z =>
            conjHandle (κ * squeeze d' hd' 1 (w * ⁅F z (i₀, 0), F z (i₀, 1)⁆)) (R z))
          (V' ∩ gaugeRegion i₀ d F fun z =>
            conjHandle (κ * squeeze d' hd' 1 (w * ⁅F z (i₀, 0), F z (i₀, 1)⁆)) (R z)) η =
          2 * (SignType.sign
            (differentialMatrix (fun z => handleMap (differenceMap F R z)) p).det : ℤ) := by
    intro p hp
    obtain ⟨hpreg, hdet, hnc, hbad⟩ := hPp p hp
    obtain ⟨-, hpτ⟩ := (hP p).1 hp
    rw [gaugeRegion_self] at hpreg
    have hC : ⁅F p (i₀, 0), F p (i₀, 1)⁆ = τ (i₀, 1) := by
      rw [← hpτ]
      simp [handleMap, differenceMap, hi₀]
    obtain ⟨V, hVo, hpV, hV⟩ := exists_tupleDegree_gaugeSystem_squeeze hi₀ hF hR
      (w := w) (κ := κ) hdet (hC ▸ hwτ) hpreg hnc hbad
    refine ⟨V, hVo, hpV, fun V' hV'o hpV' hV'V => ?_⟩
    obtain ⟨ε, hε, hεd⟩ := hV V' hV'o hpV' hV'V
    refine ⟨ε, hε, fun d' hd' hlt => ?_⟩
    have h := (hεd d' hd' hlt).2
    rwa [hpτ, ← hητ] at h
  obtain ⟨d', hd', hle, hsplit⟩ := tupleDegree_squeeze_split hi₀ hd hF hR hητ hwτ hgood0
    (fun C hC => by simpa [h0] using hout 0 (by simp) C hC) hP (fun p hp => (hPp p hp).2.2.2) hloc
  rw [tupleDegree_squeeze_commutator hi₀ hF hR hFr hRr hfr,
    tupleDegree_squeeze_eq hd hF hR hκ hw hη hgood
      ⟨fun l z hz e => ((eventually_inGaugeSides (d := d) hi₀ hd.2 hF.continuous hR.continuous hFr
        hRr).self_of_nhds l z hz e).1, by simpa using hfr⟩ hout hd' hle,
    hsplit, ← tupleDegree_rotation_eq hF hR hκ hη hgood, ← Finset.mul_sum, ← hdegB,
    gaugeRegion_self]

end Canon.CassonHeegaard

end
