/-
The gauge transformations and the conjugation which make the necks unitary.
-/
import Canon.Lemmas.SeibergWitten.Cylinder.EndLimit.UnitarySubseq
import Canon.Lemmas.SeibergWitten.Cylinder.NeckBridge.UnitaryConjugation

/-!
# The unitary gauge of a sequence by gauge transformations and one conjugation

The phases of a sequence are cut off near the third level and carried to the manifold.  The gauge
transformations less these phases, followed by the one conjugation by the phase at the first
index, turn the monopoles inside the second level into the images of the constant solution plus
the fields in the unitary gauge by what is left of the phases, which is one inside the fourth.

## Main definitions

* `SeibergWitten.Cylinder.conjugatedGauge`: a gauge image followed by a conjugation.

## Main results

* `SeibergWitten.Cylinder.IsUnitarySequence.exists_unitaryGauge`: the gauge transformations and
  the conjugation, with the reading of the result.
-/

open scoped Manifold ContDiff Quaternion Topology ComplexConjugate
open Set Filter Quaternion Manifold MeasureTheory Module
open Manifold.FrameHodge Manifold.SobolevEmbedding

noncomputable section

set_option maxSynthPendingDepth 3

namespace SeibergWitten.Cylinder

private abbrev C₇ : Type := ℍ[ℝ] × (Fin 3 → ℝ)

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {e : Fin 3 → (x : M) → TangentSpace I x} {he : IsLocalFrameOn I E ∞ e univ}
  {u : (x : M) → TangentSpace I x} {V : Set M} {τ : M → ℝ}

/-- The image of a configuration by a map to the circle, conjugated by a map to the unit
quaternions. -/
def conjugatedGauge (he : IsLocalFrameOn I E ∞ e univ) (u : (x : M) → TangentSpace I x)
    (q : M → ℍ[ℝ]) (G : M → ℂ) (v : M → C₇) (x : M) : C₇ :=
  ((gaugeField he u G v x).1 * q x, (gaugeField he u G v x).2 + conjugationForm he u q x)

/-- It is smooth. -/
theorem contMDiff_conjugatedGauge (he : IsLocalFrameOn I E ∞ e univ)
    (hu : ContMDiff I I.tangent ∞ (fun x => (⟨x, u x⟩ : TangentBundle I M)) ∧ ∀ x, u x ≠ 0)
    {q : M → ℍ[ℝ]} (hq : ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ q) {G : M → ℂ}
    (hG : ContMDiff I 𝓘(ℝ, ℂ) ∞ G) (hG1 : ∀ x, ‖G x‖ = 1) {v : M → C₇}
    (hv : ContMDiff I 𝓘(ℝ, C₇) ∞ v) :
    ContMDiff I 𝓘(ℝ, C₇) ∞ (conjugatedGauge he u q G v) := by
  have hg : ContMDiff I 𝓘(ℝ, C₇) ∞ (gaugeField he u G v) :=
    contMDiffOn_univ.1 (contMDiffOn_gaugeField he hu hG (fun x _ => hG1 x) hv)
  exact (contMDiff_bilin (ContinuousLinearMap.mul ℝ ℍ[ℝ])
    ((ContinuousLinearMap.fst ℝ ℍ[ℝ] (Fin 3 → ℝ)).contMDiff.comp hg) hq).prodMk_space
    (((ContinuousLinearMap.snd ℝ ℍ[ℝ] (Fin 3 → ℝ)).contMDiff.comp hg).add
      (contMDiff_conjugationForm (contMDiff_direction he u hu.1 hu.2) hq))

/-- Off a strip it does not see the parameter of the neck. -/
theorem IsCollar.conjugatedGauge_eq (hU : IsCollar he u V τ) (q : M → ℍ[ℝ]) (G : M → ℂ)
    (v : M → C₇) {m n : ℝ} (hm : 0 < m) (hmn : m ≤ n) {x : M}
    (hx : x ∈ (V ∩ τ ⁻¹' Icc (-(1 / m)) (1 / m))ᶜ) :
    conjugatedGauge (hU.isLocalFrameOn_stretchFrame (isNeckProfile_cappedProfile n)) u q G v x =
      conjugatedGauge (hU.isLocalFrameOn_stretchFrame (isNeckProfile_cappedProfile m)) u q G v
        x := by
  have hθ :
      conjugationForm (hU.isLocalFrameOn_stretchFrame (isNeckProfile_cappedProfile n)) u q x =
      conjugationForm (hU.isLocalFrameOn_stretchFrame (isNeckProfile_cappedProfile m)) u q x :=
    funext fun i => by
      simp only [conjugationForm, mulFrameVec,
        hU.direction_stretchFrame (isNeckProfile_cappedProfile n),
        hU.direction_stretchFrame (isNeckProfile_cappedProfile m),
        frameDeriv_cappedProfile_eq hm hmn hx]
  simp only [conjugatedGauge, gaugeField, hθ,
    hU.direction_stretchFrame (isNeckProfile_cappedProfile n),
    hU.direction_stretchFrame (isNeckProfile_cappedProfile m),
    frameDeriv_cappedProfile_eq hm hmn hx]

variable [FiniteDimensional ℝ E]

/-- **The reading of a conjugated gauge image**: where the conjugation is a phase `γ` it is the
constant solution plus the field in the unitary gauge moved by the quotient of the product of the
two maps by the phase of the configuration. -/
theorem IsNeckCoordinates.flatReading_conjugatedGauge {U : Set M} {Φ : (Fin 3 → ℝ) → M}
    {L : AddSubgroup (Fin 3 → ℝ)} {A : (Fin 3 → ℝ) ≃L[ℝ] (Fin 3 → ℝ)}
    (hΦ : IsNeckCoordinates he u U τ Φ L A) (hU : IsCollar he u V τ) (hUV : U ⊆ V)
    (hu : ContMDiff I I.tangent ∞ (fun x => (⟨x, u x⟩ : TangentBundle I M)) ∧ ∀ x, u x ≠ 0)
    (r t : ℝ) {q : M → ℍ[ℝ]} {γ G : M → ℂ} (hγ : ContMDiff I 𝓘(ℝ, ℂ) ∞ γ)
    (hG : ContMDiff I 𝓘(ℝ, ℂ) ∞ G) (hG1 : ∀ x, ‖G x‖ = 1) {v : M → C₇}
    (hv : ContMDiff I 𝓘(ℝ, C₇) ∞ v) {b : ℝ}
    (hα : ∀ x ∈ V, |τ x| < b → alphaSq (flatReading he u v x).1 ≠ 0)
    (hγ1 : ∀ x ∈ V, |τ x| < b → ‖γ x‖ = 1)
    (hq : ∀ x ∈ V, |τ x| < b → q x = spinorSMul (direction he u x) (γ x)⁻¹ 1)
    {y : Fin 3 → ℝ} (hy : y ∈ slab (neckLength t))
    (hb : |τ (neckChart Φ t y)| < b) :
    flatReading he u (conjugatedGauge
        (hU.isLocalFrameOn_stretchFrame (isNeckProfile_cappedProfile t)) u q G v)
        (neckChart Φ t y) =
      gaugedFlat (fun z => conj (unitaryPhase (flatReading he u v (neckChart Φ t z)).1) *
          (G (neckChart Φ t z) * γ (neckChart Φ t z)))
        (addReference r (readingUnitaryField he u r (neckChart Φ t) v)) y := by
  set het := hU.isLocalFrameOn_stretchFrame (isNeckProfile_cappedProfile t)
  have hdir := hU.direction_stretchFrame (isNeckProfile_cappedProfile t)
  set c := neckChart Φ t
  have hxV : c y ∈ V := hUV (hΦ.neckChart_mem hy).1
  have hR : IsOpen {x ∈ V | |τ x| < b} :=
    hU.contMDiffOn.continuousOn.abs.isOpen_inter_preimage hU.isOpen isOpen_Iio
  have hR' : {x ∈ V | |τ x| < b} ∈ 𝓝 (c y) := hR.mem_nhds ⟨hxV, hb⟩
  have hprod : ContMDiff I 𝓘(ℝ, ℂ) ∞ fun x => G x * γ x :=
    contMDiff_bilin (ContinuousLinearMap.mul ℝ ℂ) hG hγ
  have hconj : conjugatedGauge het u q G v (c y) =
      gaugeField het u (fun x => G x * γ x) v (c y) :=
    conjugate_gaugeField (by rw [hdir]; exact contMDiff_direction he u hu.1 hu.2)
      (fun x => by rw [hdir]; exact dotProduct_direction_self he u (hu.2 x))
      (hG.mdifferentiableAt (by simp)) (hγ.mdifferentiableAt (by simp))
      (fun h => by simpa [h] using hG1 (c y))
      (eventually_of_mem hR' fun x hx => hγ1 x hx.1 hx.2)
      (eventually_of_mem hR' fun x hx => by rw [hq x hx.1 hx.2, hdir]) v
  have hread : flatReading he u (conjugatedGauge het u q G v) (c y) =
      flatReading he u (gaugeField het u (fun x => G x * γ x) v) (c y) := by
    simp only [flatReading, hconj]
  have hT := (hΦ.isTorusCollar_neckChart t).contMDiffAt hy
  set F := fun z => flatReading he u v (c z)
  have hFd : ∀ᶠ z in 𝓝 y, DifferentiableAt ℝ (fun x => (F x).1) z ∧ alphaSq (F z).1 ≠ 0 ∧
      c z ∈ V ∧ |τ (c z)| < b := by
    filter_upwards [(isOpen_slab _).mem_nhds hy, hT.continuousAt.preimage_mem_nhds hR']
      with z hz hzR
    have hzT := (hΦ.isTorusCollar_neckChart t).contMDiffAt hz
    refine ⟨(contMDiffAt_iff_contDiffAt.1
      (((hU.toIsRotatedFlatRegion.contMDiffOn_flatReading hu.1 hu.2
        hv.contMDiffOn).contMDiffAt (hU.isOpen.mem_nhds hzR.1)).comp z hzT)).fst.differentiableAt
          (by simp), hα _ hzR.1 hzR.2, hzR.1, hzR.2⟩
  rw [hread, hΦ.flatReading_gaugeField hU hUV hy (hprod.mdifferentiableAt (by simp)) v,
    gaugedFlat_congr (z' := fun z => G (c z) * γ (c z))
      (f' := gaugedFlat (fun z => (unitaryPhase (F z).1)⁻¹)
        (addReference r (readingUnitaryField he u r c v))) EventuallyEq.rfl
      (eq_gaugedFlat_unitaryField r (hFd.mono fun z h => h.1) (hFd.mono fun z h => h.2.1))]
  have hP0 : (unitaryPhase (F y).1)⁻¹ ≠ 0 := inv_ne_zero fun h => by
    simpa [h] using norm_unitaryPhase hFd.self_of_nhds.2.1
  have hPd : DifferentiableAt ℝ (fun z => (unitaryPhase (F z).1)⁻¹) y :=
    (((contDiffAt_unitaryPhase hFd.self_of_nhds.2.1).differentiableAt (by simp)).comp y
      hFd.self_of_nhds.1).inv fun h => hP0 (by simp_all)
  have hGd : DifferentiableAt ℝ (fun z => G (c z) * γ (c z)) y :=
    (contMDiffAt_iff_contDiffAt.1 (hprod.contMDiffAt.comp y hT)).differentiableAt (by simp)
  have hG0 : G (c y) * γ (c y) ≠ 0 := fun h => by
    have : ‖G (c y) * γ (c y)‖ = 1 := by rw [norm_mul, hG1, hγ1 _ hxV hb, one_mul]
    simp [h] at this
  rw [gaugedFlat_gaugedFlat _ hPd hGd hP0 hG0]
  refine gaugedFlat_congr (hFd.mono fun z h => ?_) rfl
  simp only [F, Complex.inv_eq_conj (norm_unitaryPhase h.2.1)]

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [T2Space M] [CompactSpace M]
  {ι : Type*} [Finite ι] {U : ι → Set M} {Φ : ι → (Fin 3 → ℝ) → M}
  {L : ι → AddSubgroup (Fin 3 → ℝ)} {A : ι → (Fin 3 → ℝ) ≃L[ℝ] (Fin 3 → ℝ)}
  {hU : IsCollar he u V τ} {r D δ : ℝ} {N : ℕ → ℕ} {n : ℕ → ℝ} {v : ℕ → M → C₇}
  {g : ℕ → M → ℂ} {W : ι → ℕ → (Fin 3 → ℝ) → C₇} {θ : ι → ℕ → (Fin 3 → ℝ) → ℝ}

omit [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M] [CompactSpace M]
  [BoundarylessManifold I M] in
/-- **Phases carried to the manifold**, cut off between two levels. -/
theorem exists_phaseExtension (hΦ : ∀ a, IsNeckCoordinates he u (U a) τ (Φ a) (L a) (A a))
    (hdisj : Pairwise (Function.onFun Disjoint U)) {m M₁ M₂ : ℝ}
    (hM₁ : 4 ≤ M₁) (hM : M₁ < M₂) (hM₂ : M₂ ≤ m) {ρ : M → ℝ} (hρ : ContMDiff I 𝓘(ℝ) ∞ ρ)
    (hρ0 : ∀ x, (x ∈ V → 1 / M₂ ≤ |τ x|) → ρ x = 0) {θ : ι → (Fin 3 → ℝ) → ℝ}
    (hθ : ∀ a, ContDiffOn ℝ ∞ (θ a) (slab (neckLength m - stripDepth M₁)))
    (hper : ∀ a (i : Fin 3), i ≠ 2 → ∀ y, θ a (y + A a (Pi.single i 1)) = θ a y) :
    ∃ Θ : M → ℝ, ContMDiff I 𝓘(ℝ) ∞ Θ ∧ (∀ x, ρ x = 0 → Θ x = 0) ∧
      ∀ a, ∀ y ∈ slab (neckLength m), Θ (neckChart (Φ a) m y) =
        ρ (neckChart (Φ a) m y) * θ a y := by
  have _ := Fintype.ofFinite ι
  set ℓ := neckLength m
  set f : ι → (Fin 3 → ℝ) → ℝ := fun a y => ρ (neckChart (Φ a) m y) * θ a y
  have hfper : ∀ a, ∀ y ∈ slab ℓ, ∀ l ∈ L a, f a (y + l) = f a y := fun a y hy l hl => by
    obtain ⟨k, rfl⟩ := ((hΦ a).mem_periods l).1 hl
    simp only [f, ((hΦ a).isTorusCollar_neckChart m).apply_add hl hy,
      apply_add_of_periods (hper a) k y]
  have hρ0' : ∀ a, ∀ y ∈ slab ℓ, ℓ - stripDepth M₂ < |y 2| → ρ (neckChart (Φ a) m y) = 0 :=
    fun a y hy h => hρ0 _ fun _ => by
      rw [((hΦ a).neckChart_mem hy).2]
      exact le_of_lt (lt_of_not_ge fun h' =>
        (not_le.2 h) ((abs_neckTime_le_iff (by linarith) hM₂).1 h'))
  have h12 : stripDepth M₁ ≤ stripDepth M₂ := stripDepth_le_stripDepth (by linarith) hM.le
  have h12' : stripDepth M₁ < stripDepth M₂ := by
    refine lt_of_le_of_ne h12 fun h => ?_
    have h1 := arcLength_one_div (n := m) hM₁ (by linarith)
    rw [h, ← arcLength_one_div (n := m) (by linarith) hM₂] at h1
    exact (one_div_lt_one_div_of_lt (by linarith) hM).ne
      ((strictMono_arcLength (isNeckProfile_cappedProfile m)).injective h1).symm
  have hfs : ∀ a, ∀ y ∈ slab ℓ, ContDiffAt ℝ ∞ (f a) y := fun a y hy => by
    by_cases hy1 : |y 2| < ℓ - stripDepth M₁
    · exact (contMDiffAt_iff_contDiffAt.1 (hρ.contMDiffAt.comp y
        (((hΦ a).isTorusCollar_neckChart m).contMDiffAt hy))).mul
        ((hθ a).contDiffAt ((isOpen_slab _).mem_nhds (mem_slab.2 hy1)))
    · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [(isOpen_slab ℓ).mem_nhds hy, (isOpen_lt continuous_const
        (continuous_apply (2 : Fin 3)).abs).mem_nhds
          (show ℓ - stripDepth M₂ < |y 2| by linarith [not_lt.1 hy1])] with z hz hz2
      simp [f, hρ0' a z hz hz2]
  have hMsmooth : ∀ a, ContMDiff I 𝓘(ℝ) ∞
      (collarExtend (neckChart (Φ a) m) ℓ (fun _ => 0) (f a)) := fun a =>
    ((hΦ a).isTorusCollar_neckChart m).contMDiff_collarExtend contMDiff_const (hfper a) (hfs a)
      (ℓ' := max (ℓ - stripDepth M₂) (-1)) (max_lt (by
        have := stripDepth_le_neckLength (hM₁.trans (hM.le.trans hM₂))
        have h0 : 0 ≤ stripDepth M₁ := by
          simpa [stripDepth] using stripDepth_le_stripDepth (m := 4) four_pos hM₁
        linarith) (by
        have := stripDepth_le_neckLength (hM₁.trans (hM.le.trans hM₂))
        have h0 : 0 ≤ stripDepth m := by
          simpa [stripDepth] using
            stripDepth_le_stripDepth (m := 4) four_pos (hM₁.trans (hM.le.trans hM₂))
        linarith))
      fun y hy h => by simp [f, hρ0' a y hy ((le_max_left _ _).trans_lt h)]
  have hmem : ∀ b x, x ∈ neckChart (Φ b) m '' slab ℓ → x ∈ U b := by
    rintro b _ ⟨y, hy, rfl⟩
    exact ((hΦ b).neckChart_mem hy).1
  refine ⟨fun x => ∑ a, collarExtend (neckChart (Φ a) m) ℓ (fun _ => 0) (f a) x,
    contMDiff_finsetSum fun a _ => hMsmooth a, fun x hx => Finset.sum_eq_zero fun a _ => ?_,
    fun a y hy => ?_⟩
  · by_cases h : x ∈ neckChart (Φ a) m '' slab ℓ
    · obtain ⟨y, hy, rfl⟩ := h
      rw [((hΦ a).isTorusCollar_neckChart m).collarExtend_apply (hfper a) hy]
      simp [f, hx]
    · exact collarExtend_of_notMem _ _ h
  · show ∑ b, collarExtend (neckChart (Φ b) m) ℓ (fun _ => 0) (f b) (neckChart (Φ a) m y) = f a y
    refine (Finset.sum_eq_single a (fun b _ hb => ?_) (by simp)).trans
      (((hΦ a).isTorusCollar_neckChart m).collarExtend_apply (hfper a) hy)
    exact collarExtend_of_notMem _ _ fun h =>
      disjoint_left.1 (hdisj hb) (hmem b _ h) ((hΦ a).neckChart_mem hy).1

omit [BoundarylessManifold I M] in
/-- **The gauge transformations and the conjugation.** -/
theorem IsUnitarySequence.exists_unitaryGauge (h : IsUnitarySequence hU Φ A r D δ N n v g W θ)
    (hE : finrank ℝ E = 3)
    (hu : ContMDiff I I.tangent ∞ (fun x => (⟨x, u x⟩ : TangentBundle I M)) ∧ ∀ x, u x ≠ 0)
    (hΦ : ∀ a, IsNeckCoordinates he u (U a) τ (Φ a) (L a) (A a))
    (hdisj : Pairwise (Function.onFun Disjoint U)) (hUV : ∀ a, U a ⊆ V)
    (hcov : ∀ x ∈ V, |τ x| < 1 / 4 → ∃ a, x ∈ U a) :
    ∃ (q : M → ℍ[ℝ]) (G : ℕ → M → ℂ) (ρ : M → ℝ) (s : ℝ),
      ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ q ∧ (∀ x, normSq (q x) = 1) ∧
      (∀ x ∈ V, |τ x| < 1 / N 2 →
        star (q x) * imQ (direction he u x) * q x = imQ (direction he u x)) ∧
      (∀ k, ContMDiff I 𝓘(ℝ, ℂ) ∞ (G k)) ∧ (∀ k x, ‖G k x‖ = 1) ∧
      ContMDiff I 𝓘(ℝ) ∞ ρ ∧ 1 / (N 4 : ℝ) < s ∧
      (∀ k x, (x ∈ V → 1 / (N 3 : ℝ) ≤ |τ x|) → G k x = g k x) ∧
      (∀ a k (y : Fin 3 → ℝ), |y 2| < neckLength (N 9) - stripDepth (N 2) →
        flatReading he u (conjugatedGauge
            (hU.isLocalFrameOn_stretchFrame (isNeckProfile_cappedProfile (N 9))) u q (G k) (v k))
            (neckChart (Φ a) (N 9) y) =
          gaugedFlat (fun z => Complex.exp
              (((1 - ρ (neckChart (Φ a) (N 9) z)) * θ a k z : ℝ) * Complex.I))
            (addReference r (readingUnitaryField he u r (neckChart (Φ a) (N 9)) (v k))) y) ∧
      ∀ a k (t : ℝ) (y : Fin 3 → ℝ), y ∈ slab (neckLength t) →
        |neckTime (cappedProfile t) (y 2)| < s →
        flatReading he u (conjugatedGauge
            (hU.isLocalFrameOn_stretchFrame (isNeckProfile_cappedProfile t)) u q (G k) (v k))
            (neckChart (Φ a) t y) =
          addReference r (readingUnitaryField he u r (neckChart (Φ a) t) (v k)) y := by
  have _ := Fintype.ofFinite ι
  have hN4 : ∀ i, (4 : ℝ) ≤ N i := fun i => by exact_mod_cast h.four_le i
  have hpos : ∀ i, (0 : ℝ) < 1 / N i := fun i => one_div_pos.2 (by linarith [hN4 i])
  have hq4 : ∀ i, 1 / (N i : ℝ) ≤ 1 / 4 := fun i => one_div_le_one_div_of_le four_pos (hN4 i)
  have hlt : ∀ {i j : ℕ}, i < j → (1 / (N j : ℝ)) < 1 / N i := fun {i _} hij =>
    one_div_lt_one_div_of_lt (by linarith [hN4 i]) (by exact_mod_cast h.strictMono hij)
  set m : ℝ := (N 9 : ℝ) with hm
  set ℓ := neckLength m
  set P : ℕ → M → ℂ := fun k x => unitaryPhase (flatReading he u (v k) x).1
  have hP : ∀ k, ∀ x ∈ V, |τ x| < 1 / N 0 → ContMDiffAt I 𝓘(ℝ, ℂ) ∞ (P k) x := fun k x hx h0 =>
    (contDiffAt_unitaryPhase (h.alphaSq_ne_zero k x hx h0)).contMDiffAt.comp x
      ((ContinuousLinearMap.fst ℝ ℍ[ℝ] (Fin 3 → ℝ)).contDiff.contMDiff.contMDiffAt.comp x
        ((hU.toIsRotatedFlatRegion.contMDiffOn_flatReading hu.1 hu.2
          (h.contMDiff_config k).contMDiffOn).contMDiffAt (hU.isOpen.mem_nhds hx)))
  -- the phase of the conjugation
  obtain ⟨ζ₁, hζ₁, -, hζ₁1, hζ₁0⟩ := hU.exists_stripCutoff (hpos 1)
    (show (1 / (N 1 : ℝ)) < (1 / N 1 + 1 / N 0) / 2 by linarith [hlt (show 0 < 1 by norm_num)])
    (by linarith [hq4 0, hq4 1])
  set γ : M → ℂ := fun x => conj (g 0 x) * (ζ₁ x • P 0 x)
  have hγP : ∀ x ∈ V, |τ x| ≤ 1 / N 1 → γ x = conj (g 0 x) * P 0 x := fun x hx h1 => by
    simp [γ, hζ₁1 x hx h1]
  have hγ : ContMDiff I 𝓘(ℝ, ℂ) ∞ γ := by
    refine contMDiff_bilin (ContinuousLinearMap.mul ℝ ℂ)
      (Complex.conjCLE.toContinuousLinearMap.contMDiff.comp (h.contMDiff_gauge 0)) fun x => ?_
    by_cases hx : x ∈ V ∧ |τ x| < 1 / N 0
    · exact (hζ₁ x).smul (hP 0 x hx.1 hx.2)
    · refine (contMDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq ?_
      have hs : (1 / (N 1 : ℝ) + 1 / N 0) / 2 < 1 / N 0 := by
        linarith [hlt (show 0 < 1 by norm_num)]
      filter_upwards [(hU.isClosed_inter_preimage (r := (1 / (N 1 : ℝ) + 1 / N 0) / 2)
        (by linarith [hq4 0, hq4 1])).isOpen_compl.mem_nhds (notMem_strip_iff.2 fun hxV =>
          hs.trans_le (not_lt.1 fun h => hx ⟨hxV, h⟩))] with z hz
      simp [hζ₁0 z fun hzV => (notMem_strip_iff.1 hz hzV).le]
  have hγ1 : ∀ x ∈ V, |τ x| ≤ 1 / N 1 → ‖γ x‖ = 1 := fun x hx h1 => by
    simp [hγP x hx h1, h.norm_gauge, P,
      norm_unitaryPhase (h.alphaSq_ne_zero 0 x hx (h1.trans_lt (hlt one_pos)))]
  -- the conjugation
  set d := direction he u
  have hd : ContMDiff I 𝓘(ℝ, Fin 3 → ℝ) ∞ d := contMDiff_direction he u hu.1 hu.2
  obtain ⟨ζ₂, hζ₂, hζ₂I, hζ₂1, hζ₂0⟩ :=
    hU.exists_stripCutoff (hpos 2) (hlt (show 1 < 2 by norm_num)) (hq4 1)
  have hζ₂pos : ∀ x, 0 < ζ₂ x → x ∈ V ∧ |τ x| < 1 / N 1 := fun x hx => by
    by_contra hne
    rw [hζ₂0 x fun hxV => not_lt.1 fun h => hne ⟨hxV, h⟩] at hx
    exact lt_irrefl _ hx
  set f₀ : M → C₇ := fun x => ((γ x).re • (1 : ℍ[ℝ]) + (-(γ x).im) • imQ (d x), 0)
  have hf₀ : ContMDiff I 𝓘(ℝ, C₇) ∞ f₀ :=
    (((Complex.reCLM.contMDiff.comp hγ).smul contMDiff_const).add
      (((Complex.imCLM.contMDiff.comp hγ).neg).smul (imQCLM.contMDiff.comp hd))).prodMk_space
      contMDiff_const
  have hf₀p : ∀ x ∈ V, |τ x| < 1 / N 1 → alphaSq (flatReading he u f₀ x).1 = 1 ∧
      unitaryPhase (flatReading he u f₀ x).1 = γ x := fun x hx h1 => by
    have h2 := hU.direction_two x hx
    have hn := hU.sum_direction_sq x hx
    simp only [Fin.sum_univ_three] at hn
    have hre : (flatReading he u f₀ x).1.re = (γ x).re := by
      simp [flatReading, rotQ, f₀, imQ_re]
    have him : (flatReading he u f₀ x).1.imI = -(γ x).im := by
      simp only [flatReading, rotQ, f₀, axisTurn, imVec, Matrix.mulVec, dotProduct,
        Fin.sum_univ_three, d]
      simp [imQ_imI, imQ_imJ, imQ_imK, h2]
      linear_combination -(γ x).im * hn + (γ x).im * (direction he u x 2) * h2
    have hnorm : (γ x).re ^ 2 + (γ x).im ^ 2 = 1 := by
      rw [sq, sq, ← Complex.normSq_apply, Complex.normSq_eq_norm_sq, hγ1 x hx h1.le, one_pow]
    have hα : alphaSq (flatReading he u f₀ x).1 = 1 := by
      simp only [alphaSq, hre, him]
      linarith [neg_sq (γ x).im]
    refine ⟨hα, ?_⟩
    simp only [unitaryPhase, hα, Real.sqrt_one, div_one, hre, him, neg_neg]
    exact Complex.re_add_im (γ x)
  have := secondCountableTopology_of_compact he
  obtain ⟨q, hq, hq1, hqP⟩ := exists_conjugation_unitaryPhase hE hd
    (fun x => dotProduct_direction_self he u (hu.2 x)) hζ₂ hf₀ (T := 0)
    (fun x hx => hU.direction_two x (hζ₂pos x hx).1) fun x hx => by
      rw [(hf₀p x (hζ₂pos x hx).1 (hζ₂pos x hx).2).1]
      exact one_ne_zero
  have hqγ : ∀ x ∈ V, |τ x| < 1 / N 2 → q x = spinorSMul (d x) (γ x)⁻¹ 1 := fun x hx h2 => by
    have hz : ζ₂ x = 1 := hζ₂1 x hx h2.le
    rw [hqP x (by rw [hz]; norm_num),
      (hf₀p x hx (h2.trans (hlt (show 1 < 2 by norm_num)))).2]
  -- the cut phases
  set s : ℝ := (1 / N 4 + 1 / N 3) / 2
  have hs4 : 1 / (N 4 : ℝ) < s := by
    simp only [s]
    linarith [hlt (show 3 < 4 by norm_num)]
  have hs3 : s < 1 / (N 3 : ℝ) := by
    simp only [s]
    linarith [hlt (show 3 < 4 by norm_num)]
  obtain ⟨ρ, hρ, -, hρ1, hρ0⟩ := hU.exists_stripCutoff (lt_trans (hpos 4) hs4) hs3 (hq4 3)
  choose Θ hΘ hΘ0 hΘρ using fun k => exists_phaseExtension hΦ hdisj (hN4 1)
    (show (N 1 : ℝ) < N 3 by exact_mod_cast h.strictMono (show 1 < 3 by norm_num))
    (show (N 3 : ℝ) ≤ m from Nat.cast_le.2 (h.strictMono.monotone (show 3 ≤ 9 by norm_num)))
    hρ hρ0 (θ := fun a => θ a k) (fun a => h.contDiffOn_phase a k) fun a => h.phase_periodic a k
  set G : ℕ → M → ℂ := fun k x => g k x * Complex.exp ((-Θ k x : ℝ) * Complex.I)
  have hG : ∀ k, ContMDiff I 𝓘(ℝ, ℂ) ∞ (G k) := fun k =>
    contMDiff_bilin (ContinuousLinearMap.mul ℝ ℂ) (h.contMDiff_gauge k)
      ((Complex.contDiff_exp.comp (Complex.ofRealCLM.contDiff.mul contDiff_const)).contMDiff.comp
        (hΘ k).neg)
  have hG1 : ∀ k x, ‖G k x‖ = 1 := fun k x => by
    simp [G, h.norm_gauge, Complex.norm_exp]
  -- what is left of the phases
  have hleft : ∀ k x, x ∈ V → |τ x| < 1 / N 2 → ∃ a y, y ∈ slab ℓ ∧ neckChart (Φ a) m y = x ∧
      conj (P k x) * (G k x * γ x) = Complex.exp (((1 - ρ x) * θ a k y : ℝ) * Complex.I) := by
    intro k x hx h2
    have h4 : |τ x| < 1 / 4 := h2.trans_le (hq4 2)
    obtain ⟨a, ha⟩ := hcov x hx h4
    obtain ⟨y, hy, rfl⟩ := (hΦ a).exists_neckChart_eq m ha h4
    have h1 : |τ (neckChart (Φ a) m y)| < 1 / N 1 := h2.trans (hlt (show 1 < 2 by norm_num))
    have hy1 : y ∈ slab (ℓ - stripDepth (N 1)) := mem_slab.2 <|
      (abs_neckTime_lt_iff (hN4 1)
        (Nat.cast_le.2 (h.strictMono.monotone (show 1 ≤ 9 by norm_num)))).1
        (by rwa [← ((hΦ a).neckChart_mem hy).2])
    refine ⟨a, y, hy, rfl, ?_⟩
    set x := neckChart (Φ a) m y
    have e1 : g k x * conj (P k x) =
        g 0 x * conj (P 0 x) * Complex.exp (θ a k y * Complex.I) := h.phase_eq a k y hy1
    have e2 : g 0 x * conj (g 0 x) = 1 := by
      rw [Complex.mul_conj', h.norm_gauge]
      norm_num
    have e3 : P 0 x * conj (P 0 x) = 1 := by
      rw [Complex.mul_conj', show ‖P 0 x‖ = 1 from
        norm_unitaryPhase (h.alphaSq_ne_zero 0 x hx (h1.trans (hlt one_pos)))]
      norm_num
    have e4 : Complex.exp (((1 - ρ x) * θ a k y : ℝ) * Complex.I) =
        Complex.exp (θ a k y * Complex.I) * Complex.exp ((-Θ k x : ℝ) * Complex.I) := by
      rw [← Complex.exp_add, hΘρ k a y hy]
      congr 1
      push_cast
      ring
    rw [e4, hγP x hx h1.le]
    simp only [G]
    linear_combination (conj (g 0 x) * P 0 x * Complex.exp ((-Θ k x : ℝ) * Complex.I)) * e1 +
      (P 0 x * conj (P 0 x) * Complex.exp (θ a k y * Complex.I) *
        Complex.exp ((-Θ k x : ℝ) * Complex.I)) * e2 +
      (Complex.exp (θ a k y * Complex.I) * Complex.exp ((-Θ k x : ℝ) * Complex.I)) * e3
  have hread : ∀ a k (t : ℝ) (y : Fin 3 → ℝ), y ∈ slab (neckLength t) →
      |τ (neckChart (Φ a) t y)| < 1 / N 2 →
      flatReading he u (conjugatedGauge
          (hU.isLocalFrameOn_stretchFrame (isNeckProfile_cappedProfile t)) u q (G k) (v k))
          (neckChart (Φ a) t y) =
        gaugedFlat (fun z => conj (P k (neckChart (Φ a) t z)) *
            (G k (neckChart (Φ a) t z) * γ (neckChart (Φ a) t z)))
          (addReference r (readingUnitaryField he u r (neckChart (Φ a) t) (v k))) y :=
    fun a k t y hy hb => (hΦ a).flatReading_conjugatedGauge hU (hUV a) hu r t hγ (hG k) (hG1 k)
      (h.contMDiff_config k)
      (fun x hx hxb => h.alphaSq_ne_zero k x hx (hxb.trans (hlt (show 0 < 2 by norm_num))))
      (fun x hx hxb => hγ1 x hx (hxb.trans (hlt (show 1 < 2 by norm_num))).le) hqγ hy hb
  refine ⟨q, G, ρ, s, hq, hq1, fun x hx h2 => ?_, hG, hG1, hρ, hs4, fun k x hx => ?_,
    fun a k y hy => ?_, fun a k t y hy hys => ?_⟩
  · rw [hqγ x hx h2]
    exact star_spinorSMul_one_mul (dotProduct_direction_self he u (hu.2 x))
      (hγ1 x hx (h2.trans (hlt (show 1 < 2 by norm_num))).le)
  · simp [G, hΘ0 k x (hρ0 x hx)]
  · have h29 : (N 2 : ℝ) ≤ m := Nat.cast_le.2 (h.strictMono.monotone (show 2 ≤ 9 by norm_num))
    have hmem : ∀ z : Fin 3 → ℝ, |z 2| < ℓ - stripDepth (N 2) → z ∈ slab ℓ ∧
        neckChart (Φ a) m z ∈ V ∧ |τ (neckChart (Φ a) m z)| < 1 / N 2 := fun z hz => by
      have h1 := (abs_neckTime_lt_iff (hN4 2) h29).2 hz
      have hzs : z ∈ slab ℓ := mem_slab.2 ((abs_neckTime_lt m).1 (h1.trans_le (hq4 2)))
      exact ⟨hzs, hUV a ((hΦ a).neckChart_mem hzs).1,
        by rwa [((hΦ a).neckChart_mem hzs).2]⟩
    obtain ⟨hys, hyV, hy2⟩ := hmem y hy
    rw [hread a k m y hys hy2]
    refine gaugedFlat_congr ?_ rfl
    filter_upwards [(isOpen_slab (ℓ - stripDepth (N 2))).mem_nhds (mem_slab.2 hy)] with z hz
    obtain ⟨hzs, hzV, hz2⟩ := hmem z (mem_slab.1 hz)
    obtain ⟨b, w, hw, hwz, hval⟩ := hleft k _ hzV hz2
    have hb : b = a := by
      by_contra hne
      exact disjoint_left.1 (hdisj hne) (hwz ▸ ((hΦ b).neckChart_mem hw).1)
        ((hΦ a).neckChart_mem hzs).1
    subst hb
    have hl := (((hΦ b).isTorusCollar_neckChart m).eq_iff z hzs w hw).1 hwz.symm
    obtain ⟨j, hj⟩ := ((hΦ b).mem_periods _).1 hl
    rw [hval, show θ b k w = θ b k z by
      rw [← sub_add_cancel w z, hj, add_comm, apply_add_of_periods (h.phase_periodic b k) j z]]
  · have hys2 : |τ (neckChart (Φ a) t y)| < s := by
      rwa [((hΦ a).neckChart_mem hy).2]
    rw [hread a k t y hy (hys2.trans (hs3.trans (hlt (show 2 < 3 by norm_num))))]
    refine (gaugedFlat_congr ?_ rfl).trans (gaugedFlat_one _ y)
    filter_upwards [(isOpen_slab _).mem_nhds hy, ((contDiff_neckTime
      (isNeckProfile_cappedProfile t)).1.continuous.comp (continuous_apply (2 : Fin 3))).abs.tendsto
        y |>.eventually (Iio_mem_nhds hys)] with z hz hzs
    have hzV : neckChart (Φ a) t z ∈ V := hUV a ((hΦ a).neckChart_mem hz).1
    have hz3 : |τ (neckChart (Φ a) t z)| < s := by
      rw [((hΦ a).neckChart_mem hz).2]
      exact hzs
    obtain ⟨b, w, -, -, hval⟩ := hleft k _ hzV (hz3.trans (hs3.trans (hlt (by norm_num))))
    rw [hval, hρ1 _ hzV hz3.le]
    simp

end SeibergWitten.Cylinder

end
