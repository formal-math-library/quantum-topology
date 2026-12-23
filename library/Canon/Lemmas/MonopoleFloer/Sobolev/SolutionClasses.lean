/-
The moduli space of monopoles on the cylinder, formed from configurations of Sobolev class.
-/
import Canon.Lemmas.MonopoleFloer.Moduli.Solutions
import Canon.Lemmas.MonopoleFloer.Sobolev.CylinderSolutions
import Canon.Lemmas.FurtherProofs.PropertyP.End.OrientedFrame

/-!
# Classes of solutions

The solutions of the perturbed monopole equations on the cylinder `ℝ × Y` may be formed in class
`L²_k` on compact sets, modulo gauge transformations of class `L²_{k+1}`, or from smooth
configurations, modulo smooth gauge transformations.  For `k ≥ 4` the classes are the same.

## Main definition

* `MonopoleFloer.CylinderField.IsWeaklyEquivalent he u P P'`: gauge equivalence of configurations of
  Sobolev class.

## Main results

* `MonopoleFloer.IsSobolevMonopole.exists_isCylinderMonopole`: solutions are smooth up to gauge.
* `MonopoleFloer.bijOn_sobolevModuli`: **the two moduli spaces**.
* `MonopoleFloer.bijOn_sobolevModuli_gaugeOrbit`: the solutions between two critical points.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold MeasureTheory Filter
open InstantonFloer (cylinderFrame isLocalFrameOn_cylinderFrame)
open SeibergWitten (direction direction_sq_add_sq_add_sq spinorSMul spinorSMul_smul
  spinorSMul_spinorSMul)
open FurtherProofs.MonopoleKnot
open FurtherProofs.PropertyP (frameDeriv_cylinderFrame_succ frameDeriv_cylinderFrame_zero)

noncomputable section

namespace MonopoleFloer

namespace CylinderField

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
  (u : (x : Y) → TangentSpace (𝓡 3) x)

/-- Two configurations on the cylinder differ by a gauge transformation `g` with continuous first
derivatives, and by the choice of the spinor on the ray.  Here `2 g⁻¹ dg` is the difference of the
connections.  So for configurations of class `L²_k` on compact sets, where `k ≥ 4`, these are the
gauge transformations of class `L²_{k+1}`. -/
def IsWeaklyEquivalent (P P' : CylinderField Y) : Prop :=
  ∃ (g : ℝ → Y → ℂ) (r : ℝ), ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℂ) 1 (fun p : ℝ × Y => g p.1 p.2) ∧
    (∀ t y, ‖g t y‖ = 1) ∧ 0 < r ∧ P' = P.gauge he u g r

variable {he u}

/-- Smooth gauge transformations have continuous first derivatives. -/
theorem IsEquivalent.isWeaklyEquivalent {P P' : CylinderField Y} (h : P.IsEquivalent he u P') :
    P.IsWeaklyEquivalent he u P' := by
  obtain ⟨g, r, hg, h1, hr, rfl⟩ := h
  exact ⟨g, r, hg.of_le (by simp), h1, hr, rfl⟩

/-- Products of transformations with continuous first derivatives. -/
theorem gauge_gauge_of_contMDiff_one (hu0 : ∀ y, u y ≠ 0) {g h : ℝ → Y → ℂ}
    (hg : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℂ) 1 fun p : ℝ × Y => g p.1 p.2)
    (hg1 : ∀ t y, ‖g t y‖ = 1)
    (hh : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℂ) 1 fun p : ℝ × Y => h p.1 p.2)
    (hh1 : ∀ t y, ‖h t y‖ = 1) (r s : ℝ) (P : CylinderField Y) :
    (P.gauge he u h s).gauge he u g r = P.gauge he u (fun t y => h t y * g t y) (r * s) := by
  have h0 {f : ℝ → Y → ℂ} (hf : ∀ t y, ‖f t y‖ = 1) (t : ℝ) (y : Y) : f t y ≠ 0 :=
    norm_ne_zero_iff.1 (by simp [hf])
  have hi {a b a' b' : ℂ} (ha : a ≠ 0) (hb : b ≠ 0) :
      (a * b)⁻¹ * (a' * b + a * b') = a⁻¹ * a' + b⁻¹ * b' := by
    field_simp
  have ht {f : ℝ → Y → ℂ}
      (hf : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℂ) 1 fun p : ℝ × Y => f p.1 p.2) (t : ℝ) (y : Y) :
      DifferentiableAt ℝ (fun s => f s y) t :=
    (hf.comp (contMDiff_id.prodMk contMDiff_const)).contDiff.differentiable one_ne_zero t
  have hs {f : ℝ → Y → ℂ}
      (hf : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℂ) 1 fun p : ℝ × Y => f p.1 p.2) (t : ℝ) (y : Y) :
      MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℂ) (f t) y :=
    (hf.comp (contMDiff_const.prodMk contMDiff_id)).mdifferentiableAt one_ne_zero
  refine CylinderField.ext (funext fun t => funext fun y => ?_) (funext fun t => Prod.ext
    (funext fun y => funext fun k => ?_) (funext fun y => ?_)) ?_
  · simp only [gauge, deriv_fun_mul (ht hh t y) (ht hg t y), hi (h0 hh1 t y) (h0 hg1 t y),
      Complex.add_im]
    ring
  · have h1 : (h t y * g t y)⁻¹ * frameDeriv e k (fun z => h t z * g t z) y =
        (h t y)⁻¹ * frameDeriv e k (h t) y + (g t y)⁻¹ * frameDeriv e k (g t) y := by
      rw [frameDeriv_fun_mul e k (hs hh t y) (hs hg t y), add_comm (h t y * _),
        hi (h0 hh1 t y) (h0 hg1 t y)]
    simp only [gauge, gaugeField, h1, Complex.add_im]
    ring
  · simp only [gauge, gaugeField, Pi.smul_apply, spinorSMul_smul, smul_smul,
      spinorSMul_spinorSMul (direction_sq_add_sq_add_sq he u (hu0 y))]
  · simp only [gauge, mul_inv, mul_assoc]

/-- **Weak equivalence** of configurations on the cylinder. -/
theorem equivalence_isWeaklyEquivalent (hu0 : ∀ y, u y ≠ 0) :
    Equivalence (IsWeaklyEquivalent (e := e) he u) where
  refl P := ⟨fun _ _ => 1, 1, contMDiff_const, fun _ _ => norm_one, one_pos, P.gauge_one.symm⟩
  symm := by
    rintro P _ ⟨g, r, hg, hg1, hr, rfl⟩
    have hg' : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℂ) 1 fun p : ℝ × Y => (g p.1 p.2)⁻¹ :=
      ((Complex.conjCLE : ℂ →L[ℝ] ℂ).contMDiff.comp hg).congr fun p =>
        Complex.inv_eq_conj (hg1 _ _)
    refine ⟨fun t y => (g t y)⁻¹, r⁻¹, hg', fun t y => by simp [hg1], inv_pos.2 hr, ?_⟩
    rw [gauge_gauge_of_contMDiff_one hu0 hg' (fun t y => by simp [hg1]) hg hg1,
      inv_mul_cancel₀ hr.ne']
    have h1 (t y) : g t y * (g t y)⁻¹ = 1 := mul_inv_cancel₀ (norm_ne_zero_iff.1 (by simp [hg1]))
    simp only [h1, gauge_one]
  trans := by
    rintro P _ _ ⟨h, s, hh, hh1, hs, rfl⟩ ⟨g, r, hg, hg1, hr, rfl⟩
    exact ⟨_, r * s, (contDiff_mul (𝕜 := ℝ) (𝔸 := ℂ)).comp_contMDiff (hh.prodMk_space hg),
      fun t y => by simp [hg1, hh1], mul_pos hr hs,
        gauge_gauge_of_contMDiff_one hu0 hg hg1 hh hh1 r s P⟩

end CylinderField

section Solutions

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y]
  {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (x : Y) → TangentSpace (𝓡 3) x} {q : Field Y → Field Y}

omit [MeasurableSpace Y] [BorelSpace Y] in
/-- **Smooth solutions** that differ by a gauge transformation with continuous first derivatives
differ by a smooth one. -/
theorem IsCylinderMonopole.isWeaklyEquivalent_iff {P P' : CylinderField Y}
    (hP : IsCylinderMonopole he u q P) (hP' : IsCylinderMonopole he u q P') :
    P.IsWeaklyEquivalent he u P' ↔ P.IsEquivalent he u P' := by
  refine ⟨?_, fun h => h.isWeaklyEquivalent⟩
  rintro ⟨g, r, hg, h1, hr, rfl⟩
  refine ⟨g, r, ?_, h1, hr, rfl⟩
  refine contMDiff_of_im_inv_mul_frameDeriv (isLocalFrameOn_cylinderFrame he) hg
    (fun p => h1 p.1 p.2) (Fin.cases ?_ fun k => ?_)
  · refine ((hP.contMDiff_time.sub hP'.contMDiff_time).div_const 2).congr fun p => ?_
    rw [frameDeriv_cylinderFrame_zero (hg.mdifferentiableAt one_ne_zero)]
    simp [CylinderField.gauge]
  · refine (((contMDiff_pi_space.1 hP.isSmoothFamily.1 k).sub
      (contMDiff_pi_space.1 hP'.isSmoothFamily.1 k)).div_const 2).congr fun p => ?_
    rw [frameDeriv_cylinderFrame_succ (hg.mdifferentiableAt one_ne_zero)]
    simp [CylinderField.gauge, gaugeField]

/-- Smooth solutions are solutions of Sobolev class. -/
theorem IsCylinderMonopole.isSobolevMonopole {P : CylinderField Y}
    (hP : IsCylinderMonopole he u q P) (k : ℕ) : IsSobolevMonopole he u q k P := by
  refine ⟨hP.scale_nonneg, hP.exists_ne_zero, fun _ => P.time, fun _ => P.fields,
    ⟨fun _ => contMDiff_slabField hP.contMDiff_time hP.isSmoothFamily, fun K hK => ?_⟩,
    fun p => tendsto_const_nhds, fun K hK => ?_⟩
  · simp only [sub_self]
    exact tendsto_const_nhds.congr fun _ => sobolevSize_fun_zero.symm
  · have h1 : (cylinderField fun t => gaugeVelocity he u P.time P.fields t +
        rayGradient he u q P.scale (P.fields t)) = 0 := funext fun p => by
      simp [cylinderField, hP.gaugeVelocity_eq]
    simp only [h1, eLpNorm_zero]
    exact tendsto_const_nhds

end Solutions

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y] [T2Space Y]
  [ConnectedSpace Y] {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (x : Y) → TangentSpace (𝓡 3) x} {q : Field Y → Field Y}
  (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
    (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0) (hq : IsTame he u q)
  {k : ℕ} (hk : 4 ≤ k)
include hu hu0 hq hk

/-- **Solutions of Sobolev class are smooth up to gauge.** -/
theorem IsSobolevMonopole.exists_isCylinderMonopole {P : CylinderField Y}
    (hP : IsSobolevMonopole he u q k P) :
    ∃ P', IsCylinderMonopole he u q P' ∧ P.IsWeaklyEquivalent he u P' := by
  obtain ⟨o, e, rfl⟩ := FurtherProofs.PropertyP.exists_orientedFrame he
  obtain ⟨θ, hθ, h⟩ := hP.exists_phase hu hu0 hq hk
  refine ⟨_, h, _, 1, ?_, fun t y => Complex.norm_exp_ofReal_mul_I _, one_pos, rfl⟩
  exact ((show ContDiff ℝ 1 fun t : ℝ => Complex.exp (t * Complex.I) from
    (Complex.ofRealCLM.contDiff.mul contDiff_const).cexp).comp_contMDiff hθ)

/-- **The moduli space of monopoles on the cylinder** can be formed from configurations of class
`L²_k` on compact sets, for `k ≥ 4`, or from smooth ones: each class of solutions of Sobolev class
contains exactly one class of smooth solutions. -/
theorem bijOn_sobolevModuli :
    BijOn (fun M => {P' | IsSobolevMonopole he u q k P' ∧ ∃ P ∈ M, P.IsWeaklyEquivalent he u P'})
      {M | ∃ P, IsCylinderMonopole he u q P ∧ M = {P' | P.IsEquivalent he u P'}}
      {M | ∃ P, IsSobolevMonopole he u q k P ∧
        M = {P' | IsSobolevMonopole he u q k P' ∧ P.IsWeaklyEquivalent he u P'}} := by
  have hE := CylinderField.equivalence_isEquivalent (he := he) hu0
  have hW := CylinderField.equivalence_isWeaklyEquivalent (he := he) hu0
  have h1 {P Q : CylinderField Y} (h : P.IsWeaklyEquivalent he u Q) :
      {P' | IsSobolevMonopole he u q k P' ∧ ∃ P₁ ∈ {P₁ | P.IsEquivalent he u P₁},
        P₁.IsWeaklyEquivalent he u P'} =
          {P' | IsSobolevMonopole he u q k P' ∧ Q.IsWeaklyEquivalent he u P'} :=
    Set.ext fun P' => and_congr_right fun _ =>
      ⟨fun ⟨P₁, h1, h2⟩ => hW.trans (hW.symm h) (hW.trans h1.isWeaklyEquivalent h2),
        fun h1 => ⟨P, hE.refl P, hW.trans h h1⟩⟩
  refine ⟨?_, ?_, ?_⟩
  · rintro _ ⟨P, hP, rfl⟩
    exact ⟨P, hP.isSobolevMonopole k, h1 (hW.refl P)⟩
  · rintro _ ⟨P, hP, rfl⟩ _ ⟨Q, hQ, rfl⟩ h
    obtain ⟨-, P₁, h2, h3⟩ := h.superset ⟨hQ.isSobolevMonopole k, Q, hE.refl Q, hW.refl Q⟩
    have h4 := (hP.isWeaklyEquivalent_iff hQ).1 (hW.trans h2.isWeaklyEquivalent h3)
    exact Set.ext fun P' => ⟨hE.trans (hE.symm h4), hE.trans h4⟩
  · rintro _ ⟨P, hP, rfl⟩
    obtain ⟨Q, hQ, h⟩ := hP.exists_isCylinderMonopole hu hu0 hq hk
    exact ⟨_, ⟨Q, hQ, rfl⟩, h1 (hW.symm h)⟩

omit [ConnectedSpace Y] hk in
/-- Gauge transformations that are constant in time preserve the restrictions to the slices of
solutions in temporal gauge. -/
theorem exists_slice_eq_of_mem_gaugeOrbit {P : CylinderField Y} (hP : IsCylinderMonopole he u q P)
    (h0 : P.time = 0) {γ : ℝ → BlownUp Y} (hγ : γ ∈ gaugeOrbit he u (P.slice e)) :
    ∃ Q, IsCylinderMonopole he u q Q ∧ Q.time = 0 ∧ Q.slice e = γ ∧ P.IsEquivalent he u Q := by
  have h1 : IsTrajectoryOn he u (fun _ => q) univ γ := by
    obtain ⟨o, e, rfl⟩ := FurtherProofs.PropertyP.exists_orientedFrame he
    obtain ⟨g, hg, rfl⟩ := hγ
    exact (hP.isTrajectoryOn_slice hu hu0 hq h0).gauge hu hu0 (fun _ => hq) hg
  obtain ⟨Q, hQ, hQ0, rfl⟩ := h1.exists_isCylinderMonopole hu hu0 hq
  exact ⟨Q, hQ, hQ0, rfl, (hP.isEquivalent_iff hu hu0 hq hQ h0 hQ0).2 hγ⟩

omit [ConnectedSpace Y] hk in
/-- The smooth solutions in temporal gauge in the class of a smooth solution. -/
theorem IsCylinderMonopole.slices_eq {P : CylinderField Y} (hP : IsCylinderMonopole he u q P) :
    {γ | ∃ P' ∈ {P' | IsSobolevMonopole he u q k P' ∧ P.IsWeaklyEquivalent he u P'},
      IsCylinderMonopole he u q P' ∧ P'.time = 0 ∧ P'.slice e = γ} =
        {γ | ∃ P' ∈ {P' | P.IsEquivalent he u P'}, P'.time = 0 ∧ P'.slice e = γ} := by
  have hE := CylinderField.equivalence_isEquivalent (he := he) hu0
  ext γ
  constructor
  · rintro ⟨P', ⟨-, h2⟩, h3, h4⟩
    exact ⟨P', (hP.isWeaklyEquivalent_iff h3).1 h2, h4⟩
  · rintro ⟨P', h2, h3, rfl⟩
    obtain ⟨P₀, hP₀, h0, h4⟩ := hP.exists_time_eq_zero hu hu0 hq
    obtain ⟨Q, hQ, hQ0, h5, h6⟩ := exists_slice_eq_of_mem_gaugeOrbit hu hu0 hq hP₀ h0
      ((hE.trans h4 h2).slice_mem_gaugeOrbit hu0 h0 h3)
    exact ⟨Q, ⟨hQ.isSobolevMonopole k, (hE.trans (hE.symm h4) h6).isWeaklyEquivalent⟩, hQ, hQ0, h5⟩

/-- **The moduli space `M(a, b)`** of solutions of class `L²_k` on compact sets is the set of orbits
of trajectories from `a` to `b` on the blow-up: a class goes to the paths to which its smooth
solutions in temporal gauge restrict.  The ends of a class are those of a smooth solution in it. -/
theorem bijOn_sobolevModuli_gaugeOrbit
    (hc : ∀ c, IsCriticalPoint he u q c → IsNondegenerate he u q c) (a b : CriticalClass he u q) :
    BijOn (fun M => {γ | ∃ P ∈ M, IsCylinderMonopole he u q P ∧ P.time = 0 ∧ P.slice e = γ})
      {M | ∃ P, IsCylinderMonopole he u q P ∧
        (∃ c, a.IsRepresentedBy he u q c ∧ IsAsymptoticTo he u k atBot (P.slice e) c) ∧
        (∃ c, b.IsRepresentedBy he u q c ∧ IsAsymptoticTo he u k atTop (P.slice e) c) ∧
        M = {P' | IsSobolevMonopole he u q k P' ∧ P.IsWeaklyEquivalent he u P'}}
      {O | ∃ γ, IsTrajectory he u q a b γ ∧ O = gaugeOrbit he u γ} := by
  have hE := CylinderField.equivalence_isEquivalent (he := he) hu0
  have hW := CylinderField.equivalence_isWeaklyEquivalent (he := he) hu0
  have hB := bijOn_cylinderModuli hu hu0 hq hc (by omega : 2 ≤ k) a b
  refine ⟨?_, ?_, ?_⟩
  · rintro _ ⟨P, hP, h2, h3, rfl⟩
    beta_reduce
    rw [hP.slices_eq hu hu0 hq]
    exact hB.mapsTo ⟨P, hP, h2, h3, rfl⟩
  · rintro _ ⟨P, hP, h2, h3, rfl⟩ _ ⟨Q, hQ, h4, h5, rfl⟩ h
    beta_reduce at h
    rw [hP.slices_eq hu hu0 hq, hQ.slices_eq hu hu0 hq] at h
    have h6 : P.IsEquivalent he u Q :=
      (hB.injOn ⟨P, hP, h2, h3, rfl⟩ ⟨Q, hQ, h4, h5, rfl⟩ h).superset (hE.refl Q)
    exact Set.ext fun P' => and_congr_right fun _ =>
      ⟨hW.trans (hW.symm h6.isWeaklyEquivalent), hW.trans h6.isWeaklyEquivalent⟩
  · intro O hO
    obtain ⟨_, ⟨P, hP, h2, h3, rfl⟩, rfl⟩ := hB.surjOn hO
    exact ⟨_, ⟨P, hP, h2, h3, rfl⟩, hP.slices_eq hu hu0 hq⟩

end MonopoleFloer
