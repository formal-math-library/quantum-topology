/-
The perturbation on the blow-up depends smoothly on the point in every order.
-/
import Canon.Lemmas.MonopoleFloer.BlownUp.CoulombPoint
import Canon.Lemmas.QuantisationTheory.BVBFV.LogCorners.Radial.Division
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Existence.FamilyMap

/-!
# The perturbation on the blow-up in every order

A tame perturbation is a smooth map of the pair in every order from the second on.  Its spinor part
vanishes at the pairs without a spinor, so it is the factor `t` times a smooth map when the spinor
is multiplied by `t`.  This map gives the perturbation on the blow-up, also at the boundary.

## Main results

* `MonopoleFloer.exists_contDiff_familyMap`: families of tame perturbations.
* `MonopoleFloer.exists_contDiffOn_blownPerturbation`: their lifts to the blow-up.
-/

open scoped Manifold ContDiff
open Set Manifold MeasureTheory UniformSpace
open FarTopology.InstantonClosed (FrameFields)
open InstantonFloer.Closed (OrientedFrame)
open SpectralFlow (SolvableOperator)
open SeibergWitten (direction)
open FurtherProofs.MonopoleKnot

noncomputable section

namespace MonopoleFloer

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y] [T2Space Y]
  {o : Manifold.Orientation (𝓡 3) Y} {e : OrientedFrame o} {u : (x : Y) → TangentSpace (𝓡 3) x}
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- **The perturbations of a family** are a smooth map of the parameter and the pair in every order
from the second on. -/
theorem exists_contDiff_familyMap {T : Module.End ℝ (FrameFields e.isFrame SpinorPair)}
    {hT : SolvableOperator T} (h : IsJetScale hT) {q : Field Y → Field Y}
    (hq : IsTame e.isFrame u q) (Q : TameFamily e.isFrame u E) {n : ℕ} (hn : 2 ≤ n) :
    ∃ P : E × Completion (FrameFields e.isFrame SpinorPair) →
        Completion (FrameFields e.isFrame SpinorPair),
      ContDiff ℝ ∞ P ∧ ∀ ε (v w : FrameFields e.isFrame SpinorPair),
        ⇑w = extendedSection (0, (q + Q.map ε) (extendedSection.symm ⇑v).2) →
          P (ε, hT.embed n v) = hT.embed n w := by
  obtain ⟨P, hP, hPv, -⟩ := exists_contDiff_pairMap h hq hn
  choose N hN hNv _ using fun ε => exists_contDiff_pairMap h (Q.isTame ε) hn
  have hx (v : FrameFields e.isFrame SpinorPair) : IsSmoothField (extendedSection.symm ⇑v).2 :=
    (isSmoothExtended_symm v.contMDiff).2
  let L (v : FrameFields e.isFrame SpinorPair) : E →ₗ[ℝ] smoothPaths Y :=
    { toFun := fun ε => ⟨fun _ => Q.map ε (extendedSection.symm ⇑v).2,
        isSmoothFamily_const (Q.isSmoothField ε (hx v))⟩
      map_add' := fun ε δ => Subtype.ext (funext fun _ => congrFun (Q.map.map_add ε δ) _)
      map_smul' := fun r ε => Subtype.ext (funext fun _ => congrFun (Q.map.map_smul r ε) _) }
  have hL (ε : E) (v : FrameFields e.isFrame SpinorPair) :
      N ε (hT.embed n v) = hT.embed n (pathSection e.isFrame 0 (L v ε)) := hNv ε v _ rfl
  refine ⟨fun p => P p.2 + N p.1 p.2, (hP.comp contDiff_snd).add
    (contDiff_prod_of_dense hN (hT.denseRange_embed n) ?_), fun ε v w hw => ?_⟩
  · rintro _ ⟨v, rfl⟩
    obtain ⟨κ, hκ, C, hC⟩ := exists_norm_integral_pathSection_le h n
    obtain ⟨B, hB⟩ := Q.exists_pathNormNat_le n (fun _ => (extendedSection.symm ⇑v).2)
      (isSmoothFamily_const (hx v))
    have h1 (ε : E) : κ (L v ε) = N ε (hT.embed n v) := by
      rw [hκ, hL]
      have h2 (t : ℝ) : pathSection e.isFrame t (L v ε) = pathSection e.isFrame 0 (L v ε) := rfl
      simp [h2]
    refine ⟨(κ ∘ₗ L v).mkContinuous (|C| * B) fun ε => ?_, h1⟩
    rw [mul_assoc]
    exact (hC _).trans ((mul_le_mul_of_nonneg_right (le_abs_self C) (Real.sqrt_nonneg _)).trans
      (mul_le_mul_of_nonneg_left (hB ε) (abs_nonneg C)))
  · have h1 : w = pathSection e.isFrame 0 ⟨fun _ => q (extendedSection.symm ⇑v).2,
        isSmoothFamily_const (isSmoothField_apply hq.smooth (hx v))⟩ +
          pathSection e.isFrame 0 (L v ε) := FrameFields.ext' (by
      rw [hw, FrameFields.coe_add, coe_pathSection, coe_pathSection, ← map_add]
      exact congrArg extendedSection (Prod.ext (add_zero _).symm rfl))
    rw [h1, map_add, ← hL]
    exact congrArg (· + _) (hPv v _ rfl)

section Phase

variable {T : Module.End ℝ (FrameFields e.isFrame SpinorPair)} {hT : SolvableOperator T}
  {J : Completion (FrameFields e.isFrame SpinorPair) →L[ℝ]
    Completion (FrameFields e.isFrame SpinorPair)}
  (hu0 : ∀ x, u x ≠ 0)
  (hJ : ∀ v : FrameFields e.isFrame SpinorPair, ∃ w : FrameFields e.isFrame SpinorPair,
    ⇑w = extendedSection (0, orbitDirection e.isFrame u (extendedSection.symm ⇑v).2 1) ∧
      ∀ n, J (hT.embed n v) = hT.embed n w)

include hJ

omit [T2Space Y] in
/-- The constant gauge transformations commute with the inclusions of the orders. -/
theorem phase_inclusion_pow (n : ℕ) (x : Completion (FrameFields e.isFrame SpinorPair)) :
    J ((hT.inclusion ^ n) x) = (hT.inclusion ^ n) (J x) := by
  refine congrArg (· x) (SolvableOperator.ext_embed (hT := hT) (m := 0 + n)
    (f := J.comp (hT.inclusion ^ n)) (f' := (hT.inclusion ^ n).comp J) fun v => ?_)
  obtain ⟨w, -, hw⟩ := hJ v
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, hw,
    hT.inclusion_pow_embed, hT.inclusion_pow_embed, hw]

include hu0

omit [T2Space Y] in
/-- The generator of the constant gauge transformations is a complex structure on the spinors. -/
theorem phase_phase {v w : FrameFields e.isFrame SpinorPair}
    (hw : ⇑w = extendedSection (0, 0, (extendedSection.symm ⇑v).2.2)) (n : ℕ) :
    J (J (hT.embed n v)) = -hT.embed n w := by
  obtain ⟨w₁, h1, h1'⟩ := hJ v
  obtain ⟨w₂, h2, h2'⟩ := hJ w₁
  rw [h1', h2', ← neg_one_smul ℝ (hT.embed n w), ← map_smul]
  refine congrArg _ (FrameFields.ext' ?_)
  rw [h2, h1, LinearEquiv.symm_apply_apply, orbitDirection_one, orbitDirection_one,
    FrameFields.coe_smul, hw, ← map_smul]
  refine congrArg extendedSection (Prod.ext (smul_zero _).symm (Prod.ext (smul_zero _).symm
    (funext fun y => (SeibergWitten.spinorSMul_spinorSMul
      (SeibergWitten.direction_sq_add_sq_add_sq e.isFrame u (hu0 y)) _ _ _).trans ?_)))
  simp [SeibergWitten.spinorSMul]

omit [T2Space Y] in
/-- The generator of the constant gauge transformations keeps the norm of the spinor. -/
theorem norm_phase (v : FrameFields e.isFrame SpinorPair) : ‖J (hT.embed 0 v)‖ =
    √(∫ y, ‖(extendedSection.symm ⇑v).2.2 y‖ ^ 2 ∂frameVolume e.toFun) := by
  obtain ⟨w, hw, h⟩ := hJ v
  rw [h, hT.embed_zero, Completion.norm_coe, ← Real.sqrt_sq (norm_nonneg w),
    ← real_inner_self_eq_norm_sq, FrameFields.inner_def]
  refine congrArg _ (integral_congr_ae (ae_of_all _ fun y => ?_))
  simp only [hw, inner_extendedSection, orbitDirection_one]
  simp [SeibergWitten.norm_spinorSMul
    (SeibergWitten.direction_sq_add_sq_add_sq e.isFrame u (hu0 y))]

end Phase

omit [T2Space Y] in
/-- The perturbation at the point of the blow-up which records a pair, from the multiples of the
spinor part at the pairs with the spinor multiplied by `t`. -/
theorem exists_blownPerturbation_section {T : Module.End ℝ (FrameFields e.isFrame SpinorPair)}
    {hT : SolvableOperator T} (h : IsJetScale hT) {p : Field Y → Field Y} (hp : IsSmoothMap p)
    {x : Field Y} (hx : IsSmoothField x) (hx0 : x.2 ≠ 0) {c : BlownUp Y}
    (hc : c = pairPoint e.toFun x) : ∃ w : FrameFields e.isFrame SpinorPair,
      ⇑w = extendedSection (0, 0, (1 + c.radius) • blownPerturbation p c) ∧
        c.blowDown = (x.1, (1 - (1 + c.radius)⁻¹) • x.2) ∧
        ∀ (n : ℕ) (k : ℝ → Completion (FrameFields e.isFrame SpinorPair)), Continuous k →
          (∀ t (v : FrameFields e.isFrame SpinorPair),
            ⇑v = extendedSection (0, 0, (p (x.1, t • x.2)).2) → t • k t = hT.embed n v) →
          k (1 - (1 + c.radius)⁻¹) = hT.embed n w := by
  set R := √(∫ y, ‖x.2 y‖ ^ 2 ∂frameVolume e.toFun) with hR
  have hR0 : 0 < R := Real.sqrt_pos.2 (integral_norm_sq_pos e.isFrame hx.2.continuous hx0)
  have h1 : c = ⟨x.1, R - 1, R⁻¹ • x.2⟩ := hc
  have h2 : 1 + c.radius = R := by simp [h1]
  have hz : IsSmoothFamily fun t : ℝ => p (x.1, t • x.2) := hp.isSmoothFamily
    ⟨hx.1.comp contMDiff_snd, contMDiff_fst.smul (hx.2.comp contMDiff_snd)⟩
  have hv (t : ℝ) : IsSmoothExtended (0, 0, (p (x.1, t • x.2)).2) :=
    ⟨contMDiff_const, contMDiff_const, (isSmoothField_slice hz t).2⟩
  have hb : c.blowDown = (x.1, (1 - (1 + c.radius)⁻¹) • x.2) := by
    rw [h2, h1]
    simp only [BlownUp.blowDown, BlownUp.form_mk, BlownUp.radius_mk, BlownUp.spinor_mk, smul_smul,
      sub_mul, mul_inv_cancel₀ hR0.ne', one_mul]
  let v (t : ℝ) : FrameFields e.isFrame SpinorPair := .mk e.isFrame _
    (contMDiff_extendedSection (hv t))
  rcases eq_or_ne R 1 with hR1 | hR1
  · have hd := isSmoothField_slice (isSmoothFamily_timeDeriv hz 1) 0
    rw [timeDeriv_one] at hd
    let w : FrameFields e.isFrame SpinorPair := .mk e.isFrame _
      (contMDiff_extendedSection (w := (0, 0, fun y => deriv (fun s => (p (x.1, s • x.2)).2 y) 0))
        ⟨contMDiff_const, contMDiff_const, hd.2⟩)
    refine ⟨w, congrArg (fun f => extendedSection (0, 0, f)) (funext fun y => ?_), hb,
      fun n k hk hkv => ?_⟩
    · simp [h1, hR1, blownPerturbation]
    · have h3 (t : ℝ) : hT.embed n (v t) = t • k t := (hkv t _ rfl).symm
      have h4 : HasDerivAt (fun t => hT.embed n (v t)) (k 0) 0 :=
        hasDerivAt_of_forall_eq_add_smul hk fun t => by simp [h3]
      have h5 : HasDerivAt (fun t => hT.embed n (v t)) (hT.embed n w) 0 := by
        refine h.hasDerivAt_embed (isSmoothFamily_extendedSection_iff.2
          ⟨contMDiff_const, contMDiff_const, hz.2⟩) (fun y => ?_) n
        exact extendedValue.hasFDerivAt.comp_hasDerivAt 0 ((hasDerivAt_const _ _).prodMk
          ((hasDerivAt_const _ _).prodMk
            (((contDiff_of_isSmoothFamily hz y).2.differentiable (by simp) 0).hasDerivAt)))
      rw [h2, hR1, inv_one, sub_self]
      exact h4.unique h5
  · have ht : 1 - R⁻¹ ≠ 0 := sub_ne_zero.2 fun h => hR1 (inv_eq_one.1 h.symm)
    refine ⟨(1 - R⁻¹)⁻¹ • v (1 - R⁻¹), ?_, hb, fun n k _ hkv => ?_⟩
    · rw [FrameFields.coe_smul]
      refine ((map_smul extendedSection _ _).symm.trans (congrArg extendedSection (Prod.ext
        (smul_zero _) (Prod.ext (smul_zero _) (funext fun y => ?_)))))
      have h3 : c.radius ≠ 0 := by simpa [h1, sub_eq_zero] using hR1
      have h4 : (1 - R⁻¹)⁻¹ = R * c.radius⁻¹ := by
        rw [show c.radius = R * (1 - R⁻¹) by rw [mul_sub, mul_inv_cancel₀ hR0.ne', h1]; simp,
          mul_inv, mul_inv_cancel_left₀ hR0.ne']
      have h5 : blownPerturbation p c y = c.radius⁻¹ • (p (x.1, (1 - R⁻¹) • x.2)).2 y := by
        rw [blownPerturbation, if_pos h3, hb, h2]
      refine Eq.trans ?_ (congrArg₂ (· • ·) h2.symm h5.symm)
      exact (congrArg (· • _) h4).trans (mul_smul _ _ _)
    · rw [map_smul, ← hkv _ (v (1 - R⁻¹)) rfl, h2, inv_smul_smul₀ ht]

section Lift

variable (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
    (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0)
  {hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction e.isFrame u)}
  {hT : SolvableOperator (freeOperator (he := e.isFrame) hn)}
  {J : Completion (FrameFields e.isFrame SpinorPair) →L[ℝ]
    Completion (FrameFields e.isFrame SpinorPair)}

include hu hu0

/-- **The perturbation on the blow-up** is a smooth map of the parameter and the point in every
order from the second on. -/
theorem exists_contDiffOn_blownPerturbation
    (hJ : ∀ v : FrameFields e.isFrame SpinorPair, ∃ w : FrameFields e.isFrame SpinorPair,
      ⇑w = extendedSection (0, orbitDirection e.isFrame u (extendedSection.symm ⇑v).2 1) ∧
        ∀ n, J (hT.embed n v) = hT.embed n w)
    {q : Field Y → Field Y} (hq : IsTame e.isFrame u q) (Q : TameFamily e.isFrame u E) :
    ∃ M : ℕ → E → Completion (FrameFields e.isFrame SpinorPair) →
        Completion (FrameFields e.isFrame SpinorPair),
      (∀ n, ContDiffOn ℝ ∞ (fun p : E × Completion (FrameFields e.isFrame SpinorPair) =>
        M n p.1 p.2) (univ ×ˢ {x | J x ≠ 0})) ∧
      ∀ (ε : E) (v : FrameFields e.isFrame SpinorPair) (c : BlownUp Y),
        (extendedSection.symm ⇑v).2.2 ≠ 0 → c = pairPoint e.toFun (extendedSection.symm ⇑v).2 →
        ∃ w : FrameFields e.isFrame SpinorPair, ⇑w = extendedSection
          (0, (((q + Q.map ε) c.blowDown).1, (1 + c.radius) • blownPerturbation (q + Q.map ε) c)) ∧
          ∀ n, M n ε (hT.embed (n + 2) v) = hT.embed (n + 2) w := by
  have h := isJetScale_freeOperator hu hu0 hn hT
  choose P hP hPv using fun n : ℕ => exists_contDiff_familyMap h hq Q (n := n + 2) (by omega)
  let S : Completion (FrameFields e.isFrame SpinorPair) →L[ℝ]
    Completion (FrameFields e.isFrame SpinorPair) := -(J.comp J)
  let F (n : ℕ) (p : (E × Completion (FrameFields e.isFrame SpinorPair)) × ℝ) :
      Completion (FrameFields e.isFrame SpinorPair) :=
    S (P n (p.1.1, p.1.2 - S p.1.2 + p.2 • S p.1.2)) - S (P n (p.1.1, p.1.2 - S p.1.2))
  have hF (n : ℕ) : ContDiff ℝ ∞ (F n) := by
    have h1 : ContDiff ℝ ∞ fun p : (E × Completion (FrameFields e.isFrame SpinorPair)) × ℝ =>
        S p.1.2 := S.contDiff.comp contDiff_fst.snd
    have h2 := contDiff_fst.snd.sub h1
    exact (S.contDiff.comp ((hP n).comp (contDiff_fst.fst.prodMk
      (h2.add (contDiff_snd.smul h1))))).sub (S.contDiff.comp ((hP n).comp
        (contDiff_fst.fst.prodMk h2)))
  choose K hK hFK _ using fun n => QuantisationTheory.BVBFV.exists_eq_smul_of_zero_at_zero (hF n)
    fun z => by simp [F]
  let ρ (n : ℕ) (x : Completion (FrameFields e.isFrame SpinorPair)) : ℝ :=
    ‖J ((hT.inclusion ^ (n + 2)) x)‖
  have hρ (n : ℕ) : ContDiffOn ℝ ∞ (fun x => 1 - (ρ n x)⁻¹) {x | J x ≠ 0} := by
    have h1 (x) (hx : J x ≠ 0) : J ((hT.inclusion ^ (n + 2)) x) ≠ 0 := by
      rw [phase_inclusion_pow hJ]
      exact (map_ne_zero_iff _ (hT.injective_inclusion_pow (n + 2))).2 hx
    exact contDiffOn_const.sub (((J.comp (hT.inclusion ^ (n + 2))).contDiff.contDiffOn.norm ℝ
      h1).inv fun x hx => norm_ne_zero_iff.2 (h1 x hx))
  refine ⟨fun n ε x => P n (ε, x - S x + (1 - (ρ n x)⁻¹) • S x) -
    S (P n (ε, x - S x + (1 - (ρ n x)⁻¹) • S x)) + K n ((ε, x), 1 - (ρ n x)⁻¹), fun n => ?_,
    fun ε v c hv hc => ?_⟩
  · have h1 : ContDiffOn ℝ ∞ (fun p : E × Completion (FrameFields e.isFrame SpinorPair) =>
        1 - (ρ n p.2)⁻¹) (univ ×ˢ {x | J x ≠ 0}) :=
      (hρ n).comp contDiff_snd.contDiffOn fun p hp => hp.2
    have h2 : ContDiff ℝ ∞ fun p : E × Completion (FrameFields e.isFrame SpinorPair) => S p.2 :=
      S.contDiff.comp contDiff_snd
    have h3 := (hP n).comp_contDiffOn (contDiff_fst.contDiffOn.prodMk
      ((contDiff_snd.sub h2).contDiffOn.add (h1.smul h2.contDiffOn)))
    exact (h3.sub (S.contDiff.comp_contDiffOn h3)).add
      ((hK n).comp_contDiffOn (contDiff_id.contDiffOn.prodMk h1))
  · have hx : IsSmoothField (extendedSection.symm ⇑v).2 := (isSmoothExtended_symm v.contMDiff).2
    have hp : IsSmoothMap (q + Q.map ε) := fun n z hz =>
      isSmoothFamily_add (hq.smooth n z hz) ((Q.isTame ε).smooth n z hz)
    obtain ⟨w, hw, hb, hk⟩ := exists_blownPerturbation_section h hp hx hv hc
    set x := (extendedSection.symm ⇑v).2
    set t₀ := 1 - (1 + c.radius)⁻¹
    have hz : IsSmoothFamily fun t : ℝ => (q + Q.map ε) (x.1, t • x.2) := hp.isSmoothFamily
      ⟨hx.1.comp contMDiff_snd, contMDiff_fst.smul (hx.2.comp contMDiff_snd)⟩
    let V : FrameFields e.isFrame SpinorPair := .mk e.isFrame _
      (contMDiff_extendedSection (w := (0, 0, x.2)) ⟨contMDiff_const, contMDiff_const, hx.2⟩)
    let W (t : ℝ) : FrameFields e.isFrame SpinorPair := .mk e.isFrame _
      (contMDiff_extendedSection (w := (0, (q + Q.map ε) (x.1, t • x.2)))
        ⟨contMDiff_const, isSmoothField_slice hz t⟩)
    let W' (t : ℝ) : FrameFields e.isFrame SpinorPair := .mk e.isFrame _
      (contMDiff_extendedSection (w := (0, 0, ((q + Q.map ε) (x.1, t • x.2)).2))
        ⟨contMDiff_const, contMDiff_const, (isSmoothField_slice hz t).2⟩)
    have hS (n : ℕ) (v w : FrameFields e.isFrame SpinorPair)
        (hw : ⇑w = extendedSection (0, 0, (extendedSection.symm ⇑v).2.2)) :
        S (hT.embed n v) = hT.embed n w :=
      (congrArg (-·) (phase_phase hu0 hJ hw n)).trans (neg_neg _)
    have hPW (n : ℕ) (t : ℝ) : P n (ε, hT.embed (n + 2) v - S (hT.embed (n + 2) v) +
        t • S (hT.embed (n + 2) v)) = hT.embed (n + 2) (W t) := by
      rw [hS _ v V rfl, ← map_smul, ← map_sub, ← map_add]
      refine hPv n ε _ _ (congrArg (fun x => extendedSection (0, (q + Q.map ε) x)) ?_)
      have h1 : extendedSection.symm ⇑(v - V + t • V) =
          extendedSection.symm ⇑v - (0, 0, x.2) + t • (0, 0, x.2) := by
        rw [FrameFields.coe_add, FrameFields.coe_sub, FrameFields.coe_smul, map_add, map_sub,
          map_smul, FrameFields.coe_mk, LinearEquiv.symm_apply_apply]
      rw [h1]
      exact Prod.ext (by simp [x]) (by simp [x])
    have hSW (n : ℕ) (t : ℝ) : S (hT.embed n (W t)) = hT.embed n (W' t) := hS n _ _ (by
      rw [FrameFields.coe_mk, FrameFields.coe_mk, LinearEquiv.symm_apply_apply])
    have hW0 : W' 0 = 0 := FrameFields.ext' (by
      have h1 : ((q + Q.map ε) (x.1, (0 : ℝ) • x.2)).2 = 0 := by
        rw [zero_smul]
        exact congrArg₂ (· + ·) (apply_snd_eq_zero hq hu0 hn hx.1)
          (apply_snd_eq_zero (Q.isTame ε) hu0 hn hx.1) |>.trans (add_zero _)
      rw [FrameFields.coe_mk, h1]
      exact extendedSection.map_zero)
    have hρv (n : ℕ) : 1 - (ρ n (hT.embed (n + 2) v))⁻¹ = t₀ := by
      have h1 : (hT.inclusion ^ (n + 2)) (hT.embed (n + 2) v) = hT.embed 0 v := by
        simpa using hT.inclusion_pow_embed 0 (n + 2) v
      have h2 : 1 + c.radius = √(∫ y, ‖x.2 y‖ ^ 2 ∂frameVolume e.toFun) := by
        rw [hc]
        exact add_sub_cancel _ _
      simp only [ρ, t₀, h1, norm_phase hu0 hJ, h2, x]
    refine ⟨W t₀ - W' t₀ + w, ?_, fun n => ?_⟩
    · rw [FrameFields.coe_add, FrameFields.coe_sub, hw, FrameFields.coe_mk, FrameFields.coe_mk,
        ← map_sub, ← map_add, hb]
      refine congrArg extendedSection (Prod.ext (by simp) (Prod.ext (by simp) (by simp)))
    · have h1 := hk (n + 2) (fun t => K n ((ε, hT.embed (n + 2) v), t))
        ((hK n).continuous.comp (Continuous.prodMk_right _)) fun t v' hv' => by
          refine (hFK n (_, t)).symm.trans ?_
          have h2 := hPW n 0
          rw [zero_smul, add_zero] at h2
          simp only [F, hPW, h2, hSW, hW0, map_zero, sub_zero]
          exact congrArg _ (FrameFields.ext' hv'.symm)
      simp only [hρv, hPW, hSW, map_add, map_sub]
      exact congrArg _ h1

end Lift

end MonopoleFloer
