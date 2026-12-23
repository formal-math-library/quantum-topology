import Canon.AlgebraicGeometry.FarguesFontaine.Construction
import Canon.Models.TiltPerfCurve
import Mathlib.RingTheory.AdicCompletion.Completeness

namespace Canon.Models.TiltPerfEqChar

open TensorProduct WittVector FarguesFontaine Canon.Models.TiltPerfCurve

attribute [local instance] WittVector.algebraOfAlgebra
attribute [local instance] charP_powerSeries

/-- `O_E = 𝔽₂⟦π⟧` as a `W(𝔽₂)`-algebra: the zeroth Witt coordinate, then constants. -/
@[instance_reducible]
noncomputable def algebraOE : Algebra (WittVector 2 (ZMod 2)) (PowerSeries (ZMod 2)) :=
  (PowerSeries.C.comp WittVector.constantCoeff).toAlgebra

attribute [local instance] algebraOE

/-- `𝔽₂[X]⟦t⟧` as a `W(𝔽₂)`-algebra: the zeroth Witt coordinate, then constants. -/
@[instance_reducible]
noncomputable def algebraTarget :
    Algebra (WittVector 2 (ZMod 2)) (PowerSeries (Polynomial (ZMod 2))) :=
  ((PowerSeries.C.comp Polynomial.C).comp WittVector.constantCoeff).toAlgebra

attribute [local instance] algebraTarget

/-- `𝔽₂⟦π⟧ → 𝔽₂[X]⟦t⟧`, `π ↦ t`. -/
noncomputable def oeMap :
    PowerSeries (ZMod 2) →ₐ[WittVector 2 (ZMod 2)] PowerSeries (Polynomial (ZMod 2)) :=
  { PowerSeries.map Polynomial.C with
    commutes' := fun _ => PowerSeries.map_C _ _ }

/-- `W(𝔽₂[X]) → 𝔽₂[X]⟦t⟧`: the zeroth Witt coordinate, then constants. -/
noncomputable def wittMap :
    WittVector 2 (Polynomial (ZMod 2)) →ₐ[WittVector 2 (ZMod 2)]
      PowerSeries (Polynomial (ZMod 2)) :=
  { PowerSeries.C.comp WittVector.constantCoeff with
    commutes' := fun _ => rfl }

/-- `𝔽₂⟦π⟧ ⊗_{W(𝔽₂)} W(𝔽₂[X]) → 𝔽₂[X]⟦t⟧`: `π ↦ t`, `w ↦ w₀`. -/
noncomputable def psi :
    PowerSeries (ZMod 2) ⊗[WittVector 2 (ZMod 2)] WittVector 2 (Polynomial (ZMod 2)) →ₐ[
      WittVector 2 (ZMod 2)] PowerSeries (Polynomial (ZMod 2)) :=
  Algebra.TensorProduct.lift oeMap wittMap fun _ _ => Commute.all _ _

/-- `psi (π ⊗ 1) = t`. -/
theorem psi_pi : psi ((PowerSeries.X : PowerSeries (ZMod 2)) ⊗ₜ[WittVector 2 (ZMod 2)]
    (1 : WittVector 2 (Polynomial (ZMod 2)))) = PowerSeries.X := by
  rw [psi, Algebra.TensorProduct.lift_tmul, map_one, mul_one]
  exact PowerSeries.map_X _

/-- `psi` carries `(π ⊗ 1)ⁿ` into `(t)ⁿ`. -/
theorem psi_le (n : ℕ) :
    Ideal.span {(PowerSeries.X : PowerSeries (ZMod 2)) ⊗ₜ[WittVector 2 (ZMod 2)]
        (1 : WittVector 2 (Polynomial (ZMod 2)))} ^ n ≤
      (Ideal.span {(PowerSeries.X : PowerSeries (Polynomial (ZMod 2)))} ^ n).comap
        psi.toRingHom := by
  rw [← Ideal.map_le_iff_le_comap, Ideal.map_pow, Ideal.map_span, Set.image_singleton]
  exact le_of_eq (by rw [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, psi_pi])

/-- The levels `W_{O_E}(𝔽₂[X]) → 𝔽₂[X]⟦t⟧ ⧸ (t)ⁿ` of the completion of `psi`. -/
noncomputable def psiLevel (n : ℕ) :
    RamifiedWittVector 2 (ZMod 2) (PowerSeries (ZMod 2)) PowerSeries.X (Polynomial (ZMod 2)) →+*
      PowerSeries (Polynomial (ZMod 2)) ⧸
        Ideal.span {(PowerSeries.X : PowerSeries (Polynomial (ZMod 2)))} ^ n :=
  (Ideal.quotientMap _ psi.toRingHom (psi_le n)).comp (AdicCompletion.evalₐ _ n).toRingHom

/-- The levels `psiLevel` are compatible. -/
theorem psiLevel_compat {m n : ℕ} (hmn : m ≤ n) :
    (Ideal.Quotient.factorPow _ hmn).comp (psiLevel n) = psiLevel m :=
  RingHom.ext fun x => by
    obtain ⟨s, rfl⟩ := AdicCompletion.mk_surjective _ _ x
    have h := AdicCompletion.Ideal.mk_eq_mk
      (Ideal.span {(PowerSeries.X : PowerSeries (ZMod 2)) ⊗ₜ[WittVector 2 (ZMod 2)]
        (1 : WittVector 2 (Polynomial (ZMod 2)))}) hmn s
    rw [Ideal.Quotient.eq] at h
    simp only [psiLevel, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
      AdicCompletion.evalₐ_mk, Ideal.quotientMap_mk]
    change Ideal.Quotient.factor _ _ = _
    rw [Ideal.Quotient.factor_mk, Ideal.Quotient.eq, ← map_sub]
    exact psi_le m h

/-- `W_{O_E}(𝔽₂[X]) → 𝔽₂[X]⟦t⟧`: the `π`-adic completion of `psi` (`𝔽₂[X]⟦t⟧` is `t`-adically
complete). -/
noncomputable def phiE :
    RamifiedWittVector 2 (ZMod 2) (PowerSeries (ZMod 2)) PowerSeries.X (Polynomial (ZMod 2)) →+*
      PowerSeries (Polynomial (ZMod 2)) :=
  RingHom.comp
    (AdicCompletion.ofAlgEquiv
      (Ideal.span {(PowerSeries.X : PowerSeries (Polynomial (ZMod 2)))})).symm.toRingEquiv.toRingHom
    (AdicCompletion.liftRingHom _ psiLevel psiLevel_compat)

/-- `phiE` on the image of `O_E ⊗ W(𝔽₂[X])` is `psi`. -/
theorem phiE_algebraMap
    (s : PowerSeries (ZMod 2) ⊗[WittVector 2 (ZMod 2)] WittVector 2 (Polynomial (ZMod 2))) :
    phiE (algebraMap _ _ s) = psi s := by
  change (AdicCompletion.ofAlgEquiv _).symm (AdicCompletion.liftRingHom _ psiLevel
    psiLevel_compat _) = _
  rw [AlgEquiv.symm_apply_eq, AdicCompletion.ofAlgEquiv_apply]
  refine AdicCompletion.ext_evalₐ fun n => ?_
  rw [AdicCompletion.evalₐ_liftRingHom, AdicCompletion.evalₐ_of]
  change Ideal.quotientMap _ psi.toRingHom (psi_le n)
    (AdicCompletion.evalₐ _ n (AdicCompletion.of _ _ s)) = _
  rw [AdicCompletion.evalₐ_of]
  exact Ideal.quotientMap_mk

/-- `phiE (π ⊗ 1) = t`. -/
theorem phiE_pi : phiE (algebraMap (PowerSeries (ZMod 2) ⊗[WittVector 2 (ZMod 2)]
    WittVector 2 (Polynomial (ZMod 2))) _ ((PowerSeries.X : PowerSeries (ZMod 2)) ⊗ₜ 1)) =
      PowerSeries.X := by
  rw [phiE_algebraMap, psi_pi]

/-- `phiE [c] = c`. -/
theorem phiE_teichmuller (c : Polynomial (ZMod 2)) :
    phiE (RamifiedWittVector.teichmuller 2 (ZMod 2) (PowerSeries (ZMod 2)) PowerSeries.X
      (Polynomial (ZMod 2)) c) = PowerSeries.C c := by
  rw [RamifiedWittVector.teichmuller, MonoidHom.coe_mk, OneHom.coe_mk, phiE_algebraMap, psi,
    Algebra.TensorProduct.lift_tmul, map_one, one_mul]
  exact congrArg PowerSeries.C (WittVector.teichmuller_coeff_zero 2 c)

/-- `phiE` carries the ideal `(π, [X])` into `(t, X)`. -/
theorem map_phiE_le :
    (Ideal.span {algebraMap (PowerSeries (ZMod 2) ⊗[WittVector 2 (ZMod 2)]
        WittVector 2 (Polynomial (ZMod 2)))
        (RamifiedWittVector 2 (ZMod 2) (PowerSeries (ZMod 2)) PowerSeries.X
          (Polynomial (ZMod 2)))
        ((PowerSeries.X : PowerSeries (ZMod 2)) ⊗ₜ 1), RamifiedWittVector.teichmuller 2
        (ZMod 2) (PowerSeries (ZMod 2)) PowerSeries.X (Polynomial (ZMod 2)) Polynomial.X}).map
        phiE ≤
      Ideal.span {PowerSeries.X, PowerSeries.C (Polynomial.X : Polynomial (ZMod 2))} := by
  rw [Ideal.map_span, Set.image_pair, phiE_pi, phiE_teichmuller]

/-- The map from `D = {|X| ≠ 0} ⊆ Spa 𝔽₂[X]⟦t⟧` to `𝒴 = Spa W_{O_E}(𝔽₂[X]) ∖ V([X])`:
`x ↦ x ∘ phiE`. -/
noncomputable def toYE
    (x : SpaLocus
      (Ideal.span {PowerSeries.X, PowerSeries.C (Polynomial.X : Polynomial (ZMod 2))})
      (PowerSeries.C (Polynomial.X : Polynomial (ZMod 2)))) :
    YOverOE 2 (ZMod 2) (PowerSeries (ZMod 2)) PowerSeries.X (Polynomial (ZMod 2)) Polynomial.X :=
  ⟨x.1.comap phiE, isContinuous_comap phiE map_phiE_le x.1 x.2.1,
    fun a => by
      change x.1.vle (phiE a) (phiE 1)
      rw [map_one]
      exact x.2.2.1 _,
    by
      change ¬ x.1.vle (phiE _) (phiE 0)
      rw [map_zero, phiE_teichmuller]
      exact x.2.2.2⟩

/-- `toYE` is continuous: the preimage of a basic open set is a basic open set. -/
theorem continuous_toYE : Continuous toYE := by
  refine continuous_generateFrom_iff.2 ?_
  rintro _ ⟨q, rfl⟩
  have h : toYE ⁻¹' {y | y.1.vle q.1 q.2 ∧ ¬ y.1.vle q.2 0} =
      {x | x.1.vle (phiE q.1) (phiE q.2) ∧ ¬ x.1.vle (phiE q.2) 0} := by
    ext x
    change (x.1.vle (phiE q.1) (phiE q.2) ∧ ¬ x.1.vle (phiE q.2) (phiE 0)) ↔ _
    rw [map_zero]
    exact Iff.rfl
  rw [h]
  exact TopologicalSpace.isOpen_generateFrom_of_mem ⟨(phiE q.1, phiE q.2), rfl⟩

/-- The base change `j : W_{O_E}(𝔽₂[X]) → A = 𝔽₂[X]⟦t⟧^{perf}`, `π ↦ t`. -/
noncomputable def jE :
    RamifiedWittVector 2 (ZMod 2) (PowerSeries (ZMod 2)) PowerSeries.X (Polynomial (ZMod 2)) →+*
      PerfectClosure (PowerSeries (Polynomial (ZMod 2))) 2 :=
  (PerfectClosure.of (PowerSeries (Polynomial (ZMod 2))) 2).comp phiE

/-- The source's normalisation holds with `u = 1`: `(i t)♯ = t = j(π ⊗ 1)`. -/
theorem untilt_toTilt_X
    [Fact ¬IsUnit ((2 : ℕ) : PerfectClosure (PowerSeries (Polynomial (ZMod 2))) 2)]
    [IsAdicComplete (Ideal.span {((2 : ℕ) : PerfectClosure (PowerSeries (Polynomial (ZMod 2))) 2)})
      (PerfectClosure (PowerSeries (Polynomial (ZMod 2))) 2)] :
    PreTilt.untilt (Canon.Models.TiltPerf.toTilt (PowerSeries (Polynomial (ZMod 2))) 2
        PowerSeries.X) =
      jE (algebraMap (PowerSeries (ZMod 2) ⊗[WittVector 2 (ZMod 2)]
        WittVector 2 (Polynomial (ZMod 2))) _ ((PowerSeries.X : PowerSeries (ZMod 2)) ⊗ₜ 1)) *
        ((1 : (PerfectClosure (PowerSeries (Polynomial (ZMod 2))) 2)ˣ) :
          PerfectClosure (PowerSeries (Polynomial (ZMod 2))) 2) := by
  rw [Units.val_one, mul_one, jE, RingHom.comp_apply, phiE_pi,
    Canon.Models.TiltPerf.untilt_toTilt]

/-- The lift law at every point `x`: the extension `z` of `x` to `A` is a point of `Spa(A, A)`
restricting to `toYE x` along `jE` and to `x` along `a ↦ (i a)♯`. -/
theorem exists_liftE
    [Fact ¬IsUnit ((2 : ℕ) : PerfectClosure (PowerSeries (Polynomial (ZMod 2))) 2)]
    [IsAdicComplete (Ideal.span {((2 : ℕ) : PerfectClosure (PowerSeries (Polynomial (ZMod 2))) 2)})
      (PerfectClosure (PowerSeries (Polynomial (ZMod 2))) 2)]
    (x : SpaLocus
      (Ideal.span {PowerSeries.X, PowerSeries.C (Polynomial.X : Polynomial (ZMod 2))})
      (PowerSeries.C (Polynomial.X : Polynomial (ZMod 2)))) :
    ∃ z : ValuativeRel (PerfectClosure (PowerSeries (Polynomial (ZMod 2))) 2),
      (@ValuativeRel.IsContinuous _ _
        (Ideal.span {((2 : ℕ) : PerfectClosure (PowerSeries (Polynomial (ZMod 2))) 2)}).adicTopology
          z ∧
        ∀ a, z.vle a 1) ∧ (toYE x).1 = z.comap jE ∧
        ∀ a b, x.1.vle a b ↔
          z.vle (PreTilt.untilt (Canon.Models.TiltPerf.toTilt _ 2 a))
            (PreTilt.untilt (Canon.Models.TiltPerf.toTilt _ 2 b)) := by
  refine ⟨Canon.Models.TiltPerf.extend 2 x.1,
    ⟨fun b => ?_, Canon.Models.TiltPerf.extend_vle_one 2 x.1 x.2.2.1⟩, ?_, fun a b => ?_⟩
  · have h : Ideal.span {((2 : ℕ) : PerfectClosure (PowerSeries (Polynomial (ZMod 2))) 2)} = ⊥ := by
      rw [CharP.cast_eq_zero, Ideal.span_singleton_eq_bot.2 rfl]
    rw [h]
    exact isOpen_bot_adic _
  · ext a b
    exact (Canon.Models.TiltPerf.extend_vle_of 2 x.1 (phiE a) (phiE b)).symm
  · rw [Canon.Models.TiltPerf.untilt_toTilt, Canon.Models.TiltPerf.untilt_toTilt]
    exact (Canon.Models.TiltPerf.extend_vle_of 2 x.1 a b).symm

end Canon.Models.TiltPerfEqChar
