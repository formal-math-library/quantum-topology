import Canon.Lemmas.SharedLemmasB.Proofs.AmenableSubfactor
import Canon.Lemmas.Links3.Proofs.Subfactor.LeftMultiplications
import Canon.Lemmas.Subfactor.ExtremalStandard
import Canon.Lemmas.VonNeumann.InfiniteFactor
import Canon.Lemmas.VonNeumann.TraceStarEquiv
import Canon.Other.Proofs.Subfactor.Extremal
import Canon.Subfactor.ExtremalStandard

/-!
# Extremal subfactors on the Hilbert space of the trace

The proofs call a subfactor `P` of a II₁ factor `M` extremal if the commutant of `P` on `L²(M)` has
a normalised, positive, tracial functional that agrees with the trace of `M` on `P′ ∩ M`. The
official definition asks for a faithful normal trace of the commutant.

## Main results

* `Published3.Links.hasFiniteIndex_of_isExtremal`: in both senses the index is finite.
* `Published3.Links.isExtremal_iff_isExtremalInStandardForm`: the two notions agree.
-/

open scoped ComplexOrder InnerProductSpace

universe u

namespace Published3.Links

open Canon Canon.FiniteVonNeumannAlgebra LeftMultiplications

variable {M : Type u} [CStarAlgebra M] [FiniteVonNeumannAlgebra M] [IIOneFactor M]
  {P : Canon.Subfactor M}

/-- The commutant of a subfactor on `L²(M)` in the sense of the proofs is the official one. -/
theorem mem_commutant_onL2_iff {T : L2 M →L[ℂ] L2 M} :
    T ∈ (onL2 P).commutant ↔ T ∈ P.commutantL2 := by
  rw [VonNeumannAlgebra.mem_commutant_iff]
  refine ⟨fun h => P.mem_commutantL2_of_commute fun a => (h _ ⟨a, a.2, rfl⟩).symm, ?_⟩
  rintro h _ ⟨a, ha, rfl⟩
  exact (P.commute_leftMul_of_mem_commutantL2 h ⟨a, ha⟩).symm

/-- A left multiplication commutes with a subfactor on `L²(M)` exactly when the element does. -/
theorem leftMul_mem_commutant_onL2_iff {x : M} :
    leftMul x ∈ (onL2 P).commutant ↔ x ∈ P.relativeCommutant := by
  refine ⟨fun h => ?_, fun h =>
    mem_commutant_onL2_iff.2 (Canon.Subfactor.leftMul_mem_commutantL2 h)⟩
  have key : ∀ a ∈ P, a * x = x * a := fun a ha => leftMul_injective (by
    rw [map_mul, map_mul]
    exact VonNeumannAlgebra.mem_commutant_iff.1 h _ ⟨a, ha, rfl⟩)
  exact (StarSubalgebra.mem_centralizer_iff ℂ).2 fun a ha => ⟨key a ha, key _ (star_mem ha)⟩

omit [IIOneFactor M] in
/-- The vector of `1` has norm one. -/
theorem norm_toL2_one : ‖(toL2 1 : L2 M)‖ = 1 := by
  rw [norm_toL2, twoNorm, star_one, mul_one, tr_one, Complex.one_re, Real.sqrt_one]

variable (M) in
/-- The vector of `1` is cyclic for the left multiplications by the elements of `M`. -/
theorem dense_onL2_self :
    Dense {v : L2 M | ∃ T ∈ onL2 (Canon.Subfactor.self M), T (toL2 1) = v} := by
  refine denseRange_toL2.mono ?_
  rintro _ ⟨x, rfl⟩
  exact ⟨leftMul x, ⟨x, Canon.Subfactor.mem_self x, rfl⟩, by simp⟩

/-- The commutant of a subfactor of finite index has an official trace. -/
theorem exists_isTrace_commutant_onL2 (hP : P.HasFiniteIndex) :
    ∃ σ, (onL2 P).commutant.IsTrace σ := by
  have hle := onL2_le_onL2_iff.2 fun x (_ : x ∈ P) => Canon.Subfactor.mem_self x
  have hM := isIIOneFactor_onL2 (Canon.Subfactor.self M)
  have hτ := isTrace_vectorTrace (Canon.Subfactor.self M)
  have hE := hτ.isExpectation_traceExpectation hle
  obtain ⟨n, b, hb⟩ := VonNeumannAlgebra.exists_isQuasiBasis_of_jonesIndex_ne_top hM.1 hle hτ
    ((SharedLemmasB.jonesIndex_ne_top_iff_hasFiniteIndex (θ := leftEquiv M) (isIIOneFactor_onL2 P) hM
      hle hτ (fun x => (vectorTrace_leftMul x).symm) fun _ => leftMul_mem_onL2_iff).2 hP)
  have : Nontrivial (L2 M) := _root_.Subfactor.nontrivial_of_isTrace hτ
  obtain ⟨r, hr⟩ := hb.exists_sum_eq_smul_one hM.1 hE
  exact ⟨_, TracialVector.isTrace_commutant_of_isQuasiBasis norm_toL2_one
    (dense_onL2_self M) (fun _ hx _ hy => hτ.mul_comm hx hy) hE
    (fun x hx => hτ.traceExpectation_trace hle hx) hb hr
    (lt_of_lt_of_le zero_lt_one (hb.one_le hE hr))⟩

/-- An extremal subfactor in the sense of the proofs has finite index: its commutant has a tracial
functional, so that `L²(M)` is a finite sum of parts of `L²(P)`. -/
theorem hasFiniteIndex_of_isExtremal (h : P.IsExtremal) : P.HasFiniteIndex := by
  classical
  obtain ⟨τ, h1, hcomm, hpos, -⟩ := h
  have hcom (a : P) : P.inclL2 ∘L leftMul a = leftMul (a : M) ∘L P.inclL2 :=
    ContinuousLinearMap.ext fun ξ => congrFun (denseRange_toL2.equalizer
      (ContinuousLinearMap.continuous _) (ContinuousLinearMap.continuous _)
      (funext fun c => by simp)) ξ
  have hcom' (a : P) : ContinuousLinearMap.adjoint P.inclL2 ∘L leftMul (a : M) =
      leftMul a ∘L ContinuousLinearMap.adjoint P.inclL2 := by
    have h := congrArg ContinuousLinearMap.adjoint (hcom (star a))
    simpa only [ContinuousLinearMap.adjoint_comp, StarMemClass.coe_star, leftMul_star,
      ContinuousLinearMap.adjoint_adjoint] using h.symm
  have hV := (ContinuousLinearMap.norm_map_iff_adjoint_comp_self P.inclL2).1 P.norm_inclL2
  have hVV : P.inclL2 ∘L ContinuousLinearMap.adjoint P.inclL2 ∘L P.inclL2 = P.inclL2 := by
    rw [hV]
    rfl
  obtain ⟨W, hW, hsum⟩ := VonNeumannAlgebra.exists_finset_sum_eq_one (onL2 P).commutant
    (TracialVector.isFactor_commutant (isIIOneFactor_onL2 P).1)
    (fun T => if hT : T ∈ P.commutantL2 then (τ ⟨T, hT⟩).re else 0)
    (fun S hS T hT => by
      rw [mem_commutant_onL2_iff] at hS hT
      rw [dif_pos hS, dif_pos hT, dif_pos (add_mem hS hT), ← Complex.add_re, ← map_add]
      rfl)
    (fun T hT => by
      rw [mem_commutant_onL2_iff] at hT
      rw [dif_pos (mul_mem (star_mem hT) hT), dif_pos (mul_mem hT (star_mem hT))]
      exact congrArg Complex.re (hcomm (star ⟨T, hT⟩) ⟨T, hT⟩))
    (fun T hT => by
      rw [mem_commutant_onL2_iff] at hT
      rw [dif_pos (mul_mem (star_mem hT) hT)]
      exact (Complex.le_def.1 (hpos ⟨T, hT⟩)).1)
    (by
      rw [dif_pos (one_mem _)]
      exact fun h => one_ne_zero (h.symm.trans (congrArg Complex.re h1)).symm)
    (f := P.inclL2 ∘L ContinuousLinearMap.adjoint P.inclL2)
    (mem_commutant_onL2_iff.2 (P.mem_commutantL2_of_commute fun a => by
      change (P.inclL2 ∘L ContinuousLinearMap.adjoint P.inclL2) ∘L leftMul (a : M) =
        leftMul (a : M) ∘L P.inclL2 ∘L ContinuousLinearMap.adjoint P.inclL2
      rw [ContinuousLinearMap.comp_assoc, hcom', ← ContinuousLinearMap.comp_assoc, hcom]
      rfl))
    ⟨by
      change (P.inclL2 ∘L ContinuousLinearMap.adjoint P.inclL2) ∘L
        P.inclL2 ∘L ContinuousLinearMap.adjoint P.inclL2 = _
      rw [← ContinuousLinearMap.comp_assoc, ContinuousLinearMap.comp_assoc P.inclL2, hVV], by
      rw [isSelfAdjoint_iff, ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_comp,
        ContinuousLinearMap.adjoint_adjoint]⟩
    fun h0 => by
      rw [← ContinuousLinearMap.comp_assoc, h0, ContinuousLinearMap.zero_comp] at hVV
      have := P.norm_inclL2 (toL2 1)
      rw [← hVV, zero_apply, norm_zero, norm_toL2_one] at this
      exact zero_ne_one this
  have hb : IsModuleBasis P.leftAction fun w : W => (w : L2 M →L[ℂ] L2 M) ∘L P.inclL2 := by
    refine ⟨fun w a => ?_, fun η => ?_⟩
    · rw [ContinuousLinearMap.comp_assoc, hcom, ← ContinuousLinearMap.comp_assoc,
        ← ContinuousLinearMap.comp_assoc]
      exact congrArg (· ∘L P.inclL2)
        (VonNeumannAlgebra.mem_commutant_iff.1 (hW w w.2).1 _ ⟨a, a.2, rfl⟩).symm
    · have h (w : W) : ((w : L2 M →L[ℂ] L2 M) ∘L P.inclL2) (ContinuousLinearMap.adjoint
          ((w : L2 M →L[ℂ] L2 M) ∘L P.inclL2) η) = (w * star (w : L2 M →L[ℂ] L2 M)) η := by
        rw [ContinuousLinearMap.adjoint_comp]
        exact congrArg (fun T : L2 M →L[ℂ] L2 M => T (star (w : L2 M →L[ℂ] L2 M) η)) (hW w w.2).2
      simp only [h]
      convert hasSum_fintype fun w : W => (w * star (w : L2 M →L[ℂ] L2 M)) η
      rw [Finset.sum_coe_sort W fun w => (w * star w) η, ← sum_apply, hsum]
      rfl
  rw [Canon.Subfactor.HasFiniteIndex, Canon.Subfactor.index, moduleDim_eq_tsum hb, tsum_fintype]
  exact ENNReal.sum_ne_top.2 fun _ _ => ENNReal.ofReal_ne_top

variable (P) in
/-- **Extremal subfactors.** A subfactor `P` of a II₁ factor `M` is extremal in the sense of the
proofs exactly when the inclusion of `P` in `M`, read on `L²(M)` with the vector of `1`, is
officially extremal in standard form. -/
theorem isExtremal_iff_isExtremalInStandardForm :
    P.IsExtremal ↔ _root_.Subfactor.IsExtremalInStandardForm (onL2 P)
      (onL2 (Canon.Subfactor.self M)) (toL2 1) := by
  constructor
  · intro h
    obtain ⟨σ, hσ⟩ := exists_isTrace_commutant_onL2 (hasFiniteIndex_of_isExtremal h)
    obtain ⟨τ, h1, hcomm, hpos, hag⟩ := h
    have key := hσ.eq_smul_of_star_mul_self_nonneg
      (TracialVector.isFactor_commutant (isIIOneFactor_onL2 P).1)
      (τ.comp (StarSubalgebra.inclusion fun T hT => mem_commutant_onL2_iff.1 hT).toLinearMap)
      (fun x y => hcomm _ _) fun x => hpos _
    refine ⟨onL2_le_onL2_iff.2 fun x _ => Canon.Subfactor.mem_self x, dense_onL2_self M,
      isTrace_vectorTrace _, σ, hσ, ?_⟩
    rintro _ ⟨x, -, rfl⟩ hx
    have hx' : x ∈ P.relativeCommutant := leftMul_mem_commutant_onL2_iff.1 hx
    have h := key ⟨leftMul x, hx⟩
    have h1' : τ.comp (StarSubalgebra.inclusion fun T hT =>
        mem_commutant_onL2_iff.1 hT).toLinearMap (1 : (onL2 P).commutant.toStarSubalgebra) = 1 := h1
    rw [h1', one_mul] at h
    exact h.symm.trans ((hag x hx').trans (vectorTrace_leftMul x).symm)
  · rintro ⟨-, -, -, σ, hσ, hag⟩
    refine ⟨{ toFun := fun T => σ T
              map_add' := fun S T => hσ.map_add (mem_commutant_onL2_iff.2 S.2)
                (mem_commutant_onL2_iff.2 T.2)
              map_smul' := fun c T => hσ.map_smul c (mem_commutant_onL2_iff.2 T.2) }, hσ.map_one,
      fun S T => hσ.mul_comm (mem_commutant_onL2_iff.2 S.2) (mem_commutant_onL2_iff.2 T.2),
      fun S => ?_, fun x hx => ?_⟩
    · exact hσ.star_mul_self_nonneg (mem_commutant_onL2_iff.2 S.2)
    · exact (hag _ ⟨x, Canon.Subfactor.mem_self x, rfl⟩
        (leftMul_mem_commutant_onL2_iff.2 hx)).trans (vectorTrace_leftMul x)

end Published3.Links
