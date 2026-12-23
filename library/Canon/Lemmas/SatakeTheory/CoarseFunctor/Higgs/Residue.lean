import Canon.Lemmas.SatakeTheory.CoarseFunctor.Higgs.TraceForm
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Higgs.TangentSpan
import Canon.RingTheory.LaurentSeries.Derivation

/-!
# Higgs fields as linear forms on deformations

A linear form on the tangent vectors of a reductive group with values in Laurent series that kills
the integral ones is the residue of the trace form with an integral tangent vector.

## Main results

* `HopfAlgebra.IsReductive.exists_forall_eq_residue`
-/

noncomputable section

universe u

open Matrix
open scoped PowerSeries LaurentSeries

namespace LaurentSeries

/-- Two additive functions of a Laurent series that vanish on power series and agree on monomials
with a pole are equal. -/
theorem addMonoidHom_ext {K A : Type*} [CommRing K] [AddCommGroup A] {F G : K⸨X⸩ →+ A}
    (h0 : ∀ f : K⟦X⟧, F (HahnSeries.ofPowerSeries ℤ K f) = G (HahnSeries.ofPowerSeries ℤ K f))
    (h : ∀ (n : ℕ) a,
      F (HahnSeries.single (-(n + 1 : ℤ)) a) = G (HahnSeries.single (-(n + 1 : ℤ)) a)) :
    F = G := by
  have key (n : ℕ) (f : K⟦X⟧) :
      F (HahnSeries.single (-(n : ℤ)) 1 * HahnSeries.ofPowerSeries ℤ K f) =
      G (HahnSeries.single (-(n : ℤ)) 1 * HahnSeries.ofPowerSeries ℤ K f) := by
    induction n generalizing f with
    | zero => simpa using h0 f
    | succ n ih =>
      have hf : HahnSeries.single (-((n + 1 : ℕ) : ℤ)) 1 * HahnSeries.ofPowerSeries ℤ K f =
          HahnSeries.single (-(n : ℤ)) 1 *
            HahnSeries.ofPowerSeries ℤ K (PowerSeries.mk fun p ↦ PowerSeries.coeff (p + 1) f) +
          HahnSeries.single (-(n + 1 : ℤ)) (PowerSeries.constantCoeff f) := by
        conv_lhs => rw [PowerSeries.eq_shift_mul_X_add_const f]
        rw [map_add, map_mul, mul_add, HahnSeries.ofPowerSeries_X, HahnSeries.ofPowerSeries_C,
          HahnSeries.C_apply, HahnSeries.single_mul_single, mul_left_comm,
          HahnSeries.single_mul_single, mul_comm]
        simp
      rw [hf, map_add, map_add, ih, h]
  ext f
  obtain ⟨n, hn⟩ : ∃ n : ℕ, 0 ≤ n + f.order := ⟨(-f.order).toNat, by omega⟩
  obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le hn
  have hf : f = HahnSeries.single (-(n : ℤ)) 1 *
      HahnSeries.ofPowerSeries ℤ K (PowerSeries.X ^ m * f.powerSeriesPart) := by
    rw [map_mul, HahnSeries.ofPowerSeries_X_pow, ← mul_assoc, HahnSeries.single_mul_single,
      ← hm, neg_add_cancel_left, one_mul, single_order_mul_powerSeriesPart]
  rw [hf, key]

end LaurentSeries

namespace HopfAlgebra

section

variable {k H K : Type*} [CommRing k] [CommRing H] [HopfAlgebra k H] [CommRing K] [Algebra k K]

/-- An integral tangent vector as one with poles. -/
abbrev integral (v : tangentSpace k H K⟦X⟧) : tangentSpace k H K⸨X⸩ :=
  tangentBaseChange (LaurentSeries.ofPowerSeriesAlgHom k K) v

/-- **The linear forms of Higgs fields** on the tangent vectors over Laurent series: they vanish on
the integral ones. -/
structure IsHiggsForm (θ : tangentSpace k H K⸨X⸩ →+ K) : Prop where
  C_smul (a : K) (v : tangentSpace k H K⸨X⸩) : θ ((HahnSeries.C a : K⸨X⸩) • v) = a * θ v
  integral_eq_zero (v : tangentSpace k H K⟦X⟧) : θ (integral v) = 0

end

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [IsAlgClosed k] [CharZero k]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] {ι X Y : Type*} [AddCommGroup X]
  [AddCommGroup Y] {D : CellDatum k H ι X Y} {n : ℕ} {V : WeightRep D.torus n} [Finite ι]
  [Module.Finite ℤ X] {K : Type*} [Field K] [Algebra k K]

include D in
/-- **The trace form is nondegenerate over every algebra.** -/
theorem IsReductive.eq_zero_of_forall_trace_map (hG : IsReductive k H)
    (hV : Algebra.adjoin k (Set.range fun p : Fin n × Fin n => V.c p.1 p.2) = ⊤)
    {R : Type*} [CommRing R] [Algebra k R] {u : tangentSpace k H R} (hu : ∀ ξ : tangentSpace k H k,
      (V.tangentMat u * V.tangentMat (tangentBaseChange (Algebra.ofId k R) ξ)).trace = 0) :
    u = 0 := by
  classical
  let e := Module.Basis.ofVectorSpace k (tangentSpace k H k)
  choose g hg using fun j ↦ hG.exists_forall_eq_trace hV (e.coord j)
  have hge (i j) : (V.tangentMat (tangentBaseChange (Algebra.ofId k R) (g j)) *
      V.tangentMat (tangentBaseChange (Algebra.ofId k R) (e i))).trace =
        if i = j then 1 else 0 := by
    have h := hg j (e i)
    rw [e.coord_apply, e.repr_self, Finsupp.single_apply] at h
    rw [V.trace_tangentBaseChange]
    refine (congrArg (Algebra.ofId k R) h.symm).trans ?_
    split_ifs <;> simp
  obtain ⟨c, rfl⟩ := D.exists_eq_sum_smul e u
  have hc : c = 0 := by
    ext j
    have h := hu (g j)
    rw [trace_mul_comm, Finsupp.sum, map_sum, Matrix.mul_sum, trace_sum] at h
    rw [Finsupp.zero_apply, ← h, Finset.sum_eq_single j]
    · rw [map_smul, Matrix.mul_smul, trace_smul, hge, if_pos rfl, smul_eq_mul, mul_one]
    · intro i _ hi
      rw [map_smul, Matrix.mul_smul, trace_smul, hge, if_neg hi, smul_zero]
    · intro hj
      rw [Finsupp.notMem_support_iff.1 hj, zero_smul, map_zero, mul_zero, trace_zero]
  simp [hc]

omit [IsAlgClosed k] [CharZero k] [Algebra.FiniteType k H]
  [ConnectedSpace (PrimeSpectrum H)] in
include D in
/-- Additive functions of tangent vectors over Laurent series are determined by the integral ones
and the poles. -/
theorem tangentSpace_addMonoidHom_ext {K A : Type*} [CommRing K] [Algebra k K] [AddCommGroup A]
    {F G : tangentSpace k H K⸨X⸩ →+ A} (h0 : ∀ v, F (integral v) = G (integral v))
    (h : ∀ (m : ℕ) (a : K) (ξ : tangentSpace k H k),
      F ((HahnSeries.single (-(m + 1 : ℤ)) a : K⸨X⸩) •
        tangentBaseChange (Algebra.ofId k K⸨X⸩) ξ) =
      G ((HahnSeries.single (-(m + 1 : ℤ)) a : K⸨X⸩) •
        tangentBaseChange (Algebra.ofId k K⸨X⸩) ξ)) : F = G := by
  let bc (ξ : tangentSpace k H k) : tangentSpace k H K⸨X⸩ :=
    tangentBaseChange (Algebra.ofId k K⸨X⸩) ξ
  have hint (f : K⟦X⟧) (ξ) : HahnSeries.ofPowerSeries ℤ K f • bc ξ =
      integral (f • tangentBaseChange (Algebra.ofId k K⟦X⟧) ξ) := by
    rw [integral, tangentBaseChange_smul, tangentBaseChange_comp, Algebra.comp_ofId]
    rfl
  refine AddMonoidHom.ext fun w ↦ ?_
  suffices h : ∀ f : K⸨X⸩, F (f • w) = G (f • w) by simpa using h 1
  have hw : w ∈ Submodule.span K⸨X⸩ (Set.range bc) := (D.span_tangentBaseChange K⸨X⸩).ge trivial
  induction hw using Submodule.span_induction with
  | zero => simp
  | add x y _ _ hx hy => simp [hx, hy]
  | smul f x _ hx => exact fun g ↦ by rw [smul_smul]; exact hx _
  | mem x hx =>
    obtain ⟨ξ, rfl⟩ := hx
    exact DFunLike.congr_fun (LaurentSeries.addMonoidHom_ext
      (F := AddMonoidHom.mk' (fun f ↦ F (f • bc ξ)) fun f g ↦ by rw [add_smul, map_add])
      (G := AddMonoidHom.mk' (fun f ↦ G (f • bc ξ)) fun f g ↦ by rw [add_smul, map_add])
      (fun g ↦ by simp only [AddMonoidHom.mk'_apply]; rw [hint, h0]) fun m a ↦ h m a ξ)

include D in
/-- **Higgs fields are linear forms on the deformations.** A linear form that kills the integral
tangent vectors is the residue of the trace form with an integral tangent vector. -/
theorem IsReductive.exists_forall_eq_residue (hG : IsReductive k H)
    (hV : Algebra.adjoin k (Set.range fun p : Fin n × Fin n => V.c p.1 p.2) = ⊤)
    {θ : tangentSpace k H K⸨X⸩ →+ K} (hθ : IsHiggsForm θ) :
    ∃ v : tangentSpace k H K⟦X⟧, ∀ w : tangentSpace k H K⸨X⸩,
      θ w = (V.tangentMat (integral v) * V.tangentMat w).trace.coeff (-1) := by
  let bc (ξ : tangentSpace k H k) : tangentSpace k H K⸨X⸩ :=
    tangentBaseChange (Algebra.ofId k K⸨X⸩) ξ
  have halg (a : k) : algebraMap k K⸨X⸩ a = HahnSeries.C (algebraMap k K a) := by
    rw [HahnSeries.algebraMap_apply', PowerSeries.algebraMap_apply, HahnSeries.ofPowerSeries_C]
  let φ : tangentSpace k H k →ₗ[k] K⟦X⟧ :=
    { toFun := fun ξ ↦ PowerSeries.mk fun m ↦ θ ((HahnSeries.single (-(m + 1 : ℤ)) 1 : K⸨X⸩) • bc ξ)
      map_add' := fun v w ↦ by ext; simp [bc, tangentBaseChange_add]
      map_smul' := fun a v ↦ by
        ext m
        have h : (HahnSeries.single (-(m + 1 : ℤ)) 1 : K⸨X⸩) • bc (a • v) =
            (HahnSeries.C (algebraMap k K a) : K⸨X⸩) •
              (HahnSeries.single (-(m + 1 : ℤ)) 1 : K⸨X⸩) • bc v := by
          rw [smul_comm]
          refine congrArg _ ((tangentBaseChange_smul _ _ _).trans (congrArg (· • bc v) ?_))
          exact halg a
        rw [PowerSeries.coeff_mk, h, hθ.C_smul, RingHom.id_apply, Algebra.smul_def,
          PowerSeries.algebraMap_apply, PowerSeries.coeff_C_mul, PowerSeries.coeff_mk] }
  obtain ⟨v, hv⟩ := hG.exists_forall_eq_trace hV φ
  have hcoeff (f : K⟦X⟧) : (HahnSeries.ofPowerSeries ℤ K f).coeff (-1) = 0 :=
    (PowerSeries.coeff_coe _ _).trans (if_pos (by omega))
  refine ⟨v, DFunLike.congr_fun (tangentSpace_addMonoidHom_ext (D := D) (F := θ)
    (G := AddMonoidHom.mk' (fun w ↦ (V.tangentMat (integral v) * V.tangentMat w).trace.coeff (-1))
      fun v w ↦ by rw [map_add, mul_add, trace_add, HahnSeries.coeff_add]) (fun u ↦ ?_)
    fun m a ξ ↦ ?_)⟩
  · rw [AddMonoidHom.mk'_apply, hθ.integral_eq_zero, V.trace_tangentBaseChange]
    exact (hcoeff _).symm
  · have htr : (V.tangentMat (integral v) * V.tangentMat (bc ξ)).trace =
        HahnSeries.ofPowerSeries ℤ K (φ ξ) := by
      have h : bc ξ = integral (tangentBaseChange (Algebra.ofId k K⟦X⟧) ξ) := by
        rw [integral, tangentBaseChange_comp, Algebra.comp_ofId]
      rw [hv, h, V.trace_tangentBaseChange, V.tangentMat_baseChange]
      rfl
    have ha : (HahnSeries.single (-(m + 1 : ℤ)) a : K⸨X⸩) =
        HahnSeries.C a * HahnSeries.single (-(m + 1 : ℤ)) 1 := by
      simp [HahnSeries.C_apply]
    have hm : (-1 : ℤ) = m + -(m + 1) := by ring
    rw [AddMonoidHom.mk'_apply]
    conv_rhs => rw [map_smul, Matrix.mul_smul, trace_smul, htr, smul_eq_mul]
    rw [ha, mul_smul, hθ.C_smul, mul_assoc, HahnSeries.C_apply,
      HahnSeries.coeff_single_zero_mul, hm,
      HahnSeries.coeff_single_mul_add, one_mul, HahnSeries.ofPowerSeries_apply_coeff]
    simp [φ, bc]

omit [IsAlgClosed k] [CharZero k] [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] in
/-- The residue of the trace form over a larger field. -/
theorem WeightRep.eq_residue_of_baseChange {F : Type*} [Field F] [Algebra k F] (j : K →ₐ[k] F)
    {v : tangentSpace k H K⟦X⟧} {θ : tangentSpace k H K⸨X⸩ →+ K}
    (hv : ∀ w, θ w = (V.tangentMat (integral v) * V.tangentMat w).trace.coeff (-1))
    {θ' : tangentSpace k H F⸨X⸩ →+ F} (hθ : IsHiggsForm θ')
    (h : ∀ w, θ' (tangentBaseChange (LaurentSeries.mapCoeffAlgHom j) w) = j (θ w))
    (w : tangentSpace k H F⸨X⸩) : θ' w = (V.tangentMat (integral (tangentBaseChange
      (PowerSeries.mapAlgHom j) v)) * V.tangentMat w).trace.coeff (-1) := by
  refine DFunLike.congr_fun (tangentSpace_addMonoidHom_ext (D := D) (F := θ')
    (G := AddMonoidHom.mk' (fun w ↦ (V.tangentMat (integral (tangentBaseChange
      (PowerSeries.mapAlgHom j) v)) * V.tangentMat w).trace.coeff (-1))
      fun v w ↦ by rw [map_add, mul_add, trace_add, HahnSeries.coeff_add]) (fun u ↦ ?_)
    fun m a ξ ↦ ?_) w
  · rw [AddMonoidHom.mk'_apply, hθ.integral_eq_zero, V.trace_tangentBaseChange]
    exact ((PowerSeries.coeff_coe _ _).trans (if_pos (by omega))).symm
  · let u : tangentSpace k H K⸨X⸩ := (HahnSeries.single (-(m + 1 : ℤ)) 1 : K⸨X⸩) •
      tangentBaseChange (Algebra.ofId k K⸨X⸩) ξ
    have hu : (HahnSeries.single (-(m + 1 : ℤ)) a : F⸨X⸩) •
        tangentBaseChange (Algebra.ofId k F⸨X⸩) ξ =
          (HahnSeries.C a : F⸨X⸩) • tangentBaseChange (LaurentSeries.mapCoeffAlgHom j) u := by
      rw [tangentBaseChange_smul, tangentBaseChange_comp, Algebra.comp_ofId, smul_smul]
      refine congrArg (· • _) ?_
      have h1 : LaurentSeries.mapCoeffAlgHom j (HahnSeries.single (-(m + 1 : ℤ)) 1) =
          HahnSeries.single (-(m + 1 : ℤ)) 1 :=
        (HahnSeries.map_single (j : ZeroHom K F)).trans (congrArg _ (map_one j))
      rw [h1, HahnSeries.C_apply, HahnSeries.single_mul_single, zero_add, mul_one]
    have hv' : integral (tangentBaseChange (PowerSeries.mapAlgHom j) v) =
        tangentBaseChange (LaurentSeries.mapCoeffAlgHom j) (integral v) := by
      rw [integral, integral, tangentBaseChange_comp, tangentBaseChange_comp]
      refine congrArg (tangentBaseChange · v)
        (AlgHom.ext fun f ↦ HahnSeries.ext (funext fun i ↦ ?_))
      refine (PowerSeries.coeff_coe _ i).trans (Eq.trans ?_
        (congrArg j (PowerSeries.coeff_coe f i)).symm)
      split_ifs
      · exact (map_zero j).symm
      · exact congrArg _ (PowerSeries.mapAlgHom_apply j f)
    rw [AddMonoidHom.mk'_apply, hu, hθ.C_smul, h, hv]
    conv_rhs => rw [map_smul, Matrix.mul_smul, trace_smul, hv', V.trace_tangentBaseChange,
      smul_eq_mul]
    rw [HahnSeries.C_apply, HahnSeries.coeff_single_zero_mul]
    rfl

include D in
/-- A tangent vector that is orthogonal to the integral ones is integral. -/
theorem IsReductive.exists_integral_eq (hG : IsReductive k H)
    (hV : Algebra.adjoin k (Set.range fun p : Fin n × Fin n => V.c p.1 p.2) = ⊤)
    {u : tangentSpace k H K⸨X⸩} (hu : ∀ w : tangentSpace k H K⟦X⟧,
      (V.tangentMat u * V.tangentMat (integral w)).trace.coeff (-1) = 0) :
    ∃ v : tangentSpace k H K⟦X⟧, integral v = u := by
  obtain ⟨v, hv⟩ := hG.exists_forall_eq_residue hV
    (θ := AddMonoidHom.mk' (fun w ↦ (V.tangentMat u * V.tangentMat w).trace.coeff (-1))
      fun v w ↦ by rw [map_add, mul_add, trace_add, HahnSeries.coeff_add])
    ⟨fun a w ↦ by
      rw [AddMonoidHom.mk'_apply, map_smul, Matrix.mul_smul, trace_smul, smul_eq_mul,
        HahnSeries.C_apply, HahnSeries.coeff_single_zero_mul], hu⟩
  refine ⟨v, sub_eq_zero.1 (hG.eq_zero_of_forall_trace_map hV fun ξ ↦ HahnSeries.ext
    (funext fun m ↦ ?_))⟩
  have hm (f : K⸨X⸩) : (HahnSeries.single (-1 - m) (1 : K) * f).coeff (-1) = f.coeff m := by
    conv_lhs => rw [show (-1 : ℤ) = m + (-1 - m) by ring]
    rw [show m + (-1 - m) - m = -1 - m by ring, HahnSeries.coeff_single_mul_add, one_mul]
  have h := hv ((HahnSeries.single (-1 - m) (1 : K) : K⸨X⸩) •
    tangentBaseChange (Algebra.ofId k K⸨X⸩) ξ)
  rw [AddMonoidHom.mk'_apply, map_smul, Matrix.mul_smul, Matrix.mul_smul, trace_smul, trace_smul,
    smul_eq_mul, smul_eq_mul, hm, hm] at h
  rw [map_sub, sub_mul, trace_sub, HahnSeries.coeff_sub, ← h, sub_self, HahnSeries.coeff_zero]

end HopfAlgebra
