/-
Lemmas on the singular vectors of Verma modules and on the quotient by them.
-/
import Canon.Published3.QuantumGroup.SingularVector
import Canon.Lemmas.QuantumGroup.SerrePresentation
import Canon.Lemmas.QuantumGroup.VermaLift
import Canon.Lemmas.QuantumGroup.HighestWeight.Integrable
import Mathlib.Algebra.Polynomial.Basic

/-!
# Lemmas on singular vectors

* `singularVector_eq`: the exponent, for a weight with `wt (root i) = d i * n`.
* `E_smul_singularVector`, `singularVector_mem_weightSpace`, `singularVector_ne_zero`: it is a
  highest weight vector, of weight `wt - (n + 1) α_i`, for every `q`.
* `DominantModule.mk`, `DominantModule.vac`: the quotient map and the class of the generator.
* `DominantModule.lift`, `DominantModule.hom_ext`: the universal property of the quotient.
-/

namespace Published3.QuantumGroup

open _root_.QuantumGroup

noncomputable section

variable {I : Type*} {Λ : Type*} [AddCommGroup Λ] {C : CartanDatum I}
variable {k : Type*} [Field k] {q : kˣ} {R : LatticeDatum C Λ}
variable {wt : Λ →+ ℤ} {hwt : R.IsDominant wt}

/-- If `wt (root i) = d i * n`, the singular vector is `F_i ^ (n + 1) v`. -/
theorem singularVector_eq {i : I} {n : ℕ} (hn : wt (R.root i) = (C.d i : ℤ) * n) :
    singularVector q R wt hwt i = Uq.F k q R i ^ (n + 1) • vermaVac q R wt := by
  have hd : (C.d i : ℤ) ≠ 0 := by exact_mod_cast (C.d_pos i).ne'
  rw [singularVector, hn, Int.mul_ediv_cancel_left _ hd, Int.toNat_natCast]

/-- The singular vectors are killed by every `E_j`. -/
theorem E_smul_singularVector (i j : I) :
    Uq.E k q R j • singularVector q R wt hwt i = 0 := by
  obtain ⟨n, hn⟩ := hwt i
  rw [singularVector_eq hn]
  exact E_smul_F_pow_smul_eq_zero (K_smul_vermaVac q R wt) (E_smul_vermaVac q R wt) hn j

/-- The singular vector `F_i ^ (n + 1) v` has weight `wt - (n + 1) α_i`. -/
theorem singularVector_mem_weightSpace {i : I} {n : ℕ} (hn : wt (R.root i) = (C.d i : ℤ) * n) :
    singularVector q R wt hwt i ∈
      weightSpace q R (VermaModuleB q R wt) (wt - (n + 1) • R.pairing i) := by
  rw [singularVector_eq hn]
  exact Uq.F_pow_smul_mem_weightSpace (K_smul_vermaVac q R wt) i (n + 1)

/-- The powers of the generators `F_i` are not zero, for every `q`. -/
theorem F_pow_ne_zero (i : I) (n : ℕ) : Uq.F k q R i ^ n ≠ 0 := by
  classical
  intro h
  have h1 : FreeAlgebra.lift k (Uq.F k q R) (FreeAlgebra.ι k i ^ n) = 0 := by
    rw [map_pow, FreeAlgebra.lift_ι_apply, h]
  rw [Uq.lift_F_eq_zero_iff] at h1
  let g : I → Polynomial k := fun j => if j = i then Polynomial.X else 0
  have hg : ∀ ⦃x y : FreeAlgebra k I⦄, Uq.SerreRel k q C x y →
      FreeAlgebra.lift k g x = FreeAlgebra.lift k g y := by
    rintro x y ⟨a, b, hab, rfl, rfl⟩
    rw [map_qSerre, FreeAlgebra.lift_ι_apply, FreeAlgebra.lift_ι_apply, map_zero]
    by_cases hb : b = i
    · have ha : g a = 0 := if_neg fun h => hab (h.trans hb.symm)
      have hs : 1 ≤ C.serreExp a b := by
        have := C.cartan_nonpos a b hab
        unfold CartanDatum.serreExp
        omega
      rw [ha, qSerre]
      refine Finset.sum_eq_zero fun l hl => ?_
      rcases Nat.eq_zero_or_pos l with rfl | hl
      · rw [Nat.sub_zero, zero_pow (by omega), zero_mul, zero_mul, smul_zero]
      · rw [zero_pow hl.ne', mul_zero, smul_zero]
    · have hb' : g b = 0 := if_neg hb
      rw [hb']
      exact Uq.qSerre_zero_right _ _ _
  let ψ : RingQuot (Uq.SerreRel k q C) →ₐ[k] Polynomial k :=
    RingQuot.liftAlgHom k ⟨FreeAlgebra.lift k g, hg⟩
  have h2 : FreeAlgebra.lift k g (FreeAlgebra.ι k i ^ n) = 0 :=
    (RingQuot.liftAlgHom_mkAlgHom_apply k _ hg _).symm.trans
      ((congrArg ψ h1).trans (map_zero ψ))
  rw [map_pow, FreeAlgebra.lift_ι_apply] at h2
  have h3 : g i = Polynomial.X := if_pos rfl
  rw [h3] at h2
  exact pow_ne_zero n Polynomial.X_ne_zero h2

/-- The singular vectors are not zero, for every `q`. -/
theorem singularVector_ne_zero (i : I) : singularVector q R wt hwt i ≠ 0 := by
  intro h
  have h1 : Uq.F k q R i ^ ((wt (R.root i) / C.d i).toNat + 1) ∈
      Algebra.adjoin k (Set.range (Uq.F k q R)) :=
    Subalgebra.pow_mem _ (Algebra.subset_adjoin (Set.mem_range_self i)) _
  exact F_pow_ne_zero i _ (VermaModuleB.eq_zero_of_smul_vermaVac q R wt h1 h)

namespace DominantModule

variable (q R wt hwt)

/-- The quotient map from the Verma module. -/
def mk : VermaModuleB q R wt →ₗ[Uq k q R] DominantModule q R wt hwt :=
  (singularSubmodule q R wt hwt).mkQ

/-- The class of the generator of the Verma module. -/
def vac : DominantModule q R wt hwt :=
  mk q R wt hwt (vermaVac q R wt)

theorem mk_surjective : Function.Surjective (mk q R wt hwt) :=
  Submodule.mkQ_surjective _

theorem ker_mk : LinearMap.ker (mk q R wt hwt) = singularSubmodule q R wt hwt :=
  Submodule.ker_mkQ _

theorem E_smul_vac (i : I) : Uq.E k q R i • vac q R wt hwt = 0 := by
  rw [vac, ← map_smul, E_smul_vermaVac, map_zero]

theorem K_smul_vac (μ : Λ) :
    Uq.K k q R μ • vac q R wt hwt = ((q ^ wt μ : kˣ) : k) • vac q R wt hwt := by
  rw [vac, ← map_smul, K_smul_vermaVac]
  exact (mk q R wt hwt).map_smul_of_tower _ _

theorem span_vac : Submodule.span (Uq k q R) {vac q R wt hwt} = ⊤ := by
  have h := congrArg (Submodule.map (mk q R wt hwt)) (span_vermaVac q R wt)
  rwa [Submodule.map_span, Set.image_singleton, Submodule.map_top,
    LinearMap.range_eq_top.mpr (mk_surjective q R wt hwt)] at h

variable {q R wt hwt}

/-- `F_i ^ (n + 1)` kills the generator when `wt (root i) = d i * n`. -/
theorem F_pow_smul_vac {i : I} {n : ℕ} (hn : wt (R.root i) = (C.d i : ℤ) * n) :
    Uq.F k q R i ^ (n + 1) • vac q R wt hwt = 0 := by
  have h : singularVector q R wt hwt i ∈ LinearMap.ker (mk q R wt hwt) := by
    rw [ker_mk]
    exact Submodule.subset_span ⟨i, rfl⟩
  rw [vac, ← map_smul, ← singularVector_eq (hwt := hwt) hn]
  exact h

variable {V : Type*} [AddCommGroup V] [Module k V] [Module (Uq k q R) V]
  [IsScalarTower k (Uq k q R) V]

/-- The map out of the quotient attached to a vector with the defining relations. -/
def lift (w : V) (hE : ∀ i, Uq.E k q R i • w = 0)
    (hK : ∀ μ, Uq.K k q R μ • w = ((q ^ wt μ : kˣ) : k) • w)
    (hF : ∀ i, ∀ n : ℕ, wt (R.root i) = (C.d i : ℤ) * n → Uq.F k q R i ^ (n + 1) • w = 0) :
    DominantModule q R wt hwt →ₗ[Uq k q R] V :=
  (singularSubmodule q R wt hwt).liftQ (VermaModuleB.lift q R wt w hE hK) <| by
    rw [singularSubmodule, Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    obtain ⟨n, hn⟩ := hwt i
    rw [SetLike.mem_coe, LinearMap.mem_ker, singularVector_eq hn, map_smul,
      VermaModuleB.lift_vermaVac, hF i n hn]

theorem lift_vac {w : V} {hE : ∀ i, Uq.E k q R i • w = 0}
    {hK : ∀ μ, Uq.K k q R μ • w = ((q ^ wt μ : kˣ) : k) • w}
    {hF : ∀ i, ∀ n : ℕ, wt (R.root i) = (C.d i : ℤ) * n → Uq.F k q R i ^ (n + 1) • w = 0} :
    lift (hwt := hwt) w hE hK hF (vac q R wt hwt) = w :=
  VermaModuleB.lift_vermaVac (hE := hE) (hK := hK)

omit [Module k V] [IsScalarTower k (Uq k q R) V] in
/-- Two maps out of the quotient that agree on the generator are equal. -/
theorem hom_ext {f g : DominantModule q R wt hwt →ₗ[Uq k q R] V}
    (h : f (vac q R wt hwt) = g (vac q R wt hwt)) : f = g := by
  refine LinearMap.ext_on (span_vac q R wt hwt) ?_
  rintro _ rfl
  exact h

end DominantModule

end

end Published3.QuantumGroup
