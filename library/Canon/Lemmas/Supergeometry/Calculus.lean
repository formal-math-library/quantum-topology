/-
Smooth functions of even functions on a supermanifold.
-/
import Canon.Lemmas.Supergeometry.Points
import Canon.Lemmas.Supergeometry.SuperDomain
import Canon.Lemmas.Analysis.Hadamard
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.RingTheory.Nilpotent.Basic
import Mathlib.RingTheory.PowerSeries.Trunc

/-!
# Smooth functions of even functions

A smooth function `f` on the real line can be applied to a global function `a` on a supermanifold:
in a chart the result is the Taylor series of `f` at the body of `a`, which is a finite sum.  Two
homomorphisms of the smooth functions on the line into an algebra which agree on the coordinate
are equal as soon as they send some `x - c` to a nilpotent element.

## Main results

* `Supermanifold.algHom_ext_of_isNilpotent`: the uniqueness.
* `Supermanifold.smoothEval a`: the homomorphism `f ↦ f(a)`.
-/

open TopologicalSpace Set Filter
open scoped Manifold ContDiff Topology

noncomputable section

universe u

namespace Supermanifold

/-- The coordinate of the real line. -/
def lineCoord : C^∞⟮𝓘(ℝ), ℝ; 𝓘(ℝ), ℝ⟯ := ⟨fun t => t, contMDiff_id⟩

/-- A smooth function minus its value at `c` is `x - c` times a smooth function. -/
theorem exists_eq_sub_mul (f : C^∞⟮𝓘(ℝ), ℝ; 𝓘(ℝ), ℝ⟯) (c : ℝ) :
    ∃ g : C^∞⟮𝓘(ℝ), ℝ; 𝓘(ℝ), ℝ⟯,
      f = algebraMap ℝ _ (f c) + (lineCoord - algebraMap ℝ _ c) * g := by
  have hf : ContDiff ℝ ∞ fun t => f (t + c) :=
    (contMDiff_iff_contDiff.mp f.contMDiff).comp (contDiff_id.add contDiff_const)
  have hm := Hadamard.contDiff_meanFDeriv hf
  refine ⟨⟨fun t => Hadamard.meanFDeriv (fun t => f (t + c)) (t - c) 1,
    contMDiff_iff_contDiff.mpr ((hm.comp (contDiff_id.sub contDiff_const)).clm_apply
      contDiff_const)⟩, ?_⟩
  ext t
  have h := Hadamard.meanFDeriv_apply hf (t - c)
  have e : Hadamard.meanFDeriv (fun t => f (t + c)) (t - c) (t - c) =
      (t - c) * Hadamard.meanFDeriv (fun t => f (t + c)) (t - c) 1 := by
    conv_lhs => rw [show t - c = (t - c) • (1 : ℝ) by simp]
    rw [map_smul, smul_eq_mul]
    simp
  simp only [sub_add_cancel, zero_add] at h
  show f t = f c + (t - c) * Hadamard.meanFDeriv (fun t => f (t + c)) (t - c) 1
  rw [← e]
  linarith [h]

/-- Homomorphisms of the smooth functions on the line which agree on the coordinate are equal,
if the coordinate goes to a number plus a nilpotent. -/
theorem algHom_ext_of_isNilpotent {A : Type*} [Ring A] [Algebra ℝ A]
    (φ ψ : C^∞⟮𝓘(ℝ), ℝ; 𝓘(ℝ), ℝ⟯ →ₐ[ℝ] A) (c : ℝ) (h : φ lineCoord = ψ lineCoord)
    (hn : IsNilpotent (φ lineCoord - algebraMap ℝ A c)) : φ = ψ := by
  obtain ⟨N, hN⟩ := hn
  have key : ∀ k : ℕ, ∀ f, ∃ g, φ f - ψ f =
      (φ lineCoord - algebraMap ℝ A c) ^ k * (φ g - ψ g) := by
    intro k
    induction k with
    | zero => exact fun f => ⟨f, by rw [pow_zero, one_mul]⟩
    | succ k ih =>
      intro f
      obtain ⟨g, hg⟩ := ih f
      obtain ⟨g', hg'⟩ := exists_eq_sub_mul g c
      refine ⟨g', ?_⟩
      have e : φ g - ψ g = (φ lineCoord - algebraMap ℝ A c) * (φ g' - ψ g') := by
        conv_lhs => rw [hg']
        simp only [map_add, map_mul, map_sub, AlgHom.commutes, h]
        rw [add_sub_add_left_eq_sub, mul_sub]
      rw [hg, e, pow_succ, mul_assoc]
  refine AlgHom.ext fun f => ?_
  obtain ⟨g, hg⟩ := key N f
  rwa [hN, zero_mul, sub_eq_zero] at hg

variable {q : ℕ}

/-- The Taylor series of a function at a point. -/
def taylorSeries (f : ℝ → ℝ) (c : ℝ) : PowerSeries ℝ :=
  PowerSeries.mk fun k => (Nat.factorial k : ℝ)⁻¹ * iteratedDeriv k f c

theorem taylorSeries_mul {f g : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (c : ℝ) :
    taylorSeries (f * g) c = taylorSeries f c * taylorSeries g c := by
  ext k
  rw [taylorSeries, taylorSeries, taylorSeries, PowerSeries.coeff_mk, PowerSeries.coeff_mul,
    iteratedDeriv_mul (hf.contDiffAt.of_le (by exact_mod_cast le_top))
      (hg.contDiffAt.of_le (by exact_mod_cast le_top)),
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [PowerSeries.coeff_mk, PowerSeries.coeff_mk]
  have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  rw [Nat.cast_choose ℝ hik]
  field_simp

/-- The nilpotent part of an element of an exterior algebra. -/
def nilPart (w : ExteriorAlgebra ℝ (Fin q → ℝ)) : ExteriorAlgebra ℝ (Fin q → ℝ) :=
  w - algebraMap ℝ _ (ExteriorAlgebra.algebraMapInv w)

theorem nilPart_pow (w : ExteriorAlgebra ℝ (Fin q → ℝ)) : nilPart w ^ (q + 1) = 0 := by
  have hm : nilPart w ∈ LinearMap.ker (ExteriorAlgebra.algebraMapInv
      (R := ℝ) (M := Fin q → ℝ)).toLinearMap := by
    simp [nilPart]
  have h := ExteriorAlgebra.ker_algebraMapInv_pow_eq_bot (K := ℝ) (W := Fin q → ℝ)
  rw [Module.finrank_fin_fun] at h
  have := Submodule.pow_mem_pow _ hm (q + 1)
  rwa [h, Submodule.mem_bot] at this

/-- The value of the Taylor series of `f` at an element of an exterior algebra. -/
def taylorEval (w : ExteriorAlgebra ℝ (Fin q → ℝ)) (f : ℝ → ℝ) :
    ExteriorAlgebra ℝ (Fin q → ℝ) :=
  Polynomial.aeval (nilPart w)
    (PowerSeries.trunc (q + 1) (taylorSeries f (ExteriorAlgebra.algebraMapInv w)))

theorem aeval_trunc (n : ExteriorAlgebra ℝ (Fin q → ℝ)) (hn : n ^ (q + 1) = 0)
    (p : Polynomial ℝ) :
    Polynomial.aeval n (PowerSeries.trunc (q + 1) (p : PowerSeries ℝ)) =
      Polynomial.aeval n p := by
  rw [Polynomial.aeval_eq_sum_range' (PowerSeries.natDegree_trunc_lt _ q),
    Polynomial.aeval_eq_sum_range' (Nat.lt_of_lt_of_le (Nat.lt_succ_self p.natDegree)
      (Nat.le_max_right (q + 1) _)), ← Finset.sum_range_add_sum_Ico _ (Nat.le_max_left _ _)]
  rw [Finset.sum_eq_zero (s := Finset.Ico _ _) fun i hi => ?_, add_zero]
  · refine Finset.sum_congr rfl fun i hi => ?_
    rw [PowerSeries.coeff_trunc, if_pos (Finset.mem_range.mp hi), Polynomial.coeff_coe]
  · have hi' : q + 1 ≤ i := (Finset.mem_Ico.mp hi).1
    rw [← Nat.add_sub_cancel' hi', pow_add, hn, zero_mul, smul_zero]

theorem taylorEval_mul (w : ExteriorAlgebra ℝ (Fin q → ℝ)) {f g : ℝ → ℝ}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) :
    taylorEval w (f * g) = taylorEval w f * taylorEval w g := by
  rw [taylorEval, taylorEval, taylorEval, taylorSeries_mul hf hg,
    ← PowerSeries.trunc_trunc_mul_trunc, ← Polynomial.coe_mul, aeval_trunc _ (nilPart_pow w),
    map_mul]

theorem taylorEval_const (w : ExteriorAlgebra ℝ (Fin q → ℝ)) (r : ℝ) :
    taylorEval w (fun _ => r) = algebraMap ℝ _ r := by
  rw [taylorEval, Polynomial.aeval_eq_sum_range' (PowerSeries.natDegree_trunc_lt _ q),
    Finset.sum_eq_single 0]
  · simp [PowerSeries.coeff_trunc, taylorSeries, Algebra.algebraMap_eq_smul_one]
  · intro k _ hk
    simp [PowerSeries.coeff_trunc, taylorSeries, iteratedDeriv_const, hk]
  · simp

theorem taylorEval_id (w : ExteriorAlgebra ℝ (Fin q → ℝ)) :
    taylorEval w (fun t => t) = w := by
  have hT : ∀ k, iteratedDeriv (k + 2) (fun t : ℝ => t) (ExteriorAlgebra.algebraMapInv w) = 0 :=
    fun k => by
    rw [iteratedDeriv_succ', deriv_id'', iteratedDeriv_const, if_neg (Nat.succ_ne_zero k)]
  rw [taylorEval, Polynomial.aeval_eq_sum_range' (PowerSeries.natDegree_trunc_lt _ q)]
  rcases q with _ | q
  · have h := nilPart_pow w
    rw [pow_one, nilPart, sub_eq_zero] at h
    rw [Finset.sum_range_one]
    simp [taylorSeries, ← Algebra.algebraMap_eq_smul_one, ← h]
  · rw [← Finset.sum_erase_add _ _ (Finset.mem_range.mpr (Nat.one_lt_succ_succ q)),
      Finset.sum_eq_single 0]
    · simp [PowerSeries.coeff_trunc, taylorSeries, nilPart, ← Algebra.algebraMap_eq_smul_one]
    · intro k hk hk0
      obtain ⟨k, rfl⟩ : ∃ m, k = m + 2 := ⟨k - 2, by
        simp only [Finset.mem_erase] at hk; omega⟩
      simp [PowerSeries.coeff_trunc, taylorSeries, hT]
    · simp

/-- `f ↦ f(w)`, the Taylor series at the body of an element of an exterior algebra. -/
def taylorHom (w : ExteriorAlgebra ℝ (Fin q → ℝ)) :
    C^∞⟮𝓘(ℝ), ℝ; 𝓘(ℝ), ℝ⟯ →ₐ[ℝ] ExteriorAlgebra ℝ (Fin q → ℝ) where
  toFun f := taylorEval w f
  map_one' := (taylorEval_const w 1).trans (map_one _)
  map_mul' f g := taylorEval_mul w (contMDiff_iff_contDiff.mp f.contMDiff)
    (contMDiff_iff_contDiff.mp g.contMDiff)
  map_zero' := (taylorEval_const w 0).trans (map_zero _)
  map_add' f g := by
    have hf := contMDiff_iff_contDiff.mp f.contMDiff
    have hg := contMDiff_iff_contDiff.mp g.contMDiff
    rw [taylorEval, taylorEval, taylorEval, ← map_add, ← map_add]
    congr 2
    ext k
    simp only [map_add, taylorSeries, PowerSeries.coeff_mk, ContMDiffMap.coe_add]
    rw [iteratedDeriv_add (hf.contDiffAt.of_le (by exact_mod_cast le_top))
      (hg.contDiffAt.of_le (by exact_mod_cast le_top)), mul_add]
  commutes' r := taylorEval_const w r

variable (S : Supermanifold.{u})

/-- Homomorphisms into the values at a point are fixed by the value of the coordinate. -/
theorem chartEval_algHom_eq {V : Opens S.space} (φ : C^∞⟮𝓘(ℝ), ℝ; 𝓘(ℝ), ℝ⟯ →ₐ[ℝ] S.functions V)
    (x₀ : S.space) {p : S.space} (hp : p ∈ S.chartDomain x₀) (hpV : p ∈ V)
    (f : C^∞⟮𝓘(ℝ), ℝ; 𝓘(ℝ), ℝ⟯) :
    S.chartEval x₀ hp hpV (φ f) = taylorHom (S.chartEval x₀ hp hpV (φ lineCoord)) f := by
  refine DFunLike.congr_fun (algHom_ext_of_isNilpotent ((S.chartEval x₀ hp hpV).comp φ)
    (taylorHom _) (ExteriorAlgebra.algebraMapInv (S.chartEval x₀ hp hpV (φ lineCoord)))
    (taylorEval_id _).symm ⟨S.oddDim + 1, nilPart_pow _⟩) f

/-- In one chart the composite of a smooth function with an even function is a function. -/
theorem taylorHom_mem {p : ℕ} {W : Opens (EuclideanSpace ℝ (Fin p))}
    (g : grassmannFunctions p q W) (f : C^∞⟮𝓘(ℝ), ℝ; 𝓘(ℝ), ℝ⟯) :
    (fun z => taylorHom (g.1 z) f) ∈ grassmannFunctions p q W := by
  let ε : ExteriorAlgebra ℝ (Fin q → ℝ) →ₐ[ℝ] ℝ := ExteriorAlgebra.algebraMapInv
  have hε : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin p)) 𝓘(ℝ) ∞ fun z => ε (g.1 z) := by
    have e : (fun z => ε (g.1 z)) = fun z => ∑ s, (grassmannBasis q).repr (g.1 z) s *
        ε (grassmannBasis q s) := funext fun z => by
      conv_lhs => rw [← (grassmannBasis q).sum_repr (g.1 z)]
      rw [map_sum]
      exact Finset.sum_congr rfl fun s _ => (map_smul ε _ _).trans (smul_eq_mul _ _)
    rw [e]
    exact contMDiff_finsetSum fun s _ => (g.2 s).mul contMDiff_const
  have scal : ∀ F : ℝ → ℝ, ContDiff ℝ ∞ F →
      (fun z => algebraMap ℝ (ExteriorAlgebra ℝ (Fin q → ℝ)) (F (ε (g.1 z)))) ∈
        grassmannFunctions p q W := fun F hF s => by
    have e : (fun z => (grassmannBasis q).repr
        (algebraMap ℝ (ExteriorAlgebra ℝ (Fin q → ℝ)) (F (ε (g.1 z)))) s) =
        fun z => F (ε (g.1 z)) * (grassmannBasis q).repr 1 s := funext fun z => by
      rw [Algebra.algebraMap_eq_smul_one, map_smul]; rfl
    rw [e]
    exact ((hF.contMDiff).comp hε).mul contMDiff_const
  have hn : (fun z => nilPart (g.1 z)) ∈ grassmannFunctions p q W := by
    have e : (fun z => nilPart (g.1 z)) = (g.1 : W → _) -
        fun z => algebraMap ℝ (ExteriorAlgebra ℝ (Fin q → ℝ)) (ε (g.1 z)) := rfl
    rw [e]
    exact sub_mem g.2 (scal (fun t => t) contDiff_fun_id)
  have e : (fun z => taylorHom (g.1 z) f) = ∑ k ∈ Finset.range (q + 1),
      (fun z => algebraMap ℝ (ExteriorAlgebra ℝ (Fin q → ℝ))
        ((Nat.factorial k : ℝ)⁻¹ * iteratedDeriv k f (ε (g.1 z)))) *
      (fun z => nilPart (g.1 z)) ^ k := funext fun z => by
    rw [Finset.sum_apply]
    show taylorEval _ _ = _
    rw [taylorEval, Polynomial.aeval_eq_sum_range' (PowerSeries.natDegree_trunc_lt _ q)]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [PowerSeries.coeff_trunc, if_pos (Finset.mem_range.mp hk), taylorSeries,
      PowerSeries.coeff_mk, Pi.mul_apply, Pi.pow_apply, Algebra.smul_def]
  rw [e]
  refine sum_mem fun k _ => mul_mem (scal (fun t => (Nat.factorial k : ℝ)⁻¹ * iteratedDeriv k f t)
    ?_) (pow_mem hn k)
  refine contDiff_const.mul ?_
  rw [iteratedDeriv_eq_iterate]
  exact ContDiff.iterate_deriv k (contMDiff_iff_contDiff.mp f.contMDiff)

/-- A function in a chart whose body vanishes nowhere is invertible. -/
theorem isUnit_of_body_ne_zero {p : ℕ} {W : Opens (EuclideanSpace ℝ (Fin p))}
    (g : grassmannFunctions p q W) (hg : ∀ z, ExteriorAlgebra.algebraMapInv (g.1 z) ≠ 0) :
    IsUnit g := by
  let ε : ExteriorAlgebra ℝ (Fin q → ℝ) →ₐ[ℝ] ℝ := ExteriorAlgebra.algebraMapInv
  have hε : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin p)) 𝓘(ℝ) ∞ fun z => ε (g.1 z) := by
    have e : (fun z => ε (g.1 z)) = fun z => ∑ s, (grassmannBasis q).repr (g.1 z) s *
        ε (grassmannBasis q s) := funext fun z => by
      conv_lhs => rw [← (grassmannBasis q).sum_repr (g.1 z)]
      rw [map_sum]
      exact Finset.sum_congr rfl fun s _ => (map_smul ε _ _).trans (smul_eq_mul _ _)
    rw [e]
    exact contMDiff_finsetSum fun s _ => (g.2 s).mul contMDiff_const
  let c : grassmannFunctions p q W :=
    ⟨fun z => algebraMap ℝ _ (ε (g.1 z))⁻¹, fun s => by
      have e : (fun z => (grassmannBasis q).repr
          (algebraMap ℝ (ExteriorAlgebra ℝ (Fin q → ℝ)) (ε (g.1 z))⁻¹) s) =
          fun z => (ε (g.1 z))⁻¹ * (grassmannBasis q).repr 1 s := funext fun z => by
        rw [Algebra.algebraMap_eq_smul_one, map_smul]; rfl
      rw [e]
      exact (hε.inv₀ hg).mul contMDiff_const⟩
  have hn : IsNilpotent (c * g - 1) := by
    refine ⟨q + 1, Subtype.ext (funext fun z => ?_)⟩
    show ((c.1 z) * g.1 z - 1) ^ (q + 1) = 0
    have e : c.1 z * g.1 z - 1 = nilPart (c.1 z * g.1 z) := by
      rw [nilPart, map_mul, show c.1 z = algebraMap ℝ _ (ε (g.1 z))⁻¹ from rfl,
        ExteriorAlgebra.algebraMap_leftInverse _, inv_mul_cancel₀ (hg z), map_one]
    rw [e]
    exact nilPart_pow _
  obtain ⟨v, hv⟩ := IsNilpotent.isUnit_one_add hn
  have hv' : (v : grassmannFunctions p q W) = c * g := hv.trans (add_sub_cancel _ _)
  have hcg : g * c = c * g := Subtype.ext (funext fun z => (Algebra.commutes _ _).symm)
  refine isUnit_iff_exists_and_exists.mpr
    ⟨⟨c * (↑v⁻¹ : grassmannFunctions p q W), ?_⟩, ⟨(↑v⁻¹ : grassmannFunctions p q W) * c, ?_⟩⟩
  · rw [← mul_assoc, hcg, ← hv', Units.mul_inv]
  · rw [mul_assoc, ← hv', Units.inv_mul]

/-- The body of a function does not depend on the chart. -/
theorem algebraMapInv_chartEval {V : Opens S.space} (a : S.functions V) (x₀ : S.space)
    {q : S.space} (hq : q ∈ S.chartDomain x₀) (hqV : q ∈ V) :
    ExteriorAlgebra.algebraMapInv (S.chartEval x₀ hq hqV a) =
      ExteriorAlgebra.algebraMapInv (S.chartEval q (S.mem_chartDomain q) hqV a) := by
  by_contra hne
  let r := ExteriorAlgebra.algebraMapInv (S.chartEval x₀ hq hqV a)
  let b : S.functions V := a - algebraMap ℝ _ r
  let T := S.chartTriv q _ (S.chartCoords_le q V)
  let g := T (S.restrict (S.chartPreimage_chartCoords_le q V) b)
  have hz : ExteriorAlgebra.algebraMapInv (g.1 (S.chartPoint q (S.mem_chartDomain q) hqV)) ≠ 0 := by
    change ExteriorAlgebra.algebraMapInv (S.chartEval q (S.mem_chartDomain q) hqV b) ≠ 0
    rw [map_sub, map_sub, AlgHom.commutes, AlgHom.commutes, Algebra.algebraMap_self_apply]
    exact sub_ne_zero.mpr fun h => hne h.symm
  have hc : Continuous fun z => ExteriorAlgebra.algebraMapInv (g.1 z) := by
    have e : (fun z => ExteriorAlgebra.algebraMapInv (g.1 z)) = fun z =>
        ∑ s, (grassmannBasis S.oddDim).repr (g.1 z) s *
          ExteriorAlgebra.algebraMapInv (grassmannBasis S.oddDim s) := funext fun z => by
      conv_lhs => rw [← (grassmannBasis S.oddDim).sum_repr (g.1 z)]
      rw [map_sum]
      exact Finset.sum_congr rfl fun s _ => (map_smul _ _ _).trans (smul_eq_mul _ _)
    rw [e]
    exact continuous_finsetSum _ fun s _ => (g.2 s).continuous.mul continuous_const
  let V' : Opens (EuclideanSpace ℝ (Fin S.evenDim)) :=
    ⟨Subtype.val '' {z | ExteriorAlgebra.algebraMapInv (g.1 z) ≠ 0},
      (S.chartCoords q V).2.isOpenMap_subtype_val _ (isOpen_ne_fun hc continuous_const)⟩
  have hV' : V' ≤ S.chartCoords q V := by rintro _ ⟨z, -, rfl⟩; exact z.2
  have hu : IsUnit (S.restrict (chartPreimage_mono (S.chartMap q) hV')
      (S.restrict (S.chartPreimage_chartCoords_le q V) b)) := by
    let T' := S.chartTriv q V' (hV'.trans (S.chartCoords_le q V))
    have h : IsUnit (T' (S.restrict (chartPreimage_mono (S.chartMap q) hV')
        (S.restrict (S.chartPreimage_chartCoords_le q V) b))) := by
      refine isUnit_of_body_ne_zero _ fun z => ?_
      rw [S.chartTriv_restrict q V' _ hV' (S.chartCoords_le q V)]
      obtain ⟨z', hz', e⟩ := z.2
      rw [show (⟨z.1, hV' z.2⟩ : S.chartCoords q V) = z' from Subtype.ext e.symm]
      exact hz'
    simpa using h.map T'.symm
  have hqU : q ∈ chartPreimage (S.chartMap q) V' :=
    ⟨⟨q, S.mem_chartDomain q⟩, ⟨_, hz, rfl⟩, rfl⟩
  refine S.algebraMapInv_chartEval_ne_zero x₀ hq hqU hu ?_
  rw [S.chartEval_restrict, S.chartEval_restrict, map_sub, map_sub, AlgHom.commutes,
    AlgHom.commutes, Algebra.algebraMap_self_apply]
  exact sub_self r

variable {S}

/-- The functions with the values of `f(a)` exist and are unique. -/
theorem existsUnique_smoothEval (a : S.functions ⊤) (f : C^∞⟮𝓘(ℝ), ℝ; 𝓘(ℝ), ℝ⟯) :
    ∃! b : S.functions ⊤, ∀ x₀ p (hp : p ∈ S.chartDomain x₀) (hpV : p ∈ (⊤ : Opens S.space)),
      S.chartEval x₀ hp hpV b = taylorHom (S.chartEval x₀ hp hpV a) f := by
  refine S.existsUnique_chartEval ⊤ _ fun p _ => ?_
  set U : Opens S.space := chartPreimage (S.chartMap p) (S.chartCoords p ⊤) with hU
  let T := S.chartTriv p _ (S.chartCoords_le p (⊤ : Opens S.space))
  let g := T (S.restrict (le_top : U ≤ ⊤) a)
  let φ : C^∞⟮𝓘(ℝ), ℝ; 𝓘(ℝ), ℝ⟯ →ₐ[ℝ] S.functions U :=
    T.symm.toAlgHom.comp
      { toFun := fun f => ⟨fun z => taylorHom (g.1 z) f, taylorHom_mem g f⟩
        map_one' := Subtype.ext (funext fun _ => map_one _)
        map_mul' := fun _ _ => Subtype.ext (funext fun _ => map_mul _ _ _)
        map_zero' := Subtype.ext (funext fun _ => map_zero _)
        map_add' := fun _ _ => Subtype.ext (funext fun _ => map_add _ _ _)
        commutes' := fun r => Subtype.ext (funext fun _ => AlgHom.commutes _ r) }
  have hφ : φ lineCoord = S.restrict le_top a := by
    show T.symm _ = _
    rw [AlgEquiv.symm_apply_eq]
    exact Subtype.ext (funext fun z => taylorEval_id _)
  refine ⟨U, le_top, φ f, S.mem_chartPreimage_chartCoords p (S.mem_chartDomain p) trivial,
    fun x₀ q hq hqU => ?_⟩
  rw [chartEval_algHom_eq S φ x₀ hq hqU f, hφ, S.chartEval_restrict]

/-- `f ↦ f(a)`, the smooth functions of a global function. -/
def smoothEval (a : S.functions ⊤) : C^∞⟮𝓘(ℝ), ℝ; 𝓘(ℝ), ℝ⟯ →ₐ[ℝ] S.functions ⊤ where
  toFun f := (existsUnique_smoothEval a f).choose
  map_one' := S.ext_chartEval fun x₀ p hp hpV => by
    rw [(existsUnique_smoothEval a 1).choose_spec.1, map_one, map_one]
  map_mul' f g := S.ext_chartEval fun x₀ p hp hpV => by
    rw [(existsUnique_smoothEval a (f * g)).choose_spec.1, map_mul, map_mul,
      (existsUnique_smoothEval a f).choose_spec.1, (existsUnique_smoothEval a g).choose_spec.1]
  map_zero' := S.ext_chartEval fun x₀ p hp hpV => by
    rw [(existsUnique_smoothEval a 0).choose_spec.1, map_zero, map_zero]
  map_add' f g := S.ext_chartEval fun x₀ p hp hpV => by
    rw [(existsUnique_smoothEval a (f + g)).choose_spec.1, map_add, map_add,
      (existsUnique_smoothEval a f).choose_spec.1, (existsUnique_smoothEval a g).choose_spec.1]
  commutes' r := S.ext_chartEval fun x₀ p hp hpV => by
    rw [(existsUnique_smoothEval a (algebraMap ℝ _ r)).choose_spec.1, AlgHom.commutes,
      AlgHom.commutes]

/-- The values of `f(a)`. -/
theorem chartEval_smoothEval (a : S.functions ⊤) (f : C^∞⟮𝓘(ℝ), ℝ; 𝓘(ℝ), ℝ⟯) (x₀ : S.space)
    {p : S.space} (hp : p ∈ S.chartDomain x₀) :
    S.chartEval x₀ hp (Opens.mem_top p) (smoothEval a f) =
      taylorHom (S.chartEval x₀ hp (Opens.mem_top p) a) f :=
  (existsUnique_smoothEval a f).choose_spec.1 x₀ p hp trivial

@[simp]
theorem smoothEval_lineCoord (a : S.functions ⊤) : smoothEval a lineCoord = a :=
  S.ext_chartEval fun x₀ p hp _ => by
    rw [chartEval_smoothEval]
    exact taylorEval_id _

/-- A homomorphism of the smooth functions on the line is fixed by the image of the coordinate. -/
theorem eq_smoothEval (φ : C^∞⟮𝓘(ℝ), ℝ; 𝓘(ℝ), ℝ⟯ →ₐ[ℝ] S.functions ⊤) :
    φ = smoothEval (φ lineCoord) :=
  AlgHom.ext fun f => S.ext_chartEval fun x₀ p hp _ => by
    rw [chartEval_algHom_eq S φ x₀ hp trivial f, chartEval_smoothEval]

/-- Smooth functions of even functions are natural. -/
theorem onGlobal_smoothEval {T : Supermanifold.{u}} (h : Hom T S) (a : S.functions ⊤)
    (f : C^∞⟮𝓘(ℝ), ℝ; 𝓘(ℝ), ℝ⟯) : h.onGlobal (smoothEval a f) = smoothEval (h.onGlobal a) f := by
  have := eq_smoothEval (h.onGlobal.toAlgHom.comp (smoothEval a))
  rw [AlgHom.comp_apply, smoothEval_lineCoord] at this
  exact DFunLike.congr_fun this f

/-- Smooth functions of even functions are even. -/
theorem parity_smoothEval (a : S.functions ⊤) (ha : (S.functions ⊤).parity a = a)
    (f : C^∞⟮𝓘(ℝ), ℝ; 𝓘(ℝ), ℝ⟯) : (S.functions ⊤).parity (smoothEval a f) = smoothEval a f := by
  have := eq_smoothEval ((S.functions ⊤).parity.toAlgHom.comp (smoothEval a))
  rw [AlgHom.comp_apply, smoothEval_lineCoord] at this
  exact (DFunLike.congr_fun this f).trans (by rw [show (S.functions ⊤).parity.toAlgHom a = a from ha])

end Supermanifold

end
