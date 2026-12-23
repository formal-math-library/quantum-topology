/-
The mixed Hodge–Riemann property of a configuration from spaces of its split bundles.
-/
import Canon.Lemmas.QuantumGroup.Positivity.Hodge.Classes
import Canon.Lemmas.QuantumGroup.Positivity.Hodge.Stokes
import Canon.Lemmas.QuantumGroup.Positivity.Hodge.Volume
import Canon.Lemmas.QuantumGroup.Positivity.Configuration.Presentation.Degree
import Canon.Lemmas.QuantumGroup.Positivity.Induction.BundleFunctional

/-!
# Spaces of split bundles

A space of the split bundle with roots `l` over a configuration of dimension `n` is a chart atlas
of dimension `n + j` with invariant closed two-forms for the generators and for `ζ`, in which the
radical and `∏ (ζ - l r)` go to exact forms and `ζ` and `r ζ + u`, `r > 0`, are positive.  Its
integral is the functional that the mixed property needs: the sign of middle integrals of Kähler
forms turns such spaces into the mixed Hodge–Riemann property.

* `HodgeRiemann.ChartAtlas.J_bundleMap`: polynomials in invariant forms are invariant.
* `HodgeRiemann.Configuration.IsValidWith.isMixedHR_of_spaces`: the mixed property from spaces.
-/

open Polynomial

noncomputable section

namespace HodgeRiemann

namespace ChartAtlas

variable {ι : Type} [Fintype ι] {d : ℕ} {X : ChartAtlas ι d} {G : Type*}
  {w : G → ι → (Fin d → ℂ) → Form d} (hw : ∀ g, w g ∈ X.closedTwoForms)
  {z : ι → (Fin d → ℂ) → Form d} (hz : z ∈ X.closedTwoForms)

/-- The map of the polynomials in `ζ` over a polynomial ring given by closed two-forms. -/
def bundleMap : (MvPolynomial G ℝ)[X] →ₐ[ℝ] X.classForms :=
  Polynomial.aevalTower (classMap w hw) ⟨z, mem_classForms hz⟩

theorem bundleMap_C (a : MvPolynomial G ℝ) :
    bundleMap hw hz (C a) = classMap w hw a :=
  Polynomial.aevalTower_C _ _ a

theorem bundleMap_X : (bundleMap hw hz Polynomial.X : ι → (Fin d → ℂ) → Form d) = z :=
  congrArg Subtype.val (Polynomial.aevalTower_X _ _)

/-- A monomial of degree `m` in `ζ` over a homogeneous polynomial has twice the total degree. -/
theorem bundleMap_C_mul_X_pow_mem_gr {n : ℕ} {a : MvPolynomial G ℝ} (ha : a.IsHomogeneous n)
    (m : ℕ) :
    (bundleMap hw hz (C a * Polynomial.X ^ m) : ι → (Fin d → ℂ) → Form d) ∈
      gr (2 * (n + m)) := by
  rw [map_mul, map_pow, bundleMap_C, Subalgebra.coe_mul, Subalgebra.coe_pow, bundleMap_X,
    mul_add]
  exact mul_mem_gr (classMap_mem_gr ha) (pow_mem_gr hz.mem_gr m)

/-- Polynomials in invariant forms are invariant. -/
theorem J_bundleMap (hwJ : ∀ g σ x, Form.J d (w g σ x) = w g σ x)
    (hzJ : ∀ σ x, Form.J d (z σ x) = z σ x) (f : (MvPolynomial G ℝ)[X]) (σ : ι)
    (x : Fin d → ℂ) :
    Form.J d ((bundleMap hw hz f : ι → (Fin d → ℂ) → Form d) σ x) =
      (bundleMap hw hz f : ι → (Fin d → ℂ) → Form d) σ x := by
  induction f using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, Subalgebra.coe_add, Pi.add_apply, Pi.add_apply, map_add, hp, hq]
  | monomial m a =>
    rw [← C_mul_X_pow_eq_monomial, map_mul, map_pow, bundleMap_C, Subalgebra.coe_mul,
      Subalgebra.coe_pow, bundleMap_X, Pi.mul_apply, Pi.mul_apply, Pi.pow_apply, Pi.pow_apply,
      map_mul, map_pow, hzJ]
    congr 1
    induction a using MvPolynomial.induction_on with
    | C r =>
      rw [← MvPolynomial.algebraMap_eq, AlgHom.commutes]
      exact AlgHom.commutes _ r
    | add p q hp hq =>
      rw [map_add, Subalgebra.coe_add, Pi.add_apply, Pi.add_apply, map_add, hp, hq]
    | mul_X p g hp =>
      rw [map_mul, Subalgebra.coe_mul, classMap_X, Pi.mul_apply, Pi.mul_apply, map_mul, hp, hwJ]

end ChartAtlas

namespace Configuration

variable {X V : Type} [Fintype X] [DecidableEq X] [DecidableEq V] {c : Configuration X V} {k : ℕ}
  {arr : Fin k → c.Arrow}

/-- The mixed Hodge–Riemann property from spaces of the split bundles of natural tuples, given
the sign of middle integrals of Kähler forms. -/
theorem IsValidWith.isMixedHR_of_spaces (h : c.IsValidWith arr) [IsEmpty (Fin c.numGroups)]
    [Nonempty c.FlagPoint]
    (hsign : ∀ (ι : Type) [Fintype ι] (d m : ℕ) (Y : ChartAtlas ι d)
      (z a : ι → (Fin d → ℂ) → Form d), Y.IsKahler z → d = 2 * m → Y.IsGlobal a →
      a ∈ ChartAtlas.gr (2 * m) → ChartAtlas.extD a = 0 →
      (∀ σ x, Form.J d (a σ x) = a σ x) →
      (∃ β, Y.IsGlobal β ∧ ChartAtlas.extD β = z * a) → 0 ≤ (-1) ^ m * Y.integral (a * a))
    (hspace : ∀ i j : ℕ, 2 * i + j = h.lefschetz.dim →
      ∀ t : Fin (j + 1) → c.Gen → ℕ, (∀ r x, 0 < t r x) →
      ∃ (ι : Type) (_ : Fintype ι) (_ : Nonempty ι) (Y : ChartAtlas ι (h.lefschetz.dim + j))
        (w : c.Gen → ι → (Fin (h.lefschetz.dim + j) → ℂ) → Form (h.lefschetz.dim + j))
        (hw : ∀ g, w g ∈ Y.closedTwoForms)
        (z : ι → (Fin (h.lefschetz.dim + j) → ℂ) → Form (h.lefschetz.dim + j))
        (hz : z ∈ Y.closedTwoForms),
        (∀ g σ x, Form.J _ (w g σ x) = w g σ x) ∧ Y.IsKahler z ∧
        (∀ r : ℝ, 0 < r → ∀ s : c.Gen → ℕ, (∀ x, 0 < s x) →
          Y.IsKahler (r • z + (ChartAtlas.classMap w hw (c.natClass arr s) : ι → _ → Form _))) ∧
        (∀ f ∈ c.radical arr, ChartAtlas.classMap w hw f ∈ Y.exactIdeal) ∧
        ChartAtlas.bundleMap hw hz (∏ r, (Polynomial.X - C (c.natClass arr (t r)))) ∈
          Y.exactIdeal) :
    IsMixedHR h.lefschetz (c.ampleCone arr) 1 h.lefschetz.dim := by
  obtain ⟨s, hs, hsdeg⟩ := h.exists_degree_pow_pos
  refine h.isMixedHR_of_bundleFunctional (u := c.natClass arr s) ?_ hsdeg fun i j hij t ht => ?_
  · exact MvPolynomial.IsHomogeneous.sum _ _ 1 fun x _ =>
      Submodule.smul_mem (MvPolynomial.homogeneousSubmodule c.Gen ℝ 1) _ (coneGen_isHomogeneous x)
  obtain ⟨ι, _, _, Y, w, hw, z, hz, hwJ, hzK, hrzK, hrad, hP⟩ := hspace i j hij t ht
  refine ⟨Y.exactIdeal.comap (ChartAtlas.bundleMap hw hz),
    Y.classIntegral.comp (ChartAtlas.bundleMap hw hz).toLinearMap, fun f hf => ?_, fun f hf => ?_,
    hP, fun m n a ha hne => ?_, fun r hr => ?_, fun y hy hyc hXy => ?_⟩
  · obtain ⟨β, hβ, hβf⟩ := ChartAtlas.mem_exactIdeal.1 hf
    rw [LinearMap.comp_apply, ChartAtlas.classIntegral_apply, AlgHom.toLinearMap_apply, ← hβf]
    exact Y.integral_extD hβ
  · rw [Ideal.mem_comap, ChartAtlas.bundleMap_C]
    exact hrad f hf
  · exact ChartAtlas.classIntegral_eq_zero (by omega)
      (ChartAtlas.bundleMap_C_mul_X_pow_mem_gr hw hz ha m)
  · have hmap : (ChartAtlas.bundleMap hw hz (r • Polynomial.X + C (c.natClass arr s)) :
        ι → _ → Form _) =
        r • z + (ChartAtlas.classMap w hw (c.natClass arr s) : ι → _ → Form _) := by
      rw [map_add, map_smul, ChartAtlas.bundleMap_C, Subalgebra.coe_add, Subalgebra.coe_smul,
        ChartAtlas.bundleMap_X]
    rw [LinearMap.comp_apply, ChartAtlas.classIntegral_apply, AlgHom.toLinearMap_apply, map_pow,
      Subalgebra.coe_pow, hmap]
    exact (hrzK r hr s hs).integral_pow_pos
  · rw [LinearMap.comp_apply, ChartAtlas.classIntegral_apply, AlgHom.toLinearMap_apply, map_mul,
      Subalgebra.coe_mul]
    have hgr : (ChartAtlas.bundleMap hw hz y).1 ∈
        ChartAtlas.gr (2 * (i + j)) := by
      rw [y.as_sum_range' (j + 1) (by omega), map_sum, AddSubmonoidClass.coe_finsetSum]
      refine Submodule.sum_mem _ fun m hm => ?_
      have hm' : m ≤ j := Nat.le_of_lt_succ (Finset.mem_range.1 hm)
      rw [← C_mul_X_pow_eq_monomial]
      have := ChartAtlas.bundleMap_C_mul_X_pow_mem_gr hw hz (hyc m hm') m
      rwa [show i + j - m + m = i + j by omega] at this
    refine hsign ι _ (i + j) Y z _ hzK (by omega)
      (ChartAtlas.classForms_le_globalForms (Subtype.prop _)) hgr
      (ChartAtlas.extD_eq_zero_of_mem_classForms (Subtype.prop _))
      (ChartAtlas.J_bundleMap hw hz hwJ hzK.invariant y) ?_
    rw [Ideal.mem_comap, map_mul] at hXy
    obtain ⟨β, hβ, hβy⟩ := ChartAtlas.mem_exactIdeal.1 hXy
    exact ⟨β, hβ, by rw [hβy, Subalgebra.coe_mul, ChartAtlas.bundleMap_X]⟩

end Configuration

end HodgeRiemann
