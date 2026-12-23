/-
Products of Dolbeault classes on a complex torus of dimension two.
-/
import Canon.Lemmas.Manifold.Dolbeault.Ring
import Canon.Lemmas.FurtherTheorems.HyperkahlerWeights.TorusForms

/-!
# Products of Dolbeault classes on a complex torus

On the complex torus `ℂ² / ℤ[i]²` the constant forms of type `(0, q)` have classes, and the product
of the classes of two of them is the class of their wedge product.  A constant form of type `(0, 2)`
is exact only if it is zero, so the product of the classes of `dz̄₁` and `dz̄₂` is not zero.

* `Supplements.TorusProduct.exists_isWedgeProduct_ne_zero`: this product.
* `Supplements.TorusProduct.isWedgeProduct_self`: on every complex manifold a class of odd degree
  has square zero.
-/

open scoped Manifold ContDiff ComplexConjugate
open Complex (I)
open Manifold RozanskyWitten FurtherTheorems.HyperkahlerWeights.SemiFlat
open DolbeaultCohomology (IsClassOf IsWedgeProduct)
open Filter Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace Supplements.TorusProduct

/-- A class of odd degree has square zero. -/
theorem isWedgeProduct_self {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {X : Type*}
    [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) ω X] {p r : ℕ} (hp : Odd p)
    (h : p + p = r) (a : DolbeaultCohomology E X p) :
    IsWedgeProduct a a (0 : DolbeaultCohomology E X r) := by
  obtain ⟨c, hc⟩ := DolbeaultCohomology.exists_isWedgeProduct a a h
  have h1 := hc.unique hc.symm
  rw [(hp.mul hp).neg_one_pow, neg_one_smul, eq_neg_iff_add_eq_zero, ← two_smul ℂ] at h1
  rwa [(smul_eq_zero.1 h1).resolve_left two_ne_zero] at hc

variable {q : ℕ}

/-- A constant form on the torus. -/
def constForm (a : Coord 2 [⋀^Fin q]→L[ℝ] ℂ) :
    (x : TwoTorus) → TangentSpace 𝓘(ℝ, Coord 2) x [⋀^Fin q]→L[ℝ] ℂ := fun _ => a

/-- A constant form reads in every chart as the same constant. -/
theorem formInChartB_constForm (a : Coord 2 [⋀^Fin q]→L[ℝ] ℂ) (x : TwoTorus) {z : Coord 2}
    (hz : z ∈ (extChartAt 𝓘(ℝ, Coord 2) x).target) :
    formInChartB 𝓘(ℝ, Coord 2) x (constForm a) z = a := by
  have hz' : (chartAt (Coord 2) x).symm z ∈ (chartAt (Coord 2) x).source :=
    (chartAt (Coord 2) x).map_target (by simpa using hz)
  refine ContinuousAlternatingMap.ext fun v => ?_
  show a (fun i => tangentCoordChange 𝓘(ℝ, Coord 2) x
    ((chartAt (Coord 2) x).symm z) ((chartAt (Coord 2) x).symm z) (v i)) = a v
  rw [hasTranslationAtlas_torus.tangentCoordChange_eq hz' (mem_chart_source _ _)]
  rfl

/-- A constant form is smooth. -/
theorem isSmoothForm_constForm (a : Coord 2 [⋀^Fin q]→L[ℝ] ℂ) :
    IsSmoothForm 𝓘(ℝ, Coord 2) (constForm a) := fun x =>
  (contDiffOn_const (c := a)).congr fun _ hz => formInChartB_constForm a x hz

/-- A constant form is closed. -/
theorem extDeriv_constForm (a : Coord 2 [⋀^Fin q]→L[ℝ] ℂ) :
    extDeriv 𝓘(ℝ, Coord 2) (constForm a) = 0 := by
  funext x
  have h : formInChartB 𝓘(ℝ, Coord 2) x (constForm a) =ᶠ[𝓝 (extChartAt 𝓘(ℝ, Coord 2) x x)]
      fun _ => a := Filter.eventually_of_mem
    ((isOpen_extChartAt_target (I := 𝓘(ℝ, Coord 2)) x).mem_nhds (mem_extChartAt_target x))
    fun _ hz => formInChartB_constForm a x hz
  change extDerivWithin (formInChartB 𝓘(ℝ, Coord 2) x (constForm a)) (Set.range 𝓘(ℝ, Coord 2))
    (extChartAt 𝓘(ℝ, Coord 2) x x) = 0
  rw [ModelWithCorners.range_eq_univ, extDerivWithin_univ, h.extDeriv_eq]
  ext v
  simp [_root_.extDeriv, ContinuousAlternatingMap.alternatizeUncurryFin_apply]

/-- A constant form has `∂̄` zero. -/
theorem dolbeault_constForm (a : Coord 2 [⋀^Fin q]→L[ℝ] ℂ) : dolbeault (constForm a) = 0 := by
  have h : rotateForm (-I) (constForm a) =
      constForm (a.compContinuousLinearMap ((-I • ContinuousLinearMap.id ℂ _).restrictScalars ℝ)) :=
    rfl
  funext x
  refine ContinuousAlternatingMap.ext (M := Coord 2) fun v => ?_
  change (2 : ℂ)⁻¹ * (extDeriv 𝓘(ℝ, Coord 2) (constForm a) x v +
    I * extDeriv 𝓘(ℝ, Coord 2) (rotateForm (-I) (constForm a)) x (fun l => I • v l)) = 0
  rw [h, extDeriv_constForm, extDeriv_constForm]
  exact (congrArg _ ((zero_add _).trans (mul_zero I))).trans (mul_zero _)

/-- A constant form of type `(0, q)` has a class. -/
theorem exists_isClassOf_constForm {a : Coord 2 [⋀^Fin q]→L[ℝ] ℂ} (ha : IsAntilinearForm a) :
    ∃ c : DolbeaultCohomology (Coord 2) TwoTorus q, IsClassOf (constForm a) c :=
  DolbeaultCohomology.exists_class ⟨isSmoothForm_constForm a, fun _ => ha⟩ (dolbeault_constForm a)

/-- A constant form of type `(0, 2)` with class zero is zero. -/
theorem eq_zero_of_isClassOf_zero {a : Coord 2 [⋀^Fin 2]→L[ℝ] ℂ}
    (h : IsClassOf (constForm a) (0 : DolbeaultCohomology (Coord 2) TwoTorus 2)) : a = 0 := by
  obtain ⟨_, _, hmk⟩ := h
  obtain ⟨ψ, hψ⟩ := (Submodule.Quotient.mk_eq_zero _).1 hmk
  exact FurtherTheorems.HyperkahlerWeights.TorusForms.eq_zero_of_dolbeault_eq ψ.2 hψ

/-- The class of a constant form is unique to the form, in type `(0, 2)`: forms with one class are
equal. -/
theorem eq_of_isClassOf {a b : Coord 2 [⋀^Fin 2]→L[ℝ] ℂ}
    {c : DolbeaultCohomology (Coord 2) TwoTorus 2} (ha : IsClassOf (constForm a) c)
    (hb : IsClassOf (constForm b) c) : a = b := by
  have h := ha.add (hb.smul (-1))
  rw [neg_one_smul ℂ c, add_neg_cancel] at h
  have h0 := eq_zero_of_isClassOf_zero (a := a + (-1 : ℂ) • b) h
  rwa [neg_one_smul, ← sub_eq_add_neg, sub_eq_zero] at h0

/-- The form `dz̄ᵢ` at a point. -/
def dzbar (i : Fin 2) : Coord 2 [⋀^Fin 1]→L[ℝ] ℂ :=
  ContinuousAlternatingMap.ofSubsingleton ℝ (Coord 2) ℂ (0 : Fin 1) (conjCoord i)

/-- The form `dz̄ᵢ` is of type `(0, 1)`. -/
theorem isAntilinearForm_dzbar (i : Fin 2) : IsAntilinearForm (dzbar i) := fun v j => by
  obtain rfl : j = 0 := Fin.fin_one_eq_zero j
  change conj (Function.update v 0 (I • v 0) 0 i) = -(I * conj (v 0 i))
  simp

/-- The value of `dz̄₁ ∧ dz̄₂`. -/
theorem wedgeAt_dzbar (u v : Coord 2) :
    wedgeAt (dzbar 0) (dzbar 1) ![u, v] = conj (u 0) * conj (v 1) - conj (v 0) * conj (u 1) := by
  have hu : (Finset.univ : Finset (Equiv.Perm (Fin (1 + 1)))) = {1, Equiv.swap 0 1} := by decide
  simp only [wedgeAt_apply]
  rw [hu, Finset.sum_pair (by decide)]
  simp [dzbar, conjCoord, sub_eq_add_neg]

/-- The classes of `dz̄₁` and `dz̄₂` on the complex torus of dimension two have a product that is
not zero: it is the class of `dz̄₁ ∧ dz̄₂`.  The product in the other order is its negative. -/
theorem exists_isWedgeProduct_ne_zero :
    ∃ (a b : DolbeaultCohomology (Coord 2) TwoTorus 1)
      (c : DolbeaultCohomology (Coord 2) TwoTorus 2),
      IsClassOf (constForm (dzbar 0)) a ∧ IsClassOf (constForm (dzbar 1)) b ∧
        IsClassOf (constForm (wedgeAt (dzbar 0) (dzbar 1))) c ∧ IsWedgeProduct a b c ∧
          IsWedgeProduct b a (-c) ∧ c ≠ 0 := by
  obtain ⟨a, ha⟩ := exists_isClassOf_constForm (isAntilinearForm_dzbar 0)
  obtain ⟨b, hb⟩ := exists_isClassOf_constForm (isAntilinearForm_dzbar 1)
  obtain ⟨c, hc⟩ := exists_isClassOf_constForm
    ((isAntilinearForm_dzbar 0).wedgeAt (isAntilinearForm_dzbar 1))
  have h : IsWedgeProduct a b c := DolbeaultCohomology.isWedgeProduct_of_isClassOf ha hb rfl hc
  refine ⟨a, b, c, ha, hb, hc, h, by simpa using h.symm, fun h0 => ?_⟩
  have h1 := DFunLike.congr_fun (eq_zero_of_isClassOf_zero (h0 ▸ hc))
    ![EuclideanSpace.single 0 1, EuclideanSpace.single 1 1]
  refine one_ne_zero (α := ℂ) (Eq.trans ?_ h1)
  refine Eq.trans ?_ (wedgeAt_dzbar _ _).symm
  simp

end Supplements.TorusProduct
