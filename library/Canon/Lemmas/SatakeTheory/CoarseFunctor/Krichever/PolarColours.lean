import Canon.Lemmas.SatakeTheory.CoarseFunctor.Krichever.PolarCharts
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Krichever.UnitCoordinates
import Mathlib.CategoryTheory.Monoidal.Braided.Basic

/-!
# Colours with poles at a point

In a closed monoidal category the functors of sections with poles at a point are the internal
homomorphisms from certain objects, the colours, and the coefficients of the sections are maps from
the unit to them.  This file deduces the properties of these functors from those of the colours.
The chart condition for one bound for the poles implies it for all larger ones.

## Main definitions

* `SatakeTheory.CoarseFunctor.PolarColours`: colours with their coefficients.
* `SatakeTheory.CoarseFunctor.PolarColours.functors`: the functors of sections.
* `SatakeTheory.CoarseFunctor.PolarColours.HasSteps`: raising the bound for the poles.

## Main results

* `SatakeTheory.CoarseFunctor.PolarColours.isChartAt_functors`: charts from coordinates.
* `SatakeTheory.CoarseFunctor.PolarColours.hasCoordinates_chartCoef`: coordinates for all bounds.
-/

universe w v u

open CategoryTheory Limits MonoidalCategory Pretriangulated
open scoped TensorProduct

noncomputable section

namespace SatakeTheory.CoarseFunctor

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] {D : Type v} [Category.{w} D]
  [MonoidalCategory D] [Preadditive D] [Linear k D]

variable (k H D) in
/-- **Colours with poles at a point** in a linear monoidal category: for a representation `V` and a
bound `n` for the poles an object whose maps from the unit are the coefficients at the point of
sections of the bundle of `V`. -/
structure PolarColours where
  /-- The colour of the sections with poles of order at most `n`. -/
  obj (V : FDComod.{u, u} k H) (n : ℕ) : D
  /-- The coefficient of degree `i`, paired with a covector. -/
  coef (V : FDComod.{u, u} k H) (n : ℕ) (i : ℤ) : Module.Dual k V →ₗ[k] (𝟙_ D ⟶ obj V n)
  coef_eq_zero (V : FDComod.{u, u} k H) (n : ℕ) {i : ℤ} (hi : i < -n) : coef V n i = 0
  exists_incl (V : FDComod.{u, u} k H) {n m : ℕ} (h : n ≤ m) :
    ∃ s : obj V m ⟶ obj V n, ∀ i ξ, coef V m i ξ ≫ s = coef V n i ξ
  exists_map {V W : FDComod.{u, u} k H} (f : V ⟶ W) (n : ℕ) :
    ∃ s : obj W n ⟶ obj V n, ∀ i η,
      coef W n i η ≫ s = coef V n i (η ∘ₗ FDComod.Hom.toLinearMap f)
  exists_mul (V W : FDComod.{u, u} k H) (n m : ℕ) :
    ∃ s : obj (V ⊗ W) (n + m) ⟶ obj V n ⊗ obj W m, ∀ l ξ η,
      coef (V ⊗ W) (n + m) l (TensorProduct.dualDistrib k V W (ξ ⊗ₜ η)) ≫ s =
      ∑ i ∈ Finset.Icc (-n : ℤ) (l + m), (λ_ _).inv ≫ (coef V n i ξ ⊗ₘ coef W m (l - i) η)

namespace PolarColours

variable (C : PolarColours k H D)

/-- **An operator on the colours** that raises the order of the poles by at most `e` and changes the
coefficients by a matrix. -/
def HasOperator (m : ℤ → ℤ → k) (e : ℕ) : Prop :=
  ∀ (V : FDComod.{u, u} k H) (n : ℕ), ∃ s : C.obj V (n + e) ⟶ C.obj V n, ∀ i ξ,
    C.coef V (n + e) i ξ ≫ s = ∑ j ∈ Finset.Icc (-n : ℤ) (i + e), m i j • C.coef V n j ξ

section Functors

variable [MonoidalPreadditive D] [MonoidalClosed D] [BraidedCategory D]

/-- Products of internal homomorphisms. -/
theorem exists_functor_mul (V W : FDComod.{u, u} k H) (n m : ℕ) :
    ∃ s : ihom (C.obj W m) ⋙ ihom (C.obj V n) ⟶ ihom (C.obj (V ⊗ W) (n + m)), ∀ l ξ η N,
      s.app N ≫ (evalAt (C.coef (V ⊗ W) (n + m) l
        (TensorProduct.dualDistrib k V W (ξ ⊗ₜ η)))).app N =
      ∑ i ∈ Finset.Icc (-n : ℤ) (l + m),
        (evalAt (C.coef V n i ξ)).app ((ihom (C.obj W m)).obj N) ≫
          (evalAt (C.coef W m (l - i) η)).app N := by
  obtain ⟨s, hs⟩ := C.exists_mul V W n m
  refine ⟨preTensor (s ≫ (β_ _ _).hom), fun l ξ η N => ?_⟩
  refine (preTensor_app_comp_evalAt _ _ _).trans ?_
  rw [← Category.assoc, hs, Preadditive.sum_comp, sum_coordAt]
  refine Finset.sum_congr rfl fun i _ => Eq.trans ?_ (evalAt_comp_evalAt _ _ N).symm
  rw [Category.assoc, BraidedCategory.braiding_naturality, braiding_tensorUnit_left,
    Category.assoc, Iso.inv_hom_id_assoc, ← unitors_inv_equal]

variable [MonoidalLinear k D]

/-- **The functors of sections** of colours with poles at a point are the internal homomorphisms. -/
def functors : PolarFunctors k H D where
  obj V n := ihom (C.obj V n)
  coef V n i := evalHom (C.obj V n) k ∘ₗ C.coef V n i
  coef_eq_zero V n i hi := by rw [C.coef_eq_zero V n hi, LinearMap.comp_zero]
  exists_incl V n m h := by
    obtain ⟨s, hs⟩ := C.exists_incl V h
    exact ⟨MonoidalClosed.pre s, fun i ξ => (pre_comp_evalAt s _).trans (congrArg evalAt (hs i ξ))⟩
  exists_map f n := by
    obtain ⟨s, hs⟩ := C.exists_map f n
    exact ⟨MonoidalClosed.pre s, fun i ξ => (pre_comp_evalAt s _).trans (congrArg evalAt (hs i ξ))⟩
  exists_mul := C.exists_functor_mul

variable {C} in
/-- Operators on the colours are operators on the sections. -/
theorem HasOperator.functors {m : ℤ → ℤ → k} {e : ℕ} (h : C.HasOperator m e) :
    C.functors.HasOperator m e := fun V n => by
  obtain ⟨s, hs⟩ := h V n
  refine ⟨MonoidalClosed.pre s, fun i ξ => ?_⟩
  refine (pre_comp_evalAt s _).trans ((congrArg (evalHom (C.obj V n) k) (hs i ξ)).trans ?_)
  rw [map_sum]
  exact Finset.sum_congr rfl fun j _ => map_smul _ _ _

end Functors

section Charts

variable {d : ℕ} {V : FDComod.{u, u} k H} (b : Module.Basis (Fin d) k V) (J : Fin d → Set ℤ)

/-- The coefficients with exponents outside `J`. -/
def chartCoef (n : ℕ) (p : {p : Fin d × ℤ // -n ≤ p.2 ∧ p.2 ∉ J p.1}) : 𝟙_ D ⟶ C.obj V n :=
  C.coef V n p.1.2 (b.coord p.1.1)

variable {C b J} {S : ObjectProperty D}

/-- The chart condition from coordinates. -/
theorem isChartAt_functors [MonoidalPreadditive D] [MonoidalClosed D] [BraidedCategory D]
    [MonoidalLinear k D] {n : ℕ} (h : HasCoordinates S (C.chartCoef b J n)) {N : D} (hN : S N) :
    C.functors.IsChartAt b J n N := fun Y => h.bijective_comp_evalAt hN Y

variable [HasZeroObject D] [HasShift D ℤ] [∀ n : ℤ, (shiftFunctor D n).Additive]
  [Pretriangulated D] [HasFiniteBiproducts D]

variable (C b) in
/-- **Raising the bound for the poles** by one adds the leading coefficients. -/
def HasSteps : Prop := ∀ n : ℕ, ∃ (q : C.obj V (n + 1) ⟶ C.obj V n) (δ : _),
  (∀ i ξ, C.coef V (n + 1) i ξ ≫ q = C.coef V n i ξ) ∧
    Triangle.mk (biproduct.desc fun i => C.coef V (n + 1) (-(n + 1 : ℕ)) (b.coord i)) q δ ∈
      distTriang D

variable [∀ M : D, (tensorRight M).CommShift ℤ] [∀ M : D, (tensorRight M).IsTriangulated]

/-- **Coordinates for one bound** for the poles are coordinates for all larger ones. -/
theorem hasCoordinates_chartCoef [MonoidalPreadditive D] [S.IsStableUnderShift ℤ] {M : ℕ}
    (hb : C.HasSteps b) (hJ : ∀ i, ∀ m ∈ J i, -(M : ℤ) ≤ m)
    (h : HasCoordinates S (C.chartCoef b J M)) {n : ℕ} (hn : M ≤ n) :
    HasCoordinates S (C.chartCoef b J n) := by
  induction n, hn using Nat.le_induction with
  | base => exact h
  | succ n hn ih =>
    obtain ⟨q, δ, hq, hT⟩ := hb n
    have h₀ (i) : (i, -((n + 1 : ℕ) : ℤ)).2 ∉ J (i, -((n + 1 : ℕ) : ℤ)).1 := fun h => by
      have := hJ _ _ h
      dsimp only at this
      omega
    let e : Fin d ⊕ {p : Fin d × ℤ // -n ≤ p.2 ∧ p.2 ∉ J p.1} →
        {p : Fin d × ℤ // -((n + 1 : ℕ) : ℤ) ≤ p.2 ∧ p.2 ∉ J p.1} :=
      Sum.elim (fun i => ⟨(i, -((n + 1 : ℕ) : ℤ)), le_rfl, h₀ i⟩)
        fun p => ⟨p.1, by have := p.2.1; omega, p.2.2⟩
    have he : Function.Bijective e := by
      refine ⟨?_, fun p => ?_⟩
      · rintro (i | p) (j | q) h
        · exact congrArg Sum.inl (congrArg (fun p => p.1.1) h)
        · have h' : -((n + 1 : ℕ) : ℤ) = q.1.2 := congrArg (fun p => p.1.2) h
          have := q.2.1
          omega
        · have h' : p.1.2 = -((n + 1 : ℕ) : ℤ) := congrArg (fun p => p.1.2) h
          have := p.2.1
          omega
        · exact congrArg Sum.inr (Subtype.ext (congrArg (fun p => p.1) h))
      · by_cases hp : p.1.2 = -((n + 1 : ℕ) : ℤ)
        · exact ⟨.inl p.1.1, Subtype.ext (Prod.ext rfl hp.symm)⟩
        · exact ⟨.inr ⟨p.1, by have := p.2.1; omega, p.2.2⟩, rfl⟩
    refine HasCoordinates.of_bijective he ?_
    have := HasCoordinates.of_distinguished hT (hasCoordinates_biproduct (S := S))
      (c := fun p : {p : Fin d × ℤ // -n ≤ p.2 ∧ p.2 ∉ J p.1} =>
        C.coef V (n + 1) p.1.2 (b.coord p.1.1))
      (by simp only [hq]; exact ih)
    convert this using 2 with p
    obtain i | p := p
    · exact (biproduct.ι_desc (f := fun _ : Fin d => 𝟙_ D)
        (fun i => C.coef V (n + 1) (-(n + 1 : ℕ)) (b.coord i)) i).symm
    · rfl

end Charts

end PolarColours

omit [MonoidalCategory D] in
/-- The chart condition on a full subcategory. -/
theorem PolarFunctors.IsChartAt.restrict {P : PolarFunctors k H D} {S : ObjectProperty D}
    (hS : ∀ V n N, S N → S ((P.obj V n).obj N)) {d : ℕ} {V : FDComod.{u, u} k H}
    {b : Module.Basis (Fin d) k V} {J : Fin d → Set ℤ} {n : ℕ} {N : S.FullSubcategory}
    (h : P.IsChartAt b J n N.obj) : (P.restrict S hS).IsChartAt b J n N := fun Y => by
  refine ⟨fun f g hfg => ObjectProperty.hom_ext _ ((h Y.obj).1 (funext fun p => ?_)), fun a => ?_⟩
  · exact congrArg (·.hom) (congrFun hfg p)
  · obtain ⟨f, hf⟩ := (h Y.obj).2 fun p => (a p).hom
    exact ⟨ObjectProperty.homMk f, funext fun p => ObjectProperty.hom_ext _ (congrFun hf p)⟩

end SatakeTheory.CoarseFunctor

end
