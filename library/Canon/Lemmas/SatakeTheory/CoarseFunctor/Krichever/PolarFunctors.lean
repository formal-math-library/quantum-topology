import Canon.Lemmas.Comodule.Dual
import Mathlib.CategoryTheory.Center.Linear
import Mathlib.CategoryTheory.Linear.FunctorCategory
import Mathlib.RingTheory.LaurentSeries

/-!
# Functors of sections with poles at a point

The sections of the bundles of a torsor on a curve with poles at one point act on a linear category
as endofunctors, and the coefficients of their expansions at the point as natural maps to the
identity.  The expansions of natural sections have coefficients in the centre of the category.  They
are kept by morphisms of representations, by products and by operators on the sections.

## Main definitions

* `SatakeTheory.CoarseFunctor.PolarFunctors`: functors of sections with their coefficients.
* `SatakeTheory.CoarseFunctor.PolarFunctors.sections`: the expansions of natural sections.

## Main results

* `SatakeTheory.CoarseFunctor.PolarFunctors.IsExpansion.exists_mul`: products of expansions.
* `SatakeTheory.CoarseFunctor.PolarFunctors.HasOperator.lTensor_mem_sections`: operators.
-/

attribute [local instance 2000] HahnSeries.instAlgebra

universe w v u

open CategoryTheory LaurentSeries MonoidalCategory
open scoped TensorProduct IsMulCommutative

noncomputable section

namespace SatakeTheory.CoarseFunctor

/-- The coefficients of a product of Laurent series with bounded poles. -/
theorem coeff_mul_of_bounds {R : Type*} [CommRing R] {x y : R⸨X⸩} {a b l : ℤ}
    (hx : ∀ i < a, x.coeff i = 0) (hy : ∀ i < b, y.coeff i = 0) :
    (x * y).coeff l = ∑ i ∈ Finset.Icc a (l - b), x.coeff i * y.coeff (l - i) := by
  classical
  rw [HahnSeries.coeff_mul]
  refine Finset.sum_bij_ne_zero (fun p _ _ => p.1) (fun p hp h => ?_) (fun p hp _ q hq _ h => ?_)
    (fun i hi h => ⟨(i, l - i), ?_, h, rfl⟩) fun p hp _ => ?_
  · have h₁ := (Finset.mem_antidiagonal.1 hp).2.2
    have h₂ : a ≤ p.1 := not_lt.1 fun h' => h (by rw [hx _ h', zero_mul])
    have h₃ : b ≤ p.2 := not_lt.1 fun h' => h (by rw [hy _ h', mul_zero])
    exact Finset.mem_Icc.2 ⟨h₂, by omega⟩
  · have h₁ := (Finset.mem_antidiagonal.1 hp).2.2
    have h₂ := (Finset.mem_antidiagonal.1 hq).2.2
    exact Prod.ext h (by omega)
  · exact Finset.mem_antidiagonal.2 ⟨left_ne_zero_of_mul h, right_ne_zero_of_mul h, by omega⟩
  · rw [← (Finset.mem_antidiagonal.1 hp).2.2, add_sub_cancel_left]

section Pairing

variable {k V W K : Type*} [Field k] [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
  [CommRing K] [Algebra k K]

variable (K) in
/-- The pairing of a vector with coefficients in an algebra and a covector. -/
def pairing (ξ : Module.Dual k V) : V ⊗[k] K →ₗ[k] K :=
  (TensorProduct.lid k K).toLinearMap ∘ₗ ξ.rTensor K

/-- The pairing of a pure tensor. -/
theorem pairing_tmul (ξ : Module.Dual k V) (v : V) (a : K) : pairing K ξ (v ⊗ₜ a) = ξ v • a := rfl

/-- The pairing is additive in the covector. -/
theorem pairing_add (ξ ξ' : Module.Dual k V) (x : V ⊗[k] K) :
    pairing K (ξ + ξ') x = pairing K ξ x + pairing K ξ' x := by
  simp [pairing, LinearMap.rTensor_add]

/-- The pairing after a linear map of the vectors. -/
theorem pairing_rTensor (f : V →ₗ[k] W) (η : Module.Dual k W) (x : V ⊗[k] K) :
    pairing K η (f.rTensor K x) = pairing K (η ∘ₗ f) x := by
  rw [pairing, LinearMap.comp_apply, ← LinearMap.comp_apply (η.rTensor K), ← LinearMap.rTensor_comp]
  rfl

/-- The pairing after a linear map of the coefficients. -/
theorem pairing_lTensor (f : K →ₗ[k] K) (ξ : Module.Dual k V) (x : V ⊗[k] K) :
    pairing K ξ (f.lTensor V x) = f (pairing K ξ x) := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul v a => rw [LinearMap.lTensor_tmul, pairing_tmul, pairing_tmul, map_smul]

/-- The pairing of a product. -/
theorem pairing_mulTensor (ξ : Module.Dual k V) (η : Module.Dual k W) (x : V ⊗[k] K)
    (y : W ⊗[k] K) :
    pairing K (TensorProduct.dualDistrib k V W (ξ ⊗ₜ η)) (FDComod.mulTensor k V W K (x ⊗ₜ y)) =
      pairing K ξ x * pairing K η y := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x x' hx hx' => simp only [TensorProduct.add_tmul, map_add, hx, hx', add_mul]
  | tmul v a =>
    induction y using TensorProduct.induction_on with
    | zero => simp
    | add y y' hy hy' => simp only [TensorProduct.tmul_add, map_add, hy, hy', mul_add]
    | tmul w b => simp [pairing_tmul, mul_comm (ξ v), mul_smul]

end Pairing

variable (k H : Type u) [Field k] [CommRing H] [HopfAlgebra k H] (D : Type v) [Category.{w} D]
  [Preadditive D] [Linear k D]

variable {k H} in
/-- Vectors with coefficients in an algebra are determined by their pairings. -/
theorem ext_pairing {V : FDComod.{u, u} k H} {K : Type*} [CommRing K] [Algebra k K] {x y : V ⊗[k] K}
    (h : ∀ ξ : Module.Dual k V, pairing K ξ x = pairing K ξ y) : x = y := by
  let b := Module.finBasis k V
  rw [← FDComod.sum_basis_tmul_coordTensor b x, ← FDComod.sum_basis_tmul_coordTensor b y]
  exact Finset.sum_congr rfl fun i _ => congrArg (b i ⊗ₜ[k] ·) (h (b.coord i))

/-- **Functors of sections with poles at a point**: for a representation `V` and a bound `n` for the
poles the sections of the bundle of `V`, as an endofunctor of a linear category, with the
coefficients of their expansions at the point, compatible with morphisms and with products. -/
structure PolarFunctors where
  /-- The sections with poles of order at most `n`. -/
  obj (V : FDComod.{u, u} k H) (n : ℕ) : D ⥤ D
  /-- The coefficient of degree `i` of the expansion, paired with a covector. -/
  coef (V : FDComod.{u, u} k H) (n : ℕ) (i : ℤ) : Module.Dual k V →ₗ[k] (obj V n ⟶ 𝟭 D)
  coef_eq_zero (V : FDComod.{u, u} k H) (n : ℕ) {i : ℤ} (hi : i < -n) : coef V n i = 0
  exists_incl (V : FDComod.{u, u} k H) {n m : ℕ} (h : n ≤ m) :
    ∃ s : obj V n ⟶ obj V m, ∀ i ξ, s ≫ coef V m i ξ = coef V n i ξ
  exists_map {V W : FDComod.{u, u} k H} (f : V ⟶ W) (n : ℕ) :
    ∃ s : obj V n ⟶ obj W n, ∀ i η,
      s ≫ coef W n i η = coef V n i (η ∘ₗ FDComod.Hom.toLinearMap f)
  exists_mul (V W : FDComod.{u, u} k H) (n m : ℕ) :
    ∃ s : obj W m ⋙ obj V n ⟶ obj (V ⊗ W) (n + m), ∀ l ξ η N,
      s.app N ≫ (coef (V ⊗ W) (n + m) l (TensorProduct.dualDistrib k V W (ξ ⊗ₜ η))).app N =
      ∑ i ∈ Finset.Icc (-n : ℤ) (l + m),
        (coef V n i ξ).app ((obj W m).obj N) ≫ (coef W m (l - i) η).app N

namespace PolarFunctors

variable {k H D} (P : PolarFunctors k H D)

section Restrict

variable (S : ObjectProperty D) (hS : ∀ V n N, S N → S ((P.obj V n).obj N))

/-- The functors on a full subcategory that is kept by them. -/
def restrictObj (V : FDComod.{u, u} k H) (n : ℕ) : S.FullSubcategory ⥤ S.FullSubcategory :=
  S.lift (S.ι ⋙ P.obj V n) fun N => hS V n N.obj N.property

/-- The coefficients on a full subcategory. -/
def restrictCoef (V : FDComod.{u, u} k H) (n : ℕ) (i : ℤ) :
    Module.Dual k V →ₗ[k] (P.restrictObj S hS V n ⟶ 𝟭 S.FullSubcategory) where
  toFun ξ :=
    { app N := ObjectProperty.homMk ((P.coef V n i ξ).app N.obj)
      naturality _ _ f := ObjectProperty.hom_ext _ ((P.coef V n i ξ).naturality f.hom) }
  map_add' ξ η := by
    ext N
    simp only [map_add]
    rfl
  map_smul' c ξ := by
    ext N
    simp only [map_smul]
    rfl

/-- Products on a full subcategory. -/
theorem exists_restrict_mul (V W : FDComod.{u, u} k H) (n m : ℕ) :
    ∃ s : P.restrictObj S hS W m ⋙ P.restrictObj S hS V n ⟶ P.restrictObj S hS (V ⊗ W) (n + m),
      ∀ l ξ η N, s.app N ≫ (P.restrictCoef S hS (V ⊗ W) (n + m) l
        (TensorProduct.dualDistrib k V W (ξ ⊗ₜ η))).app N =
      ∑ i ∈ Finset.Icc (-n : ℤ) (l + m), (P.restrictCoef S hS V n i ξ).app
        ((P.restrictObj S hS W m).obj N) ≫ (P.restrictCoef S hS W m (l - i) η).app N := by
  obtain ⟨s, hs⟩ := P.exists_mul V W n m
  refine ⟨⟨fun N => ObjectProperty.homMk (s.app N.obj), fun _ _ f =>
      ObjectProperty.hom_ext _ (s.naturality f.hom)⟩, fun l ξ η N => ?_⟩
  refine S.ι.map_injective ?_
  rw [S.ι.map_sum]
  exact hs l ξ η N.obj

/-- **The functors on a full subcategory** that is kept by them, with their coefficients. -/
def restrict : PolarFunctors k H S.FullSubcategory where
  obj := P.restrictObj S hS
  coef := P.restrictCoef S hS
  coef_eq_zero V n i hi := by
    ext ξ N
    simp only [restrictCoef, P.coef_eq_zero V n hi]
    rfl
  exists_incl V n m h := by
    obtain ⟨s, hs⟩ := P.exists_incl V h
    refine ⟨⟨fun N => ObjectProperty.homMk (s.app N.obj), fun _ _ f =>
      ObjectProperty.hom_ext _ (s.naturality f.hom)⟩, fun i ξ => ?_⟩
    ext N
    exact NatTrans.congr_app (hs i ξ) N.obj
  exists_map f n := by
    obtain ⟨s, hs⟩ := P.exists_map f n
    refine ⟨⟨fun N => ObjectProperty.homMk (s.app N.obj), fun _ _ f =>
      ObjectProperty.hom_ext _ (s.naturality f.hom)⟩, fun i ξ => ?_⟩
    ext N
    exact NatTrans.congr_app (hs i ξ) N.obj
  exists_mul := P.exists_restrict_mul S hS

end Restrict

/-- A natural section with poles of order at most `n` has the expansion `x`. -/
def IsExpansion {V : FDComod.{u, u} k H} {n : ℕ} (s : 𝟭 D ⟶ P.obj V n)
    (x : V ⊗[k] (CatCenter D)⸨X⸩) : Prop :=
  ∀ (ξ : Module.Dual k V) (i : ℤ),
    (pairing (CatCenter D)⸨X⸩ ξ x).coeff i = (s ≫ P.coef V n i ξ : CatCenter D)

variable {P}

/-- The poles of an expansion are bounded. -/
theorem IsExpansion.coeff_eq_zero {V : FDComod.{u, u} k H} {n : ℕ} {s : 𝟭 D ⟶ P.obj V n}
    {x : V ⊗[k] (CatCenter D)⸨X⸩} (hx : P.IsExpansion s x) (ξ : Module.Dual k V) {i : ℤ}
    (hi : i < -n) : (pairing (CatCenter D)⸨X⸩ ξ x).coeff i = 0 := by
  rw [hx, P.coef_eq_zero V n hi, LinearMap.zero_apply, Limits.comp_zero]

/-- A natural section has at most one expansion. -/
theorem IsExpansion.unique {V : FDComod.{u, u} k H} {n : ℕ} {s : 𝟭 D ⟶ P.obj V n}
    {x y : V ⊗[k] (CatCenter D)⸨X⸩} (hx : P.IsExpansion s x) (hy : P.IsExpansion s y) : x = y :=
  ext_pairing fun ξ => HahnSeries.ext (funext fun i => (hx ξ i).trans (hy ξ i).symm)

variable (P) in
/-- Every natural section has an expansion. -/
theorem exists_isExpansion {V : FDComod.{u, u} k H} {n : ℕ} (s : 𝟭 D ⟶ P.obj V n) :
    ∃ x, P.IsExpansion s x := by
  let b := Module.finBasis k V
  let y (j) : (CatCenter D)⸨X⸩ := HahnSeries.ofSuppBddBelow
    (fun i => (s ≫ P.coef V n i (b.coord j) : CatCenter D)) ⟨-n, fun i hi => not_lt.1 fun h =>
      hi (by beta_reduce; rw [P.coef_eq_zero V n h, LinearMap.zero_apply, Limits.comp_zero])⟩
  refine ⟨∑ j, b j ⊗ₜ y j, fun ξ i => ?_⟩
  have h : ξ = ∑ j, ξ (b j) • b.coord j := b.ext fun l => by simp
  rw [map_sum, HahnSeries.coeff_sum]
  conv_rhs => rw [h, map_sum, Preadditive.comp_sum]
  exact Finset.sum_congr rfl fun j _ => by rw [map_smul, Linear.comp_smul]; rfl

/-- **Products of expansions** are expansions of natural sections. -/
theorem IsExpansion.exists_mul {V W : FDComod.{u, u} k H} {n m : ℕ} {s : 𝟭 D ⟶ P.obj V n}
    {t : 𝟭 D ⟶ P.obj W m} {x : V ⊗[k] (CatCenter D)⸨X⸩} {y : W ⊗[k] (CatCenter D)⸨X⸩}
    (hx : P.IsExpansion s x) (hy : P.IsExpansion t y) :
    ∃ r : 𝟭 D ⟶ P.obj (V ⊗ W) (n + m),
      P.IsExpansion r (FDComod.mulTensor k V W _ (x ⊗ₜ y)) := by
  obtain ⟨μ, hμ⟩ := P.exists_mul V W n m
  let r : 𝟭 D ⟶ P.obj (V ⊗ W) (n + m) := t ≫ Functor.whiskerLeft (P.obj W m) s ≫ μ
  have h (ξ : Module.Dual k V) (η : Module.Dual k W) (l : ℤ) :
      (r ≫ P.coef (V ⊗ W) (n + m) l
        (TensorProduct.dualDistrib k V W (ξ ⊗ₜ η)) : CatCenter D) =
      (pairing (CatCenter D)⸨X⸩ ξ x * pairing (CatCenter D)⸨X⸩ η y).coeff l := by
    rw [coeff_mul_of_bounds (fun i hi => hx.coeff_eq_zero ξ hi) fun i hi => hy.coeff_eq_zero η hi,
      sub_neg_eq_add]
    refine CatCenter.ext _ _ fun N => ?_
    refine Eq.trans (?_ : _ = ∑ i ∈ Finset.Icc (-n : ℤ) (l + m),
      t.app N ≫ (s ≫ P.coef V n i ξ).app ((P.obj W m).obj N) ≫ (P.coef W m (l - i) η).app N) ?_
    · change (t.app N ≫ s.app _ ≫ μ.app N) ≫ _ = _
      rw [Category.assoc, Category.assoc, hμ, Preadditive.comp_sum, Preadditive.comp_sum]
      exact Finset.sum_congr rfl fun i _ => by rw [NatTrans.comp_app, Category.assoc]
    · refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) (NatTrans.app_sum (F := 𝟭 D) (G := 𝟭 D)
        (Finset.Icc (-n : ℤ) (l + m)) N fun i => ((pairing (CatCenter D)⸨X⸩ ξ x).coeff i *
          (pairing (CatCenter D)⸨X⸩ η y).coeff (l - i) : CatCenter D)).symm
      rw [hx, hy]
      exact (congrArg (t.app N ≫ ·) (CatCenter.naturality (s ≫ P.coef V n i ξ)
        ((P.coef W m (l - i) η).app N)).symm).trans (Category.assoc _ _ _).symm
  refine ⟨r, fun ζ l => ?_⟩
  obtain ⟨z, rfl⟩ := (TensorProduct.dualDistribEquiv k V W).surjective ζ
  induction z using TensorProduct.induction_on with
  | zero => simp [pairing]
  | add z z' hz hz' => rw [map_add, pairing_add, HahnSeries.coeff_add, hz, hz', map_add,
      Preadditive.comp_add]
  | tmul ξ η =>
    exact (congrArg (HahnSeries.coeff · l) (pairing_mulTensor ξ η x y)).trans (h ξ η l).symm

/-- Morphisms of representations carry expansions to expansions. -/
theorem IsExpansion.exists_map {V W : FDComod.{u, u} k H} {n : ℕ} {s : 𝟭 D ⟶ P.obj V n}
    {x : V ⊗[k] (CatCenter D)⸨X⸩} (hx : P.IsExpansion s x) (f : V ⟶ W) :
    ∃ r : 𝟭 D ⟶ P.obj W n, P.IsExpansion r ((FDComod.Hom.toLinearMap f).rTensor _ x) := by
  obtain ⟨μ, hμ⟩ := P.exists_map f n
  exact ⟨s ≫ μ, fun η i => by rw [pairing_rTensor, hx, Category.assoc, hμ]⟩

/-- The bound for the poles may be raised. -/
theorem IsExpansion.exists_incl {V : FDComod.{u, u} k H} {n m : ℕ} {s : 𝟭 D ⟶ P.obj V n}
    {x : V ⊗[k] (CatCenter D)⸨X⸩} (hx : P.IsExpansion s x) (h : n ≤ m) :
    ∃ r : 𝟭 D ⟶ P.obj V m, P.IsExpansion r x := by
  obtain ⟨μ, hμ⟩ := P.exists_incl V h
  exact ⟨s ≫ μ, fun η i => by rw [hx, Category.assoc, hμ]⟩

/-- The expansion of a sum. -/
theorem IsExpansion.add {V : FDComod.{u, u} k H} {n : ℕ} {s t : 𝟭 D ⟶ P.obj V n}
    {x y : V ⊗[k] (CatCenter D)⸨X⸩} (hx : P.IsExpansion s x) (hy : P.IsExpansion t y) :
    P.IsExpansion (s + t) (x + y) := fun ξ i => by
  rw [map_add, HahnSeries.coeff_add, hx, hy, Preadditive.add_comp]

/-- The expansion of a multiple. -/
theorem IsExpansion.smul {V : FDComod.{u, u} k H} {n : ℕ} {s : 𝟭 D ⟶ P.obj V n}
    {x : V ⊗[k] (CatCenter D)⸨X⸩} (hx : P.IsExpansion s x) (c : k) :
    P.IsExpansion (c • s) (c • x) := fun ξ i => by
  rw [map_smul, Linear.smul_comp, ← hx]
  rfl

variable (P) in
/-- The expansions of natural sections. -/
def sections (V : FDComod.{u, u} k H) : Submodule k (V ⊗[k] (CatCenter D)⸨X⸩) where
  carrier := {x | ∃ (n : ℕ) (s : 𝟭 D ⟶ P.obj V n), P.IsExpansion s x}
  add_mem' := by
    rintro x y ⟨n, s, hs⟩ ⟨m, t, ht⟩
    obtain ⟨s', hs'⟩ := hs.exists_incl (n.le_add_right m)
    obtain ⟨t', ht'⟩ := ht.exists_incl (m.le_add_left n)
    exact ⟨n + m, s' + t', hs'.add ht'⟩
  zero_mem' := ⟨0, 0, fun ξ i => by rw [map_zero, HahnSeries.coeff_zero, Limits.zero_comp]⟩
  smul_mem' := by
    rintro c x ⟨n, s, hs⟩
    exact ⟨n, c • s, hs.smul c⟩

/-- The centre acts on the natural sections. -/
theorem mulLeft_C_mem_sections (z : CatCenter D) {V : FDComod.{u, u} k H}
    {x : V ⊗[k] (CatCenter D)⸨X⸩} (hx : x ∈ P.sections V) :
    (LinearMap.mulLeft k (HahnSeries.C z)).lTensor V x ∈ P.sections V := by
  obtain ⟨n, s, hs⟩ := hx
  refine ⟨n, (z : 𝟭 D ⟶ 𝟭 D) ≫ s, fun ξ i => ?_⟩
  rw [pairing_lTensor, LinearMap.mulLeft_apply, HahnSeries.C_mul_eq_smul, HahnSeries.coeff_smul, hs,
    smul_eq_mul, mul_comm, Category.assoc]
  rfl

variable (P) in
/-- **An operator on the sections** that raises the order of the poles by at most `e` and changes
the coefficients by a matrix. -/
def HasOperator (m : ℤ → ℤ → k) (e : ℕ) : Prop :=
  ∀ (V : FDComod.{u, u} k H) (n : ℕ), ∃ s : P.obj V n ⟶ P.obj V (n + e), ∀ i ξ,
    s ≫ P.coef V (n + e) i ξ = ∑ j ∈ Finset.Icc (-n : ℤ) (i + e), m i j • P.coef V n j ξ

/-- An operator keeps the expansions of the natural sections. -/
theorem HasOperator.lTensor_mem_sections {m : ℤ → ℤ → k} {e : ℕ} (hP : P.HasOperator m e)
    {f : (CatCenter D)⸨X⸩ →ₗ[k] (CatCenter D)⸨X⸩}
    (hf : ∀ (n : ℕ) (x : (CatCenter D)⸨X⸩), (∀ i < (-n : ℤ), x.coeff i = 0) → ∀ i,
      (f x).coeff i = ∑ j ∈ Finset.Icc (-n : ℤ) (i + e), m i j • x.coeff j)
    {V : FDComod.{u, u} k H} {x : V ⊗[k] (CatCenter D)⸨X⸩} (hx : x ∈ P.sections V) :
    f.lTensor V x ∈ P.sections V := by
  obtain ⟨n, s, hs⟩ := hx
  obtain ⟨t, ht⟩ := hP V n
  refine ⟨n + e, s ≫ t, fun ξ i => ?_⟩
  rw [pairing_lTensor, hf n _ fun i hi => hs.coeff_eq_zero ξ hi, Category.assoc, ht,
    Preadditive.comp_sum]
  exact Finset.sum_congr rfl fun j _ => by rw [hs, Linear.comp_smul]

end PolarFunctors

end SatakeTheory.CoarseFunctor

end
