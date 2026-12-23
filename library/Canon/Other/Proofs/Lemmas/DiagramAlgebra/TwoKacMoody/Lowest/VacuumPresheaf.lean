import Canon.Other.Proofs.Lemmas.DiagramAlgebra.TwoKacMoody.Lowest.TensorProduct
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.TwoKacMoody.Lowest.TensorSupport
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.TwoKacMoody.Lowest.TensorWords
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.TwoKacMoody.Lowest.Vacuum
import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# The vacuum presheaf

The lowest vector tensor the highest one is the presheaf that sends a family to the functionals on
its module on no strands, a family on no strands. Every endomorphism of it is a scalar, it lives on
the two empty contents and its weight is the difference of the two lowest weights.

## Main definitions

* `Canon.KLR.Cyclotomic.vacuumPresheaf`: the presheaf.
* `Canon.KLR.Cyclotomic.pairWith`: the evaluation at an element.

## Main statements

* `Canon.KLR.Cyclotomic.exists_smul_eq_vacuumPresheaf_hom`: its endomorphisms are the scalars.
* `Canon.KLR.Cyclotomic.pairVanishesAt_vacuumPresheaf`: it lives on the two empty contents.
-/

noncomputable section

open CategoryTheory Opposite
open scoped ModuleCat.Algebra

namespace Canon.KLR

universe u v

open SizeAlgebra SignedIndex

variable {I : Type u} [Fintype I] {D : CartanDatum I} {k : Type v} [Field k]
  {P : KLRParameters D k} {a a₁ a₂ : I → Polynomial k}

namespace Cyclotomic

variable (P a) in
/-- The scalars are the cyclotomic quotient on no strands. -/
def zeroStrandsEquiv : k ≃+* CyclotomicAlgebra P 0 a :=
  RingEquiv.ofBijective (algebraMap k (CyclotomicAlgebra P 0 a))
    (algebraMap_bijective_zeroStrands P a)

lemma zeroStrandsEquiv_symm_algebraMap (r : k) :
    (zeroStrandsEquiv P a).symm (algebraMap k _ r) = r :=
  (zeroStrandsEquiv P a).symm_apply_apply r

variable (P a) in
/-- A space as a family on no strands. -/
def spaceAtZero : ModuleCat.{max u v} k ⥤ Modules P a where
  obj W := atZero ((ModuleCat.restrictScalars (zeroStrandsEquiv P a).symm.toRingHom).obj W)
  map f := atZeroMap ((ModuleCat.restrictScalars (zeroStrandsEquiv P a).symm.toRingHom).map f)
  map_id _ := atZero_hom_ext rfl
  map_comp _ _ := atZero_hom_ext rfl

instance : (spaceAtZero P a).Additive where
  map_add := atZero_hom_ext rfl

instance : (spaceAtZero P a).Linear k where
  map_smul {W W'} f r := atZero_hom_ext (ModuleCat.hom_ext (LinearMap.ext fun x => by
    show r • (show W' from f.hom x) =
      (zeroStrandsEquiv P a).symm (algebraMap k _ r) • (show W' from f.hom x)
    rw [zeroStrandsEquiv_symm_algebraMap]))

/-- A finite-dimensional space is a family of finite dimension on no strands. -/
lemma finiteModules_spaceAtZero (W : ModuleCat.{max u v} k) [Module.Finite k W] :
    finiteModules P a ((spaceAtZero P a).obj W) := by
  refine ⟨⟨1, fun n hn => ?_⟩, fun n => ?_⟩
  · obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    exact inferInstanceAs (Subsingleton PUnit)
  · cases n with
    | zero =>
      let f : W →ₗ[k] (spaceAtZero P a).obj W 0 :=
        { toFun := fun x => x
          map_add' := fun _ _ => rfl
          map_smul' := fun r x => by
            show r • x = (zeroStrandsEquiv P a).symm (algebraMap k _ r) • x
            rw [zeroStrandsEquiv_symm_algebraMap] }
      exact Module.Finite.of_surjective f fun x => ⟨x, rfl⟩
    | succ n =>
      exact inferInstanceAs (Module.Finite k
        (ModuleCat.of (CyclotomicAlgebra P (n + 1) a) PUnit.{max u v + 1}))

/-! ### The presheaf -/

variable (P a₁) in
/-- The functionals on a family on no strands, as a family on no strands. -/
def functionals (Y : Modules P a₂) : Modules P a₁ :=
  (spaceAtZero P a₁).obj (ModuleCat.of k (Module.Dual k (Y 0)))

variable (P a₁) in
/-- Composition of functionals with a map. -/
def functionalsMap {Y Y' : Modules P a₂} (g : Y ⟶ Y') :
    functionals P a₁ Y' ⟶ functionals P a₁ Y :=
  (spaceAtZero P a₁).map (ModuleCat.ofHom ((g 0).hom.restrictScalars k).dualMap)

/-- The functionals on a family of finite dimension on no strands are of finite dimension. -/
lemma finiteModules_functionals (Y : Modules P a₂) [Module.Finite k (Y 0)] :
    finiteModules P a₁ (functionals P a₁ Y) :=
  finiteModules_spaceAtZero _

variable {Pr₁ : ObjectProperty (Modules P a₁)} {Pr₂ : ObjectProperty (Modules P a₂)}
  (hPr : ∀ Y, Pr₂ Y → Pr₁ (functionals P a₁ Y))

/-- The vacuum presheaf, the functionals on no strands. -/
def vacuumPresheaf : Presheaves Pr₁ Pr₂ where
  obj :=
    { obj := fun Y => ⟨functionals P a₁ Y.unop.obj, hPr _ Y.unop.property⟩
      map := fun g => ObjectProperty.homMk (functionalsMap P a₁ g.unop.hom)
      map_id := fun _ => InducedCategory.hom_ext (atZero_hom_ext rfl)
      map_comp := fun _ _ => InducedCategory.hom_ext (atZero_hom_ext rfl) }
  property := ⟨⟨fun {_ _ f g} => InducedCategory.hom_ext (atZero_hom_ext
      (ModuleCat.hom_ext (LinearMap.ext fun φ => LinearMap.ext fun y =>
        map_add (show Module.Dual k _ from φ) ((f.unop.hom 0).hom y) ((g.unop.hom 0).hom y))))⟩,
    fun Y Y' f r => InducedCategory.hom_ext (atZero_hom_ext
      (ModuleCat.hom_ext (LinearMap.ext fun φ => LinearMap.ext fun y => by
        show (show Module.Dual k (Y'.obj 0) from φ) (r • (f.hom 0).hom y) =
          ((zeroStrandsEquiv P a₁).symm (algebraMap k _ r) •
            ((f.hom 0).hom.restrictScalars k).dualMap (show Module.Dual k (Y'.obj 0) from φ)) y
        rw [zeroStrandsEquiv_symm_algebraMap, LinearMap.smul_apply, map_smul]
        rfl)))⟩

/-- Functionals are the elements on no strands of the values. -/
def ofFunctional (Y : Pr₂.FullSubcategory) :
    Module.Dual k (Y.obj 0) →+ (valueAt Y).obj (vacuumPresheaf hPr) 0 :=
  AddMonoidHom.mk' (fun φ => φ) fun _ _ => rfl

/-- A map of arguments composes the functionals. -/
lemma valueMap_ofFunctional {Y Y' : Pr₂.FullSubcategory} (g : Y' ⟶ Y)
    (φ : Module.Dual k (Y.obj 0)) :
    ((valueMap (vacuumPresheaf hPr) g) 0).hom (ofFunctional hPr Y φ) =
      ofFunctional hPr Y' (φ.comp ((g.hom 0).hom.restrictScalars k)) :=
  rfl

/-! ### Evaluation -/

/-- The evaluation at an element, into the vacuum. -/
def pairWith (Y : Pr₂.FullSubcategory) (y : Y.obj 0) :
    (valueAt Y).obj (vacuumPresheaf hPr) ⟶ vacuum P a₁ :=
  atZeroMap (ModuleCat.ofHom (X := functionals P a₁ Y.obj 0)
    (Y := ModuleCat.of (CyclotomicAlgebra P 0 a₁) (CyclotomicAlgebra P 0 a₁))
    { toFun := fun φ => algebraMap k _ ((show Module.Dual k (Y.obj 0) from φ) y)
      map_add' := fun φ ψ => map_add (algebraMap k (CyclotomicAlgebra P 0 a₁))
        ((show Module.Dual k (Y.obj 0) from φ) y) ((show Module.Dual k (Y.obj 0) from ψ) y)
      map_smul' := fun r φ => by
        obtain ⟨c, rfl⟩ := (algebraMap_bijective_zeroStrands P a₁).2 r
        show algebraMap k _ (((zeroStrandsEquiv P a₁).symm (algebraMap k _ c) •
          (show Module.Dual k (Y.obj 0) from φ)) y) = _
        rw [zeroStrandsEquiv_symm_algebraMap, LinearMap.smul_apply, smul_eq_mul, map_mul]
        rfl })

lemma pairWith_ofFunctional (Y : Pr₂.FullSubcategory) (y : Y.obj 0)
    (φ : Module.Dual k (Y.obj 0)) :
    ((pairWith hPr Y y) 0).hom (ofFunctional hPr Y φ) =
      algebraMap k (CyclotomicAlgebra P 0 a₁) (φ y) :=
  rfl

/-! ### Endomorphisms -/

/-- The endomorphisms of the vacuum presheaf are the scalars. -/
theorem exists_smul_eq_vacuumPresheaf_hom (hv : Pr₂ (vacuum P a₂))
    (f : vacuumPresheaf hPr ⟶ vacuumPresheaf hPr) :
    ∃ c : k, c • 𝟙 (vacuumPresheaf hPr) = f := by
  let V : Pr₂.FullSubcategory := ⟨vacuum P a₂, hv⟩
  let ε : Module.Dual k (V.obj 0) :=
    { toFun := fun r => (zeroStrandsEquiv P a₂).symm r
      map_add' := fun r s => map_add (zeroStrandsEquiv P a₂).symm r s
      map_smul' := fun c r => by
        show (zeroStrandsEquiv P a₂).symm
          (algebraMap k _ c * (show CyclotomicAlgebra P 0 a₂ from r)) = c • _
        rw [map_mul, zeroStrandsEquiv_symm_algebraMap]
        rfl }
  let α (Y : Pr₂.FullSubcategory) (φ : Module.Dual k (Y.obj 0)) : Module.Dual k (Y.obj 0) :=
    (((valueAt Y).map f) 0).hom (ofFunctional hPr Y φ)
  refine ⟨α V ε (1 : CyclotomicAlgebra P 0 a₂), LinearPresheaf.hom_ext fun Y =>
    InducedCategory.hom_ext (atZero_hom_ext (ModuleCat.hom_ext (LinearMap.ext fun φ => ?_)))⟩
  let y₀ : Module.Dual k (Y.obj 0) := φ
  -- every functional comes from the vacuum
  let g : Y ⟶ V := ObjectProperty.homMk fun n => match n with
    | 0 => ModuleCat.ofHom
        (Y := ModuleCat.of (CyclotomicAlgebra P 0 a₂) (CyclotomicAlgebra P 0 a₂))
        { toFun := fun y => algebraMap k _ (y₀ y)
          map_add' := fun x y => by rw [map_add, map_add]
          map_smul' := fun r y => by
            obtain ⟨c, rfl⟩ := (algebraMap_bijective_zeroStrands P a₂).2 r
            show algebraMap k _ (y₀ (c • y)) = _
            rw [map_smul, smul_eq_mul, map_mul]
            rfl }
    | _ + 1 => 0
  have hε : ε.comp ((g.hom 0).hom.restrictScalars k) = y₀ :=
    LinearMap.ext fun y => (zeroStrandsEquiv P a₂).symm_apply_apply (y₀ y)
  have hnat : α Y y₀ = (α V ε).comp ((g.hom 0).hom.restrictScalars k) := by
    conv_lhs => rw [← hε]
    exact LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (congrFun
      (congrArg InducedCategory.Hom.hom (f.hom.naturality g.op)) 0)) ε
  refine Eq.trans ?_ hnat.symm
  refine LinearMap.ext fun y => ?_
  show ((zeroStrandsEquiv P a₁).symm (algebraMap k _ (α V ε (1 : CyclotomicAlgebra P 0 a₂))) •
    y₀) y = α V ε (algebraMap k (CyclotomicAlgebra P 0 a₂) (y₀ y))
  rw [zeroStrandsEquiv_symm_algebraMap, LinearMap.smul_apply, smul_eq_mul, mul_comm,
    Algebra.algebraMap_eq_smul_one]
  exact ((α V ε).map_smul (y₀ y) (1 : CyclotomicAlgebra P 0 a₂)).symm

/-! ### Support and weight -/

/-- Functionals on a family that vanishes on no strands vanish. -/
lemma subsingleton_functionals {Y : Modules P a₂} (h : Subsingleton (Y 0)) (n : ℕ) :
    Subsingleton (functionals P a₁ Y n) := by
  cases n with
  | zero => exact inferInstanceAs (Subsingleton (Module.Dual k (Y 0)))
  | succ n => exact inferInstanceAs (Subsingleton PUnit)

/-- On no strands the idempotent of the one weight is the identity. -/
lemma weightQuot_zeroStrands (w : SizeWeight I 0) : weightQuot (P := P) (a := a) w = 1 := by
  rw [← sum_weightQuot (P := P) (a := a) (n := 0), Fintype.sum_unique, Subsingleton.elim w default]

/-- A family without the empty content vanishes on no strands. -/
lemma subsingleton_zero_of_vanishesAt {Y : Modules P a} (h : VanishesAt 0 Y) :
    Subsingleton (Y 0) := by
  suffices h0 : ∀ y : Y 0, y = 0 from ⟨fun x y => (h0 x).trans (h0 y).symm⟩
  intro y
  rw [← one_smul (CyclotomicAlgebra P 0 a) y, ← weightQuot_zeroStrands default]
  exact h 0 default (SizeWeight.eq_zero _) y

/-- The vacuum presheaf lives on the two empty contents. -/
theorem pairVanishesAt_vacuumPresheaf (μ μ' : I →₀ ℕ) (h : ¬(μ = 0 ∧ μ' = 0)) :
    PairVanishesAt μ μ' (vacuumPresheaf hPr) := by
  intro Y hY n w hw m
  cases n with
  | zero =>
    have hμ : μ = 0 := hw ▸ SizeWeight.eq_zero w
    have hs : Subsingleton (Y.obj 0) := subsingleton_zero_of_vanishesAt
      (hY 0 fun e => h ⟨hμ, e.symm⟩)
    exact (subsingleton_functionals hs 0).elim _ _
  | succ n => exact Subsingleton.elim (α := PUnit.{max u v + 1}) _ _

variable {X : Type*} [AddCommGroup X] {R : GeneralizedRootDatum D.toGeneralizedCartanMatrix X}
  {lam lam₁ lam₂ : X}

/-- A finite-dimensional space on no strands has the lowest weight. -/
lemma hasWeight_spaceAtZero (W : ModuleCat.{max u v} k) [Module.Finite k W] :
    HasWeight R lam ((spaceAtZero P a).obj W) lam where
  weight n := by
    cases n with
    | zero =>
      refine .inr ⟨default, by simp [shiftedWeight, SizeWeight.eq_zero (default : SizeWeight I 0)],
        fun m => ?_⟩
      rw [weightQuot_zeroStrands, one_smul]
    | succ n => exact .inl (inferInstanceAs (Subsingleton PUnit))
  finite n := (finiteModules_spaceAtZero W).2 n
  bounded := (finiteModules_spaceAtZero W).1

/-- The vacuum has the lowest weight. -/
lemma hasWeight_vacuum : HasWeight R lam (vacuum P a) lam where
  weight n := by
    cases n with
    | zero =>
      refine .inr ⟨default, by simp [shiftedWeight, SizeWeight.eq_zero (default : SizeWeight I 0)],
        fun m => ?_⟩
      rw [weightQuot_zeroStrands, one_smul]
    | succ n => exact .inl (inferInstanceAs (Subsingleton PUnit))
  finite n := by
    cases n with
    | zero =>
      exact Module.Finite.of_surjective (Algebra.linearMap k (CyclotomicAlgebra P 0 a))
        (algebraMap_bijective_zeroStrands P a).2
    | succ n =>
      exact inferInstanceAs (Module.Finite k
        (ModuleCat.of (CyclotomicAlgebra P (n + 1) a) PUnit.{max u v + 1}))
  bounded := ⟨1, fun n hn => by
    obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    exact inferInstanceAs (Subsingleton PUnit)⟩

/-- The weight of the vacuum presheaf. -/
theorem tensorWeight_vacuumPresheaf :
    TwoKacMoody.Action.tensorWeight (fun M : Pr₁.FullSubcategory => HasWeight R lam₁ M.obj)
      (fun Y : Pr₂.FullSubcategory => HasWeight R lam₂ Y.obj) (vacuumPresheaf hPr)
      (lam₁ - lam₂) := by
  intro Y y hY
  have := hY.finite 0
  rcases hY.weight 0 with h | ⟨μ, hy, -⟩
  · refine ⟨fun n => .inl (subsingleton_functionals h n), fun n => ?_, ⟨0, fun n _ => ?_⟩⟩
    · exact (finiteModules_functionals Y.obj).2 n
    · exact subsingleton_functionals h n
  · have hy' : lam₁ - lam₂ + y = lam₁ := by
      rw [← hy, SizeWeight.eq_zero μ]
      simp [shiftedWeight]
    rw [hy']
    exact hasWeight_spaceAtZero _

end Cyclotomic

end Canon.KLR

end
