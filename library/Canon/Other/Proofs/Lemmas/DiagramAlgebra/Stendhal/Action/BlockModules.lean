import Canon.Other.Proofs.Lemmas.Category.GradedModule.Shift
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.Stendhal.Action.Grading
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.TwoKacMoody.Action.TowerPathFunctor
import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor

/-!
# The categories of weight modules of the tower of `T^lam`

When the simple roots are independent a weight has at most one content. The graded modules of the
weight of `ν` over the tower are then the finite dimensional graded modules of `T^lam(ν)`, and the
strand `E i` is restriction along the addition of a black strand of colour `i`.

## Main definitions

* `Canon.Stendhal.Components.contentEquivalence`: the equivalence.
* `Canon.Stendhal.Components.contentStepIso`: `E i` is restriction.
* `Canon.Stendhal.Components.contentShiftIso`: the empty path is a shift.

## Main statements

* `Canon.Stendhal.Components.isZero_of_forall_ne`: other weights have no modules.
-/

noncomputable section

open CategoryTheory
open scoped ModuleCat.Algebra

namespace Canon.Stendhal.Components

open TwoKacMoody
open TensorProductAlgebra (degreePiece)
open GradedLeftModule (finiteDimensional finiteShiftFunctor finiteRestrictFunctor)

universe u v w

open scoped Classical

variable {I : Type u} {D : CartanDatum I} {k : Type v} [Field k] {P : KLRParameters D k}
  {ℓ : ℕ} {lam : Fin ℓ → I → ℕ} {X : Type w} [AddCommGroup X] [Module.Free ℤ X]
  [Module.Finite ℤ X] {R : RootDatum D X} {Λ : X}

omit [Module.Free ℤ X] [Module.Finite ℤ X] in
/-- The weight of a content. -/
lemma blockWeight_contentBlock (ν : I →₀ ℕ) :
    blockWeight R Λ (contentBlock ν) = Λ - ν.sum fun i n => (n : ℤ) • R.root i := by
  rw [blockWeight, contentBlock, Finsupp.sum_neg_index (h := fun i (n : ℤ) => n • R.root i)
    (fun i => zero_smul ℤ _), Finsupp.sum_mapRange_index (h := fun i (n : ℤ) => -n • R.root i)
    (fun i => by simp), sub_eq_add_neg]
  simp only [neg_smul, Finsupp.sum_neg]

omit [Module.Free ℤ X] [Module.Finite ℤ X] in
/-- Independent roots separate the blocks. -/
lemma blockWeight_injective (hroot : LinearIndependent ℤ R.root) :
    Function.Injective (blockWeight R Λ) := fun _ _ h =>
  linearIndependent_iff_injective_finsuppLinearCombination.1 hroot <| by
    simpa only [Finsupp.linearCombination_apply] using add_left_cancel h

/-- The block of a content keeps the component there. -/
lemma block_mul_eq_single (ν : I →₀ ℕ) (b : Components P lam) :
    (tower P lam R Λ).block (contentBlock ν) * b = Pi.single ν (b ν) := funext fun μ => by
  show (if contentBlock μ = contentBlock ν then (1 : TensorProductAlgebra P lam μ) else 0) * b μ = _
  rcases eq_or_ne μ ν with rfl | h
  · rw [if_pos rfl, one_mul, Pi.single_eq_same]
  · rw [if_neg (contentBlock_injective.ne h), zero_mul, Pi.single_eq_of_ne h]

/-- A component alone has the degree it has there. -/
lemma single_mem_degree {ν : I →₀ ℕ} {n : ℤ} {a : TensorProductAlgebra P lam ν}
    (ha : a ∈ degreePiece P lam ν n) : (Pi.single ν a : Components P lam) ∈ degree P lam n :=
  mem_degree.2 fun μ => by
    rcases eq_or_ne μ ν with rfl | h
    · rwa [Pi.single_eq_same]
    · rw [Pi.single_eq_of_ne h]; exact zero_mem _

variable (hroot : LinearIndependent ℤ R.root) {ν : I →₀ ℕ} {x : X}
  (hx : blockWeight R Λ (contentBlock ν) = x)

section toContent

variable (M : (grading P lam R Λ).WeightModules x)

include hroot hx in
/-- A module of the weight of a content lies in its block. -/
lemma inBlock_content : (tower P lam R Λ).InBlock M.module (contentBlock ν) := by
  obtain ⟨y, hy, hM⟩ := M.isGradedModule.hasWeight
  rwa [← blockWeight_injective (Λ := Λ) hroot ((show blockWeight R Λ y = x from hy).trans hx.symm)]

include hroot hx in
/-- Only the component of the content acts. -/
lemma single_smul (b : Components P lam) (m : M.module) :
    (Pi.single ν (b ν) : Components P lam) • m = b • m := by
  rw [← block_mul_eq_single (R := R) (Λ := Λ), Tower.block_smul (inBlock_content hroot hx M)]

/-- The action of the component at the content. -/
@[implicit_reducible] def componentModule : Module (TensorProductAlgebra P lam ν) M.module where
  smul a m := (Pi.single ν a : Components P lam) • m
  one_smul m := (single_smul hroot hx M 1 m).trans (one_smul _ m)
  mul_smul a a' m := by
    show (Pi.single ν (a * a') : Components P lam) • m =
      (Pi.single ν a : Components P lam) • (Pi.single ν a' : Components P lam) • m
    rw [Pi.single_mul, mul_smul]
  smul_zero a := smul_zero (Pi.single ν a : Components P lam)
  smul_add a m m' := smul_add (Pi.single ν a : Components P lam) m m'
  add_smul a a' m := by
    show (Pi.single ν (a + a') : Components P lam) • m = _
    rw [Pi.single_add, add_smul]
    rfl
  zero_smul m := by
    show (Pi.single ν (0 : TensorProductAlgebra P lam ν) : Components P lam) • m = 0
    rw [Pi.single_zero, zero_smul]

/-- The graded module of `T^lam(ν)`. -/
def toContentObj : GradedLeftModule.{max u v} (degreePiece P lam ν) where
  carrier := M.module
  algebraModule := componentModule hroot hx M
  isScalarTower := letI := componentModule hroot hx M
    ⟨fun c a m => show (Pi.single ν (c • a) : Components P lam) • m =
      c • (Pi.single ν a : Components P lam) • m by rw [Pi.single_smul, smul_assoc]⟩
  piece := M.piece
  isInternal := by
    convert DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top M.isGradedModule.indep
      M.isGradedModule.iSup_eq_top
  smul_mem ha hm := M.isGradedModule.smul_mem (single_mem_degree ha) hm

end toContent

/-- From weight modules to modules of `T^lam(ν)`. -/
def toContent : (grading P lam R Λ).WeightModules x ⥤
    (finiteDimensional.{max u v} (degreePiece P lam ν)).FullSubcategory where
  obj M := ⟨toContentObj hroot hx M, M.isGradedModule.finite⟩
  map {M N} f := ObjectProperty.homMk
    { toLinearMap :=
        { toFun := f.hom.hom
          map_add' := map_add f.hom.hom
          map_smul' := fun a m =>
            LinearMap.map_smul f.hom.hom (Pi.single ν a : Components P lam) _ }
      map_mem := fun {p m} hm =>
        show f.hom.hom m ∈ N.piece p from add_zero p ▸ f.isHomogeneous p m hm }

section ofContent

variable (N : GradedLeftModule.{max u v} (degreePiece P lam ν))

/-- A module of `T^lam(ν)` as a module of all contents. -/
abbrev inflate : ModuleCat.{max u v} (Components P lam) :=
  (ModuleCat.restrictScalars (Pi.evalRingHom (fun μ => TensorProductAlgebra P lam μ) ν)).obj
    (ModuleCat.of (TensorProductAlgebra P lam ν) N.carrier)

/-- The elements of the inflated module in the module. -/
def inflateVal : inflate N →ₗ[k] N.carrier where
  toFun m := m
  map_add' _ _ := rfl
  map_smul' c m := algebraMap_smul (M := N.carrier) (TensorProductAlgebra P lam ν) c m

/-- Its pieces. -/
def inflatePiece (p : ℤ) : Submodule k (inflate N) := (N.piece p).comap (inflateVal N)

include hx in
lemma isGradedModule_inflate (h : finiteDimensional (degreePiece P lam ν) N) :
    (tower P lam R Λ).IsGradedModule (grading P lam R Λ) x (inflate N) (inflatePiece N) := by
  have hN : Module.Finite k N.carrier := h
  have hbij : Function.Bijective (inflateVal N) := Function.bijective_id
  let e := LinearEquiv.ofBijective (inflateVal N) hbij
  have hint : DirectSum.IsInternal N.piece := by convert N.isInternal
  have hcomap : inflatePiece N = Submodule.comap e.toLinearMap ∘ N.piece := rfl
  refine ⟨⟨contentBlock ν, hx, fun m => ?_⟩, Module.Finite.equiv e.symm, ?_, ?_, ?_⟩
  · show (if contentBlock ν = contentBlock ν then (1 : TensorProductAlgebra P lam ν) else 0) •
      (m : N.carrier) = _
    rw [if_pos rfl, one_smul]
  · rw [hcomap]
    simp only [Function.comp_def, Submodule.comap_equiv_eq_map_symm, ← Submodule.map_iSup,
      hint.submodule_iSup_eq_top, Submodule.map_top, LinearEquiv.range]
  · rw [hcomap]
    exact hint.submodule_iSupIndep.map_orderIso
      (Submodule.orderIsoMapComap e).symm
  · intro a p b m hb hm
    exact N.smul_mem (mem_degree.1 hb ν) hm

end ofContent

/-- From modules of `T^lam(ν)` to weight modules. -/
def ofContent : (finiteDimensional.{max u v} (degreePiece P lam ν)).FullSubcategory ⥤
    (grading P lam R Λ).WeightModules x where
  obj N := ⟨inflate N.obj, inflatePiece N.obj, isGradedModule_inflate hx N.obj N.property⟩
  map {M N} f := ⟨(ModuleCat.restrictScalars _).map (ModuleCat.ofHom f.hom.toLinearMap),
    fun p m hm => show f.hom.toLinearMap m ∈ N.obj.piece (p + 0) by
      rw [add_zero]; exact f.hom.map_mem hm⟩

/-- Inflating the component gives the module back. -/
def contentUnitIso : 𝟭 ((grading P lam R Λ).WeightModules x) ≅ toContent hroot hx ⋙ ofContent hx :=
  NatIso.ofComponents (fun M =>
    { hom := ⟨ModuleCat.ofHom (Y := inflate (toContentObj hroot hx M))
          { toFun := fun m => m
            map_add' := fun _ _ => rfl
            map_smul' := fun b m => (single_smul hroot hx M b m).symm },
        fun p m hm => show m ∈ M.piece (p + 0) by rwa [add_zero]⟩
      inv := ⟨ModuleCat.ofHom (X := inflate (toContentObj hroot hx M))
          { toFun := fun m => (m : M.module)
            map_add' := fun _ _ => rfl
            map_smul' := fun b m => single_smul hroot hx M b m },
        fun p m hm => show (m : M.module) ∈ M.piece (p + 0) by rw [add_zero]; exact hm⟩
      hom_inv_id := Tower.Grading.WeightModules.hom_ext rfl
      inv_hom_id := Tower.Grading.WeightModules.hom_ext rfl })
    fun f => Tower.Grading.WeightModules.hom_ext rfl

/-- The component of the inflated module is the module. -/
def contentCounitIso : ofContent (R := R) (Λ := Λ) hx ⋙ toContent (P := P) (lam := lam) hroot hx ≅
    𝟭 _ :=
  NatIso.ofComponents (fun N => ObjectProperty.isoMk _
    { hom :=
        { toLinearMap :=
            { toFun := fun m => (m : N.obj.carrier)
              map_add' := fun _ _ => rfl
              map_smul' := fun a m => congrArg (fun c => c • (show N.obj.carrier from m))
                (Pi.single_eq_same ν a) }
          map_mem := fun h => h }
      inv :=
        { toLinearMap :=
            { toFun := fun m => m
              map_add' := fun _ _ => rfl
              map_smul' := fun a m => (congrArg (fun c => c • (show N.obj.carrier from m))
                (Pi.single_eq_same ν a)).symm }
          map_mem := fun h => h } })
    fun f => rfl

/-- The weight modules of a content are the modules of its algebra. -/
def contentEquivalence : (grading P lam R Λ).WeightModules x ≌
    (finiteDimensional.{max u v} (degreePiece P lam ν)).FullSubcategory :=
  CategoryTheory.Equivalence.mk (toContent hroot hx) (ofContent hx) (contentUnitIso hroot hx)
    (contentCounitIso hroot hx)

instance : (toContent (P := P) (lam := lam) hroot hx).Additive where

instance : Functor.Linear k (toContent (P := P) (lam := lam) hroot hx) where

instance : (contentEquivalence (P := P) (lam := lam) hroot hx).functor.Additive :=
  inferInstanceAs (toContent hroot hx).Additive

instance : Functor.Linear k (contentEquivalence (P := P) (lam := lam) hroot hx).functor :=
  inferInstanceAs (Functor.Linear k (toContent hroot hx))

/-- A weight that is not that of a content has only the zero module. -/
theorem isZero_of_forall_ne (h : ∀ ν, blockWeight R Λ (contentBlock ν) ≠ x)
    (M : (grading P lam R Λ).WeightModules x) : Limits.IsZero M := by
  obtain ⟨y, hy, hM⟩ := M.isGradedModule.hasWeight
  have hz : ∀ m : M.module, m = 0 := fun m => by
    rw [← hM m, show (tower P lam R Λ).block y = 0 from funext fun μ =>
      if_neg fun e => h μ ((congrArg (blockWeight R Λ) e).trans hy), zero_smul]
  refine ⟨fun N => ⟨⟨⟨0⟩, fun f => ?_⟩⟩, fun N => ⟨⟨⟨0⟩, fun f => ?_⟩⟩⟩
  · refine Tower.Grading.WeightModules.hom_ext (ModuleCat.hom_ext (LinearMap.ext fun m => ?_))
    rw [hz m, map_zero, map_zero]
  · exact Tower.Grading.WeightModules.hom_ext
      (ModuleCat.hom_ext (LinearMap.ext fun m => hz _ |>.trans (hz _).symm))

section functors

variable (hA : (tower P lam R Λ).action.IsRepresentation R.toGeneralized P.Q
  (tower P lam R Λ).HasWeight)

/-- The empty path is the shift. -/
def contentShiftIso (hw : x + R.toGeneralized.seqWeight [] = x) (t : ℤ) :
    (contentEquivalence hroot hx).inverse ⋙ (grading P lam R Λ).pathFunctor hA [] hw t ⋙
      (contentEquivalence hroot hx).functor ≅ finiteShiftFunctor t :=
  NatIso.ofComponents (fun N => ObjectProperty.isoMk _
    { hom :=
        { toLinearMap :=
            { toFun := fun m => (m : N.obj.carrier)
              map_add' := fun _ _ => rfl
              map_smul' := fun a m => congrArg (fun c => c • (show N.obj.carrier from m))
                (Pi.single_eq_same ν a) }
          map_mem := fun h => h }
      inv :=
        { toLinearMap :=
            { toFun := fun m => m
              map_add' := fun _ _ => rfl
              map_smul' := fun a m => (congrArg (fun c => c • (show N.obj.carrier from m))
                (Pi.single_eq_same ν a)).symm }
          map_mem := fun h => h } })
    fun f => rfl

variable {x' : X} {i : I} (hx' : blockWeight R Λ (contentBlock (ν + Finsupp.single i 1)) = x')

/-- The elements of the inflated module that the added strand fixes. -/
lemma mem_resSubgroup_inflate (N : GradedLeftModule.{max u v}
    (degreePiece P lam (ν + Finsupp.single i 1))) (m : inflate N) :
    m ∈ (tower P lam R Λ).resSubgroup i (inflate N) ↔
      TensorProductAlgebra.addStrand ν P lam i 1 • inflateVal N m = inflateVal N m := by
  show shift P lam i 1 (ν + Finsupp.single i 1) • inflateVal N m = inflateVal N m ↔ _
  rw [shift_apply_add, Pi.one_apply]

/-- Adding a strand to an element of one component. -/
lemma shift_single_apply (a : TensorProductAlgebra P lam ν) :
    shift P lam i (Pi.single ν a) (ν + Finsupp.single i 1) =
      TensorProductAlgebra.addStrand ν P lam i a := by
  rw [shift_apply_add, Pi.single_eq_same]

/-- `E i` is restriction along the addition of a strand of colour `i`, shifted. -/
def contentStepIso (hw : x' + R.toGeneralized.seqWeight [SignedIndex.pos i] = x) (t : ℤ) :
    (contentEquivalence hroot hx').inverse ⋙
      (grading P lam R Λ).pathFunctor hA [SignedIndex.pos i] hw t ⋙
      (contentEquivalence hroot hx).functor ≅
    finiteRestrictFunctor (TensorProductAlgebra.addStrand ν P lam i)
      (fun _ _ h => TensorProductAlgebra.addStrand_mem_degreePiece ν P lam i h) ⋙
        finiteShiftFunctor t :=
  NatIso.ofComponents (fun N => ObjectProperty.isoMk _
    { hom :=
        { toLinearMap :=
            { toFun := fun m => ⟨((m : (tower P lam R Λ).resSubgroup i (inflate N.obj)).1 :
                  N.obj.carrier), (mem_resSubgroup_inflate N.obj _).1
                    (m : (tower P lam R Λ).resSubgroup i (inflate N.obj)).2⟩
              map_add' := fun _ _ => rfl
              map_smul' := fun a m => Subtype.ext <| congrArg
                (fun c => c • (show N.obj.carrier from
                  (m : (tower P lam R Λ).resSubgroup i (inflate N.obj)).1))
                (shift_single_apply (i := i) a) }
          map_mem := fun h => h }
      inv :=
        { toLinearMap :=
            { toFun := fun m => (⟨(m.1 : N.obj.carrier),
                (mem_resSubgroup_inflate N.obj _).2 m.2⟩ :
                  (tower P lam R Λ).resSubgroup i (inflate N.obj))
              map_add' := fun _ _ => rfl
              map_smul' := fun a m => Subtype.ext <| congrArg
                (fun c => c • (show N.obj.carrier from m.1)) (shift_single_apply (i := i) a).symm }
          map_mem := fun h => h } })
    fun f => rfl

end functors

end Canon.Stendhal.Components

end
