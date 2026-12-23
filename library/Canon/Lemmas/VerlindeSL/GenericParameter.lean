/-
The comodules of `O_q(SL_n)` at a generic parameter: all are tilting and no non-zero morphism
is negligible.
-/
import Canon.Lemmas.VerlindeSL.Rigid
import Canon.Lemmas.KazhdanWenzl.IsTensor
import Canon.Lemmas.KazhdanWenzl.WordSemisimple
import Canon.Lemmas.Hecke.Seminormal.AdmissibleField
import Canon.Lemmas.TensorCat.SplitSimple
import Canon.Lemmas.TensorCat.SemisimpleSplitEpi

/-!
# The Verlinde category at a generic parameter

Let `q` be a unit of `ℂ` such that `q ^ 2` is admissible, for instance `q` not a root of unity.

* `VerlindeSL.tilting_of_admissible`: every finite-dimensional comodule of `O_q(SL_n)` is
  tilting. The category of comodules is semisimple and each simple comodule is a retract of a
  comodule of words.
* `VerlindeSL.eq_zero_of_mem_negligibleIdeal_of_admissible`: a negligible morphism is zero. For
  a non-zero `f : X ⟶ Y` the map `Y' ⊗ X ⟶ 𝟙` obtained from `f` by the evaluation of a dual
  `Y'` of `Y` is non-zero, so it is an epimorphism onto a simple object and has a section in
  the semisimple category of comodules, whence the identity of the unit would be negligible.
-/

universe w v u

open CategoryTheory MonoidalCategory

namespace TensorCat

/-- A morphism `f : X ⟶ Y` vanishes when its composite with the evaluation of a right dual `Y'`
of `Y`, the map `Y' ⊗ X ⟶ 𝟙`, vanishes. -/
theorem eq_zero_of_whiskerLeft_comp_evaluation_eq_zero {C : Type u} [Category.{v} C]
    [Preadditive C] [MonoidalCategory C] [MonoidalPreadditive C] {X Y Y' : C}
    [ExactPairing Y Y'] {f : X ⟶ Y} (h : Y' ◁ f ≫ ε_ Y Y' = 0) : f = 0 := by
  have key : (λ_ X).inv ≫ η_ Y Y' ▷ X ≫ (α_ Y Y' X).hom ≫ Y ◁ (Y' ◁ f ≫ ε_ Y Y') ≫
      (ρ_ Y).hom = f := by
    rw [whiskerLeft_comp, Category.assoc, ← associator_naturality_right_assoc,
      ← whisker_exchange_assoc, ExactPairing.evaluation_coevaluation_assoc]
    monoidal
  rw [← key, h, MonoidalPreadditive.whiskerLeft_zero]
  simp

/-- In a semisimple tensor category, the composite of a non-zero morphism `f : X ⟶ Y` with the
evaluation of a right dual `Y'` of `Y` has a section `𝟙 ⟶ Y' ⊗ X`. -/
theorem exists_section_whiskerLeft_comp_evaluation (k : Type w) [Field k] {C : Type u}
    [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C] [IsTensor k C]
    [IsSemisimple C] {X Y Y' : C} [ExactPairing Y Y'] {f : X ⟶ Y} (hf : f ≠ 0) :
    ∃ s : 𝟙_ C ⟶ Y' ⊗ X, s ≫ Y' ◁ f ≫ ε_ Y Y' = 𝟙 (𝟙_ C) := by
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := C)
  have hs : Simple (𝟙_ C) := simple_unit_of_isSemisimple k
  obtain ⟨a, ha⟩ := IsLocallyFinite.abelian (k := k) (C := C)
  subst ha
  have := epi_of_nonzero_to_simple
    fun h => hf (eq_zero_of_whiskerLeft_comp_evaluation_eq_zero (Y' := Y') h)
  obtain ⟨s, hs⟩ := CategoryTheory.Semisimple.exists_section_of_epi
    (fun X : C => IsSemisimple.isSemisimpleObject X) (Y' ◁ f ≫ ε_ Y Y')
  exact ⟨s, hs⟩

end TensorCat

namespace VerlindeSL

open QuantumGroup

variable {q : ℂˣ} {n : ℕ}

/-- When `q ^ 2` is admissible, every finite-dimensional comodule of `O_q(SL_n)` is tilting: it
is a direct sum of simple comodules, each a retract of a comodule of words. -/
theorem tilting_of_admissible (ht : HeckeAlgebraB.ContentRep.Admissible (q ^ 2))
    (X : FDComod ℂ (OqSL ℂ q n).1) : tilting q n X := by
  have := OqSL.isSemisimple_fdComod q n ht
  obtain ⟨m, S, b, hS, ⟨hb⟩, ⟨e⟩⟩ := TensorCat.IsSemisimple.isSemisimpleObject X
  have hT (i : Fin m) : tilting q n (S i) := by
    have := hS i
    obtain ⟨l, j, r, hjr⟩ := OqSL.exists_retract_wordComodule q n ht (S i)
    exact tilting_of_retract ⟨j, r, hjr⟩ (tilting_wordComodule q n l)
  have : Limits.HasFiniteBiproducts (tilting q n).FullSubcategory :=
    hasFiniteBiproducts_of_hasBinaryBiproducts
  let T : Fin m → (tilting q n).FullSubcategory := fun i => ⟨S i, hT i⟩
  refine tilting_of_retract (Y := (⨁ T).obj)
    ⟨∑ i, e.hom ≫ b.π i ≫ (Limits.biproduct.ι T i).hom,
      ∑ i, (Limits.biproduct.π T i).hom ≫ b.ι i ≫ e.inv, ?_⟩ (⨁ T).property
  have hij (i j : Fin m) : (Limits.biproduct.ι T i).hom ≫ (Limits.biproduct.π T j).hom =
      (if h : i = j then eqToHom (congrArg T h) else 0 : T i ⟶ T j).hom := by
    rw [← Limits.biproduct.ι_π]
    rfl
  classical
  simp only [Preadditive.sum_comp, Preadditive.comp_sum, Category.assoc, reassoc_of% hij]
  have htot : ∑ i, b.π i ≫ b.ι i = 𝟙 b.pt := Limits.IsBilimit.total hb
  calc _ = e.hom ≫ (∑ i, b.π i ≫ b.ι i) ≫ e.inv := by
        rw [Preadditive.sum_comp, Preadditive.comp_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_eq_single i (fun j _ hj => by rw [dif_neg hj]; simp) (by simp)]
        simp
    _ = 𝟙 X := by rw [htot]; simp

/-- When `q ^ 2` is admissible, a negligible morphism of tilting comodules is zero. -/
theorem eq_zero_of_mem_negligibleIdeal_of_admissible
    (ht : HeckeAlgebraB.ContentRep.Admissible (q ^ 2)) {X Y : (tilting q n).FullSubcategory}
    {f : X ⟶ Y} (hf : f ∈ (negligibleIdeal q n).hom X Y) : f = 0 := by
  by_contra h0
  have := OqSL.isSemisimple_fdComod q n ht
  have hT := OqSL.isTensor q n
  obtain ⟨R⟩ := hT.rigid
  let Y' : (tilting q n).FullSubcategory := ⟨(Y.obj)ᘁ, tilting_of_admissible ht _⟩
  obtain ⟨s, hs⟩ := TensorCat.exists_section_whiskerLeft_comp_evaluation ℂ
    (Y' := (Y.obj)ᘁ) (f := f.hom) fun h => h0 (ObjectProperty.hom_ext _ h)
  let ev : Y' ⊗ Y ⟶ 𝟙_ _ := ObjectProperty.homMk (ε_ Y.obj (Y.obj)ᘁ)
  have hmem : Y' ◁ f ≫ ev ∈ (negligibleIdeal q n).hom (Y' ⊗ X) (𝟙_ _) := by
    refine ((negligibleIdeal q n).comp_mem ?_ ev 0).2
    rw [← id_tensorHom]
    exact ((negligibleIdeal q n).tensor_mem hf (𝟙 Y')).2
  have h := tiltingTrace_comp_eq_zero_of_mem hmem (ObjectProperty.homMk s)
  rw [tiltingTrace_comp_comm] at h
  have e : (ObjectProperty.homMk s : 𝟙_ _ ⟶ Y' ⊗ X) ≫ Y' ◁ f ≫ ev =
      𝟙 (𝟙_ (tilting q n).FullSubcategory) := ObjectProperty.hom_ext _ hs
  rw [e, tiltingTrace_id_unit] at h
  exact one_ne_zero h

/-- When `q` is not a root of unity, every finite-dimensional comodule of `O_q(SL_n)` is
tilting. -/
theorem tilting_of_not_isOfFinOrder (hq : ¬ IsOfFinOrder q)
    (X : FDComod ℂ (OqSL ℂ q n).1) : tilting q n X :=
  tilting_of_admissible (HeckeAlgebraB.ContentRep.admissible_sq_of_not_isOfFinOrder q hq) X

/-- When `q` is not a root of unity, no non-zero morphism of comodules is negligible. -/
theorem mem_negligibleIdeal_iff_eq_zero_of_not_isOfFinOrder (hq : ¬ IsOfFinOrder q)
    {X Y : (tilting q n).FullSubcategory} {f : X ⟶ Y} :
    f ∈ (negligibleIdeal q n).hom X Y ↔ f = 0 :=
  ⟨eq_zero_of_mem_negligibleIdeal_of_admissible
    (HeckeAlgebraB.ContentRep.admissible_sq_of_not_isOfFinOrder q hq),
    fun h => h ▸ ((negligibleIdeal q n).hom X Y).zero_mem⟩

end VerlindeSL
