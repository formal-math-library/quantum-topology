/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.ClassicalLanglands.Koszul.ShortExact
import Canon.Lemmas.MainEquivalence.Constants.HalfExact
import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
import Mathlib.Algebra.Homology.ShortComplex.Linear

/-!
# Koszul complexes over a noetherian ring of constants

Let `D` be an algebra over a noetherian ring `R` and `u` a family of commuting elements of `D`.  The
Koszul complex of `u` on a `D`-module is a complex of `R`-modules.  On a class of noetherian modules
with finite cohomology in one degree this cohomology vanishes if it vanishes for the modules over
the residue fields of `R`.

## Main definitions and results

* `CochainComplex.koszulFunctor`: the Koszul complex as a functor.
* `ModuleCat.exactAt_koszul_of_forall_isMaximal`
-/

noncomputable section

universe v u u'

open CategoryTheory Limits

namespace CochainComplex

section Functor

variable {B C : Type*} [Category* B] [Category* C] [Preadditive C] [HasBinaryBiproducts C]
  [HasZeroObject C] {n : ℕ} {F : B ⥤ C}

omit [HasZeroObject C] in
/-- Equal maps of iterated cones. -/
private theorem iteratedConeMap_congr {L L' : CochainComplex C ℤ} {f : Fin n → (L ⟶ L)}
    {f' : Fin n → (L' ⟶ L')} (h : ∀ i j, f i ≫ f j = f j ≫ f i)
    (h' : ∀ i j, f' i ≫ f' j = f' j ≫ f' i) {a b : L ⟶ L'} (hab : a = b)
    (ha : ∀ i, f i ≫ a = a ≫ f' i) :
    iteratedConeMap n f f' h h' a ha = iteratedConeMap n f f' h h' b (hab ▸ ha) := by
  subst hab
  rfl

omit [Preadditive C] [HasBinaryBiproducts C] [HasZeroObject C] in
/-- The components of commuting endomorphisms of a functor commute. -/
theorem app_comm {u : Fin n → (F ⟶ F)} (h : ∀ i j, u i ≫ u j = u j ≫ u i) (M : B) (i j : Fin n) :
    (u i).app M ≫ (u j).app M = (u j).app M ≫ (u i).app M := by
  rw [← NatTrans.comp_app, h, NatTrans.comp_app]

/-- The Koszul complexes of commuting endomorphisms of a functor. -/
def koszulFunctor (u : Fin n → (F ⟶ F)) (h : ∀ i j, u i ≫ u j = u j ≫ u i) :
    B ⥤ CochainComplex C ℤ where
  obj M := koszulComplex n (fun i => (u i).app M) (app_comm h M)
  map a := koszulMap (app_comm h _) (app_comm h _) (F.map a) fun i => ((u i).naturality a).symm
  map_id M := (iteratedConeMap_congr _ _ ((congrArg _ (F.map_id M)).trans
    (CategoryTheory.Functor.map_id _ _)) _).trans (iteratedConeMap_id n _ _)
  map_comp a b := (iteratedConeMap_congr _ _ ((congrArg _ (F.map_comp a b)).trans
    (CategoryTheory.Functor.map_comp _ _ _)) _).trans
      (iteratedConeMap_comp n _ _ _ _ _ _ _ _ _ _)

end Functor

variable {B C : Type*} [Category* B] [Category* C] [Abelian B] [Abelian C] {n : ℕ} {F : B ⥤ C}
  (u : Fin n → (F ⟶ F)) (h : ∀ i j, u i ≫ u j = u j ≫ u i)

/-- Koszul complexes keep the short exact sequences that the functor keeps. -/
theorem shortExact_koszulFunctor [F.PreservesZeroMorphisms] {S : ShortComplex B}
    (hS : (S.map F).ShortExact) :
    ∃ w, (ShortComplex.mk ((koszulFunctor u h).map S.f) ((koszulFunctor u h).map S.g)
      w).ShortExact :=
  shortExact_koszulMap (app_comm h _) (app_comm h _) (app_comm h _)
    (fun i => ((u i).naturality S.f).symm) (fun i => ((u i).naturality S.g).symm) hS

section Maps

variable {N N' : C} {f : Fin n → (N ⟶ N)} {f' : Fin n → (N' ⟶ N')}
  (hf : ∀ i j, f i ≫ f j = f j ≫ f i) (hf' : ∀ i j, f' i ≫ f' j = f' j ≫ f' i)

/-- The terms of a map of Koszul complexes. -/
theorem koszulMap_f (a : N ⟶ N') (ha : ∀ i, f i ≫ a = a ≫ f' i) (m : ℤ) :
    (koszulMap hf hf' a ha).f m =
      ∑ s, koszulProj n f hf m s ≫ a ≫ koszulIncl n f' hf' m s := by
  rw [← Category.comp_id ((koszulMap hf hf' a ha).f m), ← sum_koszulProj_incl n f' hf' m,
    Preadditive.comp_sum]
  exact Finset.sum_congr rfl fun s _ => by rw [reassoc_of% koszulMap_proj n f f' hf hf' a ha m s]

/-- The map of Koszul complexes of zero. -/
theorem koszulMap_eq_zero {a : N ⟶ N'} (ha : ∀ i, f i ≫ a = a ≫ f' i) (h0 : a = 0) :
    koszulMap hf hf' a ha = 0 := by
  ext m : 1
  rw [koszulMap_f, HomologicalComplex.zero_f, h0]
  exact Finset.sum_eq_zero fun s _ => by rw [zero_comp, comp_zero]

/-- The map of Koszul complexes of a multiplication. -/
theorem koszulMap_eq_smul {R : Type*} [Semiring R] [Linear R C] {a : N ⟶ N}
    (ha : ∀ i, f i ≫ a = a ≫ f i) {r : R} (hr : a = r • 𝟙 N) :
    koszulMap hf hf a ha = r • 𝟙 _ := by
  ext m : 1
  rw [koszulMap_f, HomologicalComplex.smul_f_apply, HomologicalComplex.id_f,
    ← sum_koszulProj_incl n f hf m, Finset.smul_sum, hr]
  exact Finset.sum_congr rfl fun s _ => by simp

end Maps

instance [F.PreservesZeroMorphisms] : (koszulFunctor u h).PreservesZeroMorphisms where
  map_zero M N := koszulMap_eq_zero (app_comm h M) (app_comm h N)
    (fun i => ((u i).naturality 0).symm) (F.map_zero M N)

end CochainComplex

namespace ModuleCat

variable {R : Type u} {D : Type u'} [CommRing R] [Ring D] [Algebra R D] {n : ℕ}

/-- The elements of an algebra act on its modules, linearly over the constants. -/
def operatorHom (R : Type u) [CommRing R] [Algebra R D] (a : D) :
    restrictScalars.{v} (algebraMap R D) ⟶ restrictScalars (algebraMap R D) where
  app M :=
    letI := Module.compHom M (algebraMap R D)
    ofHom (X := M) (Y := M)
      { toFun := fun x => a • x
        map_add' := smul_add a
        map_smul' := fun r x => by
          refine (smul_smul a (algebraMap R D r) x).trans ?_
          rw [← Algebra.commutes, ← smul_smul]
          rfl }
  naturality M N f := by
    ext x
    exact (map_smul f.hom a x).symm

/-- Commuting elements act by commuting maps. -/
theorem operatorHom_comm {a b : D} (h : Commute a b) :
    operatorHom.{v} R a ≫ operatorHom R b = operatorHom R b ≫ operatorHom R a := by
  ext M x
  exact (smul_smul b a (x : M)).trans
    ((congrArg (· • (x : M)) h.symm.eq).trans (smul_smul a b (x : M)).symm)

variable (u : Fin n → D) (hu : ∀ i j, Commute (u i) (u j))

variable (R) in
/-- The Koszul complexes of commuting elements of an algebra, over the constants. -/
def koszul : ModuleCat.{v} D ⥤ CochainComplex (ModuleCat.{v} R) ℤ :=
  CochainComplex.koszulFunctor (fun i => operatorHom R (u i)) fun i j => operatorHom_comm (hu i j)

instance : (koszul.{v} R u hu).PreservesZeroMorphisms :=
  inferInstanceAs (CochainComplex.koszulFunctor _ _).PreservesZeroMorphisms

variable [IsNoetherianRing R] {P : ObjectProperty (ModuleCat.{v} D)} [P.IsClosedUnderSubobjects]
  [P.IsClosedUnderQuotients] (hP : ∀ M : ModuleCat.{v} D, P M → IsNoetherian D M) {l : ℤ}
  (hfin : ∀ M : ModuleCat.{v} D, P M → Module.Finite R (((koszul R u hu).obj M).homology l))

include hP hfin

/-- **Koszul complexes are exact in one degree if they are so over the residue fields** of the
constants. -/
theorem exactAt_koszul_of_forall_isMaximal
    (h0 : ∀ M : ModuleCat.{v} D, P M → ∀ m : Ideal R, m.IsMaximal →
      (∀ r ∈ m, ∀ x : M, algebraMap R D r • x = 0) → ((koszul R u hu).obj M).ExactAt l)
    (M : ModuleCat.{v} D) (hM : P M) : ((koszul R u hu).obj M).ExactAt l := by
  refine (HomologicalComplex.exactAt_iff_isZero_homology _ _).2
    (isZero_obj_of_forall_isMaximal
      (T := koszul R u hu ⋙ HomologicalComplex.homologyFunctor _ _ l) (fun S hS => ?_)
      (fun M r x => ?_) hP hfin (fun M hM m hm h => (h0 M hM m hm h).isZero_homology) M hM)
  · obtain ⟨w, h⟩ := CochainComplex.shortExact_koszulFunctor (F := restrictScalars (algebraMap R D))
      (fun i => operatorHom R (u i)) (fun i j => operatorHom_comm (hu i j)) (S := S)
      { exact := (ShortComplex.moduleCat_exact_iff _).2 fun x hx =>
          (ShortComplex.moduleCat_exact_iff S).1 hS.exact x hx
        mono_f := (mono_iff_injective _).2 hS.moduleCat_injective_f
        epi_g := (epi_iff_surjective _).2 hS.moduleCat_surjective_g }
    exact h.homology_exact₂ l
  · have h1 : (koszul R u hu).map (ofHom (constantEnd D r M)) = r • 𝟙 _ :=
      CochainComplex.koszulMap_eq_smul
        (CochainComplex.app_comm (fun i j => operatorHom_comm (hu i j)) M)
        (fun i => ((operatorHom R (u i)).naturality _).symm) rfl
    have h2 (K : CochainComplex (ModuleCat.{v} R) ℤ) :
        HomologicalComplex.homologyMap (r • 𝟙 K) l = r • 𝟙 (K.homology l) :=
      (ShortComplex.homologyMap_smul
        ((HomologicalComplex.shortComplexFunctor _ _ l).map (𝟙 K)) r).trans
          (congrArg (r • ·) (HomologicalComplex.homologyMap_id K l))
    exact congr($((congrArg (HomologicalComplex.homologyMap · l) h1).trans (h2 _)) x)

end ModuleCat
