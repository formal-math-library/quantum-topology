import Canon.Lemmas.MainEquivalence.Constants.KoszulFunctor
import Canon.Lemmas.MainEquivalence.FiniteAction.Truncations
import Canon.Lemmas.MainEquivalence.Koszul.CochainMaps
import Canon.Lemmas.MainEquivalence.Koszul.Copies

/-!
# Koszul cohomology of modules on which an algebra acts

A commutative algebra that acts on a module over a ring `D` acts on the cohomology of the Koszul
complex of commuting elements of `D`.  This is the cohomology of the same complex over the algebra.

## Main definition

* `SatakeTheory.MainEquivalence.koszulHomology`: the cohomology of Koszul complexes as a functor.

## Main result

* `SatakeTheory.MainEquivalence.finite_valueModule_koszulHomology`: finiteness over the algebra.
-/

noncomputable section

open CategoryTheory

universe u v u'

namespace CochainComplex

instance {B C : Type*} [Category* B] [Category* C] [Abelian B] [Abelian C] {n : ℕ} {F : B ⥤ C}
    [F.Additive] (u : Fin n → (F ⟶ F)) (h : ∀ i j, u i ≫ u j = u j ≫ u i) :
    (koszulFunctor u h).Additive where
  map_add {M N a b} := by
    have h1 (a : M ⟶ N) (i : Fin n) : (u i).app M ≫ F.map a = F.map a ≫ (u i).app N :=
      ((u i).naturality a).symm
    have h2 {c : F.obj M ⟶ F.obj N} (hc : c = F.map a + F.map b)
        (h' : ∀ i, (u i).app M ≫ c = c ≫ (u i).app N) :
        koszulMap (app_comm h _) (app_comm h _) c h' =
          koszulMap (app_comm h _) (app_comm h _) (F.map a) (h1 a) +
            koszulMap (app_comm h _) (app_comm h _) (F.map b) (h1 b) := by
      subst hc
      exact koszulMap_add _ _ _ _ _ _ _
    exact h2 F.map_add (h1 _)

end CochainComplex

namespace SatakeTheory.MainEquivalence

open Koszul

variable {k A : Type u} {D : Type u'} [CommRing k] [Ring D] [Algebra k D] [CommRing A] {n : ℕ}
  {u : Fin n → D} (hu : ∀ i j, Commute (u i) (u j)) {M : ModuleCat.{v} D} (α : A →+* End M)
  [Module A M] (hα : ∀ a (x : M), (α a).hom x = a • x) {g : Fin n → Module.End A M}
  (hg : ∀ i x, g i x = u i • x) (m : ℤ)

variable (k) in
/-- The cohomology of Koszul complexes as a functor to groups. -/
def koszulHomology : ModuleCat.{v} D ⥤ AddCommGrpCat.{v} :=
  ModuleCat.koszul k u hu ⋙ HomologicalComplex.homologyFunctor _ _ m ⋙ forget₂ _ _

instance : (koszulHomology.{u, v, u'} k hu m).Additive :=
  have : (ModuleCat.koszul.{v} k u hu).Additive :=
    inferInstanceAs (CochainComplex.koszulFunctor _ _).Additive
  inferInstanceAs ((ModuleCat.koszul.{v} k u hu ⋙ HomologicalComplex.homologyFunctor _ _ m) ⋙
    forget₂ _ AddCommGrpCat.{v}).Additive

include hα hg in
/-- **Koszul cohomology of modules on which an algebra acts** is finite if the cohomology of the
cochains is. -/
theorem finite_valueModule_koszulHomology [Module.Finite A (Cohomology g (m + n))] :
    Module.Finite A (valueModule (koszulHomology k hu m) α) := by
  let f (i : Fin n) := (ModuleCat.operatorHom.{v} k (u i)).app M
  have hf (i j : Fin n) : f i ≫ f j = f j ≫ f i :=
    CochainComplex.app_comm (fun i j => ModuleCat.operatorHom_comm (hu i j)) M i j
  let E := homologyEquiv f hf (m := m) rfl
  have h1 (a : Finset (Fin n) → M) : deriv (fun i => (f i).hom) a = deriv g a := by
    funext t
    refine (deriv_apply _ _ _).trans (Eq.trans ?_ (deriv_apply g a t).symm)
    exact Finset.sum_congr rfl fun i _ => congrArg _ (hg i (a (t.erase i))).symm
  have h2 {z : Finset (Fin n) → M} (hz : z ∈ cocycles g (m + n)) :
      z ∈ cocycles (fun i => (f i).hom) (m + n) :=
    mem_cocycles.2 ((mem_cocycles.1 hz).imp_left ((h1 z).trans ·))
  let s (a : A) := (ModuleCat.restrictScalars (algebraMap k D)).map (α a)
  have hs (a : A) (i : Fin n) : f i ≫ s a = s a ≫ f i :=
    ((ModuleCat.operatorHom.{v} k (u i)).naturality (α a)).symm
  have h3 (a : A) (z : cocycles g (m + n)) :
      E.symm (Submodule.Quotient.mk ⟨(a • z).1, h2 (a • z).2⟩) =
        HomologicalComplex.homologyMap (CochainComplex.koszulMap hf hf (s a) (hs a)) m
          (E.symm (Submodule.Quotient.mk ⟨z.1, h2 z.2⟩)) := by
    refine E.injective ((E.apply_symm_apply _).trans ?_)
    refine Eq.trans ?_ (homologyEquiv_homologyMap hf hf rfl (s a) (hs a) _).symm
    refine Eq.trans ?_ (congrArg _ (E.apply_symm_apply _).symm)
    exact congrArg Submodule.Quotient.mk (Subtype.ext (funext fun t => (hα a (z.1 t)).symm))
  let e : Cohomology (fun i => (f i).hom) (m + n) →+ (koszulHomology k hu m).obj M :=
    E.symm.toAddMonoidHom
  let q : cocycles g (m + n) →+ Cohomology (fun i => (f i).hom) (m + n) :=
    { toFun := fun z => Submodule.Quotient.mk ⟨z.1, h2 z.2⟩
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  let φ : cocycles g (m + n) →ₗ[A] valueModule (koszulHomology k hu m) α :=
    { toFun := e.comp q
      map_add' := map_add (e.comp q)
      map_smul' := h3 }
  have h4 : (LinearMap.range (deriv g)).submoduleOf (cocycles g (m + n)) ≤ LinearMap.ker φ := by
    rintro z ⟨c, hc⟩
    have h5 : q z = 0 := (Submodule.Quotient.mk_eq_zero _).2 ⟨c, (h1 c).trans hc⟩
    exact (congrArg e h5).trans (map_zero e)
  refine Module.Finite.of_surjective (Submodule.liftQ _ φ h4) fun x => ?_
  obtain ⟨z, hz⟩ := Submodule.mkQ_surjective _ (E x)
  have h5 : z.1 ∈ cocycles g (m + n) :=
    mem_cocycles.2 ((mem_cocycles.1 z.2).imp_left ((h1 z.1).symm.trans ·))
  exact ⟨Submodule.Quotient.mk ⟨z.1, h5⟩, (congrArg E.symm hz).trans (E.symm_apply_apply x)⟩

end SatakeTheory.MainEquivalence

end
