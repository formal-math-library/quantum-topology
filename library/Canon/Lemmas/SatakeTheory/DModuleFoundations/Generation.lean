import Canon.Lemmas.ClassicalLanglands.DModule.Coherent
import Canon.Lemmas.ClassicalLanglands.TopForm.Transpose

/-!
# Functions and vector fields generate the differential operators

On a smooth scheme over a field of characteristic zero a differential operator is, near every
point, a polynomial in functions and vector fields. So D-modules are the `O_X`-modules with an
action of the vector fields: an `O_X`-linear map that commutes with the vector fields commutes with
the differential operators.

## Main results

* `ClassicalLanglands.exists_restrictOperators_mem_adjoin`: functions and vector fields generate.
* `ClassicalLanglands.exists_forgetAction_map_eq`: maps of D-modules are the linear maps that
  commute with the vector fields.
-/

universe u

noncomputable section

open AlgebraicGeometry CategoryTheory DerivedGeometry Opposite TopologicalSpace

namespace ClassicalLanglands

attribute [local instance] sectionsAlgebra

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))} [Smooth X.hom]

/-- **Functions and vector fields generate the differential operators** of a smooth scheme near
every point. -/
theorem exists_restrictOperators_mem_adjoin {U : X.left.Opens} (P : differentialOperatorsOn X U)
    {x : X.left} (hx : x ∈ U) : ∃ (W : X.left.Opens) (hW : W ≤ U), x ∈ W ∧
      restrictOperators X hW P ∈
        Algebra.adjoin k (Set.range (mulOn X W) ∪ (vectorFields X W : Set _)) := by
  obtain ⟨⟨p, hp⟩, rfl⟩ := (bijective_transposeGraph_fst U).2 P
  obtain ⟨W, hW, hxW, hmem⟩ := (mem_transposeGraph X).1 hp x hx
  refine ⟨W, hW, hxW, ?_⟩
  have h : transposePairs X W ≤
      (Algebra.adjoin k (Set.range (mulOn X W) ∪ (vectorFields X W : Set _))).comap
        (AlgHom.fst k (differentialOperatorsOn X W) (formOperatorsOn X W)ᵐᵒᵖ) := by
    refine Algebra.adjoin_le ?_
    rintro _ (⟨a, rfl⟩ | ⟨θ, rfl⟩)
    · exact Algebra.subset_adjoin (Or.inl ⟨a, rfl⟩)
    · exact Algebra.subset_adjoin (Or.inr θ.2)
  exact h hmem

/-- A map of `O_X`-modules between D-modules on a smooth scheme that commutes with the vector
fields is a map of D-modules. -/
theorem exists_forgetAction_map_eq {M N : SheafOfModules.{u} (differentialOperatorSheaf X)}
    (f : (forgetAction X).obj M ⟶ (forgetAction X).obj N)
    (hf : ∀ (U : X.left.Opens) (θ : vectorFields X U) (s : sectionsModule X M U),
      f.app U (show sectionsModule X M U from θ.1 • s) =
        θ.1 • show sectionsModule X N U from f.app U s) :
    ∃ g : M ⟶ N, (forgetAction X).map g = f := by
  let φ (U : X.left.Opens) : sectionsModule X M U →+ sectionsModule X N U := (f.app U).hom
  have nat {U V : X.left.Opens} (h : V ≤ U) (s : sectionsModule X M U) :
      restrictModule X N h (φ U s) = φ V (restrictModule X M h s) :=
    (ConcreteCategory.congr_hom (f.mapPresheaf.naturality (homOfLE h).op) s).symm
  have gen (W : X.left.Opens) (P : differentialOperatorsOn X W)
      (hP : P ∈ Algebra.adjoin k (Set.range (mulOn X W) ∪ (vectorFields X W : Set _))) :
      ∀ s, φ W (P • s) = P • φ W s := by
    induction hP using Algebra.adjoin_induction with
    | mem P hP =>
      rcases hP with ⟨a, rfl⟩ | hθ
      · exact fun s => f.app_smul a s
      · exact hf W ⟨P, hθ⟩
    | algebraMap r =>
      have e : algebraMap k (differentialOperatorsOn X W) r = mulOn X W (algebraMap k _ r) :=
        Subtype.ext (funext fun V => LinearMap.ext fun b => by
          change r • b = restrictSections X V.2 (algebraMap k Γ(X.left, W) r) * b
          rw [AlgHom.commutes, ← Algebra.smul_def])
      exact fun s => e ▸ f.app_smul (algebraMap k _ r) s
    | add P Q _ _ hP hQ => exact fun s => by rw [add_smul, map_add, hP, hQ, add_smul]
    | mul P Q _ _ hP hQ => exact fun s => by rw [mul_smul, hP, hQ, mul_smul]
  have key (U : X.left.Opens) (P : differentialOperatorsOn X U) (s : sectionsModule X M U) :
      φ U (P • s) = P • φ U s := by
    choose W hW hxW hmem using fun x : U => exists_restrictOperators_mem_adjoin P x.2
    refine TopCat.Sheaf.eq_of_locally_eq'
      (⟨N.val.presheaf, N.isSheaf⟩ : TopCat.Sheaf Ab.{u} X.left.toTopCat)
      W U (fun x => homOfLE (hW x)) (fun x hx => Opens.mem_iSup.2 ⟨⟨x, hx⟩, hxW ⟨x, hx⟩⟩) _ _
      fun x => ?_
    change restrictModule X N (hW x) _ = restrictModule X N (hW x) _
    rw [nat, restrictModule_smul, gen _ _ (hmem x), restrictModule_smul, nat]
  exact ⟨⟨PresheafOfModules.homMk
    { app := fun U => AddCommGrpCat.ofHom (φ U.unop)
      naturality := fun U V i => AddCommGrpCat.hom_ext (AddMonoidHom.ext fun s =>
        (nat i.unop.le s).symm) } fun U => key U.unop⟩, rfl⟩

end ClassicalLanglands
