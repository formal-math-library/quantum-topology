import Canon.Lemmas.StatementNotions.EtaleCohomology.Covers.Neighbourhood
import Canon.Lemmas.StatementNotions.EtaleCohomology.StrictlyLocal.Basic
import Mathlib.Algebra.Category.Ring.FinitePresentation
import Mathlib.CategoryTheory.ObjectProperty.Ind
import Mathlib.RingTheory.Smooth.NoetherianDescent

/-!
# Germs of functions on étale neighbourhoods

The filtered colimit of the étale neighbourhoods of an `R`-algebra `X` is an `R`-algebra `germs X`
with a local homomorphism to `X`. If `X` has étale sections, so has `germs X`.
-/

universe u

open CategoryTheory Limits TensorProduct

namespace StatementNotions.EtaleCohomology

/-- Two ring homomorphisms that agree on `A` give one on the tensor product over `A`. -/
lemma exists_ringHom_tensorProduct {A B C D : Type*} [CommRing A] [CommRing B] [CommRing C]
    [CommRing D] [Algebra A B] [Algebra A C] (f : B →+* D) (g : C →+* D)
    (h : f.comp (algebraMap A B) = g.comp (algebraMap A C)) :
    ∃ φ : B ⊗[A] C →+* D, (∀ b, φ (b ⊗ₜ 1) = f b) ∧ ∀ c, φ (1 ⊗ₜ c) = g c := by
  let _ : Algebra A D := (g.comp (algebraMap A C)).toAlgebra
  let φ : B ⊗[A] C →ₐ[A] D := Algebra.TensorProduct.lift ⟨f, fun a ↦ DFunLike.congr_fun h a⟩
    ⟨g, fun _ ↦ rfl⟩ fun _ _ ↦ .all _ _
  exact ⟨φ, fun b ↦ by simp [φ], fun c ↦ by simp [φ]⟩

variable {R : Type u} [CommRing R]

instance : PreservesFilteredColimits (forget (CommAlgCat.{u} R)) := by
  have : PreservesFilteredColimits ((commAlgCatEquivUnder (.of R)).functor ⋙
      Under.forget (CommRingCat.of R) ⋙ forget CommRingCat.{u}) := inferInstance
  exact this

instance {J : Type*} [Category* J] [IsFiltered J] :
    PreservesColimitsOfShape J (forget₂ (CommAlgCat.{u} R) CommRingCat.{u}) := by
  have : PreservesColimitsOfShape J ((commAlgCatEquivUnder (.of R)).functor ⋙
      Under.forget (CommRingCat.of R)) := inferInstance
  exact this

/-- A homomorphism from a finitely presented algebra to a filtered colimit of algebras comes from
one of them. -/
lemma exists_comp_eq_of_isColimit {J : Type*} [Category* J] [IsFiltered J]
    [PreservesColimitsOfShape J (forget CommRingCat.{u})] {F : J ⥤ CommAlgCat.{u} R} {c : Cocone F}
    (hc : IsColimit c) {Z : Type u} [CommRing Z] [Algebra R Z] [Algebra.FinitePresentation R Z]
    (g : Z →ₐ[R] c.pt) :
    ∃ (j : J) (f : Z →ₐ[R] F.obj j), (c.ι.app j).hom.comp f = g := by
  obtain ⟨j, f, hf, hf'⟩ := RingHom.EssFiniteType.exists_eq_comp_ι_app_of_isColimit (.of R)
    (F ⋙ forget₂ (CommAlgCat.{u} R) CommRingCat.{u})
    { app j := CommRingCat.ofHom (algebraMap R (F.obj j))
      naturality i j h := by
        ext x
        exact ((F.map h).hom.commutes x).symm }
    (S := .of Z) (CommRingCat.ofHom (algebraMap R Z))
    ((forget₂ (CommAlgCat.{u} R) CommRingCat.{u}).mapCocone c) (isColimitOfPreserves _ hc)
    (RingHom.finitePresentation_algebraMap.2 ‹_›) (CommRingCat.ofHom g.toRingHom) fun j ↦ by
      ext x
      exact (g.commutes x).trans ((c.ι.app j).hom.commutes x).symm
  exact ⟨j, ⟨f.hom, fun x ↦ ConcreteCategory.congr_hom hf x⟩, by
    ext x
    exact (ConcreteCategory.congr_hom hf' x).symm⟩

variable (X : CommAlgCat.{u} R)

instance : HasColimitsOfShape (Neighbourhood X) (CommAlgCat.{u} R) :=
  hasColimitsOfShape_of_equivalence (equivSmallModel.{u} _).symm

instance {C D : Type*} [Category* C] [Category* D] (F : C ⥤ D)
    [PreservesFilteredColimitsOfSize.{u, u} F] : PreservesColimitsOfShape (Neighbourhood X) F :=
  have := IsFiltered.of_equivalence (equivSmallModel.{u} (Neighbourhood X))
  preservesColimitsOfShape_of_equiv (equivSmallModel.{u} _).symm F

/-- The étale neighbourhoods of `X` as a diagram of algebras. -/
abbrev Neighbourhood.diagram : Neighbourhood X ⥤ CommAlgCat.{u} R :=
  CostructuredArrow.proj _ _ ⋙ (etaleAlgebras R).ι

/-- The homomorphisms of the étale neighbourhoods to `X`. -/
def Neighbourhood.cocone : Cocone (Neighbourhood.diagram X) where
  pt := X
  ι :=
    { app N := N.hom
      naturality _ _ f := (CostructuredArrow.w f).trans (Category.comp_id _).symm }

/-- The ring of germs at `X` of functions on étale neighbourhoods. -/
noncomputable def germs : CommAlgCat.{u} R := colimit (Neighbourhood.diagram X)

namespace germs

variable {X}

/-- The germ of a function. -/
noncomputable def ι (N : Neighbourhood X) : N.left.obj →ₐ[R] germs X :=
  (colimit.ι (Neighbourhood.diagram X) N).hom

lemma ι_comp {N N' : Neighbourhood X} (f : N ⟶ N') : (ι N').comp f.left.hom.hom = ι N :=
  congr_arg CommAlgCat.Hom.hom (colimit.w (Neighbourhood.diagram X) f)

lemma exists_rep (x : germs X) : ∃ (N : Neighbourhood X) (y : N.left.obj), ι N y = x :=
  Concrete.colimit_exists_rep (Neighbourhood.diagram X) x

variable (X) in
/-- The value of a germ. -/
noncomputable def eval : germs X →ₐ[R] X :=
  (colimit.desc _ (Neighbourhood.cocone X)).hom

lemma eval_comp_ι (N : Neighbourhood X) : (eval X).comp (ι N) = N.hom.hom :=
  congr_arg CommAlgCat.Hom.hom (colimit.ι_desc (Neighbourhood.cocone X) N)

lemma eval_ι (N : Neighbourhood X) (x : N.left.obj) : eval X (ι N x) = N.hom.hom x :=
  DFunLike.congr_fun (eval_comp_ι N) x

instance : IsLocalHom (eval X) where
  map_nonunit x hx := by
    obtain ⟨N, y, rfl⟩ := exists_rep x
    rw [eval_ι] at hx
    obtain ⟨φ, hφ⟩ := N.exists_away hx
    rw [← ι_comp (Neighbourhood.homOf _ hφ)]
    exact (IsLocalization.Away.algebraMap_isUnit (S := Localization.Away y) y).map (ι (.of φ))

/-- A homomorphism from a finitely presented algebra to the ring of germs comes from an étale
neighbourhood. -/
lemma exists_comp_eq {Z : Type u} [CommRing Z] [Algebra R Z] [Algebra.FinitePresentation R Z]
    (g : Z →ₐ[R] germs X) :
    ∃ (N : Neighbourhood X) (f : Z →ₐ[R] N.left.obj), (ι N).comp f = g :=
  exists_comp_eq_of_isColimit (colimit.isColimit (Neighbourhood.diagram X)) g

/-- The ring of germs has étale sections if the algebra does at which they are taken. -/
instance [HasEtaleSections X] : HasEtaleSections (germs X) where
  nonempty_algHom E _ _ _ _ := by
    let _ : Algebra (germs X) X := (eval X).toAlgebra
    obtain ⟨σ⟩ := HasEtaleSections.nonempty_algHom (C := X) (X ⊗[germs X] E)
    let φ : E →ₐ[germs X] X := (σ.restrictScalars _).comp Algebra.TensorProduct.includeRight
    obtain ⟨A, B, _, _, hA, _, ⟨e⟩⟩ := Algebra.Etale.exists_subalgebra_fg ℤ (germs X) E
    have : Algebra.FinitePresentation ℤ A :=
      .of_finiteType.1 ((Subalgebra.fg_iff_finiteType A).1 hA)
    obtain ⟨N, f, hf⟩ := exists_comp_eq
      (Algebra.TensorProduct.lift (Algebra.ofId R (germs X)) A.val fun _ _ ↦ .all _ _)
    let _ : Algebra A N.left.obj := (f.toRingHom.comp
      (Algebra.TensorProduct.includeRight : A →ₐ[ℤ] R ⊗[ℤ] A).toRingHom).toAlgebra
    have hN (a : A) : ι N (algebraMap A N.left.obj a) = a := by
      refine (DFunLike.congr_fun hf _).trans ?_
      simp
    let j : B →+* E := (e.symm.toRingHom.comp
      (Algebra.TensorProduct.includeRight : B →ₐ[A] germs X ⊗[A] B).toRingHom)
    have hj (a : A) : j (algebraMap A B a) = algebraMap (germs X) E a := by
      refine (congr_arg e.symm (Algebra.TensorProduct.includeRight.commutes a)).trans ?_
      exact e.symm.commutes a
    obtain ⟨ψ, hψ, hψ'⟩ := exists_ringHom_tensorProduct (A := A) (B := N.left.obj)
      N.hom.hom.toRingHom
      (φ.toRingHom.comp j) (by
        ext a
        refine Eq.trans ?_ (congr_arg φ (hj a)).symm
        rw [φ.commutes]
        refine (eval_ι N _).symm.trans ?_
        rw [hN]
        rfl)
    have : Algebra.Etale R (N.left.obj ⊗[A] B) := .comp R N.left.obj _
    let N' : Neighbourhood X := .of (E := N.left.obj ⊗[A] B)
      ⟨ψ, fun r ↦ (hψ _).trans (N.hom.hom.commutes r)⟩
    let h : N ⟶ N' := Neighbourhood.homOf (IsScalarTower.toAlgHom R N.left.obj _) (by
      ext x
      exact hψ x)
    obtain ⟨s, hs, hs'⟩ := exists_ringHom_tensorProduct (A := A) (RingHom.id (germs X))
      ((ι N').toRingHom.comp
        (Algebra.TensorProduct.includeRight : B →ₐ[A] N.left.obj ⊗[A] B).toRingHom) (by
        ext a
        refine (hN a).symm.trans ((DFunLike.congr_fun (ι_comp h) _).symm.trans ?_)
        exact congr_arg (ι N') (Algebra.TensorProduct.includeRight.commutes a).symm)
    exact ⟨(AlgHom.mk s hs).comp e.toAlgHom⟩

end germs

end StatementNotions.EtaleCohomology
