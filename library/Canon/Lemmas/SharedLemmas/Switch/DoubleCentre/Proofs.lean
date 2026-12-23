/-
Proof that the central Hopf monad of the representations of a Hopf algebra is given by the
Drinfeld double.
-/
import Canon.CategoryTheory.Monad.CentralHopfMonad.Proofs.Quasitriangular
import Canon.CategoryTheory.Monad.HopfMonad.RMatrixHom
import Canon.CategoryTheory.Monoidal.Center.Right
import Canon.Lemmas.SharedLemmas.Switch.DoubleCentre.CentralIso
import Canon.Lemmas.SharedLemmas.Switch.DoubleCentre.Centre
import Canon.Lemmas.SharedLemmas.Switch.DoubleCentre.FreeCentralizer
import Canon.Lemmas.Hopf.DoubleCenter.InductionBraiding
import Canon.Lemmas.Hopf.DoubleCenter.InductionHopf
import Canon.Lemmas.TensorCat.ModuleAdjoint.RightAction

/-!
# The central Hopf monad of `H`-mod is the Drinfeld double

* `Hopf.DrinfeldDouble.centralHopfMonad_iso_doubleMonad_switched`: the theorem
  `Hopf.DrinfeldDouble.centralHopfMonad_iso_doubleMonad`, proved with the inclusions
  `Hopf.DrinfeldDouble.inrBialgHom` and `Hopf.DrinfeldDouble.dualInclusion` throughout.
-/

universe u

open TensorProduct CategoryTheory MonoidalCategory MonoidalOpposite Hopf Hopf.DrinfeldDouble

variable (k H : Type u) [Field k] [Ring H] [HopfAlgebra k H] [FiniteDimensional k H]

namespace SharedLemmas.DoubleCentre

/-- The right half-braidings of representations of the double give a braided isomorphism with the
centre, compatible with an isomorphism of monads that respects the actions. -/
theorem exists_centre :
    letI : LeftRigidCategory (FDRep k H) := FDRep.rigidCategory.toLeftRigidCategory
    letI := MonoidalOpposite.rightRigidCategory (FDRep k H)
    letI := fdRepBraidedCategory k H
    ∀ (Z : Centralizer (FDRep k H)ᴹᵒᵖ) (s : Z.Structure)
      (e : s.toMonad ≅ (FDRep.inductionMonad (inrBialgHom k H)).mop),
      (∀ M : FDRep k (DrinfeldDouble k H),
        e.hom.app (mop (restrictObj M)) ≫
            ((Monad.comparison (FDRep.induceAdjunction
              (inrBialgHom k H : H →ₐ[k] DrinfeldDouble k H))).obj M).a.mop =
          Z.centerAction ⟨_, rightHalfBraiding M⟩) →
      ∃ (γ : ∀ V, HalfBraiding ((FDRep.restrict
          (inrBialgHom k H : H →ₐ[k] DrinfeldDouble k H) ⋙ mopFunctor _).obj V))
        (hγ : ∀ {V W : FDRep k (DrinfeldDouble k H)} (f : V ⟶ W) (Y : (FDRep k H)ᴹᵒᵖ),
          (FDRep.restrict (inrBialgHom k H : H →ₐ[k] DrinfeldDouble k H) ⋙
              mopFunctor _).map f ▷ Y ≫ ((γ W).β Y).hom =
            ((γ V).β Y).hom ≫ Y ◁ (FDRep.restrict
              (inrBialgHom k H : H →ₐ[k] DrinfeldDouble k H) ⋙ mopFunctor _).map f),
        (∀ (n : ℕ) (b : Module.Basis (Fin n) k H) (V : FDRep k (DrinfeldDouble k H))
            (X : (FDRep k H)ᴹᵒᵖ) (x : X.unmop.V) (v : V.V),
          FDRep.underlyingMap ((γ V).β X).hom.unmop (x ⊗ₜ[k] v) =
            ∑ i, V.ρ (dualInclusion k H (b.coord i)) v ⊗ₜ[k] X.unmop.ρ (b i) x) ∧
        (∀ V : FDRep k (DrinfeldDouble k H),
          e.hom.app ((FDRep.restrict (inrBialgHom k H : H →ₐ[k] DrinfeldDouble k H) ⋙
              mopFunctor _).obj V) ≫
            ((Monad.comparison (FDRep.induceAdjunction
              (inrBialgHom k H : H →ₐ[k] DrinfeldDouble k H))).obj V).a.mop =
            Z.centerAction ⟨_, γ V⟩) ∧
        let F : FDRep k (DrinfeldDouble k H) ⥤ RightCenter (FDRep k H) :=
          MonoidalOpposite.liftToRightCenter
            (FDRep.restrict (inrBialgHom k H : H →ₐ[k] DrinfeldDouble k H)) γ hγ
        (∃ G : RightCenter (FDRep k H) ⥤ FDRep k (DrinfeldDouble k H),
          F ⋙ G = 𝟭 _ ∧ G ⋙ F = 𝟭 _) ∧
        ∃ _ : F.Braided,
          FDRep.underlyingMap (Functor.LaxMonoidal.ε F).unmop.f.unmop = LinearMap.id ∧
          ∀ U V,
            FDRep.underlyingMap (Functor.LaxMonoidal.μ F U V).unmop.f.unmop = LinearMap.id := by
  let : LeftRigidCategory (FDRep k H) := FDRep.rigidCategory.toLeftRigidCategory
  let := MonoidalOpposite.rightRigidCategory (FDRep k H)
  let := fdRepBraidedCategory k H
  intro Z s e hea
  exact ⟨centreBraiding, centreBraiding_natural, centreBraiding_apply, hea,
    exists_centreFunctor_inverse, exists_centreFunctor_braided⟩

/-- The isomorphism with induction, with the braided isomorphism of the centre, for one structure
on one centralizer. Like `exists_centre` it stands apart to keep each kernel check small. -/
theorem exists_iso_centre :
    letI : LeftRigidCategory (FDRep k H) := FDRep.rigidCategory.toLeftRigidCategory
    letI := MonoidalOpposite.rightRigidCategory (FDRep k H)
    letI := fdRepBraidedCategory k H
    ∀ (Z : Centralizer (FDRep k H)ᴹᵒᵖ) (s : Z.Structure), ∃ (_ : s.toMonad.IsHopfMonad)
      (e : s.toMonad ≅ (FDRep.inductionMonad (inrBialgHom k H)).mop),
      s.toMonad.IsRMatrix s.rMatrix ∧
      Monad.IsQuasitriangularHom e.hom s.rMatrix
        (fun X Y => (FDRep.inducedRMatrix (inrBialgHom k H) (isUniversalRMatrix_rMatrix k H)
          Y.unmop X.unmop).mop) ∧
      ∃ (γ : ∀ V, HalfBraiding ((FDRep.restrict
          (inrBialgHom k H : H →ₐ[k] DrinfeldDouble k H) ⋙ mopFunctor _).obj V))
        (hγ : ∀ {V W : FDRep k (DrinfeldDouble k H)} (f : V ⟶ W) (Y : (FDRep k H)ᴹᵒᵖ),
          (FDRep.restrict (inrBialgHom k H : H →ₐ[k] DrinfeldDouble k H) ⋙
              mopFunctor _).map f ▷ Y ≫ ((γ W).β Y).hom =
            ((γ V).β Y).hom ≫ Y ◁ (FDRep.restrict
              (inrBialgHom k H : H →ₐ[k] DrinfeldDouble k H) ⋙ mopFunctor _).map f),
        (∀ (n : ℕ) (b : Module.Basis (Fin n) k H) (V : FDRep k (DrinfeldDouble k H))
            (X : (FDRep k H)ᴹᵒᵖ) (x : X.unmop.V) (v : V.V),
          FDRep.underlyingMap ((γ V).β X).hom.unmop (x ⊗ₜ[k] v) =
            ∑ i, V.ρ (dualInclusion k H (b.coord i)) v ⊗ₜ[k] X.unmop.ρ (b i) x) ∧
        (∀ V : FDRep k (DrinfeldDouble k H),
          e.hom.app ((FDRep.restrict (inrBialgHom k H : H →ₐ[k] DrinfeldDouble k H) ⋙
              mopFunctor _).obj V) ≫
            ((Monad.comparison (FDRep.induceAdjunction
              (inrBialgHom k H : H →ₐ[k] DrinfeldDouble k H))).obj V).a.mop =
            Z.centerAction ⟨_, γ V⟩) ∧
        let F : FDRep k (DrinfeldDouble k H) ⥤ RightCenter (FDRep k H) :=
          MonoidalOpposite.liftToRightCenter
            (FDRep.restrict (inrBialgHom k H : H →ₐ[k] DrinfeldDouble k H)) γ hγ
        (∃ G : RightCenter (FDRep k H) ⥤ FDRep k (DrinfeldDouble k H),
          F ⋙ G = 𝟭 _ ∧ G ⋙ F = 𝟭 _) ∧
        ∃ _ : F.Braided,
          FDRep.underlyingMap (Functor.LaxMonoidal.ε F).unmop.f.unmop = LinearMap.id ∧
          ∀ U V,
            FDRep.underlyingMap (Functor.LaxMonoidal.μ F U V).unmop.f.unmop = LinearMap.id := by
  let : LeftRigidCategory (FDRep k H) := FDRep.rigidCategory.toLeftRigidCategory
  let := MonoidalOpposite.rightRigidCategory (FDRep k H)
  let := fdRepBraidedCategory k H
  let := TensorCat.leftRigidCategoryMop (FDRep k H)
  let : RigidCategory (FDRep k H)ᴹᵒᵖ := {}
  intro Z s
  have := s.isHopfMonad
  obtain ⟨e, he, heR, hea⟩ := exists_iso_inductionMonad s
  exact ⟨s.isHopfMonad, e, s.isRMatrix, ⟨he, heR⟩, exists_centre k H Z s e hea⟩

end SharedLemmas.DoubleCentre

namespace Hopf.DrinfeldDouble

open SharedLemmas.DoubleCentre

/-- The central Hopf monad of `H`-mod is `D(H) ⊗_H -`.

Route: the universal property of the coends is that of induction along `H → D(H)`
(`SharedLemmas.DoubleCentre.freeCoends`, `SharedLemmas.DoubleCentre.nonempty_centralizer`): right
half-braidings `∑ eⁱ v ⊗ eᵢ x` identify `D(H)`-mod with the centre
(`SharedLemmas.DoubleCentre.exists_centreFunctor_inverse`,
`SharedLemmas.DoubleCentre.exists_centreFunctor_braided`). The general theorems on centralizers give
the structure, its uniqueness and its R-matrix
(`Centralizer.exists_unique_structure_isHopfMonad_proved`, `Centralizer.Structure.isRMatrix`), and
the comparison of the two families of coends gives the isomorphism of quasitriangular Hopf monads
(`SharedLemmas.DoubleCentre.exists_iso_inductionMonad`).
Departures: the coend is not computed as `H* ⊗ X` from a coend formula for comodules but by
this universal property, and that `D(H) ⊗_H -` is a quasitriangular Hopf monad with
`D(H)`-mod as its modules is proved from the induction adjunction
(`Hopf.FDRep.inductionMonad_isHopfMonad`, `Hopf.FDRep.isRMatrix_inducedRMatrix`,
`Hopf.FDRep.exists_comparison_braided`). -/
theorem centralHopfMonad_iso_doubleMonad_switched :
    letI : LeftRigidCategory (FDRep k H) := FDRep.rigidCategory.toLeftRigidCategory
    letI := MonoidalOpposite.rightRigidCategory (FDRep k H)
    letI := fdRepBraidedCategory k H
    Nonempty (Centralizer (FDRep k H)ᴹᵒᵖ) ∧
    (∃ _ : (doubleMonad k H).IsHopfMonad,
      (doubleMonad k H).IsRMatrix
        (FDRep.inducedRMatrix (inrBialgHom k H) (isUniversalRMatrix_rMatrix k H)) ∧
      letI := Monad.Algebra.monoidalCategory (T := doubleMonad k H)
      ∃ b : BraidedCategory (doubleMonad k H).Algebra,
        (∀ M N : (doubleMonad k H).Algebra,
          (b.braiding M N).hom.f =
            FDRep.inducedRMatrix (inrBialgHom k H) (isUniversalRMatrix_rMatrix k H) M.A N.A ≫
              (N.a ⊗ₘ M.a)) ∧
        letI := b
        let K : FDRep k (DrinfeldDouble k H) ⥤ (doubleMonad k H).Algebra := Monad.comparison
          (FDRep.induceAdjunction (inrBialgHom k H : H →ₐ[k] DrinfeldDouble k H))
        (∃ G : (doubleMonad k H).Algebra ⥤ FDRep k (DrinfeldDouble k H),
          K ⋙ G = 𝟭 _ ∧ G ⋙ K = 𝟭 _) ∧
        ∃ _ : K.Braided,
          FDRep.underlyingMap (Functor.LaxMonoidal.ε K).f = LinearMap.id ∧
          ∀ U V, FDRep.underlyingMap (Functor.LaxMonoidal.μ K U V).f = LinearMap.id) ∧
    ∀ Z : Centralizer (FDRep k H)ᴹᵒᵖ, Nonempty (Unique Z.Structure) ∧
      ∀ s : Z.Structure, ∃ (_ : s.toMonad.IsHopfMonad)
        (e : s.toMonad ≅ (doubleMonad k H).mop),
        s.toMonad.IsRMatrix s.rMatrix ∧
        Monad.IsQuasitriangularHom e.hom s.rMatrix
          (fun X Y => (FDRep.inducedRMatrix (inrBialgHom k H) (isUniversalRMatrix_rMatrix k H)
            Y.unmop X.unmop).mop) ∧
        ∃ (γ : ∀ V, HalfBraiding ((FDRep.restrict
            (inrBialgHom k H : H →ₐ[k] DrinfeldDouble k H) ⋙ mopFunctor _).obj V))
          (hγ : ∀ {V W : FDRep k (DrinfeldDouble k H)} (f : V ⟶ W) (Y : (FDRep k H)ᴹᵒᵖ),
            (FDRep.restrict (inrBialgHom k H : H →ₐ[k] DrinfeldDouble k H) ⋙
                mopFunctor _).map f ▷ Y ≫ ((γ W).β Y).hom =
              ((γ V).β Y).hom ≫ Y ◁ (FDRep.restrict
                (inrBialgHom k H : H →ₐ[k] DrinfeldDouble k H) ⋙ mopFunctor _).map f),
          (∀ (n : ℕ) (b : Module.Basis (Fin n) k H) (V : FDRep k (DrinfeldDouble k H))
              (X : (FDRep k H)ᴹᵒᵖ) (x : X.unmop.V) (v : V.V),
            FDRep.underlyingMap ((γ V).β X).hom.unmop (x ⊗ₜ[k] v) =
              ∑ i, V.ρ (dualInclusion k H (b.coord i)) v ⊗ₜ[k] X.unmop.ρ (b i) x) ∧
          (∀ V : FDRep k (DrinfeldDouble k H),
            e.hom.app ((FDRep.restrict (inrBialgHom k H : H →ₐ[k] DrinfeldDouble k H) ⋙
                mopFunctor _).obj V) ≫
              ((Monad.comparison (FDRep.induceAdjunction
                (inrBialgHom k H : H →ₐ[k] DrinfeldDouble k H))).obj V).a.mop =
              Z.centerAction ⟨_, γ V⟩) ∧
          let F : FDRep k (DrinfeldDouble k H) ⥤ RightCenter (FDRep k H) :=
            MonoidalOpposite.liftToRightCenter
              (FDRep.restrict (inrBialgHom k H : H →ₐ[k] DrinfeldDouble k H)) γ hγ
          (∃ G : RightCenter (FDRep k H) ⥤ FDRep k (DrinfeldDouble k H),
            F ⋙ G = 𝟭 _ ∧ G ⋙ F = 𝟭 _) ∧
          ∃ _ : F.Braided,
            FDRep.underlyingMap (Functor.LaxMonoidal.ε F).unmop.f.unmop = LinearMap.id ∧
            ∀ U V,
              FDRep.underlyingMap (Functor.LaxMonoidal.μ F U V).unmop.f.unmop = LinearMap.id := by
  let : LeftRigidCategory (FDRep k H) := FDRep.rigidCategory.toLeftRigidCategory
  let := MonoidalOpposite.rightRigidCategory (FDRep k H)
  let := fdRepBraidedCategory k H
  let := TensorCat.leftRigidCategoryMop (FDRep k H)
  let : RigidCategory (FDRep k H)ᴹᵒᵖ := {}
  refine ⟨nonempty_centralizer k H, ?_, fun Z => ?_⟩
  · have := FDRep.inductionMonad_isHopfMonad (inrBialgHom k H)
    refine ⟨this, FDRep.isRMatrix_inducedRMatrix (inrBialgHom k H)
      (isUniversalRMatrix_rMatrix k H), FDRep.algebraBraided (isUniversalRMatrix_rMatrix k H),
      FDRep.algebraBraided_braiding (isUniversalRMatrix_rMatrix k H),
      ⟨FDRep.algebraToRep (inrBialgHom k H),
        FDRep.comparison_algebraToRep (inrBialgHom k H),
        FDRep.algebraToRep_comparison (inrBialgHom k H)⟩,
      FDRep.exists_comparison_braided (isUniversalRMatrix_rMatrix k H)⟩
  · exact ⟨(Centralizer.exists_unique_structure_isHopfMonad_proved.{0, 0} Z).2.1,
      exists_iso_centre k H Z⟩

end Hopf.DrinfeldDouble
