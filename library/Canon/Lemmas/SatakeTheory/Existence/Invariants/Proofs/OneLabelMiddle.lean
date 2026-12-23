import Canon.DerivedGeometry.PrestackProduct
import Canon.Lemmas.SatakeTheory.Existence.Invariants.OneClassPullback
import Canon.Lemmas.SatakeTheory.Existence.Middle.Proofs.MiddlePushes
import Canon.Lemmas.SatakeTheory.Existence.Representations.OneLabelChains

/-!
# The middle space over one label

Over an operation whose output is one label of Hecke kind, a point of the middle space is a point of
the local Hecke space with a point of `W`, so this prestack is the product of the two.

## Main definitions and results

* `SatakeTheory.oneLabelValue`: the point of `W`.
* `SatakeTheory.exists_iso_prod_middle`: the product.
-/

universe u

open CategoryTheory AlgebraicGeometry Simplicial Opposite Limits MonoidalCategory DerivedGeometry
  InfinityCat ClassicalLanglands CartesianMonoidalCategory LanglandsStatement SSet
  LanglandsSpectral LanglandsTheory

noncomputable section

namespace SatakeTheory

/-- A strict fibre product of prestacks over the algebras is their product. -/
theorem exists_iso_prod_of_isPullback {k : Type u} [CommRing k] {M W D : Prestack k} {v : M ⟶ W}
    {f : M ⟶ D} (sq : IsPullback (Prestack.Hom.points v) (Prestack.Hom.points f) W.proj D.proj) :
    ∃ e : M ≅ Prestack.prod W D,
      e.hom ≫ Prestack.prod.fst W D = v ∧ e.hom ≫ Prestack.prod.snd W D = f := by
  refine ⟨ObjectProperty.isoMk _ (Over.isoMk
    (sq.isoIsPullback _ _ (IsPullback.of_hasPullback W.proj D.proj)) ?_),
    ObjectProperty.hom_ext _ (Over.OverMorphism.ext (IsPullback.isoIsPullback_hom_fst _ _ _ _)),
    ObjectProperty.hom_ext _ (Over.OverMorphism.ext (IsPullback.isoIsPullback_hom_snd _ _ _ _))⟩
  exact (IsPullback.isoIsPullback_hom_snd_assoc _ _ _ _ _).trans (Prestack.Hom.points_proj f)

variable {k : Type u} (H : Type u) [Field k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom] (W : Prestack k)
  {ρ : FactorisationOperation.{u + 1}}
  (hρ : FactorisationOperation.colour ρ = FactorisationColour.whole 0 true)

include hρ in
/-- The tuples of the chains over an operation with one label have one class of labels. -/
theorem range_toTuples_le : Subcomplex.range ((pullback.snd _ _ :
      operationPoints (automorphicPoints.toOperation k H X) ρ ⟶ _) ≫
    automorphicPoints.toTuples k H X) ≤ onePreimage (classesOver X).hom := by
  rintro d _ ⟨x, rfl⟩ θ
  refine existsUnique_class ?_
  have h₁ := NatTrans.naturality_apply ((pullback.snd _ _ :
      operationPoints (automorphicPoints.toOperation k H X) ρ ⟶ _) ≫
    automorphicPoints.toTuples k H X) θ x
  have h₂ := ConcreteCategory.congr_hom (NatTrans.congr_app (pullback.condition
    (f := (SSet.const (nerveEquiv.symm ρ) : Δ[0] ⟶ nerve FactorisationOperation.{u + 1}))
    (g := automorphicPoints.toOperation k H X)) (op ⦋0⦌))
      ((operationPoints (automorphicPoints.toOperation k H X) ρ).map θ x)
  have h₃ : automorphicPoints.toTuples k H X ≫ (operationTuples X).hom ≫ fst _ _ =
      automorphicPoints.toOperation k H X := (Category.assoc _ _ _).symm.trans
        (congrArg (· ≫ fst _ _) (automorphicPoints.toTuples_hom k H X))
  refine (congrArg (fun t => FactorisationOperation.colour
    ((((operationTuples X).hom ≫ fst _ _).app _ t).obj 0)) h₁.symm).trans ?_
  exact (congrArg (fun s : ComposableArrows FactorisationOperation.{u + 1} 0 =>
    FactorisationOperation.colour (s.obj 0)) ((ConcreteCategory.congr_hom (NatTrans.congr_app h₃
      (op ⦋0⦌)) _).trans h₂.symm)).trans hρ

variable (X) in
/-- The tuple of a chain over an operation with one label. -/
def oneClassTuple : operationPoints (automorphicPoints.toOperation k H X) ρ ⟶
    (onePreimage (classesOver X).hom : SSet.{u + 1}) :=
  Subcomplex.lift _ (range_toTuples_le H hρ)

/-- A point of the middle space over an operation is a chain with a point over its tuple. -/
theorem isPullback_toSpace (V : Over (operationTuples X).left)
    (ρ : FactorisationOperation.{u + 1}) :
    IsPullback ((pullback.snd _ _ : operationPoints (middleSpace.toOperation k H V) ρ ⟶ _) ≫
        middleSpace.toSpace k H V)
      (operationPointsMap rfl ρ) V.hom (pullback.snd _ _ ≫ automorphicPoints.toTuples k H X) :=
  ((isPullback_operationPointsMap (g := middleSpace.toChains k H V) rfl ρ).flip.paste_vert
    (IsPullback.of_hasPullback V.hom (automorphicPoints.toTuples k H X)).flip).flip

variable (X) in
/-- The point of the spectral space under a point of the middle space over one label. -/
def oneClassPoint : operationPoints (middleSpace.toOperation k H (spectralSpace X W)) ρ ⟶
    (oneClassPoints X W : SSet.{u + 1}) :=
  (LeftLocalization.isPullback_fromPreimage (spectralSpace X W).hom _).lift
    (pullback.snd _ _ ≫ middleSpace.toSpace k H (spectralSpace X W))
    (operationPointsMap rfl ρ ≫ oneClassTuple H X hρ) (by
      rw [Category.assoc _ (oneClassTuple H X hρ), oneClassTuple, Subcomplex.lift_ι]
      exact (isPullback_toSpace H _ ρ).w)

/-- **The points of the middle space over one label** are points of the local Hecke space with a
point of `W`. -/
theorem isPullback_oneClassPoint : IsPullback
    (oneClassPoint H X W hρ ≫ oneClassValue X W) (operationPointsMap rfl ρ) W.proj
      (operationPoints.base (automorphicPoints.toOperation k H X)
        (automorphicPoints.toAlgebras k H X) ρ) := by
  have h : IsPullback (oneClassPoint H X W hρ) (operationPointsMap rfl ρ)
      (Subcomplex.fromPreimage _ _) (oneClassTuple H X hρ) := by
    refine IsPullback.of_right ?_ (IsPullback.lift_snd _ _ _ _)
      (LeftLocalization.isPullback_fromPreimage (spectralSpace X W).hom _)
    rw [oneClassPoint, IsPullback.lift_fst, oneClassTuple, Subcomplex.lift_ι]
    exact isPullback_toSpace H _ ρ
  refine Eq.mp (congrArg (IsPullback _ _ _) ?_)
    (h.flip.paste_vert (isPullback_oneClassValue X W).flip).flip
  rw [oneClassTuple, Subcomplex.lift_ι_assoc, Category.assoc]
  exact congrArg (pullback.snd _ _ ≫ ·) ((Category.assoc _ _ _).symm.trans
    (congrArg (· ≫ snd _ _) (automorphicPoints.toTuples_hom k H X)))

variable (hL : leftFibrations (lift (automorphicPoints.toOperation k H X)
    (automorphicPoints.toAlgebras k H X)))
  (hM : leftFibrations (lift (middleSpace.toOperation k H (spectralSpace X W))
    (middleSpace.toAlgebras k H (spectralSpace X W))))

/-- The point of `W` of a point of the middle space over one label. -/
def oneLabelValue : operationPrestack (middleSpace.toOperation k H (spectralSpace X W))
    (middleSpace.toAlgebras k H (spectralSpace X W)) hM ρ ⟶ W :=
  ObjectProperty.homMk (Over.homMk (oneClassPoint H X W hρ ≫ oneClassValue X W)
    ((isPullback_oneClassPoint H W hρ).w.trans (operationPointsMap_base rfl rfl ρ)))

/-- **The middle space over one label** is the product of `W` and the local Hecke space. -/
theorem exists_iso_prod_middle : ∃ e : operationPrestack
      (middleSpace.toOperation k H (spectralSpace X W))
      (middleSpace.toAlgebras k H (spectralSpace X W)) hM ρ ≅
        Prestack.prod W (operationPrestack (automorphicPoints.toOperation k H X)
          (automorphicPoints.toAlgebras k H X) hL ρ),
    e.hom ≫ Prestack.prod.fst _ _ = oneLabelValue H W hρ hM ∧
      e.hom ≫ Prestack.prod.snd _ _ = operationPrestackMap rfl rfl hL hM ρ :=
  exists_iso_prod_of_isPullback (isPullback_oneClassPoint H W hρ)

end SatakeTheory

end
