import Canon.Lemmas.LanglandsStatement.LocalSystems.FieldPoints.IsoTransport
import Canon.Lemmas.SatakeTheory.RankOne.LanglandsStatement.LocalSystems.FieldPoints.BaseDescent

/-!
# A connection along a curve extends to a transport with constant parameter

A connection along `X` on a torsor on `X × Spec R` moves points between first order close points
with the same parameter; on a smooth curve in characteristic zero this extends to exactly one
transport along all close points with constant parameter.

## Main results

* `DeRhamCrystal.exists_parameterTransport`.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits AlgebraicGeometry
  SatakeTheory.RankOne.AlgebraicGeometry
open AlgebraicGeometry.SchemeTorsor (pointAlong pointAlong_proj comp_pointAlong pointAlong_congr
  pointAlong_section)
open AlgebraicGeometry.Scheme.diagonalNeighbourhood (firstOver firstFst firstSnd firstDiag)

namespace SatakeTheory.RankOne.DeRhamCrystal

open SatakeTheory.RankOne _root_.DeRhamCrystal

variable {k : Type u} [CommRing k] {R : CommAlgCat.{u} k}
  {X : Over (Spec (CommRingCat.of k))} [IsSeparated X.hom]
  {G : Over (Spec (CommRingCat.of k))} [GrpObj G]
  {P : SchemeTorsor G (X ⊗ parameters R)} (C : P.ConnectionAlongFst)

/-- A point over the parameters over the second point of one of the neighbourhood. -/
theorem underBase_proj {T : Type u} [CommRing T] [Algebra k T] [Algebra R T] [IsScalarTower k R T]
    (c : (Spec (.of T)).asOver (Spec (.of R)) ⟶ firstOver (overParameters R X))
    (p : (Spec (.of T)).asOver (Spec (.of R)) ⟶ Over.mk (P.proj ≫ snd X (parameters R)).left)
    (hp : p ≫ overParametersMap P.proj = c ≫ firstSnd (overParameters R X)) :
    underBase R _ p ≫ P.proj = neighbourhoodPoint c ≫ firstSnd X ▷ parameters R :=
  ((underBase_comp_overBaseMap (snd X (parameters R)) P.proj p).symm.trans
    (congrArg (underBase R (snd X (parameters R))) hp)).trans (neighbourhoodPoint_snd c).symm

/-- The value over the parameters of the transport to first order. -/
def firstParameterValue {T : Type u} [CommRing T] [Algebra k T] [Algebra R T] [IsScalarTower k R T]
    (c : (Spec (.of T)).asOver (Spec (.of R)) ⟶ firstOver (overParameters R X))
    (p : (Spec (.of T)).asOver (Spec (.of R)) ⟶ Over.mk (P.proj ≫ snd X (parameters R)).left)
    (hp : p ≫ overParametersMap P.proj = c ≫ firstSnd (overParameters R X)) :
    (Spec (.of T)).asOver (Spec (.of R)) ⟶ Over.mk (P.proj ≫ snd X (parameters R)).left :=
  overBase R (P.proj ≫ snd X (parameters R))
    (pointAlong C.iso (neighbourhoodPoint c) _ (underBase_proj c p hp)) (by
      have e := congrArg (fun m => m.left ≫ (snd X (parameters R)).left)
        ((pointAlong_proj C.iso _ _ (underBase_proj c p hp)).trans (neighbourhoodPoint_fst c))
      exact (Category.assoc _ _ _).symm.trans
        (e.trans (Over.w (c ≫ firstFst (overParameters R X)))))

/-- It lies over the first point. -/
theorem firstParameterValue_proj {T : Type u} [CommRing T] [Algebra k T] [Algebra R T]
    [IsScalarTower k R T]
    (c : (Spec (.of T)).asOver (Spec (.of R)) ⟶ firstOver (overParameters R X))
    (p : (Spec (.of T)).asOver (Spec (.of R)) ⟶ Over.mk (P.proj ≫ snd X (parameters R)).left)
    (hp : p ≫ overParametersMap P.proj = c ≫ firstSnd (overParameters R X)) :
    firstParameterValue C c p hp ≫ overParametersMap P.proj =
      c ≫ firstFst (overParameters R X) := by
  have e := congrArg (fun m => m.left)
    ((pointAlong_proj C.iso _ _ (underBase_proj c p hp)).trans (neighbourhoodPoint_fst c))
  exact Over.OverMorphism.ext e

/-- It is natural in the algebra. -/
theorem spec_comp_firstParameterValue {T T' : Type u} [CommRing T] [Algebra k T] [Algebra R T]
    [IsScalarTower k R T] [CommRing T'] [Algebra k T'] [Algebra R T'] [IsScalarTower k R T']
    (φ : T →ₐ[R] T') (c : (Spec (.of T)).asOver (Spec (.of R)) ⟶ firstOver (overParameters R X))
    (p : (Spec (.of T)).asOver (Spec (.of R)) ⟶ Over.mk (P.proj ≫ snd X (parameters R)).left)
    (hp : p ≫ overParametersMap P.proj = c ≫ firstSnd (overParameters R X)) (hp') :
    algHomEquivSpec φ ≫ firstParameterValue C c p hp =
      firstParameterValue C (algHomEquivSpec φ ≫ c) (algHomEquivSpec φ ≫ p) hp' := by
  have hc : algHomEquivSpec (φ.restrictScalars k) ≫ neighbourhoodPoint c =
      neighbourhoodPoint (algHomEquivSpec φ ≫ c) :=
    Over.OverMorphism.ext (Category.assoc _ _ _).symm
  have e := congrArg (fun m => m.left)
    ((comp_pointAlong C.iso _ _ (underBase_proj c p hp)
      (algHomEquivSpec (φ.restrictScalars k))).trans
        (pointAlong_congr C.iso _ _ _ hc (underBase_spec_comp R _ φ p).symm))
  exact Over.OverMorphism.ext e

/-- On the diagonal nothing moves. -/
theorem firstParameterValue_diag {T : Type u} [CommRing T] [Algebra k T] [Algebra R T]
    [IsScalarTower k R T] (a : (Spec (.of T)).asOver (Spec (.of R)) ⟶ overParameters R X) (p)
    (hp : p ≫ overParametersMap P.proj =
      (a ≫ firstDiag (overParameters R X)) ≫ firstSnd (overParameters R X)) :
    firstParameterValue C (a ≫ firstDiag (overParameters R X)) p hp = p := by
  have hc : neighbourhoodPoint (a ≫ firstDiag (overParameters R X)) =
      underBase R (snd X (parameters R)) a ≫ firstDiag X ▷ parameters R := by
    refine Over.OverMorphism.ext ((Category.assoc _ _ _).trans (congrArg (a.left ≫ ·) ?_))
    exact (congrArg (fun m => m.left)
      (SchemeTorsor.exists_neighbourhoodMap X (parameters R)).choose_spec.2.2.1).trans
        (Category.id_comp _)
  have e := congrArg (fun m => m.left)
    (pointAlong_section C.iso _ _ (underBase_proj _ p hp) C.iso_diag hc)
  exact Over.OverMorphism.ext e

/-- The first order data of a connection along `X`, over the parameters. -/
def parameterFirstTransport : FirstTransport (overParametersMap P.proj) where
  map {T} _ _ c p hp :=
    letI := restrictedAlgebra R (T := T)
    haveI : IsScalarTower k R T := .of_algebraMap_eq fun _ => rfl
    firstParameterValue C c p hp
  map_proj {T} _ _ c p hp :=
    letI := restrictedAlgebra R (T := T)
    haveI : IsScalarTower k R T := .of_algebraMap_eq fun _ => rfl
    firstParameterValue_proj C c p hp
  comp_map {T T'} _ _ _ _ φ c p hp hp' :=
    letI := restrictedAlgebra R (T := T)
    letI := restrictedAlgebra R (T := T')
    haveI : IsScalarTower k R T := .of_algebraMap_eq fun _ => rfl
    haveI : IsScalarTower k R T' := .of_algebraMap_eq fun _ => rfl
    spec_comp_firstParameterValue C φ c p hp hp'
  map_diag {T} _ _ a p hp :=
    letI := restrictedAlgebra R (T := T)
    haveI : IsScalarTower k R T := .of_algebraMap_eq fun _ => rfl
    firstParameterValue_diag C a p hp

/-- The first order values do not depend on how the algebra structure is written. -/
theorem firstParameterValue_left_congr {T : Type u} [CommRing T] {i i' : Algebra k T}
    [Algebra R T] (hi : i = i') (t : @IsScalarTower k R T _ _ i.toSMul)
    (t' : @IsScalarTower k R T _ _ i'.toSMul)
    (c : (Spec (.of T)).asOver (Spec (.of R)) ⟶ firstOver (overParameters R X))
    (p : (Spec (.of T)).asOver (Spec (.of R)) ⟶ Over.mk (P.proj ≫ snd X (parameters R)).left)
    (hp : p ≫ overParametersMap P.proj = c ≫ firstSnd (overParameters R X)) :
    (letI := i; haveI := t; (firstParameterValue C c p hp).left) =
      (letI := i'; haveI := t'; (firstParameterValue C c p hp).left) := by
  subst hi
  rfl

omit [GrpObj G] in
/-- Every point of the neighbourhood times the parameters is one over the parameters. -/
theorem exists_neighbourhoodPoint_eq {T : Type u} [CommRing T] [Algebra k T]
    (c : (Spec (.of T)).asOver (Spec (.of k)) ⟶ firstOver X ⊗ parameters R) :
    ∃ (_ : Algebra R T) (_ : IsScalarTower k R T)
      (cR : (Spec (.of T)).asOver (Spec (.of R)) ⟶ firstOver (overParameters R X)),
      neighbourhoodPoint cR = c := by
  let := parameterAlgebra (c ≫ snd (firstOver X) (parameters R))
  have t := isScalarTower_parameterAlgebra (c ≫ snd (firstOver X) (parameters R))
  have : IsIso (neighbourhoodMap R (X := X)) :=
    (SchemeTorsor.exists_neighbourhoodMap X (parameters R)).choose_spec.2.2.2
  refine ⟨_, t, Over.homMk ((c ≫ inv (neighbourhoodMap R (X := X))).left) ?_, ?_⟩
  · have e₁ : (neighbourhoodMap R (X := X)).left ≫
        (snd (firstOver X) (parameters R)).left = (firstOver (overParameters R X)).hom := by
      have e := congrArg (fun m => (m ≫ snd X (parameters R)).left)
        (SchemeTorsor.exists_neighbourhoodMap X (parameters R)).choose_spec.1
      have e₂ : neighbourhoodMap R (X := X) ≫ (firstFst X ▷ parameters R ≫ snd X _) =
          neighbourhoodMap R ≫ snd (firstOver X) _ := by rw [whiskerRight_snd]
      refine ((congrArg (fun m => m.left) e₂).symm.trans ?_)
      refine ((Category.assoc _ _ _).symm.trans e).trans ?_
      exact (congrArg (fun m => m ≫ (snd X (parameters R)).left) (Category.comp_id _)).trans
        (Over.w (firstFst (overParameters R X)))
    rw [← e₁]
    have e₃ : (c ≫ inv (neighbourhoodMap R (X := X))) ≫
        (neighbourhoodMap R ≫ snd (firstOver X) (parameters R)) =
          c ≫ snd (firstOver X) (parameters R) := by simp
    exact (congrArg (fun m => m.left) e₃).trans (left_eq_spec_map _)
  · have e₃ : (c ≫ inv (neighbourhoodMap R (X := X))) ≫ neighbourhoodMap R = c := by simp
    exact Over.OverMorphism.ext (congrArg (fun m => m.left) e₃)

variable [Algebra ℚ k] [SmoothOfRelativeDimension 1 X.hom] [IsAffineHom G.hom]

/-- **A connection along a curve extends to a transport with constant parameter.** -/
theorem exists_parameterTransport :
    ∃ τ : Transport P.proj (fun T _ _ a b => IsParameterClose T a b),
      ∀ {T : Type u} [CommRing T] [Algebra k T]
        (c : (Spec (.of T)).asOver (Spec (.of k)) ⟶ firstOver X ⊗ parameters R) (p)
        (hp : p ≫ P.proj = c ≫ firstSnd X ▷ parameters R) (h),
        τ.map p (c ≫ firstFst X ▷ parameters R) h = pointAlong C.iso c p hp := by
  have : Algebra ℚ R := ((algebraMap k R).comp (algebraMap ℚ k)).toAlgebra
  have : IsAffineHom (overParametersMap P.proj).left := P.isAffineHom_proj
  obtain ⟨τ₀, hτ₀, -⟩ := (parameterFirstTransport C).existsUnique_transport
  refine ⟨τ₀.underBaseTransport (fun T _ _ a b h => h.2)
    (fun T _ _ _ _ a b h => isClose_of_underBase h), fun {T} _ inst c p hp h => ?_⟩
  obtain ⟨_, _, cR, rfl⟩ := exists_neighbourhoodPoint_eq c
  obtain ⟨pR, hpR⟩ : ∃ pR, underBase R (P.proj ≫ snd X (parameters R)) pR = p := by
    have e := hp.trans (neighbourhoodPoint_snd cR)
    refine ⟨overBase R _ p ?_, Over.OverMorphism.ext rfl⟩
    exact ((Category.assoc _ _ _).symm.trans
      (congrArg (fun m => m.left ≫ (snd X (parameters R)).left) e)).trans
        (Over.w (cR ≫ firstSnd (overParameters R X)))
  subst hpR
  obtain ⟨hr, e⟩ := τ₀.underValue_left_of_eq (fun T _ _ a b h => h.2)
    (fun T _ _ _ _ a b h => isClose_of_underBase h) h (pR := pR)
    (bR := cR ≫ firstFst (overParameters R X)) rfl (neighbourhoodPoint_fst cR).symm
  have hpR : pR ≫ overParametersMap P.proj = cR ≫ firstSnd (overParameters R X) := by
    refine Over.OverMorphism.ext ?_
    exact congrArg (fun m => m.left) (((underBase_comp_overBaseMap _ _ pR).trans hp).trans
      (neighbourhoodPoint_snd cR))
  apply Over.OverMorphism.ext
  refine (e.trans (congrArg (fun m => m.left) (hτ₀ cR pR hpR hr))).trans ?_
  have t₀ : @IsScalarTower k R T _ _ (restrictedAlgebra R (T := T)).toSMul := by
    let := restrictedAlgebra R (T := T)
    exact .of_algebraMap_eq fun _ => rfl
  exact firstParameterValue_left_congr C (restrictedAlgebra_eq R (inst := inst)) t₀ ‹_› cR pR hpR

end SatakeTheory.RankOne.DeRhamCrystal
