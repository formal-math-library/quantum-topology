import Canon.Lemmas.ClassicalLanglands.SchemeTorsor.Algebra
import Canon.Lemmas.LanglandsStatement.LocalSystems.Crystal.GlobalTransport
import Canon.Lemmas.SatakeTheory.RankOne.LanglandsStatement.LocalSystems.Crystal.AffinePoints
import Canon.Lemmas.SatakeTheory.RankOne.LanglandsStatement.LocalSystems.Crystal.FamilyConnection

/-!
# Transport along close points with a constant parameter

For a scheme `X` over `k` and an algebra `R` two points of `X × Spec R` are close with constant
parameter if their points of `X` are close and their points of `Spec R` are equal.  Transports
along such pairs are those along close points of `X_R` over `R`, so on a smooth curve in
characteristic zero they are determined by their first order parts.

## Main definitions

* `DeRhamCrystal.IsParameterClose`: the relation;
* `DeRhamCrystal.Transport.toParameters`: a transport as one over the parameters.

## Main results

* `DeRhamCrystal.Transport.map_comp_of_firstOrder_parameter`: rigidity.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits AlgebraicGeometry
  SatakeTheory.RankOne.AlgebraicGeometry Opposite
open AlgebraicGeometry.Scheme.diagonalNeighbourhood (firstOver firstFst firstSnd firstDiag)

namespace SatakeTheory.RankOne.DeRhamCrystal

open SatakeTheory.RankOne _root_.DeRhamCrystal

variable {k : Type u} [CommRing k] (R : CommAlgCat.{u} k)
  {X Y Z : Over (Spec (CommRingCat.of k))}

/-- The spectrum of the algebra of parameters. -/
abbrev parameters : Over (Spec (CommRingCat.of k)) :=
  (Spec (.of R)).asOver (Spec (.of k))

/-- Two points with close first and equal second components. -/
def IsParameterClose {S : Over (Spec (CommRingCat.of k))} (T : Type u) [CommRing T] [Algebra k T]
    (a b : (Spec (.of T)).asOver (Spec (.of k)) ⟶ X ⊗ S) : Prop :=
  IsClose (a ≫ fst X S) (b ≫ fst X S) ∧ a ≫ snd X S = b ≫ snd X S

namespace IsParameterClose

variable {S : Over (Spec (CommRingCat.of k))} {T : Type u} [CommRing T] [Algebra k T]
  {a b c : (Spec (.of T)).asOver (Spec (.of k)) ⟶ X ⊗ S}

/-- Closeness with constant parameter is reflexive. -/
theorem refl (a : (Spec (.of T)).asOver (Spec (.of k)) ⟶ X ⊗ S) : IsParameterClose T a a :=
  ⟨.refl _, rfl⟩

/-- It is symmetric. -/
theorem symm (h : IsParameterClose T a b) : IsParameterClose T b a := ⟨h.1.symm, h.2.symm⟩

/-- It is transitive. -/
theorem trans (h : IsParameterClose T a b) (h' : IsParameterClose T b c) :
    IsParameterClose T a c :=
  ⟨h.1.trans h'.1, h.2.trans h'.2⟩

/-- It is functorial in the algebra of values. -/
theorem comp (h : IsParameterClose T a b) {T' : Type u} [CommRing T'] [Algebra k T']
    (φ : T →ₐ[k] T') :
    IsParameterClose T' (algHomEquivSpec φ ≫ a) (algHomEquivSpec φ ≫ b) :=
  ⟨by simpa using h.1.comp φ, by simp [h.2]⟩

/-- The two points of a point of the first neighbourhood times the parameters are close with
constant parameter. -/
theorem of_firstOver [IsSeparated X.hom]
    (c : (Spec (.of T)).asOver (Spec (.of k)) ⟶ firstOver X ⊗ S) :
    IsParameterClose T (c ≫ firstSnd X ▷ S) (c ≫ firstFst X ▷ S) := by
  constructor
  · simpa using AlgebraicGeometry.isClose_firstOver (c ≫ fst _ _)
  · simp

end IsParameterClose

section Base

variable (s : Y ⟶ parameters R) {T : Type u} [CommRing T]

/-- An algebra over the parameters as one over the ground ring. -/
abbrev restrictedAlgebra [Algebra R T] : Algebra k T := Algebra.compHom T (algebraMap k R)

/-- A point over the ground ring with the given parameter, as a point over the parameters. -/
def overBase [Algebra k T] [Algebra R T]
    (q : (Spec (.of T)).asOver (Spec (.of k)) ⟶ Y)
    (h : q.left ≫ s.left = Spec.map (CommRingCat.ofHom (algebraMap R T))) :
    (Spec (.of T)).asOver (Spec (.of R)) ⟶ Over.mk s.left :=
  Over.homMk q.left h

/-- A point over the parameters as a point over the ground ring. -/
def underBase [Algebra k T] [Algebra R T] [IsScalarTower k R T]
    (q : (Spec (.of T)).asOver (Spec (.of R)) ⟶ Over.mk s.left) :
    (Spec (.of T)).asOver (Spec (.of k)) ⟶ Y :=
  Over.homMk q.left (by
    have hs : s.left ≫ Spec.map (CommRingCat.ofHom (algebraMap k R)) = Y.hom := Over.w s
    have hq : q.left ≫ s.left = Spec.map (CommRingCat.ofHom (algebraMap R T)) := Over.w q
    exact (congrArg (q.left ≫ ·) hs.symm).trans ((Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ Spec.map (CommRingCat.ofHom (algebraMap k R))) hq).trans
        ((Spec.map_comp _ _).symm.trans (congrArg Spec.map
          (CommRingCat.hom_ext (IsScalarTower.algebraMap_eq k R T).symm))))))

/-- The map of schemes of a point over the ground ring. -/
theorem underBase_left {i : Algebra k T} {i' : Algebra R T} {h : IsScalarTower k R T}
    (q : (Spec (.of T)).asOver (Spec (.of R)) ⟶ Over.mk s.left) :
    @Eq (Spec (.of T) ⟶ Y.left) (underBase R s q).left q.left :=
  rfl

/-- The map of schemes of a point over the parameters. -/
theorem overBase_left {i : Algebra k T} {i' : Algebra R T}
    (q : (Spec (.of T)).asOver (Spec (.of k)) ⟶ Y)
    (h : q.left ≫ s.left = Spec.map (CommRingCat.ofHom (algebraMap R T))) :
    @Eq (Spec (.of T) ⟶ Y.left) (overBase R s q h).left q.left :=
  rfl

/-- Points over the parameters are natural in the algebra of values. -/
theorem underBase_spec_comp [Algebra k T] [Algebra R T] [IsScalarTower k R T] {T' : Type u}
    [CommRing T'] [Algebra k T'] [Algebra R T'] [IsScalarTower k R T'] (φ : T →ₐ[R] T')
    (q : (Spec (.of T)).asOver (Spec (.of R)) ⟶ Over.mk s.left) :
    underBase R s (algHomEquivSpec φ ≫ q) =
      algHomEquivSpec (φ.restrictScalars k) ≫ underBase R s q :=
  Over.OverMorphism.ext rfl

end Base

/-- The values of a transport do not depend on how the algebra structure is written. -/
theorem Transport.map_left_congr {π : Z ⟶ Y}
    {Rel : ∀ (T : Type u) [CommRing T] [Algebra k T],
      ((Spec (.of T)).asOver (Spec (.of k)) ⟶ Y) → ((Spec (.of T)).asOver (Spec (.of k)) ⟶ Y) →
      Prop}
    (τ : Transport π Rel) {T : Type u} [CommRing T] {i i' : Algebra k T} (hi : i = i')
    {p b p' b'} (hp : @Eq (Spec (.of T) ⟶ Z.left) p.left p'.left)
    (hb : @Eq (Spec (.of T) ⟶ Y.left) b.left b'.left) {h h'} :
    @Eq (Spec (.of T) ⟶ Z.left) (@Transport.map k _ Y Z π Rel τ T _ i p b h).left
      (@Transport.map k _ Y Z π Rel τ T _ i' p' b' h').left := by
  subst hi
  obtain rfl := Over.OverMorphism.ext hp
  obtain rfl := Over.OverMorphism.ext hb
  rfl

/-- An algebra over the parameters has one structure over the ground ring. -/
theorem restrictedAlgebra_eq {T : Type u} [CommRing T] [inst : Algebra k T] [Algebra R T]
    [IsScalarTower k R T] : restrictedAlgebra R (T := T) = inst :=
  Algebra.algebra_ext _ _ fun r => (IsScalarTower.algebraMap_apply k R T r).symm

section BaseTransport

variable {R} (s : Y ⟶ parameters R) (π : Z ⟶ Y)

/-- A morphism over the parameters. -/
abbrev overBaseMap : Over.mk (π ≫ s).left ⟶ Over.mk s.left := Over.homMk π.left rfl

/-- A point over the parameters maps as its point over the ground ring. -/
theorem underBase_comp_overBaseMap {T : Type u} [CommRing T] [Algebra k T] [Algebra R T]
    [IsScalarTower k R T] (p : (Spec (.of T)).asOver (Spec (.of R)) ⟶ Over.mk (π ≫ s).left) :
    underBase R s (p ≫ overBaseMap s π) = underBase R (π ≫ s) p ≫ π :=
  Over.OverMorphism.ext rfl

/-- A morphism over the ground ring of schemes over the parameters is one over them. -/
theorem exists_overBaseHom {Z' : Over (Spec (CommRingCat.of k))} {π' : Z' ⟶ Y} (f : Z ⟶ Z')
    (hf : f ≫ π' = π) : ∃ fR : Over.mk (π ≫ s).left ⟶ Over.mk (π' ≫ s).left,
      fR.left = f.left ∧ fR ≫ overBaseMap s π' = overBaseMap s π := by
  subst hf
  exact ⟨Over.homMk f.left (congrArg (fun m => m.left) (Category.assoc f π' s).symm), rfl,
    Over.OverMorphism.ext rfl⟩

variable {π} in
/-- Points over the parameters are carried as their points over the ground ring. -/
theorem underBase_comp_of_left {Z' : Over (Spec (CommRingCat.of k))} (s₁ : Z ⟶ parameters R)
    (s₂ : Z' ⟶ parameters R) (f : Z ⟶ Z') (fR : Over.mk s₁.left ⟶ Over.mk s₂.left)
    (hfR : fR.left = f.left) {T : Type u} [CommRing T] [Algebra k T] [Algebra R T]
    [IsScalarTower k R T] (p : (Spec (.of T)).asOver (Spec (.of R)) ⟶ Over.mk s₁.left) :
    underBase R s₂ (p ≫ fR) = underBase R s₁ p ≫ f :=
  Over.OverMorphism.ext (congrArg (p.left ≫ ·) hfR)

variable {s π}
  {Rel : ∀ (T : Type u) [CommRing T] [Algebra k T],
    ((Spec (.of T)).asOver (Spec (.of k)) ⟶ Y) →
      ((Spec (.of T)).asOver (Spec (.of k)) ⟶ Y) → Prop}
  {RelR : ∀ (T : Type u) [CommRing T] [Algebra R T],
    ((Spec (.of T)).asOver (Spec (.of R)) ⟶ Over.mk s.left) →
      ((Spec (.of T)).asOver (Spec (.of R)) ⟶ Over.mk s.left) → Prop}
  (hRel : ∀ (T : Type u) [CommRing T] [Algebra k T] [Algebra R T] [IsScalarTower k R T] a b,
    RelR T a b → Rel T (underBase R s a) (underBase R s b))

include hRel in
/-- Related points over the parameters are related over the ground ring. -/
theorem rel_underBase {T : Type u} [CommRing T] [Algebra k T] [Algebra R T] [IsScalarTower k R T]
    {p : (Spec (.of T)).asOver (Spec (.of R)) ⟶ Over.mk (π ≫ s).left}
    {b : (Spec (.of T)).asOver (Spec (.of R)) ⟶ Over.mk s.left}
    (h : RelR T (p ≫ overBaseMap s π) b) :
    Rel T (underBase R (π ≫ s) p ≫ π) (underBase R s b) :=
  underBase_comp_overBaseMap s π p ▸ hRel T _ _ h

/-- The value over the parameters of a transport. -/
def Transport.overValue (τ : Transport π Rel) {T : Type u} [CommRing T] [Algebra k T]
    [Algebra R T] [IsScalarTower k R T]
    (p : (Spec (.of T)).asOver (Spec (.of R)) ⟶ Over.mk (π ≫ s).left)
    (b : (Spec (.of T)).asOver (Spec (.of R)) ⟶ Over.mk s.left)
    (h : RelR T (p ≫ overBaseMap s π) b) :
    (Spec (.of T)).asOver (Spec (.of R)) ⟶ Over.mk (π ≫ s).left :=
  Over.homMk (τ.map (underBase R _ p) (underBase R _ b) (rel_underBase hRel h)).left
    (by
      have e := congrArg CommaMorphism.left
        (τ.map_proj (underBase R _ p) (underBase R _ b) (rel_underBase hRel h))
      exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) e).trans (Over.w b)))

/-- The values lie over their points. -/
theorem Transport.overValue_comp (τ : Transport π Rel) {T : Type u} [CommRing T] [Algebra k T]
    [Algebra R T] [IsScalarTower k R T]
    (p : (Spec (.of T)).asOver (Spec (.of R)) ⟶ Over.mk (π ≫ s).left)
    (b : (Spec (.of T)).asOver (Spec (.of R)) ⟶ Over.mk s.left)
    (h : RelR T (p ≫ overBaseMap s π) b) :
    τ.overValue hRel p b h ≫ overBaseMap s π = b := by
  apply Over.OverMorphism.ext
  exact congrArg (fun m => m.left)
    (τ.map_proj (underBase R _ p) (underBase R _ b) (rel_underBase hRel h))

/-- The values are natural in the algebra. -/
theorem Transport.spec_comp_overValue (τ : Transport π Rel) {T T' : Type u} [CommRing T]
    [Algebra k T] [Algebra R T] [IsScalarTower k R T] [CommRing T'] [Algebra k T'] [Algebra R T']
    [IsScalarTower k R T'] (φ : T →ₐ[R] T')
    (p : (Spec (.of T)).asOver (Spec (.of R)) ⟶ Over.mk (π ≫ s).left)
    (b : (Spec (.of T)).asOver (Spec (.of R)) ⟶ Over.mk s.left)
    (h : RelR T (p ≫ overBaseMap s π) b) (h') :
    algHomEquivSpec φ ≫ τ.overValue hRel p b h =
      τ.overValue hRel (algHomEquivSpec φ ≫ p) (algHomEquivSpec φ ≫ b) h' := by
  have hk : Rel T' ((algHomEquivSpec (φ.restrictScalars k) ≫ underBase R (π ≫ s) p) ≫ π)
      (algHomEquivSpec (φ.restrictScalars k) ≫ underBase R s b) := by
    rw [← underBase_spec_comp, ← underBase_spec_comp]
    exact rel_underBase hRel h'
  apply Over.OverMorphism.ext
  have e := (τ.comp_map (φ.restrictScalars k) (underBase R (π ≫ s) p) (underBase R s b)
    (rel_underBase hRel h) hk).trans (τ.map_congr (underBase_spec_comp R (π ≫ s) φ p).symm
      (underBase_spec_comp R s φ b).symm (h' := rel_underBase hRel h'))
  exact congrArg (fun m => m.left) e

/-- Over the same point nothing moves. -/
theorem Transport.overValue_self (τ : Transport π Rel) {T : Type u} [CommRing T] [Algebra k T]
    [Algebra R T] [IsScalarTower k R T]
    (p : (Spec (.of T)).asOver (Spec (.of R)) ⟶ Over.mk (π ≫ s).left)
    (h : RelR T (p ≫ overBaseMap s π) (p ≫ overBaseMap s π)) :
    τ.overValue hRel p (p ≫ overBaseMap s π) h = p := by
  have hk : Rel T (underBase R (π ≫ s) p ≫ π) (underBase R (π ≫ s) p ≫ π) := by
    have := hRel T _ _ h
    rwa [underBase_comp_overBaseMap] at this
  have e := (τ.map_congr (h := rel_underBase hRel h) rfl (underBase_comp_overBaseMap s π p)
    (h' := hk)).trans (τ.map_self _ hk)
  exact Over.OverMorphism.ext (congrArg (fun m => m.left) e)

/-- The values are transitive. -/
theorem Transport.overValue_overValue (τ : Transport π Rel) {T : Type u} [CommRing T]
    [Algebra k T] [Algebra R T] [IsScalarTower k R T]
    (p : (Spec (.of T)).asOver (Spec (.of R)) ⟶ Over.mk (π ≫ s).left)
    (b b' : (Spec (.of T)).asOver (Spec (.of R)) ⟶ Over.mk s.left)
    (h : RelR T (p ≫ overBaseMap s π) b) (h') (h'') :
    τ.overValue hRel (τ.overValue hRel p b h) b' h' = τ.overValue hRel p b' h'' := by
  have hu : underBase R (π ≫ s) (τ.overValue hRel p b h) =
      τ.map (underBase R _ p) (underBase R _ b) (rel_underBase hRel h) :=
    Over.OverMorphism.ext rfl
  have hk := rel_underBase hRel h'
  rw [hu] at hk
  have e := (τ.map_congr (h := rel_underBase hRel h') hu rfl (h' := hk)).trans
    (τ.map_map (underBase R _ p) (underBase R _ b) (underBase R _ b') (rel_underBase hRel h) hk
      (rel_underBase hRel h''))
  exact Over.OverMorphism.ext (congrArg (fun m => m.left) e)

/-- A transport over the ground ring gives one over the parameters. -/
def Transport.overBaseTransport (τ : Transport π Rel) :
    Transport (overBaseMap s π) RelR where
  map {T} _ _ p b h :=
    letI := restrictedAlgebra R (T := T)
    haveI : IsScalarTower k R T := .of_algebraMap_eq fun _ => rfl
    τ.overValue hRel p b h
  map_proj {T} _ _ p b h :=
    letI := restrictedAlgebra R (T := T)
    haveI : IsScalarTower k R T := .of_algebraMap_eq fun _ => rfl
    τ.overValue_comp hRel p b h
  comp_map {T T'} _ _ _ _ φ p b h h' :=
    letI := restrictedAlgebra R (T := T)
    letI := restrictedAlgebra R (T := T')
    haveI : IsScalarTower k R T := .of_algebraMap_eq fun _ => rfl
    haveI : IsScalarTower k R T' := .of_algebraMap_eq fun _ => rfl
    τ.spec_comp_overValue hRel φ p b h h'
  map_self {T} _ _ p h :=
    letI := restrictedAlgebra R (T := T)
    haveI : IsScalarTower k R T := .of_algebraMap_eq fun _ => rfl
    τ.overValue_self hRel p h
  map_map {T} _ _ p b b' h h' h'' :=
    letI := restrictedAlgebra R (T := T)
    haveI : IsScalarTower k R T := .of_algebraMap_eq fun _ => rfl
    τ.overValue_overValue hRel p b b' h h' h''

end BaseTransport

variable (X) in
/-- The base change of `X` to the parameters. -/
abbrev overParameters : Over (Spec (CommRingCat.of R)) :=
  Over.mk (snd X (parameters R)).left

instance [IsSeparated X.hom] : IsSeparated (overParameters R X).hom :=
  inferInstanceAs (IsSeparated (pullback.snd X.hom (parameters R).hom))

instance [SmoothOfRelativeDimension 1 X.hom] :
    SmoothOfRelativeDimension 1 (overParameters R X).hom :=
  (smoothOfRelativeDimension_isStableUnderBaseChange 1).of_isPullback
    (IsPullback.of_hasPullback X.hom (parameters R).hom) inferInstance

variable {R} (π : Z ⟶ X ⊗ parameters R)

/-- The morphism over the parameters. -/
abbrev overParametersMap :
    Over.mk (π ≫ snd X (parameters R)).left ⟶ overParameters R X :=
  overBaseMap (snd X (parameters R)) π

/-- Close points of the base change are close with constant parameter. -/
theorem isParameterClose_underBase {T : Type u} [CommRing T] [Algebra k T] [Algebra R T]
    [IsScalarTower k R T] {a b : (Spec (.of T)).asOver (Spec (.of R)) ⟶ overParameters R X}
    (h : IsClose a b) :
    IsParameterClose T (underBase R (snd X (parameters R)) a)
      (underBase R (snd X (parameters R)) b) := by
  refine ⟨Over.OverMorphism.ext ?_,
    Over.OverMorphism.ext ((Over.w a).trans (Over.w b).symm)⟩
  exact (Category.assoc _ _ _).symm.trans ((congrArg (fun m => m.left ≫
    (fst X (parameters R)).left) h).trans (Category.assoc _ _ _))

/-- The converse. -/
theorem isClose_overBase {T : Type u} [CommRing T] [Algebra k T] [Algebra R T]
    {a b : (Spec (.of T)).asOver (Spec (.of k)) ⟶ X ⊗ parameters R}
    (h : IsParameterClose T a b) (ha hb) :
    IsClose (overBase R (snd X (parameters R)) a ha)
      (overBase R (snd X (parameters R)) b hb) := by
  refine Over.OverMorphism.ext (pullback.hom_ext ?_ ?_)
  · exact (Category.assoc _ _ _).trans ((congrArg CommaMorphism.left h.1).trans
      (Category.assoc _ _ _).symm)
  · exact (Category.assoc _ _ _).trans ((congrArg (fun m => _ ≫ m) (ha.trans hb.symm)).trans
      (Category.assoc _ _ _).symm)

variable {π}

/-- A transport with constant parameter, over the parameters. -/
def Transport.toParameters (τ : Transport π fun T _ _ a b => IsParameterClose T a b) :
    Transport (overParametersMap π) fun _ _ _ a b => IsClose a b :=
  τ.overBaseTransport (s := snd X (parameters R)) fun _ _ _ _ _ _ _ h =>
    isParameterClose_underBase h

/-- The values over the parameters are those over the ground ring. -/
theorem Transport.toParameters_map_left
    (τ : Transport π fun T _ _ a b => IsParameterClose T a b) {T : Type u} [CommRing T]
    [inst : Algebra k T] [Algebra R T] [IsScalarTower k R T]
    (p : (Spec (.of T)).asOver (Spec (.of R)) ⟶ Over.mk (π ≫ snd X (parameters R)).left)
    (b : (Spec (.of T)).asOver (Spec (.of R)) ⟶ overParameters R X)
    (h : IsClose (p ≫ overParametersMap π) b) (h') :
    (τ.toParameters.map p b h).left =
      (τ.map (underBase R (π ≫ snd X (parameters R)) p) (underBase R (snd X (parameters R)) b)
        h').left := by
  dsimp only [Transport.toParameters, Transport.overBaseTransport, Transport.overValue,
    Over.homMk_left]
  exact τ.map_left_congr (restrictedAlgebra_eq R (T := T) (inst := inst))
    ((underBase_left R _ p).trans (underBase_left R _ p).symm)
    ((underBase_left R _ b).trans (underBase_left R _ b).symm)

variable (R) in
/-- The first neighbourhood over the parameters is that of `X` times the parameters. -/
def neighbourhoodMap [IsSeparated X.hom] :
    (Over.map (parameters R).hom).obj (firstOver ((Over.pullback (parameters R).hom).obj X)) ⟶
      firstOver X ⊗ parameters R :=
  (SchemeTorsor.exists_neighbourhoodMap X (parameters R)).choose

/-- A point of the first neighbourhood over the parameters as one of the first neighbourhood
times the parameters. -/
def neighbourhoodPoint [IsSeparated X.hom] {T : Type u} [CommRing T] [Algebra k T]
    [Algebra R T] [IsScalarTower k R T]
    (c : (Spec (.of T)).asOver (Spec (.of R)) ⟶ firstOver (overParameters R X)) :
    (Spec (.of T)).asOver (Spec (.of k)) ⟶ firstOver X ⊗ parameters R :=
  Over.homMk (c.left ≫ (neighbourhoodMap R).left) ((Category.assoc _ _ _).trans (by
    refine (congrArg (c.left ≫ ·) (Over.w (neighbourhoodMap R (X := X)))).trans ?_
    change c.left ≫ (firstOver _).hom ≫ Spec.map _ = _
    rw [← Category.assoc, Over.w c]
    exact ((Spec.map_comp _ _).symm.trans
      (congrArg Spec.map (CommRingCat.hom_ext (IsScalarTower.algebraMap_eq k R T).symm)))))

/-- Its first point. -/
theorem neighbourhoodPoint_fst [IsSeparated X.hom] {T : Type u} [CommRing T] [Algebra k T]
    [Algebra R T] [IsScalarTower k R T]
    (c : (Spec (.of T)).asOver (Spec (.of R)) ⟶ firstOver (overParameters R X)) :
    neighbourhoodPoint c ≫ firstFst X ▷ parameters R =
      underBase R (snd X (parameters R)) (c ≫ firstFst (overParameters R X)) :=
  Over.OverMorphism.ext ((Category.assoc _ _ _).trans (congrArg (c.left ≫ ·)
    ((congrArg CommaMorphism.left
      (SchemeTorsor.exists_neighbourhoodMap X (parameters R)).choose_spec.1).trans
        (Category.comp_id _))))

/-- Its second point. -/
theorem neighbourhoodPoint_snd [IsSeparated X.hom] {T : Type u} [CommRing T] [Algebra k T]
    [Algebra R T] [IsScalarTower k R T]
    (c : (Spec (.of T)).asOver (Spec (.of R)) ⟶ firstOver (overParameters R X)) :
    neighbourhoodPoint c ≫ firstSnd X ▷ parameters R =
      underBase R (snd X (parameters R)) (c ≫ firstSnd (overParameters R X)) :=
  Over.OverMorphism.ext ((Category.assoc _ _ _).trans (congrArg (c.left ≫ ·)
    ((congrArg CommaMorphism.left
      (SchemeTorsor.exists_neighbourhoodMap X (parameters R)).choose_spec.2.1).trans
        (Category.comp_id _))))

/-- Points over the parameters are close if they are close with constant parameter. -/
theorem isClose_of_underBase {T : Type u} [CommRing T] [Algebra k T] [Algebra R T]
    [IsScalarTower k R T] {a b : (Spec (.of T)).asOver (Spec (.of R)) ⟶ overParameters R X}
    (h : IsParameterClose T (underBase R (snd X (parameters R)) a)
      (underBase R (snd X (parameters R)) b)) : IsClose a b :=
  isClose_overBase (R := R) (X := X) h (Over.w a) (Over.w b)

/-- First order compatibility over the ground ring gives it over the parameters. -/
theorem firstOrder_overParameters [IsSeparated X.hom] {Z' : Over (Spec (CommRingCat.of k))}
    {π' : Z' ⟶ X ⊗ parameters R} (τ : Transport π fun T _ _ a b => IsParameterClose T a b)
    (τ' : Transport π' fun T _ _ a b => IsParameterClose T a b) (f : Z ⟶ Z')
    (fR : Over.mk (π ≫ snd X (parameters R)).left ⟶ Over.mk (π' ≫ snd X (parameters R)).left)
    (hfR : fR.left = f.left)
    (h₁ : ∀ {T : Type u} [CommRing T] [Algebra k T]
      (c : (Spec (.of T)).asOver (Spec (.of k)) ⟶ firstOver X ⊗ parameters R) (p),
      p ≫ π = c ≫ firstSnd X ▷ parameters R → ∀ h h',
        τ'.map (p ≫ f) (c ≫ firstFst X ▷ parameters R) h' =
          τ.map p (c ≫ firstFst X ▷ parameters R) h ≫ f)
    {T : Type u} [CommRing T] [Algebra k T] [Algebra R T] [IsScalarTower k R T]
    (c : (Spec (.of T)).asOver (Spec (.of R)) ⟶ firstOver (overParameters R X))
    (q : (Spec (.of T)).asOver (Spec (.of R)) ⟶ Over.mk (π ≫ snd X (parameters R)).left)
    (hq : q ≫ overParametersMap π = c ≫ firstSnd (overParameters R X))
    (k₁ : IsClose (q ≫ overParametersMap π) (c ≫ firstFst (overParameters R X)))
    (k₂ : IsClose ((q ≫ fR) ≫ overParametersMap π') (c ≫ firstFst (overParameters R X))) :
    τ'.toParameters.map (q ≫ fR) (c ≫ firstFst (overParameters R X)) k₂ =
      τ.toParameters.map q (c ≫ firstFst (overParameters R X)) k₁ ≫ fR := by
  obtain ⟨c', hc₁, hc₂⟩ : ∃ c', c' ≫ firstFst X ▷ parameters R =
      underBase R (snd X (parameters R)) (c ≫ firstFst (overParameters R X)) ∧
      c' ≫ firstSnd X ▷ parameters R =
        underBase R (snd X (parameters R)) (c ≫ firstSnd (overParameters R X)) :=
    ⟨neighbourhoodPoint c, neighbourhoodPoint_fst c, neighbourhoodPoint_snd c⟩
  have hq' : underBase R (π ≫ snd X (parameters R)) q ≫ π = c' ≫ firstSnd X ▷ parameters R := by
    rw [hc₂, ← underBase_comp_overBaseMap]; exact congrArg _ hq
  have hqf := underBase_comp_of_left _ _ f fR hfR q
  have l₁ : IsParameterClose T (underBase R (π ≫ snd X (parameters R)) q ≫ π)
      (underBase R (snd X (parameters R)) (c ≫ firstFst (overParameters R X))) := by
    rw [← underBase_comp_overBaseMap]; exact isParameterClose_underBase k₁
  have l₂ : IsParameterClose T (underBase R (π' ≫ snd X (parameters R)) (q ≫ fR) ≫ π')
      (underBase R (snd X (parameters R)) (c ≫ firstFst (overParameters R X))) := by
    rw [← underBase_comp_overBaseMap]; exact isParameterClose_underBase k₂
  apply Over.OverMorphism.ext
  change _ = (τ.toParameters.map q _ k₁).left ≫ fR.left
  refine (τ'.toParameters_map_left _ _ k₂ l₂).trans (Eq.trans ?_
    (congr (congrArg (fun a b => a ≫ b) (τ.toParameters_map_left _ _ k₁ l₁).symm) hfR.symm))
  have m₁ : IsParameterClose T (underBase R (π ≫ snd X (parameters R)) q ≫ π)
      (c' ≫ firstFst X ▷ parameters R) := hc₁ ▸ l₁
  have m₂ : IsParameterClose T ((underBase R (π ≫ snd X (parameters R)) q ≫ f) ≫ π')
      (c' ≫ firstFst X ▷ parameters R) := hc₁ ▸ hqf ▸ l₂
  exact (congrArg (fun m => m.left) (((τ'.map_congr hqf hc₁.symm (h' := m₂)).trans
    (h₁ c' _ hq' m₁ m₂)).trans (congrArg (· ≫ f) (τ.map_congr rfl hc₁))))

variable [Algebra ℚ k] [IsSeparated X.hom] [SmoothOfRelativeDimension 1 X.hom]

/-- **A map commuting with two transports with constant parameter to first order commutes with
them.** -/
theorem Transport.map_comp_of_firstOrder_parameter {Z' : Over (Spec (CommRingCat.of k))}
    {π' : Z' ⟶ X ⊗ parameters R} [IsAffineHom π.left] [IsAffineHom π'.left]
    (τ : Transport π fun T _ _ a b => IsParameterClose T a b)
    (τ' : Transport π' fun T _ _ a b => IsParameterClose T a b)
    (f : Z ⟶ Z') (hf : f ≫ π' = π)
    (h₁ : ∀ {T : Type u} [CommRing T] [Algebra k T]
      (c : (Spec (.of T)).asOver (Spec (.of k)) ⟶ firstOver X ⊗ parameters R) (p),
      p ≫ π = c ≫ firstSnd X ▷ parameters R → ∀ h h',
        τ'.map (p ≫ f) (c ≫ firstFst X ▷ parameters R) h' =
          τ.map p (c ≫ firstFst X ▷ parameters R) h ≫ f)
    {T : Type u} [CommRing T] [inst : Algebra k T] (p : (Spec (.of T)).asOver (Spec (.of k)) ⟶ Z)
    (b) (h : IsParameterClose T (p ≫ π) b) (h') :
    τ'.map (p ≫ f) b h' = τ.map p b h ≫ f := by
  let _ : Algebra R T :=
    (algHomEquivSpec.symm (p ≫ π ≫ snd X (parameters R))).toRingHom.toAlgebra
  have : IsScalarTower k R T := .of_algebraMap_eq fun r =>
    ((algHomEquivSpec.symm (p ≫ π ≫ snd X (parameters R))).commutes r).symm
  have : Algebra ℚ R := ((algebraMap k R).comp (algebraMap ℚ k)).toAlgebra
  have : IsAffineHom (overParametersMap π).left := ‹IsAffineHom π.left›
  have : IsAffineHom (overParametersMap π').left := ‹IsAffineHom π'.left›
  have hp : p.left ≫ (π ≫ snd X (parameters R)).left =
      Spec.map (CommRingCat.ofHom (algebraMap R T)) :=
    (congrArg CommaMorphism.left
      (Equiv.apply_symm_apply algHomEquivSpec (p ≫ π ≫ snd X (parameters R)))).symm
  have hb : b.left ≫ (snd X (parameters R)).left =
      Spec.map (CommRingCat.ofHom (algebraMap R T)) := by
    have e := congrArg (fun m => m.left) (h.2.symm.trans (Category.assoc _ _ _))
    exact e.trans hp
  obtain ⟨pR, hpR⟩ : ∃ pR, underBase R (π ≫ snd X (parameters R)) pR = p :=
    ⟨overBase R _ p hp, Over.OverMorphism.ext rfl⟩
  obtain ⟨bR, hbR⟩ : ∃ bR, underBase R (snd X (parameters R)) bR = b :=
    ⟨overBase R _ b hb, Over.OverMorphism.ext rfl⟩
  obtain ⟨fR, hfR, hfπ⟩ : ∃ fR : Over.mk (π ≫ snd X (parameters R)).left ⟶
      Over.mk (π' ≫ snd X (parameters R)).left,
      fR.left = f.left ∧ fR ≫ overParametersMap π' = overParametersMap π :=
    exists_overBaseHom (snd X (parameters R)) π f hf
  have hR : IsClose (pR ≫ overParametersMap π) bR :=
    isClose_of_underBase (by rw [underBase_comp_overBaseMap, hpR, hbR]; exact h)
  have hR' : IsClose ((pR ≫ fR) ≫ overParametersMap π') bR := by
    exact (congrArg (IsClose · bR) ((Category.assoc pR fR _).trans
      (congrArg (pR ≫ ·) hfπ))).mpr hR
  have hpf : underBase R (π' ≫ snd X (parameters R)) (pR ≫ fR) = p ≫ f :=
    hpR ▸ underBase_comp_of_left _ _ f fR hfR pR
  have key := congrArg (fun m => m.left) (τ.toParameters.map_comp_of_firstOrder_curve
    τ'.toParameters fR hfπ (fun {T'} _ _ c q hq k₁ k₂ => by
      let := restrictedAlgebra R (T := T')
      have : IsScalarTower k R T' := .of_algebraMap_eq fun _ => rfl
      exact firstOrder_overParameters τ τ' f fR hfR h₁ c q hq k₁ k₂) pR bR hR hR')
  apply Over.OverMorphism.ext
  have l : IsParameterClose T (underBase R (π ≫ snd X (parameters R)) pR ≫ π)
      (underBase R (snd X (parameters R)) bR) := by rw [hpR, hbR]; exact h
  have l' : IsParameterClose T (underBase R (π' ≫ snd X (parameters R)) (pR ≫ fR) ≫ π')
      (underBase R (snd X (parameters R)) bR) := by rw [hpf, hbR]; exact h'
  have e' := (congrArg (fun m => m.left) (τ'.map_congr (h := h') hpf.symm hbR.symm
    (h' := l'))).trans (τ'.toParameters_map_left (pR ≫ fR) bR hR' l').symm
  have e := (τ.toParameters_map_left pR bR hR l).trans
    (congrArg (fun m => m.left) (τ.map_congr (h := l) hpR hbR (h' := h)))
  exact e'.trans (key.trans (congr (congrArg (fun a b => a ≫ b) e) hfR))

end SatakeTheory.RankOne.DeRhamCrystal
