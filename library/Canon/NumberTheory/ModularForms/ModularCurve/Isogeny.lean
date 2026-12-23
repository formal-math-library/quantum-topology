import Canon.NumberTheory.ModularForms.EichlerShimura.LAdic
import Canon.RepresentationTheory.GeometricLanglands.HeckeEigen
import Mathlib.AlgebraicGeometry.Morphisms.FlatRank
import Mathlib.GroupTheory.DoubleCoset
import Mathlib.NumberTheory.Padics.PadicIntegers

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open scoped Obj

noncomputable section

namespace AlgebraicGeometry.Scheme

universe u

variable {n p : ℕ} {S T U : Scheme.{u}}

/-- `φ : E → E'` is an isogeny of degree `d`: finite, flat, surjective, of rank `d`
at every point of `E'`; for `d = p` a `p`-isogeny.
See more: deligne-bourbaki-355, (3.13).
Catalogue: nt-def-the-functor-f-n-p-of-diagrams-of-p-isogenies-with-level-n-st. -/
def EllipticCurve.IsIsogenyOfDegree (d : ℕ) {E E' : EllipticCurve S} (φ : E ⟶ E') : Prop :=
  EllipticCurve.isogenies S φ ∧ ∀ y, ((CommGrp.forget _).map φ.hom).left.finrank y = d

variable (n p S)

/-- `(E, α)`: an elliptic curve over `S` with a level-`n` structure `α : E_n ≅ (ℤ/n)²`,
given by the basis `(P, Q) = α⁻¹(e₁, e₂)`.
See more: deligne-bourbaki-355, (3.13).
Catalogue: nt-def-the-functor-f-n-p-of-diagrams-of-p-isogenies-with-level-n-st. -/
structure LevelCurve where
  /-- The elliptic curve `E`. -/
  E : EllipticCurve S
  /-- First basis section of `α`. -/
  P : 𝟙_ (Over S) ⟶ E.obj.X
  /-- Second basis section of `α`. -/
  Q : 𝟙_ (Over S) ⟶ E.obj.X
  /-- `α` is a level-`n` structure. -/
  isLevelStructure : IsLevelStructure E.obj n P Q

/-- `M_n(S)`: isomorphism classes of `(E, α)`; an isomorphism is an isomorphism of
elliptic curves carrying `(P, Q)` to `(P', Q')`.
See more: deligne-bourbaki-355, (3.13).
Catalogue: nt-def-the-functor-f-n-p-of-diagrams-of-p-isogenies-with-level-n-st. -/
def LevelModuli : Type (u + 1) :=
  Quot fun A B : LevelCurve n S => ∃ e : A.E ≅ B.E,
    A.P ≫ (CommGrp.forget _).map e.hom.hom = B.P ∧
      A.Q ≫ (CommGrp.forget _).map e.hom.hom = B.Q

/-- A diagram (3.14): a `p`-isogeny `φ : E → E'` of curves with level-`n` structures
`α`, `α'`, compatible with `φ` (`φ` carries `(P, Q)` to `(P', Q')`).
See more: deligne-bourbaki-355, (3.13).
Catalogue: nt-def-the-functor-f-n-p-of-diagrams-of-p-isogenies-with-level-n-st. -/
structure HeckeDiagram where
  /-- The source `(E, α)`. -/
  source : LevelCurve n S
  /-- The target `(E', α')`. -/
  target : LevelCurve n S
  /-- The isogeny `φ : E → E'`. -/
  φ : source.E ⟶ target.E
  /-- `φ` is a `p`-isogeny. -/
  isIsogenyOfDegree : EllipticCurve.IsIsogenyOfDegree p φ
  /-- `α' ∘ φ = α`: `φ(P) = P'`. -/
  map_P : source.P ≫ (CommGrp.forget _).map φ.hom = target.P
  /-- `α' ∘ φ = α`: `φ(Q) = Q'`. -/
  map_Q : source.Q ≫ (CommGrp.forget _).map φ.hom = target.Q

/-- `F_{n,p}(S)`: isomorphism classes of diagrams (3.14); an isomorphism is a pair of
isomorphisms `E ≅ E₁`, `E' ≅ E'₁` commuting with the isogenies and the level structures.
See more: deligne-bourbaki-355, (3.13).
Catalogue: nt-def-the-functor-f-n-p-of-diagrams-of-p-isogenies-with-level-n-st. -/
def HeckeModuli : Type (u + 1) :=
  Quot fun A B : HeckeDiagram n p S => ∃ (e : A.source.E ≅ B.source.E)
    (e' : A.target.E ≅ B.target.E), A.φ ≫ e'.hom = e.hom ≫ B.φ ∧
      A.source.P ≫ (CommGrp.forget _).map e.hom.hom = B.source.P ∧
      A.source.Q ≫ (CommGrp.forget _).map e.hom.hom = B.source.Q ∧
      A.target.P ≫ (CommGrp.forget _).map e'.hom.hom = B.target.P ∧
      A.target.Q ≫ (CommGrp.forget _).map e'.hom.hom = B.target.Q

variable {n p S}

/-- `q₁ : F_{n,p}(S) → M_n(S)`, a diagram (3.14) ↦ its source `(E, E_n, α)`.
See more: deligne-bourbaki-355, (3.13).
Catalogue: nt-def-the-functor-f-n-p-of-diagrams-of-p-isogenies-with-level-n-st. -/
def HeckeModuli.sourceProj : HeckeModuli n p S → LevelModuli n S :=
  Quot.lift (fun D => Quot.mk _ D.source) fun _ _ ⟨e, _, _, hP, hQ, _, _⟩ =>
    Quot.sound ⟨e, hP, hQ⟩

/-- `q₂ : F_{n,p}(S) → M_n(S)`, a diagram (3.14) ↦ its target `(E', E'_n, α')`.
See more: deligne-bourbaki-355, (3.13).
Catalogue: nt-def-the-functor-f-n-p-of-diagrams-of-p-isogenies-with-level-n-st. -/
def HeckeModuli.targetProj : HeckeModuli n p S → LevelModuli n S :=
  Quot.lift (fun D => Quot.mk _ D.target) fun _ _ ⟨_, e', _, _, _, hP, hQ⟩ =>
    Quot.sound ⟨e', hP, hQ⟩

/-- Base change of elliptic curves along `f : T ⟶ S`, `E ↦ E ×_S T`: `Over.pullback f` on
commutative group objects; proper, smooth of relative dimension 1 and geometrically connected
are stable under base change.
See more: deligne-bourbaki-355, (3.13).
Catalogue: nt-def-the-functor-f-n-p-of-diagrams-of-p-isogenies-with-level-n-st. -/
def EllipticCurve.pullback (f : T ⟶ S) : EllipticCurve S ⥤ EllipticCurve T :=
  (IsEllipticCurve T).lift ((IsEllipticCurve S).ι ⋙ (Over.pullback f).mapCommGrp) fun E => by
    have := smoothOfRelativeDimension_isStableUnderBaseChange (n := 1)
    exact ⟨MorphismProperty.of_isPullback (IsPullback.of_hasPullback _ _) E.property.1,
      MorphismProperty.of_isPullback (IsPullback.of_hasPullback _ _) E.property.2.1,
      MorphismProperty.of_isPullback (IsPullback.of_hasPullback _ _) E.property.2.2⟩

/-- Base change along `𝟙 S` is the identity, `E ×_S S ≅ E`.
See more: deligne-bourbaki-355, (3.13).
Catalogue: nt-def-the-functor-f-n-p-of-diagrams-of-p-isogenies-with-level-n-st. -/
def EllipticCurve.pullbackId (S : Scheme.{u}) : EllipticCurve.pullback (𝟙 S) ≅ 𝟭 _ :=
  NatIso.ofComponents (fun E => (IsEllipticCurve S).isoMk
      (((Functor.mapCommGrpNatIso Over.pullbackId).app E.obj) ≪≫
        Functor.mapCommGrpIdIso.app E.obj)) fun φ => by
    ext1
    exact ((Functor.mapCommGrpNatIso Over.pullbackId ≪≫ Functor.mapCommGrpIdIso).hom.naturality
      φ.hom)

/-- Base change along `g ≫ f` is base change along `f`, then along `g`.
See more: deligne-bourbaki-355, (3.13).
Catalogue: nt-def-the-functor-f-n-p-of-diagrams-of-p-isogenies-with-level-n-st. -/
def EllipticCurve.pullbackComp (f : T ⟶ S) (g : U ⟶ T) :
    EllipticCurve.pullback (g ≫ f) ≅ EllipticCurve.pullback f ⋙ EllipticCurve.pullback g :=
  NatIso.ofComponents (fun E => (IsEllipticCurve U).isoMk
      (((Functor.mapCommGrpNatIso (Over.pullbackComp g f)).app E.obj) ≪≫
        Functor.mapCommGrpCompIso.app E.obj)) fun φ => by
    ext1
    exact ((Functor.mapCommGrpNatIso (Over.pullbackComp g f) ≪≫
      Functor.mapCommGrpCompIso).hom.naturality φ.hom)

/-- The base change `P_T = ε ≫ f^*P : T → E ×_S T` of a section `P : S → E`.
See more: deligne-bourbaki-355, (3.13).
Catalogue: nt-def-the-functor-f-n-p-of-diagrams-of-p-isogenies-with-level-n-st. -/
def EllipticCurve.pullbackSection (f : T ⟶ S) {E : EllipticCurve S}
    (P : 𝟙_ (Over S) ⟶ E.obj.X) :
    𝟙_ (Over T) ⟶ ((EllipticCurve.pullback f).obj E).obj.X :=
  Functor.LaxMonoidal.ε (Over.pullback f) ≫ (Over.pullback f).map P

/-- Base change of `(E, α)` along `f : T ⟶ S`: `(E ×_S T, P_T, Q_T)`. Level structures are
stable under base change: on a geometric point `x` of `T` the `n`-torsion of `E ×_S T` is that
of `E` at `f ∘ x` (adjunction `Over.map f ⊣ Over.pullback f`).
See more: deligne-bourbaki-355, (3.13).
Catalogue: nt-def-the-functor-f-n-p-of-diagrams-of-p-isogenies-with-level-n-st. -/
def LevelCurve.pullback (f : T ⟶ S) (A : LevelCurve n S) : LevelCurve n T where
  E := (EllipticCurve.pullback f).obj A.E
  P := EllipticCurve.pullbackSection f A.P
  Q := EllipticCurve.pullbackSection f A.Q
  isLevelStructure := by
    have h := A.isLevelStructure
    have tors (R : 𝟙_ (Over S) ⟶ A.E.obj.X) (hR : R ∈ torsionPoints A.E.obj n _) :
        EllipticCurve.pullbackSection f R ∈
          torsionPoints ((EllipticCurve.pullback f).obj A.E).obj n _ := by
      rw [torsionPoints, MonoidHom.mem_ker, powMonoidHom_apply] at hR ⊢
      change (Functor.LaxMonoidal.ε (Over.pullback f) ≫ (Over.pullback f).map R :
        𝟙_ (Over T) ⟶ (Over.pullback f).obj A.E.obj.X) ^ n = 1
      have h1 : ((Over.pullback f).map R) ^ n = (Over.pullback f).map (R ^ n) := by
        simpa only [Functor.homMonoidHom_apply] using
          (map_pow (Over.pullback f).homMonoidHom R n).symm
      rw [← MonObj.comp_pow, h1, hR, Functor.map_one, MonObj.comp_one]
    refine ⟨tors A.P h.1, tors A.Q h.2.1, fun K _ _ x y hy => ?_⟩
    let β : (Over.mk (x ≫ f) ⟶ A.E.obj.X) ≃*
        (Over.mk x ⟶ (Over.pullback f).obj A.E.obj.X) :=
      { (Over.mapPullbackAdj f).homEquiv (Over.mk x) A.E.obj.X with
        map_mul' := fun a b => by
          change (Over.mapPullbackAdj f).homEquiv _ _ _ =
            (Over.mapPullbackAdj f).homEquiv _ _ _ * (Over.mapPullbackAdj f).homEquiv _ _ _
          rw [Adjunction.homEquiv_unit, Adjunction.homEquiv_unit, Adjunction.homEquiv_unit,
            Functor.map_mul, MonObj.comp_mul] }
    have hβ (R : 𝟙_ (Over S) ⟶ A.E.obj.X) : β (toUnit _ ≫ R) =
        toUnit (Over.mk x) ≫ Functor.LaxMonoidal.ε (Over.pullback f) ≫
          (Over.pullback f).map R := by
      change (Over.mapPullbackAdj f).homEquiv _ _ _ = _
      rw [Adjunction.homEquiv_unit, Functor.map_comp]
      simp only [← Category.assoc]
      congr 1
      exact (cancel_mono (Functor.Monoidal.εIso (Over.pullback f)).inv).1 (toUnit_unique _ _)
    let y' : Over.mk x ⟶ (Over.pullback f).obj A.E.obj.X := y
    have hy2 : y' ^ n = 1 := hy
    have hy' : β.symm y' ∈ torsionPoints A.E.obj n (Over.mk (x ≫ f)) := by
      rw [torsionPoints, MonoidHom.mem_ker, powMonoidHom_apply, ← map_pow, hy2, map_one]
    obtain ⟨ab, hab, huniq⟩ := h.2.2 K (x ≫ f) _ hy'
    refine ⟨ab, ?_, fun ab' hab' => huniq ab' (β.injective ?_)⟩
    · change (toUnit (Over.mk x) ≫ Functor.LaxMonoidal.ε (Over.pullback f) ≫
          (Over.pullback f).map A.P : Over.mk x ⟶ (Over.pullback f).obj A.E.obj.X) ^ ab.1.val *
        (toUnit (Over.mk x) ≫ Functor.LaxMonoidal.ε (Over.pullback f) ≫
          (Over.pullback f).map A.Q) ^ ab.2.val = y'
      rw [← hβ, ← hβ, ← map_pow, ← map_pow, ← map_mul, hab, MulEquiv.apply_symm_apply]
    · have hab'' : (toUnit (Over.mk x) ≫ Functor.LaxMonoidal.ε (Over.pullback f) ≫
          (Over.pullback f).map A.P : Over.mk x ⟶ (Over.pullback f).obj A.E.obj.X) ^ ab'.1.val *
          (toUnit (Over.mk x) ≫ Functor.LaxMonoidal.ε (Over.pullback f) ≫
            (Over.pullback f).map A.Q) ^ ab'.2.val = y' := hab'
      rw [map_mul, map_pow, map_pow, hβ, hβ, hab'', MulEquiv.apply_symm_apply]

/-- Base change of a diagram (3.14) along `f : T ⟶ S`: `φ_T : E_T → E'_T` with the base-changed
level structures. Isogenies of degree `d` are stable under base change: the square of `φ_T`
over `φ` is cartesian (`Scheme.Hom.finrank_of_isPullback`), and `(φ(P))_T = φ_T(P_T)`.
See more: deligne-bourbaki-355, (3.13).
Catalogue: nt-def-the-functor-f-n-p-of-diagrams-of-p-isogenies-with-level-n-st. -/
def HeckeDiagram.pullback (f : T ⟶ S) (D : HeckeDiagram n p S) : HeckeDiagram n p T where
  source := D.source.pullback f
  target := D.target.pullback f
  φ := (EllipticCurve.pullback f).map D.φ
  isIsogenyOfDegree := by
    have sq {X Y : Over S} (g : X ⟶ Y) : IsPullback (pullback.fst X.hom f)
        ((Over.pullback f).map g).left g.left (pullback.fst Y.hom f) := by
      have e1 : ((Over.pullback f).map g).left ≫ pullback.snd Y.hom f =
          pullback.snd X.hom f := by
        simp only [Over.pullback_map_left]; exact pullback.lift_snd _ _ _
      have e2 : ((Over.pullback f).map g).left ≫ pullback.fst Y.hom f =
          pullback.fst X.hom f ≫ g.left := by
        simp only [Over.pullback_map_left]; exact pullback.lift_fst _ _ _
      refine (IsPullback.of_right ?_ e2 (IsPullback.of_hasPullback Y.hom f).flip).flip
      rw [e1, Over.w g]
      exact (IsPullback.of_hasPullback _ _).flip
    have sqφ := sq ((CommGrp.forget _).map D.φ.hom)
    obtain ⟨⟨h1, h2, h3⟩, h4⟩ := D.isIsogenyOfDegree
    refine ⟨⟨MorphismProperty.of_isPullback sqφ h1, MorphismProperty.of_isPullback sqφ h2,
      MorphismProperty.of_isPullback sqφ h3⟩, fun y => ?_⟩
    exact (Scheme.Hom.finrank_of_isPullback _ _ _ _ sqφ y).trans (h4 _)
  map_P := (Category.assoc _ _ _).trans
    (congrArg _ (((Over.pullback f).map_comp _ _).symm.trans (congrArg _ D.map_P)))
  map_Q := (Category.assoc _ _ _).trans
    (congrArg _ (((Over.pullback f).map_comp _ _).symm.trans (congrArg _ D.map_Q)))

/-- `M_n(f) : M_n(S) → M_n(T)`, the class of `(E, α)` ↦ the class of its base change.
See more: deligne-bourbaki-355, (3.13).
Catalogue: nt-def-the-functor-f-n-p-of-diagrams-of-p-isogenies-with-level-n-st. -/
def LevelModuli.map (f : T ⟶ S) : LevelModuli n S → LevelModuli n T :=
  Quot.lift (fun A => Quot.mk _ (A.pullback f)) fun _ _ ⟨e, hP, hQ⟩ =>
    Quot.sound ⟨(EllipticCurve.pullback f).mapIso e,
      (Category.assoc _ _ _).trans
        (congrArg _ (((Over.pullback f).map_comp _ _).symm.trans (congrArg _ hP))),
      (Category.assoc _ _ _).trans
        (congrArg _ (((Over.pullback f).map_comp _ _).symm.trans (congrArg _ hQ)))⟩

/-- `F_{n,p}(f) : F_{n,p}(S) → F_{n,p}(T)`, the class of a diagram (3.14) ↦ the class of its
base change.
See more: deligne-bourbaki-355, (3.13).
Catalogue: nt-def-the-functor-f-n-p-of-diagrams-of-p-isogenies-with-level-n-st. -/
def HeckeModuli.map (f : T ⟶ S) : HeckeModuli n p S → HeckeModuli n p T :=
  Quot.lift (fun D => Quot.mk _ (D.pullback f)) fun _ _ ⟨e, e', hφ, hP, hQ, hP', hQ'⟩ =>
    Quot.sound ⟨(EllipticCurve.pullback f).mapIso e, (EllipticCurve.pullback f).mapIso e',
      ((EllipticCurve.pullback f).map_comp _ _).symm.trans
        ((congrArg (EllipticCurve.pullback f).map hφ).trans
          ((EllipticCurve.pullback f).map_comp _ _)),
      (Category.assoc _ _ _).trans
        (congrArg _ (((Over.pullback f).map_comp _ _).symm.trans (congrArg _ hP))),
      (Category.assoc _ _ _).trans
        (congrArg _ (((Over.pullback f).map_comp _ _).symm.trans (congrArg _ hQ))),
      (Category.assoc _ _ _).trans
        (congrArg _ (((Over.pullback f).map_comp _ _).symm.trans (congrArg _ hP'))),
      (Category.assoc _ _ _).trans
        (congrArg _ (((Over.pullback f).map_comp _ _).symm.trans (congrArg _ hQ')))⟩

variable (n p) in
/-- The functor `M_n : Schemeᵒᵖ ⥤ Type`, `S ↦ M_n(S)`, with base change; `P_S = P` under
`E ×_S S ≅ E` and `P_{g ≫ f} = (P_f)_g` under `E ×_S U ≅ (E ×_S T) ×_T U`.
See more: deligne-bourbaki-355, (3.13).
Catalogue: nt-def-the-functor-f-n-p-of-diagrams-of-p-isogenies-with-level-n-st. -/
def levelModuliFunctor : Scheme.{u}ᵒᵖ ⥤ Type (u + 1) where
  obj S := LevelModuli n S.unop
  map f := TypeCat.ofHom (LevelModuli.map f.unop)
  map_id S := ConcreteCategory.hom_ext _ _ fun x => by
    have hid {E : EllipticCurve S.unop} (P : 𝟙_ (Over S.unop) ⟶ E.obj.X) :
        EllipticCurve.pullbackSection (𝟙 S.unop) P ≫
          (CommGrp.forget _).map ((EllipticCurve.pullbackId S.unop).hom.app E).hom = P := by
      change Functor.LaxMonoidal.ε (Over.pullback (𝟙 S.unop)) ≫
        (Over.pullback (𝟙 S.unop)).map P ≫ (Over.pullbackId.hom.app E.obj.X ≫ 𝟙 _) = P
      rw [Category.comp_id, NatTrans.naturality, ← Category.assoc]
      exact (congrArg (· ≫ P) (toUnit_unique _ _)).trans (Category.id_comp P)
    induction x using Quot.ind with | mk A => ?_
    exact Quot.sound ⟨(EllipticCurve.pullbackId _).app A.E, hid A.P, hid A.Q⟩
  map_comp f g := ConcreteCategory.hom_ext _ _ fun x => by
    have hcomp {E : EllipticCurve _} (P : 𝟙_ (Over _) ⟶ E.obj.X) :
        EllipticCurve.pullbackSection (g.unop ≫ f.unop) P ≫ (CommGrp.forget _).map
          ((EllipticCurve.pullbackComp f.unop g.unop).hom.app E).hom =
        EllipticCurve.pullbackSection g.unop (EllipticCurve.pullbackSection f.unop P) := by
      change Functor.LaxMonoidal.ε (Over.pullback (g.unop ≫ f.unop)) ≫
          (Over.pullback (g.unop ≫ f.unop)).map P ≫
            ((Over.pullbackComp g.unop f.unop).hom.app E.obj.X ≫ 𝟙 _) =
        Functor.LaxMonoidal.ε (Over.pullback g.unop) ≫ (Over.pullback g.unop).map
          (Functor.LaxMonoidal.ε (Over.pullback f.unop) ≫ (Over.pullback f.unop).map P)
      rw [Category.comp_id, NatTrans.naturality, Functor.map_comp, ← Category.assoc,
        ← Category.assoc]
      congr 1
      have : IsIso (Functor.LaxMonoidal.ε (Over.pullback g.unop) ≫
          (Over.pullback g.unop).map (Functor.LaxMonoidal.ε (Over.pullback f.unop))) :=
        inferInstance
      exact (cancel_mono (inv (Functor.LaxMonoidal.ε (Over.pullback g.unop) ≫
        (Over.pullback g.unop).map (Functor.LaxMonoidal.ε (Over.pullback f.unop))))).1
          (toUnit_unique _ _)
    induction x using Quot.ind with | mk A => ?_
    exact Quot.sound ⟨(EllipticCurve.pullbackComp f.unop g.unop).app A.E, hcomp A.P, hcomp A.Q⟩

variable (n p) in
/-- The functor `F_{n,p} : Schemeᵒᵖ ⥤ Type`, `S ↦ F_{n,p}(S)`, with base change; `P_S = P`
under `E ×_S S ≅ E` and `P_{g ≫ f} = (P_f)_g` under `E ×_S U ≅ (E ×_S T) ×_T U`.
See more: deligne-bourbaki-355, (3.13).
Catalogue: nt-def-the-functor-f-n-p-of-diagrams-of-p-isogenies-with-level-n-st. -/
def heckeModuliFunctor : Scheme.{u}ᵒᵖ ⥤ Type (u + 1) where
  obj S := HeckeModuli n p S.unop
  map f := TypeCat.ofHom (HeckeModuli.map f.unop)
  map_id S := ConcreteCategory.hom_ext _ _ fun x => by
    have hid {E : EllipticCurve S.unop} (P : 𝟙_ (Over S.unop) ⟶ E.obj.X) :
        EllipticCurve.pullbackSection (𝟙 S.unop) P ≫
          (CommGrp.forget _).map ((EllipticCurve.pullbackId S.unop).hom.app E).hom = P := by
      change Functor.LaxMonoidal.ε (Over.pullback (𝟙 S.unop)) ≫
        (Over.pullback (𝟙 S.unop)).map P ≫ (Over.pullbackId.hom.app E.obj.X ≫ 𝟙 _) = P
      rw [Category.comp_id, NatTrans.naturality, ← Category.assoc]
      exact (congrArg (· ≫ P) (toUnit_unique _ _)).trans (Category.id_comp P)
    induction x using Quot.ind with | mk D => ?_
    exact Quot.sound ⟨(EllipticCurve.pullbackId _).app D.source.E,
      (EllipticCurve.pullbackId _).app D.target.E,
      (EllipticCurve.pullbackId _).hom.naturality D.φ,
      hid D.source.P, hid D.source.Q, hid D.target.P, hid D.target.Q⟩
  map_comp f g := ConcreteCategory.hom_ext _ _ fun x => by
    have hcomp {E : EllipticCurve _} (P : 𝟙_ (Over _) ⟶ E.obj.X) :
        EllipticCurve.pullbackSection (g.unop ≫ f.unop) P ≫ (CommGrp.forget _).map
          ((EllipticCurve.pullbackComp f.unop g.unop).hom.app E).hom =
        EllipticCurve.pullbackSection g.unop (EllipticCurve.pullbackSection f.unop P) := by
      change Functor.LaxMonoidal.ε (Over.pullback (g.unop ≫ f.unop)) ≫
          (Over.pullback (g.unop ≫ f.unop)).map P ≫
            ((Over.pullbackComp g.unop f.unop).hom.app E.obj.X ≫ 𝟙 _) =
        Functor.LaxMonoidal.ε (Over.pullback g.unop) ≫ (Over.pullback g.unop).map
          (Functor.LaxMonoidal.ε (Over.pullback f.unop) ≫ (Over.pullback f.unop).map P)
      rw [Category.comp_id, NatTrans.naturality, Functor.map_comp, ← Category.assoc,
        ← Category.assoc]
      congr 1
      have : IsIso (Functor.LaxMonoidal.ε (Over.pullback g.unop) ≫
          (Over.pullback g.unop).map (Functor.LaxMonoidal.ε (Over.pullback f.unop))) :=
        inferInstance
      exact (cancel_mono (inv (Functor.LaxMonoidal.ε (Over.pullback g.unop) ≫
        (Over.pullback g.unop).map (Functor.LaxMonoidal.ε (Over.pullback f.unop))))).1
          (toUnit_unique _ _)
    induction x using Quot.ind with | mk D => ?_
    exact Quot.sound ⟨(EllipticCurve.pullbackComp f.unop g.unop).app D.source.E,
      (EllipticCurve.pullbackComp f.unop g.unop).app D.target.E,
      (EllipticCurve.pullbackComp f.unop g.unop).hom.naturality D.φ,
      hcomp D.source.P, hcomp D.source.Q, hcomp D.target.P, hcomp D.target.Q⟩

variable (n p) in
/-- `q₁ : F_{n,p} ⟶ M_n`, the natural transformation with components `HeckeModuli.sourceProj`.
See more: deligne-bourbaki-355, (3.13).
Catalogue: nt-def-the-functor-f-n-p-of-diagrams-of-p-isogenies-with-level-n-st. -/
def heckeModuliFunctor.sourceProj : heckeModuliFunctor n p ⟶ levelModuliFunctor.{u} n where
  app S := TypeCat.ofHom HeckeModuli.sourceProj
  naturality _ _ _ := ConcreteCategory.hom_ext _ _ fun x => by
    induction x using Quot.ind
    rfl

variable (n p) in
/-- `q₂ : F_{n,p} ⟶ M_n`, the natural transformation with components `HeckeModuli.targetProj`.
See more: deligne-bourbaki-355, (3.13).
Catalogue: nt-def-the-functor-f-n-p-of-diagrams-of-p-isogenies-with-level-n-st. -/
def heckeModuliFunctor.targetProj : heckeModuliFunctor n p ⟶ levelModuliFunctor.{u} n where
  app S := TypeCat.ofHom HeckeModuli.targetProj
  naturality _ _ _ := ConcreteCategory.hom_ext _ _ fun x => by
    induction x using Quot.ind
    rfl

end AlgebraicGeometry.Scheme

namespace Matrix.GeneralLinearGroup

variable (p : ℕ) [Fact p.Prime]

/-- `diag(pⁱ, pʲ) ∈ GL₂(ℚ_p)`.
See more: deligne-bourbaki-355, §3, unnumbered (between (3.12) and (3.13)).
See more: frenkel-lectures-langlands-cft, equations (1.11)-(1.12), p. 22.
Catalogue: nt-not-hecke-operator-t-p. -/
def padicDiagonal (i j : ℕ) : GL (Fin 2) ℚ_[p] :=
  mkOfDetNeZero (diagonal ![(p : ℚ_[p]) ^ i, (p : ℚ_[p]) ^ j]) (by
    simp only [det_diagonal, Fin.prod_univ_two, Fin.isValue, cons_val_zero, cons_val_one,
      cons_val_fin_one, ne_eq, mul_eq_zero, pow_eq_zero_iff', Nat.cast_eq_zero,
      (Fact.out : p.Prime).ne_zero, false_and, or_self, not_false_eq_true])

variable (Ω : Type*) [CommRing Ω]

open scoped Classical in
/-- `T_p ∈ H(GL₂(ℚ_p), GL₂(ℤ_p))`: the indicator of the double coset
`GL₂(ℤ_p) diag(1, p) GL₂(ℤ_p)`.
See more: deligne-bourbaki-355, §3, unnumbered (between (3.12) and (3.13)).
See more: frenkel-lectures-langlands-cft, equations (1.11)-(1.12), p. 22.
Catalogue: nt-not-hecke-operator-t-p. -/
def heckeT : GL (Fin 2) ℚ_[p] → Ω :=
  (DoubleCoset.doubleCoset (padicDiagonal p 0 1) (padicIntSubgroup p)
    (padicIntSubgroup p)).indicator 1

open scoped Classical in
/-- `R_p ∈ H(GL₂(ℚ_p), GL₂(ℤ_p))`: the indicator of the double coset
`GL₂(ℤ_p) diag(p, p) GL₂(ℤ_p) = p GL₂(ℤ_p)`.
See more: deligne-bourbaki-355, §3, unnumbered (between (3.12) and (3.13)).
See more: frenkel-lectures-langlands-cft, equations (1.11)-(1.12), p. 22.
Catalogue: nt-not-hecke-operator-t-p. -/
def heckeR : GL (Fin 2) ℚ_[p] → Ω :=
  (DoubleCoset.doubleCoset (padicDiagonal p 1 1) (padicIntSubgroup p)
    (padicIntSubgroup p)).indicator 1

end Matrix.GeneralLinearGroup
