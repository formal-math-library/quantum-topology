import Canon.MainEquivalence.FreeAtlas
import Canon.Lemmas.ClassicalLanglands.TorsorDesc.Product
import Canon.Lemmas.MainEquivalence.NilpotentCone.FamilyMap
import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra

/-!
# Pushing bundles along a section of a line

Let `λ` be a cocharacter of a group `P` that contracts `P`: conjugation by `λ (t)` extends to
`t = 0`. For instance `P` is a Borel subgroup and `λ` is dominant. A bundle `E` for `P` and a line
`L` with a section `s` give another bundle, the push of `E` along `s`. Pairs of points of `E` and
of frames of `L` are mapped to it, and `(x p, l u)` goes to the image of `(x, l)` moved by the
conjugate of `p` by `λ (s (l))` and by `λ (u)`. Where `s` has no zeros the push is `E`. For the
canonical section of `O (D)` it is the modification of `E` by `λ` along `D`, and for `s = 0` it
comes from the centraliser of `λ`.

## Main definitions

* `AlgebraicGeometry.SchemeTorsor.CocycleMap`: maps of torsors equivariant along a cocycle.
* `MainEquivalence.Contraction`: contractions of a group.
* `MainEquivalence.SectionOfLine`: sections of lines.
* `MainEquivalence.PushMap`: the push of a bundle along a section.
* `MainEquivalence.TypePush`, `MainEquivalence.TypePush.IsPullbackFunction`: inverse images of
  functions on the bundles of a given type along the push.
* `MainEquivalence.CoefficientDatum.ofRoots`: the coefficient datum of such a function.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry Opposite
open ClassicalLanglands LanglandsTheory.BunPicard LanglandsStatement
open AlgebraicGeometry.SchemeTorsor (IsHomFamily)
open scoped MonObj

namespace AlgebraicGeometry.SchemeTorsor

variable {B : Scheme.{u}} {G G' : Over B} [GrpObj G] [GrpObj G'] {Y Y' : Over B}

/-- A map `κ` from `E × G` to `G'` is a cocycle if `κ (x, g h) = κ (x, g) κ (x g, h)`. -/
def IsCocycle (E : SchemeTorsor G Y) (κ : E.tot ⊗ G ⟶ G') : Prop :=
  ∀ {V : Over B} (x : V ⟶ E.tot) (g h : V ⟶ G),
    lift x (g * h) ≫ κ = (lift x g ≫ κ) * (lift (lift x g ≫ E.act) h ≫ κ)

/-- A map from a torsor under `G` to one under `G'`, over a map `q` of their bases, that is
equivariant along a cocycle `κ`. -/
structure CocycleMap (E : SchemeTorsor G Y') (κ : E.tot ⊗ G ⟶ G') (q : Y' ⟶ Y)
    (F : SchemeTorsor G' Y) where
  /-- The map of total spaces. -/
  hom : E.tot ⟶ F.tot
  hom_proj : hom ≫ F.proj = E.proj ≫ q
  act_hom : E.act ≫ hom = lift (fst E.tot G ≫ hom) κ ≫ F.act

end AlgebraicGeometry.SchemeTorsor

namespace MainEquivalence

section Contraction

variable (k : Type u) [CommRing k]

/-- The affine line as a monoid under multiplication. -/
abbrev lineMonoid : Over (Spec (CommRingCat.of k)) :=
  (Spec (.of (AddMonoidAlgebra k ℕ))).asOver (Spec (.of k))

/-- The multiplicative group. -/
abbrev lineUnits : Over (Spec (CommRingCat.of k)) :=
  (Spec (.of (AddMonoidAlgebra k ℤ))).asOver (Spec (.of k))

/-- The multiplicative group lies in the affine line. -/
def lineUnitsInclusion : lineUnits k ⟶ lineMonoid k :=
  algHomEquivSpec (AddMonoidAlgebra.mapDomainAlgHom k k (Nat.castAddMonoidHom ℤ))

variable {k}

/-- A *contraction* of a group `P`: a cocharacter and an action of the affine line by endomorphisms
of `P` that extends conjugation by the cocharacter. -/
structure Contraction (P : Over (Spec (CommRingCat.of k))) [GrpObj P] where
  /-- The cocharacter. -/
  cocharacter : lineUnits k ⟶ P
  isMonHom : IsMonHom cocharacter
  /-- The action. -/
  act : lineMonoid k ⊗ P ⟶ P
  isHomFamily : IsHomFamily act
  mul_act : ∀ {V : Over (Spec (CommRingCat.of k))} (a b : V ⟶ lineMonoid k) (p : V ⟶ P),
    lift (a * b) p ≫ act = lift a (lift b p ≫ act) ≫ act
  units_act : ∀ {V : Over (Spec (CommRingCat.of k))} (u : V ⟶ lineUnits k) (p : V ⟶ P),
    lift (u ≫ lineUnitsInclusion k) p ≫ act = (u ≫ cocharacter) * p * (u ≫ cocharacter)⁻¹

/-- A homomorphism that respects contractions. -/
structure Contraction.IsCompatible {P M : Over (Spec (CommRingCat.of k))} [GrpObj P] [GrpObj M]
    (c : Contraction P) (c' : Contraction M) (π : P ⟶ M) : Prop where
  cocharacter_comp : c.cocharacter ≫ π = c'.cocharacter
  act_comp : c.act ≫ π = (lineMonoid k ◁ π) ≫ c'.act

end Contraction

section Section

variable {k : Type u} [CommRing k] {Y Y' : Over (Spec (CommRingCat.of k))}

/-- A section of the line with the torsor of frames `L`: a function with `s (l u) u = s (l)`. -/
structure SectionOfLine (L : SchemeTorsor (lineUnits k) Y) where
  /-- The function. -/
  toFun : L.tot ⟶ lineMonoid k
  act_mul : (L.act ≫ toFun) * (snd L.tot (lineUnits k) ≫ lineUnitsInclusion k) =
    fst L.tot (lineUnits k) ≫ toFun

/-- The inverse image of a section. -/
def SectionOfLine.pullback {L : SchemeTorsor (lineUnits k) Y} (s : SectionOfLine L) (f : Y' ⟶ Y) :
    SectionOfLine (L.pullback f) where
  toFun := L.pullbackFst f ≫ s.toFun
  act_mul := by
    have h := lift (fst (L.pullback f).tot (lineUnits k) ≫ L.pullbackFst f)
      (snd (L.pullback f).tot (lineUnits k)) ≫= s.act_mul
    rwa [MonObj.comp_mul, lift_snd_assoc, lift_fst_assoc, ← L.act_pullbackFst_assoc,
      Category.assoc] at h

variable {P : Over (Spec (CommRingCat.of k))} [GrpObj P] (c : Contraction P)
  {L : SchemeTorsor (lineUnits k) Y} (s : SectionOfLine L)

/-- The cocycle of the push along a section. -/
def pushCocycle (E : SchemeTorsor P Y) : (E.prod L).tot ⊗ (P ⊗ lineUnits k) ⟶ P :=
  (lift (fst _ _ ≫ E.prodSnd L ≫ s.toFun) (snd _ _ ≫ fst P (lineUnits k)) ≫ c.act) *
    (snd _ _ ≫ snd P (lineUnits k) ≫ c.cocharacter)

/-- The torsor `F` is the push of `E` along the section `s`, up to a map `q` of the bases. -/
abbrev PushMap (E : SchemeTorsor P Y) {Y₀ : Over (Spec (CommRingCat.of k))} (q : Y ⟶ Y₀)
    (F : SchemeTorsor P Y₀) :=
  (E.prod L).CocycleMap (pushCocycle c s E) q F

end Section

section Types

variable {k : Type u} [CommRing k] {X P M G : Over (Spec (CommRingCat.of k))} [GrpObj P] [GrpObj M]
  [GrpObj G] {π : P ⟶ M} [IsMonHom π] [IsAffineHom M.hom] [Flat M.hom]
  [LocallyOfFinitePresentation M.hom] {V V₀ : BunPoint X M}

/-- The map from a bundle of type `V` to `V`. -/
def BundlesOfType.toType (E : BundlesOfType X π V) : E.right.torsor.tot ⟶ V.torsor.tot :=
  toInducedAlong π E.right.torsor ≫ E.hom.torsor.hom

theorem BundlesOfType.toType_proj (E : BundlesOfType X π V) : E.toType ≫ V.torsor.proj =
    E.right.torsor.proj ≫ X ◁ (algSpec (.of k)).map E.hom.map.op :=
  (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) E.hom.torsor.isPullback.w).trans
    (toInducedAlong_proj_assoc π E.right.torsor _))

/-- A section of a line for which `V₀` is the push of `V`. -/
structure TypePush (c : Contraction M) (V V₀ : BunPoint X M) where
  /-- The line. -/
  line : SchemeTorsor (lineUnits k) (X ⊗ (algSpec (.of k)).obj (op V.algebra))
  /-- The section. -/
  sec : SectionOfLine line
  /-- The map of the algebras. -/
  base : V₀.algebra ⟶ V.algebra
  /-- The push. -/
  map : PushMap c sec V.torsor (X ◁ (algSpec (.of k)).map base.op) V₀.torsor

namespace TypePush

variable {c' : Contraction M} (t : TypePush c' V V₀) (c : Contraction P)

/-- The map from the pairs of a point of a bundle of type `V` and of the line. -/
def pairMap (E : BundlesOfType X π V) :
    (E.right.torsor.prod (t.line.pullback (X ◁ (algSpec (.of k)).map E.hom.map.op))).tot ⟶
      (V.torsor.prod t.line).tot :=
  (V.torsor.isPullback_prodFst t.line).lift (E.right.torsor.prodFst _ ≫ E.toType)
    (E.right.torsor.prodSnd _ ≫ t.line.pullbackFst _) (by
      rw [Category.assoc, E.toType_proj, Category.assoc, t.line.pullbackFst_proj,
        ← Category.assoc, (E.right.torsor.isPullback_prodFst _).w, Category.assoc])

/-- The bundle `E₀` of type `V₀` is the push of the bundle `E` of type `V`. -/
structure Push (E : BundlesOfType X π V) (E₀ : BundlesOfType X π V₀) where
  /-- The map of the algebras. -/
  base : E₀.right.algebra ⟶ E.right.algebra
  map_comp_base : E₀.hom.map ≫ base = t.base ≫ E.hom.map
  /-- The push. -/
  map : PushMap c (t.sec.pullback (X ◁ (algSpec (.of k)).map E.hom.map.op)) E.right.torsor
    (X ◁ (algSpec (.of k)).map base.op) E₀.right.torsor
  hom_toType : map.hom ≫ E₀.toType = t.pairMap E ≫ t.map.hom

/-- The function `ψ` on the bundles of type `V` is the inverse image of the function `ψ₀` on those
of type `V₀` along the push. -/
def IsPullbackFunction (ψ : ∀ E : BundlesOfType X π V, E.right.algebra)
    (ψ₀ : ∀ E : BundlesOfType X π V₀, E.right.algebra) : Prop :=
  ∀ (E : BundlesOfType X π V) (E₀ : BundlesOfType X π V₀) (p : t.Push c E E₀),
    ψ E = p.base (ψ₀ E₀)

end TypePush

namespace CoefficientDatum

variable {j : P ⟶ G} [IsMonHom j] [IsAffineHom G.hom] [Flat G.hom]
  [LocallyOfFinitePresentation G.hom] {L : StackLine (bunStack X G)}
  {r : BunPoint X P ⥤ (squareRootGerbe L).obj}
  (i : r ⋙ (squareRootGerbeProj L).toFunctor ≅ inducedFunctor X j)

/-- The coefficient datum of a function on the bundles of type `V` and of square roots of the line
at all bundles for `P`. -/
abbrev ofRoots (V : BunPoint X M) (ψ : ∀ E : BundlesOfType X π V, E.right.algebra)
    (hψ : ∀ {E E' : BundlesOfType X π V} (m : E ⟶ E'), m.right.map (ψ E) = ψ E') :
    CoefficientDatum π j L where
  type := V
  point := StructuredArrow.proj _ _ ⋙ r
  iso := Functor.isoWhiskerLeft _ i
  function := ψ
  map_function := hψ

/-- Base changes of types that keep the functions give base changes of these data. -/
def ofRootsHom {V V' : BunPoint X M} {ψ : ∀ E : BundlesOfType X π V, E.right.algebra}
    {ψ' : ∀ E : BundlesOfType X π V', E.right.algebra}
    (hψ : ∀ {E E' : BundlesOfType X π V} (m : E ⟶ E'), m.right.map (ψ E) = ψ E')
    (hψ' : ∀ {E E' : BundlesOfType X π V'} (m : E ⟶ E'), m.right.map (ψ' E) = ψ' E') (m : V ⟶ V')
    (h : ∀ E : BundlesOfType X π V', ψ ((StructuredArrow.map m).obj E) = ψ' E) :
    (ofRoots i V ψ hψ).Hom (ofRoots i V' ψ' hψ') where
  type := m
  point := Iso.refl _
  toPoint_map _ := (congrArg (_ ≫ ·) ((squareRootGerbe L).p.map_id _)).trans (Category.comp_id _)
  function_map := h

end CoefficientDatum

end Types

end MainEquivalence

end
