import Canon.Lemmas.CategoryTheory.CompEq
import Canon.Lemmas.MainEquivalence.MovingDivisors.FramePositions
import Canon.Lemmas.MainEquivalence.Push.PartArrows

/-!
# Functions of the position of frames

Let `s` be a section of a line over a family `S`, and let a bundle `E` for `G` over an algebra over
`S` be isomorphic, where `s` has no zeros, to the bundle induced from a bundle `F` for `P`.  The
triples of a point of `E`, one of `F` and a frame of the line have a position, an element of `G`,
where `s` has no zeros.  So functions on `G` are functions on the triples there, and some of them
extend after multiplication by a power of `s`.

## Main definitions

* `MainEquivalence.torsorTriples`: the triples of points of three torsors over a chain of maps.
* `MainEquivalence.tripleFrames`: the triples, as a torsor; `MainEquivalence.tripleMap`: inverse
  images.
* `MainEquivalence.IsPositionFunction`: the extensions of functions of the position.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry Opposite
open ClassicalLanglands LanglandsTheory.BunPicard
open AlgebraicGeometry.SchemeTorsor (MapOver prodMapOver)
open scoped MonObj

namespace MainEquivalence

section Torsors

variable {B : Scheme.{u}} {P G H Y₀ Y Z Z' : Over B} [GrpObj P] [GrpObj G] [GrpObj H]

section Triples

variable (F : SchemeTorsor P Y₀) (ℓ : SchemeTorsor H Y) (g : Y ⟶ Y₀) (f : Z ⟶ Y)
  (E : SchemeTorsor G Z)

/-- The triples of points of torsors over `Z`, `Y₀` and `Y` over one point of `Z`. -/
def torsorTriples : SchemeTorsor (G ⊗ (P ⊗ H)) Z :=
  E.prod (((F.pullback g).prod ℓ).pullback f)

/-- The point of `F`. -/
def torsorTriplesSnd : (torsorTriples F ℓ g f E).tot ⟶ F.tot :=
  E.prodSnd _ ≫ SchemeTorsor.pullbackFst _ _ ≫ SchemeTorsor.prodFst _ _ ≫ F.pullbackFst _

/-- The point of `ℓ`. -/
def torsorTriplesThd : (torsorTriples F ℓ g f E).tot ⟶ ℓ.tot :=
  E.prodSnd _ ≫ SchemeTorsor.pullbackFst _ _ ≫ SchemeTorsor.prodSnd _ _

end Triples

variable {F : SchemeTorsor P Y₀} {ℓ : SchemeTorsor H Y} {g : Y ⟶ Y₀} {f : Z ⟶ Y} {f' : Z' ⟶ Y}
  {E : SchemeTorsor G Z} {E' : SchemeTorsor G Z'} {b : Z' ⟶ Z} (e : MapOver b E' E)
  (w : b ≫ f = f')

/-- The map of triples given by a map of the first torsors. -/
def torsorTriplesMap : MapOver b (torsorTriples F ℓ g f' E') (torsorTriples F ℓ g f E) :=
  prodMapOver e ((MapOver.ofPullback _ _).lift (.ofPullback _ _) _ w)

theorem torsorTriplesMap_snd : CompEq (torsorTriplesMap (F := F) (ℓ := ℓ) (g := g) e w).hom
    (torsorTriplesSnd F ℓ g f E) (torsorTriplesSnd F ℓ g f' E') :=
  (SchemeTorsor.prodMapOver_hom_snd_assoc _ _ _).trans
    (congrArg (_ ≫ ·) (MapOver.lift_hom_fst_assoc _ _ _ _ _))

theorem torsorTriplesMap_thd : CompEq (torsorTriplesMap (F := F) (ℓ := ℓ) (g := g) e w).hom
    (torsorTriplesThd F ℓ g f E) (torsorTriplesThd F ℓ g f' E') :=
  (SchemeTorsor.prodMapOver_hom_snd_assoc _ _ _).trans
    (congrArg (_ ≫ ·) (MapOver.lift_hom_fst_assoc _ _ _ _ _))

end Torsors

variable {k : Type u} [CommRing k] {X P G : Over (Spec (CommRingCat.of k))} [GrpObj P] [GrpObj G]
  {A₀ S A A' : CommAlgCat.{u} k}

section Frames

variable (F : SchemeTorsor P (X ⊗ (algSpec (.of k)).obj (op A₀)))
  (ℓ : SchemeTorsor (lineUnits k) (X ⊗ (algSpec (.of k)).obj (op S))) (g : A₀ ⟶ S)
  (f : S ⟶ A) (E : SchemeTorsor G (X ⊗ (algSpec (.of k)).obj (op A)))

/-- **The triples** of a point of `E`, one of `F` and a frame of the line, over one point. -/
def tripleFrames : SchemeTorsor (G ⊗ (P ⊗ lineUnits k)) (X ⊗ (algSpec (.of k)).obj (op A)) :=
  torsorTriples F ℓ (X ◁ (algSpec (.of k)).map g.op) (X ◁ (algSpec (.of k)).map f.op) E

/-- The point of `E`. -/
def tripleFst : (tripleFrames F ℓ g f E).tot ⟶ E.tot :=
  E.prodFst _

/-- The point of `F`. -/
def tripleSnd : (tripleFrames F ℓ g f E).tot ⟶ F.tot :=
  torsorTriplesSnd _ _ _ _ _

/-- The frame of the line. -/
def tripleLine : (tripleFrames F ℓ g f E).tot ⟶ ℓ.tot :=
  torsorTriplesThd _ _ _ _ _

end Frames

variable {F : SchemeTorsor P (X ⊗ (algSpec (.of k)).obj (op A₀))}
  {ℓ : SchemeTorsor (lineUnits k) (X ⊗ (algSpec (.of k)).obj (op S))} {g : A₀ ⟶ S}
  {f : S ⟶ A} {E : SchemeTorsor G (X ⊗ (algSpec (.of k)).obj (op A))}

section Map

variable {f' : S ⟶ A'} {E' : SchemeTorsor G (X ⊗ (algSpec (.of k)).obj (op A'))} {φ : A ⟶ A'}
  (e : MapOver (X ◁ (algSpec (.of k)).map φ.op) E' E) (hf : f ≫ φ = f')

/-- The map from the triples of an inverse image. -/
def tripleMap : MapOver (X ◁ (algSpec (.of k)).map φ.op) (tripleFrames F ℓ g f' E')
    (tripleFrames F ℓ g f E) :=
  torsorTriplesMap e ((whiskerLeft_algSpec_comp X f φ).trans (by rw [hf]))

@[reassoc]
theorem tripleMap_fst : (tripleMap (F := F) (ℓ := ℓ) (g := g) e hf).hom ≫ tripleFst F ℓ g f E =
    tripleFst F ℓ g f' E' ≫ e.hom :=
  SchemeTorsor.prodMapOver_hom_fst _ _

theorem tripleMap_snd : (tripleMap (F := F) (ℓ := ℓ) (g := g) e hf).hom ≫ tripleSnd F ℓ g f E =
    tripleSnd F ℓ g f' E' :=
  CompEq.eq (torsorTriplesMap_snd _ _)

theorem tripleMap_snd_assoc {Z : Over (Spec (CommRingCat.of k))} (h : F.tot ⟶ Z) :
    (tripleMap (F := F) (ℓ := ℓ) (g := g) e hf).hom ≫ tripleSnd F ℓ g f E ≫ h =
      tripleSnd F ℓ g f' E' ≫ h :=
  (Category.assoc _ _ _).symm.trans (congrArg (· ≫ h) (tripleMap_snd e hf))

theorem tripleMap_line : (tripleMap (F := F) (ℓ := ℓ) (g := g) e hf).hom ≫ tripleLine F ℓ g f E =
    tripleLine F ℓ g f' E' :=
  CompEq.eq (torsorTriplesMap_thd _ _)

theorem tripleMap_line_assoc {Z : Over (Spec (CommRingCat.of k))} (h : ℓ.tot ⟶ Z) :
    (tripleMap (F := F) (ℓ := ℓ) (g := g) e hf).hom ≫ tripleLine F ℓ g f E ≫ h =
      tripleLine F ℓ g f' E' ≫ h :=
  (Category.assoc _ _ _).symm.trans (congrArg (· ≫ h) (tripleMap_line e hf))

end Map

variable {s : SectionOfLine ℓ} {j : P ⟶ G} [IsMonHom j] [IsAffineHom G.hom] [Flat G.hom]
  [LocallyOfFinitePresentation G.hom]

/-- **The function `h` on the triples extends `s ^ n c`**, where the function `c` on `G` is taken at
the position of the frames. -/
def IsPositionFunction
    (θ : MapOver (s.partMap f ≫ X ◁ (algSpec (.of k)).map (g ≫ f).op) (E.pullback (s.partMap f))
      (inducedAlong j F))
    (n : ℕ) (c : G ⟶ lineMonoid k) (h : (tripleFrames F ℓ g f E).tot ⟶ lineMonoid k) : Prop :=
  ∀ {W : Over (Spec (CommRingCat.of k))} {t : W ⟶ (tripleFrames F ℓ g f E).tot}
    {u : W ⟶ lineUnits k} {δ : W ⟶ G},
      t ≫ tripleLine F ℓ g f E ≫ s.toFun = u ≫ lineUnitsInclusion k →
        IsFramePosition θ (t ≫ tripleFst F ℓ g f E) (t ≫ tripleSnd F ℓ g f E) δ →
          t ≫ h = (u ≫ lineUnitsInclusion k) ^ n * δ ≫ c

end MainEquivalence
