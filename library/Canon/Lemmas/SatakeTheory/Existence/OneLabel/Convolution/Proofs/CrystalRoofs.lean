import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Convolution.LoopRoofs
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Convolution.Proofs.PulledSheaves
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Proofs.CrystalScalars

/-!
# Crystals on the feet of a zigzag

Crystals of stable systems on loops, on lattices up to jets and on graphs agree on the roofs of the
zigzag that joins loops with their graphs.

## Main definitions

* `SatakeTheory.crystalLink`, `SatakeTheory.crystalLinkScalar`: crystals on the ends of a zigzag that
  agree with one on the common foot, and their multiplications by scalars.
* `SatakeTheory.OneLabel.edgeLink`: the crystals of a stable system.
-/

noncomputable section

universe u v w x y

open CategoryTheory AlgebraicGeometry DerivedGeometry InfinityCat LanglandsStatement LanglandsSatake
open DerivedGeometry.ClassicalPrestack (deRhamMap ofFunctor restrictPointsι)
open LanglandsSpectral (sheafColours toSheafColours colourPullback
  isSymmetricMonoidalFunctor_pullback)

namespace SatakeTheory

open OneLabel (Crystals crystalPullback crystalScalar crystalPullback_map_crystalScalar)

/-- Objects on the ends of a zigzag with given maps. -/
@[reducible] private def linkOf {ℬ : Type*} [Category* ℬ] {𝒞 : ℬ → Type*} [∀ X, Category* (𝒞 X)]
    (pull : ∀ {X Y : ℬ}, (X ⟶ Y) → 𝒞 Y ⥤ 𝒞 X) {S T M S' T' : ℬ} (f : S ⟶ T) (g : S ⟶ M)
    (f' : S' ⟶ M) (g' : S' ⟶ T') {A : 𝒞 T} {B : 𝒞 T'} (N : 𝒞 M)
    (i : (pull f).obj A ≅ (pull g).obj N) (i' : (pull f').obj N ≅ (pull g').obj B) :
    Zigzag.Link pull ⟨S, M, S', f, g, f', g'⟩ A B :=
  ⟨N, i, i'⟩

/-- Objects that agree after functors. Comparing two such types compares the functors first. -/
private def AgreeAfter {A B C : Type*} [Category* A] [Category* B] [Category* C] (F : A ⥤ C)
    (G : B ⥤ C) (M : A) (N : B) :=
  F.obj M ≅ G.obj N

/-- Maps of objects on the ends of a zigzag with given maps. -/
@[reducible] private def linkMapOf {ℬ : Type*} [Category* ℬ] {𝒞 : ℬ → Type*}
    [∀ X, Category* (𝒞 X)] (pull : ∀ {X Y : ℬ}, (X ⟶ Y) → 𝒞 Y ⥤ 𝒞 X) {S T M S' T' : ℬ}
    {f : S ⟶ T} {g : S ⟶ M} {f' : S' ⟶ M} {g' : S' ⟶ T'} {A : 𝒞 T} {B : 𝒞 T'} {N : 𝒞 M}
    {i : (pull f).obj A ≅ (pull g).obj N} {i' : (pull f').obj N ≅ (pull g').obj B} {a : A ⟶ A}
    (m : N ⟶ N) {b : B ⟶ B} (w : (pull f).map a ≫ i.hom = i.hom ≫ (pull g).map m)
    (w' : (pull f').map m ≫ i'.hom = i'.hom ≫ (pull g').map b) :
    (linkOf pull f g f' g' N i i').Map (linkOf pull f g f' g' N i i') a b :=
  ⟨m, w, w'⟩

/-- Maps that agree in one category agree after functors. -/
theorem glued_naturality {A B C A' B' C' : Type*} [Category* A] [Category* B] [Category* C]
    [Category* A'] [Category* B'] [Category* C'] {F : A ⥤ B} {F' : A' ⥤ B'} {G : C ⥤ B}
    {G' : C' ⥤ B'} {a : A ⥤ A'} {b : B ⥤ B'} {c : C ⥤ C'} (i : a ⋙ F' ≅ F ⋙ b)
    (j : c ⋙ G' ≅ G ⋙ b) {M M' : A} {N N' : C} {e : F.obj M ⟶ G.obj N} {e' : F.obj M' ⟶ G.obj N'}
    {f : M ⟶ M'} {g : N ⟶ N'} (h : F.map f ≫ e' = e ≫ G.map g) :
    F'.map (a.map f) ≫ i.hom.app M' ≫ b.map e' ≫ j.inv.app N' =
      (i.hom.app M ≫ b.map e ≫ j.inv.app N) ≫ G'.map (c.map g) := by
  have h₁ := i.hom.naturality f
  have h₂ := j.inv.naturality g
  have h₃ := congrArg b.map h
  simp only [Functor.comp_map, Functor.map_comp] at h₁ h₂ h₃
  rw [reassoc_of% h₁, reassoc_of% h₃, h₂, Category.assoc, Category.assoc]

section

variable {k : Type u} [Field k] [CharZero k] {S T T' S' T'' : ClassicalPrestack k}
  {F : S.toBasedCategory ⥤ᵇ T.toBasedCategory} {G : S.toBasedCategory ⥤ᵇ T'.toBasedCategory}
  {F' : S'.toBasedCategory ⥤ᵇ T'.toBasedCategory} {G' : S'.toBasedCategory ⥤ᵇ T''.toBasedCategory}
  {M : Crystals T} {N : Crystals T'} {N' : Crystals T''}

/-- The sheaf of a pulled back crystal. -/
private def pulledColourIso (F : S.toBasedCategory ⥤ᵇ T.toBasedCategory) :
    toSheafColours T.deRham ⋙ colourPullback (deRhamMap F) ≅
      crystalPullback F ⋙ toSheafColours S.deRham :=
  Operators.underlyingToColoursIso (isSymmetricMonoidalFunctor_pullback _)

/-- Crystals that agree on a prestack, as sheaves. -/
def crystalColourIso (e : (crystalPullback F).obj M ≅ (crystalPullback G).obj N) :
    (colourPullback (deRhamMap F)).obj ((toSheafColours _).obj M) ≅
      (colourPullback (deRhamMap G)).obj ((toSheafColours _).obj N) :=
  (pulledColourIso F).app M ≪≫ (toSheafColours S.deRham).mapIso e ≪≫
    ((pulledColourIso G).app N).symm

/-- Crystals that agree on a prestack do so after multiplication by scalars. -/
theorem map_crystalScalar_comp_crystalColourIso
    (e : (crystalPullback F).obj M ≅ (crystalPullback G).obj N) (c : k) :
    (colourPullback (deRhamMap F)).map ((toSheafColours _).map ((crystalScalar T c).app M)) ≫
        (crystalColourIso e).hom = (crystalColourIso e).hom ≫
      (colourPullback (deRhamMap G)).map ((toSheafColours _).map ((crystalScalar T' c).app N)) := by
  have h : (crystalPullback F).map ((crystalScalar T c).app M) ≫ e.hom =
      e.hom ≫ (crystalPullback G).map ((crystalScalar T' c).app N) := by
    rw [crystalPullback_map_crystalScalar, crystalPullback_map_crystalScalar]
    exact ((crystalScalar S c).naturality e.hom).symm
  exact glued_naturality (pulledColourIso F) (pulledColourIso G) h

/-- Crystals on the ends of a zigzag that agree with one on the common foot. -/
def crystalLink (e : (crystalPullback F).obj M ≅ (crystalPullback G).obj N)
    (e' : (crystalPullback F').obj N ≅ (crystalPullback G').obj N') :
    (deRhamZigzag F G F' G').Link colourPullback ((toSheafColours _).obj M)
      ((toSheafColours _).obj N') :=
  linkOf colourPullback (deRhamMap F) (deRhamMap G) (deRhamMap F') (deRhamMap G')
    ((toSheafColours _).obj N) (crystalColourIso e) (crystalColourIso e')

/-- Multiplication by a scalar. -/
def crystalLinkScalar (e : (crystalPullback F).obj M ≅ (crystalPullback G).obj N)
    (e' : (crystalPullback F').obj N ≅ (crystalPullback G').obj N') (c : k) :
    (crystalLink e e').Map (crystalLink e e')
      ((toSheafColours _).map ((crystalScalar T c).app M))
      ((toSheafColours _).map ((crystalScalar T'' c).app N')) :=
  linkMapOf colourPullback ((toSheafColours _).map ((crystalScalar T' c).app N))
    (map_crystalScalar_comp_crystalColourIso e c) (map_crystalScalar_comp_crystalColourIso e' c)

/-- A crystal pulled back twice, up to isomorphisms. -/
private def pullbackIso {Q : T.toBasedCategory ⥤ᵇ T''.toBasedCategory}
    (i : (crystalPullback Q).obj N' ≅ M) {X : Crystals S} (e : X ≅ (crystalPullback F).obj M) :
    (crystalPullback (F.comp Q)).obj N' ≅ X :=
  eqToIso (congrArg (fun F => F.obj N') (OneLabel.crystalPullback_comp F Q)) ≪≫
    (crystalPullback F).mapIso i ≪≫ e.symm

/-- The link of crystals that agree. -/
private def linkOfCrystals (e : AgreeAfter (crystalPullback F) (crystalPullback G) M N)
    (e' : AgreeAfter (crystalPullback F') (crystalPullback G') N N') :
    (deRhamZigzag F G F' G').Link colourPullback ((toSheafColours _).obj M)
      ((toSheafColours _).obj N') :=
  crystalLink e e'

/-- Its multiplication by a scalar. -/
private def linkOfCrystalsScalar (e : AgreeAfter (crystalPullback F) (crystalPullback G) M N)
    (e' : AgreeAfter (crystalPullback F') (crystalPullback G') N N') (c : k) :
    (linkOfCrystals e e').Map (linkOfCrystals e e')
      ((toSheafColours _).map ((crystalScalar T c).app M))
      ((toSheafColours _).map ((crystalScalar T'' c).app N')) :=
  crystalLinkScalar e e' c

end

namespace OneLabel

variable {k H : Type u} [Field k] [CharZero k] [IsAlgClosed k] [CommRing H] [HopfAlgebra k H]
  [Algebra.Smooth k H] [IsDomain H] {ρ : MatrixRealisation k H} {C : ℕ → Type w}
  [∀ n, Category.{x} (C n)] {F : ∀ n, C n ⥤ C (n + 1)} {P : ∀ n, ObjectProperty (C n)}
  {hP : ∀ n M, P n M → P (n + 1) ((F n).obj M)} (L : LatticeCrystals ρ hP)

/-- The crystal on the quotient of the lattice ambient by jets. -/
def windowCrystal (n : ℕ) (M : (P n).FullSubcategory) :
    Crystals (ClassicalPrestack.quotient (jetsOnWindows ρ n le_rfl)) :=
  (L.spread (BasedFunctor.id (loopPrestack k H (Fin 2)).toBasedCategory) 0 1 n).descended.obj M

/-- The crystals of a module on lattices up to jets and on lattices agree on lattices. -/
def windowCrystalIso {n : ℕ} (M : (P n).FullSubcategory) :
    (crystalPullback (windowAtlas ρ le_rfl)).obj (windowCrystal L n M) ≅ (L.crystal n).obj M :=
  (L.spread _ 0 1 n).descendedIso.app M

section

variable {a b : ℕ} {M : (P b).FullSubcategory}
  {K : Crystals (ofFunctor ((Scheme.schemePoints (.of k)).obj (graphAmbient ρ a b)))}
  (e : (crystalPullback (restrictPointsι _ (inGraphLocus ρ a b) inGraphLocus_of_hom)).obj K ≅
    (crystalPullback (rangeLattice ρ a b)).obj ((L.crystal b).obj M))

/-- The crystals of a module on lattices up to jets and on graphs agree on the graphs of loops. -/
def latticeIso : (crystalPullback ((rangeLattice ρ a b).comp
    (quotientAtlas (A := jetsOnWindows ρ b le_rfl) (Iso.refl _)))).obj (windowCrystal L b M) ≅
      (crystalPullback (restrictPointsι _ (inGraphLocus ρ a b) inGraphLocus_of_hom)).obj K :=
  pullbackIso (F := rangeLattice ρ a b) (windowCrystalIso L M) e

end

variable {R : Type y} [CommRing R] [∀ n, Preadditive (C n)] [∀ n, Linear R (C n)]
  [∀ n, (F n).Additive] [∀ n, (F n).Linear R] (A : (eventually R F P).FullSubcategory) {n : ℕ}
  (h : LevelFunctors.start A ≤ n)

/-- The member of a stable system at a level. -/
@[reducible] def member : (P n).FullSubcategory := ⟨_, LevelFunctors.mem h⟩

/-- The crystals of a stable system on loops and on lattices up to jets agree on the loops of one
level. -/
def levelIso : (crystalPullback (restrictPointsι _ (ofLevel (BasedFunctor.id
    (loopPrestack k H (Fin 2)).toBasedCategory) ρ n 0 1) ofLevel_of_hom)).obj
        ((L.toCrystals (BasedFunctor.id (loopPrestack k H (Fin 2)).toBasedCategory) 0 1 R).obj A) ≅
      (crystalPullback (levelWindow (BasedFunctor.id
        (loopPrestack k H (Fin 2)).toBasedCategory) ρ 0 1 le_rfl)).obj
          (windowCrystal L n (member A h)) :=
  (crystalPullback _).mapIso ((L.levelFunctors (BasedFunctor.id
    (loopPrestack k H (Fin 2)).toBasedCategory) 0 1).compare A n h) ≪≫
      (L.spread (BasedFunctor.id (loopPrestack k H (Fin 2)).toBasedCategory) 0 1 n).iso.app
        (member A h)

variable {a : ℕ} {A h}
  {K : Crystals (ofFunctor ((Scheme.schemePoints (.of k)).obj (graphAmbient ρ a n)))}
  (e : (crystalPullback (restrictPointsι _ (inGraphLocus ρ a n) inGraphLocus_of_hom)).obj K ≅
    (crystalPullback (rangeLattice ρ a n)).obj ((L.crystal n).obj (member A h)))

/-- `levelIso` with its type as one constant. -/
private def levelIso' : AgreeAfter (crystalPullback (restrictPointsι _ (ofLevel (BasedFunctor.id
    (loopPrestack k H (Fin 2)).toBasedCategory) ρ n 0 1) ofLevel_of_hom))
      (crystalPullback (levelWindow (BasedFunctor.id
        (loopPrestack k H (Fin 2)).toBasedCategory) ρ 0 1 le_rfl))
      ((L.toCrystals (BasedFunctor.id (loopPrestack k H (Fin 2)).toBasedCategory) 0 1 R).obj A)
      (windowCrystal L n (member A h)) :=
  levelIso L A h

/-- `latticeIso` with its type as one constant. -/
private def latticeIso' : AgreeAfter (crystalPullback ((rangeLattice ρ a n).comp
    (quotientAtlas (A := jetsOnWindows ρ n le_rfl) (Iso.refl _))))
      (crystalPullback (k := CommRingCat.of k)
        (restrictPointsι _ (inGraphLocus ρ a n) inGraphLocus_of_hom))
      (windowCrystal L n (member A h)) K :=
  latticeIso L e

/-- **The crystals of a stable system** on loops and on graphs agree with one on lattices up to
jets. -/
def edgeLink : (edgeZigzag ρ a n).Link colourPullback ((toSheafColours _).obj ((L.toCrystals
    (BasedFunctor.id (loopPrestack k H (Fin 2)).toBasedCategory) 0 1 R).obj A))
      ((toSheafColours _).obj K) :=
  linkOfCrystals (levelIso' L) (latticeIso' L e)

/-- Their multiplication by a scalar. -/
def edgeLinkScalar (c : k) : (edgeLink L e).Map (edgeLink L e)
    ((toSheafColours _).map ((crystalScalar _ c).app _))
    ((toSheafColours _).map ((crystalScalar _ c).app K)) :=
  linkOfCrystalsScalar (levelIso' L) (latticeIso' L e) c

end OneLabel

end SatakeTheory

end
