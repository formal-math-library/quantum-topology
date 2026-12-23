import Canon.AlgebraicTopology.StableHomotopy.Equivariant
import Canon.Lemmas.StableHomotopy.BinaryProduct

/-!
# Products of naive equivariant spectra

The category of naive `G`-spectra has products, formed levelwise with the action of `G` on each
coordinate; the functor that forgets the action takes them to the products of spectra.  Hence the
Borel weak equivalences are stable under finite products, the homotopy category `ho Sh_G` has
finite products and the functor `Sh_G ⥤ ho Sh_G` preserves them.  The product `X × Y` of two
`G`-spectra and the point `G`-spectrum are made explicit.
-/

universe u

open CategoryTheory Limits

namespace GSpectrum

variable {G : Type u} [Group G] [TopologicalSpace G]

/-- The Borel weak equivalences are the maps whose underlying maps of spectra are weak
equivalences. -/
theorem borelWeakEquivalences_eq_inverseImage :
    borelWeakEquivalences.{u} G = SequentialSpectrum.weakEquivalences.inverseImage (forget G) :=
  rfl

/-- The Borel weak equivalences contain the identities and are closed under composition. -/
instance : (borelWeakEquivalences.{u} G).IsMultiplicative :=
  inferInstanceAs (SequentialSpectrum.weakEquivalences.inverseImage (forget G)).IsMultiplicative

/-- The Borel weak equivalences have the two-out-of-three property. -/
instance : (borelWeakEquivalences.{u} G).HasTwoOutOfThreeProperty :=
  inferInstanceAs
    (SequentialSpectrum.weakEquivalences.inverseImage (forget G)).HasTwoOutOfThreeProperty

/-- The Borel weak equivalences are closed under composition with isomorphisms. -/
instance : (borelWeakEquivalences.{u} G).RespectsIso :=
  inferInstanceAs (SequentialSpectrum.weakEquivalences.inverseImage (forget G)).RespectsIso

section Pi

variable {J : Type} (X : J → GSpectrum.{u} G)

/-- The product of a family of naive `G`-spectra: the product of the underlying spectra, with
the action of `G` on each coordinate. -/
abbrev pi : GSpectrum.{u} G where
  toSequentialSpectrum := SequentialSpectrum.pi fun j => (X j).toSequentialSpectrum
  act n g x := fun j => (X j).act n g (x j)
  act_one n x := funext fun j => (X j).act_one n (x j)
  act_mul n g h x := funext fun j => (X j).act_mul n g h (x j)
  continuous_act n := continuous_pi fun j => ((X j).continuous_act n).comp
    (continuous_fst.prodMk ((continuous_apply j).comp continuous_snd))
  act_base n g := funext fun j => (X j).act_base n g
  act_structMap n g t x := funext fun j => (X j).act_structMap n g t (x j)

/-- The projection of a product of naive `G`-spectra to a factor. -/
def piProj (j : J) : pi X ⟶ X j :=
  ⟨SequentialSpectrum.piProj (fun j => (X j).toSequentialSpectrum) j, fun _ _ _ => rfl⟩

variable {X}

/-- The map into a product of naive `G`-spectra with given components. -/
def piLift {A : GSpectrum.{u} G} (f : ∀ j, A ⟶ X j) : A ⟶ pi X :=
  ⟨SequentialSpectrum.piLift fun j => (f j).hom, fun n g a => funext fun j => (f j).hom_act n g a⟩

/-- A map into a product of naive `G`-spectra is determined by its components. -/
theorem pi_hom_ext {A : GSpectrum.{u} G} {f g : A ⟶ pi X}
    (h : ∀ j, f ≫ piProj X j = g ≫ piProj X j) : f = g :=
  hom_ext (SequentialSpectrum.pi_hom_ext fun j => congrArg Hom.hom (h j))

variable (X)

/-- The product of naive `G`-spectra with its projections is a product in their category. -/
def piIsLimit : IsLimit (Fan.mk (pi X) (piProj X)) :=
  Fan.IsLimit.mk _ (fun s => piLift s.proj) (fun _ _ => rfl)
    (fun _ _ h => pi_hom_ext fun j => h j)

/-- A family of naive `G`-spectra indexed by a type `J` has a product. -/
instance : HasProduct X := ⟨⟨⟨_, piIsLimit X⟩⟩⟩

/-- The category of naive `G`-spectra has the products of all families indexed by a type `J`. -/
instance (J : Type) : HasProductsOfShape J (GSpectrum.{u} G) :=
  ⟨fun F => hasLimit_of_iso (Discrete.natIsoFunctor (F := F)).symm⟩

/-- The category of naive `G`-spectra has finite products. -/
instance : HasFiniteProducts (GSpectrum.{u} G) := ⟨fun _ => inferInstance⟩

variable {X} {Y : J → GSpectrum.{u} G}

/-- The product of a family of maps of naive `G`-spectra. -/
def piMap (f : ∀ j, X j ⟶ Y j) : pi X ⟶ pi Y := piLift fun j => piProj X j ≫ f j

/-- A finite product of Borel weak equivalences is a Borel weak equivalence. -/
theorem borelWeakEquivalences_piMap [Finite J] (f : ∀ j, X j ⟶ Y j)
    (hf : ∀ j, borelWeakEquivalences G (f j)) : borelWeakEquivalences G (piMap f) :=
  SequentialSpectrum.weakEquivalences_piMap (fun j => (f j).hom) hf

/-- The chosen product of a family of maps of naive `G`-spectra is, up to the isomorphisms with
the levelwise products, the levelwise product of the maps. -/
theorem piMap_eq_comp (f : ∀ j, X j ⟶ Y j) :
    Limits.Pi.map f = ((limit.isLimit _).conePointUniqueUpToIso (piIsLimit X)).hom ≫
      piMap f ≫ ((limit.isLimit _).conePointUniqueUpToIso (piIsLimit Y)).inv := by
  rw [← Category.assoc, Iso.eq_comp_inv]
  refine pi_hom_ext fun j => ?_
  have h₁ := IsLimit.conePointUniqueUpToIso_hom_comp (limit.isLimit (Discrete.functor X))
    (piIsLimit X) ⟨j⟩
  have h₂ := IsLimit.conePointUniqueUpToIso_hom_comp (limit.isLimit (Discrete.functor Y))
    (piIsLimit Y) ⟨j⟩
  simp only [Fan.mk_pt, Fan.mk_π_app, limit.cone_x, limit.cone_π] at h₁ h₂
  rw [Category.assoc, Category.assoc, h₂]
  have h₃ : piMap f ≫ piProj Y j = piProj X j ≫ f j := rfl
  rw [h₃, ← Category.assoc, h₁]
  exact Limits.Pi.map_π f j

/-- The Borel weak equivalences are stable under finite products. -/
instance : (borelWeakEquivalences.{u} G).IsStableUnderFiniteProducts where
  isStableUnderProductsOfShape J _ :=
    MorphismProperty.IsStableUnderProductsOfShape.mk _ J fun X₁ X₂ _ _ f hf => by
      rw [piMap_eq_comp]
      exact MorphismProperty.comp_mem _ _ _ (MorphismProperty.of_isIso _ _)
        (MorphismProperty.comp_mem _ _ _ (borelWeakEquivalences_piMap f hf)
          (MorphismProperty.of_isIso _ _))

/-- The homotopy category of naive `G`-spectra has finite products. -/
instance : HasFiniteProducts (BorelHomotopyCategory.{u} G) :=
  Localization.hasFiniteProducts (toBorelHomotopyCategory G) (borelWeakEquivalences G)

/-- The functor from naive `G`-spectra to their homotopy category preserves finite products. -/
instance : PreservesFiniteProducts (toBorelHomotopyCategory.{u} G) :=
  Localization.preservesFiniteProducts (toBorelHomotopyCategory G) (borelWeakEquivalences G)

end Pi

section Binary

variable (X Y : GSpectrum.{u} G)

/-- The product of two naive `G`-spectra: the product of the underlying spectra, with the
action of `G` on both coordinates. -/
abbrev prod : GSpectrum.{u} G where
  toSequentialSpectrum := SequentialSpectrum.prod X.toSequentialSpectrum Y.toSequentialSpectrum
  act n g x := (X.act n g x.1, Y.act n g x.2)
  act_one n x := Prod.ext (X.act_one n x.1) (Y.act_one n x.2)
  act_mul n g h x := Prod.ext (X.act_mul n g h x.1) (Y.act_mul n g h x.2)
  continuous_act n := ((X.continuous_act n).comp
    (continuous_fst.prodMk (continuous_fst.comp continuous_snd))).prodMk
      ((Y.continuous_act n).comp (continuous_fst.prodMk (continuous_snd.comp continuous_snd)))
  act_base n g := Prod.ext (X.act_base n g) (Y.act_base n g)
  act_structMap n g t x := Prod.ext (X.act_structMap n g t x.1) (Y.act_structMap n g t x.2)

/-- The first projection of a product of two naive `G`-spectra. -/
def prodFst : prod X Y ⟶ X :=
  ⟨SequentialSpectrum.prodFst X.toSequentialSpectrum Y.toSequentialSpectrum, fun _ _ _ => rfl⟩

/-- The second projection of a product of two naive `G`-spectra. -/
def prodSnd : prod X Y ⟶ Y :=
  ⟨SequentialSpectrum.prodSnd X.toSequentialSpectrum Y.toSequentialSpectrum, fun _ _ _ => rfl⟩

variable {X Y}

/-- The map into a product of two naive `G`-spectra with given components. -/
def prodLift {A : GSpectrum.{u} G} (f : A ⟶ X) (g : A ⟶ Y) : A ⟶ prod X Y :=
  ⟨SequentialSpectrum.prodLift f.hom g.hom, fun n γ a =>
    Prod.ext (f.hom_act n γ a) (g.hom_act n γ a)⟩

/-- The first component of the map into a product. -/
@[reassoc (attr := simp)]
theorem prodLift_fst {A : GSpectrum.{u} G} (f : A ⟶ X) (g : A ⟶ Y) :
    prodLift f g ≫ prodFst X Y = f := rfl

/-- The second component of the map into a product. -/
@[reassoc (attr := simp)]
theorem prodLift_snd {A : GSpectrum.{u} G} (f : A ⟶ X) (g : A ⟶ Y) :
    prodLift f g ≫ prodSnd X Y = g := rfl

/-- A map into a product of two naive `G`-spectra is determined by its two components. -/
theorem prod_hom_ext {A : GSpectrum.{u} G} {f g : A ⟶ prod X Y}
    (h₁ : f ≫ prodFst X Y = g ≫ prodFst X Y) (h₂ : f ≫ prodSnd X Y = g ≫ prodSnd X Y) : f = g :=
  hom_ext (SequentialSpectrum.prod_hom_ext (congrArg Hom.hom h₁) (congrArg Hom.hom h₂))

variable (X Y)

/-- The product of two naive `G`-spectra with its projections is a binary product. -/
def prodIsLimit : IsLimit (BinaryFan.mk (prodFst X Y) (prodSnd X Y)) :=
  BinaryFan.isLimitMk (fun s => prodLift s.fst s.snd) (fun _ => rfl) (fun _ => rfl)
    (fun _ _ h₁ h₂ => prod_hom_ext h₁ h₂)

/-- The image in the homotopy category of the product of two naive `G`-spectra is a binary
product. -/
noncomputable def prodIsLimitHo :
    IsLimit (BinaryFan.mk ((toBorelHomotopyCategory G).map (prodFst X Y))
      ((toBorelHomotopyCategory G).map (prodSnd X Y))) :=
  mapIsLimitOfPreservesOfIsLimit (toBorelHomotopyCategory G) _ _ (prodIsLimit X Y)

variable (G) in
/-- The point `G`-spectrum: all its spaces are one point. -/
abbrev point : GSpectrum.{u} G := (trivial G).obj SequentialSpectrum.point

/-- The unique map from a naive `G`-spectrum to the point `G`-spectrum. -/
def toPoint : X ⟶ point G :=
  ⟨SequentialSpectrum.toPoint X.toSequentialSpectrum, fun _ _ _ => rfl⟩

variable (G) in
/-- The point `G`-spectrum is terminal in the category of naive `G`-spectra. -/
def pointIsTerminal : IsTerminal (point.{u} G) :=
  IsTerminal.ofUniqueHom (fun X => toPoint X) fun _ _ => hom_ext (SequentialSpectrum.hom_ext
    fun _ _ => rfl)

variable (G) in
/-- The image of the point `G`-spectrum is terminal in the homotopy category. -/
noncomputable def pointIsTerminalHo :
    IsTerminal ((toBorelHomotopyCategory G).obj (point.{u} G)) :=
  (pointIsTerminal G).isTerminalObj (toBorelHomotopyCategory G) _

end Binary

end GSpectrum
