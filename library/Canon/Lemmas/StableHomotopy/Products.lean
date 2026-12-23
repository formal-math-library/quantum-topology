import Canon.Lemmas.StableHomotopy.Basic
import Mathlib.CategoryTheory.Localization.FiniteProducts
import Mathlib.CategoryTheory.Limits.Shapes.FiniteProducts

/-!
# Products of spectra

The category of spectra has products, formed levelwise.  The homotopy groups of the levels of a
product are the products of the homotopy groups of the levels of the factors, and for a finite
product the same holds for the homotopy groups `π_n` of the spectra.  Hence the weak equivalences
are stable under finite products, so that the homotopy category `ho S` has finite products and
the functor `S ⥤ ho S` preserves them.
-/

universe u

open CategoryTheory Limits
open scoped unitInterval Topology

namespace SequentialSpectrum

variable {J : Type} (X : J → SequentialSpectrum.{u})

/-- The product of a family of spectra: the levelwise product of the spaces, with the structure
maps of the factors in each coordinate. -/
abbrev pi : SequentialSpectrum.{u} where
  space n := ∀ j, (X j).space n
  base n := fun j => (X j).base n
  structMap n := ⟨fun q j => (X j).structMap n (q.1, q.2 j), continuous_pi fun j =>
    ((X j).structMap n).continuous.comp (continuous_fst.prodMk
      ((continuous_apply j).comp continuous_snd))⟩
  structMap_zero n x := funext fun j => (X j).structMap_zero n (x j)
  structMap_one n x := funext fun j => (X j).structMap_one n (x j)
  structMap_base n t := funext fun j => (X j).structMap_base n t

/-- The projection of a product of spectra to a factor. -/
def piProj (j : J) : pi X ⟶ X j where
  app _ := ⟨fun x => x j, continuous_apply j⟩
  app_base _ := rfl
  app_structMap _ _ _ := rfl

/-- The projection picks the coordinate. -/
@[simp]
theorem piProj_app_apply (j : J) (n : ℕ) (x : (pi X).space n) : Hom.app (piProj X j) n x = x j :=
  rfl

variable {X}

/-- The map into a product of spectra with given components. -/
def piLift {A : SequentialSpectrum.{u}} (f : ∀ j, A ⟶ X j) : A ⟶ pi X where
  app n := ⟨fun a j => Hom.app (f j) n a, continuous_pi fun j => (Hom.app (f j) n).continuous⟩
  app_base n := funext fun j => (f j).app_base n
  app_structMap n t a := funext fun j => (f j).app_structMap n t a

/-- The coordinates of the map into a product are the values of its components. -/
@[simp]
theorem piLift_app_apply {A : SequentialSpectrum.{u}} (f : ∀ j, A ⟶ X j) (n : ℕ) (a : A.space n)
    (j : J) : Hom.app (piLift f) n a j = Hom.app (f j) n a := rfl

/-- The components of the map into a product are the given maps. -/
@[reassoc (attr := simp)]
theorem piLift_piProj {A : SequentialSpectrum.{u}} (f : ∀ j, A ⟶ X j) (j : J) :
    piLift f ≫ piProj X j = f j := rfl

/-- A map into a product of spectra is determined by its components. -/
theorem pi_hom_ext {A : SequentialSpectrum.{u}} {f g : A ⟶ pi X}
    (h : ∀ j, f ≫ piProj X j = g ≫ piProj X j) : f = g :=
  hom_ext fun n a => funext fun j => congrArg (fun φ : A ⟶ X j => Hom.app φ n a) (h j)

variable (X)

/-- The product of spectra with its projections is a product in the category of spectra. -/
def piIsLimit : IsLimit (Fan.mk (pi X) (piProj X)) :=
  Fan.IsLimit.mk _ (fun s => piLift s.proj) (fun _ _ => rfl)
    (fun _ _ h => pi_hom_ext fun j => h j)

instance : HasProduct X := ⟨⟨⟨_, piIsLimit X⟩⟩⟩

instance (J : Type) : HasProductsOfShape J SequentialSpectrum.{u} :=
  ⟨fun F => hasLimit_of_iso (Discrete.natIsoFunctor (F := F)).symm⟩

instance : HasFiniteProducts SequentialSpectrum.{u} := ⟨fun _ => inferInstance⟩

variable {Y : J → SequentialSpectrum.{u}}

/-- The product of a family of maps of spectra. -/
def piMap (f : ∀ j, X j ⟶ Y j) : pi X ⟶ pi Y := piLift fun j => piProj X j ≫ f j

variable {X}

/-- The product of maps commutes with the projections. -/
@[reassoc (attr := simp)]
theorem piMap_piProj (f : ∀ j, X j ⟶ Y j) (j : J) : piMap X f ≫ piProj Y j = piProj X j ≫ f j :=
  rfl

variable (X)

/-- A family of loops in the levels of spectra, as a loop in the level of the product. -/
def piLoop (k : ℕ) {m : ℕ} (γ : ∀ j, GenLoop (Fin m) ((X j).space k) ((X j).base k)) :
    GenLoop (Fin m) ((pi X).space k) ((pi X).base k) :=
  ⟨⟨fun y j => γ j y, continuous_pi fun j => (γ j).1.continuous⟩,
    fun y hy => funext fun j => (γ j).2 y hy⟩

/-- The components of the loop of a family of loops are the given loops. -/
theorem piProj_mapLoop_piLoop (k : ℕ) {m : ℕ}
    (γ : ∀ j, GenLoop (Fin m) ((X j).space k) ((X j).base k)) (j : J) :
    (piProj X j).mapLoop k (piLoop X k γ) = γ j :=
  GenLoop.ext _ _ fun _ => rfl

/-- Every family of elements of the homotopy groups of the levels of the factors comes from an
element of the homotopy group of the level of the product. -/
theorem exists_mapHomotopyGroup_piProj_eq (k m : ℕ) [Nonempty (Fin m)]
    (x : ∀ j, HomotopyGroup (Fin m) ((X j).space k) ((X j).base k)) :
    ∃ z : HomotopyGroup (Fin m) ((pi X).space k) ((pi X).base k),
      ∀ j, (piProj X j).mapHomotopyGroup k m z = x j := by
  refine ⟨⟦piLoop X k fun j => (x j).out⟧, fun j => ?_⟩
  exact (congrArg Quotient.mk' (piProj_mapLoop_piLoop X k _ j)).trans (Quotient.out_eq (x j))

/-- An element of a homotopy group of a level of the product is determined by its images in the
homotopy groups of the levels of the factors. -/
theorem mapHomotopyGroup_piProj_injective (k m : ℕ) [Nonempty (Fin m)]
    {z w : HomotopyGroup (Fin m) ((pi X).space k) ((pi X).base k)}
    (h : ∀ j, (piProj X j).mapHomotopyGroup k m z = (piProj X j).mapHomotopyGroup k m w) :
    z = w := by
  induction z using Quotient.inductionOn with
  | _ γ =>
  induction w using Quotient.inductionOn with
  | _ δ =>
  have hj : ∀ j, GenLoop.Homotopic ((piProj X j).mapLoop k γ) ((piProj X j).mapLoop k δ) :=
    fun j => Quotient.exact (h j)
  let H := fun j => Classical.choice (hj j)
  refine Quotient.sound ⟨{
    toFun := fun p j => H j p
    continuous_toFun := continuous_pi fun j => (H j).continuous
    map_zero_left := fun y => funext fun j => (H j).apply_zero y
    map_one_left := fun y => funext fun j => (H j).apply_one y
    prop' := fun t y hy => funext fun j => (H j).eq_fst t hy }⟩

variable [Finite J]

/-- For a finite product of spectra, every family of elements of the groups `π_n` of the factors
comes from an element of `π_n` of the product. -/
theorem exists_homotopyGroupMap_piProj_eq (n : ℤ) (x : ∀ j, (X j).homotopyGroup n) :
    ∃ z : (pi X).homotopyGroup n, ∀ j, (piProj X j).homotopyGroupMap n z = x j := by
  choose i y hy using fun j => exists_homotopyGroupOf n (x j)
  obtain ⟨L, hL⟩ := (Set.finite_range i).bddAbove
  have hi : ∀ j, i j ≤ L := fun j => hL ⟨j, rfl⟩
  obtain ⟨z, hz⟩ := exists_mapHomotopyGroup_piProj_eq X ((-n).toNat + 2 + L) (n.toNat + 2 + L)
    fun j => (X j).bonding n.toNat ((-n).toNat + 2) (i j) L (hi j) (y j)
  refine ⟨(pi X).homotopyGroupOf n L z, fun j => ?_⟩
  rw [Hom.homotopyGroupMap_of, hz j, (X j).homotopyGroupOf_bonding, hy j]

/-- For a finite product of spectra, an element of `π_n` of the product is determined by its
images in the groups `π_n` of the factors. -/
theorem homotopyGroupMap_piProj_injective (n : ℤ) {z w : (pi X).homotopyGroup n}
    (h : ∀ j, (piProj X j).homotopyGroupMap n z = (piProj X j).homotopyGroupMap n w) : z = w := by
  obtain ⟨i₁, x₁, rfl⟩ := exists_homotopyGroupOf n z
  obtain ⟨i₂, x₂, rfl⟩ := exists_homotopyGroupOf n w
  simp only [Hom.homotopyGroupMap_of, homotopyGroupOf_eq_iff] at h
  choose l h₁ h₂ e using h
  obtain ⟨L, hL⟩ := (Set.finite_range l).bddAbove
  have hl : ∀ j, l j ≤ max L (max i₁ i₂) := fun j => (hL ⟨j, rfl⟩).trans (le_max_left _ _)
  refine (homotopyGroupOf_eq_iff n x₁ x₂).2 ⟨max L (max i₁ i₂),
    (le_max_left _ _).trans (le_max_right _ _), (le_max_right _ _).trans (le_max_right _ _), ?_⟩
  apply mapHomotopyGroup_piProj_injective X
  intro j
  rw [Hom.mapHomotopyGroup_bonding, Hom.mapHomotopyGroup_bonding]
  have h := congrArg ((X j).bonding n.toNat ((-n).toNat + 2) (l j) _ (hl j)) (e j)
  rwa [DirectedSystem.map_map (f := fun _ _ h => (X j).bonding n.toNat ((-n).toNat + 2) _ _ h),
    DirectedSystem.map_map (f := fun _ _ h => (X j).bonding n.toNat ((-n).toNat + 2) _ _ h)] at h

variable {X}

/-- A finite product of weak equivalences of spectra is a weak equivalence. -/
theorem weakEquivalences_piMap (f : ∀ j, X j ⟶ Y j) (hf : ∀ j, weakEquivalences (f j)) :
    weakEquivalences (piMap X f) := by
  intro n
  have key : ∀ (z : (pi X).homotopyGroup n) (j : J),
      (piProj Y j).homotopyGroupMap n ((piMap X f).homotopyGroupMap n z) =
        (f j).homotopyGroupMap n ((piProj X j).homotopyGroupMap n z) := fun z j => by
    rw [← Hom.homotopyGroupMap_comp, ← Hom.homotopyGroupMap_comp, piMap_piProj]
  constructor
  · intro z w hzw
    refine homotopyGroupMap_piProj_injective X n fun j => (hf j n).1 ?_
    rw [← key, ← key, hzw]
  · intro w
    choose x hx using fun j => (hf j n).2 ((piProj Y j).homotopyGroupMap n w)
    obtain ⟨z, hz⟩ := exists_homotopyGroupMap_piProj_eq X n x
    refine ⟨z, homotopyGroupMap_piProj_injective Y n fun j => ?_⟩
    rw [key, hz, hx]

omit [Finite J] in
/-- The chosen product of a family of maps of spectra is, up to the isomorphisms with the
levelwise products, the levelwise product of the maps. -/
theorem piMap_eq_comp (f : ∀ j, X j ⟶ Y j) :
    Limits.Pi.map f = ((limit.isLimit _).conePointUniqueUpToIso (piIsLimit X)).hom ≫
      piMap X f ≫ ((limit.isLimit _).conePointUniqueUpToIso (piIsLimit Y)).inv := by
  rw [← Category.assoc, Iso.eq_comp_inv]
  refine pi_hom_ext fun j => ?_
  have h₁ := IsLimit.conePointUniqueUpToIso_hom_comp (limit.isLimit (Discrete.functor X))
    (piIsLimit X) ⟨j⟩
  have h₂ := IsLimit.conePointUniqueUpToIso_hom_comp (limit.isLimit (Discrete.functor Y))
    (piIsLimit Y) ⟨j⟩
  simp only [Fan.mk_pt, Fan.mk_π_app, limit.cone_x, limit.cone_π] at h₁ h₂
  rw [Category.assoc, Category.assoc, h₂, piMap_piProj, ← Category.assoc, h₁]
  exact Limits.Pi.map_π f j

instance : weakEquivalences.{u}.IsStableUnderFiniteProducts where
  isStableUnderProductsOfShape J _ :=
    MorphismProperty.IsStableUnderProductsOfShape.mk _ J fun X₁ X₂ _ _ f hf => by
      rw [piMap_eq_comp]
      exact MorphismProperty.comp_mem _ _ _ (weakEquivalences_of_isIso _)
        (MorphismProperty.comp_mem _ _ _ (weakEquivalences_piMap f hf)
          (weakEquivalences_of_isIso _))

/-- The homotopy category of spectra has finite products. -/
instance : HasFiniteProducts HomotopyCategory.{u} :=
  Localization.hasFiniteProducts toHomotopyCategory weakEquivalences

/-- The functor from spectra to the homotopy category preserves finite products. -/
instance : PreservesFiniteProducts toHomotopyCategory.{u} :=
  Localization.preservesFiniteProducts toHomotopyCategory weakEquivalences

end SequentialSpectrum
