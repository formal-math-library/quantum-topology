/-
Direct sums and images of idempotents of functors over the Drinfeld centre.
-/
import Canon.Lemmas.TensorCat.MoritaCentre.ModFunctor.Basic
import Canon.Lemmas.TensorCat.MoritaCentre.InductionSection
import Mathlib.CategoryTheory.Idempotents.Basic
import Mathlib.CategoryTheory.Preadditive.Biproducts

/-!
# Direct sums and split idempotents of functors over the centre

Direct sums and images of idempotents in `TensorCat.ModFunctor k P` are formed pointwise.

* `TensorCat.ModFunctor.hasFiniteBiproducts`: finite direct sums exist when they exist in `C`;
* `TensorCat.ModFunctor.isIdempotentComplete`: idempotents split when they split in `C`;
* `TensorCat.ModFunctor.not_isZero_value_J`: for an induction section `S` and a faithful `P`
  the object `P (J 𝟙)` of `C` is not zero, so that no functor over the centre with this value is
  zero (`TensorCat.ModFunctor.not_isZero_of_not_isZero_obj`).
-/

universe w v₁ u₁ v₂ u₂

noncomputable section

namespace TensorCat

open CategoryTheory CategoryTheory.Limits MonoidalCategory DrinfeldCenter
open Functor.LaxMonoidal Functor.OplaxMonoidal

namespace ModFunctor

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] [Preadditive C]
  {D : Type u₂} [Category.{v₂} D] [MonoidalCategory D] [Preadditive D]
  {k : Type w} [Ring k] [Linear k C] [Linear k D]
  {P : DrinfeldCenter D ⥤ DrinfeldCenter C} [P.Monoidal]
  [MonoidalPreadditive C] [MonoidalLinear k C]

/-- The components of a zero object are zero, so a functor with a non-zero value is not zero. -/
theorem not_isZero_of_not_isZero_obj {G : ModFunctor k P} {x : D}
    (hx : ¬ IsZero (G.toFunctor.obj x)) : ¬ IsZero G := by
  intro hG
  apply hx
  rw [IsZero.iff_id_eq_zero] at hG ⊢
  simpa using congrArg (fun f => app f x) hG

/-! ### Direct sums -/

section Sum

variable [HasFiniteBiproducts C] {J : Type} [Fintype J] (G : J → ModFunctor k P)

/-- The pointwise direct sum of the underlying functors. -/
def sumFunctor : D ⥤ C where
  obj x := ⨁ fun j => (G j).toFunctor.obj x
  map f := biproduct.map fun j => (G j).toFunctor.map f

/-- The value of a central object commutes with the pointwise direct sum. -/
def sumIso (Z : DrinfeldCenter D) (x : D) :
    (value P).obj Z ⊗ (sumFunctor G).obj x ≅ (sumFunctor G).obj ((forget D).obj Z ⊗ x) :=
  leftDistributor ((value P).obj Z) (fun j => (G j).toFunctor.obj x) ≪≫
    biproduct.mapIso fun j => (G j).iso Z x

/-- The projection of the pointwise direct sum on a summand. -/
def sumπ (x : D) (j : J) : (sumFunctor G).obj x ⟶ (G j).toFunctor.obj x :=
  biproduct.π (fun i => (G i).toFunctor.obj x) j

/-- The inclusion of a summand in the pointwise direct sum. -/
def sumι (x : D) (j : J) : (G j).toFunctor.obj x ⟶ (sumFunctor G).obj x :=
  open Classical in biproduct.ι (fun i => (G i).toFunctor.obj x) j

omit [MonoidalPreadditive C] [MonoidalLinear k C] in
/-- An inclusion followed by the same projection is the identity. -/
theorem sumι_π_self (x : D) (j : J) : sumι G x j ≫ sumπ G x j = 𝟙 _ := by
  classical
  exact biproduct.ι_π_self (fun i => (G i).toFunctor.obj x) j

omit [MonoidalPreadditive C] [MonoidalLinear k C] in
/-- An inclusion followed by another projection is zero. -/
theorem sumι_π_ne (x : D) {j i : J} (h : j ≠ i) : sumι G x j ≫ sumπ G x i = 0 := by
  classical
  exact biproduct.ι_π_ne (fun i => (G i).toFunctor.obj x) h

omit [MonoidalLinear k C] in
/-- The isomorphism `sumIso` followed by a projection. -/
@[reassoc]
theorem sumIso_hom_π (Z : DrinfeldCenter D) (x : D) (j : J) :
    (sumIso G Z x).hom ≫
        sumπ G ((forget D).obj Z ⊗ x) j =
      (value P).obj Z ◁ sumπ G x j ≫
        ((G j).iso Z x).hom := by
  change (leftDistributor _ _ ≪≫ biproduct.mapIso fun i => (G i).iso Z x).hom ≫
    biproduct.π _ j = _ ◁ biproduct.π (fun i => (G i).toFunctor.obj x) j ≫ _
  simp

omit [MonoidalPreadditive C] [MonoidalLinear k C] in
/-- The induced map on direct sums followed by a projection. -/
@[reassoc]
theorem sumFunctor_map_π {x y : D} (f : x ⟶ y) (j : J) :
    (sumFunctor G).map f ≫ sumπ G y j =
      sumπ G x j ≫ (G j).toFunctor.map f :=
  biproduct.map_π (f := fun i => (G i).toFunctor.obj x) (g := fun i => (G i).toFunctor.obj y)
    (fun i => (G i).toFunctor.map f) j

omit [MonoidalPreadditive C] [MonoidalLinear k C] in
/-- Morphisms to a pointwise direct sum are equal when their projections are. -/
theorem sumFunctor_hom_ext {T : C} {x : D} {f g : T ⟶ (sumFunctor G).obj x}
    (h : ∀ j, f ≫ sumπ G x j =
      g ≫ sumπ G x j) : f = g :=
  biproduct.hom_ext f g h

/-- The direct sum of finitely many functors over the centre. -/
def sumObj : ModFunctor k P where
  toFunctor := sumFunctor G
  additive := ⟨fun {x y f g} => sumFunctor_hom_ext G fun j => by
    simp only [Preadditive.add_comp, sumFunctor_map_π, Functor.map_add, Preadditive.comp_add]⟩
  linear := ⟨fun {x y} f c => sumFunctor_hom_ext G fun j => by
    simp only [Linear.smul_comp, sumFunctor_map_π, Functor.map_smul, Linear.comp_smul]⟩
  iso := sumIso G
  iso_naturality_left {Z Z'} f x := sumFunctor_hom_ext G fun j => by
    simp only [Category.assoc, sumIso_hom_π, sumFunctor_map_π, sumIso_hom_π_assoc]
    rw [← whisker_exchange_assoc, (G j).iso_naturality_left]
  iso_naturality_right Z {x x'} f := sumFunctor_hom_ext G fun j => by
    simp only [Category.assoc, sumIso_hom_π, sumFunctor_map_π, sumIso_hom_π_assoc]
    rw [← MonoidalCategory.whiskerLeft_comp_assoc, sumFunctor_map_π,
      MonoidalCategory.whiskerLeft_comp_assoc, (G j).iso_naturality_right]
  iso_assoc Z Z' x := sumFunctor_hom_ext G fun j => by
    simp only [Category.assoc, sumIso_hom_π, sumFunctor_map_π, sumIso_hom_π_assoc]
    rw [← whisker_exchange_assoc, (G j).iso_assoc, ← MonoidalCategory.whiskerLeft_comp_assoc,
      sumIso_hom_π, MonoidalCategory.whiskerLeft_comp_assoc, tensor_whiskerLeft]
    simp only [Category.assoc, Iso.inv_hom_id_assoc]
  iso_unit x := sumFunctor_hom_ext G fun j => by
    simp only [Category.assoc, sumFunctor_map_π, sumIso_hom_π_assoc]
    rw [← whisker_exchange_assoc, (G j).iso_unit, leftUnitor_naturality]

/-- The bicone of the inclusions and the projections of the direct sum. -/
def sumBicone : Bicone G :=
  open Classical in
  { pt := sumObj G
    π := fun j => homMk (fun x => sumπ G x j)
      (fun f => sumFunctor_map_π G f j) (fun Z x => (sumIso_hom_π G Z x j).symm)
    ι := fun j => homMk (fun x => sumι G x j)
      (fun f => by classical exact (biproduct.ι_map (fun i => (G i).toFunctor.map f) j).symm)
      (fun Z x => sumFunctor_hom_ext G fun i => by
        change ((value P).obj Z ◁ sumι G x j ≫ (sumIso G Z x).hom) ≫
            sumπ G ((forget D).obj Z ⊗ x) i =
          (((G j).iso Z x).hom ≫ sumι G ((forget D).obj Z ⊗ x) j) ≫
            sumπ G ((forget D).obj Z ⊗ x) i
        rw [Category.assoc, sumIso_hom_π, ← MonoidalCategory.whiskerLeft_comp_assoc,
          Category.assoc]
        by_cases h : j = i
        · subst h
          rw [sumι_π_self, sumι_π_self, MonoidalCategory.whiskerLeft_id,
            Category.id_comp]
          exact (Category.comp_id _).symm
        · rw [sumι_π_ne G _ h, sumι_π_ne G _ h, MonoidalPreadditive.whiskerLeft_zero,
            zero_comp]
          exact comp_zero.symm)
    ι_π := fun j j' => by
      refine hom_ext fun x => ?_
      change sumι G x j ≫ sumπ G x j' = _
      by_cases h : j = j'
      · subst h
        rw [dif_pos rfl, eqToHom_refl, app_id]
        exact sumι_π_self G x j
      · rw [dif_neg h, app_zero]
        exact sumι_π_ne G x h }

/-- The direct sum is a biproduct. -/
def sumBiconeIsBilimit : (sumBicone G).IsBilimit :=
  isBilimitOfTotal _ (hom_ext fun x => by
    rw [app_sum, app_id]
    exact IsBilimit.total (biproduct.isBilimit fun j => (G j).toFunctor.obj x))

end Sum

/-- Functors over the centre have finite direct sums. -/
instance hasFiniteBiproducts [HasFiniteBiproducts C] : HasFiniteBiproducts (ModFunctor k P) :=
  ⟨fun _ => ⟨fun G => HasBiproduct.mk ⟨sumBicone G, sumBiconeIsBilimit G⟩⟩⟩

/-! ### Images of idempotents -/

section Split

variable {G : ModFunctor k P} (e : G ⟶ G) {H : D → C} (i : ∀ x, H x ⟶ G.toFunctor.obj x)
  (r : ∀ x, G.toFunctor.obj x ⟶ H x) (hir : ∀ x, i x ≫ r x = 𝟙 (H x))
  (hri : ∀ x, r x ≫ i x = app e x)

include hir hri in
/-- The components of the idempotent fix the projection onto its image. -/
theorem app_comp_r (x : D) : app e x ≫ r x = r x := by
  rw [← hri, Category.assoc, hir, Category.comp_id]

include hir hri in
/-- The components of the idempotent fix the inclusion of its image. -/
theorem i_comp_app (x : D) : i x ≫ app e x = i x := by
  rw [← hri, ← Category.assoc, hir, Category.id_comp]

include hir hri in
/-- A morphism of `D` absorbs the idempotent before a projection. -/
@[reassoc]
theorem r_i_map_r {x y : D} (f : x ⟶ y) :
    r x ≫ i x ≫ G.toFunctor.map f ≫ r y = G.toFunctor.map f ≫ r y := by
  rw [← Category.assoc, hri, ← app_naturality_assoc, app_comp_r e i r hir hri]

/-- The functor of the images of the components of an idempotent. -/
def splitFunctor : D ⥤ C where
  obj := H
  map {x y} f := i x ≫ G.toFunctor.map f ≫ r y
  map_id x := by rw [CategoryTheory.Functor.map_id, Category.id_comp, hir]
  map_comp {x y z} f g := by
    rw [Category.assoc, Category.assoc, r_i_map_r e i r hir hri, Functor.map_comp, Category.assoc]

include hri in
/-- The idempotent moves through the structure isomorphism. -/
@[reassoc]
theorem iso_r_i (Z : DrinfeldCenter D) (x : D) :
    (G.iso Z x).hom ≫ r ((forget D).obj Z ⊗ x) ≫ i ((forget D).obj Z ⊗ x) =
      (value P).obj Z ◁ app e x ≫ (G.iso Z x).hom := by
  rw [hri, app_comm]

include hir hri in
/-- The structure isomorphism of the image, before it is split, ends in the image. -/
theorem whiskerLeft_i_iso_r_i (Z : DrinfeldCenter D) (x : D) :
    (value P).obj Z ◁ i x ≫ (G.iso Z x).hom ≫ r ((forget D).obj Z ⊗ x) ≫
        i ((forget D).obj Z ⊗ x) = (value P).obj Z ◁ i x ≫ (G.iso Z x).hom := by
  rw [iso_r_i e i r hri, ← MonoidalCategory.whiskerLeft_comp_assoc, i_comp_app e i r hir hri]

include hir hri in
/-- The structure isomorphism, followed by the projection, starts in the image. -/
theorem whiskerLeft_r_i_iso_r (Z : DrinfeldCenter D) (x : D) :
    (value P).obj Z ◁ (r x ≫ i x) ≫ (G.iso Z x).hom ≫ r ((forget D).obj Z ⊗ x) =
      (G.iso Z x).hom ≫ r ((forget D).obj Z ⊗ x) := by
  rw [hri, app_comm_assoc, app_comp_r e i r hir hri]

/-- The structure isomorphisms of the image of an idempotent. -/
def splitIso (Z : DrinfeldCenter D) (x : D) :
    (value P).obj Z ⊗ H x ≅ H ((forget D).obj Z ⊗ x) where
  hom := (value P).obj Z ◁ i x ≫ (G.iso Z x).hom ≫ r ((forget D).obj Z ⊗ x)
  inv := i ((forget D).obj Z ⊗ x) ≫ (G.iso Z x).inv ≫ (value P).obj Z ◁ r x
  hom_inv_id := by
    have h := whiskerLeft_i_iso_r_i e i r hir hri Z x
    calc _ = ((value P).obj Z ◁ i x ≫ (G.iso Z x).hom ≫ r ((forget D).obj Z ⊗ x) ≫
          i ((forget D).obj Z ⊗ x)) ≫ (G.iso Z x).inv ≫ (value P).obj Z ◁ r x := by
          simp only [Category.assoc]
      _ = _ := by
          rw [h]
          simp [← MonoidalCategory.whiskerLeft_comp, hir]
  inv_hom_id := by
    simp only [Category.assoc]
    rw [← MonoidalCategory.whiskerLeft_comp_assoc, whiskerLeft_r_i_iso_r e i r hir hri,
      Iso.inv_hom_id_assoc, hir]

/-- The image of an idempotent of a functor over the centre, from splittings of its
components. -/
def splitObj : ModFunctor k P where
  toFunctor := splitFunctor e i r hir hri
  additive := ⟨fun {x y f g} => by
    simp [splitFunctor]
    rfl⟩
  linear := ⟨fun {x y} f c => by
    simp [splitFunctor]
    rfl⟩
  iso := splitIso e i r hir hri
  iso_naturality_left {Z Z'} f x := by
    simp only [splitIso, splitFunctor, Category.assoc]
    rw [r_i_map_r e i r hir hri, ← whisker_exchange_assoc,
      reassoc_of% G.iso_naturality_left f x]
  iso_naturality_right Z {x x'} f := by
    simp only [splitIso, splitFunctor, Category.assoc, MonoidalCategory.whiskerLeft_comp]
    rw [r_i_map_r e i r hir hri, ← MonoidalCategory.whiskerLeft_comp_assoc _ (r x') (i x'),
      whiskerLeft_r_i_iso_r e i r hir hri, reassoc_of% G.iso_naturality_right Z f]
  iso_assoc Z Z' x := by
    simp only [splitIso, splitFunctor, Category.assoc, MonoidalCategory.whiskerLeft_comp]
    rw [r_i_map_r e i r hir hri, ← whisker_exchange_assoc, reassoc_of% G.iso_assoc Z Z' x,
      tensor_whiskerLeft]
    simp only [Category.assoc, Iso.inv_hom_id_assoc]
    rw [← MonoidalCategory.whiskerLeft_comp_assoc ((value P).obj Z) (r _) (i _),
      whiskerLeft_r_i_iso_r e i r hir hri]
  iso_unit x := by
    simp only [splitIso, splitFunctor, Category.assoc]
    rw [r_i_map_r e i r hir hri, ← whisker_exchange_assoc, reassoc_of% G.iso_unit x,
      leftUnitor_naturality_assoc, hir, Category.comp_id]

/-- The inclusion of the image of an idempotent. -/
def splitIncl : splitObj e i r hir hri ⟶ G :=
  homMk i
    (fun {x y} f => by
      change (i x ≫ G.toFunctor.map f ≫ r y) ≫ i y = _
      rw [Category.assoc, Category.assoc, hri, app_naturality, ← Category.assoc,
        i_comp_app e i r hir hri]
      rfl)
    (fun Z x => by
      change _ = ((value P).obj Z ◁ i x ≫ (G.iso Z x).hom ≫ r _) ≫ i _
      simp only [Category.assoc]
      exact (whiskerLeft_i_iso_r_i e i r hir hri Z x).symm)

/-- The projection onto the image of an idempotent. -/
def splitProj : G ⟶ splitObj e i r hir hri :=
  homMk r (fun f => (r_i_map_r e i r hir hri f).symm)
    (fun Z x => by
      change (value P).obj Z ◁ r x ≫ (value P).obj Z ◁ i x ≫ (G.iso Z x).hom ≫ r _ = _
      rw [← MonoidalCategory.whiskerLeft_comp_assoc, whiskerLeft_r_i_iso_r e i r hir hri]
      rfl)

end Split

/-- Idempotents of functors over the centre split. -/
instance isIdempotentComplete [IsIdempotentComplete C] :
    IsIdempotentComplete (ModFunctor k P) where
  idempotents_split G e he := by
    have h : ∀ x, ∃ (Y : C) (i : Y ⟶ G.toFunctor.obj x) (r : G.toFunctor.obj x ⟶ Y),
        i ≫ r = 𝟙 Y ∧ r ≫ i = app e x := fun x =>
      IsIdempotentComplete.idempotents_split _ (app e x)
        (by rw [← app_comp, he])
    choose H i r hir hri using h
    exact ⟨splitObj e i r hir hri, splitIncl e i r hir hri, splitProj e i r hir hri,
      hom_ext fun x => hir x, hom_ext fun x => hri x⟩

omit [Linear k C] [MonoidalLinear k C] [P.Monoidal] in
/-- For an induction section `S` of `D` with non-zero unit object and a faithful `P`, the value
`P (J 𝟙)` is not zero. -/
theorem not_isZero_value_J [MonoidalPreadditive D] [MonoidalLinear k D] [P.Faithful]
    [P.PreservesZeroMorphisms] (S : MoritaCentre.InductionSection k D)
    (h1 : ¬ IsZero (𝟙_ D)) : ¬ IsZero ((value P).obj (S.J.obj (𝟙_ D))) := by
  intro h
  apply h1
  rw [IsZero.iff_id_eq_zero] at h ⊢
  have hJ : 𝟙 (S.J.obj (𝟙_ D)) = 0 := by
    apply P.map_injective
    apply (forget C).map_injective
    rw [P.map_zero, Functor.map_zero, P.map_id, CategoryTheory.Functor.map_id]
    exact h
  rw [← S.η_κ (𝟙_ D), ← Category.comp_id (S.η (𝟙_ D)),
    ← CategoryTheory.Functor.map_id (forget D), hJ]
  simp

end ModFunctor

end TensorCat
