/-
The tensorator of the graded functor between two extensions with frames.
-/
import Canon.Lemmas.TensorCat.GradedExtension.ComparisonScalar
import Canon.Lemmas.TensorCat.GradedExtension.Frame
import Canon.Lemmas.TensorCat.GradedExtension.Tensorator

/-!
# The tensorator of a change of frame

On the images of the framed categories the tensor product is the given composite in both
extensions, so the functor of a change of frame carries a natural isomorphism
`F x ⊗ F y ≅ F (x ⊗ y)`.  It is coherent up to `ω` on homogeneous objects when the associativity
isomorphisms of the second frame are `ω` times those of the first.

* `TensorCat.GradedExtension.Frame.tensorator`: the isomorphism.
* `TensorCat.GradedExtension.Frame.tensorator_associativity_of_mem`: its coherence up to `ω`.
* `TensorCat.GradedExtension.Frame.tensorator_associativity`: its coherence when `ω = 1`.
* `TensorCat.GradedExtension.Frame.toTensorator`: the functor as a tensorator up to `ω`, with
  `map_cmp_tensorator` the equation that carries one comparison to the other.
-/

noncomputable section

namespace TensorCat

open CategoryTheory CategoryTheory.Limits MonoidalCategory

universe w t

variable {k : Type w} [Field k] {C : FinTensorCat.{w, w, w + 1} k} {G : Type t} [Group G]

namespace GradedExtension

/-- Two natural families on pairs of objects that agree on homogeneous objects are equal. -/
theorem hom_ext₂ (E : GradedExtension C G) {D : Type (w + 1)} [Category.{w} D] [Preadditive D]
    (A B : E.total.carrier ⥤ E.total.carrier ⥤ D) [A.Additive] [∀ X, (A.obj X).Additive]
    {φ φ' : ∀ X Y, (A.obj X).obj Y ⟶ (B.obj X).obj Y}
    (hφ : ∀ {X X' Y Y'} (f : X ⟶ X') (f' : Y ⟶ Y'), (A.map f).app Y ≫ (A.obj X').map f' ≫
      φ X' Y' = φ X Y ≫ (B.map f).app Y ≫ (B.obj X').map f')
    (hφ' : ∀ {X X' Y Y'} (f : X ⟶ X') (f' : Y ⟶ Y'), (A.map f).app Y ≫ (A.obj X').map f' ≫
      φ' X' Y' = φ' X Y ≫ (B.map f).app Y ≫ (B.obj X').map f')
    (h : ∀ {a b : G} {x y}, E.grading.component a x → E.grading.component b y →
      φ x y = φ' x y) (X Y : E.total.carrier) : φ X Y = φ' X Y := by
  have : (A.flip.obj Y).Additive :=
    ⟨fun {_ _ f f'} => by simp [Functor.map_add]⟩
  refine E.grading.hom_ext_map (A.flip.obj Y) fun a x hx i => ?_
  refine E.grading.hom_ext_map (A.obj x) fun b y hy j => ?_
  change (A.obj x).map j ≫ (A.map i).app Y ≫ φ X Y = (A.obj x).map j ≫ (A.map i).app Y ≫ φ' X Y
  rw [(A.map i).naturality_assoc, (A.map i).naturality_assoc, hφ i j, hφ' i j, h hx hy]

namespace Frame

variable {M : G → FinBimodCat k C C} {E E' : GradedExtension C G}
  {t : ∀ {g h m : G}, g * h = m → FinBimodCat.Composite (M g) (M h) (M m)}
  (K : E.Frame t) (K' : E'.Frame t) [Fintype G] [DecidableEq G]

theorem functorIso_naturality (g : G) {u u' : (M g).carrier} (f : u ⟶ u') :
    (K.functor K').map ((intoTotal (K.map g)).map f) ≫ (K.functorIso K' g).hom.app u' =
      (K.functorIso K' g).hom.app u ≫ (intoTotal (K'.map g)).map f :=
  (K.functorIso K' g).hom.naturality f

/-- The image of an object that an identification presents. -/
def presentIso {g : G} {u : (M g).carrier} {x : E.total.carrier}
    (i : (intoTotal (K.map g)).obj u ≅ x) :
    (K.functor K').obj x ≅ (intoTotal (K'.map g)).obj u :=
  (K.functor K').mapIso i.symm ≪≫ (K.functorIso K' g).app u

theorem presentIso_naturality {g : G} {u u' : (M g).carrier} {x x' : E.total.carrier}
    (i : (intoTotal (K.map g)).obj u ≅ x) (i' : (intoTotal (K.map g)).obj u' ≅ x') (f : x ⟶ x')
    (a : u ⟶ u') (ha : (intoTotal (K.map g)).map a = i.hom ≫ f ≫ i'.inv) :
    (K.functor K').map f ≫ (K.presentIso K' i').hom =
      (K.presentIso K' i).hom ≫ (intoTotal (K'.map g)).map a := by
  simp only [presentIso, Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom, Iso.app_hom,
    Category.assoc]
  rw [← K.functorIso_naturality K' g a, ha, ← Functor.map_comp_assoc, ← Functor.map_comp_assoc,
    Iso.inv_hom_id_assoc]

/-- The tensorator on objects that identifications present. -/
def pairIso {g h m : G} (p : g * h = m) {u : (M g).carrier} {v : (M h).carrier}
    {x y : E.total.carrier} (i : (intoTotal (K.map g)).obj u ≅ x)
    (j : (intoTotal (K.map h)).obj v ≅ y) :
    (K.functor K').obj x ⊗ (K.functor K').obj y ≅ (K.functor K').obj (x ⊗ y) :=
  (K.presentIso K' i ⊗ᵢ K.presentIso K' j) ≪≫ ((K'.cmp p).iso u v).symm ≪≫
    ((K.functorIso K' m).app _).symm ≪≫
      (K.functor K').mapIso ((K.cmp p).iso u v ≪≫ (i ⊗ᵢ j))

theorem pairIso_naturality {g h m : G} (p : g * h = m) {u u' : (M g).carrier}
    {v v' : (M h).carrier} {x x' y y' : E.total.carrier} (i : (intoTotal (K.map g)).obj u ≅ x)
    (i' : (intoTotal (K.map g)).obj u' ≅ x') (j : (intoTotal (K.map h)).obj v ≅ y)
    (j' : (intoTotal (K.map h)).obj v' ≅ y') (f : x ⟶ x') (f' : y ⟶ y') :
    ((K.functor K').map f ⊗ₘ (K.functor K').map f') ≫ (K.pairIso K' p i' j').hom =
      (K.pairIso K' p i j).hom ≫ (K.functor K').map (f ⊗ₘ f') := by
  obtain ⟨a, ha⟩ := (intoTotal (K.map g)).map_surjective (i.hom ≫ f ≫ i'.inv)
  obtain ⟨b, hb⟩ := (intoTotal (K.map h)).map_surjective (j.hom ≫ f' ≫ j'.inv)
  simp only [pairIso, Iso.trans_hom, Iso.symm_hom, tensorIso_hom, Category.assoc]
  rw [tensorHom_comp_tensorHom_assoc, K.presentIso_naturality K' i i' f a ha,
    K.presentIso_naturality K' j j' f' b hb, ← tensorHom_comp_tensorHom_assoc]
  congr 1
  have h₁ := (K'.cmp p).natural a b
  have h₂ := (K.cmp p).natural a b
  rw [← Category.assoc _ ((K'.cmp p).iso u' v').inv,
    show ((intoTotal (K'.map g)).map a ⊗ₘ (intoTotal (K'.map h)).map b) ≫
      ((K'.cmp p).iso u' v').inv = ((K'.cmp p).iso u v).inv ≫ (intoTotal (K'.map m)).map
        (((t p).functor.functor.map a).app v ≫ ((t p).functor.functor.obj u').map b) by
      rw [Iso.comp_inv_eq, Category.assoc, h₁, Iso.inv_hom_id_assoc],
    Category.assoc]
  congr 1
  simp only [Iso.app_inv, Functor.mapIso_hom, Iso.trans_hom, tensorIso_hom]
  rw [← Category.assoc, (K.functorIso K' m).inv.naturality, Category.assoc]
  congr 1
  rw [Functor.comp_map, ← Functor.map_comp, ← Functor.map_comp, reassoc_of% h₂]
  congr 1
  rw [Category.assoc, tensorHom_comp_tensorHom, tensorHom_comp_tensorHom, ha, hb]
  simp

/-- The tensorator on homogeneous objects. -/
def homogeneousIso {a b : G} (x y : E.total.carrier) (hx : E.grading.component a x)
    (hy : E.grading.component b y) :
    (K.functor K').obj x ⊗ (K.functor K').obj y ≅ (K.functor K').obj (x ⊗ y) :=
  K.pairIso K' rfl (K.exists_preimage hx).choose_spec.some (K.exists_preimage hy).choose_spec.some

theorem homogeneousIso_eq {g h m : G} (p : g * h = m) {u : (M g).carrier} {v : (M h).carrier}
    {x y : E.total.carrier} (i : (intoTotal (K.map g)).obj u ≅ x)
    (j : (intoTotal (K.map h)).obj v ≅ y) (hx : E.grading.component g x)
    (hy : E.grading.component h y) :
    (K.homogeneousIso K' x y hx hy).hom = (K.pairIso K' p i j).hom := by
  subst p
  have h := K.pairIso_naturality K' rfl i (K.exists_preimage hx).choose_spec.some j
    (K.exists_preimage hy).choose_spec.some (𝟙 x) (𝟙 y)
  simpa [homogeneousIso] using h

theorem homogeneousIso_naturality {a b : G} {x x' y y' : E.total.carrier}
    (hx : E.grading.component a x) (hy : E.grading.component b y)
    (hx' : E.grading.component a x') (hy' : E.grading.component b y') (f : x ⟶ x')
    (f' : y ⟶ y') :
    ((K.functor K').map f ⊗ₘ (K.functor K').map f') ≫ (K.homogeneousIso K' x' y' hx' hy').hom =
      (K.homogeneousIso K' x y hx hy).hom ≫ (K.functor K').map (f ⊗ₘ f') :=
  K.pairIso_naturality K' rfl _ _ _ _ f f'

/-- The tensor products of the images. -/
abbrev imageTensor : E.total.carrier ⥤ E.total.carrier ⥤ E'.total.carrier :=
  K.functor K' ⋙ curriedTensor E'.total.carrier ⋙
    (Functor.whiskeringLeft _ _ _).obj (K.functor K')

/-- The images of the tensor products. -/
abbrev tensorImage : E.total.carrier ⥤ E.total.carrier ⥤ E'.total.carrier :=
  curriedTensor E.total.carrier ⋙ (Functor.whiskeringRight _ _ _).obj (K.functor K')

/-- The tensorator. -/
def tensoratorHom (X Y : E.total.carrier) :
    (K.functor K').obj X ⊗ (K.functor K').obj Y ⟶ (K.functor K').obj (X ⊗ Y) :=
  E.grading.extendNat (A := K.imageTensor K') (B := K.tensorImage K')
    (fun x y hx hy => (K.homogeneousIso K' x y hx hy).hom) X Y

/-- The inverse of the tensorator. -/
def tensoratorInv (X Y : E.total.carrier) :
    (K.functor K').obj (X ⊗ Y) ⟶ (K.functor K').obj X ⊗ (K.functor K').obj Y :=
  E.grading.extendNat (A := K.tensorImage K') (B := K.imageTensor K')
    (fun x y hx hy => (K.homogeneousIso K' x y hx hy).inv) X Y

theorem tensorImage_comp {x x' y y' : E.total.carrier} (f : x ⟶ x') (f' : y ⟶ y') :
    ((K.tensorImage K').map f).app y ≫ ((K.tensorImage K').obj x').map f' =
      (K.functor K').map (f ⊗ₘ f') := by
  simp [MonoidalCategory.tensorHom_def]

theorem imageTensor_comp {x x' y y' : E.total.carrier} (f : x ⟶ x') (f' : y ⟶ y') :
    ((K.imageTensor K').map f).app y ≫ ((K.imageTensor K').obj x').map f' =
      (K.functor K').map f ⊗ₘ (K.functor K').map f' := by
  simp [MonoidalCategory.tensorHom_def]

instance (X : E.total.carrier) : ((K.tensorImage K').obj X).Additive where
  map_add {_ _ f f'} := by simp

instance : (K.tensorImage K').Additive where
  map_add {_ _ f f'} := by ext Y; simp

instance (X : E.total.carrier) : ((K.imageTensor K').obj X).Additive where
  map_add {_ _ f f'} := by simp

instance : (K.imageTensor K').Additive where
  map_add {_ _ f f'} := by ext Y; simp

theorem tensoratorHom_naturality {X X' Y Y' : E.total.carrier} (f : X ⟶ X') (f' : Y ⟶ Y') :
    ((K.functor K').map f ⊗ₘ (K.functor K').map f') ≫ K.tensoratorHom K' X' Y' =
      K.tensoratorHom K' X Y ≫ (K.functor K').map (f ⊗ₘ f') := by
  rw [← imageTensor_comp, ← tensorImage_comp, Category.assoc]
  refine Grading.extendNat_naturality _ (fun hx hy hx' hy' g g' => ?_) f f'
  rw [← Category.assoc, imageTensor_comp, tensorImage_comp,
    homogeneousIso_naturality]

theorem tensoratorInv_naturality {X X' Y Y' : E.total.carrier} (f : X ⟶ X') (f' : Y ⟶ Y') :
    (K.functor K').map (f ⊗ₘ f') ≫ K.tensoratorInv K' X' Y' =
      K.tensoratorInv K' X Y ≫ ((K.functor K').map f ⊗ₘ (K.functor K').map f') := by
  rw [← imageTensor_comp, ← tensorImage_comp, Category.assoc]
  refine Grading.extendNat_naturality _ (fun hx hy hx' hy' g g' => ?_) f f'
  rw [← Category.assoc, imageTensor_comp, tensorImage_comp, Iso.comp_inv_eq, Category.assoc,
    homogeneousIso_naturality K K' hx hy, Iso.inv_hom_id_assoc]

theorem tensoratorHom_of_mem {a b : G} {x y : E.total.carrier} (hx : E.grading.component a x)
    (hy : E.grading.component b y) :
    K.tensoratorHom K' x y = (K.homogeneousIso K' x y hx hy).hom := by
  refine Grading.extendNat_of_mem _ (fun hx hy hx' hy' g g' => ?_) hx hy
  rw [← Category.assoc, imageTensor_comp, tensorImage_comp, homogeneousIso_naturality]

theorem tensoratorInv_of_mem {a b : G} {x y : E.total.carrier} (hx : E.grading.component a x)
    (hy : E.grading.component b y) :
    K.tensoratorInv K' x y = (K.homogeneousIso K' x y hx hy).inv := by
  refine Grading.extendNat_of_mem _ (fun hx hy hx' hy' g g' => ?_) hx hy
  rw [← Category.assoc, imageTensor_comp, tensorImage_comp, Iso.comp_inv_eq, Category.assoc,
    homogeneousIso_naturality K K' hx hy, Iso.inv_hom_id_assoc]

/-- The tensorator, as an isomorphism. -/
def tensorator (X Y : E.total.carrier) :
    (K.functor K').obj X ⊗ (K.functor K').obj Y ≅ (K.functor K').obj (X ⊗ Y) where
  hom := K.tensoratorHom K' X Y
  inv := K.tensoratorInv K' X Y
  hom_inv_id := by
    refine hom_ext₂ E (K.imageTensor K') (K.imageTensor K')
      (φ := fun X Y => K.tensoratorHom K' X Y ≫ K.tensoratorInv K' X Y)
      (φ' := fun X Y => 𝟙 _) (fun f f' => ?_) (fun f f' => ?_) (fun hx hy => ?_) X Y
    · rw [← Category.assoc, imageTensor_comp, reassoc_of% K.tensoratorHom_naturality K' f f',
        K.tensoratorInv_naturality K' f f', Category.assoc]
    · rw [Category.comp_id, Category.id_comp]
    · simp [K.tensoratorHom_of_mem K' hx hy, K.tensoratorInv_of_mem K' hx hy]
  inv_hom_id := by
    refine hom_ext₂ E (K.tensorImage K') (K.tensorImage K')
      (φ := fun X Y => K.tensoratorInv K' X Y ≫ K.tensoratorHom K' X Y)
      (φ' := fun X Y => 𝟙 _) (fun f f' => ?_) (fun f f' => ?_) (fun hx hy => ?_) X Y
    · rw [← Category.assoc, tensorImage_comp, reassoc_of% K.tensoratorInv_naturality K' f f',
        K.tensoratorHom_naturality K' f f', Category.assoc]
    · rw [Category.comp_id, Category.id_comp]
    · simp [K.tensoratorHom_of_mem K' hx hy, K.tensoratorInv_of_mem K' hx hy]

@[reassoc]
theorem tensoratorHom_image {g h m : G} (p : g * h = m) (u : (M g).carrier) (v : (M h).carrier) :
    K.tensoratorHom K' ((intoTotal (K.map g)).obj u) ((intoTotal (K.map h)).obj v) =
      ((K.functorIso K' g).hom.app u ⊗ₘ (K.functorIso K' h).hom.app v) ≫
        ((K'.cmp p).iso u v).inv ≫ (K.functorIso K' m).inv.app _ ≫
          (K.functor K').map ((K.cmp p).iso u v).hom := by
  rw [K.tensoratorHom_of_mem K' (K.map_mem g u) (K.map_mem h v),
    K.homogeneousIso_eq K' p (Iso.refl _) (Iso.refl _)]
  simp [pairIso, presentIso]

variable {ω : G → G → G → kˣ}
  (hω : ∀ {g h l gh hl m : G} (p : g * h = gh) (q : h * l = hl) (p' : gh * l = m)
    (q' : g * hl = m) (u : (M g).carrier) (v : (M h).carrier) (r : (M l).carrier),
    (Comparison.assocMap (K'.cmp p) (K'.cmp p') (K'.cmp q) (K'.cmp q') u v r).hom =
      (ω g h l : k) • (Comparison.assocMap (K.cmp p) (K.cmp p') (K.cmp q) (K.cmp q') u v r).hom)

include hω

theorem tensorator_associativity_image {g h l : G} (u : (M g).carrier) (v : (M h).carrier)
    (r : (M l).carrier) :
    K.tensoratorHom K' ((intoTotal (K.map g)).obj u) ((intoTotal (K.map h)).obj v) ▷
          (K.functor K').obj ((intoTotal (K.map l)).obj r) ≫
        K.tensoratorHom K' ((intoTotal (K.map g)).obj u ⊗ (intoTotal (K.map h)).obj v)
            ((intoTotal (K.map l)).obj r) ≫
          (K.functor K').map ((ω g h l : k) • (α_ _ _ _).hom) =
      (α_ _ _ _).hom ≫
        (K.functor K').obj ((intoTotal (K.map g)).obj u) ◁
          K.tensoratorHom K' ((intoTotal (K.map h)).obj v) ((intoTotal (K.map l)).obj r) ≫
        K.tensoratorHom K' ((intoTotal (K.map g)).obj u)
          ((intoTotal (K.map h)).obj v ⊗ (intoTotal (K.map l)).obj r) := by
  let p : g * h = g * h := rfl
  let q : h * l = h * l := rfl
  let p' : g * h * l = g * h * l := rfl
  let q' : g * (h * l) = g * h * l := (mul_assoc g h l).symm
  have n₁ := K.tensoratorHom_naturality K' ((K.cmp p).iso u v).hom
    (𝟙 ((intoTotal (K.map l)).obj r))
  have n₂ := K.tensoratorHom_naturality K' (𝟙 ((intoTotal (K.map g)).obj u))
    ((K.cmp q).iso v r).hom
  simp only [CategoryTheory.Functor.map_id, tensorHom_id, id_tensorHom] at n₁ n₂
  have A := congrArg ((K.functor K').map ·)
    (Comparison.map_assocMap (K.cmp p) (K.cmp p') (K.cmp q) (K.cmp q') u v r)
  have B := Comparison.map_assocMap (K'.cmp p) (K'.cmp p') (K'.cmp q) (K'.cmp q') u v r
  rw [hω p q p' q' u v r, Functor.map_smul] at B
  have N := (K.functorIso K' (g * h * l)).inv.naturality
    (Comparison.assocMap (K.cmp p) (K.cmp p') (K.cmp q) (K.cmp q') u v r).hom
  simp only [Functor.map_comp] at A
  rw [K.tensoratorHom_image K' p u v, K.tensoratorHom_image K' q v r]
  simp only [comp_whiskerRight, MonoidalCategory.whiskerLeft_comp, Category.assoc]
  rw [reassoc_of% n₁, n₂, K.tensoratorHom_image_assoc K' p' _ r,
    K.tensoratorHom_image_assoc K' q' u _, Functor.map_smul]
  simp only [Linear.comp_smul]
  rw [← A, whiskerRight_comp_tensorHom_assoc, whiskerLeft_comp_tensorHom_assoc,
    Iso.inv_hom_id_app, Iso.inv_hom_id_app]
  simp only [Functor.comp_map] at N
  rw [← reassoc_of% N]
  have B' : (ω g h l : k) • (intoTotal (K'.map (g * h * l))).map
        (Comparison.assocMap (K.cmp p) (K.cmp p') (K.cmp q) (K.cmp q') u v r).hom =
      ((K'.cmp p').iso _ r).hom ≫ ((K'.cmp p).iso u v).hom ▷ (intoTotal (K'.map l)).obj r ≫
        (α_ _ _ _).hom ≫ (intoTotal (K'.map g)).obj u ◁ ((K'.cmp q).iso v r).inv ≫
          ((K'.cmp q').iso u _).inv := by
    rw [← cancel_mono (((K'.cmp q').iso u _ ≪≫
      whiskerLeftIso _ ((K'.cmp q).iso v r)).hom)]
    simpa using B
  rw [← eq_inv_smul_iff₀ (Units.ne_zero _)] at B'
  simp only [B', Linear.smul_comp, Linear.comp_smul, smul_smul,
    mul_inv_cancel₀ (Units.ne_zero (ω g h l)), one_smul, Category.assoc]
  simp only [MonoidalCategory.tensorHom_def, id_whiskerRight, MonoidalCategory.whiskerLeft_id,
    Category.id_comp, Category.assoc, comp_whiskerRight, MonoidalCategory.whiskerLeft_comp]
  rw [Iso.inv_hom_id_assoc, whisker_exchange_assoc, inv_hom_whiskerRight_assoc]
  dsimp only [Functor.comp_obj]
  rw [associator_naturality_right_assoc, associator_naturality_middle_assoc,
    associator_naturality_left_assoc, whisker_exchange_assoc, whisker_exchange_assoc,
    whisker_exchange_assoc]

omit hω in
/-- Both sides of the associativity square are natural. -/
theorem tensorator_square_naturality (c : k) {x x' y y' z z' : E.total.carrier} (f : x ⟶ x')
    (f' : y ⟶ y') (f'' : z ⟶ z') :
    ((((K.functor K').map f ⊗ₘ (K.functor K').map f') ⊗ₘ (K.functor K').map f'') ≫
        K.tensoratorHom K' x' y' ▷ (K.functor K').obj z' ≫ K.tensoratorHom K' (x' ⊗ y') z' ≫
          (K.functor K').map (c • (α_ x' y' z').hom) =
      (K.tensoratorHom K' x y ▷ (K.functor K').obj z ≫ K.tensoratorHom K' (x ⊗ y) z ≫
        (K.functor K').map (c • (α_ x y z).hom)) ≫ (K.functor K').map (f ⊗ₘ (f' ⊗ₘ f''))) ∧
    ((((K.functor K').map f ⊗ₘ (K.functor K').map f') ⊗ₘ (K.functor K').map f'') ≫
        (α_ _ _ _).hom ≫ (K.functor K').obj x' ◁ K.tensoratorHom K' y' z' ≫
          K.tensoratorHom K' x' (y' ⊗ z') =
      ((α_ _ _ _).hom ≫ (K.functor K').obj x ◁ K.tensoratorHom K' y z ≫
        K.tensoratorHom K' x (y ⊗ z)) ≫ (K.functor K').map (f ⊗ₘ (f' ⊗ₘ f''))) := by
  refine ⟨?_, ?_⟩
  · rw [tensorHom_comp_whiskerRight_assoc, K.tensoratorHom_naturality,
      ← whiskerRight_comp_tensorHom_assoc, reassoc_of% K.tensoratorHom_naturality]
    simp only [Category.assoc, Functor.map_smul, Linear.comp_smul, Linear.smul_comp,
      ← Functor.map_comp, MonoidalCategory.associator_naturality]
  · rw [associator_naturality_assoc, tensorHom_comp_whiskerLeft_assoc,
      K.tensoratorHom_naturality, ← whiskerLeft_comp_tensorHom_assoc,
      K.tensoratorHom_naturality]
    simp only [Category.assoc]

/-- The tensorator is coherent up to `ω` on homogeneous objects. -/
theorem tensorator_associativity_of_mem {g h l : G} {x y z : E.total.carrier}
    (hx : E.grading.component g x) (hy : E.grading.component h y)
    (hz : E.grading.component l z) :
    K.tensoratorHom K' x y ▷ (K.functor K').obj z ≫ K.tensoratorHom K' (x ⊗ y) z ≫
        (K.functor K').map ((ω g h l : k) • (α_ x y z).hom) =
      (α_ _ _ _).hom ≫ (K.functor K').obj x ◁ K.tensoratorHom K' y z ≫
        K.tensoratorHom K' x (y ⊗ z) := by
  obtain ⟨u, ⟨i⟩⟩ := K.exists_preimage hx
  obtain ⟨v, ⟨j⟩⟩ := K.exists_preimage hy
  obtain ⟨r, ⟨e⟩⟩ := K.exists_preimage hz
  obtain ⟨h₁, h₂⟩ := K.tensorator_square_naturality K' (ω g h l : k) i.hom j.hom e.hom
  rw [← cancel_epi (((((K.functor K').mapIso i) ⊗ᵢ ((K.functor K').mapIso j)) ⊗ᵢ
    ((K.functor K').mapIso e)).hom)]
  simp only [tensorIso_hom, Functor.mapIso_hom]
  rw [h₁, h₂, K.tensorator_associativity_image K' hω]

/-- The functor of a change of frame as a tensorator coherent up to `ω`. -/
def toTensorator : Tensorator ω E E' where
  functor := K.functor K'
  isRightExactLinear := ⟨inferInstance, inferInstance, inferInstance⟩
  tensorIso := K.tensorator K'
  tensorIso_naturality f f' := K.tensoratorHom_naturality K' f f'
  tensorIso_assoc hx hy hz := K.tensorator_associativity_of_mem K' hω hx hy hz

omit hω in
/-- The functor carries the comparisons of one frame to those of the other. -/
theorem map_cmp_tensorator {g h m : G} (p : g * h = m) (u : (M g).carrier) (v : (M h).carrier) :
    (K.functor K').map ((K.cmp p).iso u v).hom ≫ (K.tensorator K' _ _).inv ≫
        ((K.functorIso K' g).hom.app u ⊗ₘ (K.functorIso K' h).hom.app v) =
      (K.functorIso K' m).hom.app _ ≫ ((K'.cmp p).iso u v).hom := by
  rw [← cancel_mono ((K'.cmp p).iso u v).inv, Category.assoc, Category.assoc, Category.assoc,
    Iso.hom_inv_id, Category.comp_id, ← cancel_mono ((K.functorIso K' m).inv.app _),
    Iso.hom_inv_id_app, ← cancel_mono ((K.functor K').map ((K.cmp p).iso u v).hom)]
  simp only [Category.assoc]
  rw [← K.tensoratorHom_image K' p u v, show K.tensoratorHom K' ((intoTotal (K.map g)).obj u)
    ((intoTotal (K.map h)).obj v) = (K.tensorator K' _ _).hom from rfl, Iso.inv_hom_id]
  exact (Category.comp_id _).trans (Category.id_comp _).symm

/-- Without twist the tensorator is coherent. -/
theorem tensorator_associativity (h1 : ∀ g h l, ω g h l = 1) (X Y Z : E.total.carrier) :
    K.tensoratorHom K' X Y ▷ (K.functor K').obj Z ≫ K.tensoratorHom K' (X ⊗ Y) Z ≫
        (K.functor K').map (α_ X Y Z).hom =
      (α_ _ _ _).hom ≫ (K.functor K').obj X ◁ K.tensoratorHom K' Y Z ≫
        K.tensoratorHom K' X (Y ⊗ Z) := by
  have natural : ∀ {x x' y y' z z' : E.total.carrier} (f : x ⟶ x') (f' : y ⟶ y') (f'' : z ⟶ z'),
      (K.tensoratorHom K' x y ▷ (K.functor K').obj z ≫ K.tensoratorHom K' (x ⊗ y) z ≫
          (K.functor K').map (α_ x y z).hom =
        (α_ _ _ _).hom ≫ (K.functor K').obj x ◁ K.tensoratorHom K' y z ≫
          K.tensoratorHom K' x (y ⊗ z)) →
      (((K.functor K').map f ⊗ₘ (K.functor K').map f') ⊗ₘ (K.functor K').map f'') ≫
          K.tensoratorHom K' x' y' ▷ (K.functor K').obj z' ≫ K.tensoratorHom K' (x' ⊗ y') z' ≫
            (K.functor K').map (α_ x' y' z').hom =
        (((K.functor K').map f ⊗ₘ (K.functor K').map f') ⊗ₘ (K.functor K').map f'') ≫
          (α_ _ _ _).hom ≫ (K.functor K').obj x' ◁ K.tensoratorHom K' y' z' ≫
            K.tensoratorHom K' x' (y' ⊗ z') := by
    intro x x' y y' z z' f f' f'' e
    obtain ⟨h₁, h₂⟩ := K.tensorator_square_naturality K' 1 f f' f''
    simp only [one_smul] at h₁
    rw [h₁, h₂, e]
  refine E.grading.hom_ext_map (K.functor K' ⋙ tensorRight ((K.functor K').obj Y) ⋙
    tensorRight ((K.functor K').obj Z)) fun a x hx i => ?_
  suffices h : K.tensoratorHom K' x Y ▷ (K.functor K').obj Z ≫ K.tensoratorHom K' (x ⊗ Y) Z ≫
      (K.functor K').map (α_ x Y Z).hom = (α_ _ _ _).hom ≫ (K.functor K').obj x ◁
        K.tensoratorHom K' Y Z ≫ K.tensoratorHom K' x (Y ⊗ Z) by
    simpa using natural i (𝟙 Y) (𝟙 Z) h
  refine E.grading.hom_ext_map (K.functor K' ⋙ tensorLeft ((K.functor K').obj x) ⋙
    tensorRight ((K.functor K').obj Z)) fun b y hy j => ?_
  suffices h : K.tensoratorHom K' x y ▷ (K.functor K').obj Z ≫ K.tensoratorHom K' (x ⊗ y) Z ≫
      (K.functor K').map (α_ x y Z).hom = (α_ _ _ _).hom ≫ (K.functor K').obj x ◁
        K.tensoratorHom K' y Z ≫ K.tensoratorHom K' x (y ⊗ Z) by
    simpa using natural (𝟙 x) j (𝟙 Z) h
  refine E.grading.hom_ext_map (K.functor K' ⋙
    tensorLeft ((K.functor K').obj x ⊗ (K.functor K').obj y)) fun c z hz l => ?_
  suffices h : K.tensoratorHom K' x y ▷ (K.functor K').obj z ≫ K.tensoratorHom K' (x ⊗ y) z ≫
      (K.functor K').map (α_ x y z).hom = (α_ _ _ _).hom ≫ (K.functor K').obj x ◁
        K.tensoratorHom K' y z ≫ K.tensoratorHom K' x (y ⊗ z) by
    simpa using natural (𝟙 x) (𝟙 y) l h
  simpa [h1] using K.tensorator_associativity_of_mem K' hω hx hy hz

end Frame

end GradedExtension

end TensorCat

end
