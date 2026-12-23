/-
The tensor product on the direct sum of glued bimodule categories.
-/
import Canon.Lemmas.TensorCat.GradedExtension.GlueData
import Mathlib.CategoryTheory.Pi.Basic
import Mathlib.CategoryTheory.Preadditive.Biproducts

/-!
# The semigroupal category of gluing data

For gluing data on bimodule categories `M g`, `g` in a finite group, the families `X g : M g`
form a category in which `(X ⊗ Y) m` is the sum of the products of `X g` and `Y h` over
`g * h = m`, and the associativity isomorphisms give an associator satisfying the pentagon.

* `TensorCat.GluingData.Total`: the category.
* `TensorCat.GluingData.tensor`, `TensorCat.GluingData.assocIso`: tensor product and associator.
* `TensorCat.GluingData.assocIso_naturality`, `TensorCat.GluingData.assocIso_pentagon`.
-/

noncomputable section

namespace TensorCat

open CategoryTheory CategoryTheory.Limits MonoidalCategory

universe w t

variable {k : Type w} [Field k] {C : FinTensorCat.{w, w, w + 1} k} {G : Type w} [Group G]
  {M : G → FinBimodCat k C C}

namespace GluingData

/-- A locally finite category has finite biproducts. -/
theorem hasFiniteBiproducts_of_isLocallyFinite (k : Type w) [Field k] (A : Type (w + 1))
    [Category.{w} A] [Preadditive A] [Linear k A] [IsLocallyFinite k A] :
    HasFiniteBiproducts A := by
  obtain ⟨_, rfl⟩ := IsLocallyFinite.abelian (k := k) (C := A)
  exact Abelian.hasFiniteBiproducts

instance (g : G) : HasFiniteBiproducts (M g).carrier :=
  hasFiniteBiproducts_of_isLocallyFinite k _

variable (Γ : GluingData M)

/-- The families of objects of the glued bimodule categories. -/
structure Total (Γ : GluingData M) : Type (w + 1) where
  /-- The object of each degree. -/
  obj : ∀ g, (M g).carrier

instance : Category.{w} Γ.Total where
  Hom X Y := ∀ g, X.obj g ⟶ Y.obj g
  id X g := 𝟙 (X.obj g)
  comp f f' g := f g ≫ f' g

variable {Γ}

@[ext]
theorem hom_ext {X Y : Γ.Total} {f f' : X ⟶ Y} (h : ∀ m, f m = f' m) : f = f' :=
  funext h

@[simp]
theorem id_apply (X : Γ.Total) (m : G) : (𝟙 X : X ⟶ X) m = 𝟙 (X.obj m) :=
  rfl

@[simp]
theorem comp_apply {X Y Z : Γ.Total} (f : X ⟶ Y) (f' : Y ⟶ Z) (m : G) :
    (f ≫ f') m = f m ≫ f' m :=
  rfl

instance (X Y : Γ.Total) : AddCommGroup (X ⟶ Y) :=
  inferInstanceAs (AddCommGroup (∀ m, X.obj m ⟶ Y.obj m))

instance (X Y : Γ.Total) : Module k (X ⟶ Y) :=
  inferInstanceAs (Module k (∀ m, X.obj m ⟶ Y.obj m))

instance : Preadditive Γ.Total where
  homGroup _ _ := inferInstance
  add_comp _ _ _ _ _ _ := hom_ext fun _ => Preadditive.add_comp ..
  comp_add _ _ _ _ _ _ := hom_ext fun _ => Preadditive.comp_add ..

instance : Linear k Γ.Total where
  homModule _ _ := inferInstance
  smul_comp _ _ _ _ _ _ := hom_ext fun _ => Linear.smul_comp ..
  comp_smul _ _ _ _ _ _ := hom_ext fun _ => Linear.comp_smul ..

variable (Γ) in
/-- The product of objects of two degrees. -/
abbrev box {g h m : G} (p : g * h = m) (x : (M g).carrier) (y : (M h).carrier) : (M m).carrier :=
  ((Γ.prod p).functor.functor.obj x).obj y

variable (Γ) in
/-- The product of morphisms of two degrees. -/
def boxMap {g h m : G} (p : g * h = m) {x x' : (M g).carrier} {y y' : (M h).carrier}
    (f : x ⟶ x') (f' : y ⟶ y') : Γ.box p x y ⟶ Γ.box p x' y' :=
  ((Γ.prod p).functor.functor.map f).app y ≫ ((Γ.prod p).functor.functor.obj x').map f'

@[simp]
theorem boxMap_id {g h m : G} (p : g * h = m) (x : (M g).carrier) (y : (M h).carrier) :
    Γ.boxMap p (𝟙 x) (𝟙 y) = 𝟙 _ := by
  simp [boxMap]

@[reassoc (attr := simp)]
theorem boxMap_comp {g h m : G} (p : g * h = m) {x x' x'' : (M g).carrier}
    {y y' y'' : (M h).carrier} (f : x ⟶ x') (f₁ : x' ⟶ x'') (f' : y ⟶ y') (f'₁ : y' ⟶ y'') :
    Γ.boxMap p f f' ≫ Γ.boxMap p f₁ f'₁ = Γ.boxMap p (f ≫ f₁) (f' ≫ f'₁) := by
  simp [boxMap]

theorem boxMap_id_left {g h m : G} (p : g * h = m) (x : (M g).carrier) {y y' : (M h).carrier}
    (f' : y ⟶ y') : Γ.boxMap p (𝟙 x) f' = ((Γ.prod p).functor.functor.obj x).map f' := by
  simp [boxMap]

theorem boxMap_id_right {g h m : G} (p : g * h = m) {x x' : (M g).carrier} (f : x ⟶ x')
    (y : (M h).carrier) : Γ.boxMap p f (𝟙 y) = ((Γ.prod p).functor.functor.map f).app y := by
  simp [boxMap]

@[reassoc]
theorem boxMap_assoc {g h l gh hl m : G} (p : g * h = gh) (q : h * l = hl) (p' : gh * l = m)
    (q' : g * hl = m) {x x' : (M g).carrier} {y y' : (M h).carrier} {z z' : (M l).carrier}
    (a : x ⟶ x') (b : y ⟶ y') (c : z ⟶ z') :
    Γ.boxMap p' (Γ.boxMap p a b) c ≫ ((Γ.assoc p q p' q').iso x' y' z').hom =
      ((Γ.assoc p q p' q').iso x y z).hom ≫ Γ.boxMap q' a (Γ.boxMap q b c) :=
  (Category.assoc _ _ _).trans ((Γ.assoc p q p' q').iso_naturality a b c)

instance {g h m : G} (p : g * h = m) (x : (M g).carrier) :
    ((Γ.prod p).functor.functor.obj x).Additive :=
  ((Γ.prod p).functor.isRightExactBilinear.1 x).1

instance {g h m : G} (p : g * h = m) (x : (M g).carrier) :
    ((Γ.prod p).functor.functor.obj x).Linear k :=
  ((Γ.prod p).functor.isRightExactBilinear.1 x).2.1

instance {g h m : G} (p : g * h = m) (y : (M h).carrier) :
    ((Γ.prod p).functor.functor.flip.obj y).Additive :=
  ((Γ.prod p).functor.isRightExactBilinear.2 y).1

instance {g h m : G} (p : g * h = m) (y : (M h).carrier) :
    ((Γ.prod p).functor.functor.flip.obj y).Linear k :=
  ((Γ.prod p).functor.isRightExactBilinear.2 y).2.1

@[simp]
theorem boxMap_add_left {g h m : G} (p : g * h = m) {x x' : (M g).carrier} (f₁ f₂ : x ⟶ x')
    {y y' : (M h).carrier} (f' : y ⟶ y') :
    Γ.boxMap p (f₁ + f₂) f' = Γ.boxMap p f₁ f' + Γ.boxMap p f₂ f' := by
  have h := ((Γ.prod p).functor.functor.flip.obj y).map_add (f := f₁) (g := f₂)
  simp only [Functor.flip_obj_map] at h
  simp [boxMap, h]

@[simp]
theorem boxMap_add_right {g h m : G} (p : g * h = m) {x x' : (M g).carrier} (f : x ⟶ x')
    {y y' : (M h).carrier} (f₁ f₂ : y ⟶ y') :
    Γ.boxMap p f (f₁ + f₂) = Γ.boxMap p f f₁ + Γ.boxMap p f f₂ := by
  simp [boxMap]

@[simp]
theorem boxMap_smul_left {g h m : G} (p : g * h = m) {x x' : (M g).carrier} (c : k) (f : x ⟶ x')
    {y y' : (M h).carrier} (f' : y ⟶ y') :
    Γ.boxMap p (c • f) f' = c • Γ.boxMap p f f' := by
  have h := ((Γ.prod p).functor.functor.flip.obj y).map_smul c f
  simp only [Functor.flip_obj_map] at h
  simp [boxMap, h]

@[simp]
theorem boxMap_smul_right {g h m : G} (p : g * h = m) {x x' : (M g).carrier} (f : x ⟶ x')
    {y y' : (M h).carrier} (c : k) (f' : y ⟶ y') :
    Γ.boxMap p f (c • f') = c • Γ.boxMap p f f' := by
  simp [boxMap, Functor.map_smul]

@[simp]
theorem boxMap_zero_left {g h m : G} (p : g * h = m) {x x' : (M g).carrier}
    {y y' : (M h).carrier} (f' : y ⟶ y') : Γ.boxMap p (0 : x ⟶ x') f' = 0 := by
  have h := ((Γ.prod p).functor.functor.flip.obj y).map_zero x x'
  simp only [Functor.flip_obj_map] at h
  simp [boxMap, h]

@[simp]
theorem boxMap_zero_right {g h m : G} (p : g * h = m) {x x' : (M g).carrier} (f : x ⟶ x')
    {y y' : (M h).carrier} : Γ.boxMap p f (0 : y ⟶ y') = 0 := by
  simp [boxMap]

variable [Finite G]

/-- The pairs of degrees with product `m`. -/
abbrev Pairs (m : G) := { p : G × G // p.1 * p.2 = m }

variable (Γ) in
/-- The summands of degree `m` of a tensor product. -/
abbrev summand (X Y : Γ.Total) (m : G) : Pairs m → (M m).carrier :=
  fun p => Γ.box p.2 (X.obj p.1.1) (Y.obj p.1.2)

variable (Γ) in
/-- The tensor product of two families. -/
def tensorObj (X Y : Γ.Total) : Γ.Total :=
  ⟨fun m => ⨁ Γ.summand X Y m⟩

variable (Γ) in
/-- The tensor product of two morphisms. -/
def tensorHom {X X' Y Y' : Γ.Total} (f : X ⟶ X') (f' : Y ⟶ Y') :
    Γ.tensorObj X Y ⟶ Γ.tensorObj X' Y' :=
  fun m => biproduct.map fun p : Pairs m => Γ.boxMap p.2 (f p.1.1) (f' p.1.2)

variable (Γ) in
/-- The inclusion of a summand of a tensor product. -/
def incl (X Y : Γ.Total) {g h m : G} (p : g * h = m) :
    Γ.box p (X.obj g) (Y.obj h) ⟶ (Γ.tensorObj X Y).obj m :=
  biproduct.ι (Γ.summand X Y m) ⟨(g, h), p⟩

variable (Γ) in
/-- The projection to a summand of a tensor product. -/
def proj (X Y : Γ.Total) {m : G} (p : Pairs m) :
    (Γ.tensorObj X Y).obj m ⟶ Γ.box p.2 (X.obj p.1.1) (Y.obj p.1.2) :=
  biproduct.π (Γ.summand X Y m) p

variable (Γ) in
/-- The map out of a tensor product given on the summands. -/
def desc (X Y : Γ.Total) {m : G} {W : (M m).carrier}
    (F : ∀ p : Pairs m, Γ.box p.2 (X.obj p.1.1) (Y.obj p.1.2) ⟶ W) :
    (Γ.tensorObj X Y).obj m ⟶ W :=
  biproduct.desc F

@[reassoc (attr := simp)]
theorem incl_desc (X Y : Γ.Total) {g h m : G} (p : g * h = m) {W : (M m).carrier}
    (F : ∀ p : Pairs m, Γ.box p.2 (X.obj p.1.1) (Y.obj p.1.2) ⟶ W) :
    Γ.incl X Y p ≫ Γ.desc X Y F = F ⟨(g, h), p⟩ :=
  biproduct.ι_desc F (⟨(g, h), p⟩ : Pairs m)

@[reassoc (attr := simp)]
theorem incl_proj_self (X Y : Γ.Total) {g h m : G} (p : g * h = m) :
    Γ.incl X Y p ≫ Γ.proj X Y ⟨(g, h), p⟩ = 𝟙 _ :=
  biproduct.ι_π_self (Γ.summand X Y m) ⟨(g, h), p⟩

theorem incl_proj_ne (X Y : Γ.Total) {g h m : G} (p : g * h = m) {q : Pairs m}
    (hq : (⟨(g, h), p⟩ : Pairs m) ≠ q) :
    Γ.incl X Y p ≫ Γ.proj X Y q = 0 :=
  biproduct.ι_π_ne (Γ.summand X Y m) hq

theorem sum_proj_incl (X Y : Γ.Total) (m : G) [Fintype (Pairs m)] :
    ∑ p : Pairs m, Γ.proj X Y p ≫ Γ.incl X Y p.2 = 𝟙 ((Γ.tensorObj X Y).obj m) := by
  classical
  refine biproduct.hom_ext' _ _ fun q => ?_
  change Γ.incl X Y q.2 ≫ _ = Γ.incl X Y q.2 ≫ 𝟙 _
  rw [Category.comp_id, Preadditive.comp_sum, Finset.sum_eq_single q]
  · rw [← Category.assoc]
    erw [incl_proj_self X Y q.2]
    rw [Category.id_comp]
  · intro b _ hb
    rw [← Category.assoc, incl_proj_ne X Y q.2 (Ne.symm hb), zero_comp]
  · simp

@[reassoc (attr := simp)]
theorem incl_tensorHom {X X' Y Y' : Γ.Total} (f : X ⟶ X') (f' : Y ⟶ Y') {g h m : G}
    (p : g * h = m) :
    Γ.incl X Y p ≫ Γ.tensorHom f f' m = Γ.boxMap p (f g) (f' h) ≫ Γ.incl X' Y' p :=
  biproduct.ι_map (fun q : Pairs m => Γ.boxMap q.2 (f q.1.1) (f' q.1.2)) ⟨(g, h), p⟩

theorem tensorObj_hom_ext {X Y : Γ.Total} {m : G} {W : (M m).carrier}
    {f f' : (Γ.tensorObj X Y).obj m ⟶ W}
    (h : ∀ {g h : G} (p : g * h = m), Γ.incl X Y p ≫ f = Γ.incl X Y p ≫ f') : f = f' :=
  biproduct.hom_ext' _ _ fun p => h p.2

/-- An additive functor keeps the inclusions of the summands jointly epimorphic. -/
theorem map_tensorObj_hom_ext {X Y : Γ.Total} {m : G} {D : Type*} [Category D] [Preadditive D]
    (F : (M m).carrier ⥤ D) [F.Additive] {W : D} {f f' : F.obj ((Γ.tensorObj X Y).obj m) ⟶ W}
    (h : ∀ {g h : G} (p : g * h = m), F.map (Γ.incl X Y p) ≫ f = F.map (Γ.incl X Y p) ≫ f') :
    f = f' := by
  classical
  have := Fintype.ofFinite (Pairs m)
  have hid : 𝟙 (F.obj ((Γ.tensorObj X Y).obj m)) = ∑ p : Pairs m,
      F.map (Γ.proj X Y p) ≫ F.map (Γ.incl X Y p.2) := by
    simp only [← F.map_comp, ← F.map_sum, sum_proj_incl, F.map_id]
  rw [← Category.id_comp f, ← Category.id_comp f', hid, Preadditive.sum_comp, Preadditive.sum_comp]
  exact Finset.sum_congr rfl fun p _ => by
    simp only [Category.assoc]
    exact congrArg _ (h p.2)

variable (Γ) in
/-- The inclusion of a summand of a triple tensor product bracketed on the left. -/
def inclLeft (X Y Z : Γ.Total) {g h gh l m : G} (p : g * h = gh) (p' : gh * l = m) :
    Γ.box p' (Γ.box p (X.obj g) (Y.obj h)) (Z.obj l) ⟶ (Γ.tensorObj (Γ.tensorObj X Y) Z).obj m :=
  Γ.boxMap p' (Γ.incl X Y p) (𝟙 _) ≫ Γ.incl (Γ.tensorObj X Y) Z p'

variable (Γ) in
/-- The inclusion of a summand of a triple tensor product bracketed on the right. -/
def inclRight (X Y Z : Γ.Total) {g h l hl m : G} (q : h * l = hl) (q' : g * hl = m) :
    Γ.box q' (X.obj g) (Γ.box q (Y.obj h) (Z.obj l)) ⟶ (Γ.tensorObj X (Γ.tensorObj Y Z)).obj m :=
  Γ.boxMap q' (𝟙 _) (Γ.incl Y Z q) ≫ Γ.incl X (Γ.tensorObj Y Z) q'

theorem inclLeft_hom_ext {X Y Z : Γ.Total} {m : G} {W : (M m).carrier}
    {f f' : (Γ.tensorObj (Γ.tensorObj X Y) Z).obj m ⟶ W}
    (h : ∀ {g h gh l : G} (p : g * h = gh) (p' : gh * l = m),
      Γ.inclLeft X Y Z p p' ≫ f = Γ.inclLeft X Y Z p p' ≫ f') : f = f' :=
  tensorObj_hom_ext fun {a l} p' =>
    map_tensorObj_hom_ext ((Γ.prod p').functor.functor.flip.obj (Z.obj l)) fun {g h'} p => by
      simpa [inclLeft, boxMap_id_right] using h p p'

theorem inclRight_hom_ext {X Y Z : Γ.Total} {m : G} {W : (M m).carrier}
    {f f' : (Γ.tensorObj X (Γ.tensorObj Y Z)).obj m ⟶ W}
    (h : ∀ {g h l hl : G} (q : h * l = hl) (q' : g * hl = m),
      Γ.inclRight X Y Z q q' ≫ f = Γ.inclRight X Y Z q q' ≫ f') : f = f' :=
  tensorObj_hom_ext fun {g a} q' =>
    map_tensorObj_hom_ext ((Γ.prod q').functor.functor.obj (X.obj g)) fun {h' l} q => by
      simpa [inclRight, boxMap_id_left] using h q q'

@[reassoc]
theorem inclLeft_tensorHom {X X' Y Y' Z Z' : Γ.Total} (f : X ⟶ X') (f' : Y ⟶ Y') (f'' : Z ⟶ Z')
    {g h gh l m : G} (p : g * h = gh) (p' : gh * l = m) :
    Γ.inclLeft X Y Z p p' ≫ Γ.tensorHom (Γ.tensorHom f f') f'' m =
      Γ.boxMap p' (Γ.boxMap p (f g) (f' h)) (f'' l) ≫ Γ.inclLeft X' Y' Z' p p' := by
  simp [inclLeft]

@[reassoc]
theorem inclRight_tensorHom {X X' Y Y' Z Z' : Γ.Total} (f : X ⟶ X') (f' : Y ⟶ Y') (f'' : Z ⟶ Z')
    {g h l hl m : G} (q : h * l = hl) (q' : g * hl = m) :
    Γ.inclRight X Y Z q q' ≫ Γ.tensorHom f (Γ.tensorHom f' f'') m =
      Γ.boxMap q' (f g) (Γ.boxMap q (f' h) (f'' l)) ≫ Γ.inclRight X' Y' Z' q q' := by
  simp [inclRight]

variable (Γ) in
/-- The map out of a triple tensor product bracketed on the left given on the summands. -/
def descLeft (X Y Z : Γ.Total) {m : G} {W : (M m).carrier}
    (F : ∀ {g h gh l : G} (p : g * h = gh) (p' : gh * l = m),
      Γ.box p' (Γ.box p (X.obj g) (Y.obj h)) (Z.obj l) ⟶ W) :
    (Γ.tensorObj (Γ.tensorObj X Y) Z).obj m ⟶ W :=
  letI := fun a : G => Fintype.ofFinite (Pairs a)
  Γ.desc (Γ.tensorObj X Y) Z fun p' : Pairs m => ∑ p : Pairs p'.1.1,
    Γ.boxMap p'.2 (Γ.proj X Y p) (𝟙 _) ≫ F p.2 p'.2

variable (Γ) in
/-- The map out of a triple tensor product bracketed on the right given on the summands. -/
def descRight (X Y Z : Γ.Total) {m : G} {W : (M m).carrier}
    (F : ∀ {g h l hl : G} (q : h * l = hl) (q' : g * hl = m),
      Γ.box q' (X.obj g) (Γ.box q (Y.obj h) (Z.obj l)) ⟶ W) :
    (Γ.tensorObj X (Γ.tensorObj Y Z)).obj m ⟶ W :=
  letI := fun a : G => Fintype.ofFinite (Pairs a)
  Γ.desc X (Γ.tensorObj Y Z) fun q' : Pairs m => ∑ q : Pairs q'.1.2,
    Γ.boxMap q'.2 (𝟙 _) (Γ.proj Y Z q) ≫ F q.2 q'.2

@[reassoc]
theorem inclLeft_descLeft (X Y Z : Γ.Total) {m : G} {W : (M m).carrier}
    (F : ∀ {g h gh l : G} (p : g * h = gh) (p' : gh * l = m),
      Γ.box p' (Γ.box p (X.obj g) (Y.obj h)) (Z.obj l) ⟶ W)
    {g h gh l : G} (p : g * h = gh) (p' : gh * l = m) :
    Γ.inclLeft X Y Z p p' ≫ Γ.descLeft X Y Z F = F p p' := by
  classical
  let hgh := Fintype.ofFinite (Pairs gh)
  rw [inclLeft, descLeft, Category.assoc, incl_desc, Preadditive.comp_sum,
    Finset.sum_eq_single (⟨(g, h), p⟩ : Pairs gh)]
  · simp
  · intro b _ hb
    rw [boxMap_comp_assoc, incl_proj_ne X Y p (Ne.symm hb), boxMap_zero_left, zero_comp]
  · simp

@[reassoc]
theorem inclRight_descRight (X Y Z : Γ.Total) {m : G} {W : (M m).carrier}
    (F : ∀ {g h l hl : G} (q : h * l = hl) (q' : g * hl = m),
      Γ.box q' (X.obj g) (Γ.box q (Y.obj h) (Z.obj l)) ⟶ W)
    {g h l hl : G} (q : h * l = hl) (q' : g * hl = m) :
    Γ.inclRight X Y Z q q' ≫ Γ.descRight X Y Z F = F q q' := by
  classical
  let hhl := Fintype.ofFinite (Pairs hl)
  rw [inclRight, descRight, Category.assoc, incl_desc, Preadditive.comp_sum,
    Finset.sum_eq_single (⟨(h, l), q⟩ : Pairs hl)]
  · simp
  · intro b _ hb
    rw [boxMap_comp_assoc, incl_proj_ne Y Z q (Ne.symm hb), boxMap_zero_right, zero_comp]
  · simp

variable (Γ) in
/-- The component of degree `m` of the associator. -/
def assocApp (X Y Z : Γ.Total) (m : G) :
    (Γ.tensorObj (Γ.tensorObj X Y) Z).obj m ⟶ (Γ.tensorObj X (Γ.tensorObj Y Z)).obj m :=
  Γ.descLeft X Y Z fun {g h gh l} p p' =>
    ((Γ.assoc p (rfl : h * l = h * l) p' (by rw [← mul_assoc, p, p'])).iso _ _ _).hom ≫
      Γ.inclRight X Y Z rfl (by rw [← mul_assoc, p, p'])

variable (Γ) in
/-- The component of degree `m` of the inverse of the associator. -/
def assocInvApp (X Y Z : Γ.Total) (m : G) :
    (Γ.tensorObj X (Γ.tensorObj Y Z)).obj m ⟶ (Γ.tensorObj (Γ.tensorObj X Y) Z).obj m :=
  Γ.descRight X Y Z fun {g h l hl} q q' =>
    ((Γ.assoc (rfl : g * h = g * h) q (by rw [mul_assoc, q, q']) q').iso _ _ _).inv ≫
      Γ.inclLeft X Y Z rfl (by rw [mul_assoc, q, q'])

@[reassoc]
theorem inclLeft_assocApp (X Y Z : Γ.Total) {g h l gh hl m : G} (p : g * h = gh)
    (q : h * l = hl) (p' : gh * l = m) (q' : g * hl = m) :
    Γ.inclLeft X Y Z p p' ≫ Γ.assocApp X Y Z m =
      ((Γ.assoc p q p' q').iso _ _ _).hom ≫ Γ.inclRight X Y Z q q' := by
  subst q
  exact inclLeft_descLeft X Y Z _ p p'

@[reassoc]
theorem inclRight_assocInvApp (X Y Z : Γ.Total) {g h l gh hl m : G} (p : g * h = gh)
    (q : h * l = hl) (p' : gh * l = m) (q' : g * hl = m) :
    Γ.inclRight X Y Z q q' ≫ Γ.assocInvApp X Y Z m =
      ((Γ.assoc p q p' q').iso _ _ _).inv ≫ Γ.inclLeft X Y Z p p' := by
  subst p
  exact inclRight_descRight X Y Z _ q q'

variable (Γ) in
/-- The associator. -/
def assocIso (X Y Z : Γ.Total) :
    Γ.tensorObj (Γ.tensorObj X Y) Z ≅ Γ.tensorObj X (Γ.tensorObj Y Z) where
  hom := Γ.assocApp X Y Z
  inv := Γ.assocInvApp X Y Z
  hom_inv_id := hom_ext fun m => inclLeft_hom_ext fun {g h gh l} p p' => by
    have q' : g * (h * l) = m := by rw [← mul_assoc, p, p']
    simp [inclLeft_assocApp_assoc X Y Z p rfl p' q', inclRight_assocInvApp X Y Z p rfl p' q']
  inv_hom_id := hom_ext fun m => inclRight_hom_ext fun {g h l hl} q q' => by
    have p' : g * h * l = m := by rw [mul_assoc, q, q']
    simp [inclRight_assocInvApp_assoc X Y Z rfl q p' q', inclLeft_assocApp X Y Z rfl q p' q']

@[simp]
theorem assocIso_hom_apply (X Y Z : Γ.Total) (m : G) :
    (Γ.assocIso X Y Z).hom m = Γ.assocApp X Y Z m :=
  rfl

theorem tensorHom_id (X Y : Γ.Total) : Γ.tensorHom (𝟙 X) (𝟙 Y) = 𝟙 _ :=
  hom_ext fun m => tensorObj_hom_ext fun p => by simp

theorem tensorHom_comp {X X' X'' Y Y' Y'' : Γ.Total} (f : X ⟶ X') (f₁ : X' ⟶ X'') (f' : Y ⟶ Y')
    (f'₁ : Y' ⟶ Y'') :
    Γ.tensorHom (f ≫ f₁) (f' ≫ f'₁) = Γ.tensorHom f f' ≫ Γ.tensorHom f₁ f'₁ :=
  hom_ext fun m => tensorObj_hom_ext fun p => by simp

variable (Γ) in
/-- The tensor product as a functor of two variables. -/
@[simps]
def tensor : Γ.Total ⥤ Γ.Total ⥤ Γ.Total where
  obj X :=
    { obj := Γ.tensorObj X
      map f := Γ.tensorHom (𝟙 X) f
      map_id Y := tensorHom_id X Y
      map_comp f f' := by rw [← tensorHom_comp, Category.id_comp] }
  map f :=
    { app Y := Γ.tensorHom f (𝟙 Y)
      naturality {Y Y'} f' := by
        simp [← tensorHom_comp] }
  map_id X := by ext Y : 2; exact tensorHom_id X Y
  map_comp f f' := by ext Y : 2; simp [← tensorHom_comp]

theorem assocIso_naturality {X X' Y Y' Z Z' : Γ.Total} (f : X ⟶ X') (f' : Y ⟶ Y')
    (f'' : Z ⟶ Z') :
    Γ.tensorHom (Γ.tensorHom f f') f'' ≫ (Γ.assocIso X' Y' Z').hom =
      (Γ.assocIso X Y Z).hom ≫ Γ.tensorHom f (Γ.tensorHom f' f'') :=
  hom_ext fun m => inclLeft_hom_ext fun {g h gh l} p p' => by
    have q' : g * (h * l) = m := by rw [← mul_assoc, p, p']
    simp [inclLeft_tensorHom_assoc, inclLeft_assocApp_assoc X Y Z p rfl p' q',
      inclLeft_assocApp X' Y' Z' p rfl p' q', inclRight_tensorHom, boxMap_assoc_assoc _ _ _ q']

theorem assocIso_pentagon (U X Y Z : Γ.Total) :
    Γ.tensorHom (Γ.assocIso U X Y).hom (𝟙 Z) ≫ (Γ.assocIso U (Γ.tensorObj X Y) Z).hom ≫
        Γ.tensorHom (𝟙 U) (Γ.assocIso X Y Z).hom =
      (Γ.assocIso (Γ.tensorObj U X) Y Z).hom ≫ (Γ.assocIso U X (Γ.tensorObj Y Z)).hom := by
  refine hom_ext fun m => inclLeft_hom_ext fun {gh l ghl n} p₄ p₈ => ?_
  refine map_tensorObj_hom_ext ((Γ.prod p₄).functor.functor.flip.obj (Y.obj l) ⋙
    (Γ.prod p₈).functor.functor.flip.obj (Z.obj n)) fun {g h} p₁ => ?_
  obtain ⟨hl, p₂⟩ : ∃ a, h * l = a := ⟨_, rfl⟩
  obtain ⟨ln, p₃⟩ : ∃ a, l * n = a := ⟨_, rfl⟩
  obtain ⟨hln, p₆⟩ : ∃ a, hl * n = a := ⟨_, rfl⟩
  have p₇ : h * ln = hln := by rw [← p₃, ← mul_assoc, p₂, p₆]
  have p₅ : g * hl = ghl := by rw [← p₂, ← mul_assoc, p₁, p₄]
  have p₉ : gh * ln = m := by rw [← p₃, ← mul_assoc, p₄, p₈]
  have p₁₀ : g * hln = m := by rw [← p₇, ← mul_assoc, p₁, p₉]
  have hpent := Γ.pentagon p₁ p₂ p₃ p₄ p₅ p₆ p₇ p₈ p₉ p₁₀
    (U.obj g) (X.obj h) (Y.obj l) (Z.obj n)
  rw [← boxMap_id_right, ← boxMap_id_left] at hpent
  simp only [Functor.comp_map, Functor.flip_obj_map, ← boxMap_id_right, comp_apply,
    assocIso_hom_apply]
  calc Γ.boxMap p₈ (Γ.boxMap p₄ (Γ.incl U X p₁) (𝟙 _)) (𝟙 _) ≫
        Γ.inclLeft (Γ.tensorObj U X) Y Z p₄ p₈ ≫ Γ.tensorHom (Γ.assocIso U X Y).hom (𝟙 Z) m ≫
          Γ.assocApp U (Γ.tensorObj X Y) Z m ≫ Γ.tensorHom (𝟙 U) (Γ.assocIso X Y Z).hom m
      = Γ.boxMap p₈ ((Γ.assoc p₁ p₂ p₄ p₅).iso _ _ _).hom (𝟙 _) ≫
          Γ.boxMap p₈ (Γ.boxMap p₅ (𝟙 _) (Γ.incl X Y p₂)) (𝟙 _) ≫
            Γ.inclLeft U (Γ.tensorObj X Y) Z p₅ p₈ ≫ Γ.assocApp U (Γ.tensorObj X Y) Z m ≫
              Γ.tensorHom (𝟙 U) (Γ.assocIso X Y Z).hom m := by
        simp only [inclLeft, Category.assoc, incl_tensorHom_assoc, boxMap_comp_assoc,
          assocIso_hom_apply, id_apply, Category.comp_id]
        have h := inclLeft_assocApp U X Y p₁ p₂ p₄ p₅
        simp only [inclLeft, inclRight, Category.assoc] at h
        rw [h]
    _ = Γ.boxMap p₈ ((Γ.assoc p₁ p₂ p₄ p₅).iso _ _ _).hom (𝟙 _) ≫
          ((Γ.assoc p₅ p₆ p₈ p₁₀).iso _ _ _).hom ≫
            Γ.boxMap p₁₀ (𝟙 _) ((Γ.assoc p₂ p₃ p₆ p₇).iso _ _ _).hom ≫
              Γ.boxMap p₁₀ (𝟙 _) (Γ.inclRight X Y Z p₃ p₇) ≫
                Γ.incl U (Γ.tensorObj X (Γ.tensorObj Y Z)) p₁₀ := by
        rw [inclLeft_assocApp_assoc U (Γ.tensorObj X Y) Z p₅ p₆ p₈ p₁₀,
          boxMap_assoc_assoc p₅ p₆ p₈ p₁₀]
        simp only [inclRight, Category.assoc, incl_tensorHom, boxMap_comp_assoc,
          assocIso_hom_apply, id_apply, Category.comp_id]
        congr 3
        have h := inclLeft_assocApp X Y Z p₂ p₃ p₆ p₇
        simp only [inclLeft, inclRight, Category.assoc] at h
        simp only [h]
    _ = ((Γ.assoc p₄ p₃ p₈ p₉).iso _ _ _).hom ≫ ((Γ.assoc p₁ p₇ p₉ p₁₀).iso _ _ _).hom ≫
          Γ.boxMap p₁₀ (𝟙 _) (Γ.inclRight X Y Z p₃ p₇) ≫
            Γ.incl U (Γ.tensorObj X (Γ.tensorObj Y Z)) p₁₀ := by
        rw [reassoc_of% hpent]
    _ = _ := by
        rw [inclLeft_assocApp_assoc (Γ.tensorObj U X) Y Z p₄ p₃ p₈ p₉,
          boxMap_assoc_assoc p₄ p₃ p₈ p₉]
        have hx : Γ.boxMap p₉ (Γ.incl U X p₁) (Γ.boxMap p₃ (𝟙 _) (𝟙 _)) ≫
              Γ.inclRight (Γ.tensorObj U X) Y Z p₃ p₉ =
            Γ.boxMap p₉ (𝟙 _) (Γ.incl Y Z p₃) ≫ Γ.inclLeft U X (Γ.tensorObj Y Z) p₁ p₉ := by
          simp [inclLeft, inclRight]
        rw [reassoc_of% hx, inclLeft_assocApp U X (Γ.tensorObj Y Z) p₁ p₇ p₉ p₁₀,
          ← boxMap_id, boxMap_assoc_assoc p₁ p₇ p₉ p₁₀]
        simp [inclRight]

end GluingData

end TensorCat

end
