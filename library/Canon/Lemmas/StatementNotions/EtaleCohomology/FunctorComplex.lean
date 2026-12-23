/-
Complexes of functors to abelian groups and their mapping cones.
-/
import Mathlib.Algebra.Category.Grp.Preadditive
import Mathlib.CategoryTheory.MorphismProperty.Basic
import Mathlib.CategoryTheory.Preadditive.FunctorCategory

/-!
# Complexes of functors

Complexes of functors from a category to abelian groups, with degrees in the integers. A natural map
`S E → T E` gives the complex of the mapping cones of `G(S E) → G(T E)`.

## Main definitions

* `EtaleCohomology.FunctorComplex.IsExactAt`: exactness at an object.
* `EtaleCohomology.FunctorComplex.IsEquivAt`: exactness of the mapping cone of a morphism.
* `EtaleCohomology.FunctorComplex.cone`: the mapping cones of `G(S E) → G(T E)`.
-/

open CategoryTheory

universe w v₁ u₁ v₂ u₂

namespace StatementNotions.EtaleCohomology

variable {C : Type u₁} [Category.{v₁} C]

/-- The product of two functors with values in abelian groups. -/
def prodFunctor (F F' : C ⥤ AddCommGrpCat.{w}) : C ⥤ AddCommGrpCat.{w} where
  obj E := .of (F.obj E × F'.obj E)
  map f := AddCommGrpCat.ofHom ((F.map f).hom.prodMap (F'.map f).hom)
  map_id E := by ext <;> simp
  map_comp f g := by ext <;> simp

variable (C) in
/-- A complex of functors from `C` to abelian groups. -/
structure FunctorComplex where
  /-- The functor in degree `n`. -/
  X (n : ℤ) : C ⥤ AddCommGrpCat.{w}
  /-- The differential. -/
  differential (n : ℤ) : X n ⟶ X (n + 1)
  differential_comp (n : ℤ) : differential n ≫ differential (n + 1) = 0

namespace FunctorComplex

variable (G : FunctorComplex.{w} C) (n : ℤ)

/-- The value of a complex of functors at an object. -/
abbrev obj (E : C) : Type w := (G.X n).obj E

/-- The differential at an object. -/
def d (E : C) : G.obj n E →+ G.obj (n + 1) E := ((G.differential n).app E).hom

/-- The map of a morphism. -/
def map {E E' : C} (f : E ⟶ E') : G.obj n E →+ G.obj n E' := ((G.X n).map f).hom

section

variable {E E' E'' : C}

lemma map_id (x : G.obj n E) : G.map n (𝟙 E) x = x := by
  simp [map]

lemma map_comp (f : E ⟶ E') (g : E' ⟶ E'') (x : G.obj n E) :
    G.map n (f ≫ g) x = G.map n g (G.map n f x) := by
  simp [map]

lemma d_map (f : E ⟶ E') (x : G.obj n E) : G.d n E' (G.map n f x) = G.map (n + 1) f (G.d n E x) :=
  ConcreteCategory.congr_hom ((G.differential n).naturality f) x

lemma d_d (x : G.obj n E) : G.d (n + 1) E (G.d n E x) = 0 := by
  simpa [d] using ConcreteCategory.congr_hom (congr_arg (fun f ↦ f.app E) (G.differential_comp n)) x

variable (E) in
/-- Exactness in degree `n + 1`. -/
def IsExactAt : Prop := ∀ x : G.obj (n + 1) E, G.d (n + 1) E x = 0 → ∃ y, G.d n E y = x

/-- Exactness of the mapping cone of the map of a morphism, in degree `n + 1`. -/
def IsEquivAt (f : E ⟶ E') : Prop :=
  ∀ (x : G.obj (n + 1 + 1) E) (y : G.obj (n + 1) E'), G.d _ E x = 0 → G.map _ f x = G.d _ E' y →
    ∃ w v, G.d _ E w = x ∧ G.map _ f w - G.d _ E' v = y

variable {G n}

lemma IsExactAt.of_iso (h : G.IsExactAt n E) (e : E ≅ E') : G.IsExactAt n E' := fun x hx ↦ by
  obtain ⟨y, hy⟩ := h (G.map _ e.inv x) (by rw [d_map, hx, map_zero])
  exact ⟨G.map _ e.hom y, by rw [d_map, hy, ← map_comp, e.inv_hom_id, map_id]⟩

/-- Equivalences do not change under isomorphisms of morphisms. -/
lemma IsEquivAt.of_iso {F F' : C} {f : E ⟶ E'} {g : F ⟶ F'} (h : G.IsEquivAt n f) (e : E ≅ F)
    (e' : E' ≅ F') (he : e.hom ≫ g = f ≫ e'.hom) : G.IsEquivAt n g := fun x y hx hy ↦ by
  have he' : e.inv ≫ f = g ≫ e'.inv := by
    rw [Iso.inv_comp_eq, ← Category.assoc, he, Category.assoc, e'.hom_inv_id, Category.comp_id]
  obtain ⟨w, v, hw, hv⟩ := h (G.map _ e.inv x) (G.map _ e'.inv y) (by rw [d_map, hx, map_zero])
    (by rw [← map_comp, he', map_comp, hy, d_map])
  refine ⟨G.map _ e.hom w, G.map _ e'.hom v,
    by rw [d_map, hw, ← map_comp, e.inv_hom_id, map_id], ?_⟩
  rw [← map_comp, he, map_comp, d_map, ← map_sub, hv, ← map_comp, e'.inv_hom_id, map_id]

/-- The mapping cone is exact where both complexes are. -/
lemma IsExactAt.isEquivAt (h : G.IsExactAt (n + 1) E) (h' : G.IsExactAt n E') (f : E ⟶ E') :
    G.IsEquivAt n f := fun x y hx hy ↦ by
  obtain ⟨w, rfl⟩ := h x hx
  obtain ⟨v, hv⟩ := h' (G.map _ f w - y) (by rw [map_sub, d_map, hy, sub_self])
  exact ⟨w, v, rfl, by rw [hv, sub_sub_cancel]⟩

/-- Exactness passes from the target to the source of an equivalence. -/
lemma IsEquivAt.isExactAt {f : E ⟶ E'} (h : G.IsEquivAt n f) (h' : G.IsExactAt (n + 1) E') :
    G.IsExactAt (n + 1) E := fun x hx ↦ by
  obtain ⟨y, hy⟩ := h' (G.map _ f x) (by rw [d_map, hx, map_zero])
  obtain ⟨w, -, hw, -⟩ := h x y hx hy.symm
  exact ⟨w, hw⟩

end

section Cone

variable {D : Type u₂} [Category.{v₂} D] {S T : D ⥤ C} (α : S ⟶ T)

/-- The differential of the complex of mapping cones. -/
def coneD (E : D) : G.obj (n + 1) (S.obj E) × G.obj n (T.obj E) →+
    G.obj (n + 1 + 1) (S.obj E) × G.obj (n + 1) (T.obj E) :=
  ((G.d (n + 1) _).comp (AddMonoidHom.fst _ _)).prod
    ((G.map (n + 1) (α.app E)).comp (AddMonoidHom.fst _ _) -
      (G.d n (T.obj E)).comp (AddMonoidHom.snd _ _))

lemma coneD_coneD (E : D) (x : G.obj (n + 1) (S.obj E) × G.obj n (T.obj E)) :
    G.coneD (n + 1) α E (G.coneD n α E x) = 0 := by
  refine Prod.ext (G.d_d (n + 1) x.1) ?_
  change G.map _ _ (G.d _ _ x.1) - G.d _ _ (G.map _ _ x.1 - G.d _ _ x.2) = 0
  rw [map_sub, d_d, sub_zero, d_map, sub_self]

lemma coneD_map {E E' : D} (f : E ⟶ E') (x : G.obj (n + 1) (S.obj E) × G.obj n (T.obj E)) :
    G.coneD n α E' (G.map (n + 1) (S.map f) x.1, G.map n (T.map f) x.2) =
      (G.map _ (S.map f) (G.coneD n α E x).1, G.map _ (T.map f) (G.coneD n α E x).2) := by
  refine Prod.ext (G.d_map (n + 1) _ x.1) ?_
  change G.map _ _ (G.map _ _ x.1) - G.d _ _ (G.map _ _ x.2) =
    G.map _ _ (G.map _ _ x.1 - G.d _ _ x.2)
  rw [map_sub, d_map, ← map_comp, ← map_comp, α.naturality]

/-- The mapping cones of `G(S E) → G(T E)`: in degree `n` the product of the values of `G` in the
degrees `n + 1` and `n`. -/
def cone : FunctorComplex.{w} D where
  X n := prodFunctor (S ⋙ G.X (n + 1)) (T ⋙ G.X n)
  differential n :=
    { app E := AddCommGrpCat.ofHom (G.coneD n α E)
      naturality _ _ f := AddCommGrpCat.hom_ext <| AddMonoidHom.ext fun x ↦ G.coneD_map n α f x }
  differential_comp n := NatTrans.ext <| funext fun E ↦ AddCommGrpCat.hom_ext <|
    AddMonoidHom.ext fun x ↦ G.coneD_coneD n α E x

variable {G n} {E : D}

/-- The complex of mapping cones is exact where the map is an equivalence. -/
lemma isExactAt_cone_iff : (G.cone α).IsExactAt n E ↔ G.IsEquivAt n (α.app E) := by
  refine ⟨fun h x y hx hy ↦ ?_, fun h x hx ↦ ?_⟩
  · obtain ⟨⟨w, v⟩, h⟩ := h (x, y) (Prod.ext hx (sub_eq_zero.2 hy))
    exact ⟨w, v, congr_arg Prod.fst h, congr_arg Prod.snd h⟩
  · obtain ⟨w, v, h1, h2⟩ := h x.1 x.2 (congr_arg Prod.fst hx)
      (sub_eq_zero.1 (congr_arg Prod.snd hx))
    exact ⟨(w, v), Prod.ext h1 h2⟩

/-- If `S E → T E` has a retraction, the mapping cone at `E` is exact where the complex at `T E`
is. -/
lemma isExactAt_cone_of_retraction (σ : T.obj E ⟶ S.obj E) (hσ : α.app E ≫ σ = 𝟙 _)
    (h : G.IsExactAt n (T.obj E)) : (G.cone α).IsExactAt n E := by
  refine (isExactAt_cone_iff α).2 fun x y _ hy ↦ ?_
  have hx : G.d _ _ (G.map _ σ y) = x := by
    rw [d_map, ← hy, ← map_comp, hσ, map_id]
  obtain ⟨v, hv⟩ := h (G.map _ (α.app E) (G.map _ σ y) - y) (by
    rw [map_sub, d_map, hx, hy, sub_self])
  exact ⟨_, v, hx, by rw [hv, sub_sub_cancel]⟩

end Cone

variable {T : C ⥤ C} (η : 𝟭 C ⟶ T)

/-- The map `E → T E`. -/
def toObj (E : C) : E ⟶ T.obj E := η.app E

lemma toObj_naturality {E E' : C} (f : E ⟶ E') : f ≫ toObj η E' = toObj η E ≫ T.map f :=
  η.naturality f

end FunctorComplex

end StatementNotions.EtaleCohomology
