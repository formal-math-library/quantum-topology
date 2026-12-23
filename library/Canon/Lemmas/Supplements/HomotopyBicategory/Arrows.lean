import Canon.CobordismLurie.HomotopyBicategory
import Canon.Lemmas.CobordismLurie.FirstHoCat.HoCat
import Canon.Lemmas.CobordismLurie.HomotopyBicategory.SimplexFaces

/-!
# Functors to the categories of 1-morphisms of a homotopy 2-category

The category of 1-morphisms between two objects of the homotopy 2-category of a 2-fold Segal space
is the category of objects and classes of arrows of the mapping object.  Functors to three of these
categories whose values have composition witnesses, naturally in the homotopy categories, carry
their composition to the horizontal composition of the homotopy 2-category.

## Main definitions and results

* `Supplements.toHom`: from the arrows of the mapping object to the 1-morphisms.
* `Supplements.nonempty_iso_of_witnesses`: the theorem.
-/

universe w v u v₁ v₂ v₃ v₄ v₅ v₆ v₇ u₁ u₂ u₃ u₄ u₅ u₆ u₇

open CategoryTheory CategoryTheory.Prod HigherCat HigherCat.NUpleSimplicialSpace CobordismLurie
  LabelledSimplex

noncomputable section

namespace Supplements

/-- Functors to the categories at the edges of a 2-simplex that have, naturally, common simplices
carry their composition to that of the diagram. -/
theorem nonempty_iso_compFunctor {O : Type w} {D : (LabelledSimplex O)ᵒᵖ ⥤ Cat.{v, u}}
    (hD : IsSegalDiagram D) {x y z : O} {A : Type u₁} [Category.{v₁} A] {B : Type u₂}
    [Category.{v₂} B] {C : Type u₃} [Category.{v₃} C] (F : A ⥤ level D (pair x y))
    (G : B ⥤ level D (pair y z)) (H : C ⥤ level D (pair x z)) (comp : A × B ⥤ C)
    (t : A × B → level D (triple x y z)) (a : ∀ p, (pr D (edge₀₁ x y z)).obj (t p) ≅ F.obj p.1)
    (b : ∀ p, (pr D (edge₁₂ x y z)).obj (t p) ≅ G.obj p.2)
    (c : ∀ p, (pr D (edge₀₂ x y z)).obj (t p) ≅ H.obj (comp.obj p))
    (h : ∀ {p q : A × B} (f : p ⟶ q), ∃ u : t p ⟶ t q,
      (pr D (edge₀₁ x y z)).map u ≫ (a q).hom = (a p).hom ≫ F.map f.1 ∧
      (pr D (edge₁₂ x y z)).map u ≫ (b q).hom = (b p).hom ≫ G.map f.2 ∧
      (pr D (edge₀₂ x y z)).map u ≫ (c q).hom = (c p).hom ≫ H.map (comp.map f)) :
    Nonempty (F.prod G ⋙ hD.compFunctor x y z ≅ comp ⋙ H) := by
  refine ⟨NatIso.ofComponents (fun p => (hD.compFunctor x y z).mapIso
    (Iso.prod (a p) (b p)).symm ≪≫ (hD.pairIso x y z).app (t p) ≪≫ c p) fun {p q} f => ?_⟩
  obtain ⟨u, h₁, h₂, h₃⟩ := h f
  have h₄ : (F.prod G).map f ≫ (Iso.prod (a q) (b q)).inv =
      (Iso.prod (a p) (b p)).inv ≫ (IsSegalDiagram.pairFunctor D x y z).map u := by
    rw [Iso.eq_inv_comp, ← Category.assoc, Iso.comp_inv_eq]
    exact (Prod.ext h₁ h₂).symm
  have h₅ := (hD.pairIso x y z).hom.naturality u
  simp only [Functor.comp_map] at h₅
  simp only [Iso.trans_hom, Functor.mapIso_hom, Functor.comp_map, Iso.app_hom, Category.assoc,
    Iso.symm_hom, ← h₃]
  rw [← reassoc_of% h₅, ← Functor.map_comp_assoc, ← Functor.map_comp_assoc, h₄]

/-- A square of functors carries a commutative square of morphisms to one. -/
theorem map_comp_mapIso {S : Type*} [Category* S] {S' : Type*} [Category* S'] {R : Type*}
    [Category* R] {R' : Type*} [Category* R'] {J : S ⥤ S'} {p : S' ⥤ R'} {q : S ⥤ R} {J' : R ⥤ R'}
    (s : J ⋙ p ≅ q ⋙ J') {i j : S} (v : i ⟶ j) {m n : R} {a : q.obj i ≅ m} {b : q.obj j ≅ n}
    {r : m ⟶ n} (e : q.map v ≫ b.hom = a.hom ≫ r) :
    p.map (J.map v) ≫ (s.app j ≪≫ J'.mapIso b).hom = (s.app i ≪≫ J'.mapIso a).hom ≫ J'.map r := by
  have h₁ := s.hom.naturality v
  have h₂ := congrArg J'.map e
  simp only [Functor.comp_map, Functor.map_comp] at h₁ h₂
  simp [reassoc_of% h₁, h₂]

/-- The same for functors to categories that are compared with those of the diagram. -/
theorem nonempty_iso_compFunctor_of_squares {O : Type w} {D : (LabelledSimplex O)ᵒᵖ ⥤ Cat.{v, u}}
    (hD : IsSegalDiagram D) {x y z : O} {W : Type u₄} [Category.{v₄} W]
    {J : W ⥤ level D (triple x y z)} {R₁ : Type u₅} [Category.{v₅} R₁]
    {J₁ : R₁ ⥤ level D (pair x y)} {R₂ : Type u₆} [Category.{v₆} R₂] {J₂ : R₂ ⥤ level D (pair y z)} {R₀ : Type u₇}
    [Category.{v₇} R₀] {J₀ : R₀ ⥤ level D (pair x z)} {p₁ : W ⥤ R₁} {p₂ : W ⥤ R₂} {p₀ : W ⥤ R₀}
    (s₁ : J ⋙ pr D (edge₀₁ x y z) ≅ p₁ ⋙ J₁) (s₂ : J ⋙ pr D (edge₁₂ x y z) ≅ p₂ ⋙ J₂)
    (s₀ : J ⋙ pr D (edge₀₂ x y z) ≅ p₀ ⋙ J₀) {A : Type u₁} [Category.{v₁} A] {B : Type u₂}
    [Category.{v₂} B] {C : Type u₃} [Category.{v₃} C] (F : A ⥤ R₁) (G : B ⥤ R₂) (H : C ⥤ R₀)
    (comp : A × B ⥤ C) (t : A × B → W) (a : ∀ p, p₁.obj (t p) ≅ F.obj p.1)
    (b : ∀ p, p₂.obj (t p) ≅ G.obj p.2) (c : ∀ p, p₀.obj (t p) ≅ H.obj (comp.obj p))
    (h : ∀ {p q : A × B} (f : p ⟶ q), ∃ u : t p ⟶ t q,
      p₁.map u ≫ (a q).hom = (a p).hom ≫ F.map f.1 ∧
      p₂.map u ≫ (b q).hom = (b p).hom ≫ G.map f.2 ∧
      p₀.map u ≫ (c q).hom = (c p).hom ≫ H.map (comp.map f)) :
    Nonempty ((F ⋙ J₁).prod (G ⋙ J₂) ⋙ hD.compFunctor x y z ≅ comp ⋙ H ⋙ J₀) :=
  nonempty_iso_compFunctor hD (F ⋙ J₁) (G ⋙ J₂) (H ⋙ J₀) comp (fun p => J.obj (t p))
    (fun p => s₁.app (t p) ≪≫ J₁.mapIso (a p)) (fun p => s₂.app (t p) ≪≫ J₂.mapIso (b p))
    (fun p => s₀.app (t p) ≪≫ J₀.mapIso (c p)) fun f => by
      obtain ⟨u, h₁, h₂, h₃⟩ := h f
      exact ⟨J.map u, map_comp_mapIso s₁ u h₁, map_comp_mapIso s₂ u h₂, map_comp_mapIso s₀ u h₃⟩

section Cast

variable {n : ℕ} {Y Y' Z Z' : NUpleSimplicialSpace.{u} (n + 1)} {h : IsSegalSpace Y.zeroSlice}
  {h' : IsSegalSpace Y'.zeroSlice} {k : IsSegalSpace Z.zeroSlice} {k' : IsSegalSpace Z'.zeroSlice}

/-- Equal spaces have the same category of objects and classes of arrows. -/
def castFunctor (e : Y = Y') : FirstHoCat Y' h' ⥤ FirstHoCat Y h := by
  subst e
  exact 𝟭 _

/-- It is an equivalence. -/
theorem isEquivalence_castFunctor (e : Y = Y') :
    (castFunctor (h := h) (h' := h') e).IsEquivalence := by
  subst e
  exact inferInstanceAs (𝟭 _).IsEquivalence

/-- It commutes with maps. -/
theorem castFunctor_comp_map (e : Y = Y') (e' : Z = Z') {φ : Y ⟶ Z} {φ' : Y' ⟶ Z'}
    (hφ : HEq φ φ') : castFunctor (h := h) (h' := h') e ⋙ FirstHoCat.map (h' := k) φ =
      FirstHoCat.map φ' ⋙ castFunctor (h := k) (h' := k') e' := by
  subst e e'
  cases hφ
  rfl

/-- The comparison with the homotopy category is compatible with maps. -/
theorem toHoCat_map_map (φ : Y ⟶ Z) {a b : FirstHoCat Y h} (v : a ⟶ b) :
    FirstHoCat.toHoCat.map ((FirstHoCat.map (h' := k) φ).map v) =
      (hoCat.map φ).map (FirstHoCat.toHoCat.map v) := by
  obtain ⟨c, rfl⟩ := SSet.π₀.mk_surjective v
  exact (congrArg (FirstHoCat.classMap (Y := Z) (h := k)) (SSet.mapπ₀_mk _ _)).trans
    (hoCat.map_map_homMk φ (x := a.obj) (y := b.obj) c).symm

end Cast

/-- Isomorphisms in the homotopy category are those of classes of arrows, with the squares in which
they stand. -/
theorem exists_iso_of_toHoCat {Y Y' : NUpleSimplicialSpace.{u} 1} {h : IsSegalSpace Y.zeroSlice}
    {h' : IsSegalSpace Y'.zeroSlice} (φ : Y ⟶ Y') {ι : Type*} (t : ι → Y.Obj)
    (x : ι → FirstHoCat Y' h')
    (a : ∀ i, (hoCat.map φ).obj (hoCat.mk (t i)) ≅ FirstHoCat.toHoCat.obj (x i)) :
    ∃ a' : ∀ i, (FirstHoCat.map φ).obj (⟨t i⟩ : FirstHoCat Y h) ≅ x i,
      ∀ {i j : ι} (v : (⟨t i⟩ : FirstHoCat Y h) ⟶ ⟨t j⟩) (s : x i ⟶ x j),
        (hoCat.map φ).map (FirstHoCat.toHoCat.map v) ≫ (a j).hom =
            (a i).hom ≫ FirstHoCat.toHoCat.map s →
          (FirstHoCat.map φ).map v ≫ (a' j).hom = (a' i).hom ≫ s := by
  have := FirstHoCat.isEquivalence_toHoCat (h := h')
  let T := FirstHoCat.toHoCat (Y := Y') (h := h')
  let a' (i : ι) : T.obj ((FirstHoCat.map φ).obj (⟨t i⟩ : FirstHoCat Y h)) ≅ T.obj (x i) := a i
  refine ⟨fun i => T.preimageIso (a' i), fun {i j} v s e => T.map_injective ?_⟩
  rw [T.map_comp, T.map_comp, T.preimageIso_hom, T.preimageIso_hom, T.map_preimage, T.map_preimage]
  exact (congrArg (· ≫ (a' j).hom) (toHoCat_map_map φ v)).trans e

variable {X : NUpleSimplicialSpace.{u} 2} (hX : IsNFoldSegal X) (x y z : X.Obj)

include hX in
/-- The mapping objects of a 2-fold Segal space are Segal spaces. -/
theorem isSegalSpace_homSpace : IsSegalSpace (X.homSpace x y).zeroSlice :=
  isSegalSpace_simplexSpace hX ![x, y]

include hX in
/-- The composition witnesses of a 2-fold Segal space are a Segal space. -/
theorem isSegalSpace_compSpace : IsSegalSpace (X.compSpace x y z).zeroSlice :=
  isSegalSpace_simplexSpace hX ![x, y, z]

/-- The 1-simplices over two objects are the arrows. -/
theorem simplexSpace_two : simplexSpace X ![x, y] = X.homSpace x y :=
  rfl

/-- The 2-simplices over three objects are the composition witnesses. -/
theorem simplexSpace_three : simplexSpace X ![x, y, z] = X.compSpace x y z :=
  rfl

/-- The category of arrows between two objects, with the classes of 2-morphisms. -/
abbrev HomCat : Type u :=
  FirstHoCat (X.homSpace x y) (isSegalSpace_homSpace hX x y)

/-- The category of composition witnesses over three objects. -/
abbrev WitnessCat : Type u :=
  FirstHoCat (X.compSpace x y z) (isSegalSpace_compSpace hX x y z)

/-- Arrows are the 1-morphisms of the homotopy 2-category. -/
def toHom : HomCat hX x y ⥤ level (simplexDiagram hX).toFunctor (pair x y) :=
  castFunctor (h := isSegalSpace_simplexSpace hX _) (simplexSpace_two x y)

instance isEquivalence_toHom : (toHom hX x y).IsEquivalence :=
  isEquivalence_castFunctor (simplexSpace_two x y)

/-- Composition witnesses are the triangles of the homotopy 2-category. -/
def toTriangle : WitnessCat hX x y z ⥤ level (simplexDiagram hX).toFunctor (triple x y z) :=
  castFunctor (h := isSegalSpace_simplexSpace hX _) (simplexSpace_three x y z)

/-- The first edge of the triangle is the first arrow of the witness. -/
theorem toTriangle_comp_edge₀₁ :
    toTriangle hX x y z ⋙ pr (simplexDiagram hX).toFunctor (edge₀₁ x y z) =
      FirstHoCat.map (X.compFirst x y z) ⋙ toHom hX x y :=
  castFunctor_comp_map (simplexSpace_three x y z) (simplexSpace_two x y)
    (heq_of_eq (simplexMap_edge₀₁ X x y z))

/-- The second edge of the triangle is the second arrow of the witness. -/
theorem toTriangle_comp_edge₁₂ :
    toTriangle hX x y z ⋙ pr (simplexDiagram hX).toFunctor (edge₁₂ x y z) =
      FirstHoCat.map (X.compSecond x y z) ⋙ toHom hX y z :=
  castFunctor_comp_map (simplexSpace_three x y z) (simplexSpace_two y z)
    (heq_of_eq (simplexMap_edge₁₂ X x y z))

/-- The long edge of the triangle is the composite arrow of the witness. -/
theorem toTriangle_comp_edge₀₂ :
    toTriangle hX x y z ⋙ pr (simplexDiagram hX).toFunctor (edge₀₂ x y z) =
      FirstHoCat.map (X.compComposite x y z) ⋙ toHom hX x z :=
  castFunctor_comp_map (simplexSpace_three x y z) (simplexSpace_two x z)
    (heq_of_eq (simplexMap_edge₀₂ X x y z))

/-- Functors to the 1-morphisms of the homotopy 2-category that have, naturally, composition
witnesses carry their composition to the horizontal composition. -/
theorem nonempty_iso_of_witnesses {A : Type u₁} [Category.{v₁} A] {B : Type u₂} [Category.{v₂} B]
    {C : Type u₃} [Category.{v₃} C] (F : A ⥤ HomCat hX x y) (G : B ⥤ HomCat hX y z)
    (H : C ⥤ HomCat hX x z) (comp : A × B ⥤ C) (t : A × B → (X.compSpace x y z).Obj)
    (a : ∀ p, (hoCat.map (X.compFirst x y z)).obj (hoCat.mk (t p)) ≅
      FirstHoCat.toHoCat.obj (F.obj p.1))
    (b : ∀ p, (hoCat.map (X.compSecond x y z)).obj (hoCat.mk (t p)) ≅
      FirstHoCat.toHoCat.obj (G.obj p.2))
    (c : ∀ p, (hoCat.map (X.compComposite x y z)).obj (hoCat.mk (t p)) ≅
      FirstHoCat.toHoCat.obj (H.obj (comp.obj p)))
    (h : ∀ {p q : A × B} (f : p ⟶ q), ∃ u : hoCat.mk (t p) ⟶ hoCat.mk (t q),
      (hoCat.map (X.compFirst x y z)).map u ≫ (a q).hom =
        (a p).hom ≫ FirstHoCat.toHoCat.map (F.map f.1) ∧
      (hoCat.map (X.compSecond x y z)).map u ≫ (b q).hom =
        (b p).hom ≫ FirstHoCat.toHoCat.map (G.map f.2) ∧
      (hoCat.map (X.compComposite x y z)).map u ≫ (c q).hom =
        (c p).hom ≫ FirstHoCat.toHoCat.map (H.map (comp.map f))) :
    Nonempty ((F ⋙ toHom hX x y).prod (G ⋙ toHom hX y z) ⋙
        (isSegalDiagram_simplexDiagram hX).compFunctor x y z ≅ comp ⋙ H ⋙ toHom hX x z) := by
  have hT := isSegalSpace_compSpace hX x y z
  obtain ⟨a', ha⟩ := exists_iso_of_toHoCat (h := hT) _ t (fun p => F.obj p.1) a
  obtain ⟨b', hb⟩ := exists_iso_of_toHoCat (h := hT) _ t (fun p => G.obj p.2) b
  obtain ⟨c', hc⟩ := exists_iso_of_toHoCat (h := hT) _ t (fun p => H.obj (comp.obj p)) c
  refine nonempty_iso_compFunctor_of_squares (isSegalDiagram_simplexDiagram hX)
    (eqToIso (toTriangle_comp_edge₀₁ hX x y z)) (eqToIso (toTriangle_comp_edge₁₂ hX x y z))
    (eqToIso (toTriangle_comp_edge₀₂ hX x y z)) F G H comp (fun p => ⟨t p⟩) a' b' c'
    fun {p q} f => ?_
  obtain ⟨u, h₁, h₂, h₃⟩ := h f
  obtain ⟨v, rfl⟩ := FirstHoCat.full_toHoCat.map_surjective (X := (⟨t p⟩ : FirstHoCat _ hT))
    (Y := ⟨t q⟩) u
  exact ⟨v, ha v _ h₁, hb v _ h₂, hc v _ h₃⟩

end Supplements

end
