/-
Comparisons of products and of units from strings.
-/
import Canon.Lemmas.Bicategory.DescendTransformation
import Canon.Lemmas.StatementNotions.HomomorphismStrings.Homomorphism
import Canon.Lemmas.StatementNotions.Trifunctor.Image

/-!
# Comparisons of products and of units from strings

Let `F` be a pseudofunctor between monoidal bicategories. Let the products of the objects of strings
be compared with objects `G₃ τ`, and the products of their images with the images of these. If every
pair of objects is that of a string, up to equivalence, then `F` preserves products.

* `StatementNotions.HomomorphismStrings.exists_comparison`,
  `StatementNotions.HomomorphismStrings.exists_unitComparison`: the comparisons of products and of
  units, with the cells that relate them to those of the strings.
* `StatementNotions.HomomorphismStrings.exists_comparisonCells`,
  `StatementNotions.HomomorphismStrings.exists_unitCells`: these cells extend from the small simplices
  to all simplices.
-/

universe w₀ v₀ u₀ w₁ v₁ u₁ w v u w' v' u'

noncomputable section

open CategoryTheory Bicategory TensorComparison Opposite CobordismLurie
open AlgebraicTricategory (pt)
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod

namespace StatementNotions.HomomorphismStrings

open SegalTricategory (pairing pairing_comp_prodMap)
open Trifunctor hiding edge image

variable {X : Type u₀} [Bicategory.{w₀, v₀} X] {Y : Type u'} [Bicategory.{w', v'} Y]
  {A : Type u₁} [Bicategory.{w₁, v₁} A] {B : Type u} [Bicategory.{w, v} B]
  {M : MonoidalBicategory A} {M' : MonoidalBicategory B} {F : A ⥤ᵖ B}

/-- Equal transformations have equal components and equal naturality squares. -/
theorem app_naturality_heq {P P' Q Q' : X ⥤ᵖ A} (hP : P = P') (hQ : Q = Q') {σ : P ⟶ Q}
    {σ' : P' ⟶ Q'} (h : σ ≍ σ') : σ.app ≍ σ'.app ∧ @σ.naturality ≍ @σ'.naturality := by
  subst hP hQ
  rw [eq_of_heq h]
  exact ⟨.rfl, .rfl⟩

section Products

variable {G₁ G₂ G₃ : X ⥤ᵖ A} {χ : (F.prod F).comp M'.tensor ⟶ M.tensor.comp F}

/-- The cells that compare `χ` with the products over strings. -/
abbrev ComparisonCell (χ : (F.prod F).comp M'.tensor ⟶ M.tensor.comp F)
    (s : tensorOf M.toTensorAssociator G₁ G₂ ⟶ G₃)
    (m : tensorOf M'.toTensorAssociator (G₁.comp F) (G₂.comp F) ⟶ G₃.comp F) (τ : X) :=
  χApp χ (G₁.obj τ) (G₂.obj τ) ≫ F.map (s.app τ) ≅ m.app τ

/-- Naturality of these cells. -/
def ComparisonNatural {s : tensorOf M.toTensorAssociator G₁ G₂ ⟶ G₃}
    {m : tensorOf M'.toTensorAssociator (G₁.comp F) (G₂.comp F) ⟶ G₃.comp F}
    (ξ : ∀ τ, ComparisonCell χ s m τ) : Prop :=
  ∀ {τ τ' : X} (g : τ ⟶ τ'),
    M'.tensorHom (F.map (G₁.map g)) (F.map (G₂.map g)) ◁ (ξ τ').hom ≫ (m.naturality g).hom =
      (pasteNat (χNat χ (G₁.map g) (G₂.map g)) (F.mapSquare (s.naturality g))).hom ≫
        (ξ τ).hom ▷ F.map (G₃.map g)

/-- The comparison of tensor products that comes from comparisons of products over strings. -/
theorem exists_comparison (h : (pairing G₁ G₂).IsBiequivalence)
    (s : tensorOf M.toTensorAssociator G₁ G₂ ⟶ G₃)
    (m : tensorOf M'.toTensorAssociator (G₁.comp F) (G₂.comp F) ⟶ G₃.comp F)
    (hs : ∀ τ, Bicategory.IsEquivalence (s.app τ)) (hm : ∀ τ, Bicategory.IsEquivalence (m.app τ)) :
    ∃ (χ : Bicategory.Equivalence ((F.prod F).comp M'.tensor) (M.tensor.comp F))
      (ξ : ∀ τ, ComparisonCell χ.hom s m τ), ComparisonNatural ξ := by
  have h₁ : (pairing G₁ G₂).comp (M.tensor.comp F) =
      (tensorOf M.toTensorAssociator G₁ G₂).comp F :=
    (Pseudofunctor.comp_assoc _ _ _).symm.trans
      (congrArg (Pseudofunctor.comp · F) (Pseudofunctor.comp_assoc _ _ _))
  let L : (pairing G₁ G₂).comp ((F.prod F).comp M'.tensor) ⟶ G₃.comp F :=
    .ofEq (comp_tensorOf_comp M'.toTensorAssociator F G₁ G₂) m m.app m.naturality .rfl .rfl
  let s' := s.postWhisker F
  let N : (pairing G₁ G₂).comp (M.tensor.comp F) ⟶ G₃.comp F :=
    .ofEq h₁ s' s'.app s'.naturality .rfl .rfl
  obtain ⟨χ, ξ, hξ⟩ := Pseudofunctor.exists_equivalence_of_comp _ h L N hm
    fun τ => isEquivalence_map F (hs τ)
  exact ⟨χ, ξ, hξ⟩

/-- The restriction of the comparison cells. -/
theorem exists_pullComparison {R : Y ⥤ᵖ X} {G₁' G₂' G₃' : Y ⥤ᵖ A} (h₁ : R.comp G₁ = G₁')
    (h₂ : R.comp G₂ = G₂') (h₃ : R.comp G₃ = G₃') {s : tensorOf M.toTensorAssociator G₁ G₂ ⟶ G₃}
    {s' : tensorOf M.toTensorAssociator G₁' G₂' ⟶ G₃'} (hs : s.preWhisker R ≍ s')
    {m : tensorOf M'.toTensorAssociator (G₁.comp F) (G₂.comp F) ⟶ G₃.comp F}
    {m' : tensorOf M'.toTensorAssociator (G₁'.comp F) (G₂'.comp F) ⟶ G₃'.comp F}
    (hm : m.preWhisker R ≍ m') {ξ : ∀ τ, ComparisonCell χ s m τ} (hξ : ComparisonNatural ξ) :
    ∃ ξ' : ∀ τ, ComparisonCell χ s' m' τ, ComparisonNatural ξ' ∧ ∀ τ, ξ (R.obj τ) ≍ ξ' τ := by
  subst h₁ h₂ h₃
  obtain ⟨a, n⟩ := app_naturality_heq (comp_tensorOf R G₁ G₂) rfl hs
  obtain ⟨a', n'⟩ := app_naturality_heq ((comp_tensorOf R (G₁.comp F) (G₂.comp F)).trans
    (congrArg₂ (tensorOf M'.toTensorAssociator) (Pseudofunctor.comp_assoc _ _ _).symm
      (Pseudofunctor.comp_assoc _ _ _).symm)) (Pseudofunctor.comp_assoc _ _ _).symm hm
  obtain ⟨sa, sn, _, _, _⟩ := s'
  obtain ⟨ma, mn, _, _, _⟩ := m'
  obtain rfl := eq_of_heq a
  obtain rfl := eq_of_heq a'
  obtain rfl := eq_of_heq n
  obtain rfl := eq_of_heq n'
  exact ⟨fun τ => ξ (R.obj τ), fun g => hξ (R.map g), fun _ => .rfl⟩

end Products

section Units

variable {G : X ⥤ᵖ A} {ι : M'.tensorUnit.unit ⟶ F.obj M.tensorUnit.unit}

/-- The cells that compare `ι` with the units over strings. -/
abbrev UnitComparisonCell (ι : M'.tensorUnit.unit ⟶ F.obj M.tensorUnit.unit)
    (e : constantOf X M.tensorUnit.unit ⟶ G) (u : constantOf X M'.tensorUnit.unit ⟶ G.comp F)
    (τ : X) :=
  ι ≫ F.map (e.app τ) ≅ u.app τ

/-- Naturality of these cells. -/
def UnitComparisonNatural {e : constantOf X M.tensorUnit.unit ⟶ G}
    {u : constantOf X M'.tensorUnit.unit ⟶ G.comp F} (κ : ∀ τ, UnitComparisonCell ι e u τ) : Prop :=
  ∀ {τ τ' : X} (g : τ ⟶ τ'),
    𝟙 M'.tensorUnit.unit ◁ (κ τ').hom ≫ (u.naturality g).hom =
      (pasteNat (λ_ ι ≪≫ (ρ_ ι).symm ≪≫ whiskerLeftIso ι (F.mapId M.tensorUnit.unit).symm)
        (F.mapSquare (e.naturality g))).hom ≫ (κ τ).hom ▷ F.map (G.map g)

/-- The naturality square of a transformation of constant pseudofunctors at an identity. -/
theorem eq_of_naturality_id {U : A} {V : B} {ι : V ⟶ F.obj U} {n : 𝟙 V ≫ ι ≅ ι ≫ F.map (𝟙 U)}
    (h : n.hom ≫ ι ◁ (F.map₂ (𝟙 (𝟙 U)) ≫ (F.mapId U).hom) =
      𝟙 (𝟙 V) ▷ ι ≫ (λ_ ι).hom ≫ (ρ_ ι).inv) :
    n = λ_ ι ≪≫ (ρ_ ι).symm ≪≫ whiskerLeftIso ι (F.mapId U).symm := by
  ext
  rw [PrelaxFunctor.map₂_id, Category.id_comp, Bicategory.id_whiskerRight, Category.id_comp] at h
  simp only [Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom]
  rw [← reassoc_of% h, ← Bicategory.whiskerLeft_comp, Iso.hom_inv_id, Bicategory.whiskerLeft_id,
    Category.comp_id]

/-- The comparison of units that comes from comparisons of units over strings. -/
theorem exists_unitComparison
    (h : ((Bicategory.Prod.sectL X pt).toPseudofunctor.comp
      (Bicategory.Prod.snd X _).toPseudofunctor).IsBiequivalence)
    (e : constantOf X M.tensorUnit.unit ⟶ G) (u : constantOf X M'.tensorUnit.unit ⟶ G.comp F)
    (he : ∀ τ, Bicategory.IsEquivalence (e.app τ)) (hu : ∀ τ, Bicategory.IsEquivalence (u.app τ)) :
    ∃ (ι : Bicategory.Equivalence M'.tensorUnit.unit (F.obj M.tensorUnit.unit))
      (κ : ∀ τ, UnitComparisonCell ι.hom e u τ), UnitComparisonNatural κ := by
  let e' := e.postWhisker F
  let N : ((Bicategory.Prod.sectL X pt).toPseudofunctor.comp
      (Bicategory.Prod.snd X _).toPseudofunctor).comp
        ((Pseudofunctor.constPt M.tensorUnit.unit).comp F) ⟶ G.comp F :=
    .ofEq (Pseudofunctor.comp_assoc _ _ _).symm e' e'.app e'.naturality .rfl .rfl
  obtain ⟨E, κ, hκ⟩ := Pseudofunctor.exists_equivalence_of_comp _ h u N hu
    fun τ => isEquivalence_map F (he τ)
  refine ⟨SegalTricategory.equivalenceOf (E.hom.app pt)
    (SegalTricategory.isEquivalence_hom_app E pt), κ, fun {τ τ'} g => ?_⟩
  exact (hκ g).trans (congrArg (fun n => (pasteNat n (F.mapSquare (e.naturality g))).hom ≫
    (κ τ).hom ▷ F.map (G.map g)) (eq_of_naturality_id (F := F) (U := M.tensorUnit.unit)
      (ι := E.hom.app pt) (n := E.hom.naturality (𝟙 pt)) (E.hom.naturality_id pt)))

/-- The restriction of the comparison cells of units. -/
theorem exists_pullUnit {R : Y ⥤ᵖ X} {G' : Y ⥤ᵖ A} (hG : R.comp G = G')
    {e : constantOf X M.tensorUnit.unit ⟶ G} {e' : constantOf Y M.tensorUnit.unit ⟶ G'}
    (he : e.preWhisker R ≍ e') {u : constantOf X M'.tensorUnit.unit ⟶ G.comp F}
    {u' : constantOf Y M'.tensorUnit.unit ⟶ G'.comp F} (hu : u.preWhisker R ≍ u')
    {κ : ∀ τ, UnitComparisonCell ι e u τ} (hκ : UnitComparisonNatural κ) :
    ∃ κ' : ∀ τ, UnitComparisonCell ι e' u' τ, UnitComparisonNatural κ' ∧
      ∀ τ, κ (R.obj τ) ≍ κ' τ := by
  subst hG
  obtain ⟨a, n⟩ := app_naturality_heq (comp_constantOf R) rfl he
  obtain ⟨a', n'⟩ := app_naturality_heq (comp_constantOf R) (Pseudofunctor.comp_assoc _ _ _).symm hu
  obtain ⟨ea, en, _, _, _⟩ := e'
  obtain ⟨ua, un, _, _, _⟩ := u'
  obtain rfl := eq_of_heq a
  obtain rfl := eq_of_heq a'
  obtain rfl := eq_of_heq n
  obtain rfl := eq_of_heq n'
  exact ⟨fun τ => κ (R.obj τ), fun g => hκ (R.map g), fun _ => .rfl⟩

end Units

section Simplices

variable {D : (LabelledSimplex PUnit.{1})ᵒᵖ ⥤ Bicat.{w', v', u'}}
  {G : ∀ (t : LabelledSimplex PUnit.{1}) {i j : Fin (t.len + 1)} (_ : i ≤ j), D.obj (op t) ⥤ᵖ A}
  (hG : ∀ (t : LabelledSimplex PUnit.{1}) {m : ℕ} (θ : Fin (m + 1) →o Fin (t.len + 1))
    {i j : Fin (m + 1)} (ij : i ≤ j),
    (restrict D t θ).comp (G ⟨m, t.vert ∘ θ⟩ ij) = G t (θ.monotone ij))

/-- Three vertices of a simplex. -/
def face₃ {n : ℕ} {i j k : Fin (n + 1)} (ij : i ≤ j) (jk : j ≤ k) : Fin 3 →o Fin (n + 1) :=
  ⟨![i, j, k], Fin.monotone_iff_le_succ.2 fun p => match p with | 0 => ij | 1 => jk⟩

theorem comp_face₃ {m n : ℕ} (θ : Fin (m + 1) →o Fin (n + 1)) {i j k : Fin (m + 1)} (ij : i ≤ j)
    (jk : j ≤ k) : θ.comp (face₃ ij jk) = face₃ (θ.monotone ij) (θ.monotone jk) :=
  OrderHom.ext _ _ (funext fun x => match x with | 0 | 1 | 2 => rfl)

include hG

/-- Comparison cells on the triangles extend to all simplices. -/
theorem exists_comparisonCells
    {s : ∀ (t : LabelledSimplex PUnit.{1}) {i j k : Fin (t.len + 1)} (ij : i ≤ j) (jk : j ≤ k),
      tensorOf M.toTensorAssociator (G t ij) (G t jk) ⟶ G t (ij.trans jk)}
    (hs : ∀ (t : LabelledSimplex PUnit.{1}) {m : ℕ} (θ : Fin (m + 1) →o Fin (t.len + 1))
      {i j k : Fin (m + 1)} (ij : i ≤ j) (jk : j ≤ k),
      (s ⟨m, t.vert ∘ θ⟩ ij jk).preWhisker (restrict D t θ) ≍ s t (θ.monotone ij) (θ.monotone jk))
    {m : ∀ (t : LabelledSimplex PUnit.{1}) {i j k : Fin (t.len + 1)} (ij : i ≤ j) (jk : j ≤ k),
      tensorOf M'.toTensorAssociator ((G t ij).comp F) ((G t jk).comp F) ⟶
        (G t (ij.trans jk)).comp F}
    (hm : ∀ (t : LabelledSimplex PUnit.{1}) {n : ℕ} (θ : Fin (n + 1) →o Fin (t.len + 1))
      {i j k : Fin (n + 1)} (ij : i ≤ j) (jk : j ≤ k),
      (m ⟨n, t.vert ∘ θ⟩ ij jk).preWhisker (restrict D t θ) ≍ m t (θ.monotone ij) (θ.monotone jk))
    {χ : (F.prod F).comp M'.tensor ⟶ M.tensor.comp F} {h₀₁ : (0 : Fin 3) ≤ 1}
    {h₁₂ : (1 : Fin 3) ≤ 2}
    {ξ₀ : ∀ τ, ComparisonCell χ (s ⟨2, fun _ => ⟨⟩⟩ h₀₁ h₁₂) (m ⟨2, fun _ => ⟨⟩⟩ h₀₁ h₁₂) τ}
    (h₀ : ComparisonNatural ξ₀) :
    ∃ ξ : ∀ (t : LabelledSimplex PUnit.{1}) {i j k : Fin (t.len + 1)} (ij : i ≤ j) (jk : j ≤ k) τ,
        ComparisonCell χ (s t ij jk) (m t ij jk) τ,
      (∀ (t : LabelledSimplex PUnit.{1}) {i j k : Fin (t.len + 1)} (ij : i ≤ j) (jk : j ≤ k),
        ComparisonNatural (ξ t ij jk)) ∧
      ∀ (t : LabelledSimplex PUnit.{1}) {n : ℕ} (θ : Fin (n + 1) →o Fin (t.len + 1))
        {i j k : Fin (n + 1)} (ij : i ≤ j) (jk : j ≤ k) (τ : D.obj (op t)),
        ξ ⟨n, t.vert ∘ θ⟩ ij jk ((restrict D t θ).obj τ) ≍
          ξ t (θ.monotone ij) (θ.monotone jk) τ := by
  have h (t : LabelledSimplex PUnit.{1}) {i j k : Fin (t.len + 1)} (ij : i ≤ j) (jk : j ≤ k) :=
    exists_pullComparison (R := restrict D t (face₃ ij jk))
      (G₁' := G t ij) (G₂' := G t jk) (G₃' := G t (ij.trans jk)) (hG t (face₃ ij jk) h₀₁)
      (hG t (face₃ ij jk) h₁₂) (hG t (face₃ ij jk) (h₀₁.trans h₁₂)) (hs t (face₃ ij jk) h₀₁ h₁₂)
      (hm t (face₃ ij jk) h₀₁ h₁₂) h₀
  choose ξ h₁ h₂ using @h
  refine ⟨ξ, h₁, fun t n θ i j k ij jk τ => (h₂ _ ij jk _).symm.trans (.trans ?_
    (h₂ t (θ.monotone ij) (θ.monotone jk) τ))⟩
  have key {φ φ' : Fin 3 →o Fin (t.len + 1)} (e : φ = φ') :
      (restrict D t φ : D.obj (op t) ⥤ᵖ D.obj (op ⟨2, fun _ => ⟨⟩⟩)) = restrict D t φ' := by
    rw [e]
  exact congr_arg_heq ξ₀
    (congrArg (fun R : D.obj (op t) ⥤ᵖ D.obj (op ⟨2, fun _ => ⟨⟩⟩) => R.obj τ)
      ((restrict_comp_restrict D t θ (face₃ ij jk)).trans (key (comp_face₃ θ ij jk))))

/-- Comparison cells of units on the points extend to all simplices. -/
theorem exists_unitCells
    {e : ∀ (t : LabelledSimplex PUnit.{1}) (i : Fin (t.len + 1)),
      constantOf (D.obj (op t)) M.tensorUnit.unit ⟶ G t (le_refl i)}
    (he : ∀ (t : LabelledSimplex PUnit.{1}) {m : ℕ} (θ : Fin (m + 1) →o Fin (t.len + 1))
      (i : Fin (m + 1)), (e ⟨m, t.vert ∘ θ⟩ i).preWhisker (restrict D t θ) ≍ e t (θ i))
    {u : ∀ (t : LabelledSimplex PUnit.{1}) (i : Fin (t.len + 1)),
      constantOf (D.obj (op t)) M'.tensorUnit.unit ⟶ (G t (le_refl i)).comp F}
    (hu : ∀ (t : LabelledSimplex PUnit.{1}) {m : ℕ} (θ : Fin (m + 1) →o Fin (t.len + 1))
      (i : Fin (m + 1)), (u ⟨m, t.vert ∘ θ⟩ i).preWhisker (restrict D t θ) ≍ u t (θ i))
    {ι : M'.tensorUnit.unit ⟶ F.obj M.tensorUnit.unit}
    {κ₀ : ∀ τ, UnitComparisonCell ι (e ⟨0, fun _ => ⟨⟩⟩ 0) (u ⟨0, fun _ => ⟨⟩⟩ 0) τ}
    (h₀ : UnitComparisonNatural κ₀) :
    ∃ κ : ∀ (t : LabelledSimplex PUnit.{1}) (i : Fin (t.len + 1)) τ,
        UnitComparisonCell ι (e t i) (u t i) τ,
      (∀ (t : LabelledSimplex PUnit.{1}) (i : Fin (t.len + 1)), UnitComparisonNatural (κ t i)) ∧
      ∀ (t : LabelledSimplex PUnit.{1}) {m : ℕ} (θ : Fin (m + 1) →o Fin (t.len + 1))
        (i : Fin (m + 1)) (τ : D.obj (op t)),
        κ ⟨m, t.vert ∘ θ⟩ i ((restrict D t θ).obj τ) ≍ κ t (θ i) τ := by
  have h (t : LabelledSimplex PUnit.{1}) (i : Fin (t.len + 1)) :=
    exists_pullUnit (R := restrict D t (OrderHom.const (Fin 1) i)) (G' := G t (le_refl i))
      (hG t (OrderHom.const (Fin 1) i) (le_refl 0)) (he t (OrderHom.const (Fin 1) i) 0)
      (hu t (OrderHom.const (Fin 1) i) 0) h₀
  choose κ h₁ h₂ using h
  exact ⟨κ, h₁, fun t m θ i τ => (h₂ ⟨m, t.vert ∘ θ⟩ i _).symm.trans (.trans (congr_arg_heq κ₀
    (congrArg (fun R : D.obj (op t) ⥤ᵖ D.obj (op ⟨0, fun _ => ⟨⟩⟩) => R.obj τ)
      (restrict_comp_restrict D t θ (OrderHom.const (Fin 1) i)))) (h₂ t (θ i) τ))⟩

end Simplices

end StatementNotions.HomomorphismStrings
