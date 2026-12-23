/-
Labels of the 3-morphisms of a tricategory.
-/
import Canon.StatementNotions.Trifunctor

/-!
# Labels of the 3-morphisms of a tricategory

In some tricategories a 3-morphism between given 2-morphisms is an element of a commutative group,
its label. Composition multiplies labels, and the coherence isomorphisms have the label `1`. Then
the axioms of trifunctors are equations between labels.

## Main definitions and results

* `StatementNotions.Labelling 𝒯 A`: the labels of the 3-morphisms of `𝒯`, in the group `A`.
* `StatementNotions.Labelling.hta1`, `StatementNotions.Labelling.hta2`: cells with the label `1` satisfy
  the axioms of trifunctors.
* `StatementNotions.Labelling.omega_naturality`, `gamma_naturality`, `delta_naturality`: the
  conditions that the cells `ω`, `γ` and `δ` are modifications, in terms of labels.
-/

universe w v u w' v' u' u₀ t

noncomputable section

open CategoryTheory AlgebraicTricategory
open CategoryTheory.Bicategory hiding idNat pasteNat
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod

namespace StatementNotions

/-- Labels of the 3-morphisms of a tricategory in a commutative group. Between two parallel
2-morphisms there is one 3-morphism with each label. -/
structure Labelling (𝒯 : AlgebraicTricategory.{w', v', u', u₀}) (A : Type t) [CommGroup A] where
  /-- The label of a 3-morphism. -/
  label {a b : 𝒯.Obj} {x y : 𝒯.Hom a b} {f g : x ⟶ y} (η : f ⟶ g) : A
  map_comp {a b : 𝒯.Obj} {x y : 𝒯.Hom a b} {f g h : x ⟶ y} (η : f ⟶ g) (θ : g ⟶ h) :
    label (η ≫ θ) = label η * label θ
  map_whiskerLeft {a b : 𝒯.Obj} {x y z : 𝒯.Hom a b} (f : x ⟶ y) {g h : y ⟶ z} (η : g ⟶ h) :
    label (f ◁ η) = label η
  map_whiskerRight {a b : 𝒯.Obj} {x y z : 𝒯.Hom a b} {f g : x ⟶ y} (η : f ⟶ g) (h : y ⟶ z) :
    label (η ▷ h) = label η
  map_assoc {a b : 𝒯.Obj} {x y z t : 𝒯.Hom a b} (f : x ⟶ y) (g : y ⟶ z) (h : z ⟶ t) :
    label (α_ f g h).hom = 1
  map_left {a b : 𝒯.Obj} {x y : 𝒯.Hom a b} (f : x ⟶ y) : label (λ_ f).hom = 1
  map_right {a b : 𝒯.Obj} {x y : 𝒯.Hom a b} (f : x ⟶ y) : label (ρ_ f).hom = 1
  map_product {a b c : 𝒯.Obj} {x y : 𝒯.Hom a b × 𝒯.Hom b c} {f g : x ⟶ y} (η : f ⟶ g) :
    label ((𝒯.comp a b c).map₂ η) = label η.1 * label η.2
  map_mapId {a b c : 𝒯.Obj} (x : 𝒯.Hom a b × 𝒯.Hom b c) :
    label ((𝒯.comp a b c).mapId x).hom = 1
  map_mapComp {a b c : 𝒯.Obj} {x y z : 𝒯.Hom a b × 𝒯.Hom b c} (f : x ⟶ y) (g : y ⟶ z) :
    label ((𝒯.comp a b c).mapComp f g).hom = 1
  map_associator {a b c d : 𝒯.Obj} {x y : (𝒯.Hom a b × 𝒯.Hom b c) × 𝒯.Hom c d} (f : x ⟶ y) :
    label ((𝒯.associator a b c d).hom.naturality f).hom = 1
  map_leftUnitor {a b : 𝒯.Obj} {x y : 𝒯.Hom a b} (f : x ⟶ y) :
    label ((𝒯.leftUnitor a b).hom.naturality f).hom = 1
  map_rightUnitor {a b : 𝒯.Obj} {x y : 𝒯.Hom a b} (f : x ⟶ y) :
    label ((𝒯.rightUnitor a b).hom.naturality f).hom = 1
  map_pentagonator {a b c d e : 𝒯.Obj} (f : 𝒯.Hom a b) (g : 𝒯.Hom b c) (h : 𝒯.Hom c d)
    (k : 𝒯.Hom d e) : label (𝒯.pentagonator f g h k).hom = 1
  map_middleUnit {a b c : 𝒯.Obj} (f : 𝒯.Hom a b) (g : 𝒯.Hom b c) :
    label (𝒯.middleUnit f g).hom = 1
  map_unitId (a : 𝒯.Obj) : label ((𝒯.id a).mapId pt).hom = 1
  bijective {a b : 𝒯.Obj} {x y : 𝒯.Hom a b} (f g : x ⟶ y) :
    Function.Bijective (label (f := f) (g := g))

namespace Labelling

variable {𝒯 : AlgebraicTricategory.{w', v', u', u₀}} {A : Type t} [CommGroup A]
  (l : Labelling 𝒯 A)

attribute [simp] map_comp map_whiskerLeft map_whiskerRight map_assoc map_left map_right
  map_pentagonator map_middleUnit

section Cells

variable {a b c d : 𝒯.Obj} {x y : 𝒯.Hom a b} {f g : x ⟶ y}

/-- A 3-morphism is determined by its label. -/
theorem ext {η θ : f ⟶ g} (h : l.label η = l.label θ) : η = θ := (l.bijective f g).1 h

@[simp] theorem map_id (f : x ⟶ y) : l.label (𝟙 f) = 1 := by simpa using l.map_comp (𝟙 f) (𝟙 f)

@[simp] theorem map_inv (η : f ≅ g) : l.label η.inv = (l.label η.hom)⁻¹ :=
  eq_inv_of_mul_eq_one_right (by rw [← map_comp, η.hom_inv_id, map_id])

variable {x₁ x₂ x₃ y₁ y₂ y₃ : 𝒯.Hom a b} {u : x₁ ⟶ y₁} {v : x₂ ⟶ y₂} {w : x₃ ⟶ y₃}
  {f₁ : x₁ ⟶ x₂} {f₁' : y₁ ⟶ y₂} {f₂ : x₂ ⟶ x₃} {f₂' : y₂ ⟶ y₃}

@[simp] theorem map_pasteNat (n₁ : u ≫ f₁' ≅ f₁ ≫ v) (n₂ : v ≫ f₂' ≅ f₂ ≫ w) :
    l.label (pasteNat n₁ n₂).hom = l.label n₁.hom * l.label n₂.hom := by simp [pasteNat]

@[simp] theorem map_idNat : l.label (idNat f).hom = 1 := by simp [idNat]

variable {p p' p'' : 𝒯.Hom a b} {q q' q'' : 𝒯.Hom b c} {r r' : 𝒯.Hom c d}

@[simp] theorem map_compHomIso {f f' : p ⟶ p'} {g g' : q ⟶ q'} (e₁ : f ≅ f') (e₂ : g ≅ g') :
    l.label (compHomIso 𝒯.comp e₁ e₂).hom = l.label e₁.hom * l.label e₂.hom := l.map_product _

@[simp] theorem map_compIdIso (p : 𝒯.Hom a b) (q : 𝒯.Hom b c) :
    l.label (compIdIso 𝒯.comp p q).hom = 1 := l.map_mapId _

@[simp] theorem map_compTensorator (f : p ⟶ p') (f' : p' ⟶ p'') (g : q ⟶ q') (g' : q' ⟶ q'') :
    l.label (compTensorator 𝒯.comp f f' g g').hom = 1 :=
  (l.map_inv _).trans (inv_eq_one.2 (l.map_mapComp _ _))

@[simp] theorem map_assocNat (f : p ⟶ p') (g : q ⟶ q') (h : r ⟶ r') :
    l.label (assocNat 𝒯.associator f g h).hom = 1 := l.map_associator _

end Cells

section Squares

variable {a b c : 𝒯.Obj} {p q p' q' : 𝒯.Hom a b} {r s r' s' : 𝒯.Hom b c} {u : p ⟶ p'}
  {u' : q ⟶ q'} {x : p ⟶ q} {x' : p' ⟶ q'} {v : r ⟶ r'} {v' : s ⟶ s'} {y : r ⟶ s} {y' : r' ⟶ s'}

@[simp] theorem map_compNat (σ : u ≫ x' ≅ x ≫ u') (τ : v ≫ y' ≅ y ≫ v') :
    l.label (compNat 𝒯.comp σ τ).hom = l.label σ.hom * l.label τ.hom := by simp [compNat]

end Squares

section Pseudofunctors

open Trifunctor

variable {X : Type u} [Bicategory.{w, v} X] {Y : Type*} [Bicategory Y] {a b c : 𝒯.Obj}
  {x y z : X} {f g : x ⟶ y}

/-- The label of the identity isomorphism of a composite. -/
theorem map_comp_mapId (R : X ⥤ᵖ Y) (F : Y ⥤ᵖ 𝒯.Hom a b) (x : X) :
    l.label ((R.comp F).mapId x).hom =
      l.label (F.map₂ (R.mapId x).hom) * l.label (F.mapId (R.obj x)).hom :=
  l.map_comp _ _

/-- The label of the composition isomorphism of a composite. -/
theorem map_comp_mapComp (R : X ⥤ᵖ Y) (F : Y ⥤ᵖ 𝒯.Hom a b) (f : x ⟶ y) (g : y ⟶ z) :
    l.label ((R.comp F).mapComp f g).hom =
      l.label (F.map₂ (R.mapComp f g).hom) * l.label (F.mapComp (R.map f) (R.map g)).hom :=
  l.map_comp _ _

variable (F : X ⥤ᵖ 𝒯.Hom a b) (G : X ⥤ᵖ 𝒯.Hom b c)

theorem map_tensor_map₂ (η : f ⟶ g) :
    l.label ((tensor F G).map₂ η) = l.label (F.map₂ η) * l.label (G.map₂ η) := l.map_product _

theorem map_tensor_mapId (x : X) :
    l.label ((tensor F G).mapId x).hom = l.label (F.mapId x).hom * l.label (G.mapId x).hom := by
  have h₁ : l.label (((F.prod G).comp (𝒯.comp a b c)).map₂
      ((diag X).toPseudofunctor.mapId x).hom) = 1 :=
    (l.map_tensor_map₂ F G (𝟙 (𝟙 x))).trans (by simp)
  have h₂ : l.label (((F.prod G).comp (𝒯.comp a b c)).mapId (x, x)).hom =
      l.label (F.mapId x).hom * l.label (G.mapId x).hom :=
    (l.map_comp_mapId (F.prod G) (𝒯.comp a b c) (x, x)).trans
      ((congrArg₂ (· * ·) (l.map_product _) (l.map_mapId _)).trans (mul_one _))
  exact (l.map_comp_mapId (diag X).toPseudofunctor ((F.prod G).comp (𝒯.comp a b c)) x).trans
    ((congrArg₂ (· * ·) h₁ h₂).trans (one_mul _))

theorem map_tensor_mapComp (f : x ⟶ y) (g : y ⟶ z) : l.label ((tensor F G).mapComp f g).hom =
    l.label (F.mapComp f g).hom * l.label (G.mapComp f g).hom := by
  have h₁ : l.label (((F.prod G).comp (𝒯.comp a b c)).map₂
      ((diag X).toPseudofunctor.mapComp f g).hom) = 1 :=
    (l.map_tensor_map₂ F G (𝟙 (f ≫ g))).trans (by simp)
  have h₂ : l.label (((F.prod G).comp (𝒯.comp a b c)).mapComp (f ×ₘ f) (g ×ₘ g)).hom =
      l.label (F.mapComp f g).hom * l.label (G.mapComp f g).hom :=
    (l.map_comp_mapComp (F.prod G) (𝒯.comp a b c) (f ×ₘ f) (g ×ₘ g)).trans
      ((congrArg₂ (· * ·) (l.map_product _) (l.map_mapComp _ _)).trans (mul_one _))
  exact (l.map_comp_mapComp (diag X).toPseudofunctor ((F.prod G).comp (𝒯.comp a b c)) f g).trans
    ((congrArg₂ (· * ·) h₁ h₂).trans (one_mul _))

theorem map_id_map₂ (a : 𝒯.Obj) {f g : pt ⟶ pt} (η : f ⟶ g) : l.label ((𝒯.id a).map₂ η) = 1 := by
  obtain rfl : f = g := Discrete.ext (Subsingleton.elim _ _)
  obtain rfl := Subsingleton.elim η (𝟙 f)
  exact (congrArg l.label ((𝒯.id a).map₂_id f)).trans (l.map_id _)

theorem map_id_mapComp (a : 𝒯.Obj) (f g : pt ⟶ pt) : l.label ((𝒯.id a).mapComp f g).hom = 1 := by
  obtain rfl : f = 𝟙 pt := Discrete.ext (Subsingleton.elim _ _)
  have h := congrArg l.label ((𝒯.id a).map₂_left_unitor g)
  rw [map_id_map₂] at h
  simpa [l.map_unitId] using h.symm

theorem map_identity_map₂ (a : 𝒯.Obj) (η : f ⟶ g) : l.label ((identity X a).map₂ η) = 1 :=
  l.map_id_map₂ a _

theorem map_identity_mapId (a : 𝒯.Obj) (x : X) : l.label ((identity X a).mapId x).hom = 1 :=
  (l.map_comp_mapId _ (𝒯.id a) x).trans
    ((congrArg₂ (· * ·) (l.map_id_map₂ a _) (l.map_unitId a)).trans (mul_one 1))

theorem map_identity_mapComp (a : 𝒯.Obj) (f : x ⟶ y) (g : y ⟶ z) :
    l.label ((identity X a).mapComp f g).hom = 1 :=
  (l.map_comp_mapComp _ (𝒯.id a) f g).trans
    ((congrArg₂ (· * ·) (l.map_id_map₂ a _) (l.map_id_mapComp a _ _)).trans (mul_one 1))

end Pseudofunctors

section Axioms

open Trifunctor

variable {x₀ x₁ x₂ x₃ x₄ : 𝒯.Obj} {f₀₁ : 𝒯.Hom x₀ x₁} {f₁₂ : 𝒯.Hom x₁ x₂} {f₂₃ : 𝒯.Hom x₂ x₃}
  {f₃₄ : 𝒯.Hom x₃ x₄} {f₀₂ : 𝒯.Hom x₀ x₂} {f₁₃ : 𝒯.Hom x₁ x₃} {f₂₄ : 𝒯.Hom x₂ x₄}
  {f₀₃ : 𝒯.Hom x₀ x₃} {f₁₄ : 𝒯.Hom x₁ x₄} {f₀₄ : 𝒯.Hom x₀ x₄} {χ₀₁₂ : compObj 𝒯.comp f₀₁ f₁₂ ⟶ f₀₂}
  {χ₀₁₃ : compObj 𝒯.comp f₀₁ f₁₃ ⟶ f₀₃} {χ₀₁₄ : compObj 𝒯.comp f₀₁ f₁₄ ⟶ f₀₄}
  {χ₀₂₃ : compObj 𝒯.comp f₀₂ f₂₃ ⟶ f₀₃} {χ₀₂₄ : compObj 𝒯.comp f₀₂ f₂₄ ⟶ f₀₄}
  {χ₀₃₄ : compObj 𝒯.comp f₀₃ f₃₄ ⟶ f₀₄} {χ₁₂₃ : compObj 𝒯.comp f₁₂ f₂₃ ⟶ f₁₃}
  {χ₁₂₄ : compObj 𝒯.comp f₁₂ f₂₄ ⟶ f₁₄} {χ₁₃₄ : compObj 𝒯.comp f₁₃ f₃₄ ⟶ f₁₄}
  {χ₂₃₄ : compObj 𝒯.comp f₂₃ f₃₄ ⟶ f₂₄}

/-- Cells with the label `1` satisfy the axiom (HTA1). -/
theorem hta1 {ω₀₁₂₃ : AssocCell χ₀₁₂ χ₀₂₃ χ₁₂₃ χ₀₁₃} {ω₀₁₂₄ : AssocCell χ₀₁₂ χ₀₂₄ χ₁₂₄ χ₀₁₄}
    {ω₀₁₃₄ : AssocCell χ₀₁₃ χ₀₃₄ χ₁₃₄ χ₀₁₄} {ω₀₂₃₄ : AssocCell χ₀₂₃ χ₀₃₄ χ₂₃₄ χ₀₂₄}
    {ω₁₂₃₄ : AssocCell χ₁₂₃ χ₁₃₄ χ₂₃₄ χ₁₂₄} (h₀₁₂₃ : l.label ω₀₁₂₃.hom = 1)
    (h₀₁₂₄ : l.label ω₀₁₂₄.hom = 1) (h₀₁₃₄ : l.label ω₀₁₃₄.hom = 1) (h₀₂₃₄ : l.label ω₀₂₃₄.hom = 1)
    (h₁₂₃₄ : l.label ω₁₂₃₄.hom = 1) :
    hta1Left ω₀₁₂₃ ω₀₁₃₄ ω₁₂₃₄ = hta1Right ω₀₁₂₄ ω₀₂₃₄ (Iso.refl _) :=
  l.ext (by simp [hta1Left, hta1Right, bicategoricalComp, compIso3, *])

/-- Cells with the label `1` satisfy the axiom (HTA2). -/
theorem hta2 {i : 𝒯.Hom x₁ x₁} {ι : idObj 𝒯.id x₁ ⟶ i} {χ₀₁₁ : compObj 𝒯.comp f₀₁ i ⟶ f₀₁}
    {χ₁₁₂ : compObj 𝒯.comp i f₁₂ ⟶ f₁₂} {ω : AssocCell χ₀₁₁ χ₀₁₂ χ₁₁₂ χ₀₁₂} {γ : LeftCell ι χ₁₁₂}
    {δ : RightCell ι χ₀₁₁} (hω : l.label ω.hom = 1) (hγ : l.label γ.hom = 1)
    (hδ : l.label δ.hom = 1) : hta2Left χ₀₁₂ γ = hta2Right ω δ (Iso.refl _) :=
  l.ext (by simp [hta2Left, hta2Right, bicategoricalComp, *])

variable {X : Type u} [Bicategory.{w, v} X] {F₀₁ : X ⥤ᵖ 𝒯.Hom x₀ x₁} {F₁₂ : X ⥤ᵖ 𝒯.Hom x₁ x₂}
  {F₂₃ : X ⥤ᵖ 𝒯.Hom x₂ x₃} {F₀₂ : X ⥤ᵖ 𝒯.Hom x₀ x₂} {F₁₃ : X ⥤ᵖ 𝒯.Hom x₁ x₃}
  {F₀₃ : X ⥤ᵖ 𝒯.Hom x₀ x₃} {τ τ' : X}

/-- The condition that the cells `ω` are a modification, in terms of labels. -/
theorem omega_naturality (χ₀₁₂ : tensor F₀₁ F₁₂ ⟶ F₀₂) (χ₀₂₃ : tensor F₀₂ F₂₃ ⟶ F₀₃)
    (χ₁₂₃ : tensor F₁₂ F₂₃ ⟶ F₁₃) (χ₀₁₃ : tensor F₀₁ F₁₃ ⟶ F₀₃) (g : τ ⟶ τ')
    (ω : AssocCell (χ₀₁₂.app τ) (χ₀₂₃.app τ) (χ₁₂₃.app τ) (χ₀₁₃.app τ))
    (ω' : AssocCell (χ₀₁₂.app τ') (χ₀₂₃.app τ') (χ₁₂₃.app τ') (χ₀₁₃.app τ'))
    (h : l.label ω'.hom * (l.label (χ₀₁₂.naturality g).hom * l.label (χ₀₂₃.naturality g).hom) =
      l.label (χ₁₂₃.naturality g).hom * l.label (χ₀₁₃.naturality g).hom * l.label ω.hom) :
    compHom 𝒯.comp (compHom 𝒯.comp (F₀₁.map g) (F₁₂.map g)) (F₂₃.map g) ◁ ω'.hom ≫
        (pasteNat (compNat 𝒯.comp (χ₀₁₂.naturality g) (idNat (F₂₃.map g)))
          (χ₀₂₃.naturality g)).hom =
      (pasteNat (assocNat 𝒯.associator (F₀₁.map g) (F₁₂.map g) (F₂₃.map g))
        (pasteNat (compNat 𝒯.comp (idNat (F₀₁.map g)) (χ₁₂₃.naturality g))
          (χ₀₁₃.naturality g))).hom ≫ ω.hom ▷ F₀₃.map g := by
  refine l.ext ((l.map_comp _ _).trans (Eq.trans ?_ (l.map_comp _ _).symm))
  have h₁ := (l.map_pasteNat (compNat 𝒯.comp (χ₀₁₂.naturality g) (idNat (F₂₃.map g)))
    (χ₀₂₃.naturality g)).trans (congrArg (· * _) (l.map_compNat _ _))
  have h₂ := (l.map_pasteNat (assocNat 𝒯.associator (F₀₁.map g) (F₁₂.map g) (F₂₃.map g))
    (pasteNat (compNat 𝒯.comp (idNat (F₀₁.map g)) (χ₁₂₃.naturality g))
      (χ₀₁₃.naturality g))).trans
        (congrArg (_ * ·) ((l.map_pasteNat _ _).trans (congrArg (· * _) (l.map_compNat _ _))))
  refine (congrArg₂ (· * ·) (l.map_whiskerLeft _ _) h₁).trans
    (Eq.trans ?_ (congrArg₂ (· * ·) h₂ (l.map_whiskerRight _ _)).symm)
  simp only [map_idNat, map_assocNat, one_mul, mul_one]
  exact h

/-- The condition that the cells `γ` are a modification, in terms of labels. -/
theorem gamma_naturality {F : X ⥤ᵖ 𝒯.Hom x₀ x₁} {I : X ⥤ᵖ 𝒯.Hom x₀ x₀} (ι : identity X x₀ ⟶ I)
    (χ : tensor I F ⟶ F) (g : τ ⟶ τ') (γ : LeftCell (ι.app τ) (χ.app τ))
    (γ' : LeftCell (ι.app τ') (χ.app τ')) (h : l.label γ'.hom =
      l.label (ι.naturality g).hom * l.label (χ.naturality g).hom * l.label γ.hom) :
    compHom 𝒯.comp (idHom 𝒯.id _) (F.map g) ◁ γ'.hom ≫
        ((𝒯.leftUnitor _ _).hom.naturality (F.map g)).hom =
      (pasteNat (compNat 𝒯.comp (ι.naturality g) (idNat (F.map g))) (χ.naturality g)).hom ≫
        γ.hom ▷ F.map g := by
  refine l.ext ((l.map_comp _ _).trans (Eq.trans ?_ (l.map_comp _ _).symm))
  have h₁ := (l.map_pasteNat (compNat 𝒯.comp (ι.naturality g) (idNat (F.map g)))
    (χ.naturality g)).trans (congrArg (· * _) (l.map_compNat _ _))
  refine (congrArg₂ (· * ·) (l.map_whiskerLeft _ _) (l.map_leftUnitor _)).trans
    (Eq.trans ?_ (congrArg₂ (· * ·) h₁ (l.map_whiskerRight _ _)).symm)
  simp only [map_idNat, mul_one]
  exact h

/-- The condition that the cells `δ` are a modification, in terms of labels. -/
theorem delta_naturality {F : X ⥤ᵖ 𝒯.Hom x₀ x₁} {I : X ⥤ᵖ 𝒯.Hom x₁ x₁} (ι : identity X x₁ ⟶ I)
    (χ : tensor F I ⟶ F) (g : τ ⟶ τ') (δ : RightCell (ι.app τ) (χ.app τ))
    (δ' : RightCell (ι.app τ') (χ.app τ')) (h : l.label δ'.hom =
      l.label (ι.naturality g).hom * l.label (χ.naturality g).hom * l.label δ.hom) :
    compHom 𝒯.comp (F.map g) (idHom 𝒯.id _) ◁ δ'.hom ≫
        ((𝒯.rightUnitor _ _).hom.naturality (F.map g)).hom =
      (pasteNat (compNat 𝒯.comp (idNat (F.map g)) (ι.naturality g)) (χ.naturality g)).hom ≫
        δ.hom ▷ F.map g := by
  refine l.ext ((l.map_comp _ _).trans (Eq.trans ?_ (l.map_comp _ _).symm))
  have h₁ := (l.map_pasteNat (compNat 𝒯.comp (idNat (F.map g)) (ι.naturality g))
    (χ.naturality g)).trans (congrArg (· * _) (l.map_compNat _ _))
  refine (congrArg₂ (· * ·) (l.map_whiskerLeft _ _) (l.map_rightUnitor _)).trans
    (Eq.trans ?_ (congrArg₂ (· * ·) h₁ (l.map_whiskerRight _ _)).symm)
  simp only [map_idNat, mul_one, one_mul]
  exact h

end Axioms

end Labelling

end StatementNotions
