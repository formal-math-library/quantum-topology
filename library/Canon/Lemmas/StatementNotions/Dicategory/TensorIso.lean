/-
Isomorphisms with tensor products, under symmetric monoidal functors.
-/
import Canon.Lemmas.StatementNotions.Dicategory.TensorPairs

/-!
# Isomorphisms with tensor products

A symmetric monoidal functor takes an isomorphism of an object with a tensor product to an
isomorphism of the images. This is functorial, natural and compatible with pairs, so that
composition of 1-cells can be applied to isomorphisms with tensor products.

## Main results

* `StatementNotions.Smc.mapTensorIso_naturality`: squares with tensor products have images.
* `StatementNotions.Smc.mapTensorIso_eq_pairTensorIso`: isomorphisms of pairs, from their components.
* `StatementNotions.HomBicategory.mapH_comp_hcompTensorIso`: composites of squares with tensor
  products.
* `StatementNotions.HomBicategory.hassoc_comp_hcompTensorIso`: the associator.
-/

universe u v

noncomputable section

open CategoryTheory MonoidalCategory FieldTheoryResults FieldTheoryResults.ConcreteTwoCategory FieldTheoryResults.Dicategory

namespace StatementNotions

attribute [local instance] Smc.monoidal Smc.symmetric Smc.braided

/-- Tensor products of equal morphisms are equal. -/
theorem isEqUpTo_tensorHom {A : Type*} [Category A] [MonoidalCategory A] {x x' y y' p p' q q' : A}
    {α : x ⟶ x'} {β : y ⟶ y'} {γ : p ⟶ p'} {δ : q ⟶ q'} (h : IsEqUpTo α γ) (h' : IsEqUpTo β δ) :
    IsEqUpTo (α ⊗ₘ β) (γ ⊗ₘ δ) := by
  obtain ⟨rfl, rfl, h⟩ := h
  obtain ⟨rfl, rfl, h'⟩ := h'
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id] at h h'
  subst h h'
  exact isEqUpTo_refl _

namespace Smc

variable {W X Y Z : smc.{u, v}.Obj}

/-- The image under a composite. -/
theorem mapTensorIso_comp (m : W ⟶ X) (n : X ⟶ Y) {x a b : W.carrier} (e : x ≅ a ⊗ b) :
    mapTensorIso (m ≫ n) e = mapTensorIso n (mapTensorIso m e) := by
  refine Iso.ext ?_
  show n.toFunctor.map (m.toFunctor.map e.hom) ≫ (tensorator (m ≫ n) a b).inv =
    n.toFunctor.map (m.toFunctor.map e.hom ≫ (tensorator m a b).inv) ≫ (tensorator n _ _).inv
  rw [Functor.map_comp, Category.assoc]
  congr 1

/-- The image under an identity. -/
theorem mapTensorIso_id {x a b : W.carrier} (e : x ≅ a ⊗ b) : mapTensorIso (𝟙 W) e = e :=
  Iso.ext (Category.comp_id e.hom)

/-- The image of an isomorphism, from that of an identity. -/
theorem map_comp_mapTensorIso_refl (m : W ⟶ X) {x a b : W.carrier} (e : x ≅ a ⊗ b) :
    m.toFunctor.map e.hom ≫ (mapTensorIso m (.refl (a ⊗ b))).hom = (mapTensorIso m e).hom := by
  simp [mapTensorIso]

/-- Equal functors have equal images. -/
theorem isEqUpTo_mapTensorIso {m n : W ⟶ X} (h : m = n) {x a b : W.carrier} (e : x ≅ a ⊗ b) :
    IsEqUpTo (mapTensorIso m e).hom (mapTensorIso n e).hom := by
  subst h
  exact isEqUpTo_refl _

/-- The image under a functor equal to one whose image is known. -/
theorem isEqUpTo_mapTensorIso_of_eq {l m : W ⟶ X} (h : l = m) {x a b : W.carrier} {e : x ≅ a ⊗ b}
    {i : m.toFunctor.obj x ≅ m.toFunctor.obj a ⊗ m.toFunctor.obj b} (hi : mapTensorIso m e = i) :
    IsEqUpTo (mapTensorIso l e).hom i.hom :=
  hi ▸ isEqUpTo_mapTensorIso h e

/-- The image under a composite with a functor whose image is known. -/
theorem isEqUpTo_mapTensorIso_of_eq_comp {l : W ⟶ Y} {m : W ⟶ X} {n : X ⟶ Y} (h : l = m ≫ n)
    {x a b : W.carrier} {e : x ≅ a ⊗ b}
    {i : m.toFunctor.obj x ≅ m.toFunctor.obj a ⊗ m.toFunctor.obj b} (hi : mapTensorIso m e = i) :
    IsEqUpTo (mapTensorIso l e).hom (mapTensorIso n i).hom :=
  isEqUpTo_mapTensorIso_of_eq h (hi ▸ mapTensorIso_comp m n e)

/-- Composites that are equal functors have equal images. -/
theorem isEqUpTo_mapTensorIso_comp {X' : smc.{u, v}.Obj} {m : W ⟶ X} {n : X ⟶ Y} {m' : W ⟶ X'}
    {n' : X' ⟶ Y} (h : m ≫ n = m' ≫ n') {x a b : W.carrier} (e : x ≅ a ⊗ b) :
    IsEqUpTo (mapTensorIso n (mapTensorIso m e)).hom
      (mapTensorIso n' (mapTensorIso m' e)).hom := by
  rw [← mapTensorIso_comp, ← mapTensorIso_comp]
  exact isEqUpTo_mapTensorIso h e

/-- Squares with tensor products have images. -/
theorem mapTensorIso_naturality (m : W ⟶ X) {x a b x' a' b' : W.carrier} {e : x ≅ a ⊗ b}
    {e' : x' ≅ a' ⊗ b'} {p : x ⟶ x'} {q : a ⟶ a'} {r : b ⟶ b'}
    (h : p ≫ e'.hom = e.hom ≫ (q ⊗ₘ r)) :
    m.toFunctor.map p ≫ (mapTensorIso m e').hom =
      (mapTensorIso m e).hom ≫ (m.toFunctor.map q ⊗ₘ m.toFunctor.map r) := by
  show _ ≫ m.toFunctor.map e'.hom ≫ (tensorator m a' b').inv =
    (m.toFunctor.map e.hom ≫ (tensorator m a b).inv) ≫ _
  rw [← Category.assoc, ← Functor.map_comp, h, Functor.map_comp, Category.assoc, Category.assoc]
  congr 1
  rw [Iso.comp_inv_eq, Category.assoc, tensorator_naturality, Iso.inv_hom_id_assoc]

/-- The image of a morphism between objects with tensor products. -/
theorem map_comp_tensorHom_comp (m : W ⟶ X) {x a b x' a' b' : W.carrier} (e : x ≅ a ⊗ b)
    (e' : x' ≅ a' ⊗ b') (q : a ⟶ a') (r : b ⟶ b') :
    m.toFunctor.map (e.hom ≫ (q ⊗ₘ r) ≫ e'.inv) = (mapTensorIso m e).hom ≫
      (m.toFunctor.map q ⊗ₘ m.toFunctor.map r) ≫ (mapTensorIso m e').inv := by
  rw [← Category.assoc _ _ (mapTensorIso m e').inv, Iso.eq_comp_inv]
  exact mapTensorIso_naturality m (by simp)

/-- The image of an isomorphism between two objects with one tensor product, the second of them over
an identity. -/
theorem isEqUpTo_trans_symm (m : W ⟶ X) {x y a b : W.carrier} {e : x ≅ a ⊗ b} {f : y ≅ a ⊗ b}
    {z w : X.carrier} {φ : z ⟶ w} (he : IsEqUpTo (mapTensorIso m e).hom φ)
    (hf : IsEqToHom (mapTensorIso m f).hom) : IsEqUpTo (m.toFunctor.map (e ≪≫ f.symm).hom) φ := by
  have := map_comp_tensorHom_comp m e f (𝟙 a) (𝟙 b)
  simp only [id_tensorHom_id, Category.id_comp, Functor.map_id] at this
  exact (isEqUpTo_of_eq this).trans ((isEqUpTo_comp_isEqToHom _ hf.isoInv).trans he)

/-- Two objects with one tensor product, over identities, are isomorphic over identities. -/
theorem isEqToHom_trans_symm (m : W ⟶ X) {x y a b : W.carrier} {e : x ≅ a ⊗ b} {f : y ≅ a ⊗ b}
    (he : IsEqToHom (mapTensorIso m e).hom) (hf : IsEqToHom (mapTensorIso m f).hom) :
    IsEqToHom (m.toFunctor.map (e ≪≫ f.symm).hom) :=
  (isEqUpTo_trans_symm m (isEqUpTo_refl _) hf).isEqToHom he

/-- Invertible 2-morphisms are compatible with isomorphisms with tensor products. -/
theorem mapTensorIso_isTwoIso {m n : W ⟶ X} {φ : ∀ x, Hom.obj m x ≅ Hom.obj n x}
    (h : IsTwoIso m n φ) {x a b : W.carrier} (e : x ≅ a ⊗ b) :
    (φ x).hom ≫ (mapTensorIso n e).hom =
      (mapTensorIso m e).hom ≫ ((φ a).hom ⊗ₘ (φ b).hom) := by
  obtain ⟨α, hα, hφ⟩ := h
  have ht : (tensorator m a b).hom ≫ α.hom.app (a ⊗ b) =
      (α.hom.app a ⊗ₘ α.hom.app b) ≫ (tensorator n a b).hom :=
    NatTrans.IsMonoidal.tensor (self := hα) a b
  rw [← hφ, ← hφ, ← hφ]
  show α.hom.app x ≫ n.toFunctor.map e.hom ≫ (tensorator n a b).inv =
    (m.toFunctor.map e.hom ≫ (tensorator m a b).inv) ≫ (α.hom.app a ⊗ₘ α.hom.app b)
  rw [← NatTrans.naturality_assoc, Category.assoc]
  congr 1
  rw [Iso.comp_inv_eq, Category.assoc, ← ht, Iso.inv_hom_id_assoc]

/-- A square with tensor products commutes below when that of the images does. -/
theorem map_eq_of_mapTensorIso (m : W ⟶ X) {x a b x' a' b' : W.carrier} {e : x ≅ a ⊗ b}
    {e' : x' ≅ a' ⊗ b'} {p : x ⟶ x'} {q : a ⟶ a'} {r : b ⟶ b'}
    (h : m.toFunctor.map p ≫ (mapTensorIso m e').hom =
      (mapTensorIso m e).hom ≫ (m.toFunctor.map q ⊗ₘ m.toFunctor.map r)) :
    m.toFunctor.map (p ≫ e'.hom) = m.toFunctor.map (e.hom ≫ (q ⊗ₘ r)) := by
  rw [m.toFunctor.map_comp, m.toFunctor.map_comp, ← mapTensorIso_hom_tensorator,
    ← mapTensorIso_hom_tensorator, Category.assoc, ← tensorator_naturality, ← Category.assoc, h,
    Category.assoc]

section

variable {f : X ⟶ Y} {g : Z ⟶ Y} [IsIsofibration g.toFunctor] {x a b : (pullback f g).carrier}

/-- An isomorphism of a pair with a tensor product is determined by its components. -/
theorem eq_of_mapTensorIso {d d' : x ≅ a ⊗ b}
    (h : mapTensorIso (fst f g) d = mapTensorIso (fst f g) d')
    (h' : mapTensorIso (snd f g) d = mapTensorIso (snd f g) d') : d = d' := by
  refine Iso.ext (StrictPullback.hom_ext ?_ ?_)
  · refine (mapTensorIso_hom_tensorator (fst f g) d).symm.trans ?_
    rw [h]
    exact mapTensorIso_hom_tensorator (fst f g) d'
  · refine (mapTensorIso_hom_tensorator (snd f g) d).symm.trans ?_
    rw [h']
    exact mapTensorIso_hom_tensorator (snd f g) d'

variable (e : (fst f g).toFunctor.obj x ≅ (fst f g).toFunctor.obj a ⊗ (fst f g).toFunctor.obj b)
  (e' : (snd f g).toFunctor.obj x ≅ (snd f g).toFunctor.obj a ⊗ (snd f g).toFunctor.obj b)
  (w : IsEqUpTo (mapTensorIso f e).hom (mapTensorIso g e').hom)

/-- The first component of a pair. -/
theorem mapTensorIso_fst_pairTensorIso : mapTensorIso (fst f g) (pairTensorIso e e' w) = e := by
  refine Iso.ext ?_
  rw [← cancel_mono (tensorator (fst f g) a b).hom]
  exact mapTensorIso_hom_tensorator _ _

/-- The second component of a pair. -/
theorem mapTensorIso_snd_pairTensorIso : mapTensorIso (snd f g) (pairTensorIso e e' w) = e' := by
  refine Iso.ext ?_
  rw [← cancel_mono (tensorator (snd f g) a b).hom]
  exact mapTensorIso_hom_tensorator _ _


variable {e e' w} in
/-- A square of pairs with tensor products commutes when both components do. -/
theorem pairTensorIso_naturality {y c d : (pullback f g).carrier}
    {k : (fst f g).toFunctor.obj y ≅ (fst f g).toFunctor.obj c ⊗ (fst f g).toFunctor.obj d}
    {k' : (snd f g).toFunctor.obj y ≅ (snd f g).toFunctor.obj c ⊗ (snd f g).toFunctor.obj d}
    {v : IsEqUpTo (mapTensorIso f k).hom (mapTensorIso g k').hom} (p : x ⟶ y) (q : a ⟶ c)
    (r : b ⟶ d)
    (h : (fst f g).toFunctor.map p ≫ k.hom =
      e.hom ≫ ((fst f g).toFunctor.map q ⊗ₘ (fst f g).toFunctor.map r))
    (h' : (snd f g).toFunctor.map p ≫ k'.hom =
      e'.hom ≫ ((snd f g).toFunctor.map q ⊗ₘ (snd f g).toFunctor.map r)) :
    p ≫ (pairTensorIso k k' v).hom = (pairTensorIso e e' w).hom ≫ (q ⊗ₘ r) :=
  StrictPullback.hom_ext
    (map_eq_of_mapTensorIso (fst f g) (by
      rw [mapTensorIso_fst_pairTensorIso, mapTensorIso_fst_pairTensorIso, h]))
    (map_eq_of_mapTensorIso (snd f g) (by
      rw [mapTensorIso_snd_pairTensorIso, mapTensorIso_snd_pairTensorIso, h']))

/-- The image under a functor into pairs, from its components. -/
theorem mapTensorIso_eq_pairTensorIso {l : W ⟶ pullback f g} {x a b : W.carrier} (d : x ≅ a ⊗ b)
    {e : (fst f g).toFunctor.obj (l.toFunctor.obj x) ≅
      (fst f g).toFunctor.obj (l.toFunctor.obj a) ⊗ (fst f g).toFunctor.obj (l.toFunctor.obj b)}
    {e' : (snd f g).toFunctor.obj (l.toFunctor.obj x) ≅
      (snd f g).toFunctor.obj (l.toFunctor.obj a) ⊗ (snd f g).toFunctor.obj (l.toFunctor.obj b)}
    (h : IsEqUpTo (mapTensorIso (l ≫ fst f g) d).hom e.hom)
    (h' : IsEqUpTo (mapTensorIso (l ≫ snd f g) d).hom e'.hom) (w) :
    mapTensorIso l d = pairTensorIso e e' w := by
  refine eq_of_mapTensorIso ?_ ?_
  · exact (mapTensorIso_comp l (fst f g) d).symm.trans
      ((Iso.ext (eq_of_isEqUpTo h)).trans (mapTensorIso_fst_pairTensorIso e e' w).symm)
  · exact (mapTensorIso_comp l (snd f g) d).symm.trans
      ((Iso.ext (eq_of_isEqUpTo h')).trans (mapTensorIso_snd_pairTensorIso e e' w).symm)

end

end Smc

namespace HomBicategory

open CellClasses Smc

variable {C : Dicategory smc.{u, v}} {x x' x'' p p' p'' q q' q'' y y' r r' t t' : C.C₁.carrier}

/-- The source of a composite of isomorphisms with tensor products. -/
theorem isEqUpTo_hcompTensorIso_source (e : x ≅ p ⊗ q) (e' : x' ≅ p' ⊗ q') (e₁ e₂ e₃ w) :
    IsEqUpTo (mapTensorIso C.s₀ (hcompTensorIso e e' e₁ e₂ e₃ w)).hom
      (mapTensorIso C.s₀ e).hom := by
  let d := pairTensorIso (x := ⟨x, x', e₁⟩) (a := ⟨p, p', e₂⟩) (b := ⟨q, q', e₃⟩) e e' w
  have hd : mapTensorIso (fst C.t₀ C.s₀) d = e := mapTensorIso_fst_pairTensorIso ..
  exact (isEqUpTo_mapTensorIso_comp (W := C.H) C.hcomp_source d).trans
    (isEqUpTo_of_eq (congrArg (fun i => (mapTensorIso C.s₀ i).hom) hd))

/-- The target of a composite of isomorphisms with tensor products. -/
theorem isEqUpTo_hcompTensorIso_target (e : x ≅ p ⊗ q) (e' : x' ≅ p' ⊗ q') (e₁ e₂ e₃ w) :
    IsEqUpTo (mapTensorIso C.t₀ (hcompTensorIso e e' e₁ e₂ e₃ w)).hom
      (mapTensorIso C.t₀ e').hom := by
  let d := pairTensorIso (x := ⟨x, x', e₁⟩) (a := ⟨p, p', e₂⟩) (b := ⟨q, q', e₃⟩) e e' w
  have hd : mapTensorIso (snd C.t₀ C.s₀) d = e' := mapTensorIso_snd_pairTensorIso ..
  exact (isEqUpTo_mapTensorIso_comp (W := C.H) C.hcomp_target d).trans
    (isEqUpTo_of_eq (congrArg (fun i => (mapTensorIso C.t₀ i).hom) hd))

/-- Composites of squares with tensor products. -/
theorem mapH_comp_hcompTensorIso {e : x ≅ p ⊗ q} {e' : x' ≅ p' ⊗ q'} {f : y ≅ r ⊗ t}
    {f' : y' ≅ r' ⊗ t'} {α : x ⟶ y} {α' : x' ⟶ y'} {β : p ⟶ r} {β' : p' ⟶ r'} {γ : q ⟶ t}
    {γ' : q' ⟶ t'} (h : α ≫ f.hom = e.hom ≫ (β ⊗ₘ γ)) (h' : α' ≫ f'.hom = e'.hom ≫ (β' ⊗ₘ γ'))
    (wα : IsEqUpTo (C.t₀.toFunctor.map α) (C.s₀.toFunctor.map α'))
    (wβ : IsEqUpTo (C.t₀.toFunctor.map β) (C.s₀.toFunctor.map β'))
    (wγ : IsEqUpTo (C.t₀.toFunctor.map γ) (C.s₀.toFunctor.map γ')) (w w') :
    mapH α α' wα ≫ (hcompTensorIso f f' wα.right wβ.right wγ.right w').hom =
      (hcompTensorIso e e' wα.left wβ.left wγ.left w).hom ≫ (mapH β β' wβ ⊗ₘ mapH γ γ' wγ) :=
  mapTensorIso_naturality C.hcomp (pairTensorIso_naturality _ _ _ h h')

/-- Composites of isomorphisms between objects with one tensor product. -/
theorem mapH_comp_hcompTensorIso_self {e : x ≅ p ⊗ q} {e' : x' ≅ p' ⊗ q'} {f : y ≅ p ⊗ q}
    {f' : y' ≅ p' ⊗ q'} {α : x ⟶ y} {α' : x' ⟶ y'} (h : α ≫ f.hom = e.hom)
    (h' : α' ≫ f'.hom = e'.hom) (wα : IsEqUpTo (C.t₀.toFunctor.map α) (C.s₀.toFunctor.map α'))
    (hp hq w w') : mapH α α' wα ≫ (hcompTensorIso f f' wα.right hp hq w').hom =
      (hcompTensorIso e e' wα.left hp hq w).hom := by
  have hid {p p' : C.C₁.carrier} (hp : C.tgt₀ p = C.src₀ p') :
      IsEqUpTo (C.t₀.toFunctor.map (𝟙 p)) (C.s₀.toFunctor.map (𝟙 p')) := by
    simpa using isEqUpTo_id hp
  refine (mapH_comp_hcompTensorIso (β := 𝟙 p) (β' := 𝟙 p') (γ := 𝟙 q) (γ' := 𝟙 q')
    (by simpa using h) (by simpa using h') wα (hid hp) (hid hq) w w').trans ?_
  have e₁ : mapH (𝟙 p) (𝟙 p') (hid hp) = 𝟙 (C.compH p p' hp) := C.hcomp.toFunctor.map_id _
  have e₂ : mapH (𝟙 q) (𝟙 q') (hid hq) = 𝟙 (C.compH q q' hq) := C.hcomp.toFunctor.map_id _
  rw [e₁, e₂, id_tensorHom_id]
  exact Category.comp_id _

/-- The associator of composition is compatible with tensor products. -/
theorem hassoc_comp_hcompTensorIso (e : x ≅ p ⊗ q) (e' : x' ≅ p' ⊗ q') (e'' : x'' ≅ p'' ⊗ q'')
    (hx : C.tgt₀ x = C.src₀ x') (hp : C.tgt₀ p = C.src₀ p') (hq : C.tgt₀ q = C.src₀ q')
    (hx' : C.tgt₀ x' = C.src₀ x'') (hp' : C.tgt₀ p' = C.src₀ p'') (hq' : C.tgt₀ q' = C.src₀ q'')
    (w : IsEqUpTo (mapTensorIso C.t₀ e).hom (mapTensorIso C.s₀ e').hom)
    (w' : IsEqUpTo (mapTensorIso C.t₀ e').hom (mapTensorIso C.s₀ e'').hom)
    (h₁ h₂ h₃ v h₄ h₅ h₆ v') :
    (C.hassoc x x' x'' hx hx').hom ≫
        (hcompTensorIso e (hcompTensorIso e' e'' hx' hp' hq' w') h₁ h₂ h₃ v).hom =
      (hcompTensorIso (hcompTensorIso e e' hx hp hq w) e'' h₄ h₅ h₆ v').hom ≫
        ((C.hassoc p p' p'' hp hp').hom ⊗ₘ (C.hassoc q q' q'' hq hq').hom) := by
  let d := pairTensorIso (x := ⟨x, x', hx⟩) (a := ⟨p, p', hp⟩) (b := ⟨q, q', hq⟩) e e' w
  have hd₁ : mapTensorIso (fst C.t₀ C.s₀) d = e := mapTensorIso_fst_pairTensorIso ..
  have hd₂ : mapTensorIso (snd C.t₀ C.s₀) d = e' := mapTensorIso_snd_pairTensorIso ..
  have vd : IsEqUpTo (mapTensorIso (snd C.t₀ C.s₀ ≫ C.t₀) d).hom (mapTensorIso C.s₀ e'').hom :=
    (isEqUpTo_mapTensorIso_of_eq_comp rfl hd₂).trans w'
  let t := pairTensorIso (f := snd C.t₀ C.s₀ ≫ C.t₀) (g := C.s₀) (x := ⟨⟨x, x', hx⟩, x'', hx'⟩)
    (a := ⟨⟨p, p', hp⟩, p'', hp'⟩) (b := ⟨⟨q, q', hq⟩, q'', hq'⟩) d e'' vd
  have ht₁ : mapTensorIso (fst (snd C.t₀ C.s₀ ≫ C.t₀) C.s₀) t = d :=
    mapTensorIso_fst_pairTensorIso ..
  have ht₂ : mapTensorIso (snd (snd C.t₀ C.s₀ ≫ C.t₀) C.s₀) t = e'' :=
    mapTensorIso_snd_pairTensorIso ..
  have hl : mapTensorIso C.hassocSrc t =
      hcompTensorIso (hcompTensorIso e e' hx hp hq w) e'' h₄ h₅ h₆ v' := by
    refine (mapTensorIso_comp (W := C.H₃) _ C.hcomp t).trans (congrArg (mapTensorIso C.hcomp) ?_)
    exact mapTensorIso_eq_pairTensorIso (W := C.H₃) t
      (isEqUpTo_mapTensorIso_of_eq_comp (W := C.H₃) (lift_fst ..) ht₁)
      (isEqUpTo_mapTensorIso_of_eq (W := C.H₃) (lift_snd ..) ht₂) v'
  have hr : mapTensorIso C.hassocTgt t =
      hcompTensorIso e (hcompTensorIso e' e'' hx' hp' hq' w') h₁ h₂ h₃ v := by
    refine (mapTensorIso_comp (W := C.H₃) _ C.hcomp t).trans (congrArg (mapTensorIso C.hcomp) ?_)
    refine mapTensorIso_eq_pairTensorIso (W := C.H₃) t
      ((isEqUpTo_mapTensorIso_of_eq_comp (W := C.H₃) (lift_fst ..) ht₁).trans
        (isEqUpTo_of_eq (congrArg (·.hom) hd₁)))
      (isEqUpTo_mapTensorIso_of_eq_comp (W := C.H₃) (lift_snd ..) ?_) v
    exact mapTensorIso_eq_pairTensorIso (W := C.H₃) t
      ((isEqUpTo_mapTensorIso_of_eq_comp (W := C.H₃) (lift_fst ..) ht₁).trans
        (isEqUpTo_of_eq (congrArg (·.hom) hd₂)))
      (isEqUpTo_mapTensorIso_of_eq (W := C.H₃) (lift_snd ..) ht₂) w'
  have := mapTensorIso_isTwoIso C.hassoc_isTwoIso t
  exact (congrArg (fun i => _ ≫ i.hom) hr).symm.trans
    (this.trans (congrArg (fun i => i.hom ≫ _) hl))

end HomBicategory

end StatementNotions
