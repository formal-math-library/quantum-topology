import Canon.Other.Proofs.Lemmas.Category.Bicategory.Square.Transport
import Mathlib.CategoryTheory.Bicategory.Functor.Pseudofunctor

/-!
# 2-cells over an object

For 1-morphisms `P` and `Q` to a common target, a 1-morphism `f` lies over it along an invertible
2-cell `f ≫ Q ≅ P`. Such cells compose and pass to inverses and along pseudofunctors. A 2-cell
between 1-morphisms over the target lies over it when the two cells agree along it: this is
stable under composition and whiskering, and whiskering with an invertible 1-morphism reflects it.

## Main definitions

* `BicatOver.comp`, `BicatOver.inv`, `BicatOver.postComp`, `BicatOver.map`: cells over an object.
* `BicatOver.IsOver η r s`: the 2-cell `η` lies over the target.
-/

universe w v u

namespace Canon.BicatOver

open CategoryTheory Bicategory

variable {B : Type u} [Bicategory.{w, v} B] {a b c d t t' : B} {P : a ⟶ t} {Q : b ⟶ t}
  {R : c ⟶ t} {S : d ⟶ t}

/-- A composite lies over the target along the cells of its factors. -/
abbrev comp {f : a ⟶ b} {g : b ⟶ c} (r : f ≫ Q ≅ P) (s : g ≫ R ≅ Q) : (f ≫ g) ≫ R ≅ P :=
  α_ f g R ≪≫ whiskerLeftIso f s ≪≫ r

/-- An inverse of a 1-morphism over the target lies over it. -/
abbrev inv {f : a ⟶ b} {g : b ⟶ a} (i : WeakInverse f g) (r : f ≫ Q ≅ P) : g ≫ P ≅ Q :=
  whiskerLeftIso g r.symm ≪≫ (α_ g f Q).symm ≪≫ whiskerRightIso i.counit Q ≪≫ λ_ Q

/-- The target is moved along a 1-morphism. -/
abbrev postComp {f : a ⟶ b} (r : f ≫ Q ≅ P) (K : t ⟶ t') : f ≫ Q ≫ K ≅ P ≫ K :=
  (α_ f Q K).symm ≪≫ whiskerRightIso r K

/-- The cell of the image under a pseudofunctor. -/
abbrev map {C : Type*} [Bicategory C] (F : B ⥤ᵖ C) {f : a ⟶ b} (r : f ≫ Q ≅ P) :
    F.map f ≫ F.map Q ≅ F.map P :=
  (F.mapComp f Q).symm ≪≫ F.map₂Iso r

/-- A 2-cell lies over the target when the cells of its source and target agree along it. -/
def IsOver {f f' : a ⟶ b} (η : f ⟶ f') (r : f ≫ Q ≅ P) (s : f' ≫ Q ≅ P) : Prop :=
  η ▷ Q ≫ s.hom = r.hom

variable {f f' f'' : a ⟶ b} {r : f ≫ Q ≅ P} {s : f' ≫ Q ≅ P} {z : f'' ≫ Q ≅ P}

/-- An identity lies over the target. -/
theorem isOver_refl (r : f ≫ Q ≅ P) : IsOver (𝟙 f) r r := by
  simp [IsOver]

/-- Lying over the target composes. -/
theorem IsOver.trans {η : f ⟶ f'} {θ : f' ⟶ f''} (h : IsOver η r s) (h' : IsOver θ s z) :
    IsOver (η ≫ θ) r z := by
  simp only [IsOver] at h h' ⊢
  rw [comp_whiskerRight, Category.assoc, h', h]

/-- An invertible 2-cell over the target has its inverse over it. -/
theorem IsOver.inv_cells {η : f ≅ f'} (h : IsOver η.hom r s) : IsOver η.inv s r := by
  simp only [IsOver] at h ⊢
  rw [← h, inv_hom_whiskerRight_assoc]

/-- An invertible 2-cell over the target whose inverse is over it. -/
theorem IsOver.of_inv {η : f ≅ f'} (h : IsOver η.inv s r) : IsOver η.hom r s := by
  simp only [IsOver] at h ⊢
  rw [← h, hom_inv_whiskerRight_assoc]

/-- Whiskering in front keeps a 2-cell over the target. -/
theorem IsOver.whiskerLeft {O : d ⟶ t} {e : d ⟶ a} (r₀ : e ≫ P ≅ O) {η : f ⟶ f'}
    (h : IsOver η r s) : IsOver (e ◁ η) (comp r₀ r) (comp r₀ s) := by
  simp only [IsOver] at h ⊢
  simp only [Iso.trans_hom, whiskerLeftIso_hom, whisker_assoc, Category.assoc,
    Iso.inv_hom_id_assoc]
  rw [← whiskerLeft_comp_assoc, h]

/-- Whiskering behind keeps a 2-cell over the target. -/
theorem IsOver.whiskerRight {g : b ⟶ c} (r₀ : g ≫ R ≅ Q) {η : f ⟶ f'} (h : IsOver η r s) :
    IsOver (η ▷ g) (comp r r₀) (comp s r₀) := by
  simp only [IsOver] at h ⊢
  simp only [Iso.trans_hom, whiskerLeftIso_hom, ← h]
  rw [whisker_exchange_assoc]
  simp

/-- The associator lies over the target. -/
theorem isOver_associator {g : b ⟶ c} {h : c ⟶ d} (r : f ≫ Q ≅ P) (s : g ≫ R ≅ Q)
    (z : h ≫ S ≅ R) : IsOver (α_ f g h).hom (comp (comp r s) z) (comp r (comp s z)) := by
  simp only [IsOver, Iso.trans_hom, whiskerLeftIso_hom]
  bicategory

/-- An identity in front is omitted over the target. -/
theorem isOver_leftUnitor (r : f ≫ Q ≅ P) : IsOver (λ_ f).hom (comp (λ_ P) r) r := by
  simp only [IsOver, Iso.trans_hom, whiskerLeftIso_hom]
  bicategory

/-- An identity behind is omitted over the target. -/
theorem isOver_rightUnitor (r : f ≫ Q ≅ P) : IsOver (ρ_ f).hom (comp r (λ_ Q)) r := by
  simp only [IsOver, Iso.trans_hom, whiskerLeftIso_hom]
  bicategory

/-- The counit of an inverse lies over the target. -/
theorem isOver_counit {g : b ⟶ a} (i : WeakInverse f g) (r : f ≫ Q ≅ P) :
    IsOver i.counit.hom (comp (inv i r) r) (λ_ Q) := by
  simp only [IsOver, Iso.trans_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.symm_hom,
    whiskerLeft_hom_inv_assoc, Iso.hom_inv_id_assoc]

/-- The unit of an inverse satisfying the triangle identity lies over the target. -/
theorem isOver_unit {g : b ⟶ a} (i : WeakInverse f g) (r : f ≫ Q ≅ P)
    (hi : i.unit.inv ▷ f ≫ (λ_ f).hom = (α_ f g f).hom ≫ f ◁ i.counit.hom ≫ (ρ_ f).hom) :
    IsOver i.unit.inv (comp r (inv i r)) (λ_ P) := by
  simp only [IsOver, Iso.trans_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.symm_hom]
  calc
    _ = 𝟙 _ ⊗≫ i.unit.inv ▷ P ⊗≫ r.inv ⊗≫ r.hom := by simp [bicategoricalComp]
    _ = 𝟙 _ ⊗≫ (i.unit.inv ▷ P ≫ 𝟙 a ◁ r.inv) ⊗≫ r.hom := by bicategory
    _ = 𝟙 _ ⊗≫ (f ≫ g) ◁ r.inv ⊗≫ (i.unit.inv ▷ f ≫ (λ_ f).hom) ▷ Q ⊗≫ r.hom := by
      rw [← whisker_exchange]; bicategory
    _ = _ := by rw [hi]; bicategory

/-- Moving the target keeps a 2-cell over it. -/
theorem IsOver.postComp {η : f ⟶ f'} (h : IsOver η r s) (K : t ⟶ t') :
    IsOver η (BicatOver.postComp r K) (BicatOver.postComp s K) := by
  simp only [IsOver] at h ⊢
  simp only [Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom, ← h]
  simp

/-- The target moved along an invertible 1-morphism reflects lying over it. -/
theorem IsOver.of_postComp {η : f ⟶ f'} {K : t ⟶ t'} {K' : t' ⟶ t} (i : WeakInverse K K')
    (h : IsOver η (BicatOver.postComp r K) (BicatOver.postComp s K)) : IsOver η r s := by
  simp only [IsOver] at h ⊢
  refine whiskerRight_injective_of_iso i.unit.symm ?_
  rw [← cancel_epi (α_ f Q K).inv]
  simpa using h

/-- Whiskering in front by an invertible 1-morphism reflects lying over the target. -/
theorem IsOver.of_whiskerLeft {O : d ⟶ t} {e : d ⟶ a} {e' : a ⟶ d} (i : WeakInverse e e')
    {r₀ : e ≫ P ≅ O} {η : f ⟶ f'} (h : IsOver (e ◁ η) (comp r₀ r) (comp r₀ s)) : IsOver η r s := by
  simp only [IsOver] at h ⊢
  refine whiskerLeft_injective_of_iso i.counit ?_
  rw [← cancel_epi (α_ e f Q).hom, ← cancel_mono r₀.hom]
  simpa using h

/-- Whiskering behind reflects lying over the target. -/
theorem IsOver.of_whiskerRight {g : b ⟶ c} {r₀ : g ≫ R ≅ Q} {η : f ⟶ f'}
    (h : IsOver (η ▷ g) (comp r r₀) (comp s r₀)) : IsOver η r s := by
  simp only [IsOver] at h ⊢
  rw [← cancel_epi (f ◁ r₀.hom), ← cancel_epi (α_ f g R).hom]
  simp only [Iso.trans_hom, whiskerLeftIso_hom] at h
  rw [← h, whisker_exchange_assoc]
  simp

/-- At most one 2-cell lies over the target through an invertible 1-morphism. -/
theorem IsOver.unique {Q' : t ⟶ b} (i : WeakInverse Q Q') {η θ : f ⟶ f'} (h : IsOver η r s)
    (h' : IsOver θ r s) : η = θ := by
  exact whiskerRight_injective_of_iso i.unit.symm ((cancel_mono s.hom).1 (Eq.trans h (Eq.symm h')))

/-- A pseudofunctor keeps a 2-cell over the target. -/
theorem IsOver.map {C : Type*} [Bicategory C] (F : B ⥤ᵖ C) {η : f ⟶ f'} (h : IsOver η r s) :
    IsOver (F.map₂ η) (BicatOver.map F r) (BicatOver.map F s) := by
  simp only [IsOver] at h ⊢
  simp only [Iso.trans_hom, Iso.symm_hom, PrelaxFunctor.map₂Iso_hom, ← h]
  simp

/-- The comparison of a pseudofunctor with composites lies over the target. -/
theorem isOver_mapComp {C : Type*} [Bicategory C] (F : B ⥤ᵖ C) {g : b ⟶ c} (r : f ≫ Q ≅ P)
    (s : g ≫ R ≅ Q) :
    IsOver (F.mapComp f g).hom (map F (comp r s)) (comp (map F r) (map F s)) := by
  simp only [IsOver, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, PrelaxFunctor.map₂Iso_hom,
    whiskerLeft_comp, PrelaxFunctor.map₂_comp, F.map₂_associator, F.map₂_whisker_left,
    Category.assoc]
  simp

/-- The comparison of a pseudofunctor with identities lies over the target. -/
theorem isOver_mapId {C : Type*} [Bicategory C] (F : B ⥤ᵖ C) (P : a ⟶ t) :
    IsOver (F.mapId a).hom (map F (λ_ P)) (λ_ (F.map P)) := by
  simp only [IsOver, Iso.trans_hom, Iso.symm_hom, PrelaxFunctor.map₂Iso_hom,
    F.map₂_left_unitor]
  simp

section Conjugate

variable {Q' : b ⟶ t} {P' : a ⟶ t}

/-- The cell with its two 1-morphisms to the target changed along invertible 2-cells. -/
abbrev conj (p : P ≅ P') (q : Q ≅ Q') (r : f ≫ Q ≅ P) : f ≫ Q' ≅ P' :=
  whiskerLeftIso f q.symm ≪≫ r ≪≫ p

/-- Changing the 1-morphisms to the target keeps a 2-cell over it. -/
theorem IsOver.conj (p : P ≅ P') (q : Q ≅ Q') {η : f ⟶ f'} (h : IsOver η r s) :
    IsOver η (BicatOver.conj p q r) (BicatOver.conj p q s) := by
  simp only [IsOver] at h ⊢
  simp only [Iso.trans_hom, whiskerLeftIso_hom, Iso.symm_hom, ← h, Category.assoc]
  rw [whisker_exchange_assoc]

/-- A 2-cell is over the target when it is after changing the 1-morphisms to the target. -/
theorem IsOver.of_conj {p : P ≅ P'} {q : Q ≅ Q'} {η : f ⟶ f'}
    (h : IsOver η (BicatOver.conj p q r) (BicatOver.conj p q s)) : IsOver η r s := by
  have h' := h.conj p.symm q.symm
  simpa [IsOver] using h'

/-- Changed cells compose to the changed composite. -/
theorem comp_conj {R' : c ⟶ t} {g : b ⟶ c} (p : P ≅ P') (q : Q ≅ Q') (z : R ≅ R')
    (r : f ≫ Q ≅ P) (r' : g ≫ R ≅ Q) :
    comp (BicatOver.conj p q r) (BicatOver.conj q z r') =
      BicatOver.conj p z (comp r r') := by
  ext
  simp

/-- A composite with its target moved is the composite of the moved cells. -/
theorem postComp_comp {g : b ⟶ c} (r : f ≫ Q ≅ P) (r' : g ≫ R ≅ Q) (K : t ⟶ t') :
    BicatOver.postComp (comp r r') K = comp (BicatOver.postComp r K) (BicatOver.postComp r' K) := by
  ext
  simp

/-- The target moved twice is moved along the composite. -/
theorem postComp_postComp {t'' : B} (r : f ≫ Q ≅ P) (K : t ⟶ t') (K' : t' ⟶ t'') :
    BicatOver.postComp (BicatOver.postComp r K) K' =
      BicatOver.conj (α_ P K K').symm (α_ Q K K').symm (BicatOver.postComp r (K ≫ K')) := by
  ext
  simp only [Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom, whiskerLeftIso_hom, Iso.symm_inv,
    comp_whiskerRight]
  bicategory

/-- The image of a cell with its target moved. -/
theorem map_postComp {C : Type*} [Bicategory C] (F : B ⥤ᵖ C) (r : f ≫ Q ≅ P) (K : t ⟶ t') :
    map F (BicatOver.postComp r K) =
      BicatOver.conj (F.mapComp P K).symm (F.mapComp Q K).symm
        (BicatOver.postComp (map F r) (F.map K)) := by
  ext
  simp only [Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom, whiskerLeftIso_hom, Iso.symm_inv,
    PrelaxFunctor.map₂Iso_hom, F.map₂_comp, F.map₂_whisker_right, BicatSquare.map₂_associator_inv,
    comp_whiskerRight, Category.assoc, Iso.inv_hom_id_assoc]

/-- A pseudofunctor injective on 2-cells reflects lying over the target. -/
theorem IsOver.of_map {C : Type*} [Bicategory C] (F : B ⥤ᵖ C) {η : f ⟶ f'}
    (hF : ∀ {u v : f ≫ Q ⟶ P}, F.map₂ u = F.map₂ v → u = v)
    (h : IsOver (F.map₂ η) (BicatOver.map F r) (BicatOver.map F s)) : IsOver η r s := by
  simp only [IsOver] at h ⊢
  refine hF ?_
  rw [← cancel_epi (F.mapComp f Q).inv]
  simpa using h

end Conjugate

/-- When a composite and its second factor lie over the target, so does the first. -/
theorem IsOver.of_trans_right {η : f ⟶ f'} {θ : f' ⟶ f''} (h : IsOver (η ≫ θ) r z)
    (h' : IsOver θ s z) : IsOver η r s := by
  simp only [IsOver] at h h' ⊢
  rw [← h', ← h, comp_whiskerRight, Category.assoc]

/-- When a composite and its invertible first factor lie over the target, so does the second. -/
theorem IsOver.of_trans_left {η : f ⟶ f'} [IsIso η] {θ : f' ⟶ f''} (h : IsOver (η ≫ θ) r z)
    (h' : IsOver η r s) : IsOver θ s z := by
  simp only [IsOver] at h h' ⊢
  rw [← cancel_epi (η ▷ Q), h', ← h, comp_whiskerRight, Category.assoc]

/-- A square between composites lies over the target when it agrees with a 2-cell between its
other two sides which does. -/
theorem isOver_of_isCompatible {u u' : a ⟶ b} {v v' : c ⟶ d} {g : b ⟶ d} {e : a ⟶ c}
    {s : BicatSquare u v e g} {s' : BicatSquare u' v' e g} {η : u ≅ u'} {η' : v ≅ v'}
    (h : BicatSquare.IsCompatible s s' η η') :
    IsOver η.hom s.symm (s'.symm ≪≫ whiskerLeftIso e η'.symm) := by
  simp only [BicatSquare.IsCompatible] at h
  simp only [IsOver, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom]
  rw [← cancel_epi s.hom, Iso.hom_inv_id, ← reassoc_of% h,
    Iso.hom_inv_id_assoc, whiskerLeft_hom_inv]

/-- A change of the first 1-morphism to the target passes to the first cell of a composite. -/
theorem comp_trans {g : b ⟶ c} {P' : a ⟶ t} (r : f ≫ Q ≅ P) (r' : g ≫ R ≅ Q) (e : P ≅ P') :
    comp r r' ≪≫ e = comp (r ≪≫ e) r' := by
  ext
  simp

/-- A square which respects composites lies over the target of the squares of its factors. -/
theorem isOver_square {p q p' q' x x' : B} {αp : p ⟶ p'} {αq : q ⟶ q'} {αx : x ⟶ x'}
    {Fh : p ⟶ q} {Gh : p' ⟶ q'} {FX : q ⟶ x} {GX : q' ⟶ x'} {FY : p ⟶ x} {GY : p' ⟶ x'}
    {S : BicatSquare αp αq Fh Gh} {T : BicatSquare αq αx FX GX} {W : BicatSquare αp αx FY GY}
    {mF : Fh ≫ FX ≅ FY} {mG : Gh ≫ GX ≅ GY}
    (h : BicatSquare.IsNatural (BicatSquare.comp S T) W mF.hom mG.hom) :
    IsOver S.hom (comp (BicatOver.postComp mF αx) T.symm) (comp W.symm mG) := by
  simp only [BicatSquare.IsNatural, Iso.trans_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
    Iso.symm_hom, Category.assoc] at h
  simp only [IsOver, Iso.trans_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.symm_hom]
  rw [← cancel_mono W.hom, ← cancel_epi (α_ Fh αq GX).inv]
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id, h]
  simp

/-- A pasting of two squares, transposed, is a composite of cells over the target. -/
theorem paste_symm_eq {p p' q q' x x' : B} {u : p ⟶ q} {v : p' ⟶ q'} {u' : q ⟶ x} {v' : q' ⟶ x'}
    {e : p ⟶ p'} {g : q ⟶ q'} {k : x ⟶ x'} (s : BicatSquare u v e g)
    (s' : BicatSquare u' v' g k) :
    (BicatSquare.paste s s').symm =
      comp (BicatOver.postComp s.symm v' ≪≫ α_ e v v') s'.symm := by
  ext
  simp

/-- An invertible 2-cell lies over the target when the cell of its target is carried back along
it. -/
theorem isOver_whiskerRight_symm {η : f ≅ f'} (r : f ≫ Q ≅ P) :
    IsOver η.hom r (whiskerRightIso η.symm Q ≪≫ r) := by
  simp [IsOver]

/-- The cell of the target of an invertible 2-cell over the object is determined. -/
theorem IsOver.eq_trans {η : f ≅ f'} (h : IsOver η.hom r s) :
    s = whiskerRightIso η.symm Q ≪≫ r := by
  simp only [IsOver] at h
  ext
  simp [← h]

/-- Nothing is changed along identities. -/
theorem conj_refl (r : f ≫ Q ≅ P) : BicatOver.conj (Iso.refl P) (Iso.refl Q) r = r := by
  ext
  simp

/-- A change of the first 1-morphism to the target is a composite. -/
theorem conj_trans {P' : a ⟶ t} (r : f ≫ Q ≅ P) (p : P ≅ P') :
    r = BicatOver.conj p.symm (Iso.refl Q) (r ≪≫ p) := by
  ext
  simp

/-- The target moved twice is moved along a 1-morphism isomorphic to the composite. -/
theorem postComp_postComp_iso {t'' : B} (r : f ≫ Q ≅ P) (K : t ⟶ t') (K' : t' ⟶ t'')
    {K'' : t ⟶ t''} (e : K ≫ K' ≅ K'') :
    BicatOver.conj (α_ P K K' ≪≫ whiskerLeftIso P e) (α_ Q K K' ≪≫ whiskerLeftIso Q e)
        (BicatOver.postComp (BicatOver.postComp r K) K') = BicatOver.postComp r K'' := by
  ext
  simp only [Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom, whiskerLeftIso_hom, Iso.trans_inv,
    whiskerLeftIso_inv]
  calc
    _ = 𝟙 _ ⊗≫ ((f ≫ Q) ◁ e.inv ≫ r.hom ▷ (K ≫ K')) ⊗≫ P ◁ e.hom := by bicategory
    _ = 𝟙 _ ⊗≫ r.hom ▷ K'' ⊗≫ P ◁ (e.inv ≫ e.hom) := by rw [whisker_exchange]; bicategory
    _ = _ := by rw [Iso.inv_hom_id]; bicategory

/-- A moved cell whose 1-morphism to the target is a composite. -/
theorem postComp_split {P₁ : a ⟶ d} {P₂ : d ⟶ t} (r : f ≫ Q ≅ P) (e : P₁ ≫ P₂ ≅ P)
    (K : t ⟶ t') :
    BicatOver.postComp r K =
      BicatOver.conj ((α_ P₁ P₂ K).symm ≪≫ whiskerRightIso e K) (Iso.refl _)
        (BicatOver.postComp (r ≪≫ e.symm) K ≪≫ α_ P₁ P₂ K) := by
  ext
  simp

/-- Only the first 1-morphism to the target is changed. -/
theorem conj_left {P' : a ⟶ t} (r : f ≫ Q ≅ P) (e : P ≅ P') :
    BicatOver.conj e (Iso.refl Q) r = r ≪≫ e := by
  ext
  simp

/-- A change of the first 1-morphism commutes with whiskering. -/
theorem whiskerRight_conj {P' : a ⟶ t} (r : f ≫ Q ≅ P) (e : P ≅ P') (η : f' ≅ f) :
    whiskerRightIso η Q ≪≫ BicatOver.conj e (Iso.refl Q) r =
      BicatOver.conj e (Iso.refl Q) (whiskerRightIso η Q ≪≫ r) := by
  ext
  simp

/-- A change of the first 1-morphism to the target moves from one cell to the other. -/
theorem IsOver.trans_iso_symm {P' : a ⟶ t} {η : f ⟶ f'} {z : f' ≫ Q ≅ P'} {e : P ≅ P'}
    (h : IsOver η r (z ≪≫ e.symm)) : IsOver η (r ≪≫ e) z := by
  simp only [IsOver, Iso.trans_hom, Iso.symm_hom, ← Category.assoc, Iso.comp_inv_eq] at h ⊢
  exact h

/-- Lying over the target is kept when both cells are changed along one of the first
1-morphisms to it. -/
theorem IsOver.trans_iso {P' : a ⟶ t} {η : f ⟶ f'} (h : IsOver η r s) (e : P ≅ P') :
    IsOver η (r ≪≫ e) (s ≪≫ e) := by
  simp only [IsOver] at h ⊢
  simp [← h]

/-- Lying over the target is reflected when both cells are changed along one of the first
1-morphisms to it. -/
theorem IsOver.of_trans_iso {P' : a ⟶ t} {η : f ⟶ f'} {e : P ≅ P'}
    (h : IsOver η (r ≪≫ e) (s ≪≫ e)) : IsOver η r s := by
  simp only [IsOver, Iso.trans_hom, ← Category.assoc, cancel_mono] at h
  exact h

/-- A moved cell whose second 1-morphism to the target is changed. -/
theorem postComp_conj_right {Q' : b ⟶ t} {d : B} {P₁ : a ⟶ d} {P₂ : d ⟶ t}
    (r : f ≫ Q ≅ P₁ ≫ P₂) (q : Q ≅ Q') (K : t ⟶ t') :
    BicatOver.postComp (BicatOver.conj (Iso.refl _) q r) K ≪≫ α_ P₁ P₂ K =
      BicatOver.conj (Iso.refl _) (whiskerRightIso q K)
        (BicatOver.postComp r K ≪≫ α_ P₁ P₂ K) := by
  ext
  simp

/-- A change behind a composite moves to its first 1-morphism to the target. -/
theorem comp_postComp_whiskerLeft {g : b ⟶ c} {R : c ⟶ t'} (r : f ≫ Q ≅ P) {K K' : t ⟶ t'}
    (ρ : K ≅ K') (s : g ≫ R ≅ Q ≫ K) :
    comp (BicatOver.postComp r K') (s ≪≫ whiskerLeftIso Q ρ) =
      comp (BicatOver.postComp r K) s ≪≫ whiskerLeftIso P ρ := by
  ext
  simp [← whisker_exchange]

section Prefix

variable {m m' n n' : B} {f₁ : a ⟶ m} {f₂ : m ⟶ b} {g₁ : a ⟶ m'} {g₂ : m' ⟶ b} {h : b ⟶ c}
  {Q₁ : m ⟶ t} {Q₁' : m' ⟶ t} {r₁ : f₁ ≫ Q₁ ≅ P} {s₁ : g₁ ≫ Q₁' ≅ P}

/-- A 2-cell between composites of two, in front of a further 1-morphism. -/
theorem IsOver.prefix₂₂ {r₂ : f₂ ≫ Q ≅ Q₁} {s₂ : g₂ ≫ Q ≅ Q₁'} {η : f₁ ≫ f₂ ⟶ g₁ ≫ g₂}
    (hη : IsOver η (comp r₁ r₂) (comp s₁ s₂)) (w : h ≫ R ≅ Q) :
    IsOver ((α_ f₁ f₂ h).inv ≫ η ▷ h ≫ (α_ g₁ g₂ h).hom)
      (comp r₁ (comp r₂ w)) (comp s₁ (comp s₂ w)) :=
  (isOver_associator r₁ r₂ w).inv_cells.trans
    ((hη.whiskerRight w).trans (isOver_associator s₁ s₂ w))

/-- A 2-cell from a composite of three to one of two, in front of a further 1-morphism. -/
theorem IsOver.prefix₃₂ {e₂ : m ⟶ n} {e₃ : n ⟶ b} {Q₂ : n ⟶ t} {r₂ : e₂ ≫ Q₂ ≅ Q₁}
    {r₃ : e₃ ≫ Q ≅ Q₂} {s₂ : g₂ ≫ Q ≅ Q₁'} {η : f₁ ≫ e₂ ≫ e₃ ⟶ g₁ ≫ g₂}
    (hη : IsOver η (comp r₁ (comp r₂ r₃)) (comp s₁ s₂)) (w : h ≫ R ≅ Q) :
    IsOver (f₁ ◁ (α_ e₂ e₃ h).inv ≫ (α_ f₁ (e₂ ≫ e₃) h).inv ≫ η ▷ h ≫ (α_ g₁ g₂ h).hom)
      (comp r₁ (comp r₂ (comp r₃ w))) (comp s₁ (comp s₂ w)) :=
  ((isOver_associator r₂ r₃ w).inv_cells.whiskerLeft r₁).trans (hη.prefix₂₂ w)

/-- A 2-cell from a composite of two to one of three, in front of a further 1-morphism. -/
theorem IsOver.prefix₂₃ {e₂ : m' ⟶ n'} {e₃ : n' ⟶ b} {Q₂' : n' ⟶ t} {r₂ : f₂ ≫ Q ≅ Q₁}
    {s₂ : e₂ ≫ Q₂' ≅ Q₁'} {s₃ : e₃ ≫ Q ≅ Q₂'} {η : f₁ ≫ f₂ ⟶ g₁ ≫ e₂ ≫ e₃}
    (hη : IsOver η (comp r₁ r₂) (comp s₁ (comp s₂ s₃))) (w : h ≫ R ≅ Q) :
    IsOver (((α_ f₁ f₂ h).inv ≫ η ▷ h ≫ (α_ g₁ (e₂ ≫ e₃) h).hom) ≫ g₁ ◁ (α_ e₂ e₃ h).hom)
      (comp r₁ (comp r₂ w)) (comp s₁ (comp s₂ (comp s₃ w))) :=
  (hη.prefix₂₂ w).trans ((isOver_associator s₂ s₃ w).whiskerLeft s₁)

/-- A 2-cell between composites of three, in front of a further 1-morphism. -/
theorem IsOver.prefix₃₃ {e₂ : m ⟶ n} {e₃ : n ⟶ b} {e₂' : m' ⟶ n'} {e₃' : n' ⟶ b}
    {Q₂ : n ⟶ t} {Q₂' : n' ⟶ t} {r₂ : e₂ ≫ Q₂ ≅ Q₁} {r₃ : e₃ ≫ Q ≅ Q₂}
    {s₂ : e₂' ≫ Q₂' ≅ Q₁'} {s₃ : e₃' ≫ Q ≅ Q₂'} {η : f₁ ≫ e₂ ≫ e₃ ⟶ g₁ ≫ e₂' ≫ e₃'}
    (hη : IsOver η (comp r₁ (comp r₂ r₃)) (comp s₁ (comp s₂ s₃))) (w : h ≫ R ≅ Q) :
    IsOver ((f₁ ◁ (α_ e₂ e₃ h).inv ≫ (α_ f₁ (e₂ ≫ e₃) h).inv ≫ η ▷ h ≫
        (α_ g₁ (e₂' ≫ e₃') h).hom) ≫ g₁ ◁ (α_ e₂' e₃' h).hom)
      (comp r₁ (comp r₂ (comp r₃ w))) (comp s₁ (comp s₂ (comp s₃ w))) :=
  (hη.prefix₃₂ w).trans ((isOver_associator s₂ s₃ w).whiskerLeft s₁)

end Prefix

end Canon.BicatOver
