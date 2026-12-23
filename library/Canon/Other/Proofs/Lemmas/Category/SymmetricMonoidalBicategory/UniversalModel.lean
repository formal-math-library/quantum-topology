import Canon.Other.Proofs.Category.SymmetricMonoidalBicategory.Free

/-!
# The universal model of a presentation

The generators of a presentation `P`, read in a bicategory of classes of paragraphs, form a model
of `P`. The value of a word is the word. The value of a sentence is the sentence with the formal
inverses of identities and of braidings replaced by identities and braidings, and a member of the
family gives the value of a paragraph in this model the value of the paragraph.

Consequently, paragraphs with equal values in all small models have equal values in all models,
in any universes, and a model gives each 2-morphism of the presented bicategory a value.
-/

namespace Canon

open CategoryTheory Bicategory CategoryTheory.Prod

universe u i t v w

namespace SymmetricMonoidalPresentation

open SymmetricMonoidalComputad SymmetricMonoidalBicategoryData

section Congruence

/-! ### Operations on equal data -/

/-- A family indexed by an object takes equal values at equal objects. -/
theorem congr_obj₁ {M : Type t} {α : M → Sort*} (F : ∀ x, α x) {x x' : M} (hx : x = x') :
    HEq (F x) (F x') := by
  subst hx; rfl

/-- A family indexed by two objects takes equal values at equal objects. -/
theorem congr_obj₂ {M : Type t} {α : M → M → Sort*} (F : ∀ x y, α x y) {x x' y y' : M} (hx : x = x')
    (hy : y = y') : HEq (F x y) (F x' y') := by
  subst hx hy; rfl

/-- A family indexed by three objects takes equal values at equal objects. -/
theorem congr_obj₃ {M : Type t} {α : M → M → M → Sort*} (F : ∀ x y z, α x y z) {x x' y y' z z' : M}
    (hx : x = x') (hy : y = y') (hz : z = z') : HEq (F x y z) (F x' y' z') := by
  subst hx hy hz; rfl

/-- A family indexed by four objects takes equal values at equal objects. -/
theorem congr_obj₄ {M : Type t} {α : M → M → M → M → Sort*} (F : ∀ x y z w, α x y z w)
    {x x' y y' z z' p p' : M} (hx : x = x') (hy : y = y') (hz : z = z') (hp : p = p') :
    HEq (F x y z p) (F x' y' z' p') := by
  subst hx hy hz hp; rfl

variable {M : Type t} [Bicategory.{w, v} M]

/-- Composition respects heterogeneous equality. -/
theorem comp_heq {a a' b b' c c' : M} {f : a ⟶ b} {f' : a' ⟶ b'} {g : b ⟶ c}
    {g' : b' ⟶ c'} (ha : a = a') (hb : b = b') (hc : c = c') (hf : HEq f f') (hg : HEq g g') :
    HEq (f ≫ g) (f' ≫ g') := by
  subst ha hb hc; cases hf; cases hg; rfl

/-- Identities of equal 1-morphisms are equal. -/
theorem id₂_heq {a a' b b' : M} {f : a ⟶ b} {f' : a' ⟶ b'} (ha : a = a') (hb : b = b')
    (hf : HEq f f') : HEq (𝟙 f) (𝟙 f') := by
  subst ha hb; cases hf; rfl

/-- Vertical composition respects heterogeneous equality. -/
theorem comp₂_heq {a a' b b' : M} {f g h : a ⟶ b} {f' g' h' : a' ⟶ b'} {η : f ⟶ g}
    {η' : f' ⟶ g'} {θ : g ⟶ h} {θ' : g' ⟶ h'} (ha : a = a') (hb : b = b') (hf : HEq f f')
    (hg : HEq g g') (hh : HEq h h') (hη : HEq η η') (hθ : HEq θ θ') :
    HEq (η ≫ θ) (η' ≫ θ') := by
  subst ha hb; cases hf; cases hg; cases hh; cases hη; cases hθ; rfl

/-- Whiskering on the left respects heterogeneous equality. -/
theorem whiskerLeft_heq {a a' b b' c c' : M} {f : a ⟶ b} {f' : a' ⟶ b'} {g h : b ⟶ c}
    {g' h' : b' ⟶ c'} {η : g ⟶ h} {η' : g' ⟶ h'} (ha : a = a') (hb : b = b') (hc : c = c')
    (hf : HEq f f') (hg : HEq g g') (hh : HEq h h') (hη : HEq η η') :
    HEq (f ◁ η) (f' ◁ η') := by
  subst ha hb hc; cases hf; cases hg; cases hh; cases hη; rfl

/-- Whiskering on the right respects heterogeneous equality. -/
theorem whiskerRight_heq {a a' b b' c c' : M} {f g : a ⟶ b} {f' g' : a' ⟶ b'} {h : b ⟶ c}
    {h' : b' ⟶ c'} {η : f ⟶ g} {η' : f' ⟶ g'} (ha : a = a') (hb : b = b') (hc : c = c')
    (hf : HEq f f') (hg : HEq g g') (hh : HEq h h') (hη : HEq η η') :
    HEq (η ▷ h) (η' ▷ h') := by
  subst ha hb hc; cases hf; cases hg; cases hh; cases hη; rfl

/-- Equal invertible 2-morphisms have equal underlying 2-morphisms. -/
theorem hom_heq {a a' b b' : M} {f g : a ⟶ b} {f' g' : a' ⟶ b'} {e : f ≅ g} {e' : f' ≅ g'}
    (ha : a = a') (hb : b = b') (hf : HEq f f') (hg : HEq g g') (he : HEq e e') :
    HEq e.hom e'.hom := by
  subst ha hb; cases hf; cases hg; cases he; rfl

/-- Inverses of equal invertible 2-morphisms are equal. -/
theorem inv_heq {a a' b b' : M} {f g : a ⟶ b} {f' g' : a' ⟶ b'} {e : f ≅ g} {e' : f' ≅ g'}
    (ha : a = a') (hb : b = b') (hf : HEq f f') (hg : HEq g g') (he : HEq e e') :
    HEq e.inv e'.inv := by
  subst ha hb; cases hf; cases hg; cases he; rfl

/-- The associator of composition respects heterogeneous equality. -/
theorem assoc_heq {a a' b b' c c' d d' : M} {f : a ⟶ b} {f' : a' ⟶ b'} {g : b ⟶ c}
    {g' : b' ⟶ c'} {h : c ⟶ d} {h' : c' ⟶ d'} (ha : a = a') (hb : b = b') (hc : c = c')
    (hd : d = d') (hf : HEq f f') (hg : HEq g g') (hh : HEq h h') :
    HEq (α_ f g h) (α_ f' g' h') := by
  subst ha hb hc hd; cases hf; cases hg; cases hh; rfl

/-- The left unitor of composition respects heterogeneous equality. -/
theorem leftUnitorIso_heq {a a' b b' : M} {f : a ⟶ b} {f' : a' ⟶ b'} (ha : a = a')
    (hb : b = b') (hf : HEq f f') : HEq (λ_ f) (λ_ f') := by
  subst ha hb; cases hf; rfl

/-- The right unitor of composition respects heterogeneous equality. -/
theorem rightUnitorIso_heq {a a' b b' : M} {f : a ⟶ b} {f' : a' ⟶ b'} (ha : a = a')
    (hb : b = b') (hf : HEq f f') : HEq (ρ_ f) (ρ_ f') := by
  subst ha hb; cases hf; rfl

/-- The identity isomorphism respects heterogeneous equality. -/
theorem iso_refl_heq {a a' b b' : M} {f : a ⟶ b} {f' : a' ⟶ b'} (ha : a = a')
    (hb : b = b') (hf : HEq f f') : HEq (Iso.refl f) (Iso.refl f') := by
  subst ha hb; cases hf; rfl

/-- Inversion respects heterogeneous equality. -/
theorem iso_symm_heq {a a' b b' : M} {f g : a ⟶ b} {f' g' : a' ⟶ b'} {i : f ≅ g} {i' : f' ≅ g'}
    (hi : HEq i i') (ha : a = a') (hb : b = b') (hf : HEq f f') (hg : HEq g g') :
    HEq i.symm i'.symm := by
  subst ha hb; cases hf; cases hg; cases hi; rfl

/-- Identities whiskered together are an identity. -/
theorem comp_heq_id {a b c : M} {f f' : a ⟶ b} {g g' : b ⟶ c} {x : f' ⟶ f} {y : g' ⟶ g}
    (hf : f' = f) (hg : g' = g) (hx : HEq x (𝟙 f)) (hy : HEq y (𝟙 g)) :
    HEq (x ▷ g' ≫ f ◁ y) (𝟙 (f ≫ g)) := by
  subst hf hg; cases hx; cases hy; simp

/-- Identities whiskered together are an identity, in the opposite direction. -/
theorem comp_heq_id_symm {a b c : M} {f f' : a ⟶ b} {g g' : b ⟶ c} {x : f ⟶ f'} {y : g ⟶ g'}
    (hf : f' = f) (hg : g' = g) (hx : HEq x (𝟙 f)) (hy : HEq y (𝟙 g)) :
    HEq (x ▷ g ≫ f' ◁ y) (𝟙 (f ≫ g)) := by
  subst hf hg; cases hx; cases hy; simp

variable [SymmetricMonoidalBicategoryData M]

/-- The tensor product respects heterogeneous equality. -/
theorem tensorHom_heq {a a' b b' c c' d d' : M} {f : a ⟶ b} {f' : a' ⟶ b'} {g : c ⟶ d}
    {g' : c' ⟶ d'} (ha : a = a') (hb : b = b') (hc : c = c') (hd : d = d') (hf : HEq f f')
    (hg : HEq g g') : HEq (tensorHom f g) (tensorHom f' g') := by
  subst ha hb hc hd; cases hf; cases hg; rfl

/-- The tensor product of 2-morphisms respects heterogeneous equality. -/
theorem tensorHom₂_heq {a a' b b' c c' d d' : M} {f g : a ⟶ b} {f' g' : a' ⟶ b'}
    {h k : c ⟶ d} {h' k' : c' ⟶ d'} {η : f ⟶ g} {η' : f' ⟶ g'} {θ : h ⟶ k} {θ' : h' ⟶ k'}
    (ha : a = a') (hb : b = b') (hc : c = c') (hd : d = d') (hf : HEq f f') (hg : HEq g g')
    (hh : HEq h h') (hk : HEq k k') (hη : HEq η η') (hθ : HEq θ θ') :
    HEq (tensorHom₂ η θ) (tensorHom₂ η' θ') := by
  subst ha hb hc hd; cases hf; cases hg; cases hh; cases hk; cases hη; cases hθ; rfl

/-- The comparison of composites of the tensor product respects heterogeneous equality. -/
theorem tensorMapComp_heq {a₁ a₁' b₁ b₁' a₂ a₂' b₂ b₂' a₃ a₃' b₃ b₃' : M}
    {f : a₁ ⟶ a₂} {f' : a₁' ⟶ a₂'} {g : b₁ ⟶ b₂} {g' : b₁' ⟶ b₂'} {h : a₂ ⟶ a₃}
    {h' : a₂' ⟶ a₃'} {k : b₂ ⟶ b₃} {k' : b₂' ⟶ b₃'} (ha₁ : a₁ = a₁') (hb₁ : b₁ = b₁')
    (ha₂ : a₂ = a₂') (hb₂ : b₂ = b₂') (ha₃ : a₃ = a₃') (hb₃ : b₃ = b₃') (hf : HEq f f')
    (hg : HEq g g') (hh : HEq h h') (hk : HEq k k') :
    HEq (tensor.mapComp (f ×ₘ g) (h ×ₘ k)) (tensor.mapComp (f' ×ₘ g') (h' ×ₘ k')) := by
  subst ha₁ hb₁ ha₂ hb₂ ha₃ hb₃; cases hf; cases hg; cases hh; cases hk; rfl

/-- The associator square respects heterogeneous equality. -/
theorem associatorNat_heq {a a' b b' c c' d d' e e' k k' : M} {f : a ⟶ b} {f' : a' ⟶ b'}
    {g : c ⟶ d} {g' : c' ⟶ d'} {h : e ⟶ k} {h' : e' ⟶ k'} (ha : a = a') (hb : b = b')
    (hc : c = c') (hd : d = d') (he : e = e') (hk : k = k') (hf : HEq f f') (hg : HEq g g')
    (hh : HEq h h') : HEq (associatorNat f g h) (associatorNat f' g' h') := by
  subst ha hb hc hd he hk; cases hf; cases hg; cases hh; rfl

/-- The left unitor square respects heterogeneous equality. -/
theorem leftUnitorNat_heq {a a' b b' : M} {f : a ⟶ b} {f' : a' ⟶ b'} (ha : a = a')
    (hb : b = b') (hf : HEq f f') : HEq (leftUnitorNat f) (leftUnitorNat f') := by
  subst ha hb; cases hf; rfl

/-- The right unitor square respects heterogeneous equality. -/
theorem rightUnitorNat_heq {a a' b b' : M} {f : a ⟶ b} {f' : a' ⟶ b'} (ha : a = a')
    (hb : b = b') (hf : HEq f f') : HEq (rightUnitorNat f) (rightUnitorNat f') := by
  subst ha hb; cases hf; rfl

/-- The braiding square respects heterogeneous equality. -/
theorem braidingNat_heq {a a' b b' c c' d d' : M} {f : a ⟶ b} {f' : a' ⟶ b'} {g : c ⟶ d}
    {g' : c' ⟶ d'} (ha : a = a') (hb : b = b') (hc : c = c') (hd : d = d') (hf : HEq f f')
    (hg : HEq g g') : HEq (braidingNat f g) (braidingNat f' g') := by
  subst ha hb hc hd; cases hf; cases hg; rfl

/-- Identities tensored together are an identity. -/
theorem tensorHom₂_heq_id {a b c d : M} {f f' : a ⟶ b} {g g' : c ⟶ d} {x : f' ⟶ f} {y : g' ⟶ g}
    (hf : f' = f) (hg : g' = g) (hx : HEq x (𝟙 f)) (hy : HEq y (𝟙 g)) :
    HEq (tensorHom₂ x y) (𝟙 (tensorHom f g)) := by
  subst hf hg; cases hx; cases hy
  exact heq_of_eq (tensor.map₂_id _)

/-- Identities tensored together are an identity, in the opposite direction. -/
theorem tensorHom₂_heq_id_symm {a b c d : M} {f f' : a ⟶ b} {g g' : c ⟶ d} {x : f ⟶ f'} {y : g ⟶ g'}
    (hf : f' = f) (hg : g' = g) (hx : HEq x (𝟙 f)) (hy : HEq y (𝟙 g)) :
    HEq (tensorHom₂ x y) (𝟙 (tensorHom f g)) := by
  subst hf hg; cases hx; cases hy
  exact heq_of_eq (tensor.map₂_id _)

end Congruence

/-- A braiding followed by the syllepsis on one side is the syllepsis on the other. -/
theorem braiding_syllepsis {M : Type t} [Bicategory.{w, v} M] [SymmetricMonoidalBicategory M]
    (a b : M) :
    ((ρ_ (braiding b a)).inv ≫ braiding b a ◁ (syllepsis a b).hom ≫ (α_ _ _ _).inv ≫
        (syllepsis b a).inv ▷ braiding b a ≫ (λ_ _).hom = 𝟙 (braiding b a)) ∧
      ((λ_ (braiding b a)).inv ≫ (syllepsis b a).hom ▷ braiding b a ≫ (α_ _ _ _).hom ≫
        braiding b a ◁ (syllepsis a b).inv ≫ (ρ_ _).hom = 𝟙 (braiding b a)) := by
  have h : SM7 b a := SymmetricMonoidalBicategory.sm7 b a
  simp only [SM7] at h
  constructor
  · calc _ = (𝟙 (braiding b a) ⊗≫ braiding b a ◁ (syllepsis a b).hom ⊗≫
          𝟙 (braiding b a ≫ braiding a b ≫ braiding b a)) ⊗≫
            (syllepsis b a).inv ▷ braiding b a ⊗≫ 𝟙 (braiding b a) := by bicategory
      _ = 𝟙 (braiding b a) ⊗≫ ((syllepsis b a).hom ≫ (syllepsis b a).inv) ▷ braiding b a ⊗≫
            𝟙 (braiding b a) := by rw [← h]; bicategory
      _ = _ := by rw [Iso.hom_inv_id]; bicategory
  · calc _ = (𝟙 (braiding b a) ⊗≫ (syllepsis b a).hom ▷ braiding b a ⊗≫
          𝟙 (braiding b a ≫ braiding a b ≫ braiding b a)) ⊗≫
            braiding b a ◁ (syllepsis a b).inv ⊗≫ 𝟙 (braiding b a) := by bicategory
      _ = 𝟙 (braiding b a) ⊗≫ braiding b a ◁ ((syllepsis a b).hom ≫ (syllepsis a b).inv) ⊗≫
            𝟙 (braiding b a) := by rw [h]; bicategory
      _ = _ := by rw [Iso.hom_inv_id]; bicategory

/-! ### Sentences without formal inverses of identities and braidings -/

variable {P : SymmetricMonoidalPresentation.{u}}

/-- A sentence with the formal inverses of identities and braidings replaced by identities and
opposite braidings. -/
def normalise : ∀ {a b : Word P.Obj}, Sentence P.Hom a b → Sentence P.Hom a b
  | _, _, .idInv a => .id a
  | _, _, .braidingInv a b => .braiding b a
  | _, _, .comp f g => .comp (normalise f) (normalise g)
  | _, _, .tensor f g => .tensor (normalise f) (normalise g)
  | _, _, f => f

/-- The cell from a normalised sentence to the sentence. -/
def fromNormalise : ∀ {a b : Word P.Obj} (f : Sentence P.Hom a b),
    P.toSymmetricMonoidalComputad.Paragraph (normalise f) f
  | _, _, .of f => .id (.of f)
  | _, _, .id a => .id (.id a)
  | _, _, .idInv a => .comp (.coh (.idUnit a)) (.coh (.idComp (.idInv a)))
  | _, _, .assoc a b c => .id (.assoc a b c)
  | _, _, .assocInv a b c => .id (.assocInv a b c)
  | _, _, .leftUnitor a => .id (.leftUnitor a)
  | _, _, .leftUnitorInv a => .id (.leftUnitorInv a)
  | _, _, .rightUnitor a => .id (.rightUnitor a)
  | _, _, .rightUnitorInv a => .id (.rightUnitorInv a)
  | _, _, .braiding a b => .id (.braiding a b)
  | _, _, .braidingInv a b =>
    .comp (.cohInv (.compId (.braiding b a)))
      (.comp (.whiskerLeft (.braiding b a) (.coh (.braidingUnit a b)))
        (.comp (.coh (.compAssoc (.braiding b a) (.braiding a b) (.braidingInv a b)))
          (.comp (.whiskerRight (.cohInv (.syllepsis b a)) (.braidingInv a b))
            (.coh (.idComp (.braidingInv a b))))))
  | _, _, .comp f g =>
    .comp (.whiskerRight (fromNormalise f) (normalise g)) (.whiskerLeft f (fromNormalise g))
  | _, _, .tensor f g => .tensor (fromNormalise f) (fromNormalise g)

/-- The cell from a sentence to the normalised sentence. -/
def toNormalise : ∀ {a b : Word P.Obj} (f : Sentence P.Hom a b),
    P.toSymmetricMonoidalComputad.Paragraph f (normalise f)
  | _, _, .of f => .id (.of f)
  | _, _, .id a => .id (.id a)
  | _, _, .idInv a => .comp (.cohInv (.idComp (.idInv a))) (.cohInv (.idUnit a))
  | _, _, .assoc a b c => .id (.assoc a b c)
  | _, _, .assocInv a b c => .id (.assocInv a b c)
  | _, _, .leftUnitor a => .id (.leftUnitor a)
  | _, _, .leftUnitorInv a => .id (.leftUnitorInv a)
  | _, _, .rightUnitor a => .id (.rightUnitor a)
  | _, _, .rightUnitorInv a => .id (.rightUnitorInv a)
  | _, _, .braiding a b => .id (.braiding a b)
  | _, _, .braidingInv a b =>
    .comp (.cohInv (.idComp (.braidingInv a b)))
      (.comp (.whiskerRight (.coh (.syllepsis b a)) (.braidingInv a b))
        (.comp (.cohInv (.compAssoc (.braiding b a) (.braiding a b) (.braidingInv a b)))
          (.comp (.whiskerLeft (.braiding b a) (.cohInv (.braidingUnit a b)))
            (.coh (.compId (.braiding b a))))))
  | _, _, .comp f g =>
    .comp (.whiskerRight (toNormalise f) g) (.whiskerLeft (normalise f) (toNormalise g))
  | _, _, .tensor f g => .tensor (toNormalise f) (toNormalise g)

section Value

variable {M : Type t} [Bicategory.{w, v} M] [SymmetricMonoidalBicategory M]
  (J : P.toSymmetricMonoidalComputad.Interpretation M)

/-- Normalising does not change the value of a sentence. -/
theorem evalHom_normalise {a b : Word P.Obj} (f : Sentence P.Hom a b) :
    J.evalHom (normalise f) = J.evalHom f := by
  induction f with
  | comp f g ihf ihg => exact congrArg₂ (· ≫ ·) ihf ihg
  | tensor f g ihf ihg => exact congrArg₂ (fun x y ↦ tensorHom x y) ihf ihg
  | _ => rfl

/-- The cell from a normalised sentence has an identity as value. -/
theorem eval_fromNormalise {a b : Word P.Obj} (f : Sentence P.Hom a b) :
    HEq (J.eval₂ (fromNormalise f)) (𝟙 (J.evalHom f)) := by
  induction f with
  | idInv a => exact heq_of_eq (Iso.inv_hom_id _)
  | braidingInv a b => exact heq_of_eq (braiding_syllepsis _ _).1
  | comp f g ihf ihg =>
    exact comp_heq_id (evalHom_normalise J f) (evalHom_normalise J g) ihf ihg
  | tensor f g ihf ihg =>
    exact tensorHom₂_heq_id (evalHom_normalise J f) (evalHom_normalise J g) ihf ihg
  | _ => rfl

/-- The cell to a normalised sentence has an identity as value. -/
theorem eval_toNormalise {a b : Word P.Obj} (f : Sentence P.Hom a b) :
    HEq (J.eval₂ (toNormalise f)) (𝟙 (J.evalHom f)) := by
  induction f with
  | idInv a => exact heq_of_eq (Iso.inv_hom_id _)
  | braidingInv a b => exact heq_of_eq (braiding_syllepsis _ _).2
  | comp f g ihf ihg =>
    exact comp_heq_id_symm (evalHom_normalise J f) (evalHom_normalise J g) ihf ihg
  | tensor f g ihf ihg =>
    exact tensorHom₂_heq_id_symm (evalHom_normalise J f) (evalHom_normalise J g) ihf ihg
  | _ => rfl

/-- Conjugating by the cells of normalisation does not change the value of a paragraph. -/
theorem eval_conjugate {a b : Word P.Obj} {f g : Sentence P.Hom a b}
    (η : P.toSymmetricMonoidalComputad.Paragraph f g) :
    HEq (J.eval₂ (.comp (fromNormalise f) (.comp η (toNormalise g)))) (J.eval₂ η) := by
  have key : ∀ {x y : M} {p p' q q' : x ⟶ y} {l : p' ⟶ p} {r : q ⟶ q'} (e : p ⟶ q),
      p' = p → q' = q → HEq l (𝟙 p) → HEq r (𝟙 q) → HEq (l ≫ e ≫ r) e := by
    intro x y p p' q q' l r e hp hq hl hr
    subst hp hq; cases hl; cases hr; simp
  exact key _ (evalHom_normalise J f) (evalHom_normalise J g) (eval_fromNormalise J f)
    (eval_toNormalise J g)

end Value

namespace ClassWords

/-! ### The universal model -/

variable {ι : Type i} {C : ι → Type t} [∀ k, Bicategory.{w, v} (C k)]
  [∀ k, SymmetricMonoidalBicategory (C k)] {F : ∀ k, P.Model (C k)}

/-- A word is its own value under the generators. -/
theorem eval_word (a : Word P.Obj) :
    Word.eval (fun x : P.Obj ↦ ClassWords.mk (F := F) (.of x)) a = ClassWords.mk (F := F) a := by
  induction a with
  | unit => rfl
  | of x => rfl
  | tensor a b iha ihb =>
    change tensorObj (Word.eval _ a) (Word.eval _ b) = _
    rw [iha, ihb]
    rfl

/-- A 1-morphism of presented words as one between the values of the words. -/
abbrev homCast {a b : Word P.Obj} (f : ClassWords.mk (F := F) a ⟶ ClassWords.mk (F := F) b) :
    Word.eval (fun x : P.Obj ↦ ClassWords.mk (F := F) (.of x)) a ⟶
      Word.eval (fun x : P.Obj ↦ ClassWords.mk (F := F) (.of x)) b :=
  cast (congrArg₂ (fun X Y : ClassWords F ↦ X ⟶ Y) (eval_word a).symm (eval_word b).symm) f

/-- Equal sources and targets give equal types of 2-morphisms. -/
theorem hom₂_congr {a a' b b' : ClassWords F} {f g : a ⟶ b} {f' g' : a' ⟶ b'} (ha : a = a')
    (hb : b = b') (hf : HEq f f') (hg : HEq g g') : (f ⟶ g) = (f' ⟶ g') := by
  subst ha hb; cases hf; cases hg; rfl

/-- The value of a sentence under the generators is the normalised sentence. -/
theorem eval_sentence {a b : Word P.Obj} (f : Sentence P.Hom a b) :
    HEq (Sentence.eval (fun x : P.Obj ↦ ClassWords.mk (F := F) (.of x))
      (fun f ↦ homCast (Sentence.of f)) f)
      (show ClassWords.mk (F := F) a ⟶ ClassWords.mk (F := F) b from normalise f) := by
  induction f with
  | of f => exact cast_heq _ _
  | id a => exact (eval_word a).rec (motive := fun X _ ↦ HEq (𝟙 _) (𝟙 X)) HEq.rfl
  | assoc a b c =>
    change HEq (SymmetricMonoidalBicategoryData.associator (Word.eval _ a)
        (Word.eval _ b) (Word.eval _ c)).hom _
    rw [eval_word a, eval_word b, eval_word c]
    exact HEq.rfl
  | assocInv a b c =>
    change HEq (SymmetricMonoidalBicategoryData.associator (Word.eval _ a)
        (Word.eval _ b) (Word.eval _ c)).inv _
    rw [eval_word a, eval_word b, eval_word c]
    exact HEq.rfl
  | leftUnitor a =>
    change HEq (SymmetricMonoidalBicategoryData.leftUnitor (Word.eval _ a)).hom _
    rw [eval_word a]
    exact HEq.rfl
  | leftUnitorInv a =>
    change HEq (SymmetricMonoidalBicategoryData.leftUnitor (Word.eval _ a)).inv _
    rw [eval_word a]
    exact HEq.rfl
  | rightUnitor a =>
    change HEq (SymmetricMonoidalBicategoryData.rightUnitor (Word.eval _ a)).hom _
    rw [eval_word a]
    exact HEq.rfl
  | rightUnitorInv a =>
    change HEq (SymmetricMonoidalBicategoryData.rightUnitor (Word.eval _ a)).inv _
    rw [eval_word a]
    exact HEq.rfl
  | braiding a b =>
    change HEq (SymmetricMonoidalBicategoryData.braiding (Word.eval _ a) (Word.eval _ b)) _
    rw [eval_word a, eval_word b]
    exact HEq.rfl
  | idInv a => exact (eval_word a).rec (motive := fun X _ ↦ HEq (𝟙 _) (𝟙 X)) HEq.rfl
  | braidingInv a b =>
    change HEq (SymmetricMonoidalBicategoryData.braiding (Word.eval _ b) (Word.eval _ a)) _
    rw [eval_word b, eval_word a]
    exact HEq.rfl
  | comp f g ihf ihg => exact comp_heq (eval_word _) (eval_word _) (eval_word _) ihf ihg
  | tensor f g ihf ihg =>
    exact tensorHom_heq (eval_word _) (eval_word _) (eval_word _) (eval_word _) ihf ihg

/-- The interpretation of the computad of `P` by its generators. -/
abbrev universalInterpretation :
    P.toSymmetricMonoidalComputad.Interpretation (ClassWords F) where
  obj x := ClassWords.mk (F := F) (.of x)
  hom f := homCast (Sentence.of f)
  hom₂ {a b f g} η :=
    cast (hom₂_congr (eval_word a) (eval_word b) (eval_sentence f) (eval_sentence g)).symm
      (cellMk (a := ClassWords.mk (F := F) a) (b := ClassWords.mk (F := F) b)
        (.comp (fromNormalise f) (.comp (.of η) (toNormalise g))))

/-- The value of a class in a member of the family. -/
def evalMember (k : ι) {a b : ClassWords F} {f g : a ⟶ b} (η : f ⟶ g) :
    (F k).toInterpretation.evalHom f ⟶ (F k).toInterpretation.evalHom g :=
  Quotient.lift (fun θ ↦ (F k).toInterpretation.eval₂ θ) (fun _ _ h ↦ eval_eq h k) η

/-- Evaluation in a member is functorial. -/
abbrev evalMemberFunctor (k : ι) (a b : ClassWords F) :
    (a ⟶ b) ⥤
      ((F k).toInterpretation.evalObj a.word ⟶ (F k).toInterpretation.evalObj b.word)
    where
  obj f := (F k).toInterpretation.evalHom f
  map η := evalMember k η
  map_id _ := rfl
  map_comp η θ := Quotient.inductionOn₂ η θ fun _ _ ↦ rfl

/-- A member gives a word and its value in the universal model the same value. -/
theorem evalObj_word (k : ι) (a : Word P.Obj) :
    (F k).toInterpretation.evalObj
        ((universalInterpretation (F := F)).evalObj a).word =
      (F k).toInterpretation.evalObj a :=
  congrArg (fun x : ClassWords F ↦ (F k).toInterpretation.evalObj x.word) (eval_word a)

/-- A member gives equal values to equal 1-morphisms. -/
theorem evalHom_heq (k : ι) {a a' b b' : ClassWords F} {f : a ⟶ b} {f' : a' ⟶ b'}
    (ha : a = a') (hb : b = b') (hf : HEq f f') :
    HEq ((F k).toInterpretation.evalHom f) ((F k).toInterpretation.evalHom f') := by
  subst ha hb; cases hf; rfl

/-- A member gives equal values to equal 2-morphisms. -/
theorem evalMember_heq (k : ι) {a a' b b' : ClassWords F} {f g : a ⟶ b} {f' g' : a' ⟶ b'}
    {η : f ⟶ g} {η' : f' ⟶ g'} (ha : a = a') (hb : b = b') (hf : HEq f f') (hg : HEq g g')
    (hη : HEq η η') : HEq (evalMember k η) (evalMember k η') := by
  subst ha hb; cases hf; cases hg; cases hη; rfl

/-- A member gives a sentence and its value in the universal model the same value. -/
theorem evalHom_sentence (k : ι) {a b : Word P.Obj} (f : Sentence P.Hom a b) :
    HEq ((F k).toInterpretation.evalHom ((universalInterpretation (F := F)).evalHom f))
      ((F k).toInterpretation.evalHom f) :=
  (evalHom_heq k (eval_word a) (eval_word b) (eval_sentence f)).trans
    (heq_of_eq (evalHom_normalise _ f))

set_option maxHeartbeats 1000000 in
-- Each case unfolds the value of a coherence cell.
/-- A member gives a coherence cell and its value in the universal model the same value. -/
theorem evalMember_coherence (k : ι) {a b : Word P.Obj} {f g : Sentence P.Hom a b}
    (c : P.toSymmetricMonoidalComputad.Coherence f g) :
    HEq ((evalMemberFunctor k _ _).mapIso ((universalInterpretation (F := F)).evalCoherence c))
      ((F k).toInterpretation.evalCoherence c) := by
  cases c with
  | identity f =>
    refine HEq.trans (heq_of_eq (Iso.ext ?_))
      (iso_refl_heq (evalObj_word k _) (evalObj_word k _) (evalHom_sentence k f))
    rfl
  | tensorId a b =>
    refine HEq.trans (heq_of_eq (Iso.ext ?_)) (iso_symm_heq
      (congr_obj₂ SymmetricMonoidalBicategoryData.tensorId (evalObj_word k a) (evalObj_word k b))
      (evalObj_word k _) (evalObj_word k _) (evalHom_sentence k _) (evalHom_sentence k _))
    rfl
  | idUnit a =>
    refine HEq.trans (heq_of_eq (Iso.ext ?_))
      (congr_obj₁ (fun x ↦ (λ_ (𝟙 x)).symm) (evalObj_word k a))
    rfl
  | idCounit a =>
    refine HEq.trans (heq_of_eq (Iso.ext ?_)) (congr_obj₁ (fun x ↦ λ_ (𝟙 x)) (evalObj_word k a))
    rfl
  | assocUnit a b c =>
    refine HEq.trans (heq_of_eq (Iso.ext ?_))
      (congr_obj₃ (fun x y z ↦ (SymmetricMonoidalBicategoryData.associator x y z).unit)
        (evalObj_word k a) (evalObj_word k b) (evalObj_word k c))
    rfl
  | assocCounit a b c =>
    refine HEq.trans (heq_of_eq (Iso.ext ?_))
      (congr_obj₃ (fun x y z ↦ (SymmetricMonoidalBicategoryData.associator x y z).counit)
        (evalObj_word k a) (evalObj_word k b) (evalObj_word k c))
    rfl
  | leftUnitorUnit a =>
    refine HEq.trans (heq_of_eq (Iso.ext ?_))
      (congr_obj₁ (fun x ↦ (SymmetricMonoidalBicategoryData.leftUnitor x).unit) (evalObj_word k a))
    rfl
  | leftUnitorCounit a =>
    refine HEq.trans (heq_of_eq (Iso.ext ?_))
      (congr_obj₁ (fun x ↦ (SymmetricMonoidalBicategoryData.leftUnitor x).counit)
        (evalObj_word k a))
    rfl
  | rightUnitorUnit a =>
    refine HEq.trans (heq_of_eq (Iso.ext ?_))
      (congr_obj₁ (fun x ↦ (SymmetricMonoidalBicategoryData.rightUnitor x).unit) (evalObj_word k a))
    rfl
  | rightUnitorCounit a =>
    refine HEq.trans (heq_of_eq (Iso.ext ?_))
      (congr_obj₁ (fun x ↦ (SymmetricMonoidalBicategoryData.rightUnitor x).counit)
        (evalObj_word k a))
    rfl
  | braidingUnit a b =>
    refine HEq.trans (heq_of_eq (Iso.ext ?_))
      (congr_obj₂ (fun x y ↦ syllepsis x y) (evalObj_word k a) (evalObj_word k b))
    rfl
  | braidingCounit a b =>
    refine HEq.trans (heq_of_eq (Iso.ext ?_))
      (congr_obj₂ (fun x y ↦ (syllepsis x y).symm) (evalObj_word k b) (evalObj_word k a))
    rfl
  | pentagonator a b c d =>
    refine HEq.trans (heq_of_eq (Iso.ext ?_))
      (congr_obj₄ pentagonator
        (evalObj_word k a) (evalObj_word k b) (evalObj_word k c) (evalObj_word k d))
    rfl
  | middleUnit a b =>
    refine HEq.trans (heq_of_eq (Iso.ext ?_))
      (congr_obj₂ middleUnit (evalObj_word k a) (evalObj_word k b))
    rfl
  | leftUnit a b =>
    refine HEq.trans (heq_of_eq (Iso.ext ?_))
      (congr_obj₂ leftUnit (evalObj_word k a) (evalObj_word k b))
    rfl
  | rightUnit a b =>
    refine HEq.trans (heq_of_eq (Iso.ext ?_))
      (congr_obj₂ rightUnit (evalObj_word k a) (evalObj_word k b))
    rfl
  | hexagonatorForward a b c =>
    refine HEq.trans (heq_of_eq (Iso.ext ?_))
      (congr_obj₃ hexagonatorForward (evalObj_word k a) (evalObj_word k b) (evalObj_word k c))
    rfl
  | hexagonatorReverse a b c =>
    refine HEq.trans (heq_of_eq (Iso.ext ?_))
      (congr_obj₃ hexagonatorReverse (evalObj_word k a) (evalObj_word k b) (evalObj_word k c))
    rfl
  | syllepsis a b =>
    refine HEq.trans (heq_of_eq (Iso.ext ?_))
      (congr_obj₂ (fun x y ↦ syllepsis x y) (evalObj_word k a) (evalObj_word k b))
    rfl
  | compAssoc f g h =>
    refine HEq.trans (heq_of_eq (Iso.ext ?_)) (iso_symm_heq
      (assoc_heq (evalObj_word k _) (evalObj_word k _)
      (evalObj_word k _) (evalObj_word k _) (evalHom_sentence k f) (evalHom_sentence k g)
      (evalHom_sentence k h))
      (evalObj_word k _) (evalObj_word k _) (evalHom_sentence k _) (evalHom_sentence k _))
    rfl
  | idComp =>
    refine HEq.trans (heq_of_eq (Iso.ext ?_))
      (leftUnitorIso_heq (evalObj_word k _) (evalObj_word k _) (evalHom_sentence k g))
    rfl
  | compId =>
    refine HEq.trans (heq_of_eq (Iso.ext ?_))
      (rightUnitorIso_heq (evalObj_word k _) (evalObj_word k _) (evalHom_sentence k g))
    rfl
  | tensorComp f g f' g' =>
    refine HEq.trans (heq_of_eq (Iso.ext ?_)) (iso_symm_heq
      (tensorMapComp_heq (evalObj_word k _)
      (evalObj_word k _) (evalObj_word k _) (evalObj_word k _) (evalObj_word k _)
      (evalObj_word k _) (evalHom_sentence k f) (evalHom_sentence k g) (evalHom_sentence k f')
      (evalHom_sentence k g'))
      (evalObj_word k _) (evalObj_word k _) (evalHom_sentence k _) (evalHom_sentence k _))
    rfl
  | assocNat f g h =>
    refine HEq.trans (heq_of_eq (Iso.ext ?_)) (iso_symm_heq
      (associatorNat_heq (evalObj_word k _)
      (evalObj_word k _) (evalObj_word k _) (evalObj_word k _) (evalObj_word k _)
      (evalObj_word k _) (evalHom_sentence k f) (evalHom_sentence k g) (evalHom_sentence k h))
      (evalObj_word k _) (evalObj_word k _) (evalHom_sentence k _) (evalHom_sentence k _))
    rfl
  | leftUnitorNat f =>
    refine HEq.trans (heq_of_eq (Iso.ext ?_)) (iso_symm_heq
      (leftUnitorNat_heq (evalObj_word k _) (evalObj_word k _) (evalHom_sentence k f))
      (evalObj_word k _) (evalObj_word k _) (evalHom_sentence k _) (evalHom_sentence k _))
    rfl
  | rightUnitorNat f =>
    refine HEq.trans (heq_of_eq (Iso.ext ?_)) (iso_symm_heq
      (rightUnitorNat_heq (evalObj_word k _) (evalObj_word k _) (evalHom_sentence k f))
      (evalObj_word k _) (evalObj_word k _) (evalHom_sentence k _) (evalHom_sentence k _))
    rfl
  | braidingNat f g =>
    refine HEq.trans (heq_of_eq (Iso.ext ?_)) (iso_symm_heq
      (braidingNat_heq (evalObj_word k _)
      (evalObj_word k _) (evalObj_word k _) (evalObj_word k _) (evalHom_sentence k f)
      (evalHom_sentence k g))
      (evalObj_word k _) (evalObj_word k _) (evalHom_sentence k _) (evalHom_sentence k _))
    rfl

/-- Evaluation in a member commutes with whiskering on the left. -/
theorem evalMember_whiskerLeft (k : ι) {a b c : ClassWords F} (f : a ⟶ b) {g h : b ⟶ c}
    (η : g ⟶ h) :
    evalMember k (f ◁ η) = (F k).toInterpretation.evalHom f ◁ evalMember k η :=
  Quotient.inductionOn η fun _ ↦ rfl

/-- Evaluation in a member commutes with whiskering on the right. -/
theorem evalMember_whiskerRight (k : ι) {a b c : ClassWords F} {f g : a ⟶ b} (η : f ⟶ g)
    (h : b ⟶ c) :
    evalMember k (η ▷ h) = evalMember k η ▷ (F k).toInterpretation.evalHom h :=
  Quotient.inductionOn η fun _ ↦ rfl

/-- Evaluation in a member commutes with the tensor product. -/
theorem evalMember_tensorHom₂ (k : ι) {a a' b b' : ClassWords F} {f g : a ⟶ a'}
    {f' g' : b ⟶ b'} (η : f ⟶ g) (θ : f' ⟶ g') :
    evalMember k (tensorHom₂ η θ) = tensorHom₂ (evalMember k η) (evalMember k θ) :=
  Quotient.inductionOn₂ η θ fun _ _ ↦ rfl

/-- A member gives a paragraph and its value in the universal model the same value. -/
theorem evalMember_paragraph (k : ι) {a b : Word P.Obj} {f g : Sentence P.Hom a b}
    (η : P.toSymmetricMonoidalComputad.Paragraph f g) :
    HEq (evalMember k ((universalInterpretation (F := F)).eval₂ η))
      ((F k).toInterpretation.eval₂ η) := by
  induction η with
  | of η =>
    exact (evalMember_heq k (eval_word _) (eval_word _) (eval_sentence _) (eval_sentence _)
      (cast_heq _ _)).trans (eval_conjugate (F k).toInterpretation (.of η))
  | id f => exact id₂_heq (evalObj_word k _) (evalObj_word k _) (evalHom_sentence k f)
  | coh c =>
    exact hom_heq (evalObj_word k _) (evalObj_word k _) (evalHom_sentence k _)
      (evalHom_sentence k _) (evalMember_coherence k c)
  | cohInv c =>
    exact inv_heq (evalObj_word k _) (evalObj_word k _) (evalHom_sentence k _)
      (evalHom_sentence k _) (evalMember_coherence k c)
  | comp η θ ihη ihθ =>
    exact (heq_of_eq ((evalMemberFunctor k _ _).map_comp _ _)).trans (comp₂_heq (evalObj_word k _)
      (evalObj_word k _) (evalHom_sentence k _) (evalHom_sentence k _) (evalHom_sentence k _)
      ihη ihθ)
  | whiskerLeft f η ih =>
    exact (heq_of_eq (evalMember_whiskerLeft k _ _)).trans (whiskerLeft_heq (evalObj_word k _)
      (evalObj_word k _) (evalObj_word k _) (evalHom_sentence k f) (evalHom_sentence k _)
      (evalHom_sentence k _) ih)
  | whiskerRight η h ih =>
    exact (heq_of_eq (evalMember_whiskerRight k _ _)).trans (whiskerRight_heq (evalObj_word k _)
      (evalObj_word k _) (evalObj_word k _) (evalHom_sentence k _) (evalHom_sentence k _)
      (evalHom_sentence k h) ih)
  | tensor η θ ihη ihθ =>
    exact (heq_of_eq (evalMember_tensorHom₂ k _ _)).trans (tensorHom₂_heq (evalObj_word k _)
      (evalObj_word k _) (evalObj_word k _) (evalObj_word k _) (evalHom_sentence k _)
      (evalHom_sentence k _) (evalHom_sentence k _) (evalHom_sentence k _) ihη ihθ)

/-- The generators of `P`, with values in classes of paragraphs, form a model of `P`. -/
def universalModel (F : ∀ k, P.Model (C k)) : P.Model (ClassWords F) where
  toInterpretation := universalInterpretation
  rel {a b f g η θ} h := by
    obtain ⟨x, hx⟩ := Quotient.exists_rep ((universalInterpretation (F := F)).eval₂ η)
    obtain ⟨y, hy⟩ := Quotient.exists_rep ((universalInterpretation (F := F)).eval₂ θ)
    rw [← hx, ← hy]
    refine cell_eq fun k ↦ eq_of_heq ?_
    have hxk : HEq (evalMember k (cellMk x)) ((F k).toInterpretation.eval₂ η) := by
      rw [show cellMk x = _ from hx]; exact evalMember_paragraph k η
    have hyk : HEq (evalMember k (cellMk y)) ((F k).toInterpretation.eval₂ θ) := by
      rw [show cellMk y = _ from hy]; exact evalMember_paragraph k θ
    exact hxk.trans ((heq_of_eq ((F k).rel h)).trans hyk.symm)

end ClassWords

/-- The generators of `P`, with values in the presented bicategory, form a model of `P`. -/
def Free.universalModel : P.Model (Free P) := ClassWords.universalModel SmallModel.model

namespace Free

variable {M : Type t} [Bicategory.{w, v} M] [SymmetricMonoidalBicategory M]

/-- Paragraphs with equal values in all models in the universe of the generators have equal
values in every model: the classes of paragraphs for one model form such a model. -/
theorem eval_eq {a b : Free P} {f g : a ⟶ b}
    {η θ : P.toSymmetricMonoidalComputad.Paragraph f g}
    (h : paragraphSetoid SmallModel.model f g η θ) (I : P.Model M) :
    I.toInterpretation.eval₂ η = I.toInterpretation.eval₂ θ := by
  let F : PUnit.{1} → P.Model M := fun _ ↦ I
  have e := h ⟨ClassWords F, inferInstance, inferInstance, ClassWords.universalModel F⟩
  have hη := ClassWords.evalMember_paragraph (F := F) PUnit.unit η
  have hθ := ClassWords.evalMember_paragraph (F := F) PUnit.unit θ
  refine eq_of_heq (hη.symm.trans ((heq_of_eq ?_).trans hθ))
  exact congrArg (ClassWords.evalMember (F := F) PUnit.unit) e

/-- The value of a 2-morphism in a model, in any universes. -/
def evalCell (I : P.Model M) {a b : Free P} {f g : a ⟶ b} (η : f ⟶ g) :
    I.toInterpretation.evalHom f ⟶ I.toInterpretation.evalHom g :=
  Quotient.lift (fun θ ↦ I.toInterpretation.eval₂ θ) (fun _ _ h ↦ eval_eq h I) η

end Free

end SymmetricMonoidalPresentation

end Canon
