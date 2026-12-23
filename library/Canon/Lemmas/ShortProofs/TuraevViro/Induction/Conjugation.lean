/-
Operations on parts of sentences that agree up to natural coherence isomorphisms.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.Induction.Paragraphs

/-!
# Operations on parts of sentences, up to coherence

An operation takes the sentences from `a` to `b` to sentences from `a'` to `b'` and the 2-cells
between their values along.  Two operations are coherently conjugate when they differ by
isomorphisms which are natural in the part and are, with their inverses, values of coherence
paragraphs.

## Main definitions

* `ShortProofs.TuraevViroExtended.PartOperation`, `PartOperation.Conj`: the operations and the
  relation between them.

## Main results

* `PartOperation.Conj.context`: the relation is kept by contexts.
* `PartOperation.conj_assocBefore`, `conj_tensorComp`, `conj_assocNat`, `conj_braidNat`,
  `conj_rightUnit` and the others: the structure symbols relate operations.
-/

universe w v u₁ u

open CategoryTheory Bicategory
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

namespace ShortProofs.TuraevViroExtended

/-- The naturality square of a strong transformation, read with the inverses of its naturality
cells. -/
theorem app_whiskerLeft_naturality_inv {B C : Type*} [Bicategory B] [Bicategory C] {F G : B ⥤ᵖ C}
    (θ : F ⟶ G) {a b : B} {f g : a ⟶ b} (η : f ⟶ g) :
    θ.app a ◁ G.map₂ η ≫ (θ.naturality g).inv =
      (θ.naturality f).inv ≫ F.map₂ η ▷ θ.app b := by
  rw [Iso.eq_inv_comp, ← Category.assoc, Iso.comp_inv_eq]
  exact (θ.naturality_naturality η).symm

variable {G₀ : Type u} {G₁ : FreeMonoidalCategory G₀ → FreeMonoidalCategory G₀ → Type u}
  (N : SymMonBicat.{w, v, u₁}) (o : G₀ → N.carrier)
  (m : ∀ {a b : FreeMonoidalCategory G₀}, G₁ a b → (N.evalWord o a ⟶ N.evalWord o b))

/-- An operation on the parts from `a` to `b` and on the 2-cells between their values. -/
structure PartOperation (a b a' b' : FreeMonoidalCategory G₀) where
  /-- The sentence made of a part. -/
  plug : BinarySentence G₁ a b → BinarySentence G₁ a' b'
  /-- The 2-cell made of a 2-cell between parts. -/
  map : ∀ {f g : BinarySentence G₁ a b}, (N.evalSentence o m f ⟶ N.evalSentence o m g) →
    (N.evalSentence o m (plug f) ⟶ N.evalSentence o m (plug g))

variable {N o m}

/-- A context as an operation. -/
def Context.op {x y a b : FreeMonoidalCategory G₀} (K : Context G₁ x y a b) :
    PartOperation N o m a b x y :=
  ⟨K.plug, fun η => K.map N o m η⟩

namespace PartOperation

variable {a b c d a' b' a'' b'' : FreeMonoidalCategory G₀}

/-- The operation which changes nothing. -/
def refl (a b : FreeMonoidalCategory G₀) : PartOperation N o m a b a b :=
  ⟨fun f => f, fun η => η⟩

/-- One operation after another. -/
def andThen (F : PartOperation N o m a b a' b') (G : PartOperation N o m a' b' a'' b'') :
    PartOperation N o m a b a'' b'' :=
  ⟨fun f => G.plug (F.plug f), fun η => G.map (F.map η)⟩

/-- The part is followed by `l`. -/
def thenSentence (l : BinarySentence G₁ b c) : PartOperation N o m a b a c :=
  ⟨fun f => l.comp f, fun η => η ▷ N.evalSentence o m l⟩

/-- The part follows `h`. -/
def afterSentence (h : BinarySentence G₁ c a) : PartOperation N o m a b c b :=
  ⟨fun f => f.comp h, fun η => N.evalSentence o m h ◁ η⟩

/-- The part has `h` to its right in a tensor product. -/
def tensorRight (h : BinarySentence G₁ c d) : PartOperation N o m a b (a.tensor c) (b.tensor d) :=
  ⟨fun f => f.tensor h, fun η => tensorMap₂ N.monoidal.tensor η (𝟙 (N.evalSentence o m h))⟩

/-- The part has `h` to its left in a tensor product. -/
def tensorLeft (h : BinarySentence G₁ c d) : PartOperation N o m a b (c.tensor a) (d.tensor b) :=
  ⟨fun f => h.tensor f, fun η => tensorMap₂ N.monoidal.tensor (𝟙 (N.evalSentence o m h)) η⟩

end PartOperation

section

variable {G₂ : ∀ {a b : FreeMonoidalCategory G₀}, BinarySentence G₁ a b →
    BinarySentence G₁ a b → Type u}
  (t : ∀ {a b : FreeMonoidalCategory G₀} {f g : BinarySentence G₁ a b}, G₂ f g →
    (N.evalSentence o m f ⟶ N.evalSentence o m g))

/-- An isomorphism between values of sentences is, with its inverse, the value of a coherence
paragraph. -/
def IsCoherenceIso {a b : FreeMonoidalCategory G₀} {f g : BinarySentence G₁ a b}
    (φ : N.evalSentence o m f ≅ N.evalSentence o m g) : Prop :=
  (∃ p : Paragraph G₂ f g, p.IsCoherence ∧ N.evalParagraph o m t p = φ.hom) ∧
    ∃ q : Paragraph G₂ g f, q.IsCoherence ∧ N.evalParagraph o m t q = φ.inv

/-- Two operations are coherently conjugate: isomorphisms which are natural in the part and come
from coherence paragraphs carry one to the other. -/
def PartOperation.Conj {a b a' b' : FreeMonoidalCategory G₀}
    (F G : PartOperation N o m a b a' b') : Prop :=
  ∃ φ : ∀ f, N.evalSentence o m (F.plug f) ≅ N.evalSentence o m (G.plug f),
    (∀ f, IsCoherenceIso t (φ f)) ∧
      ∀ {f g : BinarySentence G₁ a b} (η : N.evalSentence o m f ⟶ N.evalSentence o m g),
        F.map η ≫ (φ g).hom = (φ f).hom ≫ G.map η

variable {t}

namespace IsCoherenceIso

variable {a b : FreeMonoidalCategory G₀}

/-- The value of a structure symbol is a coherence isomorphism. -/
theorem symbol {f g : BinarySentence G₁ a b} (s : BinaryWord₂.Symbol G₁ f g) :
    IsCoherenceIso t (N.evalSymbol₂ o m s) :=
  ⟨⟨.ofSym s, trivial, by simp [SymMonBicat.evalParagraphOf, SymMonBicat.evalAtomOf]⟩,
    ⟨.ofSymInv s, trivial, by simp [SymMonBicat.evalParagraphOf, SymMonBicat.evalAtomOf]⟩⟩

/-- The identity is a coherence isomorphism. -/
theorem refl (f : BinarySentence G₁ a b) :
    IsCoherenceIso t (Iso.refl (N.evalSentence o m f)) :=
  symbol (.id f)

/-- The inverse of a coherence isomorphism is one. -/
theorem symm {f g : BinarySentence G₁ a b} {φ : N.evalSentence o m f ≅ N.evalSentence o m g}
    (h : IsCoherenceIso t φ) : IsCoherenceIso t φ.symm :=
  ⟨h.2, h.1⟩

/-- The concatenation of coherence paragraphs is one. -/
theorem isCoherence_append : ∀ {a b : FreeMonoidalCategory G₀}
    {f g h : BinarySentence G₁ a b} (p : Paragraph G₂ g h) (q : Paragraph G₂ f g),
    p.IsCoherence → q.IsCoherence → (p.append q).IsCoherence
  | _, _, _, _, _, .single _, _, hp, hq => ⟨hp, hq⟩
  | _, _, _, _, _, .cons _ p, q, hp, hq => ⟨hp.1, isCoherence_append p q hp.2 hq⟩

/-- A composite of coherence isomorphisms is one. -/
theorem trans {f g h : BinarySentence G₁ a b} {φ : N.evalSentence o m f ≅ N.evalSentence o m g}
    {ψ : N.evalSentence o m g ≅ N.evalSentence o m h}
    (h₁ : IsCoherenceIso t φ) (h₂ : IsCoherenceIso t ψ) : IsCoherenceIso t (φ ≪≫ ψ) := by
  obtain ⟨⟨p, hp, hp'⟩, q, hq, hq'⟩ := h₁
  obtain ⟨⟨p₂, hp₂, hp₂'⟩, q₂, hq₂, hq₂'⟩ := h₂
  exact ⟨⟨p₂.append p, isCoherence_append p₂ p hp₂ hp, by
      rw [N.evalParagraph_append, hp', hp₂']; rfl⟩,
    ⟨q.append q₂, isCoherence_append q q₂ hq hq₂, by
      rw [N.evalParagraph_append, hq', hq₂']; rfl⟩⟩

end IsCoherenceIso

/-- Carrying the identity into a context gives the identity. -/
theorem Context.map_id {x y : FreeMonoidalCategory G₀} :
    ∀ {a b : FreeMonoidalCategory G₀} (K : Context G₁ x y a b) (f : BinarySentence G₁ a b),
      K.map N o m (𝟙 (N.evalSentence o m f)) = 𝟙 (N.evalSentence o m (K.plug f))
  | _, _, .hole, _ => rfl
  | _, _, .after h K, f =>
    (congrArg (K.map N o m) (Bicategory.whiskerLeft_id _ _)).trans (map_id K (f.comp h))
  | _, _, .before h K, f =>
    (congrArg (K.map N o m) (Bicategory.id_whiskerRight _ _)).trans (map_id K (h.comp f))
  | _, _, .rightOf h K, f =>
    (congrArg (K.map N o m) (N.monoidal.tensor.map₂_id _)).trans (map_id K (h.tensor f))
  | _, _, .leftOf h K, f =>
    (congrArg (K.map N o m) (N.monoidal.tensor.map₂_id _)).trans (map_id K (f.tensor h))

/-- A context carries a coherence isomorphism to one. -/
theorem exists_isCoherenceIso_map {x y a b : FreeMonoidalCategory G₀} (K : Context G₁ x y a b)
    {f g : BinarySentence G₁ a b} {φ : N.evalSentence o m f ≅ N.evalSentence o m g}
    (h : IsCoherenceIso t φ) :
    ∃ ψ : N.evalSentence o m (K.plug f) ≅ N.evalSentence o m (K.plug g),
      IsCoherenceIso t ψ ∧ ψ.hom = K.map N o m φ.hom := by
  obtain ⟨⟨p, hp, hp'⟩, q, hq, hq'⟩ := h
  obtain ⟨p₂, hp₂, hp₂'⟩ := exists_isCoherence_paragraph_map K (t := t) p hp
  obtain ⟨q₂, hq₂, hq₂'⟩ := exists_isCoherence_paragraph_map K (t := t) q hq
  rw [hp'] at hp₂'
  rw [hq'] at hq₂'
  exact ⟨⟨K.map N o m φ.hom, K.map N o m φ.inv,
      by rw [← Context.map_comp, φ.hom_inv_id, Context.map_id],
      by rw [← Context.map_comp, φ.inv_hom_id, Context.map_id]⟩,
    ⟨⟨p₂, hp₂, hp₂'⟩, q₂, hq₂, hq₂'⟩, rfl⟩

namespace PartOperation

variable {a b c d c' d' e a' b' a'' b'' : FreeMonoidalCategory G₀}

/-- An operation is conjugate to itself. -/
theorem Conj.refl (F : PartOperation N o m a b a' b') : Conj t F F :=
  ⟨fun _ => Iso.refl _, fun _ => IsCoherenceIso.refl _, fun η => by simp⟩

/-- Conjugacy is symmetric. -/
theorem Conj.symm {F G : PartOperation N o m a b a' b'} (h : Conj t F G) : Conj t G F := by
  obtain ⟨φ, hφ, hn⟩ := h
  refine ⟨fun f => (φ f).symm, fun f => (hφ f).symm, fun {f g} η => ?_⟩
  rw [Iso.symm_hom, Iso.symm_hom, Iso.comp_inv_eq, Category.assoc, hn η, Iso.inv_hom_id_assoc]

/-- Conjugacy is transitive. -/
theorem Conj.trans {F G H : PartOperation N o m a b a' b'} (h₁ : Conj t F G) (h₂ : Conj t G H) :
    Conj t F H := by
  obtain ⟨φ, hφ, hn⟩ := h₁
  obtain ⟨ψ, hψ, hn'⟩ := h₂
  refine ⟨fun f => φ f ≪≫ ψ f, fun f => (hφ f).trans (hψ f), fun {f g} η => ?_⟩
  simp only [Iso.trans_hom, Category.assoc]
  rw [← Category.assoc, hn η, Category.assoc, hn' η]

/-- An operation may be done first. -/
theorem Conj.precomp {G H : PartOperation N o m a' b' a'' b''} (h : Conj t G H)
    (F : PartOperation N o m a b a' b') : Conj t (F.andThen G) (F.andThen H) :=
  let ⟨φ, hφ, hn⟩ := h
  ⟨fun f => φ (F.plug f), fun f => hφ (F.plug f), fun η => hn (F.map η)⟩

/-- A context may be put around. -/
theorem Conj.context {F G : PartOperation N o m a b a' b'} (h : Conj t F G)
    (K : Context G₁ a'' b'' a' b') : Conj t (F.andThen K.op) (G.andThen K.op) := by
  obtain ⟨φ, hφ, hn⟩ := h
  choose ψ hψ hψ' using fun f => exists_isCoherenceIso_map (t := t) K (hφ f)
  refine ⟨ψ, hψ, fun {f g} η => ?_⟩
  change K.map N o m (F.map η) ≫ (ψ g).hom = (ψ f).hom ≫ K.map N o m (G.map η)
  rw [hψ', hψ', ← Context.map_comp, ← Context.map_comp, hn η]

/-- Sentences composed after the part may be associated. -/
theorem conj_assocBefore (l : BinarySentence G₁ c d) (l' : BinarySentence G₁ b c) :
    Conj (t := t) (a := a) ((thenSentence l').andThen (thenSentence l))
      (thenSentence (l.comp l')) :=
  ⟨fun f => (N.evalSymbol₂ o m (.assocComp l l' f)).symm,
    fun _ => (IsCoherenceIso.symbol _).symm, fun η => associator_naturality_left η _ _⟩

/-- Sentences composed before the part may be associated. -/
theorem conj_assocAfter (h : BinarySentence G₁ d a) (h' : BinarySentence G₁ c d) :
    Conj (t := t) (b := b) ((afterSentence h).andThen (afterSentence h'))
      (afterSentence (h.comp h')) :=
  ⟨fun f => N.evalSymbol₂ o m (.assocComp f h h'),
    fun _ => IsCoherenceIso.symbol _, fun η => associator_inv_naturality_right _ _ η⟩

/-- Sentences composed after and before the part may be associated. -/
theorem conj_assocMiddle (l : BinarySentence G₁ b d) (h : BinarySentence G₁ c a) :
    Conj t ((thenSentence l).andThen (afterSentence h))
      ((afterSentence h).andThen (thenSentence l)) :=
  ⟨fun f => N.evalSymbol₂ o m (.assocComp l f h),
    fun _ => IsCoherenceIso.symbol _, fun η => associator_inv_naturality_middle _ η _⟩

/-- An identity after the part may be left out. -/
theorem conj_idThen :
    Conj (t := t) (N := N) (o := o) (m := m) (thenSentence (BinarySentence.id b))
      (PartOperation.refl a b) :=
  ⟨fun f => N.evalSymbol₂ o m (.leftUnitComp f),
    fun _ => IsCoherenceIso.symbol _, fun η => rightUnitor_naturality η⟩

/-- An identity before the part may be left out. -/
theorem conj_idAfter :
    Conj (t := t) (N := N) (o := o) (m := m) (afterSentence (BinarySentence.id a))
      (PartOperation.refl a b) :=
  ⟨fun f => N.evalSymbol₂ o m (.rightUnitComp f),
    fun _ => IsCoherenceIso.symbol _, fun η => leftUnitor_naturality η⟩

/-- A sentence after the part may be changed by a coherence isomorphism. -/
theorem conj_thenSentence {l l' : BinarySentence G₁ b c}
    {φ : N.evalSentence o m l ≅ N.evalSentence o m l'} (h : IsCoherenceIso t φ) :
    Conj (t := t) (a := a) (thenSentence l) (thenSentence l') := by
  choose ψ hψ hψ' using fun f : BinarySentence G₁ a b =>
    exists_isCoherenceIso_map (t := t) (Context.after f .hole) h
  refine ⟨ψ, hψ, fun {f g} η => ?_⟩
  rw [hψ', hψ']
  exact (whisker_exchange η φ.hom).symm

/-- A sentence before the part may be changed by a coherence isomorphism. -/
theorem conj_afterSentence {l l' : BinarySentence G₁ c a}
    {φ : N.evalSentence o m l ≅ N.evalSentence o m l'} (h : IsCoherenceIso t φ) :
    Conj (t := t) (b := b) (afterSentence l) (afterSentence l') := by
  choose ψ hψ hψ' using fun f : BinarySentence G₁ a b =>
    exists_isCoherenceIso_map (t := t) (Context.before f .hole) h
  refine ⟨ψ, hψ, fun {f g} η => ?_⟩
  rw [hψ', hψ']
  exact whisker_exchange φ.hom η

/-- A factor to the right of the part may be changed by a coherence isomorphism. -/
theorem conj_tensorRight {l l' : BinarySentence G₁ c d}
    {φ : N.evalSentence o m l ≅ N.evalSentence o m l'} (h : IsCoherenceIso t φ) :
    Conj (t := t) (a := a) (b := b) (tensorRight l) (tensorRight l') := by
  choose ψ hψ hψ' using fun f : BinarySentence G₁ a b =>
    exists_isCoherenceIso_map (t := t) (Context.rightOf f .hole) h
  refine ⟨ψ, hψ, fun {f g} η => ?_⟩
  rw [hψ', hψ']
  refine (tensorMap₂_comp _ η (𝟙 _) (𝟙 _) φ.hom).symm.trans (.trans ?_
    (tensorMap₂_comp _ (𝟙 _) η φ.hom (𝟙 _)))
  simp

/-- A tensor product of composites is the composite of the tensor products, the part being
applied last. -/
theorem conj_tensorComp (h : BinarySentence G₁ c a) (i : BinarySentence G₁ d' e)
    (j : BinarySentence G₁ c' d') :
    Conj (t := t) (b := b) ((tensorRight i).andThen (afterSentence (h.tensor j)))
      ((afterSentence h).andThen (tensorRight (i.comp j))) := by
  refine ⟨fun f => N.evalSymbol₂ o m (.tensorator f i h j), fun _ => IsCoherenceIso.symbol _,
    fun {f g} η => ?_⟩
  have H := tensorMap₂_whiskerLeft N.monoidal.tensor (N.evalSentence o m h)
    (N.evalSentence o m j) η (𝟙 (N.evalSentence o m i))
  rw [whiskerLeft_id] at H
  exact ((Iso.eq_inv_comp _).1 H).symm

/-- A tensor product of composites is the composite of the tensor products, the part being
applied first. -/
theorem conj_compTensor (l : BinarySentence G₁ b c) (i : BinarySentence G₁ d' e)
    (j : BinarySentence G₁ c' d') :
    Conj (t := t) (a := a) ((tensorRight j).andThen (thenSentence (l.tensor i)))
      ((thenSentence l).andThen (tensorRight (i.comp j))) := by
  refine ⟨fun f => N.evalSymbol₂ o m (.tensorator l i f j), fun _ => IsCoherenceIso.symbol _,
    fun {f g} η => ?_⟩
  have H := tensorMap₂_whiskerRight N.monoidal.tensor η (𝟙 (N.evalSentence o m j))
    (N.evalSentence o m l) (N.evalSentence o m i)
  rw [id_whiskerRight] at H
  exact ((Iso.eq_inv_comp _).1 H).symm

/-- The naturality of the associator moves a part from a product of three to the first factor. -/
theorem conj_assocNat (h : BinarySentence G₁ c c') (i : BinarySentence G₁ d d') :
    Conj (t := t) (a := a) (b := b)
      ((tensorRight (h.tensor i)).andThen (afterSentence (.word (.sym (.assoc a c d)))))
      (((tensorRight h).andThen (tensorRight i)).andThen
        (thenSentence (.word (.sym (.assoc b c' d'))))) := by
  refine ⟨fun f => N.evalSymbol₂ o m (.assocNat f h i), fun _ => IsCoherenceIso.symbol _,
    fun {f g} η => ?_⟩
  have H := app_whiskerLeft_naturality_inv N.monoidal.associator.hom
    (a := ((N.evalWord o a, N.evalWord o c), N.evalWord o d))
    (b := ((N.evalWord o b, N.evalWord o c'), N.evalWord o d'))
    ((η ×ₘ 𝟙 (N.evalSentence o m h)) ×ₘ 𝟙 (N.evalSentence o m i))
  refine Eq.trans ?_ H
  refine congrArg (· ≫ _) (congrArg (_ ◁ ·) (congrArg N.monoidal.tensor.map₂ ?_))
  exact Prod.ext rfl (N.monoidal.tensor.map₂_id _).symm

/-- The naturality of the braiding exchanges the part and a factor. -/
theorem conj_braidNat (h : BinarySentence G₁ c c') :
    Conj (t := t) (a := a) (b := b)
      ((tensorLeft h).andThen (afterSentence (.word (.sym (.braid a c)))))
      ((tensorRight h).andThen (thenSentence (.word (.sym (.braid b c'))))) := by
  refine ⟨fun f => N.evalSymbol₂ o m (.braidNat f h), fun _ => IsCoherenceIso.symbol _,
    fun {f g} η => ?_⟩
  exact app_whiskerLeft_naturality_inv N.symmetric.braiding.hom
    (a := (N.evalWord o a, N.evalWord o c)) (b := (N.evalWord o b, N.evalWord o c'))
    (η ×ₘ 𝟙 (N.evalSentence o m h))

/-- The naturality of the right unitor gives the part a factor. -/
theorem conj_rightUnit :
    Conj (t := t) (N := N) (o := o) (m := m)
      ((tensorRight (BinarySentence.id .unit)).andThen
        (afterSentence (.word (.sym (.rightUnitor a)))))
      (thenSentence (a := a) (.word (.sym (.rightUnitor b)))) := by
  refine ⟨fun f => N.evalSymbol₂ o m (.rightUnitNat f), fun _ => IsCoherenceIso.symbol _,
    fun {f g} η => ?_⟩
  exact app_whiskerLeft_naturality_inv N.monoidal.tensorUnit.rightUnitor.inv
    (a := N.evalWord o a) (b := N.evalWord o b) η

end PartOperation

end

end ShortProofs.TuraevViroExtended
