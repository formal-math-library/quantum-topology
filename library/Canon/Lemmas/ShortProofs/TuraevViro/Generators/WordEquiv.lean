/-
Every word in one letter is carried to a right-bracketed one by structure symbols.
-/
import Canon.Lemmas.BordismPresentation.Surfaces.Words
import Canon.Lemmas.ShortProofs.TuraevViro.Induction.Conjugation

/-!
# Structure equivalences of words

An equivalence made of structure symbols, their formal inverses, composites and tensor products
has, in every model, both composites isomorphic to identities by coherence isomorphisms.  Every
word in one letter has one to a word `circlesWord n`.

## Main definitions

* `ShortProofs.TuraevViroExtended.StructureEquiv`: the equivalences, with the sentences
  `StructureEquiv.hom` and `StructureEquiv.inv`.

## Main results

* `StructureEquiv.exists_isCoherenceIso`: the two composites.
* `ShortProofs.TuraevViroExtended.exists_structureEquiv_circlesWord`: the right bracketing.
-/

universe w v u₁ u

open CategoryTheory Bicategory
open scoped CategoryTheory.Prod

namespace ShortProofs.TuraevViroExtended

/-- An equivalence of words made of structure symbols. -/
inductive StructureEquiv {G₀ : Type u} :
    FreeMonoidalCategory G₀ → FreeMonoidalCategory G₀ → Type u
  /-- A structure symbol. -/
  | sym {a b : FreeMonoidalCategory G₀} (s : BinaryWord₁.Symbol G₀ a b) : StructureEquiv a b
  /-- The formal inverse of a structure symbol. -/
  | symInv {a b : FreeMonoidalCategory G₀} (s : BinaryWord₁.Symbol G₀ a b) : StructureEquiv b a
  /-- One equivalence after another. -/
  | trans {a b c : FreeMonoidalCategory G₀} (p : StructureEquiv a b) (q : StructureEquiv b c) :
      StructureEquiv a c
  /-- Two equivalences side by side. -/
  | tensor {a b a' b' : FreeMonoidalCategory G₀} (p : StructureEquiv a b)
      (q : StructureEquiv a' b') : StructureEquiv (a.tensor a') (b.tensor b')

namespace StructureEquiv

variable {G₀ : Type u} (G₁ : FreeMonoidalCategory G₀ → FreeMonoidalCategory G₀ → Type u)

/-- The sentence of an equivalence. -/
def hom : ∀ {a b : FreeMonoidalCategory G₀}, StructureEquiv a b → BinarySentence G₁ a b
  | _, _, .sym s => .word (.sym s)
  | _, _, .symInv s => .word (.symInv s)
  | _, _, .trans p q => (q.hom).comp p.hom
  | _, _, .tensor p q => p.hom.tensor q.hom

/-- The sentence of the inverse equivalence. -/
def inv : ∀ {a b : FreeMonoidalCategory G₀}, StructureEquiv a b → BinarySentence G₁ b a
  | _, _, .sym s => .word (.symInv s)
  | _, _, .symInv s => .word (.sym s)
  | _, _, .trans p q => (p.inv).comp q.inv
  | _, _, .tensor p q => p.inv.tensor q.inv

variable {G₁} {N : SymMonBicat.{w, v, u₁}} {o : G₀ → N.carrier}
  {m : ∀ {a b : FreeMonoidalCategory G₀}, G₁ a b → (N.evalWord o a ⟶ N.evalWord o b)}
  {G₂ : ∀ {a b : FreeMonoidalCategory G₀}, BinarySentence G₁ a b →
    BinarySentence G₁ a b → Type u}
  {t : ∀ {a b : FreeMonoidalCategory G₀} {f g : BinarySentence G₁ a b}, G₂ f g →
    (N.evalSentence o m f ⟶ N.evalSentence o m g)}

/-- A context carries sentences joined by a coherence isomorphism to such sentences. -/
theorem exists_isCoherenceIso_context {x y a b : FreeMonoidalCategory G₀}
    (K : Context G₁ x y a b) {f g : BinarySentence G₁ a b}
    (h : ∃ φ : N.evalSentence o m f ≅ N.evalSentence o m g, IsCoherenceIso t φ) :
    ∃ φ : N.evalSentence o m (K.plug f) ≅ N.evalSentence o m (K.plug g), IsCoherenceIso t φ :=
  let ⟨_, hφ⟩ := h
  let ⟨ψ, hψ, _⟩ := exists_isCoherenceIso_map (t := t) K hφ
  ⟨ψ, hψ⟩

/-- The cancellation of the inner pair of two cancelling pairs. -/
theorem exists_isCoherenceIso_cancel {a b c : FreeMonoidalCategory G₀}
    (p : BinarySentence G₁ a b) (p' : BinarySentence G₁ b a) (q : BinarySentence G₁ b c)
    (q' : BinarySentence G₁ c b)
    (hp : ∃ φ : N.evalSentence o m (p'.comp p) ≅ N.evalSentence o m (BinarySentence.id a),
      IsCoherenceIso t φ)
    (hq : ∃ φ : N.evalSentence o m (q'.comp q) ≅ N.evalSentence o m (BinarySentence.id b),
      IsCoherenceIso t φ) :
    ∃ φ : N.evalSentence o m ((p'.comp q').comp (q.comp p)) ≅
      N.evalSentence o m (BinarySentence.id a), IsCoherenceIso t φ := by
  obtain ⟨φ, hφ⟩ := exists_isCoherenceIso_context (t := t) (.before p' (.after p .hole)) hq
  obtain ⟨θ, hθ⟩ := exists_isCoherenceIso_context (t := t) (.after p .hole)
    ⟨_, IsCoherenceIso.symbol (BinaryWord₂.Symbol.assocComp p' q' q)⟩
  obtain ⟨ψ, hψ⟩ := exists_isCoherenceIso_context (t := t) (.after p .hole)
    ⟨_, IsCoherenceIso.symbol (BinaryWord₂.Symbol.rightUnitComp p')⟩
  obtain ⟨χ, hχ⟩ := hp
  exact ⟨_, (IsCoherenceIso.symbol (.assocComp (p'.comp q') q p)).symm.trans
    (hθ.trans (hφ.trans (hψ.trans hχ)))⟩

/-- Both composites of an equivalence are coherently isomorphic to identities. -/
theorem exists_isCoherenceIso : ∀ {a b : FreeMonoidalCategory G₀} (p : StructureEquiv a b),
    (∃ φ : N.evalSentence o m ((p.inv G₁).comp (p.hom G₁)) ≅
        N.evalSentence o m (BinarySentence.id a), IsCoherenceIso t φ) ∧
      ∃ φ : N.evalSentence o m ((p.hom G₁).comp (p.inv G₁)) ≅
        N.evalSentence o m (BinarySentence.id b), IsCoherenceIso t φ
  | _, _, .sym s =>
    ⟨⟨_, (IsCoherenceIso.symbol (.unit s)).symm⟩, ⟨_, IsCoherenceIso.symbol (.counit s)⟩⟩
  | _, _, .symInv s =>
    ⟨⟨_, IsCoherenceIso.symbol (.counit s)⟩, ⟨_, (IsCoherenceIso.symbol (.unit s)).symm⟩⟩
  | _, _, .trans p q =>
    ⟨exists_isCoherenceIso_cancel _ _ _ _ (exists_isCoherenceIso p).1 (exists_isCoherenceIso q).1,
      exists_isCoherenceIso_cancel _ _ _ _ (exists_isCoherenceIso q).2 (exists_isCoherenceIso p).2⟩
  | _, _, .tensor (a := a) (b := b) (a' := a') (b' := b') p q => by
    obtain ⟨⟨φ, hφ⟩, ⟨ψ, hψ⟩⟩ := exists_isCoherenceIso p
    obtain ⟨⟨φ', hφ'⟩, ⟨ψ', hψ'⟩⟩ := exists_isCoherenceIso q
    refine ⟨?_, ?_⟩
    · obtain ⟨χ, hχ⟩ := exists_isCoherenceIso_context (t := t)
        (.leftOf ((q.inv G₁).comp (q.hom G₁)) .hole) ⟨φ, hφ⟩
      obtain ⟨χ', hχ'⟩ := exists_isCoherenceIso_context (t := t)
        (.rightOf (BinarySentence.id a) .hole) ⟨φ', hφ'⟩
      exact ⟨_, (IsCoherenceIso.symbol
        (.tensorator (p.inv G₁) (q.inv G₁) (p.hom G₁) (q.hom G₁))).trans
          (hχ.trans (hχ'.trans (IsCoherenceIso.symbol (.tensorUnit a a')).symm))⟩
    · obtain ⟨χ, hχ⟩ := exists_isCoherenceIso_context (t := t)
        (.leftOf ((q.hom G₁).comp (q.inv G₁)) .hole) ⟨ψ, hψ⟩
      obtain ⟨χ', hχ'⟩ := exists_isCoherenceIso_context (t := t)
        (.rightOf (BinarySentence.id b) .hole) ⟨ψ', hψ'⟩
      exact ⟨_, (IsCoherenceIso.symbol
        (.tensorator (p.hom G₁) (q.hom G₁) (p.inv G₁) (q.inv G₁))).trans
          (hχ.trans (hχ'.trans (IsCoherenceIso.symbol (.tensorUnit b b')).symm))⟩

end StructureEquiv

open BordismPresentation.Surfaces in
/-- The product of two right-bracketed words is carried to one. -/
theorem nonempty_structureEquiv_tensor_circlesWord : ∀ k l : ℕ,
    Nonempty (StructureEquiv ((circlesWord k).tensor (circlesWord l)) (circlesWord (k + l)))
  | 0, l => by rw [Nat.zero_add]; exact ⟨.sym (.leftUnitor _)⟩
  | k + 1, l => by
    obtain ⟨e⟩ := nonempty_structureEquiv_tensor_circlesWord k l
    rw [Nat.add_right_comm]
    exact ⟨.trans (.sym (.assoc (.of PUnit.unit) (circlesWord k) (circlesWord l)))
      (.tensor (.sym (.id (.of PUnit.unit))) e)⟩

open BordismPresentation.Surfaces in
/-- Every word in one letter is carried to a right-bracketed one by structure symbols. -/
theorem exists_structureEquiv_circlesWord : ∀ a : FreeMonoidalCategory PUnit.{1},
    ∃ n, Nonempty (StructureEquiv a (circlesWord n))
  | .unit => ⟨0, ⟨.sym (.id _)⟩⟩
  | .of _ => ⟨1, ⟨.sym (.rightUnitor _)⟩⟩
  | .tensor a b =>
    let ⟨k, ⟨p⟩⟩ := exists_structureEquiv_circlesWord a
    let ⟨l, ⟨q⟩⟩ := exists_structureEquiv_circlesWord b
    let ⟨e⟩ := nonempty_structureEquiv_tensor_circlesWord k l
    ⟨k + l, ⟨.trans (.tensor p q) e⟩⟩

end ShortProofs.TuraevViroExtended
