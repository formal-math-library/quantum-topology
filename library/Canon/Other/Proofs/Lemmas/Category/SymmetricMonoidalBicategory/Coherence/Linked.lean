import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.ExchangeNatural
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.Pull
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.TensorFunctor

/-!
# Words of exchanges linked by a 2-cell

Two parallel words are linked by a 2-cell when, for every pick of their target, they carry it back
to the same pick and leave words related by a move along which the two squares are natural. This
is closed under composition, inverses, whiskering and putting a letter in front, and holds for the
moves of the laws of composition.
-/

namespace Canon.SymmetricMonoidalBicategoryData.SwapWord

open CategoryTheory Bicategory

universe w v u o

variable {M : Type u} [Bicategory.{w, v} M] [SymmetricMonoidalBicategoryData M]
  {O : Type o} {obj : O → M}

variable (obj) in
/-- Two pulls of a pick agree on the position and differ by a move of the remaining words along
which the squares are natural. -/
inductive Pulled.Linked {x : O} {L L₂ L₂' : List O} {e e' : SwapWord L L₂} {P : Pick x L₂ L₂'}
    (θ : e.eval obj ≅ e'.eval obj) : Pulled obj e P → Pulled obj e' P → Prop
  /-- A common pick with a move between the remaining words. -/
  | mk {R : List O} {Q : Pick x L R} {r r' : SwapWord R L₂'}
      {s : BicatSquare (Q.eval obj) (P.eval obj) (e.eval obj)
        (tensorHom (r.eval obj) (𝟙 (obj x)))}
      {s' : BicatSquare (Q.eval obj) (P.eval obj) (e'.eval obj)
        (tensorHom (r'.eval obj) (𝟙 (obj x)))}
      (m : SwapMove r r')
      (h : BicatSquare.IsNatural s s' θ.hom (tensorHom₂ (m.eval obj).hom (𝟙 (𝟙 (obj x))))) :
      Pulled.Linked θ ⟨R, Q, r, s⟩ ⟨R, Q, r', s'⟩

/-- Two parallel words are linked by a 2-cell when all their pulls are. -/
def IsLinked {L L₂ : List O} {e e' : SwapWord L L₂} (θ : e.eval obj ≅ e'.eval obj) : Prop :=
  ∀ {x : O} {L₂' : List O} (P : Pick x L₂ L₂'), Pulled.Linked obj θ (pull obj e P) (pull obj e' P)

open HomFunctor in
/-- Tensoring on the right respects composition, naturally in both 1-morphisms. -/
theorem compTensorRight_natural {a₁ a₂ a₃ : M} {f f₁ : a₁ ⟶ a₂} {g g₁ : a₂ ⟶ a₃} (η : f ⟶ f₁)
    (θ : g ⟶ g₁) (c : M) :
    (tensorHom₂ η (𝟙 (𝟙 c)) ▷ tensorHom g (𝟙 c) ≫ tensorHom f₁ (𝟙 c) ◁ tensorHom₂ θ (𝟙 (𝟙 c))) ≫
        (compTensorRight f₁ g₁ c).hom =
      (compTensorRight f g c).hom ≫ tensorHom₂ (η ▷ g ≫ f₁ ◁ θ) (𝟙 (𝟙 c)) := by
  change _ ≫ (tensorComp f₁ (𝟙 c) g₁ (𝟙 c)).hom ≫ tensorHom₂ (𝟙 (f₁ ≫ g₁)) (λ_ (𝟙 c)).hom =
    ((tensorComp f (𝟙 c) g (𝟙 c)).hom ≫ tensorHom₂ (𝟙 (f ≫ g)) (λ_ (𝟙 c)).hom) ≫ _
  rw [Category.assoc, reassoc_of% (tensorComp_natural η (𝟙 (𝟙 c)) θ (𝟙 (𝟙 c))), Category.assoc,
    ← tensorHom₂_comp, ← tensorHom₂_comp]
  simp

variable {L L₂ L₃ : List O}

/-- A word is linked to itself by the identity. -/
theorem isLinked_refl (e : SwapWord L L₂) : IsLinked (Iso.refl (e.eval obj)) := fun {x} _ P =>
  .mk (.refl _) (by
    have h := HomFunctor.tensorHom₂_id ((pull obj e P).word.eval obj) (𝟙 (obj x))
    simpa only [SwapMove.eval, Iso.refl_hom, h] using
      BicatSquare.isNatural_refl (pull obj e P).square)

variable {x : O} {L₂' : List O}

/-- Linking at a pick is symmetric. -/
theorem Pulled.Linked.symm {e e' : SwapWord L L₂} {θ : e.eval obj ≅ e'.eval obj}
    {P : Pick x L₂ L₂'} {A : Pulled obj e P} {B : Pulled obj e' P} (h : Pulled.Linked obj θ A B) :
    Pulled.Linked obj θ.symm B A := by
  obtain ⟨m, k⟩ := h
  exact .mk m.symm (BicatSquare.IsNatural.inv_cells
    (q := tensorIso (m.eval obj) (Iso.refl _)) k)

/-- Linking at a pick is transitive. -/
theorem Pulled.Linked.trans {e e' e'' : SwapWord L L₂} {θ : e.eval obj ≅ e'.eval obj}
    {θ' : e'.eval obj ≅ e''.eval obj} {P : Pick x L₂ L₂'} {A : Pulled obj e P}
    {B : Pulled obj e' P} {C : Pulled obj e'' P} (h : Pulled.Linked obj θ A B)
    (h' : Pulled.Linked obj θ' B C) : Pulled.Linked obj (θ ≪≫ θ') A C := by
  obtain ⟨m, k⟩ := h
  cases h' with
  | mk m' k' =>
    refine .mk (m.trans m') ?_
    have := k.trans k'
    rwa [← HomFunctor.tensorHom₂_comp, Category.comp_id] at this

/-- A word in front preserves linking at a pick. -/
theorem linked_whiskerLeft (e : SwapWord L L₂) {p q : SwapWord L₂ L₃}
    {θ : p.eval obj ≅ q.eval obj} {P : Pick x L₃ L₂'}
    (h : Pulled.Linked obj θ (pull obj p P) (pull obj q P)) :
    Pulled.Linked obj (e := .comp e p) (e' := .comp e q) (whiskerLeftIso (e.eval obj) θ)
      (pull obj (.comp e p) P) (pull obj (.comp e q) P) := by
  simp only [pull]
  revert h
  generalize pull obj p P = A
  generalize pull obj q P = B
  rintro ⟨m, k⟩
  refine .mk (.whiskerLeft _ m) (BicatSquare.IsNatural.changeSides
    ((BicatSquare.isNatural_refl _).comp k) (by simp) ?_)
  simpa [SwapMove.eval, HomFunctor.tensorHom₂_id] using (compTensorRight_natural
    (𝟙 ((pull obj e ‹Pick _ L₂ _›).word.eval obj)) (m.eval obj).hom (obj _)).symm

/-- A word behind preserves linking at a pick, from linking at the pick carried back through it. -/
theorem linked_whiskerRight {p q : SwapWord L L₂} {θ : p.eval obj ≅ q.eval obj}
    (e : SwapWord L₂ L₃) {P : Pick x L₃ L₂'}
    (h : Pulled.Linked obj θ (pull obj p (pull obj e P).pick) (pull obj q (pull obj e P).pick)) :
    Pulled.Linked obj (e := .comp p e) (e' := .comp q e) (whiskerRightIso θ (e.eval obj))
      (pull obj (.comp p e) P) (pull obj (.comp q e) P) := by
  simp only [pull]
  revert h
  generalize pull obj e P = A
  generalize pull obj p A.pick = B
  generalize pull obj q A.pick = C
  rintro ⟨m, k⟩
  refine .mk (.whiskerRight m _) (BicatSquare.IsNatural.changeSides
    (k.comp (BicatSquare.isNatural_refl _)) (by simp) ?_)
  simpa [SwapMove.eval, HomFunctor.tensorHom₂_id] using (compTensorRight_natural
    (m.eval obj).hom (𝟙 (A.word.eval obj)) (obj _)).symm

/-- Linking is symmetric. -/
theorem IsLinked.symm {e e' : SwapWord L L₂} {θ : e.eval obj ≅ e'.eval obj} (h : IsLinked θ) :
    IsLinked θ.symm := fun P => (h P).symm

/-- Linking is transitive. -/
theorem IsLinked.trans {e e' e'' : SwapWord L L₂} {θ : e.eval obj ≅ e'.eval obj}
    {θ' : e'.eval obj ≅ e''.eval obj} (h : IsLinked θ) (h' : IsLinked θ') :
    IsLinked (θ ≪≫ θ') := fun P => (h P).trans (h' P)

/-- Linking is preserved by a word in front. -/
theorem IsLinked.whiskerLeft (e : SwapWord L L₂) {p q : SwapWord L₂ L₃}
    {θ : p.eval obj ≅ q.eval obj} (h : IsLinked θ) :
    IsLinked (e := .comp e p) (e' := .comp e q) (whiskerLeftIso (e.eval obj) θ) :=
  fun P => linked_whiskerLeft e (h P)

/-- Linking is preserved by a word behind. -/
theorem IsLinked.whiskerRight {p q : SwapWord L L₂} {θ : p.eval obj ≅ q.eval obj}
    (h : IsLinked θ) (e : SwapWord L₂ L₃) :
    IsLinked (e := .comp p e) (e' := .comp q e) (whiskerRightIso θ (e.eval obj)) :=
  fun _ => linked_whiskerRight e (h _)

end Canon.SymmetricMonoidalBicategoryData.SwapWord
