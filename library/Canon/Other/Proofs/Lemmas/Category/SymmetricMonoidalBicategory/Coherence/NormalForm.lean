import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.Laws

/-!
# Normal forms of words of exchanges

A normal form is a list of picks exhausting a list; it names a 1-morphism pushing the picked
letters to the right one after another. A word followed by a normal form of its target becomes a
normal form of its source. Moves that link their words respect this, so they all name one 2-cell.
-/

namespace Canon.SymmetricMonoidalBicategoryData.SwapWord

open CategoryTheory Bicategory

universe w v u o

variable {M : Type u} [Bicategory.{w, v} M] [SymmetricMonoidalBicategoryData M]
  {O : Type o} (obj : O → M)

/-- The product of the letters of a list, nested to the left and closed by the unit, the first
letter outermost. -/
@[reducible]
def leftNest : List O → M
  | [] => unit
  | x :: L => tensorObj (leftNest L) (obj x)

/-- A sequence of picks exhausting a list, listing the picked letters. -/
inductive Norm : List O → List O → Type o
  /-- Nothing is left. -/
  | nil : Norm [] []
  /-- A pick followed by picks of the other letters. -/
  | cons {x : O} {L R L' : List O} (P : Pick x L R) (N : Norm R L') : Norm L (x :: L')

/-- The 1-morphism of a normal form. -/
@[reducible]
def Norm.eval : ∀ {L L' : List O}, Norm L L' → (nest obj L ⟶ leftNest obj L')
  | _, _, .nil => 𝟙 _
  | _, _, .cons (x := x) P N => P.eval obj ≫ tensorHom (Norm.eval N) (𝟙 (obj x))

/-- The first position taken repeatedly. -/
@[reducible]
def Norm.ofList : ∀ L : List O, Norm L L
  | [] => .nil
  | _ :: L => .cons (.head L) (Norm.ofList L)

/-- The inverse of the 1-morphism of the normal form taking the first position repeatedly. -/
def Norm.ofListInv : ∀ L : List O,
    Σ g : leftNest obj L ⟶ nest obj L, WeakInverse ((Norm.ofList L).eval obj) g
  | [] => ⟨𝟙 _, ⟨(λ_ _).symm, λ_ _⟩⟩
  | x :: L =>
    let i := Norm.ofListInv L
    ⟨_, (braidingInverse (obj x) (nest obj L)).comp (i.2.tensorRight (obj x))⟩

variable {obj}

/-- A word carries the empty normal form back to the empty normal form. -/
def pullNil : ∀ {L L₂ : List O} (e : SwapWord L L₂) (N : Norm L₂ []),
    Σ n : Norm L [], (e.eval obj ≫ N.eval obj ≅ n.eval obj)
  | _, _, .id _, N => ⟨N, λ_ _⟩
  | _, _, .comp e e', N =>
    let r := pullNil e' N
    let r' := pullNil e r.1
    ⟨r'.1, α_ _ _ _ ≪≫ whiskerLeftIso _ r.2 ≪≫ r'.2⟩

/-- A word followed by a normal form of its target is a normal form of its source. -/
def pullNorm : ∀ {L L₂ L' : List O} (e : SwapWord L L₂) (N : Norm L₂ L'),
    Σ n : Norm L L', (e.eval obj ≫ N.eval obj ≅ n.eval obj)
  | _, _, _, e, .nil => pullNil e .nil
  | _, _, _, e, .cons (x := x) P N =>
    let A := pull obj e P
    let n := pullNorm A.word N
    ⟨.cons A.pick n.1, (α_ _ _ _).symm ≪≫ whiskerRightIso A.square _ ≪≫ α_ _ _ _ ≪≫
      whiskerLeftIso _ (compTensorRight _ _ (obj x) ≪≫ tensorIso n.2 (Iso.refl _))⟩

/-- The pulled normal form along a change of the pulled word by a linking cell. -/
theorem cons_eq {x : O} {L L₂ R R' L' : List O} {p q : SwapWord L L₂} {θ : p.eval obj ≅ q.eval obj}
    {P : Pick x L₂ R} {Q : Pick x L R'} {r r' : SwapWord R' R} (N : Norm R L') {n : Norm R' L'}
    (c : r'.eval obj ≫ N.eval obj ≅ n.eval obj)
    {s : BicatSquare (Q.eval obj) (P.eval obj) (p.eval obj)
      (tensorHom (r.eval obj) (𝟙 (obj x)))}
    {s' : BicatSquare (Q.eval obj) (P.eval obj) (q.eval obj)
      (tensorHom (r'.eval obj) (𝟙 (obj x)))}
    (m : r.eval obj ≅ r'.eval obj)
    (k : BicatSquare.IsNatural s s' θ.hom (tensorHom₂ m.hom (𝟙 (𝟙 (obj x))))) :
    (α_ _ _ _).symm ≪≫ whiskerRightIso s _ ≪≫ α_ _ _ _ ≪≫
        whiskerLeftIso _ (compTensorRight _ _ (obj x) ≪≫
          tensorIso (whiskerRightIso m _ ≪≫ c) (Iso.refl _)) =
      whiskerRightIso θ (P.eval obj ≫ tensorHom (N.eval obj) (𝟙 (obj x))) ≪≫
        (α_ _ _ _).symm ≪≫ whiskerRightIso s' _ ≪≫ α_ _ _ _ ≪≫
          whiskerLeftIso _ (compTensorRight _ _ (obj x) ≪≫ tensorIso c (Iso.refl _)) := by
  have h := compTensorRight_natural m.hom (𝟙 (N.eval obj)) (obj x)
  rw [HomFunctor.tensorHom₂_id, Bicategory.whiskerLeft_id, Category.comp_id,
    Bicategory.whiskerLeft_id, Category.comp_id] at h
  have e : tensorHom₂ (m.hom ▷ N.eval obj ≫ c.hom) (𝟙 (𝟙 (obj x))) =
      tensorHom₂ (m.hom ▷ N.eval obj) (𝟙 (𝟙 (obj x))) ≫ tensorHom₂ c.hom (𝟙 (𝟙 (obj x))) := by
    rw [← HomFunctor.tensorHom₂_comp, Category.comp_id]
  ext
  simp only [Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom, whiskerLeftIso_hom]
  change _ ≫ _ ≫ _ ≫ Q.eval obj ◁ ((compTensorRight _ _ (obj x)).hom ≫
    tensorHom₂ (m.hom ▷ N.eval obj ≫ c.hom) (𝟙 (𝟙 (obj x)))) = _
  rw [e, ← reassoc_of% h, Bicategory.whiskerLeft_comp, ← associator_naturality_middle_assoc,
    ← comp_whiskerRight_assoc, ← k, comp_whiskerRight, Category.assoc,
    associator_inv_naturality_left_assoc]
  rfl

variable {M : Type u} [Bicategory.{w, v} M] [SymmetricMonoidalBicategory M] {obj : O → M}

/-- A move into a word with the empty normal form commutes with pulling that form back. -/
theorem pullNil_eq : ∀ {L L₂ : List O} {p q : SwapWord L L₂} (m : SwapMove p q) (N : Norm L₂ []),
    pullNil (obj := obj) p N =
      ⟨(pullNil q N).1, whiskerRightIso (m.eval obj) _ ≪≫ (pullNil q N).2⟩
  | _, _, _, _, .involution _ _ _, N => nomatch N
  | _, _, _, _, .slide _ _ _, N => nomatch N
  | _, _, _, _, .braid _ _ _ _, N => nomatch N
  | _, _, _, _, .lift _ _, N => nomatch N
  | _, _, _, _, .liftComp _ _ _, N => nomatch N
  | _, _, _, _, .liftId _ _, N => nomatch N
  | _, _, _, _, .assoc _ _ _, _ =>
    congrArg (Sigma.mk _) (Iso.ext (by
      simp [SwapMove.eval, pullNil]))
  | _, _, _, _, .leftUnit _, _ =>
    congrArg (Sigma.mk _) (Iso.ext (by simp [SwapMove.eval, pullNil]))
  | _, _, _, _, .rightUnit _, _ =>
    congrArg (Sigma.mk _) (Iso.ext (by simp [SwapMove.eval, pullNil]))
  | _, _, _, _, .refl _, N => congrArg (Sigma.mk _) (Iso.ext (by simp [SwapMove.eval]))
  | _, _, _, _, .symm m, N => by
    rw [pullNil_eq m N]
    exact congrArg (Sigma.mk _) (Iso.ext (by simp [SwapMove.eval]))
  | _, _, _, _, .trans m n, N => by
    rw [pullNil_eq m N, pullNil_eq n N]
    exact congrArg (Sigma.mk _) (Iso.ext (by simp [SwapMove.eval]))
  | _, _, _, _, .whiskerLeft _ m, N => by
    simp only [pullNil]
    rw [pullNil_eq m N]
    exact congrArg (Sigma.mk _) (Iso.ext (by simp [SwapMove.eval]))
  | _, _, _, _, .whiskerRight m e, N => by
    simp only [pullNil]
    rw [pullNil_eq m (pullNil e N).1]
    exact congrArg (Sigma.mk _) (Iso.ext (by
      simp [SwapMove.eval, whisker_exchange_assoc]))

/-- Linked words have the same normal form, compatibly with the linking cell, when every move
links. -/
theorem pullNorm_eq (H : ∀ {L L₂ : List O} {p q : SwapWord L L₂} (m : SwapMove p q),
      IsLinked (m.eval obj)) :
    ∀ {L L₂ L' : List O} {p q : SwapWord L L₂} (m : SwapMove p q) (N : Norm L₂ L'),
      pullNorm (obj := obj) p N =
        ⟨(pullNorm q N).1, whiskerRightIso (m.eval obj) _ ≪≫ (pullNorm q N).2⟩
  | _, _, _, _, _, m, .nil => pullNil_eq m .nil
  | _, _, _, p, q, m, .cons (x := x) P N => by
    have k := H m P
    simp only [pullNorm]
    revert k
    generalize pull obj p P = A
    generalize pull obj q P = B
    rintro ⟨m', k⟩
    dsimp only
    rw [pullNorm_eq H m' N]
    exact congrArg (Sigma.mk _) (cons_eq N _ (m'.eval obj) k)

/-- Parallel moves name one 2-cell when every move links. -/
theorem eval_eq_of_isLinked (H : ∀ {L L₂ : List O} {p q : SwapWord L L₂} (m : SwapMove p q),
      IsLinked (m.eval obj))
    {L L₂ : List O} {p q : SwapWord L L₂} (m m' : SwapMove p q) : m.eval obj = m'.eval obj := by
  have h := (pullNorm_eq H m (Norm.ofList L₂)).symm.trans (pullNorm_eq H m' (Norm.ofList L₂))
  have h' := eq_of_heq (Sigma.mk.inj h).2
  refine Iso.ext (whiskerRight_injective_of_iso (Norm.ofListInv obj L₂).2.unit.symm ?_)
  simpa using congrArg Iso.hom h'

end Canon.SymmetricMonoidalBicategoryData.SwapWord
