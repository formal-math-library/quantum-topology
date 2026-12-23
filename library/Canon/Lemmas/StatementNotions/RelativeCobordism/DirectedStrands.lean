/-
A strand without a direction, made of a directed strand and its dual.
-/
import Canon.Lemmas.StatementNotions.RelativeCobordism.DiagramValue

/-!
# Strands without directions

Let the letters of a category of words be the two directions of a strand, each the dual of the
other.  In the category of families of arrows between words the cups of both directions and the
caps of both directions pair the strand without a direction with itself.  A partial trace over it
is the family of the partial traces over the directed strands, so its curls, its twist and the
surgery relation are given by those of the directed strands.

## Main definitions

* `CategoryTheory.StrandCategory`: categories of words in two dual letters.

## Main results

* `CategoryTheory.StrandCategory.mem_val_rightPartialTrace`: the traces over a strand.
* `CategoryTheory.StrandCategory.isSurgeryStrand`: the surgery relation.
-/

universe v u

open CategoryTheory MonoidalCategory Pivotal

namespace CategoryTheory

/-- A category of words in two letters, the directions of a strand, which are dual to each
other. -/
class StrandCategory (C : Type u) [Category.{v} C] [MonoidalCategory C] [WordCategory C] where
  /-- The strand of a direction. -/
  strand : Bool → C
  length_strand (s : Bool) : WordCategory.length (strand s) = 1
  exists_strand {X : C} : WordCategory.length X = 1 → ∃ s, strand s = X
  strand_injective : Function.Injective strand
  /-- The cup and the cap of a direction. -/
  pairing (s : Bool) : ExactPairing (strand s) (strand !s)

namespace StrandCategory

open WordCategory WordCategory.Ends

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [WordCategory C] [StrandCategory C]

instance (s : Bool) : ExactPairing (strand s : C) (strand !s) := pairing s

/-- A strand is dual to the strand of the other direction on the other side as well. -/
instance pairing' : ∀ s : Bool, ExactPairing (strand (!s) : C) (strand s)
  | true => pairing false
  | false => pairing true

omit [StrandCategory C] in
theorem assoc_obj (X Y Z : C) : (X ⊗ Y) ⊗ Z = X ⊗ (Y ⊗ Z) :=
  (IsIdentity.exists_eq (α_ X Y Z).hom).1

theorem strand_tensor_injective {s s' : Bool} {X X' : C} (h : strand s ⊗ X = strand s' ⊗ X') :
    s = s' ∧ X = X' := by
  obtain ⟨h₁, h₂⟩ := tensor_injective ((length_strand s).trans (length_strand s').symm) h
  exact ⟨strand_injective h₁, h₂⟩

variable (C) in
/-- The cups of the two directions. -/
def cup : 𝟙_ (Ends C) ⟶ Ends.mk 1 ⊗ Ends.mk 1 where
  arrows := {c | ∃ s, Arrow.mk (η_ (strand s : C) (strand !s)) = c}
  length_left := by
    rintro _ ⟨s, rfl⟩
    exact length_unit
  length_right := by
    rintro _ ⟨s, rfl⟩
    exact (length_tensor _ _).trans (congrArg₂ (· + ·) (length_strand _) (length_strand _))

variable (C) in
/-- The caps of the two directions. -/
def cap : Ends.mk 1 ⊗ Ends.mk 1 ⟶ 𝟙_ (Ends C) where
  arrows := {c | ∃ s, Arrow.mk (ε_ (strand s : C) (strand !s)) = c}
  length_left := by
    rintro _ ⟨s, rfl⟩
    exact (length_tensor _ _).trans (congrArg₂ (· + ·) (length_strand _) (length_strand _))
  length_right := by
    rintro _ ⟨s, rfl⟩
    exact length_unit

theorem stack_cup_cap : stack (beside (ids C 1) (val (cup C))) (beside (val (cap C)) (ids C 1)) =
    ids C 1 := by
  have key : ∀ s : Bool, Arrow.mk ((strand !s : C) ◁ η_ (strand s) (strand !s) ≫
      eqToHom (assoc_obj _ _ _).symm ≫ ε_ (strand s) (strand !s) ▷ strand !s) =
      Arrow.mk (𝟙 (strand !s)) := fun s => by
    rw [IsIdentity.eq (eqToHom _) (α_ (strand !s : C) (strand s) (strand !s)).inv,
      ExactPairing.coevaluation_evaluation, mk_identity_comp, ← Category.id_comp (λ_ _).inv,
      mk_comp_identity]
  ext c
  simp only [mem_stack, mem_beside_ids, mem_ids_beside]
  constructor
  · rintro ⟨_, ⟨Z, hZ, _, ⟨s, rfl⟩, rfl⟩, _, ⟨_, ⟨s', rfl⟩, Z', hZ', rfl⟩, h, rfl⟩
    obtain ⟨t, rfl⟩ := exists_strand hZ
    obtain ⟨t', rfl⟩ := exists_strand hZ'
    obtain ⟨rfl, h'⟩ := strand_tensor_injective (h.trans (assoc_obj _ _ _))
    obtain ⟨rfl, h''⟩ := strand_tensor_injective h'
    obtain rfl := strand_injective h''
    exact ⟨_, length_strand _, (key s).symm⟩
  · rintro ⟨X, hX, rfl⟩
    obtain ⟨t, rfl⟩ := exists_strand hX
    obtain ⟨s, rfl⟩ : ∃ s, (!s) = t := ⟨!t, Bool.not_not t⟩
    exact ⟨_, ⟨_, length_strand _, _, ⟨s, rfl⟩, rfl⟩, _, ⟨_, ⟨s, rfl⟩, _, length_strand _, rfl⟩,
      (assoc_obj _ _ _).symm, key s⟩

theorem stack_cup_cap' : stack (beside (val (cup C)) (ids C 1)) (beside (ids C 1) (val (cap C))) =
    ids C 1 := by
  have key : ∀ s : Bool, Arrow.mk (η_ (strand s : C) (strand !s) ▷ strand s ≫
      eqToHom (assoc_obj _ _ _) ≫ strand s ◁ ε_ (strand s) (strand !s)) =
      Arrow.mk (𝟙 (strand s)) := fun s => by
    rw [IsIdentity.eq (eqToHom _) (α_ (strand s : C) (strand !s) (strand s)).hom,
      ExactPairing.evaluation_coevaluation, mk_identity_comp, ← Category.id_comp (ρ_ _).inv,
      mk_comp_identity]
  ext c
  simp only [mem_stack, mem_beside_ids, mem_ids_beside]
  constructor
  · rintro ⟨_, ⟨_, ⟨s, rfl⟩, Z, hZ, rfl⟩, _, ⟨Z', hZ', _, ⟨s', rfl⟩, rfl⟩, h, rfl⟩
    obtain ⟨t, rfl⟩ := exists_strand hZ
    obtain ⟨t', rfl⟩ := exists_strand hZ'
    obtain ⟨rfl, h'⟩ := strand_tensor_injective ((assoc_obj _ _ _).symm.trans h)
    obtain ⟨h'', h'''⟩ := strand_tensor_injective h'
    obtain rfl := Bool.not_inj h''
    obtain rfl := strand_injective h'''
    exact ⟨_, length_strand _, (key t).symm⟩
  · rintro ⟨X, hX, rfl⟩
    obtain ⟨s, rfl⟩ := exists_strand hX
    exact ⟨_, ⟨_, ⟨s, rfl⟩, _, length_strand _, rfl⟩, _, ⟨_, length_strand _, _, ⟨s, rfl⟩, rfl⟩,
      assoc_obj _ _ _, key s⟩

/-- A strand without a direction is dual to itself. -/
instance : ExactPairing (Ends.mk 1 : Ends C) (Ends.mk 1) where
  coevaluation' := cup C
  evaluation' := cap C
  coevaluation_evaluation' := hom_ext (by
    rw [val_comp, val_identity_comp, val_identity_comp]
    exact stack_cup_cap.trans (val_identity _).symm)
  evaluation_coevaluation' := hom_ext (by
    rw [val_comp, val_identity_comp, val_identity_comp]
    exact stack_cup_cap'.trans (val_identity _).symm)

/-- Parallel strands without directions have a left dual. -/
@[instance_reducible]
def hasLeftDual : (n : ℕ) → HasLeftDual (Ends.mk n : Ends C)
  | 0 => hasLeftDualUnit
  | n + 1 => @hasLeftDualTensor _ _ _ (Ends.mk n) (Ends.mk 1) (hasLeftDual n) ⟨Ends.mk 1⟩

instance : LeftRigidCategory (Ends C) where
  leftDual n := hasLeftDual n.number

section Trace

omit [StrandCategory C] in
theorem mk_rightPartialTrace {X Y A B : C} [ExactPairing X Y] [ExactPairing Y X]
    (f : A ⊗ X ⟶ B ⊗ X) : Arrow.mk (rightPartialTrace X Y f) = Arrow.mk (A ◁ η_ X Y ≫
      eqToHom (assoc_obj _ _ _).symm ≫ f ▷ Y ≫ eqToHom (assoc_obj _ _ _) ≫ B ◁ ε_ Y X) := by
  rw [rightPartialTrace, mk_identity_comp, IsIdentity.eq (eqToHom _) (α_ A X Y).inv,
    IsIdentity.eq (eqToHom _) (α_ B X Y).hom]
  simp only [← Category.assoc]
  rw [mk_comp_identity]

omit [StrandCategory C] in
theorem mk_leftPartialTrace {X Y A B : C} [ExactPairing X Y] [ExactPairing Y X]
    (f : X ⊗ A ⟶ X ⊗ B) : Arrow.mk (leftPartialTrace X Y f) = Arrow.mk (η_ Y X ▷ A ≫
      eqToHom (assoc_obj _ _ _) ≫ Y ◁ f ≫ eqToHom (assoc_obj _ _ _).symm ≫ ε_ X Y ▷ B) := by
  rw [leftPartialTrace, mk_identity_comp, IsIdentity.eq (eqToHom _) (α_ Y X A).hom,
    IsIdentity.eq (eqToHom _) (α_ Y X B).inv]
  simp only [← Category.assoc]
  rw [mk_comp_identity]

/-- The trace over a strand without a direction is the family of the traces over the directed
strands. -/
theorem mem_val_rightPartialTrace {m n : Ends C} (F : m ⊗ Ends.mk 1 ⟶ n ⊗ Ends.mk 1)
    {c : Arrow C} : c ∈ val (rightPartialTrace (Ends.mk 1) (Ends.mk 1) F) ↔
      ∃ (s : Bool) (X Y : C) (f : X ⊗ strand s ⟶ Y ⊗ strand s), length X = m.number ∧
        length Y = n.number ∧ Arrow.mk f ∈ val F ∧
          Arrow.mk (rightPartialTrace (strand s) (strand !s) f) = c := by
  have e : val (rightPartialTrace (Ends.mk 1) (Ends.mk 1) F) =
      stack (beside (ids C m.number) (val (cup C))) (stack (beside (val F) (ids C 1))
        (beside (ids C n.number) (val (cap C)))) := by
    simp only [rightPartialTrace]
    simp only [↓val_identity_comp, ↓val_comp_identity, val_comp, val_whiskerLeft, val_whiskerRight]
    rfl
  rw [e]
  simp only [mem_stack, mem_beside_ids, mem_ids_beside]
  constructor
  · rintro ⟨_, ⟨X, hX, _, ⟨s, rfl⟩, rfl⟩, _, ⟨_, ⟨f, hf, Z, hZ, rfl⟩, _, ⟨Y, hY, _, ⟨s', rfl⟩, rfl⟩,
      h, rfl⟩, h', rfl⟩
    have hl := Family.length_left F _ hf
    have hr := Family.length_right F _ hf
    obtain ⟨A, B, f⟩ := f
    obtain ⟨h₁, h₂⟩ := tensor_injective ((length_tensor _ _).trans ((congrArg₂ (· + ·) hX
      (length_strand s)).trans hl.symm)) ((assoc_obj _ _ _).trans h')
    change X ⊗ strand s = A at h₁
    subst h₁ h₂
    obtain ⟨h₃, h₄⟩ := tensor_injective (hr.trans ((length_tensor _ _).trans (congrArg₂ (· + ·) hY
      (length_strand (!s')))).symm) (h.trans (assoc_obj _ _ _).symm)
    change B = Y ⊗ strand !s' at h₃
    obtain rfl := strand_injective h₄
    subst h₃
    cases s
    · exact ⟨false, X, Y, f, hX, hY, hf, mk_rightPartialTrace _⟩
    · exact ⟨true, X, Y, f, hX, hY, hf, mk_rightPartialTrace _⟩
  · rintro ⟨s, X, Y, f, hX, hY, hf, rfl⟩
    refine ⟨_, ⟨X, hX, _, ⟨s, rfl⟩, rfl⟩, _, ⟨_, ⟨_, hf, _, length_strand (!s), rfl⟩, _,
      ⟨Y, hY, _, ⟨!s, rfl⟩, rfl⟩, ?_, rfl⟩, (assoc_obj _ _ _).symm, ?_⟩
    · cases s <;> exact assoc_obj _ _ _
    · rw [mk_rightPartialTrace]
      cases s <;> rfl

theorem mem_val_leftPartialTrace {m n : Ends C} (F : Ends.mk 1 ⊗ m ⟶ Ends.mk 1 ⊗ n)
    {c : Arrow C} : c ∈ val (leftPartialTrace (Ends.mk 1) (Ends.mk 1) F) ↔
      ∃ (s : Bool) (X Y : C) (f : strand s ⊗ X ⟶ strand s ⊗ Y), length X = m.number ∧
        length Y = n.number ∧ Arrow.mk f ∈ val F ∧
          Arrow.mk (leftPartialTrace (strand s) (strand !s) f) = c := by
  have e : val (leftPartialTrace (Ends.mk 1) (Ends.mk 1) F) =
      stack (beside (val (cup C)) (ids C m.number)) (stack (beside (ids C 1) (val F))
        (beside (val (cap C)) (ids C n.number))) := by
    simp only [leftPartialTrace]
    simp only [↓val_identity_comp, ↓val_comp_identity, val_comp, val_whiskerLeft, val_whiskerRight]
    rfl
  rw [e]
  simp only [mem_stack, mem_beside_ids, mem_ids_beside]
  constructor
  · rintro ⟨_, ⟨_, ⟨s', rfl⟩, X, hX, rfl⟩, _, ⟨_, ⟨Z, hZ, f, hf, rfl⟩, _, ⟨_, ⟨s, rfl⟩, Y, hY, rfl⟩,
      h, rfl⟩, h', rfl⟩
    obtain ⟨A, B, f⟩ := f
    obtain ⟨h₁, h₂⟩ := tensor_injective ((length_strand s').trans hZ.symm)
      ((assoc_obj _ _ _).symm.trans h')
    change _ = A at h₂
    subst h₁ h₂
    obtain ⟨h₃, h₄⟩ := tensor_injective ((length_strand s').trans (length_strand (!s)).symm)
      (h.trans (assoc_obj _ _ _))
    change B = _ at h₄
    obtain rfl := strand_injective h₃
    subst h₄
    cases s
    · exact ⟨false, X, Y, f, hX, hY, hf, mk_leftPartialTrace _⟩
    · exact ⟨true, X, Y, f, hX, hY, hf, mk_leftPartialTrace _⟩
  · rintro ⟨s, X, Y, f, hX, hY, hf, rfl⟩
    refine ⟨_, ⟨_, ⟨!s, rfl⟩, X, hX, rfl⟩, _, ⟨_, ⟨_, length_strand (!s), _, hf, rfl⟩, _,
      ⟨_, ⟨s, rfl⟩, Y, hY, rfl⟩, (assoc_obj _ _ _).symm, rfl⟩, ?_, ?_⟩
    · cases s <;> exact assoc_obj _ _ _
    · rw [mk_leftPartialTrace]
      cases s <;> rfl

end Trace

section Curls

variable [BraidedCategory C]

theorem mem_val_curlRight {c : Arrow C} : c ∈ val (Curl.curlRight (Ends.mk 1 : Ends C)) ↔
    ∃ s, Arrow.mk (rightPartialTrace (strand s : C) (strand !s) (β_ _ _).hom) = c := by
  have e : Curl.curlRight (Ends.mk 1 : Ends C) =
      rightPartialTrace (Ends.mk 1) (Ends.mk 1) (β_ (Ends.mk 1) (Ends.mk 1)).hom := by
    simp only [Curl.curlRight, Curl.curl, rightPartialTrace]
    monoidal
  rw [e, mem_val_rightPartialTrace]
  constructor
  · rintro ⟨s, X, Y, f, hX, hY, ⟨U, V, hU, hV, e⟩, rfl⟩
    obtain ⟨h₁, h₂⟩ := tensor_injective (hU.trans hX.symm) (congrArg Comma.left e)
    subst h₁ h₂
    obtain ⟨h₃, h₄⟩ := tensor_injective (hV.trans hY.symm) (congrArg Comma.right e)
    subst h₃ h₄
    cases e
    exact ⟨s, rfl⟩
  · rintro ⟨s, rfl⟩
    exact ⟨s, _, _, _, length_strand s, length_strand s,
      ⟨_, _, length_strand s, length_strand s, rfl⟩, rfl⟩

theorem mem_val_curlLeft {c : Arrow C} : c ∈ val (Curl.curlLeft (Ends.mk 1 : Ends C)) ↔
    ∃ s, Arrow.mk (leftPartialTrace (strand s : C) (strand !s) (β_ _ _).hom) = c := by
  have e : Curl.curlLeft (Ends.mk 1 : Ends C) =
      leftPartialTrace (Ends.mk 1) (Ends.mk 1) (β_ (Ends.mk 1) (Ends.mk 1)).hom := by
    simp only [Curl.curlLeft, leftPartialTrace]
    monoidal
  rw [e, mem_val_leftPartialTrace]
  constructor
  · rintro ⟨s, X, Y, f, -, -, ⟨U, V, hU, hV, e⟩, rfl⟩
    obtain ⟨h₁, h₂⟩ := tensor_injective (hU.trans (length_strand s).symm) (congrArg Comma.left e)
    subst h₁ h₂
    obtain ⟨h₃, h₄⟩ := tensor_injective (hV.trans (length_strand s).symm) (congrArg Comma.right e)
    subst h₃ h₄
    cases e
    exact ⟨s, rfl⟩
  · rintro ⟨s, rfl⟩
    exact ⟨s, _, _, _, length_strand s, length_strand s,
      ⟨_, _, length_strand s, length_strand s, rfl⟩, rfl⟩

/-- If the curls of the directed strands agree on the two sides, so do those of the strand without
a direction. -/
theorem curlRight_eq_curlLeft (h : ∀ s, rightPartialTrace (strand s : C) (strand !s) (β_ _ _).hom =
      leftPartialTrace (strand s : C) (strand !s) (β_ _ _).hom) :
    Curl.curlRight (Ends.mk 1 : Ends C) = Curl.curlLeft (Ends.mk 1) :=
  hom_ext (Set.ext fun c => by simp only [mem_val_curlRight, mem_val_curlLeft, h])

/-- If the curls of the directed strands are their twists, so is that of the strand without a
direction. -/
theorem twist_eq_curlRight {θ : 𝟭 C ≅ 𝟭 C} (h : ∀ s, θ.hom.app (strand s : C) =
      rightPartialTrace (strand s : C) (strand !s) (β_ _ _).hom) :
    (LinkedFamily.twist (Ends.twist θ) (Ends.mk 1)).hom = Curl.curlRight (Ends.mk 1 : Ends C) :=
  hom_ext (Set.ext fun c => by
    rw [mem_val_curlRight]
    constructor
    · rintro ⟨X, hX, rfl⟩
      obtain ⟨s, rfl⟩ := exists_strand hX
      exact ⟨s, congrArg Arrow.mk (h s).symm⟩
    · rintro ⟨s, rfl⟩
      exact ⟨_, length_strand s, congrArg Arrow.mk (h s)⟩)

end Curls

/-- If the directed strands are surgery strands, so is the strand without a direction. -/
theorem isSurgeryStrand {θ : 𝟭 C ≅ 𝟭 C}
    (h : ∀ s, LinkedFamily.IsSurgeryStrand θ (strand s : C) (strand !s)) :
    LinkedFamily.IsSurgeryStrand (Ends.twist θ) (Ends.mk 1) (Ends.mk 1) where
  pos n := hom_ext (Set.ext fun c => by
    rw [mem_val_rightPartialTrace]
    constructor
    · rintro ⟨s, X, Y, f, hX, hY, ⟨W, hW, e⟩, rfl⟩
      obtain rfl : W = X ⊗ strand s := congrArg Comma.left e
      obtain ⟨rfl, -⟩ := tensor_injective (hX.trans hY.symm) (congrArg Comma.right e)
      cases e
      exact ⟨X, hX, congrArg Arrow.mk ((h s).pos X).symm⟩
    · rintro ⟨X, hX, rfl⟩
      exact ⟨true, X, X, _, hX, hX, ⟨_, (length_tensor _ _).trans
        (congrArg₂ (· + ·) hX (length_strand _)), rfl⟩, congrArg Arrow.mk ((h true).pos X)⟩)
  neg n := hom_ext (Set.ext fun c => by
    rw [mem_val_rightPartialTrace]
    constructor
    · rintro ⟨s, X, Y, f, hX, hY, ⟨W, hW, e⟩, rfl⟩
      obtain rfl : W = X ⊗ strand s := congrArg Comma.left e
      obtain ⟨rfl, -⟩ := tensor_injective (hX.trans hY.symm) (congrArg Comma.right e)
      cases e
      exact ⟨X, hX, congrArg Arrow.mk ((h s).neg X).symm⟩
    · rintro ⟨X, hX, rfl⟩
      exact ⟨true, X, X, _, hX, hX, ⟨_, (length_tensor _ _).trans
        (congrArg₂ (· + ·) hX (length_strand _)), rfl⟩, congrArg Arrow.mk ((h true).neg X)⟩)

end StrandCategory

end CategoryTheory
