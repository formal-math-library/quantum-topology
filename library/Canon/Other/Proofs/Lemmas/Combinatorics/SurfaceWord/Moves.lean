import Canon.Other.Proofs.Lemmas.Combinatorics.SurfaceWord.Walk
import Mathlib.GroupTheory.PresentedGroup
import Mathlib.Tactic.Group

/-!
# The moves of the classification of surfaces

A substitution in the free group gathers two equal letters into a square, and another gathers two
interleaved pairs of opposite letters into a commutator. Neither move creates a second vertex.

## Main definitions

* `Canon.SurfaceWord.Related`: an automorphism of the free group carries one word to the other.

## Main results

* `Canon.SurfaceWord.related_square`, `Canon.SurfaceWord.related_commutator`: the two moves.
* `Canon.SurfaceWord.oneVertex_square`, `Canon.SurfaceWord.oneVertex_commutator`: they keep one
  vertex.
-/

namespace Canon.SurfaceWord

open FreeGroup

variable {α : Type*}

/-- An automorphism of the free group carries the first word to the second. -/
def Related (L K : List (α × Bool)) : Prop :=
  ∃ e : FreeGroup α ≃* FreeGroup α, e (FreeGroup.mk L) = FreeGroup.mk K

/-- Every word is related to itself. -/
theorem Related.refl (L : List (α × Bool)) : Related L L := ⟨MulEquiv.refl _, rfl⟩

/-- Being related is symmetric. -/
theorem Related.symm {L K : List (α × Bool)} (h : Related L K) : Related K L := by
  obtain ⟨e, he⟩ := h
  exact ⟨e.symm, by rw [← he, e.symm_apply_apply]⟩

/-- Being related is transitive. -/
theorem Related.trans {L K M : List (α × Bool)} (h : Related L K) (h' : Related K M) :
    Related L M := by
  obtain ⟨e, he⟩ := h
  obtain ⟨e', he'⟩ := h'
  exact ⟨e.trans e', by rw [MulEquiv.trans_apply, he, he']⟩

/-- A cyclic rotation is given by an inner automorphism. -/
theorem related_rotate (L K : List (α × Bool)) : Related (L ++ K) (K ++ L) :=
  ⟨MulAut.conj (FreeGroup.mk K), by
    rw [MulAut.conj_apply, ← mul_mk, ← mul_mk, ← mul_assoc, mul_inv_cancel_right]⟩

/-- Related words present isomorphic one-relator groups. -/
theorem Related.nonempty_mulEquiv {L K : List (α × Bool)} (h : Related L K) :
    Nonempty (PresentedGroup {FreeGroup.mk L} ≃* PresentedGroup {FreeGroup.mk K}) := by
  obtain ⟨e, he⟩ := h
  refine ⟨QuotientGroup.congr _ _ e ?_⟩
  have := Subgroup.map_normalClosure {FreeGroup.mk L} e.toMonoidHom e.surjective
  rwa [Set.image_singleton, MulEquiv.coe_toMonoidHom, he] at this

/-- A word is the product of its first letter and the rest. -/
theorem mk_cons (l : α × Bool) (L : List (α × Bool)) :
    FreeGroup.mk (l :: L) = FreeGroup.mk [l] * FreeGroup.mk L := rfl

/-- A letter with the opposite exponent is the inverse. -/
theorem mk_singleton_not (x : α) (s : Bool) :
    FreeGroup.mk [(x, !s)] = (FreeGroup.mk [(x, s)])⁻¹ := rfl

variable {V : Type*} {φ ψ : α × Bool → V}

/-- A path that ends at the vertex where all its letters lie starts there. -/
theorem IsWalk.eq_of_forall_eq {p c : V} {L : List (α × Bool)}
    (h : ∀ l ∈ L, ∀ b, φ (l.1, b) = c) (hw : IsWalk φ p L c) : p = c := by
  cases L with
  | nil => exact hw
  | cons l L => exact hw.1.symm.trans (h l List.mem_cons_self _)

/-- A generator can be replaced by itself multiplied on both sides by words in the others. -/
theorem exists_substitution (x : α) (s : Bool) {A B : List (α × Bool)}
    (hA : ∀ l ∈ A, l.1 ≠ x) (hB : ∀ l ∈ B, l.1 ≠ x) :
    ∃ e : FreeGroup α ≃* FreeGroup α,
      e (FreeGroup.mk [(x, s)]) = FreeGroup.mk A * FreeGroup.of x * FreeGroup.mk B ∧
      ∀ L : List (α × Bool), (∀ l ∈ L, l.1 ≠ x) → e (FreeGroup.mk L) = FreeGroup.mk L := by
  classical
  set M := FreeGroup.mk A * FreeGroup.of x * FreeGroup.mk B with hM
  set N := (FreeGroup.mk A)⁻¹ * FreeGroup.mk [(x, s)] * (FreeGroup.mk B)⁻¹ with hN
  let f := FreeGroup.lift fun y => if y = x then cond s M M⁻¹ else FreeGroup.of y
  let g := FreeGroup.lift fun y => if y = x then N else FreeGroup.of y
  have fix : ∀ (P : FreeGroup α) (L : List (α × Bool)), (∀ l ∈ L, l.1 ≠ x) →
      FreeGroup.lift (fun y => if y = x then P else FreeGroup.of y) (FreeGroup.mk L) =
        FreeGroup.mk L := fun P L hL => by
    conv_rhs => rw [← lift_of_apply (FreeGroup.mk L)]
    rw [lift_mk, lift_mk]
    congr 1
    exact List.map_congr_left fun l hl => by simp [hL l hl]
  have hfs : f (FreeGroup.mk [(x, s)]) = M := by cases s <;> simp [f, lift_mk]
  have hgM : g M = FreeGroup.mk [(x, s)] := by
    rw [hM, _root_.map_mul, _root_.map_mul, lift_apply_of, if_pos rfl, fix _ A hA, fix _ B hB, hN]
    group
  refine ⟨MonoidHom.toMulEquiv f g (FreeGroup.ext_hom _ _ fun y => ?_)
    (FreeGroup.ext_hom _ _ fun y => ?_), hfs, fix _⟩
  · rw [MonoidHom.comp_apply, lift_apply_of, MonoidHom.id_apply]
    by_cases hy : y = x
    · subst hy
      rw [if_pos rfl]
      cases s <;> simp only [cond_false, cond_true, _root_.map_inv, hgM] <;> rfl
    · simp [g, hy]
  · rw [MonoidHom.comp_apply, lift_apply_of, MonoidHom.id_apply]
    by_cases hy : y = x
    · subst hy
      rw [if_pos rfl, hN, _root_.map_mul, _root_.map_mul, _root_.map_inv, _root_.map_inv, hfs,
        fix _ A hA, fix _ B hB, hM]
      group
    · simp [f, hy]

/-- Two equal letters can be gathered into a square at the front. -/
theorem related_square {P U X Y : List (α × Bool)} {x : α} (s : Bool)
    (h : ∀ l ∈ P ++ U ++ X ++ Y, l.1 ≠ x) :
    Related (P ++ U ++ (x, s) :: (X ++ (x, s) :: Y))
      (P ++ (x, true) :: (x, true) :: (U ++ FreeGroup.invRev X ++ Y)) := by
  simp only [List.mem_append] at h
  obtain ⟨e, he, hfix⟩ := exists_substitution x s (A := FreeGroup.invRev U)
    (B := U ++ FreeGroup.invRev X)
    (fun l hl => by simp [FreeGroup.invRev] at hl; grind)
    (fun l hl => by simp [FreeGroup.invRev] at hl; grind)
  refine ⟨e, ?_⟩
  rw [← mul_mk, ← mul_mk, mk_cons (L := X ++ _), ← mul_mk, mk_cons (L := Y), ← mul_mk,
    mk_cons (L := (x, true) :: _), mk_cons (L := U ++ _ ++ _), ← mul_mk, ← mul_mk]
  simp only [_root_.map_mul, he, hfix P (fun l hl => h l (by simp [hl])),
    hfix U (fun l hl => h l (by simp [hl])), hfix X (fun l hl => h l (by simp [hl])),
    hfix Y (fun l hl => h l (by simp [hl])), ← inv_mk, ← mul_mk, FreeGroup.of]
  group

/-- Gathering a square does not create a vertex. -/
theorem oneVertex_square {P U X Y : List (α × Bool)} {x : α} (s : Bool)
    (h : ∀ l ∈ P ++ U ++ X ++ Y, l.1 ≠ x)
    (hv : OneVertex fun _ : Unit => P ++ U ++ (x, s) :: (X ++ (x, s) :: Y)) :
    OneVertex fun _ : Unit => P ++ (x, true) :: (x, true) :: (U ++ FreeGroup.invRev X ++ Y) := by
  classical
  simp only [List.mem_append] at h
  intro φ hφ
  obtain ⟨o, ho⟩ := hφ ()
  simp only [isWalk_append, isWalk_cons, Bool.not_true] at ho
  obtain ⟨p, hP, hx1, hx2, q', ⟨q, hU, hX⟩, hY⟩ := ho
  let φ' : α × Bool → Bool := fun l =>
    if l.1 = x then (if l.2 = s then q' else q) else φ l
  have key : ∀ {L : List (α × Bool)} {a b : Bool}, (∀ l ∈ L, l.1 ≠ x) → IsWalk φ a L b →
      IsWalk φ' a L b := fun {L a b} hL hw =>
    (isWalk_congr fun l hl c => by simp [φ', hL l hl]).2 hw
  have hc := hv φ' fun _ => by
    refine ⟨o, IsWalk.append (r := q) ((key (fun l hl => h l (by simp [hl])) hP).append
      (key (fun l hl => h l (by simp [hl])) ?_)) ⟨?_, ?_⟩⟩
    · have : φ (x, true) = p := hx2.symm.trans hx1
      exact this ▸ hU
    · cases s <;> simp [φ']
    · refine IsWalk.append (r := q) ?_ ⟨by cases s <;> simp [φ'], ?_⟩
      · simpa [φ'] using key (fun l hl => h l (by simp [hl])) (isWalk_invRev.1 hX)
      · simpa [φ'] using key (fun l hl => h l (by simp [hl])) hY
  have hq : ∀ l, φ' l = q := fun l => (hc l (x, !s)).trans (by cases s <;> simp [φ'])
  have hoff : ∀ y b, y ≠ x → φ (y, b) = q := fun y b hy => by
    simpa [φ', hy] using hq (y, b)
  have hp : φ (x, true) = q :=
    IsWalk.eq_of_forall_eq (fun l hl c => hoff _ _ (h l (by simp [hl]))) hU
  have hall : ∀ l, φ l = q := fun ⟨y, b⟩ => by
    by_cases hy : y = x
    · subst hy
      cases b
      · exact hx2.trans hp
      · exact hp
    · exact hoff _ _ hy
  exact fun l m => (hall l).trans (hall m).symm

/-- Two interleaved pairs of opposite letters can be gathered into a commutator at the front. -/
theorem related_commutator {P U X Y Z T : List (α × Bool)} {x y : α} (s t : Bool) (hxy : x ≠ y)
    (h : ∀ l ∈ P ++ U ++ X ++ Y ++ Z ++ T, l.1 ≠ x ∧ l.1 ≠ y) :
    Related (P ++ U ++ (x, s) :: (X ++ (y, t) :: (Y ++ (x, !s) :: (Z ++ (y, !t) :: T))))
      (P ++ (x, true) :: (y, true) :: (x, false) :: (y, false) :: (U ++ Z ++ Y ++ X ++ T)) := by
  simp only [List.mem_append] at h
  obtain ⟨e₁, h₁, fix₁⟩ := exists_substitution x s (A := FreeGroup.invRev U) (B := U ++ Z ++ Y)
    (fun l hl => by simp [FreeGroup.invRev] at hl; grind)
    (fun l hl => by simp at hl; grind)
  obtain ⟨e₂, h₂, fix₂⟩ := exists_substitution y t (A := FreeGroup.invRev (U ++ Z ++ Y ++ X))
    (B := U ++ Z) (fun l hl => by simp [FreeGroup.invRev] at hl; grind)
    (fun l hl => by simp at hl; grind)
  have hx : e₂ (FreeGroup.mk [(x, s)]) = FreeGroup.mk [(x, s)] := fix₂ _ (by simp [hxy])
  have hy : e₁ (FreeGroup.of y) = FreeGroup.of y := fix₁ [(y, true)] (by simp [Ne.symm hxy])
  have e₁fix := fun L (hL : ∀ l ∈ L, l ∈ P ++ U ++ X ++ Y ++ Z ++ T) =>
    fix₁ L fun l hl => (h l (by simpa only [List.mem_append] using hL l hl)).1
  have e₂fix := fun L (hL : ∀ l ∈ L, l ∈ P ++ U ++ X ++ Y ++ Z ++ T) =>
    fix₂ L fun l hl => (h l (by simpa only [List.mem_append] using hL l hl)).2
  refine ⟨e₂.trans e₁, ?_⟩
  have hxf : FreeGroup.mk [(x, false)] = (FreeGroup.of x)⁻¹ := rfl
  have hyf : FreeGroup.mk [(y, false)] = (FreeGroup.of y)⁻¹ := rfl
  have hxt : FreeGroup.mk [(x, true)] = FreeGroup.of x := rfl
  have hyt : FreeGroup.mk [(y, true)] = FreeGroup.of y := rfl
  rw [← mul_mk, ← mul_mk, mk_cons (x, s), ← mul_mk, mk_cons (y, t), ← mul_mk, mk_cons (x, !s),
    ← mul_mk, mk_cons (y, !t), mk_singleton_not, mk_singleton_not, ← mul_mk, mk_cons (x, true),
    mk_cons (y, true), mk_cons (x, false), mk_cons (y, false), hxf, hyf, hxt, hyt]
  simp only [← mul_mk, MulEquiv.trans_apply, _root_.map_mul, _root_.map_inv, h₂, hx,
    e₂fix P (by simp +contextual), e₂fix U (by simp +contextual), e₂fix X (by simp +contextual),
    e₂fix Y (by simp +contextual), e₂fix Z (by simp +contextual), e₂fix T (by simp +contextual),
    e₁fix P (by simp +contextual), e₁fix U (by simp +contextual), e₁fix X (by simp +contextual),
    e₁fix Y (by simp +contextual), e₁fix Z (by simp +contextual), e₁fix T (by simp +contextual),
    h₁, hy, ← inv_mk]
  group

/-- Gathering a commutator does not create a vertex. -/
theorem oneVertex_commutator {P U X Y Z T : List (α × Bool)} {x y : α} (s t : Bool) (hxy : x ≠ y)
    (h : ∀ l ∈ P ++ U ++ X ++ Y ++ Z ++ T, l.1 ≠ x ∧ l.1 ≠ y)
    (hv : OneVertex fun _ : Unit =>
      P ++ U ++ (x, s) :: (X ++ (y, t) :: (Y ++ (x, !s) :: (Z ++ (y, !t) :: T)))) :
    OneVertex fun _ : Unit =>
      P ++ (x, true) :: (y, true) :: (x, false) :: (y, false) :: (U ++ Z ++ Y ++ X ++ T) := by
  classical
  simp only [List.mem_append] at h
  intro φ hφ
  obtain ⟨o, ho⟩ := hφ ()
  simp only [isWalk_append, isWalk_cons, Bool.not_true, Bool.not_false] at ho
  obtain ⟨p, hP, hx, hy, hx', hy', v₅, ⟨v₄, ⟨v₃, ⟨v₂, hU, hZ⟩, hY⟩, hX⟩, hT⟩ := ho
  let φ' : α × Bool → Bool := fun l =>
    if l.1 = x then (if l.2 = s then v₄ else v₂) else
      if l.1 = y then (if l.2 = t then v₃ else v₅) else φ l
  have key : ∀ {L : List (α × Bool)} {a b : Bool}, (∀ l ∈ L, l.1 ≠ x ∧ l.1 ≠ y) →
      IsWalk φ a L b → IsWalk φ' a L b := fun {L a b} hL hw =>
    (isWalk_congr fun l hl c => by simp [φ', hL l hl]).2 hw
  have hp : φ (y, false) = p := by grind
  rw [hp] at hU
  have hc := hv φ' fun _ => by
    refine ⟨o, IsWalk.append ((key (fun l hl => h l (by simp [hl])) hP).append
      (key (fun l hl => h l (by simp [hl])) hU)) ⟨?_, ?_⟩⟩
    · cases s <;> simp [φ']
    refine IsWalk.append (r := v₅) ?_ ⟨?_, ?_⟩
    · simpa [φ'] using key (fun l hl => h l (by simp [hl])) hX
    · cases t <;> simp [φ', hxy.symm]
    refine IsWalk.append (r := v₄) ?_ ⟨?_, ?_⟩
    · simpa [φ', hxy.symm] using key (fun l hl => h l (by simp [hl])) hY
    · simp [φ']
    refine IsWalk.append (r := v₃) ?_ ⟨?_, ?_⟩
    · cases s <;> simpa [φ'] using key (fun l hl => h l (by simp [hl])) hZ
    · simp [φ', hxy.symm]
    · cases t <;> simpa [φ', hxy.symm] using key (fun l hl => h l (by simp [hl])) hT
  have hq : ∀ l, φ' l = v₂ := fun l => (hc l (x, !s)).trans (by cases s <;> simp [φ'])
  have hoff : ∀ z b, z ≠ x → z ≠ y → φ (z, b) = v₂ := fun z b hzx hzy => by
    simpa [φ', hzx, hzy] using hq (z, b)
  have hpv : p = v₂ := IsWalk.eq_of_forall_eq
    (fun l hl c => hoff _ _ (h l (by simp [hl])).1 (h l (by simp [hl])).2) hU
  have hall : ∀ l, φ l = v₂ := fun ⟨z, b⟩ => by
    by_cases hzx : z = x
    · subst hzx; cases b <;> grind
    by_cases hzy : z = y
    · subst hzy; cases b <;> grind
    exact hoff _ _ hzx hzy
  exact fun l m => (hall l).trans (hall m).symm

end Canon.SurfaceWord
