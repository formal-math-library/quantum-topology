import Canon.Lemmas.Supergeometry.Fock.Bordism

/-!
# Copies of bordisms of finite sets

The Fock space of `n` copies of a bordism is the `n`-th tensor power of that of the bordism; for
negative `n` the signs are changed.

## Main definitions

* `Fock.Points.copies P n`, `Fock.Bordism.copies B n`
-/

open Module Function

noncomputable section

universe u

namespace Fock

/-- The involution of a disjoint union of sets with involutions. -/
abbrev sigmaNeg {ι : Type*} {X : ι → Type*} [∀ i, InvolutiveNeg (X i)] :
    InvolutiveNeg (Σ i, X i) where
  neg x := ⟨x.1, -x.2⟩
  neg_neg x := congrArg (Sigma.mk x.1) (neg_neg x.2)

attribute [local instance] sumNeg sigmaNeg

/-- The map of copies. -/
abbrev copy (n : ℤ) {X Y : Type*} (f : X → Y) : (Σ _ : Fin n.natAbs, X) → Σ _ : Fin n.natAbs, Y :=
  Sigma.map id fun _ => f

theorem bijective_copy {n : ℤ} {X Y : Type*} {f : X → Y} (hf : Bijective f) :
    Bijective (copy n f) := by
  refine ⟨?_, ?_⟩
  · rintro ⟨i, x⟩ ⟨j, y⟩ h
    obtain rfl : i = j := congrArg Sigma.fst h
    exact congrArg (Sigma.mk i) (hf.1 (eq_of_heq (Sigma.mk.inj h).2))
  · rintro ⟨i, y⟩
    obtain ⟨x, rfl⟩ := hf.2 y
    exact ⟨⟨i, x⟩, rfl⟩

theorem bijective_sumElim_copy {n : ℤ} {X Y Z : Type*} {f : X → Z} {g : Y → Z}
    (h : Bijective (Sum.elim f g)) : Bijective (Sum.elim (copy n f) (copy n g)) := by
  refine ⟨?_, ?_⟩
  · rintro (⟨i, x⟩ | ⟨i, x⟩) (⟨j, y⟩ | ⟨j, y⟩) e <;>
      obtain rfl : i = j := congrArg Sigma.fst e
    · exact congrArg (fun x => Sum.inl (Sigma.mk i x))
        (Sum.inl_injective (h.1 (a₁ := .inl x) (a₂ := .inl y) (eq_of_heq (Sigma.mk.inj e).2)))
    · exact (Sum.inl_ne_inr (h.1 (a₁ := .inl x) (a₂ := .inr y) (eq_of_heq (Sigma.mk.inj e).2))).elim
    · exact (Sum.inr_ne_inl (h.1 (a₁ := .inr x) (a₂ := .inl y) (eq_of_heq (Sigma.mk.inj e).2))).elim
    · exact congrArg (fun x => Sum.inr (Sigma.mk i x))
        (Sum.inr_injective (h.1 (a₁ := .inr x) (a₂ := .inr y) (eq_of_heq (Sigma.mk.inj e).2)))
  · rintro ⟨i, z⟩
    obtain ⟨x | x, rfl⟩ := h.2 z
    exacts [⟨.inl ⟨i, x⟩, rfl⟩, ⟨.inr ⟨i, x⟩, rfl⟩]

theorem IsEnds.comp {E E' X : Type*} [InvolutiveNeg E] [InvolutiveNeg E'] [InvolutiveNeg X]
    {x : E → X} {τ : E → ℝ} (h : IsEnds x τ) {d : E' → E} (hd : Bijective d)
    (hd' : ∀ e, d (-e) = -d e) : IsEnds (x ∘ d) (τ ∘ d) where
  map_neg e := (congrArg x (hd' e)).trans (h.map_neg _)
  sign_neg e := (congrArg τ (hd' e)).trans (h.sign_neg _)
  sign_mul_self e := h.sign_mul_self _
  eq_or e e' he := (h.eq_or _ _ he).imp_left (hd.1 ·)
  exists_other e := by
    obtain ⟨e', h₁, h₂⟩ := h.exists_other (d e)
    obtain ⟨e', rfl⟩ := hd.2 e'
    exact ⟨e', h₁, h₂⟩

theorem IsEnds.copies {E X : Type*} [InvolutiveNeg E] [InvolutiveNeg X] {x : E → X} {τ : E → ℝ}
    (h : IsEnds x τ) (n : ℤ) :
    IsEnds (copy n x) (fun e : Σ _ : Fin n.natAbs, E => n.sign * τ e.2) where
  map_neg e := congrArg (Sigma.mk e.1) (h.map_neg e.2)
  sign_neg e := congrArg ((n.sign : ℝ) * ·) (h.sign_neg e.2)
  sign_mul_self e := by
    have hn : n ≠ 0 := by
      rintro rfl
      exact e.1.elim0
    rw [mul_mul_mul_comm, h.sign_mul_self, mul_one, ← Int.cast_mul, ← Int.sign_mul,
      Int.sign_eq_one_of_pos (mul_self_pos.2 hn), Int.cast_one]
  eq_or := by
    rintro ⟨i, e⟩ ⟨j, e'⟩ he
    obtain rfl : i = j := congrArg Sigma.fst he
    exact (h.eq_or e e' (eq_of_heq (Sigma.mk.inj he).2)).imp (congrArg _) fun h' =>
      (congrArg ((n.sign : ℝ) * ·) h').trans (mul_neg _ _)
  exists_other e := by
    obtain ⟨e', h₁, h₂⟩ := h.exists_other e.2
    exact ⟨⟨e.1, e'⟩, congrArg (Sigma.mk e.1) h₁,
      (congrArg ((n.sign : ℝ) * ·) h₂).trans (mul_neg _ _)⟩

/-- Copies of a set of points, with the opposite signs if `n` is negative. -/
def Points.copies (P : Points.{u}) (n : ℤ) : Points.{u} where
  Point := Σ _ : Fin n.natAbs, P.Point
  sign p := n.sign * P.sign p.2

namespace Bordism

variable {P P' P'' Q Q' Q'' R : Points.{u}}

/-- Copies of a bordism. -/
def copies (B : Bordism P Q) (n : ℤ) : Bordism (P.copies n) (Q.copies n) where
  Piece := Σ _ : Fin n.natAbs, B.Piece
  source := copy n B.source
  target := copy n B.target
  isEnds := by
    have h := (B.isEnds.copies n).comp (Equiv.sigmaSumDistrib _ _).symm.bijective
      (by rintro (p | p) <;> rfl)
    refine (congrArg₂ IsEnds (funext ?_) (funext ?_)).mp h
    · rintro (p | p) <;> rfl
    · rintro (p | p)
      exacts [mul_neg _ _, rfl]

theorem IsGluing.copies {B₂ : Bordism Q R} {B₁ : Bordism P Q} {B : Bordism P R}
    {l : B₂.Piece → B.Piece} {r : B₁.Piece → B.Piece} (h : IsGluing B₂ B₁ B l r) (n : ℤ) :
    IsGluing (B₂.copies n) (B₁.copies n) (B.copies n) (copy n l) (copy n r) where
  left_neg x := congrArg (Sigma.mk x.1) (h.left_neg x.2)
  right_neg x := congrArg (Sigma.mk x.1) (h.right_neg x.2)
  left_target p := congrArg (Sigma.mk p.1) (h.left_target p.2)
  right_source p := congrArg (Sigma.mk p.1) (h.right_source p.2)
  left_source p := congrArg (Sigma.mk p.1) (h.left_source p.2)
  surjective := by
    rintro ⟨i, x⟩
    obtain ⟨x | x, rfl⟩ := h.surjective x
    exacts [⟨.inl ⟨i, x⟩, rfl⟩, ⟨.inr ⟨i, x⟩, rfl⟩]
  exists_eq g g' hg := by
    choose u hu hu' using fun i => h.exists_eq (fun x => g ⟨i, x⟩) (fun x => g' ⟨i, x⟩)
      fun p => hg ⟨i, p⟩
    exact ⟨fun x => u x.1 x.2, fun x => hu x.1 x.2, fun x => hu' x.1 x.2⟩

/-- Copies of a map. -/
def Map.copies {B' : Bordism P' Q'} {B : Bordism P Q} (φ : Map B' B) (n : ℤ) :
    Map (B'.copies n) (B.copies n) where
  onSource := copy n φ.onSource
  onTarget := copy n φ.onTarget
  onPiece := copy n φ.onPiece
  source_neg p := congrArg (Sigma.mk p.1) (φ.source_neg p.2)
  target_neg p := congrArg (Sigma.mk p.1) (φ.target_neg p.2)
  piece_neg x := congrArg (Sigma.mk x.1) (φ.piece_neg x.2)
  piece_source p := congrArg (Sigma.mk p.1) (φ.piece_source p.2)
  piece_target p := congrArg (Sigma.mk p.1) (φ.piece_target p.2)
  sign_source p := congrArg ((n.sign : ℝ) * ·) (φ.sign_source p.2)
  sign_target p := congrArg ((n.sign : ℝ) * ·) (φ.sign_target p.2)

theorem Map.IsIso.copies {B' : Bordism P' Q'} {B : Bordism P Q} {φ : Map B' B} (h : φ.IsIso)
    (n : ℤ) : (φ.copies n).IsIso :=
  ⟨bijective_copy (n := n) h.source, bijective_copy (n := n) h.target,
    bijective_copy (n := n) h.piece⟩

theorem Map.IsUnion.copies {B : Bordism P Q} {B' : Bordism P' Q'} {B'' : Bordism P'' Q''}
    {φ : Map B B''} {φ' : Map B' B''} (h : φ.IsUnion φ') (n : ℤ) :
    (φ.copies n).IsUnion (φ'.copies n) :=
  ⟨bijective_sumElim_copy (n := n) h.source, bijective_sumElim_copy (n := n) h.target,
    bijective_sumElim_copy (n := n) h.piece⟩

end Bordism

end Fock

end
