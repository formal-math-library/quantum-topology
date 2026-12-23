/-
Sets of arrows of a quiver and the localised algebras of quantum differential operators.
-/
import Canon.Lemmas.QuantumGroup.QuiverFrobenius.Hom

/-!
# The algebras of sets of arrows

For a set `p` of arrows, the matrices of `D_q(Mat(Q, d))°` at the arrows in `p` satisfy the
relations of the quiver with these arrows alone.  A family for the whole quiver is put together
from families for `p` and for its complement `p'`.

* `QuantumGroup.QuiverFrobenius.subquiver`: the quiver with the arrows in `p`.
* `QuantumGroup.QuiverFrobenius.subquiverMap`: its algebra maps to that of `Q`.
* `QuantumGroup.QuiverFrobenius.combineFamily`: a family from its two parts.
* `QuantumGroup.QuiverFrobenius.localizedInduction`: the generators and the inverse matrices
  generate.
-/

noncomputable section

universe u v

open Matrix SourceTargetQuiver

namespace QuantumGroup.QuiverFrobenius

/-- The quiver with the same vertices and the arrows in `p`. -/
abbrev subquiver (Q : SourceTargetQuiver.{u, v}) (p : Q.I₁ → Prop) : SourceTargetQuiver.{u, v} :=
  ⟨Q.I₀, {e // p e}, fun e => Q.s e, fun e => Q.t e⟩

variable {k : Type*} [CommRing k] {q : kˣ} {Q : SourceTargetQuiver.{u, v}} {d : Q.I₀ → ℕ}
  {p p' : Q.I₁ → Prop} {B : Type*}

/-- The matrices at the arrows in `p`. -/
def restrictFamily (p : Q.I₁ → Prop) (G : Q.MatrixFamily d B) :
    (subquiver Q p).MatrixFamily d B
  | .inl e => G (.inl e.1)
  | .inr e => G (.inr e.1)

section Combine

variable [DecidablePred p] (hc : ∀ e, p' e ↔ ¬ p e)

/-- A family for all arrows from families for `p` and for its complement. -/
def combineFamily (G : (subquiver Q p).MatrixFamily d B)
    (H : (subquiver Q p').MatrixFamily d B) : Q.MatrixFamily d B
  | .inl e => if h : p e then G (.inl ⟨e, h⟩) else H (.inl ⟨e, (hc e).2 h⟩)
  | .inr e => if h : p e then G (.inr ⟨e, h⟩) else H (.inr ⟨e, (hc e).2 h⟩)

variable {G : (subquiver Q p).MatrixFamily d B} {H : (subquiver Q p').MatrixFamily d B}
  {e : Q.I₁}

theorem combineFamily_inl_pos (h : p e) :
    combineFamily hc G H (.inl e) = G (.inl ⟨e, h⟩) := dif_pos h

theorem combineFamily_inr_pos (h : p e) :
    combineFamily hc G H (.inr e) = G (.inr ⟨e, h⟩) := dif_pos h

theorem combineFamily_inl_neg (h : ¬ p e) :
    combineFamily hc G H (.inl e) = H (.inl ⟨e, (hc e).2 h⟩) := dif_neg h

theorem combineFamily_inr_neg (h : ¬ p e) :
    combineFamily hc G H (.inr e) = H (.inr ⟨e, (hc e).2 h⟩) := dif_neg h

/-- Square matrices at one end of every arrow, from those for `p` and for its complement. -/
def combineEnd (r : Q.I₁ → Q.I₀)
    (Gs : ∀ e : {e // p e}, Matrix (Fin (d (r e))) (Fin (d (r e))) B)
    (Hs : ∀ e : {e // p' e}, Matrix (Fin (d (r e))) (Fin (d (r e))) B) (e : Q.I₁) :
    Matrix (Fin (d (r e))) (Fin (d (r e))) B :=
  if h : p e then Gs ⟨e, h⟩ else Hs ⟨e, (hc e).2 h⟩

end Combine

variable [Ring B] [Algebra k B] [DecidableEq Q.I₀]

variable [LinearOrder Q.I₁]

/-- The matrices at a set of arrows satisfy the relations of the smaller quiver. -/
theorem IsLocalizedFamily.restrict {G : Q.MatrixFamily d B}
    {Gs : ∀ e, Matrix (Fin (d (Q.s e))) (Fin (d (Q.s e))) B}
    {Gt : ∀ e, Matrix (Fin (d (Q.t e))) (Fin (d (Q.t e))) B}
    (h : IsLocalizedFamily q G Gs Gt) (p : Q.I₁ → Prop) :
    IsLocalizedFamily q (Q := subquiver Q p) (restrictFamily p G) (fun e => Gs e.1)
      (fun e => Gt e.1) where
  loop e he := h.loop e.1 he
  edge e he := h.edge e.1 he
  braid x y hxy := by
    rcases x with e | e <;> rcases y with f | f
    exacts [h.braid (.inl e.1) (.inl f.1) hxy, h.braid (.inl e.1) (.inr f.1) hxy,
      h.braid (.inr e.1) (.inl f.1) hxy, h.braid (.inr e.1) (.inr f.1) hxy]
  source_mul e := h.source_mul e.1
  mul_source e := h.mul_source e.1
  target_mul e := h.target_mul e.1
  mul_target e := h.mul_target e.1

variable (q Q d p)

/-- The algebra of a set of arrows maps to that of the quiver. -/
def subquiverMap :
    LocalizedQuantumQuiverAlgebra q (subquiver Q p) d →ₐ[k] LocalizedQuantumQuiverAlgebra q Q d :=
  localizedLift _ _ _ ((isLocalizedFamily_gen (q := q) (Q := Q) (d := d)).restrict p)

@[simp]
theorem subquiverMap_gen (x i j) :
    subquiverMap q Q d p (LocalizedQuantumQuiverAlgebra.gen q (subquiver Q p) d x i j) =
      restrictFamily p (LocalizedQuantumQuiverAlgebra.gen q Q d) x i j :=
  localizedLift_gen _ _ x i j

variable {q Q d}

/-- A property of `D_q(Mat(Q, d))°` kept by sums and products holds everywhere if it holds at
scalars, generators and entries of the inverse matrices. -/
theorem localizedInduction {motive : LocalizedQuantumQuiverAlgebra q Q d → Prop}
    (scalar : ∀ r : k, motive (algebraMap k _ r))
    (gen : ∀ x i j, motive (LocalizedQuantumQuiverAlgebra.gen q Q d x i j))
    (sourceInv : ∀ e i j, motive (genSourceInv q Q d e i j))
    (targetInv : ∀ e i j, motive (genTargetInv q Q d e i j))
    (add : ∀ a b, motive a → motive b → motive (a + b))
    (mul : ∀ a b, motive a → motive b → motive (a * b))
    (a : LocalizedQuantumQuiverAlgebra q Q d) : motive a := by
  obtain ⟨f, rfl⟩ := RingQuot.mkAlgHom_surjective k _ a
  induction f using FreeAlgebra.induction with
  | grade0 r =>
    rw [AlgHom.commutes]
    exact scalar r
  | grade1 z =>
    rcases z with ⟨x, i, j⟩ | ⟨e, i, j⟩ | ⟨e, i, j⟩
    exacts [gen x i j, sourceInv e i j, targetInv e i j]
  | mul a b ha hb =>
    rw [map_mul]
    exact mul _ _ ha hb
  | add a b ha hb =>
    rw [map_add]
    exact add _ _ ha hb

end QuantumGroup.QuiverFrobenius

end
