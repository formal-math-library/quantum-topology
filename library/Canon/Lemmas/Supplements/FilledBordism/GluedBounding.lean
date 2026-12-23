/-
Bounding manifolds of two closed manifolds with a common piece, glued along the piece.
-/
import Canon.Lemmas.Bordism.GluingAssoc
import Canon.Lemmas.Bordism.Reverse
import Canon.Lemmas.BordismPresentation.Signature.PieceGluing.HomGluing

/-!
# Bounding manifolds glued along a common piece

The closed manifolds `X ∪ -Y` and `Y ∪ X'` bound.  Glued along `Y`, the two bounding manifolds
bound `X ∪ X'`.

## Main results

* `Supplements.exists_isGluing_assoc_symm`: associativity of gluing.
* `Supplements.exists_glued_bounding`.
-/

open Set Function BordismB BordismPresentation.Signature
open Manifold (halfLineMk)
open scoped Manifold ContDiff

noncomputable section

namespace Supplements

section Assoc

variable {m : ℕ} {M N P Q : ClosedOrientedManifold m} {W₁ : BordismB M N} {W₂ : BordismB N P}
  {W₃ : BordismB P Q} {X₁₂ : BordismB M P} {X₂₃ : BordismB N Q} {Z : BordismB M Q}

/-- A gluing of the reversed bordisms in the opposite order is one of the bordisms. -/
theorem isGluing_of_reverse {j₁ : W₁.carrier → X₁₂.carrier} {j₂ : W₂.carrier → X₁₂.carrier}
    (h : IsGluing W₂.reverse W₁.reverse X₁₂.reverse j₂ j₁) : IsGluing W₁ W₂ X₁₂ j₁ j₂ := by
  obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆⟩ := h.reverse
  exact ⟨h₁, h₂, h₃, fun w hw => ⟨(h₄ w hw).1, Manifold.Orientation.preservesAt_neg_neg_iff.1
    (Manifold.Orientation.preservesAt_neg_neg_iff.1 (h₄ w hw).2)⟩,
    fun w hw => ⟨(h₅ w hw).1, Manifold.Orientation.preservesAt_neg_neg_iff.1
    (Manifold.Orientation.preservesAt_neg_neg_iff.1 (h₅ w hw).2)⟩, h₆⟩

/-- **Associativity of gluing**, in the other direction: `W₁ ∪ (W₂ ∪ W₃)` is a gluing of `W₁ ∪ W₂`
and `W₃`. -/
theorem exists_isGluing_assoc_symm {i₁ : W₁.carrier → X₁₂.carrier} {i₂ : W₂.carrier → X₁₂.carrier}
    {l₂ : W₂.carrier → X₂₃.carrier} {l₃ : W₃.carrier → X₂₃.carrier} {k₁ : W₁.carrier → Z.carrier}
    {k₂₃ : X₂₃.carrier → Z.carrier} (h₁₂ : IsGluing W₁ W₂ X₁₂ i₁ i₂)
    (h₂₃ : IsGluing W₂ W₃ X₂₃ l₂ l₃) (h : IsGluing W₁ X₂₃ Z k₁ k₂₃) :
    ∃ k₁₂ : X₁₂.carrier → Z.carrier, IsGluing X₁₂ W₃ Z k₁₂ (k₂₃ ∘ l₃) ∧
      (∀ w, k₁₂ (i₁ w) = k₁ w) ∧ ∀ w, k₁₂ (i₂ w) = k₂₃ (l₂ w) :=
  ⟨_, isGluing_of_reverse (h₂₃.reverse.assoc h₁₂.reverse h.reverse),
    IsGluing.assocMap_right h₂₃.reverse h₁₂.reverse h.reverse,
    IsGluing.assocMap_left h₂₃.reverse h₁₂.reverse h.reverse⟩

end Assoc

variable {m : ℕ} {L M N Q : ClosedOrientedManifold m} [IsEmpty L.carrier] [IsEmpty N.carrier]
  [IsEmpty Q.carrier] {X : BordismB L M} {Y : BordismB N M} {X' : BordismB M Q}
  {K : BordismB L N} {K' : BordismB N Q} {P : BordismB L Q} {a : X.carrier → K.carrier}
  {b : Y.carrier → K.carrier} {b' : Y.carrier → K'.carrier} {a' : X'.carrier → K'.carrier}
  {u : X.carrier → P.carrier} {v : X'.carrier → P.carrier}

/-- **Bounding manifolds of two closed manifolds glue along a common piece.** -/
theorem exists_glued_bounding (h : IsGluing X Y.reverse K a b) (h' : IsGluing Y X' K' b' a')
    (hP : IsGluing X X' P u v) (A : Bounding (𝓡∂ (m + 1)) K.carrier K.orientation)
    (B : Bounding (𝓡∂ (m + 1)) K'.carrier K'.orientation) :
    ∃ (Z : Bounding (𝓡∂ (m + 1)) P.carrier P.orientation) (k : A.carrier → Z.carrier)
      (k' : B.carrier → Z.carrier),
      IsPieceGluing ((𝓡∂ 1).prod (𝓡∂ (m + 1))) (𝓡∂ (m + 1)) (A.collar ∘ Prod.map id b)
        (B.collar ∘ Prod.map id b') A.orientation B.orientation Z.orientation k k' ∧
      (∀ x, Z.collar (halfLineMk 0, u x) = k (A.collar (halfLineMk 0, a x))) ∧
      ∀ x, Z.collar (halfLineMk 0, v x) = k' (B.collar (halfLineMk 0, a' x)) := by
  have hempty : ∀ {S T : ClosedOrientedManifold m} [IsEmpty S.carrier] [IsEmpty T.carrier]
      (W : BordismB S T), BoundarylessManifold (𝓡∂ (m + 1)) W.carrier := fun {S T} _ _ W => by
    refine ModelWithCorners.Boundaryless.of_boundary_eq_empty ?_
    rw [W.boundary_eq]
    exact union_empty_iff.2 ⟨eq_empty_of_forall_notMem fun _ ⟨p, _⟩ => isEmptyElim p.2,
      eq_empty_of_forall_notMem fun _ ⟨p, _⟩ => isEmptyElim p.2⟩
  have := hempty P
  have hY : (𝓡∂ (m + 1)).boundary Y.carrier = Y.outCollar '' {p | p.1.1 0 = 0} := by
    rw [Y.boundary_eq]
    exact union_eq_right.2 (by rintro _ ⟨p, -, -⟩; exact isEmptyElim p.2)
  by_cases hne : Nonempty P.carrier
  · obtain ⟨Z, k, k', -, -, hZ, hu, hv, -⟩ := exists_gluing_of_seams h.isSeamGluing
      h'.isSeamGluing (Manifold.Orientation.neg_neg _).symm hP.isSeamGluing
      X.isLocalDiffeomorph_outCollar X.injective_outCollar X'.isLocalDiffeomorph_inCollar
      X'.injective_inCollar Y.isLocalDiffeomorph_outCollar Y.injective_outCollar hY (fun _ => hne)
      A.isLocalDiffeomorph_collar A.injective_collar A.reverses_collar A.boundary_eq
      B.isLocalDiffeomorph_collar B.injective_collar B.reverses_collar B.boundary_eq
    exact ⟨Z, k, k', hZ, hu, hv⟩
  · -- the piece is all of the boundary
    rw [not_nonempty_iff] at hne
    have hM : IsEmpty M.carrier := ⟨fun y => isEmptyElim (u (X.outCollar (halfLineMk 0, y)))⟩
    have hX : IsEmpty X.carrier := ⟨fun x => isEmptyElim (u x)⟩
    have hX' : IsEmpty X'.carrier := ⟨fun x => isEmptyElim (v x)⟩
    have := hempty Y
    have hb : ∀ q, ∃ y, b y = q := fun q =>
      (h.range_union.ge (mem_univ q)).resolve_left fun ⟨x, _⟩ => isEmptyElim x
    have hb' : ∀ q, ∃ y, b' y = q := fun q =>
      (h'.range_union.ge (mem_univ q)).resolve_right fun ⟨x, _⟩ => isEmptyElim x
    have h₁ := isPieceCollar_pieceSide (oF := -Y.orientation) A.isLocalDiffeomorph_collar
      A.injective_collar A.reverses_collar h.continuous_right h.injective_right fun y _ =>
        ⟨h.isLocalDiffeomorphAt_right y (by rintro ⟨p, -, -⟩; exact isEmptyElim p.2),
          h.preservesAt_right y (by rintro ⟨p, -, -⟩; exact isEmptyElim p.2)⟩
    have h₂ := isPieceCollar_pieceSide (oF := -Y.orientation) (oA := -B.orientation)
      (oPA := -K'.orientation) B.isLocalDiffeomorph_collar B.injective_collar (fun p => by
        rw [Manifold.Orientation.prod_neg]
        exact Manifold.Orientation.PreservesAt.neg_neg (B.reverses_collar p))
      h'.continuous_left h'.injective_left fun y _ =>
        ⟨h'.isLocalDiffeomorphAt_left y (by rintro ⟨p, -, -⟩; exact isEmptyElim p.2),
          (h'.preservesAt_left y (by rintro ⟨p, -, -⟩; exact isEmptyElim p.2)).neg_neg⟩
    rw [Manifold.Orientation.neg_neg] at h₂
    obtain ⟨Z, e, hZ, -⟩ := exists_bounding_of_completion (P := P.carrier) (oP := P.orientation)
      h₁ h₂ (G := fun p => isEmptyElim p.2) (.of_isEmpty _) (fun p => isEmptyElim p.2)
      (fun y hy => by simp [ModelWithCorners.Boundaryless.boundary_eq_empty] at hy)
      (fun x hx hx' => by
        obtain ⟨⟨t, q⟩, ht, rfl⟩ := A.boundary_eq.le hx
        obtain ⟨y, rfl⟩ := hb q
        exact absurd ⟨y, by rw [(Manifold.val_zero_eq_zero_iff t).1 ht]; rfl⟩ hx')
      (fun x hx hx' => by
        obtain ⟨⟨t, q⟩, ht, rfl⟩ := B.boundary_eq.le hx
        obtain ⟨y, rfl⟩ := hb' q
        exact absurd ⟨y, by rw [(Manifold.val_zero_eq_zero_iff t).1 ht]; rfl⟩ hx')
    exact ⟨Z, _, _, hZ, fun x => isEmptyElim x, fun x => isEmptyElim x⟩

end Supplements
