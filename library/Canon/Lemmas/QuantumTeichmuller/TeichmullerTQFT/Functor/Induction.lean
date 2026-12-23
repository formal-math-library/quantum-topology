/-
Induction over the tetrahedra of a triangulation without gluings.
-/
import Canon.Lemmas.QuantumTeichmuller.Admissible.Operations

/-!
# Triangulations without gluings

A triangulation in which no two sides are glued is a disjoint union of its tetrahedra.  Every
triangulation is glued from such a one.

## Main definitions

* `QuantumTeichmuller.OrderedTriangulation.unglued`: signed tetrahedra with no two sides glued.

## Main results

* `QuantumTeichmuller.OrderedTriangulation.forall_of_forall_boundary`: induction over the
  tetrahedra.
-/

noncomputable section

namespace QuantumTeichmuller.OrderedTriangulation

/-- Signed tetrahedra with no two sides glued. -/
def unglued (T : Type) [Fintype T] (ε : T → ℤˣ) : OrderedTriangulation where
  Tet := T
  sign := ε
  partner := id
  partner_involutive _ := rfl
  sign_partner _ hs := absurd rfl hs

/-- Angles of signed tetrahedra as a shape with no sides glued. -/
def ungluedShape {X : OrderedTriangulation} (α : X.Shape) (T : Type) [Fintype T]
    (k : T → X.Tet) : (unglued T fun t => X.sign (k t)).Shape :=
  ⟨fun t => α.angle (k t), fun t => α.angle_pos (k t), fun t => α.sum_angle (k t)⟩

variable {X Y : OrderedTriangulation}

theorem partner_disjointUnion_of_forall_boundary (hX : ∀ s, X.partner s = s)
    (hY : ∀ s, Y.partner s = s) (s : (X.disjointUnion Y).Tet × Fin 4) :
    (X.disjointUnion Y).partner s = s := by
  rcases s with ⟨t | t, i⟩ <;> simp [disjointUnion, hX, hY]

/-- **Induction over the tetrahedra** of leveled shaped triangulations without gluings. -/
theorem forall_of_forall_boundary {P : (X : OrderedTriangulation) → X.Shape → ℝ → Prop}
    (hempty : ∀ (X : OrderedTriangulation) (α : X.Shape) (ℓ : ℝ), IsEmpty X.Tet → P X α ℓ)
    (htet : ∀ (X : OrderedTriangulation) (α : X.Shape) (ℓ : ℝ),
      Fintype.card X.Tet = 1 → (∀ s, X.partner s = s) → P X α ℓ)
    (hiso : ∀ (X Y : OrderedTriangulation) (α : X.Shape) (β : Y.Shape) (ℓ : ℝ) (e : X.Tet ≃ Y.Tet)
      (B : X.BoundaryFace ≃ Y.BoundaryFace), X.IsAdmissible → Y.IsAdmissible →
      α.IsIsomorphism β e B → P Y β ℓ → P X α ℓ)
    (hunion : ∀ (X Y : OrderedTriangulation) (α : X.Shape) (β : Y.Shape) (ℓ ℓ' : ℝ),
      X.IsAdmissible → Y.IsAdmissible → P X α ℓ → P Y β ℓ' →
      P (X.disjointUnion Y) (α.disjointUnion β) (ℓ + ℓ')) (n : ℕ) :
    ∀ (X : OrderedTriangulation) (α : X.Shape) (ℓ : ℝ), (∀ s, X.partner s = s) →
      Fintype.card X.Tet = n → P X α ℓ := by
  classical
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro X α ℓ hX hn
    rcases Nat.lt_or_ge 1 n with h2 | h2
    · -- one tetrahedron next to the others
      obtain ⟨t₀⟩ : Nonempty X.Tet := Fintype.card_pos_iff.1 (by omega)
      let T := unglued {t : X.Tet // t = t₀} fun t => X.sign t.1
      let R := unglued {t : X.Tet // ¬t = t₀} fun t => X.sign t.1
      let τ : T.Shape := ungluedShape α {t : X.Tet // t = t₀} Subtype.val
      let ρ : R.Shape := ungluedShape α {t : X.Tet // ¬t = t₀} Subtype.val
      let e : X.Tet ≃ (T.disjointUnion R).Tet := (Equiv.sumCompl fun t => t = t₀).symm
      have hT : T.IsAdmissible := isAdmissible_of_partner_eq fun _ => rfl
      have hR : R.IsAdmissible := isAdmissible_of_partner_eq fun _ => rfl
      have hTR := partner_disjointUnion_of_forall_boundary (X := T) (Y := R)
        (fun _ => rfl) fun _ => rfl
      let B : X.BoundaryFace ≃ (T.disjointUnion R).BoundaryFace :=
        (e.prodCongr (Equiv.refl _)).subtypeEquiv fun s => by simp [hX, hTR]
      have h1 := hunion T R τ ρ ℓ 0 hT hR
        (ih 1 h2 T τ ℓ (fun _ => rfl) (Fintype.card_subtype_eq t₀))
        (ih (n - 1) (by omega) R ρ 0 (fun _ => rfl) (by
          show Fintype.card {t : X.Tet // ¬t = t₀} = _
          rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq, hn]))
      rw [add_zero] at h1
      refine hiso X _ α _ ℓ e B (isAdmissible_of_partner_eq hX) (hT.disjointUnion hR)
        ⟨fun t => ?_, fun s => by rw [hTR, hX], fun s => rfl⟩ h1
      obtain ⟨t, rfl⟩ := e.symm.surjective t
      rw [Equiv.apply_symm_apply]
      rcases t with t | t <;> exact ⟨rfl, rfl⟩
    · rcases Nat.eq_zero_or_pos n with rfl | hpos
      · exact hempty X α ℓ (Fintype.card_eq_zero_iff.1 hn)
      · exact htet X α ℓ (by omega) hX

end QuantumTeichmuller.OrderedTriangulation

end
