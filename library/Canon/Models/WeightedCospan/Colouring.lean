import Canon.Models.WeightedCospan.Matching
import Mathlib.LinearAlgebra.TensorProduct.Pi
import Mathlib.RingTheory.TensorProduct.Pi

noncomputable section

namespace BordismSkeleton.Signed

open Finset Classical
open scoped TensorProduct

variable (d : ℕ)

/-- The colourings `κ : S → Fin d` of the components of `c` extending the boundary colourings
`u` (incoming) and `v` (outgoing). -/
def Colouring {A B : Type} (c : Cosp A B) (u : A → Fin d) (v : B → Fin d) : Type :=
  {κ : c.S → Fin d // (∀ a, κ (c.i a) = u a) ∧ ∀ b, κ (c.o b) = v b}

theorem card_colouring_rel {A B : Type} {c c' : Cosp A B} (h : c.Rel c') (u : A → Fin d)
    (v : B → Fin d) : Nat.card (Colouring d c u v) = Nat.card (Colouring d c' u v) := by
  obtain ⟨e, hi, ho, -⟩ := h
  refine Nat.card_congr
    ⟨fun κ => ⟨κ.1 ∘ e.symm, fun a => ?_, fun b => ?_⟩,
      fun κ => ⟨κ.1 ∘ e, fun a => ?_, fun b => ?_⟩,
      fun κ => Subtype.ext (funext fun x => ?_), fun κ => Subtype.ext (funext fun x => ?_)⟩
  · simp only [Function.comp_apply, ← hi, Equiv.symm_apply_apply]; exact κ.2.1 a
  · simp only [Function.comp_apply, ← ho, Equiv.symm_apply_apply]; exact κ.2.2 b
  · simp only [Function.comp_apply, hi]; exact κ.2.1 a
  · simp only [Function.comp_apply, ho]; exact κ.2.2 b
  · simp
  · simp

theorem card_colouring_id {A : Type} [Finite A] (u : A → Fin d) :
    Nat.card (Colouring d (Cosp.id A) u u) = 1 :=
  Nat.card_eq_one_iff_exists.mpr ⟨⟨u, fun _ => rfl, fun _ => rfl⟩,
    fun κ => Subtype.ext (funext fun a => κ.2.1 a)⟩

theorem card_colouring_id_ne {A : Type} [Finite A] {u v : A → Fin d} (h : u ≠ v) :
    Nat.card (Colouring d (Cosp.id A) u v) = 0 :=
  haveI : IsEmpty (Colouring d (Cosp.id A) u v) :=
    ⟨fun κ => h (funext fun a => (κ.2.1 a).symm.trans (κ.2.2 a))⟩
  Nat.card_of_isEmpty

/-- There are finitely many colourings. -/
instance {A B : Type} (c : Cosp A B) (u : A → Fin d) (v : B → Fin d) :
    Finite (Colouring d c u v) := by
  unfold Colouring; infer_instance

/-- Colourings of a pushout are pairs of colourings agreeing on the glued points. -/
theorem card_colouring_comp {l m n : ℕ} (c : Cosp (Fin l) (Fin m)) (e : Cosp (Fin m) (Fin n))
    (u : Fin l → Fin d) (v : Fin n → Fin d) :
    Nat.card (Colouring d (c.comp e) u v) =
      ∑ w : Fin m → Fin d, Nat.card (Colouring d c u w) * Nat.card (Colouring d e w v) := by
  have eqv : Colouring d (c.comp e) u v ≃
      Σ w : Fin m → Fin d, Colouring d c u w × Colouring d e w v :=
    { toFun := fun κ => ⟨fun b => κ.1 (Quot.mk _ (Sum.inl (c.o b))),
        ⟨fun x => κ.1 (Quot.mk _ (Sum.inl x)), κ.2.1, fun _ => rfl⟩,
        ⟨fun y => κ.1 (Quot.mk _ (Sum.inr y)), fun b => by
            show κ.1 (Quot.mk _ (Sum.inr (e.i b))) = κ.1 (Quot.mk _ (Sum.inl (c.o b)))
            rw [Quot.sound (Glue.mk b)], κ.2.2⟩⟩
      invFun := fun p => ⟨Quot.lift (Sum.elim p.2.1.1 p.2.2.1) (by
          rintro _ _ ⟨b⟩; exact (p.2.1.2.2 b).trans (p.2.2.2.1 b).symm), p.2.1.2.1, p.2.2.2.2⟩
      left_inv := fun κ => Subtype.ext (funext fun x => by
        induction x using Quot.ind with
        | mk p => rcases p with x | x <;> rfl)
      right_inv := fun p => by
        obtain ⟨w, ⟨κ₁, h₁, h₁'⟩, ⟨κ₂, h₂, h₂'⟩⟩ := p
        have hw : (fun b => κ₁ (c.o b)) = w := funext h₁'
        subst hw
        rfl }
  rw [Nat.card_congr eqv, Nat.card_sigma]
  simp only [Nat.card_prod]

theorem card_colouring_graph {m n : ℕ} (φ : Fin m → Fin n) (u : Fin m → Fin d)
    (w : Fin n → Fin d) :
    Nat.card (Colouring d (Cosp.graph φ) u w) = if w ∘ φ = u then 1 else 0 := by
  split_ifs with h
  · exact Nat.card_eq_one_iff_exists.mpr ⟨⟨w, fun a => congrFun h a, fun _ => rfl⟩,
      fun κ => Subtype.ext (funext κ.2.2)⟩
  · have : IsEmpty (Colouring d (Cosp.graph φ) u w) :=
      ⟨fun κ => h (funext fun a => (κ.2.2 (φ a)).symm.trans (κ.2.1 a))⟩
    exact Nat.card_of_isEmpty

/-- Colourings of a disjoint union of cospans are pairs of colourings. -/
def colouringTensorEquiv {m n m' n' : ℕ} (c : Cosp (Fin m) (Fin n))
    (c' : Cosp (Fin m') (Fin n')) (u : Fin (m + m') → Fin d) (v : Fin (n + n') → Fin d) :
    Colouring d (tensorCosp c c') u v ≃
      Colouring d c (u ∘ Fin.castAdd m') (v ∘ Fin.castAdd n') ×
        Colouring d c' (u ∘ Fin.natAdd m) (v ∘ Fin.natAdd n) where
  toFun κ :=
    (⟨fun x => κ.1 (Sum.inl x),
      fun a => by simpa [tensorCosp, Cosp.relabel, Cosp.tensor] using κ.2.1 (Fin.castAdd m' a),
      fun b => by simpa [tensorCosp, Cosp.relabel, Cosp.tensor] using κ.2.2 (Fin.castAdd n' b)⟩,
    ⟨fun x => κ.1 (Sum.inr x),
      fun a => by simpa [tensorCosp, Cosp.relabel, Cosp.tensor] using κ.2.1 (Fin.natAdd m a),
      fun b => by simpa [tensorCosp, Cosp.relabel, Cosp.tensor] using κ.2.2 (Fin.natAdd n b)⟩)
  invFun p := ⟨Sum.elim p.1.1 p.2.1, fun a => by
      induction a using Fin.addCases with
      | left a => simpa [tensorCosp, Cosp.relabel, Cosp.tensor] using p.1.2.1 a
      | right a => simpa [tensorCosp, Cosp.relabel, Cosp.tensor] using p.2.2.1 a,
    fun b => by
      induction b using Fin.addCases with
      | left b => simpa [tensorCosp, Cosp.relabel, Cosp.tensor] using p.1.2.2 b
      | right b => simpa [tensorCosp, Cosp.relabel, Cosp.tensor] using p.2.2.2 b⟩
  left_inv κ := Subtype.ext (funext fun x => by rcases x with x | x <;> rfl)
  right_inv _ := rfl

/-- The state space of `n` signed points: functions on colourings `Fin n → Fin d`. -/
abbrev St (n : ℕ) : Type := (Fin n → Fin d) → ℚ

/-- A colouring of `Fin (m + n)` is a pair of colourings. -/
def colourSplit (m n : ℕ) : (Fin (m + n) → Fin d) ≃ (Fin m → Fin d) × (Fin n → Fin d) :=
  (Fin.appendEquiv m n).symm

/-- The structure isomorphism `Z(Y) ⊗ Z(Y') ≅ Z(Y ⊔ Y')`: `(a ⊗ b)(χ) = a(χ|_Y) · b(χ|_Y')`. -/
def tensorSt (m n : ℕ) : St d m ⊗[ℚ] St d n ≃ₗ[ℚ] St d (m + n) :=
  (Algebra.TensorProduct.piScalarRight ℚ ℚ (St d m) (Fin n → Fin d)).toLinearEquiv
    |>.trans (LinearEquiv.curry ℚ ℚ _ _).symm
    |>.trans (LinearEquiv.funCongrLeft ℚ ℚ (Equiv.prodComm _ _))
    |>.trans (LinearEquiv.funCongrLeft ℚ ℚ (colourSplit d m n))

theorem tensorSt_tmul {m n : ℕ} (a : St d m) (b : St d n) (χ : Fin (m + n) → Fin d) :
    tensorSt d m n (a ⊗ₜ b) χ = a (χ ∘ Fin.castAdd n) * b (χ ∘ Fin.natAdd m) := by
  rw [mul_comm]
  rfl

/-- The unit isomorphism `Z(∅) ≅ ℚ`: there is one colouring of the empty sequence. -/
def unitSt : St d 0 ≃ₗ[ℚ] ℚ := LinearEquiv.funUnique (Fin 0 → Fin d) ℚ ℚ

theorem unitSt_symm_apply (r : ℚ) (u : Fin 0 → Fin d) : (unitSt d).symm r u = r := by
  rw [Subsingleton.elim u default]
  exact (unitSt d).apply_symm_apply r

end BordismSkeleton.Signed
