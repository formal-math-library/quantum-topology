import Canon.Lemmas.HigherCat.DiscreteSegal
import Canon.Lemmas.HigherCat.HomotopyPullbackDiagonal
import Canon.Lemmas.Supplements.LiftedAlgebras.Proofs.Partitions

/-!
# Segal spaces over a Segal space

Let `φ : X ⟶ Y` be a map to a Segal space that is an equivalence of objects.  If a chain of `X` is
a chain of `Y` with lifts of its two parts, then `X` is a Segal space.

## Main results

* `Supplements.isSegalSpace_of_isHomotopyPullback_parts`
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory
open CobordismSingularities.Pullback (isHomotopyPullback_flip_iff isHomotopyPullback_paste_iff)
open HigherCat

namespace Supplements

/-- A product over two indices is the product of its two members. -/
theorem isWeakEquivalence_lift_π (Z : Fin 2 → SSet.{u}) :
    IsWeakEquivalence (lift (Limits.Pi.π Z 0) (Limits.Pi.π Z 1)) :=
  have : IsIso (lift (Limits.Pi.π Z 0) (Limits.Pi.π Z 1)) :=
    ⟨Limits.Pi.lift fun i => match i with
        | 0 => fst _ _
        | 1 => snd _ _,
      Limits.Pi.hom_ext _ _ (Fin.forall_fin_two.2 ⟨by simp, by simp⟩), by ext : 1 <;> simp⟩
  isWeakEquivalence_of_isIso _

/-- Homotopy fibre products of products over two indices. -/
theorem isHomotopyPullback_pi_iff {W W' : SSet.{u}} {Z Z' : Fin 2 → SSet.{u}} {a : ∀ i, W ⟶ Z i}
    {b : ∀ i, W' ⟶ Z' i} {φ : W ⟶ W'} {ψ : ∀ i, Z i ⟶ Z' i} (w : ∀ i, a i ≫ ψ i = φ ≫ b i) :
    IsHomotopyPullback (Limits.Pi.lift a) φ (Limits.Pi.map ψ) (Limits.Pi.lift b) ↔
      IsHomotopyPullback (lift (a 0) (a 1)) φ (ψ 0 ⊗ₘ ψ 1) (lift (b 0) (b 1)) := by
  refine isHomotopyPullback_iff_of_isWeakEquivalence (isWeakEquivalence_id _)
    (isWeakEquivalence_lift_π Z) (isWeakEquivalence_id _) (isWeakEquivalence_lift_π Z')
    ?_ ?_ ?_ ?_ (Limits.Pi.hom_ext _ _ fun i => ?_) ?_
  · ext : 1 <;> simp
  · simp
  · ext : 1 <;> simp
  · ext : 1 <;> simp
  · simp [w]
  · ext : 1 <;> simp [w]

/-- A simplicial space over a Segal space is one itself if it has the same objects and a chain is a
chain below with a lift of each of its two parts. -/
theorem isSegalSpace_of_isHomotopyPullback_parts {X Y : SimplicialObject SSet.{u}} (φ : X ⟶ Y)
    (hX : ∀ m : ℕ, SSet.KanComplex (X _⦋m⦌)) (hY : IsSegalSpace Y)
    (h₀ : IsWeakEquivalence (φ.app (op ⦋0⦌)))
    (h : ∀ p q : ℕ, IsHomotopyPullback
      (Limits.Pi.lift fun i => X.map (intervalPart p q i).op) (φ.app (op ⦋p + q⦌))
      (Limits.Pi.map fun i => φ.app (op ⦋![p, q] i⦌))
      (Limits.Pi.lift fun i => Y.map (intervalPart p q i).op)) :
    IsSegalSpace X := by
  refine ⟨hX, fun p q => ?_⟩
  have w := map_subinterval_comp_map_const X p q
  have h₁ := (isHomotopyPullback_flip_iff _ _ _ _).1
    ((isHomotopyPullback_pi_iff fun i => φ.naturality (intervalPart p q i).op).1 (h p q))
  have h₂ := (isHomotopyPullback_paste_iff ((isHomotopyPullback_diagonal_iff
    (map_subinterval_comp_map_const Y p q)).1 (hY.2 p q)) h₁.w).1 h₁
  have h₃ : IsWeakEquivalence (φ.app (op ⦋0⦌) ⊗ₘ φ.app (op ⦋0⦌)) := by
    rw [MonoidalCategory.tensorHom_def]
    exact (h₀.tensor_right _).comp (h₀.tensor_left _)
  refine (isHomotopyPullback_diagonal_iff w).2 ((isHomotopyPullback_iff_of_isWeakEquivalence
    (isWeakEquivalence_id _) h₀ (isWeakEquivalence_id _) h₃ (by simp)
    ((Category.comp_id _).trans (Category.id_comp _).symm) ?_ ?_ ?_ h₂.w).2 h₂)
  · ext : 1 <;> simp
  · ext : 1 <;> simp
  · ext : 1 <;> simp only [comp_lift, Category.comp_id, lift_fst, lift_snd]
    exacts [rfl, w]

end Supplements
