/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.QuantumTrace.Unique.ArcSystem
import Canon.Lemmas.Skein.TangleAlgebra
import Canon.Lemmas.Skein.TangleEndOrder

/-!
# Two homomorphisms which agree on single arcs agree on all arc systems

The uniqueness of the quantum trace on a triangulated surface without inner edges is proved on
the stated tangles of arc systems (`Skein.IsArcSystem`), which span the skein algebra.  This file
has the induction on the number of arcs.  Two algebra homomorphisms from the opposite of the
skein algebra are given.  Suppose that their agreement on an arc system, for all states, does not
depend on the admissible heights, that an arc system whose last arc lies above the others is the
product of the last arc and the system of the others, and that the homomorphisms agree on a
single arc whose higher end comes first when both ends lie on one side.  Then they agree on every
arc system: choose heights which put the arcs at distinct levels, the last one on top with its
higher end first, and peel it off.

## Main results

* `Skein.mk_arcSystemTangle_of_zero`: the class of the arc system without arcs is the unit.
* `Skein.IsArcSystem.eq_of_apply_eq_zero`: an end of an arc lies on one side only.
* `Skein.IsQuantumTrace.algHom_eq_of_arcSystems`: the induction on the number of arcs.
-/

open scoped Manifold ContDiff
open MulOpposite Set

universe u v t

noncomputable section

namespace Skein

variable {S : Type u} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] {o : Manifold.Orientation (𝓡∂ 2) S} {F : Type v} {E : Type t}
  {lam : Surface.IdealTriangulation S F E}

/-- The class of the stated tangle of the arc system without arcs is the unit of the skein
algebra. -/
theorem mk_arcSystemTangle_of_zero (R : Type*) [CommRing R] (A : Rˣ) {f : Fin 0 → F}
    {x : Fin 0 → ℝ → Fin 3 → ℝ} {η : Fin 0 → ℝ → ℝ} {r : ℝ} (hη : IsArcParam lam f x η r)
    (σ : Fin 0 → Bool → ℤˣ) : CoarseStatedSkein.mk o R A (arcSystemTangle hη σ) = 1 := by
  have h : arcSystemTangle hη σ = StatedTangle.empty (𝓡∂ 2) ((𝓡∂ 2).boundary S) ℤˣ := by
    refine StatedTangle.eq_empty_of_fst_eq_empty (eq_empty_iff_forall_notMem.2 fun p hp => ?_)
    rcases hp with ⟨i, -⟩ | hp
    · exact i.elim0
    · obtain ⟨j, -⟩ := mem_iUnion.1 hp
      exact j.elim0
  rw [h]
  rfl

omit [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S] in
/-- An end of an arc of an arc system lies on one side of its face only. -/
theorem IsArcSystem.eq_of_apply_eq_zero {m : ℕ} {f : Fin m → F} {x : Fin m → ℝ → Fin 3 → ℝ}
    (hx : IsArcSystem lam f x) (j : Fin m) {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1) {k k' : Fin 3}
    (hk : x j τ (k + 2) = 0) (hk' : x j τ (k' + 2) = 0) : k = k' := by
  have hsum := (hx.isFaceArc j).sum_eq τ
  have hne := ((hx.isFaceArc j).mem τ hτ).2
  by_contra hkk
  fin_cases k <;> fin_cases k' <;> simp at hkk hk hk'
  · exact hne 1 (by linarith)
  · exact hne 0 (by linarith)
  · exact hne 1 (by linarith)
  · exact hne 2 (by linarith)
  · exact hne 0 (by linarith)
  · exact hne 2 (by linarith)

namespace IsQuantumTrace

variable {R : Type*} [CommRing R] {A : Rˣ} {B : Type*} [Semiring B] [Algebra R B]

/-- **Induction on the number of arcs.**  Let `φ`, `φ'` be two algebra homomorphisms from the
opposite of the skein algebra of a triangulated surface whose arc systems span the skein
algebra.  Suppose that

* heights which are separated at the ends are admissible for an arc system (`hparam`),
* if `φ` and `φ'` agree on an arc system with some admissible heights, for all states, they do
  with all admissible heights (`hperm`),
* the class of an arc system whose last arc lies above the others is the product of the class
  of the last arc and of the class of the others (`hpeel`),
* `φ` and `φ'` agree on an arc system with one arc, whose higher end comes first along the side
  if both ends lie on one side (`hsingle`).

Then `φ = φ'`. -/
theorem algHom_eq_of_arcSystems (φ φ' : (CoarseStatedSkein o R A)ᵐᵒᵖ →ₐ[R] B)
    (hspan : Submodule.span R {y : CoarseStatedSkein o R A | ∃ (m : ℕ) (f : Fin m → F)
        (x : Fin m → ℝ → Fin 3 → ℝ) (η : Fin m → ℝ → ℝ) (r : ℝ) (_ : IsArcSystem lam f x)
        (hη : IsArcParam lam f x η r) (σ : Fin m → Bool → ℤˣ),
        y = CoarseStatedSkein.mk o R A (arcSystemTangle hη σ)} = ⊤)
    (hparam : ∀ {m : ℕ} {f : Fin m → F} {x : Fin m → ℝ → Fin 3 → ℝ}, IsArcSystem lam f x →
      ∀ {η : Fin m → ℝ → ℝ} {r : ℝ}, (∀ j, ContDiff ℝ ∞ (η j)) → 0 < r →
      (∀ (p q : Fin m × Bool) (e : E), p ≠ q → EndOn lam f x p e → EndOn lam f x q e →
        2 * r < |arcEndHeight η p - arcEndHeight η q|) → IsArcParam lam f x η r)
    (hperm : ∀ {m : ℕ} {f : Fin m → F} {x : Fin m → ℝ → Fin 3 → ℝ}, IsArcSystem lam f x →
      ∀ {η η' : Fin m → ℝ → ℝ} {r r' : ℝ} (hη : IsArcParam lam f x η r)
        (hη' : IsArcParam lam f x η' r'),
      (∀ σ : Fin m → Bool → ℤˣ, φ (op (CoarseStatedSkein.mk o R A (arcSystemTangle hη σ))) =
        φ' (op (CoarseStatedSkein.mk o R A (arcSystemTangle hη σ)))) →
      ∀ σ : Fin m → Bool → ℤˣ, φ (op (CoarseStatedSkein.mk o R A (arcSystemTangle hη' σ))) =
        φ' (op (CoarseStatedSkein.mk o R A (arcSystemTangle hη' σ))))
    (hpeel : ∀ {m : ℕ} {f : Fin (m + 1) → F} {x : Fin (m + 1) → ℝ → Fin 3 → ℝ},
      IsArcSystem lam f x → ∀ {η : Fin (m + 1) → ℝ → ℝ} {r : ℝ} (hη : IsArcParam lam f x η r),
      (∀ j : Fin m, ∀ τ ∈ Icc (0 : ℝ) 1, ∀ τ' ∈ Icc (0 : ℝ) 1,
        η j.castSucc τ + r < η (Fin.last m) τ' - r) →
      IsArcSystem lam (fun j : Fin m => f j.castSucc) (fun j : Fin m => x j.castSucc) ∧
        IsArcSystem lam (fun _ : Fin 1 => f (Fin.last m)) (fun _ : Fin 1 => x (Fin.last m)) ∧
        ∃ (h₁ : IsArcParam lam (fun j : Fin m => f j.castSucc) (fun j : Fin m => x j.castSucc)
            (fun j : Fin m => η j.castSucc) r)
          (h₂ : IsArcParam lam (fun _ : Fin 1 => f (Fin.last m))
            (fun _ : Fin 1 => x (Fin.last m)) (fun _ : Fin 1 => η (Fin.last m)) r),
          ∀ σ : Fin (m + 1) → Bool → ℤˣ, CoarseStatedSkein.mk o R A (arcSystemTangle hη σ) =
            CoarseStatedSkein.mk o R A (arcSystemTangle h₂ fun _ => σ (Fin.last m)) *
              CoarseStatedSkein.mk o R A (arcSystemTangle h₁ fun j => σ j.castSucc))
    (hsingle : ∀ {f : Fin 1 → F} {x : Fin 1 → ℝ → Fin 3 → ℝ}, IsArcSystem lam f x →
      ∀ {η : Fin 1 → ℝ → ℝ} {r : ℝ} (hη : IsArcParam lam f x η r),
      (∀ k : Fin 3, x 0 0 (k + 2) = 0 → x 0 1 (k + 2) = 0 →
        (η 0 0 < η 0 1 ↔ x 0 1 (k + 1) < x 0 0 (k + 1))) →
      ∀ σ : Fin 1 → Bool → ℤˣ, φ (op (CoarseStatedSkein.mk o R A (arcSystemTangle hη σ))) =
        φ' (op (CoarseStatedSkein.mk o R A (arcSystemTangle hη σ)))) :
    φ = φ' := by
  classical
  -- agreement on all arc systems, by induction on the number of arcs
  have key : ∀ (m : ℕ) (f : Fin m → F) (x : Fin m → ℝ → Fin 3 → ℝ), IsArcSystem lam f x →
      ∀ (η : Fin m → ℝ → ℝ) (r : ℝ) (hη : IsArcParam lam f x η r) (σ : Fin m → Bool → ℤˣ),
      φ (op (CoarseStatedSkein.mk o R A (arcSystemTangle hη σ))) =
        φ' (op (CoarseStatedSkein.mk o R A (arcSystemTangle hη σ))) := by
    intro m
    induction m with
    | zero =>
      intro f x _ η r hη σ
      rw [mk_arcSystemTangle_of_zero R A hη σ, op_one, map_one, map_one]
    | succ m ih =>
      intro f x hx η r hη σ
      -- the sign of the slope of the height of the last arc: its higher end comes first
      obtain ⟨s, hs, hret⟩ : ∃ s : ℝ, |s| = 1 ∧ ∀ k : Fin 3, x (Fin.last m) 0 (k + 2) = 0 →
          x (Fin.last m) 1 (k + 2) = 0 →
          ((0 : ℝ) < s ↔ x (Fin.last m) 1 (k + 1) < x (Fin.last m) 0 (k + 1)) := by
        by_cases hex : ∃ k : Fin 3, x (Fin.last m) 0 (k + 2) = 0 ∧ x (Fin.last m) 1 (k + 2) = 0 ∧
            ¬ x (Fin.last m) 1 (k + 1) < x (Fin.last m) 0 (k + 1)
        · obtain ⟨k₀, hk₀, -, hlt⟩ := hex
          refine ⟨-1, by norm_num, fun k hk _ => ?_⟩
          obtain rfl : k = k₀ :=
            hx.eq_of_apply_eq_zero (Fin.last m) ⟨le_rfl, zero_le_one⟩ hk hk₀
          exact ⟨fun h => absurd h (by norm_num), fun h => absurd h hlt⟩
        · refine ⟨1, by norm_num, fun k hk hk' => ⟨fun _ => ?_, fun _ => one_pos⟩⟩
          by_contra hlt
          exact hex ⟨k, hk, hk', hlt⟩
      -- heights with the arcs at distinct levels
      set ζ : Fin (m + 1) → ℝ → ℝ := fun j τ =>
        3 * ((j : ℕ) : ℝ) + (if j = Fin.last m then s else 1) * τ with hζ
      have hslope : ∀ j : Fin (m + 1), |if j = Fin.last m then s else (1 : ℝ)| = 1 := by
        intro j
        split_ifs
        · exact hs
        · exact abs_one
      have hend : ∀ p : Fin (m + 1) × Bool,
          |arcEndHeight ζ p - 3 * ((p.1 : ℕ) : ℝ)| ≤ 1 := by
        rintro ⟨j, b⟩
        have h1 := hslope j
        cases b <;> simp [arcEndHeight, hζ, endParam, h1]
      have hζsmooth : ∀ j, ContDiff ℝ ∞ (ζ j) := fun j =>
        contDiff_const.add (contDiff_const.mul contDiff_id)
      have hsep : ∀ (p q : Fin (m + 1) × Bool) (e : E), p ≠ q → EndOn lam f x p e →
          EndOn lam f x q e → 2 * (1 / 4 : ℝ) < |arcEndHeight ζ p - arcEndHeight ζ q| := by
        rintro ⟨j, b⟩ ⟨j', b'⟩ e hpq - -
        by_cases hjj : j = j'
        · subst hjj
          have hbb : b ≠ b' := fun h => hpq (by rw [h])
          have h1 := hslope j
          cases b <;> cases b' <;> simp [arcEndHeight, hζ, endParam, h1] at hbb ⊢ <;> norm_num
        · have h1 := abs_le.1 (hend (j, b))
          have h2 := abs_le.1 (hend (j', b'))
          have hne : (j : ℕ) ≠ (j' : ℕ) := fun h => hjj (Fin.ext h)
          rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
          · have h3 : ((j : ℕ) : ℝ) + 1 ≤ ((j' : ℕ) : ℝ) := by exact_mod_cast hlt
            rw [abs_sub_comm, lt_abs]
            left
            simp only at h1 h2
            linarith [h1.1, h1.2, h2.1, h2.2]
          · have h3 : ((j' : ℕ) : ℝ) + 1 ≤ ((j : ℕ) : ℝ) := by exact_mod_cast hlt
            rw [lt_abs]
            left
            simp only at h1 h2
            linarith [h1.1, h1.2, h2.1, h2.2]
      have hζparam : IsArcParam lam f x ζ (1 / 4) := hparam hx hζsmooth (by norm_num) hsep
      have htop : ∀ j : Fin m, ∀ τ ∈ Icc (0 : ℝ) 1, ∀ τ' ∈ Icc (0 : ℝ) 1,
          ζ j.castSucc τ + 1 / 4 < ζ (Fin.last m) τ' - 1 / 4 := by
        intro j τ hτ τ' hτ'
        have hj : ((j : ℕ) : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast j.2
        have hne : j.castSucc ≠ Fin.last m := Fin.castSucc_ne_last j
        have hs' := abs_le.1 hs.le
        simp only [hζ, hne, if_false, if_true, Fin.val_castSucc, Fin.val_last, one_mul]
        nlinarith [hτ.1, hτ.2, hτ'.1, hτ'.2, hs'.1, hs'.2]
      obtain ⟨hx₁, hx₂, h₁, h₂, hmul⟩ := hpeel hx hζparam htop
      refine hperm hx hζparam hη (fun σ' => ?_) σ
      rw [hmul σ', op_mul, map_mul, map_mul, ih _ _ hx₁ _ _ h₁ _,
        hsingle hx₂ h₂ (fun k hk hk' => ?_)]
      have h3 := hret k hk hk'
      simp only [hζ, if_true, mul_zero, add_zero, mul_one, lt_add_iff_pos_right]
      exact h3
  -- the arc systems span the skein algebra
  have hlin : φ.toLinearMap.comp (opLinearEquiv R : CoarseStatedSkein o R A ≃ₗ[R] _).toLinearMap =
      φ'.toLinearMap.comp (opLinearEquiv R : CoarseStatedSkein o R A ≃ₗ[R] _).toLinearMap := by
    refine LinearMap.ext_on hspan ?_
    rintro y ⟨m, f, x, η, r, hx, hη, σ, rfl⟩
    exact key m f x hx η r hη σ
  ext a
  exact LinearMap.congr_fun hlin (unop a)

end IsQuantumTrace

end Skein
