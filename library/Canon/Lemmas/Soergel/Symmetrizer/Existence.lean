import Canon.Lemmas.Soergel.Symmetrizer.TowerStep
import Canon.Lemmas.Soergel.Symmetrizer.SelfExt
import Canon.Lemmas.Soergel.Symmetrizer.Tower
import Canon.Lemmas.Soergel.RightFreeCrossing
import Canon.Lemmas.Soergel.ExtendTensor
import Canon.Lemmas.Soergel.Symmetrizer.TwoStrands
import Canon.Lemmas.Soergel.Symmetrizer.Family

/-!
# Existence of the symmetrizers

This file assembles the inductive construction of Hogancamp's complexes `K_n`: the tower
`Soergel.KTower` exists over every commutative ring.

The complex `K_1` is the regular bimodule. Given `K_{m+1}`, killed by the Soergel bimodules of
its crossings, without chain maps to itself of negative homological degree up to homotopy and
free on the right, the step `Soergel.exists_chainMap_contractible_soergel_tensor_mcone` gives a
chain map `ψ : q² (σ_0⁻¹ ⋯ σ_m⁻¹ · K_{m+1}[y]) → σ_0 ⋯ σ_m · K_{m+1}[y]` whose mapping cone is
killed by the Soergel bimodules of all crossings; the cone is `K_{m+2}`, it has no chain maps to
itself of negative homological degree by `Soergel.nullHom_self_of_isCone`, and it is free on the
right because its two ends are.

## Main results

* `Soergel.exists_kTower_step`: the step of the induction.
* `Soergel.nonempty_kTower_of_theta`: a tower of symmetrizers exists as soon as, on any number
  of strands, there is a chain map `q² F(σ_0⁻¹) → F(σ_0)` whose mapping cone is killed by `B_0`.
* `Soergel.nonempty_kTower`: a tower of symmetrizers exists over every commutative ring; the
  chain map on two strands is `Soergel.psiZero`.
* `Soergel.nonempty_kFamily`: a family of symmetrizers in the sense of `Soergel.KFamily` exists
  over every commutative ring.
-/

noncomputable section

namespace Soergel

open BimoduleComplex Symmetrizer

variable {k : Type} [CommRing k]

section Base

variable {n : ℕ}

/-- The regular bimodule is concentrated in homological degree zero. -/
theorem regular_piece_eq_bot_of_ne (p : ℤ) {q : ℤ} (hq : q ≠ 0) :
    (regular k n).piece p q = ⊥ := by
  change (if q = 0 then polyPiece k n p else ⊥) = ⊥
  rw [if_neg hq]

/-- The chain maps from the regular bimodule to itself of non-zero homological degree vanish. -/
theorem nullHom_regular_regular (a : ℤ) {b : ℤ} (hb : b ≠ 0) :
    NullHom (regular k n) (regular k n) a b := by
  intro f hf
  have h0 : f = 0 :=
    Internal.ext_of_isInternal (fun p : ℤ × ℤ => (regular k n).piece p.1 p.2)
      (regular k n).isInternal fun p x hx => by
        by_cases hq : p.2 = 0
        · have h := hf.mem p.1 p.2 x hx
          rw [regular_piece_eq_bot_of_ne _ (by omega)] at h
          simpa using h
        · rw [regular_piece_eq_bot_of_ne _ hq] at hx
          rw [(Submodule.mem_bot k).1 hx, map_zero, map_zero]
  rw [h0]
  exact IsNullHtpy.zero _ _ _ _

end Base

/-- A sequence with dependent types built step by step: given a starting point with a property
`P 0` and, for every point with the property `P m`, a next point with the property `P (m + 1)`
related to it by `R m`, there is a sequence of points from the starting point, all with the
property, each related to the next. -/
theorem exists_dependent_seq {α : ℕ → Type*} (P : ∀ m, α m → Prop)
    (R : ∀ m, α m → α (m + 1) → Prop) (x₀ : α 0) (h₀ : P 0 x₀)
    (step : ∀ m x, P m x → ∃ y, P (m + 1) y ∧ R m x y) :
    ∃ f : ∀ m, α m, f 0 = x₀ ∧ (∀ m, P m (f m)) ∧ ∀ m, R m (f m) (f (m + 1)) := by
  let g : ∀ m, {x : α m // P m x} := fun m =>
    Nat.rec ⟨x₀, h₀⟩ (fun m x => ⟨Classical.choose (step m x.1 x.2),
      (Classical.choose_spec (step m x.1 x.2)).1⟩) m
  exact ⟨fun m => (g m).1, rfl, fun m => (g m).2,
    fun m => (Classical.choose_spec (step m (g m).1 (g m).2)).2⟩

section Step

variable {m : ℕ}

/-- **The step of the construction of the tower of symmetrizers.** Suppose that on `m + 2`
strands there is a chain map `q² F(σ_0⁻¹) → F(σ_0)` whose mapping cone is killed by `B_0`. Let
`K` be a complex over `m + 1` variables, killed by the Soergel bimodules of its crossings,
without chain maps to itself of negative homological degree up to homotopy, and free on the
right. Then there is a complex over `m + 2` variables with the same three properties which is
the mapping cone of a chain map `q² (σ_0⁻¹ ⋯ σ_m⁻¹ · K[y]) → σ_0 ⋯ σ_m · K[y]`. -/
theorem exists_kTower_step
    (hθ : ∃ (θ : ((negativeEH k (m + 2) (firstCrossing m)).shift 2 0).carrier →ₗ[k]
        (positiveEH k (m + 2) (firstCrossing m)).carrier)
      (hθ : IsChainMap ((negativeEH k (m + 2) (firstCrossing m)).shift 2 0)
        (positiveEH k (m + 2) (firstCrossing m)) 0 0 θ),
      Contractible ((soergel k (m + 2) (firstCrossing m)).tensor (mcone θ hθ)))
    (K : BimoduleComplex k (m + 1))
    (hkill : ∀ i : Fin (m + 1 - 1), Contractible ((soergel k (m + 1) i).tensor K))
    (hext : ∀ a b : ℤ, b < 0 → NullHom K K a b) (hfree : K.RightFree) :
    ∃ C : BimoduleComplex k (m + 2),
      ((∀ i : Fin (m + 2 - 1), Contractible ((soergel k (m + 2) i).tensor C)) ∧
        (∀ a b : ℤ, b < 0 → NullHom C C a b) ∧ C.RightFree) ∧
      IsCone C
        (((rouquierEH k (m + 2) (rising (m + 2) 0 (m + 1) false)).tensor K.extend).shift 2 0)
        ((rouquierEH k (m + 2) (rising (m + 2) 0 (m + 1) true)).tensor K.extend) := by
  obtain ⟨θ, hθ, hθB⟩ := hθ
  obtain ⟨ψ, hψ, hC⟩ := exists_chainMap_contractible_soergel_tensor_mcone K hkill hext θ hθ hθB
  have hcone : IsCone (mcone ψ hψ)
      (((rouquierEH k (m + 2) (rising (m + 2) 0 (m + 1) false)).tensor K.extend).shift 2 0)
      ((rouquierEH k (m + 2) (rising (m + 2) 0 (m + 1) true)).tensor K.extend) :=
    ⟨hψ.twistMap, HtpyEquiv.refl _⟩
  refine ⟨mcone ψ hψ, ⟨hC, nullHom_self_of_isCone hkill hext hcone hC, ?_⟩, hcone⟩
  exact RightFree.twist ((((rightFree_rouquierEH _).tensor hfree.extend).shift 2 0).shift 0 (-1))
    ((rightFree_rouquierEH _).tensor hfree.extend) _

end Step

/-- **Existence of the tower of symmetrizers**, given on every number of strands a chain map
`q² F(σ_0⁻¹) → F(σ_0)` whose mapping cone is killed by the Soergel bimodule `B_0` of the first
crossing. -/
theorem nonempty_kTower_of_theta
    (hθ : ∀ m : ℕ, ∃ (θ : ((negativeEH k (m + 2) (firstCrossing m)).shift 2 0).carrier →ₗ[k]
        (positiveEH k (m + 2) (firstCrossing m)).carrier)
      (hθ : IsChainMap ((negativeEH k (m + 2) (firstCrossing m)).shift 2 0)
        (positiveEH k (m + 2) (firstCrossing m)) 0 0 θ),
      Contractible ((soergel k (m + 2) (firstCrossing m)).tensor (mcone θ hθ))) :
    Nonempty (KTower k) := by
  obtain ⟨f, hf0, hP, hR⟩ := exists_dependent_seq (α := fun m => BimoduleComplex k (m + 1))
    (fun m K => (∀ i : Fin (m + 1 - 1), Contractible ((soergel k (m + 1) i).tensor K)) ∧
      (∀ a b : ℤ, b < 0 → NullHom K K a b) ∧ K.RightFree)
    (fun m K C => IsCone C
      (((rouquierEH k (m + 2) (rising (m + 2) 0 (m + 1) false)).tensor K.extend).shift 2 0)
      ((rouquierEH k (m + 2) (rising (m + 2) 0 (m + 1) true)).tensor K.extend))
    (regular k 1)
    ⟨fun i => absurd i.isLt (by omega), fun a b hb => nullHom_regular_regular a (by omega),
      RightFree.regular⟩
    (fun m K hK => exists_kTower_step (hθ m) K hK.1 hK.2.1 hK.2.2)
  exact ⟨{ K := fun n => match n with
            | 0 => regular k 0
            | m + 1 => f m
           zero := HtpyEquiv.refl _
           one := by
             change HtpyEquiv (f 0) (regular k 1)
             rw [hf0]
             exact HtpyEquiv.refl _
           kill := fun n i => match n, i with
             | 0, i => absurd i.isLt (by omega)
             | m + 1, i => (hP m).1 i
           grow := fun n hn => match n, hn with
             | m + 1, _ => hR m
           rightFree := fun n => match n with
             | 0 => RightFree.regular
             | m + 1 => (hP m).2.2
           selfExt := fun n hn => match n, hn with
             | m + 1, _ => (hP m).2.1 }⟩

/-- **Existence of the tower of symmetrizers.** Over every commutative ring there are complexes
`K_n` of graded bimodules over `n` variables, `n ≥ 0`, starting with the regular bimodules for
`n = 0, 1`, each killed on the left by the Soergel bimodules of all crossings, each free on the
right, without chain maps to itself of negative homological degree up to homotopy, and with
`K_{n+1}` the mapping cone of a chain map `q² (σ_0⁻¹ ⋯ σ_{n-1}⁻¹ · K_n[y]) → σ_0 ⋯ σ_{n-1} ·
K_n[y]`. -/
theorem nonempty_kTower (k : Type) [CommRing k] : Nonempty (KTower k) :=
  nonempty_kTower_of_theta fun m =>
    ⟨psiZero k (m + 2) (firstCrossing m), psiZero_isChainMap k (m + 2) (firstCrossing m),
      contractible_soergel_tensor_psiZeroCone k (m + 2) (firstCrossing m)⟩

/-- **Existence of the symmetrizers.** Over every commutative ring there is a family of
symmetrizers: complexes `K_l` that absorb the crossings of their strands on both sides, grow
at the last strand as mapping cones, and are free on the right up to homotopy. -/
theorem nonempty_kFamily (k : Type) [CommRing k] : Nonempty (KFamily k) :=
  KTower.nonempty_kFamily (nonempty_kTower k)

end Soergel
