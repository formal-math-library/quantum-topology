import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.CoreAxioms.Commutator
import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.CoreAxioms.CommutatorThreeLegs
import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.CoreAxioms.CoreElements
import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.CoreAxioms.Upsilon

/-!
# Commutators of beads from expansions of their conjugations

When conjugation of a leg by each of the two beads seen from it expands with decay in both legs,
the commutator of two beads sharing that leg is a sum of values of `Υ` that decay in both indices,
so it lies in the core; hence the commutator of any two beads does.

## Main statements

* `Canon.FormalQuantumGroup.IsStandardData.commutator_bead₁_three_mem`: three legs.
* `Canon.FormalQuantumGroup.IsStandardData.commutator_legBead_mem_of_expansion`: any two beads.
-/

open PowerSeries

noncomputable section

namespace Canon.FormalQuantumGroup.IsStandardData

variable {k : Type*} [CommRing k] [Algebra ℚ k] {I : Type*} [Fintype I] [DecidableEq I]
  {D : CartanDatum I} {d : I → kˣ} {w : List I} (h : IsStandardData D d w)
  (hmul : ∀ x ∈ coreTensorPower D d w h 1, ∀ y ∈ coreTensorPower D d w h 1,
    x * y ∈ coreTensorPower D d w h 1)
  (hS : ∀ x ∈ coreTensorPower D d w h 1, rootAntipode h x ∈ coreTensorPower D d w h 1)
  (hΔ : ∀ x ∈ coreTensorPower D d w h 1, h.rootComul x ∈ coreTensorPower D d w h 2)
  (had : ∀ u, ∀ x ∈ coreTensorPower D d w h 1,
    sandwichLeg h (0 : Fin 1) (h.rootComul u) x ∈ coreTensorPower D d w h 1)
  {ι : Bool → Type*} (e : ∀ b, ι b → ℕ) (u v : ∀ b, ι b → RootPower D.a d 1)
  (he : ∀ b N, {i | e b i < N}.Finite)
  (hu : ∀ b i, (X : PowerSeries k) ^ e b i • u b i ∈ coreTensorPower D d w h 1)
  (hv : ∀ b i, (X : PowerSeries k) ^ e b i • v b i ∈ coreTensorPower D d w h 1)
  (hexp : ∀ b x, HasAdicSum (X : PowerSeries k)
    (fun i ↦ (X : PowerSeries k) ^ (2 * e b i) •
      (rootPlace D.a d (singleLeg 0) (sandwichLeg h (0 : Fin 1) (h.rootComul (u b i)) x) *
        rootPlace D.a d (singleLeg 1) (v b i)))
    ((bead₁ h (0 : Fin 2) 1 b : RootPower D.a d 2) * rootPlace D.a d (singleLeg 0) x *
      (↑(bead₁ h (0 : Fin 2) 1 b)⁻¹ : RootPower D.a d 2)))

include hexp he in
/-- Multiplying a bead with the sandwich of its inverse by a comultiplication expands by `Υ`. -/
theorem hasAdicSum_bead₁_mul_sandwich (b : Bool) (z : RootPower D.a d 1) :
    HasAdicSum (X : PowerSeries k)
      (fun i ↦ (X : PowerSeries k) ^ (2 * e b i) •
        (rootPlace D.a d (singleLeg 0) (upsilon h (u b i) z) *
          rootPlace D.a d (singleLeg 1) (v b i)))
      ((bead₁ h (0 : Fin 2) 1 b : RootPower D.a d 2) *
        sandwichLeg h (0 : Fin 2) (h.rootComul z) ↑(bead₁ h (0 : Fin 2) 1 b)⁻¹) := by
  have := hasAdicSum_mul_sandwich (bead₁ h (0 : Fin 2) 1 b)
    ((sandwichLeg h (0 : Fin 1)).comp h.rootComul).toLinearMap
    (fun u ↦ (sandwichLeg h (0 : Fin 1)).toLinearMap.flip 1 ∘ₗ
      sandwichLeg h (0 : Fin 2) (h.rootComul u))
    (rootAntipode h)
    ((sandwichLeg h (0 : Fin 2)).toLinearMap.flip ↑(bead₁ h (0 : Fin 2) 1 b)⁻¹)
    (fun u x y ↦ sandwichLeg_sandwichLeg_pair h (h.rootComul u) x y)
    (fun x y ↦ by
      rw [LinearMap.flip_apply, AlgHom.toLinearMap_apply, sandwichLeg_pair, mul_assoc])
    (e b) (he b) (u b) (v b) (hexp b) (h.rootComul z)
  exact this

include hmul hS hΔ had he hu hv hexp in
/-- The commutator of two beads seen from the leg that they share, in three legs. -/
theorem commutator_bead₁_three_mem (b b' : Bool) :
    ((bead₁ h 0 1 b * bead₁ h 0 2 b' * (bead₁ h 0 1 b)⁻¹ * (bead₁ h 0 2 b')⁻¹ :
      (RootPower D.a d 3)ˣ) : RootPower D.a d 3) ∈ coreTensorPower D d w h 3 := by
  have hsum := hasAdicSum_commutator (bead₁ h (0 : Fin 2) 1 b) (bead₁ h (0 : Fin 2) 1 b')
    ((sandwichLeg h (0 : Fin 1)).comp h.rootComul).toLinearMap
    (fun z ↦ sandwichLeg h (0 : Fin 2) (h.rootComul z)) (upsilon h) (e b) (u b) (v b) (e b')
    (u b') (v b') (he b) (he b')
    (fun z x y ↦ sandwichLeg_zero_pair h (h.rootComul z) x y) (hexp b')
    (h.hasAdicSum_bead₁_mul_sandwich e u v he hexp b)
  refine h.commutator_mem_coreTensorPower (upsilon h) (e b) (u b) (v b) (e b') (u b') (v b')
    (he b) (he b') (hu b) (hv b) (hu b') (hv b')
    (fun x y hy ↦ h.upsilon_mem_of_right hmul hS hΔ had x hy)
    (fun x hx y ↦ h.upsilon_mem_of_left hmul hS hΔ had y hx) ?_
  have e₀ : ∀ {σ : Fin 2 ↪ Fin 3} (q : (RootPower D.a d 2)ˣ),
      rootPlace D.a d σ (q : RootPower D.a d 2) =
        (Units.map (rootPlace D.a d σ).toMonoidHom q : (RootPower D.a d 3)ˣ) := fun _ ↦ rfl
  rw [e₀, e₀, e₀, e₀, map_inv, map_inv, map_rootPlace_bead₁, map_rootPlace_bead₁,
    pairLeg_zero, pairLeg_one, pairLeg_zero, pairLeg_one] at hsum
  exact hsum

include hmul hS hΔ had he hu hv hexp in
/-- The commutator of any two beads lies in the tensor power of the core subalgebra, when the beads
normalise the core, merging preserves it and diagonal beads are central. -/
theorem commutator_legBead_mem_of_expansion
    (hconj : ∀ (n : ℕ) (a b : Fin n), ∀ x ∈ coreTensorPower D d w h n,
      (legBead h a b : RootPower D.a d n) * x * (↑(legBead h a b)⁻¹ : RootPower D.a d n) ∈
          coreTensorPower D d w h n ∧
        (↑(legBead h a b)⁻¹ : RootPower D.a d n) * x * (legBead h a b : RootPower D.a d n) ∈
          coreTensorPower D d w h n)
    (hmerge : ∀ {a b : Fin 4}, a ≠ b → ∀ x ∈ coreTensorPower D d w h 4,
      rootMerge D.a d a b x ∈ coreTensorPower D d w h 4)
    (hcentral : ∀ (n : ℕ) (a : Fin n) (x : RootPower D.a d n),
      Commute (legBead h a a : RootPower D.a d n) x)
    {N : ℕ} (p q : Fin N × Fin N) :
    ((legBead h p.1 p.2 * legBead h q.1 q.2 * (legBead h p.1 p.2)⁻¹ * (legBead h q.1 q.2)⁻¹ :
      (RootPower D.a d N)ˣ) : RootPower D.a d N) ∈ coreTensorPower D d w h N :=
  commutator_legBead_mem h h.one_mem_coreSubalgebra hmul hconj hmerge
    (h.commutator_bead₁_three_mem hmul hS hΔ had e u v he hu hv hexp) hcentral p q

end Canon.FormalQuantumGroup.IsStandardData

end
