/-
Coordinates of configurations split into those of two sets of points.
-/
import Canon.Lemmas.FieldTheory.BVBFV.Convergence.ConfigurationScales
import Mathlib.LinearAlgebra.Determinant
import Mathlib.MeasureTheory.Constructions.Pi

/-!
# Coordinates of configurations split over two sets of points

A division of the numbers of the bulk and boundary points identifies coordinates of configurations
with pairs of coordinates of the two parts.  The identification preserves Lebesgue measure, and the
two standard frames one after the other are the standard frame up to a sign.

## Main definitions

* `QuantisationTheory.BVBFV.splitVector`: the identification.
* `QuantisationTheory.BVBFV.pairedFrame`: two frames one after the other.
* `QuantisationTheory.BVBFV.splitSign`: the sign.

## Main results

* `QuantisationTheory.BVBFV.measurePreserving_splitVector`
* `QuantisationTheory.BVBFV.alternatingMap_configurationBasis_eq`: the frames differ by the sign.

This file contains lemmas and auxiliary definitions only.
-/

open MeasureTheory Module Set Function
open scoped Manifold
open _root_.BVBFV (ConfigurationVector configurationBasis configurationBasis_apply coordinateIndex)

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

variable {n K₁ K₂ K m₁ m₂ m : ℕ}

section Split

variable {ι₁ ι₂ ι : Type*} (τ : ι₁ ⊕ ι₂ ≃ ι)

/-- Two families put together along a division of the index. -/
def splitFamily {X : Type*} (p : ι₁ → X) (q : ι₂ → X) : ι → X :=
  Sum.elim p q ∘ τ.symm

/-- The first family. -/
theorem splitFamily_inl {X : Type*} (p : ι₁ → X) (q : ι₂ → X) (j : ι₁) :
    splitFamily τ p q (τ (Sum.inl j)) = p j := by
  simp [splitFamily]

/-- The second family. -/
theorem splitFamily_inr {X : Type*} (p : ι₁ → X) (q : ι₂ → X) (j : ι₂) :
    splitFamily τ p q (τ (Sum.inr j)) = q j := by
  simp [splitFamily]

/-- The joined families preserve Lebesgue measure. -/
theorem measurePreserving_splitFamily [Fintype ι₁] [Fintype ι₂] [Fintype ι] {E : Type*}
    [MeasureSpace E] [SigmaFinite (volume : Measure E)] :
    MeasurePreserving (fun z : (ι₁ → E) × (ι₂ → E) => splitFamily τ z.1 z.2)
      (volume.prod volume) volume := by
  have h := (volume_measurePreserving_piCongrLeft (fun _ : ι => E) τ).comp
    (volume_measurePreserving_sumPiEquivProdPi_symm fun _ : ι₁ ⊕ ι₂ => E)
  refine (congrArg (fun f => MeasurePreserving f _ _) (funext fun z => funext fun b => ?_)).mp h
  obtain ⟨j, rfl⟩ := τ.surjective b
  rw [Function.comp_apply, MeasurableEquiv.piCongrLeft_apply_apply]
  cases j <;> simp [splitFamily] <;> rfl

end Split

variable (σ : Fin K₁ ⊕ Fin K₂ ≃ Fin K) (ρ : Fin m₁ ⊕ Fin m₂ ≃ Fin m)

variable (n) in
/-- The coordinates of both parts, put together. -/
def splitVector :
    (ConfigurationVector n K₁ m₁ × ConfigurationVector n K₂ m₂) ≃ₗ[ℝ]
      ConfigurationVector n K m where
  toFun z := (splitFamily σ z.1.1 z.2.1, splitFamily ρ z.1.2 z.2.2)
  invFun u := ((fun j => u.1 (σ (Sum.inl j)), fun j => u.2 (ρ (Sum.inl j))),
    (fun j => u.1 (σ (Sum.inr j)), fun j => u.2 (ρ (Sum.inr j))))
  map_add' z z' := by
    refine Prod.ext (funext fun v => ?_) (funext fun v => ?_)
    · obtain ⟨j | j, rfl⟩ := σ.surjective v <;> simp [splitFamily]
    · obtain ⟨j | j, rfl⟩ := ρ.surjective v <;> simp [splitFamily]
  map_smul' r z := by
    refine Prod.ext (funext fun v => ?_) (funext fun v => ?_)
    · obtain ⟨j | j, rfl⟩ := σ.surjective v <;> simp [splitFamily]
    · obtain ⟨j | j, rfl⟩ := ρ.surjective v <;> simp [splitFamily]
  left_inv z := by simp [splitFamily]
  right_inv u := by
    refine Prod.ext (funext fun v => ?_) (funext fun v => ?_)
    · obtain ⟨j | j, rfl⟩ := σ.surjective v <;> simp [splitFamily]
    · obtain ⟨j | j, rfl⟩ := ρ.surjective v <;> simp [splitFamily]

/-- The coordinates put together. -/
theorem splitVector_apply (z : ConfigurationVector n K₁ m₁ × ConfigurationVector n K₂ m₂) :
    splitVector n σ ρ z = (splitFamily σ z.1.1 z.2.1, splitFamily ρ z.1.2 z.2.2) :=
  rfl

/-- **The splitting preserves Lebesgue measure.** -/
theorem measurePreserving_splitVector :
    MeasurePreserving (splitVector n σ ρ) (volume.prod volume) volume := by
  set E₁ := EuclideanSpace ℝ (Fin (n + 1))
  set E₀ := EuclideanSpace ℝ (Fin n)
  have hσ : ∀ p q : ℕ, SigmaFinite (volume : Measure (Fin p → EuclideanSpace ℝ (Fin q))) :=
    fun p q => by rw [volume_pi]; infer_instance
  have := hσ K₁ (n + 1)
  have := hσ K₂ (n + 1)
  have := hσ m₁ n
  have := hσ m₂ n
  have := hσ K (n + 1)
  have := hσ m n
  have h1 := measurePreserving_splitFamily σ (E := E₁)
  have h0 := measurePreserving_splitFamily ρ (E := E₀)
  have hswap : MeasurePreserving
      (fun z : ((Fin K₁ → E₁) × (Fin m₁ → E₀)) × ((Fin K₂ → E₁) × (Fin m₂ → E₀)) =>
        ((z.1.1, z.2.1), (z.1.2, z.2.2)))
      ((volume.prod volume).prod (volume.prod volume))
      ((volume.prod volume).prod (volume.prod volume)) := by
    have a1 := measurePreserving_prodAssoc (volume : Measure (Fin K₁ → E₁))
      (volume : Measure (Fin m₁ → E₀))
      ((volume : Measure (Fin K₂ → E₁)).prod (volume : Measure (Fin m₂ → E₀)))
    have a2 := measurePreserving_prodAssoc (volume : Measure (Fin m₁ → E₀))
      (volume : Measure (Fin K₂ → E₁)) (volume : Measure (Fin m₂ → E₀))
    have a3 := (Measure.measurePreserving_swap (μ := (volume : Measure (Fin m₁ → E₀)))
      (ν := (volume : Measure (Fin K₂ → E₁)))).prod
        (MeasurePreserving.id (volume : Measure (Fin m₂ → E₀)))
    have a4 := measurePreserving_prodAssoc (volume : Measure (Fin K₂ → E₁))
      (volume : Measure (Fin m₁ → E₀)) (volume : Measure (Fin m₂ → E₀))
    have a5 := measurePreserving_prodAssoc (volume : Measure (Fin K₁ → E₁))
      (volume : Measure (Fin K₂ → E₁))
      ((volume : Measure (Fin m₁ → E₀)).prod (volume : Measure (Fin m₂ → E₀)))
    exact (a5.symm MeasurableEquiv.prodAssoc).comp
      (((MeasurePreserving.id (volume : Measure (Fin K₁ → E₁))).prod
        (a4.comp (a3.comp (a2.symm MeasurableEquiv.prodAssoc)))).comp a1)
  exact (h1.prod h0).comp hswap

/-- The splitting is a measurable embedding. -/
theorem measurableEmbedding_splitVector : MeasurableEmbedding (splitVector n σ ρ) :=
  ((splitVector n σ ρ).toContinuousLinearEquiv.toHomeomorph.measurableEmbedding :)

variable (n) in
include σ ρ in
/-- The numbers of coordinates add up. -/
theorem splitVector_dimension :
    K * (n + 1) + m * n = K₁ * (n + 1) + m₁ * n + (K₂ * (n + 1) + m₂ * n) := by
  have h1 := Fintype.card_congr σ
  have h2 := Fintype.card_congr ρ
  simp only [Fintype.card_sum, Fintype.card_fin] at h1 h2
  rw [← h1, ← h2]
  ring

variable (n) in
/-- Two frames, one after the other. -/
def pairedFrame (w₁ : Fin (K₁ * (n + 1) + m₁ * n) → ConfigurationVector n K₁ m₁)
    (w₂ : Fin (K₂ * (n + 1) + m₂ * n) → ConfigurationVector n K₂ m₂) :
    Fin (K * (n + 1) + m * n) → ConfigurationVector n K₁ m₁ × ConfigurationVector n K₂ m₂ :=
  Fin.append (fun i => (w₁ i, 0)) (fun i => (0, w₂ i)) ∘ Fin.cast (splitVector_dimension n σ ρ)

variable (n) in
/-- The sign of the frames of the parts, one after the other, in the standard frame. -/
def splitSign : ℝ :=
  (configurationBasis n K m).det
    (splitVector n σ ρ ∘ pairedFrame n σ ρ (configurationBasis n K₁ m₁) (configurationBasis n K₂ m₂))

/-- The frames of the parts permute the standard frame. -/
theorem exists_perm_pairedFrame :
    ∃ π : Equiv.Perm (Fin (K * (n + 1) + m * n)),
      splitVector n σ ρ ∘ pairedFrame n σ ρ (configurationBasis n K₁ m₁)
          (configurationBasis n K₂ m₂) = ⇑(configurationBasis n K m) ∘ ⇑π := by
  let τ : Fin (K * (n + 1) + m * n) ≃ (Fin K × Fin (n + 1)) ⊕ (Fin m × Fin n) :=
    (finCongr (splitVector_dimension n σ ρ)).trans <| finSumFinEquiv.symm.trans <|
      (Equiv.sumCongr (coordinateIndex n K₁ m₁) (coordinateIndex n K₂ m₂)).trans <|
        (Equiv.sumSumSumComm _ _ _ _).trans <| Equiv.sumCongr
          ((Equiv.sumProdDistrib _ _ _).symm.trans (Equiv.prodCongr σ (Equiv.refl _)))
          ((Equiv.sumProdDistrib _ _ _).symm.trans (Equiv.prodCongr ρ (Equiv.refl _)))
  refine ⟨τ.trans (coordinateIndex n K m).symm, funext fun i => ?_⟩
  obtain ⟨j, rfl⟩ := (finCongr (splitVector_dimension n σ ρ)).symm.surjective i
  rw [Function.comp_apply, Function.comp_apply, configurationBasis_apply]
  simp only [Equiv.trans_apply, Equiv.apply_symm_apply]
  induction j using Fin.addCases with
  | left a =>
    simp only [pairedFrame, τ, Function.comp_apply, finCongr_symm, finCongr_apply,
      Fin.cast_cast, Fin.cast_eq_self, Fin.append_left, Equiv.trans_apply,
      finSumFinEquiv_symm_apply_castAdd, Equiv.sumCongr_apply, Sum.map_inl,
      configurationBasis_apply]
    obtain ⟨v, r⟩ | ⟨v, r⟩ := coordinateIndex n K₁ m₁ a
    · refine Prod.ext (funext fun w => ?_) (funext fun w => ?_)
      · obtain ⟨w | w, rfl⟩ := σ.surjective w <;>
          simp [splitVector_apply, splitFamily, Pi.single_apply]
      · obtain ⟨w | w, rfl⟩ := ρ.surjective w <;>
          simp [splitVector_apply, splitFamily]
    · refine Prod.ext (funext fun w => ?_) (funext fun w => ?_)
      · obtain ⟨w | w, rfl⟩ := σ.surjective w <;>
          simp [splitVector_apply, splitFamily]
      · obtain ⟨w | w, rfl⟩ := ρ.surjective w <;>
          simp [splitVector_apply, splitFamily, Pi.single_apply]
  | right a =>
    simp only [pairedFrame, τ, Function.comp_apply, finCongr_symm, finCongr_apply,
      Fin.cast_cast, Fin.cast_eq_self, Fin.append_right, Equiv.trans_apply,
      finSumFinEquiv_symm_apply_natAdd, Equiv.sumCongr_apply, Sum.map_inr,
      configurationBasis_apply]
    obtain ⟨v, r⟩ | ⟨v, r⟩ := coordinateIndex n K₂ m₂ a
    · refine Prod.ext (funext fun w => ?_) (funext fun w => ?_)
      · obtain ⟨w | w, rfl⟩ := σ.surjective w <;>
          simp [splitVector_apply, splitFamily, Pi.single_apply]
      · obtain ⟨w | w, rfl⟩ := ρ.surjective w <;>
          simp [splitVector_apply, splitFamily]
    · refine Prod.ext (funext fun w => ?_) (funext fun w => ?_)
      · obtain ⟨w | w, rfl⟩ := σ.surjective w <;>
          simp [splitVector_apply, splitFamily]
      · obtain ⟨w | w, rfl⟩ := ρ.surjective w <;>
          simp [splitVector_apply, splitFamily, Pi.single_apply]

/-- **The standard frame and those of the parts differ by the sign.** -/
theorem alternatingMap_configurationBasis_eq
    (Ω : ConfigurationVector n K m [⋀^Fin (K * (n + 1) + m * n)]→ₗ[ℝ] ℂ) :
    Ω (configurationBasis n K m) = splitSign n σ ρ •
      Ω (splitVector n σ ρ ∘ pairedFrame n σ ρ (configurationBasis n K₁ m₁)
        (configurationBasis n K₂ m₂)) := by
  obtain ⟨π, hπ⟩ := exists_perm_pairedFrame (n := n) σ ρ
  rw [splitSign, hπ, AlternatingMap.map_perm, AlternatingMap.map_perm, Basis.det_self]
  rcases Int.units_eq_one_or (Equiv.Perm.sign π) with h | h <;> simp [h]

end QuantisationTheory.BVBFV
