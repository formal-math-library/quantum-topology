/-
The square of `∂̄`.
-/
import Canon.Lemmas.Manifold.Dolbeault.Naturality
import Mathlib.Analysis.Calculus.DifferentialForm.Basic

/-!
# `∂̄ ∘ ∂̄ = 0`

Antisymmetrising `u ↦ L u` and projecting to type `(0, k + 1)` only sees the components of type
`(0, k)` of the values of `L`; hence `∂̄` of `∂̄η` is the component of type `(0, q + 2)` of
`d (dη) = 0`.

* `Manifold.antilinearPart_alternatizeUncurryFin_antilinearPart`: the projection absorbs a
  projection of the values.
* `Manifold.dolbeault_dolbeault`: the square of `∂̄` is zero.
-/

open scoped Manifold ContDiff
open Complex (I)

set_option maxSynthPendingDepth 3

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] {k q : ℕ}

/-- A sum over the subsets of `Fin (k + 1)`, split along membership of `i`. -/
theorem sum_finset_succAbove {M : Type*} [AddCommMonoid M] (i : Fin (k + 1))
    (f : Finset (Fin (k + 1)) → M) :
    ∑ s, f s = ∑ t : Finset (Fin k),
      (f (t.map (Fin.succAboveEmb i)) + f (insert i (t.map (Fin.succAboveEmb i)))) := by
  have hu : (Finset.univ : Finset (Fin (k + 1))) =
      insert i ((Finset.univ : Finset (Fin k)).map (Fin.succAboveEmb i)) := by
    ext j
    rcases Fin.eq_self_or_eq_succAbove i j with rfl | ⟨j', rfl⟩ <;> simp
  have hi : i ∉ (Finset.univ : Finset (Fin k)).map (Fin.succAboveEmb i) := by
    simp [Fin.succAbove_ne]
  have hb : ∀ g : Finset (Fin (k + 1)) → M,
      ∑ s ∈ ((Finset.univ : Finset (Fin k)).map (Fin.succAboveEmb i)).powerset, g s =
        ∑ t : Finset (Fin k), g (t.map (Fin.succAboveEmb i)) := fun g => by
    symm
    refine Finset.sum_bij (fun t _ => t.map (Fin.succAboveEmb i))
      (fun t _ => Finset.mem_powerset.2 (Finset.map_subset_map.2 (Finset.subset_univ t)))
      (fun a _ b _ h => Finset.map_injective _ h) (fun s hs => ?_) fun t _ => rfl
    obtain ⟨t, -, rfl⟩ := Finset.subset_map_iff.1 (Finset.mem_powerset.1 hs)
    exact ⟨t, Finset.mem_univ t, rfl⟩
  conv_lhs => rw [← Finset.powerset_univ, hu, Finset.sum_powerset_insert hi, hb, hb]
  rw [← Finset.sum_add_distrib]

/-- The sum in the projection of an antisymmetrisation, as a sum over the first slot. -/
theorem sum_alternatizeUncurryFin (L : E →L[ℝ] E [⋀^Fin k]→L[ℝ] V) (v : Fin (k + 1) → E) :
    ∑ s : Finset (Fin (k + 1)), I ^ s.card • ContinuousAlternatingMap.alternatizeUncurryFin L
        (fun l => if l ∈ s then I • v l else v l) =
      (2 : ℂ) ^ k • ∑ i : Fin (k + 1), (-1 : ℤ) ^ (i : ℕ) •
        (antilinearPart (L (v i)) (i.removeNth v) +
          I • antilinearPart (L (I • v i)) (i.removeNth v)) := by
  simp only [ContinuousAlternatingMap.alternatizeUncurryFin_apply, Finset.smul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [sum_finset_succAbove i]
  have hne : ((2 : ℂ) ^ k) ≠ 0 := pow_ne_zero _ two_ne_zero
  simp only [antilinearPart_apply, smul_comm I (((2 : ℂ) ^ k)⁻¹), ← smul_add]
  rw [smul_comm ((2 : ℂ) ^ k), smul_inv_smul₀ hne, Finset.smul_sum, ← Finset.sum_add_distrib,
    Finset.smul_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  have h1 : i ∉ t.map (Fin.succAboveEmb i) := by simp [Fin.succAbove_ne]
  have h2 : ∀ j, i.succAbove j ∈ t.map (Fin.succAboveEmb i) ↔ j ∈ t := fun j =>
    Finset.mem_map' (Fin.succAboveEmb i)
  have h3 : ∀ S : Finset (Fin (k + 1)),
      (∀ j, i.succAbove j ∈ S ↔ j ∈ t) →
      i.removeNth (fun l => if l ∈ S then I • v l else v l) =
        fun j => if j ∈ t then I • i.removeNth v j else i.removeNth v j := fun S hS => by
    funext j
    simp [Fin.removeNth_apply, hS]
  rw [h3 _ h2, h3 (insert i _) fun j => by simp [Fin.succAbove_ne, h2]]
  simp only [h1, if_false, Finset.mem_insert_self, if_true, Finset.card_insert_of_notMem h1,
    Finset.card_map, pow_succ', mul_smul]
  simp only [smul_comm (I ^ t.card) ((-1 : ℤ) ^ (i : ℕ)),
    smul_comm I ((-1 : ℤ) ^ (i : ℕ)), smul_comm I (I ^ t.card), smul_add]

/-- Antisymmetrising and projecting to type `(0, k + 1)` only sees the components of type
`(0, k)` of the values. -/
theorem antilinearPart_alternatizeUncurryFin_antilinearPart
    {L L' : E →L[ℝ] E [⋀^Fin k]→L[ℝ] V} (h : ∀ u, L' u = antilinearPart (L u)) :
    antilinearPart (ContinuousAlternatingMap.alternatizeUncurryFin L') =
      antilinearPart (ContinuousAlternatingMap.alternatizeUncurryFin L) := by
  ext v
  rw [antilinearPart_apply, antilinearPart_apply, sum_alternatizeUncurryFin,
    sum_alternatizeUncurryFin]
  simp only [h, (isAntilinearForm_antilinearPart _).antilinearPart_eq]

/-- On a normed space `∂̄ ∂̄ = 0`. -/
theorem antilinearPart_extDeriv_antilinearPart_extDeriv {F : E → E [⋀^Fin q]→L[ℝ] V} {z : E}
    (hF : ContDiffAt ℝ ∞ F z) :
    antilinearPart (_root_.extDeriv (fun y => antilinearPart (_root_.extDeriv F y)) z) = 0 := by
  obtain ⟨L, hL⟩ := exists_continuousLinear_antilinearPart (E := E) (k := q + 1) (V := V)
  have hd : DifferentiableAt ℝ (_root_.extDeriv F) z :=
    ((ContinuousAlternatingMap.alternatizeUncurryFinCLM ℝ E V).contDiff.contDiffAt.comp z
      (hF.fderiv_right (m := 1) (WithTop.coe_le_coe.2 le_top))).differentiableAt one_ne_zero
  have hfd : fderiv ℝ (fun y => antilinearPart (_root_.extDeriv F y)) z =
      L.comp (fderiv ℝ (_root_.extDeriv F) z) := by
    simp only [← hL]
    exact (L.hasFDerivAt.comp z hd.hasFDerivAt).fderiv
  rw [_root_.extDeriv, hfd, antilinearPart_alternatizeUncurryFin_antilinearPart
    (L := fderiv ℝ (_root_.extDeriv F) z) (L' := L.comp _) fun u => hL _]
  have h0 : _root_.extDeriv (_root_.extDeriv F) z = 0 :=
    extDeriv_extDeriv_apply hF
      (by simpa using (WithTop.coe_le_coe.2 le_top : ((2 : ℕ∞) : WithTop ℕ∞) ≤ ∞))
  rw [show ContinuousAlternatingMap.alternatizeUncurryFin (fderiv ℝ (_root_.extDeriv F) z) = 0
    from h0]
  ext v
  simp [antilinearPart_apply]

variable {X : Type*} [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) ω X]

/-- **`∂̄ ∂̄ = 0`** on the smooth forms of type `(0, q)` of a complex manifold. -/
theorem dolbeault_dolbeault {η : (x : X) → TangentSpace 𝓘(ℝ, E) x [⋀^Fin q]→L[ℝ] ℂ}
    (h : IsSmoothForm 𝓘(ℝ, E) η) (ha : ∀ x, IsAntilinearForm (E := E) (η x)) :
    dolbeault (dolbeault η) = 0 := by
  funext x
  refine (dolbeault_eq_antilinearPart (h.dolbeault ha) (isAntilinearForm_dolbeault h ha) x).trans ?_
  have hz := mem_extChartAt_target (I := 𝓘(ℝ, E)) x
  have hn := (isOpen_extChartAt_target (I := 𝓘(ℝ, E)) x).mem_nhds hz
  have hev : formInChartB 𝓘(ℝ, E) x (dolbeault η) =ᶠ[nhds (extChartAt 𝓘(ℝ, E) x x)]
      fun y => antilinearPart (_root_.extDeriv (formInChartB 𝓘(ℝ, E) x η) y) :=
    Filter.eventually_of_mem hn fun y hy => formInChartB_dolbeault h ha x hy
  show antilinearPart (E := E)
    (extDerivWithin (formInChartB 𝓘(ℝ, E) x (dolbeault η)) (Set.range 𝓘(ℝ, E)) _) = _
  rw [ModelWithCorners.range_eq_univ, extDerivWithin_univ, hev.extDeriv_eq]
  exact antilinearPart_extDeriv_antilinearPart_extDeriv ((h x).contDiffAt hn)

end Manifold
