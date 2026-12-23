import Canon.Other.Proofs.Lemmas.Manifold.Cup.Evaluation
import Canon.Other.Proofs.Lemmas.Manifold.FundamentalCycle.Existence
import Canon.Other.Proofs.Lemmas.Topology.SingularHomology.Sphere
import Canon.Other.Proofs.Manifold.SphereOrientation
import Mathlib.Algebra.Category.Grp.Injective

/-!
# The signature of the four-sphere is zero

A real 2-cocycle on a space without second homology is the coboundary of a 1-cochain, so its cup
product with a cocycle vanishes on every 4-cycle. The four-sphere has a fundamental cycle and no
second homology, so every class is in the radical of its intersection form.

## Main results

* `Canon.cupEvaluation_eq_zero_of_exact`: the cup product with a coboundary vanishes on cycles.
* `Canon.cupEvaluation_sphereFour`: the cup square form of the four-sphere is zero.
-/

noncomputable section

open Module
open scoped Manifold

namespace Canon

variable {X : Type} [TopologicalSpace X]

/-- A 2-cocycle vanishes on boundaries. -/
theorem evalChain_singularBoundary_eq_zero {A : Set X} {a : SingularSimplex X 2 → ℝ}
    (ha : a ∈ relativeTwoCocycles A) (w : singularChains X 3) :
    evalChain a (singularBoundary X 2 w) = 0 :=
  DFunLike.congr_fun
    (singularChains_addHom_ext (f := (evalChain a).comp (singularBoundary X 2)) (g := 0) fun τ => by
      rw [AddMonoidHom.comp_apply, singularBoundary_toChain, map_sum, AddMonoidHom.zero_apply]
      simpa [map_zsmul, zsmul_eq_mul] using ha.1 τ) w

/-- A 2-cochain that vanishes on cycles is the coboundary of a 1-cochain. -/
theorem exists_eq_coboundary_of_forall_cycle {a : SingularSimplex X 2 → ℝ}
    (h : ∀ z ∈ singularCycles X 1, evalChain a z = 0) :
    ∃ β : SingularSimplex X 1 → ℝ,
      ∀ σ, a σ = evalChain β (singularBoundary X 1 σ.toChain) := by
  choose s hs using fun y : (singularBoundary X 1).range => AddMonoidHom.mem_range.1 y.2
  let g : (singularBoundary X 1).range →+ ℝ :=
    AddMonoidHom.mk' (fun y => evalChain a (s y)) fun y y' => by
      have := h (s y + s y' - s (y + y')) (by
        show singularBoundary X 1 _ = 0
        rw [map_sub, map_add, hs, hs, hs]; simp)
      rw [map_sub, map_add, sub_eq_zero] at this
      exact this.symm
  obtain ⟨G, hG⟩ := (Module.Baer.of_divisible (A := ℝ)).extension_property_addMonoidHom
    (singularBoundary X 1).range.subtype Subtype.val_injective g
  refine ⟨fun σ => G σ.toChain, fun σ => ?_⟩
  rw [show evalChain (fun σ : SingularSimplex X 1 => G σ.toChain) = G from
    singularChains_addHom_ext fun σ => evalChain_toChain _ σ,
    show G (singularBoundary X 1 σ.toChain) = evalChain a (s ⟨_, σ.toChain, rfl⟩) from
      DFunLike.congr_fun hG ⟨_, σ.toChain, rfl⟩, ← evalChain_toChain a σ, ← sub_eq_zero, ← map_sub]
  exact h _ (show singularBoundary X 1 _ = 0 by rw [map_sub, hs, sub_self])

/-- Without second homology every 2-cocycle is the coboundary of a 1-cochain. -/
theorem exists_twoCocycle_eq_coboundary [Subsingleton (singularHomology 2 X)] {A : Set X}
    {a : SingularSimplex X 2 → ℝ} (ha : a ∈ relativeTwoCocycles A) :
    ∃ β : SingularSimplex X 1 → ℝ,
      ∀ σ, a σ = evalChain β (singularBoundary X 1 σ.toChain) :=
  exists_eq_coboundary_of_forall_cycle fun z hz => by
    obtain ⟨w, hw⟩ := (cycleClass_eq_zero_iff ⟨z, hz⟩).1 (Subsingleton.elim _ 0)
    have hw' : singularBoundary X 2 w = z := hw
    rw [← hw', evalChain_singularBoundary_eq_zero ha]

/-- The product of a coboundary and a cocycle is the coboundary of a product, so it vanishes on
cycles. -/
theorem cupEvaluation_eq_zero_of_exact {A : Set X} {a b : SingularSimplex X 2 → ℝ}
    {β : SingularSimplex X 1 → ℝ}
    (ha : ∀ σ, a σ = evalChain β (singularBoundary X 1 σ.toChain))
    (hb : b ∈ relativeTwoCocycles A) {c : singularChains X 4}
    (hc : singularBoundary X 3 c = 0) : cupEvaluation c a b = 0 := by
  let γ : SingularSimplex X 3 → ℝ := fun σ =>
    β (σ.restrictVertices ![0, 1]) * b (σ.restrictVertices ![1, 2, 3])
  have key : evalChain (cupTwoTwo a b) = (evalChain γ).comp (singularBoundary X 3) :=
    singularChains_addHom_ext fun τ => by
      have hB := relativeTwoCocycles_tetrahedron hb τ ![1, 2, 3, 4]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hB
      rw [AddMonoidHom.comp_apply, evalChain_toChain, cupTwoTwo, ha, singularBoundary_toChain,
        singularBoundary_toChain, map_sum, map_sum]
      have h3 : ∀ g : Fin 3 → ℝ, ∑ i, g i = g 0 + g 1 + g 2 := fun g => Fin.sum_univ_three g
      have h5 : ∀ g : Fin 5 → ℝ, ∑ i, g i = g 0 + g 1 + g 2 + g 3 + g 4 := fun g =>
        Fin.sum_univ_five g
      rw [h3, h5]
      simp only [map_zsmul, evalChain_toChain, γ, SingularSimplex.face_eq_restrictVertices,
        SingularSimplex.restrictVertices_restrictVertices]
      have e₃ : (![0, 1, 2] : Fin 3 → Fin 5) ∘ Fin.succAbove 0 = ![1, 2] ∧
          (![0, 1, 2] : Fin 3 → Fin 5) ∘ Fin.succAbove 1 = ![0, 2] ∧
          (![0, 1, 2] : Fin 3 → Fin 5) ∘ Fin.succAbove 2 = ![0, 1] := by decide
      have e₂ : Fin.succAbove (0 : Fin 5) ∘ ![0, 1] = ![1, 2] ∧
          Fin.succAbove (1 : Fin 5) ∘ ![0, 1] = ![0, 2] ∧
          Fin.succAbove (2 : Fin 5) ∘ ![0, 1] = ![0, 1] ∧
          Fin.succAbove (3 : Fin 5) ∘ ![0, 1] = ![0, 1] ∧
          Fin.succAbove (4 : Fin 5) ∘ ![0, 1] = ![0, 1] := by decide
      have e₄ : Fin.succAbove (0 : Fin 5) ∘ ![1, 2, 3] = ![2, 3, 4] ∧
          Fin.succAbove (1 : Fin 5) ∘ ![1, 2, 3] = ![2, 3, 4] ∧
          Fin.succAbove (2 : Fin 5) ∘ ![1, 2, 3] = ![1, 3, 4] ∧
          Fin.succAbove (3 : Fin 5) ∘ ![1, 2, 3] = ![1, 2, 4] ∧
          Fin.succAbove (4 : Fin 5) ∘ ![1, 2, 3] = ![1, 2, 3] := by decide
      simp only [e₃, e₂, e₄]
      norm_num
      linear_combination β (τ.restrictVertices ![0, 1]) * hB
  exact (DFunLike.congr_fun key c).trans (by rw [AddMonoidHom.comp_apply, hc, map_zero])

/-- The product of a cocycle and a coboundary vanishes on cycles. -/
theorem cupEvaluation_eq_zero_of_exact_right {A : Set X} {a b : SingularSimplex X 2 → ℝ}
    {β : SingularSimplex X 1 → ℝ} (ha : a ∈ relativeTwoCocycles A)
    (hb : ∀ σ, b σ = evalChain β (singularBoundary X 1 σ.toChain)) {c : singularChains X 4}
    (hc : singularBoundary X 3 c = 0) : cupEvaluation c a b = 0 := by
  let γ : SingularSimplex X 3 → ℝ := fun σ =>
    a (σ.restrictVertices ![0, 1, 2]) * β (σ.restrictVertices ![2, 3])
  have key : evalChain (cupTwoTwo a b) = (evalChain γ).comp (singularBoundary X 3) :=
    singularChains_addHom_ext fun τ => by
      have hA := relativeTwoCocycles_tetrahedron ha τ ![0, 1, 2, 3]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hA
      rw [AddMonoidHom.comp_apply, evalChain_toChain, cupTwoTwo, hb, singularBoundary_toChain,
        singularBoundary_toChain, map_sum, map_sum]
      have h3 : ∀ g : Fin 3 → ℝ, ∑ i, g i = g 0 + g 1 + g 2 := fun g => Fin.sum_univ_three g
      have h5 : ∀ g : Fin 5 → ℝ, ∑ i, g i = g 0 + g 1 + g 2 + g 3 + g 4 := fun g =>
        Fin.sum_univ_five g
      rw [h3, h5]
      simp only [map_zsmul, evalChain_toChain, γ, SingularSimplex.face_eq_restrictVertices,
        SingularSimplex.restrictVertices_restrictVertices]
      have e₃ : (![2, 3, 4] : Fin 3 → Fin 5) ∘ Fin.succAbove 0 = ![3, 4] ∧
          (![2, 3, 4] : Fin 3 → Fin 5) ∘ Fin.succAbove 1 = ![2, 4] ∧
          (![2, 3, 4] : Fin 3 → Fin 5) ∘ Fin.succAbove 2 = ![2, 3] := by decide
      have e₂ : Fin.succAbove (0 : Fin 5) ∘ ![2, 3] = ![3, 4] ∧
          Fin.succAbove (1 : Fin 5) ∘ ![2, 3] = ![3, 4] ∧
          Fin.succAbove (2 : Fin 5) ∘ ![2, 3] = ![3, 4] ∧
          Fin.succAbove (3 : Fin 5) ∘ ![2, 3] = ![2, 4] ∧
          Fin.succAbove (4 : Fin 5) ∘ ![2, 3] = ![2, 3] := by decide
      have e₄ : Fin.succAbove (0 : Fin 5) ∘ ![0, 1, 2] = ![1, 2, 3] ∧
          Fin.succAbove (1 : Fin 5) ∘ ![0, 1, 2] = ![0, 2, 3] ∧
          Fin.succAbove (2 : Fin 5) ∘ ![0, 1, 2] = ![0, 1, 3] ∧
          Fin.succAbove (3 : Fin 5) ∘ ![0, 1, 2] = ![0, 1, 2] ∧
          Fin.succAbove (4 : Fin 5) ∘ ![0, 1, 2] = ![0, 1, 2] := by decide
      simp only [e₃, e₂, e₄]
      norm_num
      linear_combination (-β (τ.restrictVertices ![3, 4])) * hA
  exact (DFunLike.congr_fun key c).trans (by rw [AddMonoidHom.comp_apply, hc, map_zero])

/-- The cup square form of the four-sphere is zero. -/
theorem cupEvaluation_sphereFour {A : Set (UnitSphere 4)}
    {a b : SingularSimplex (UnitSphere 4) 2 → ℝ} (ha : a ∈ relativeTwoCocycles A)
    (hb : b ∈ relativeTwoCocycles A) {c : singularChains (UnitSphere 4) 4}
    (hc : singularBoundary (UnitSphere 4) 3 c = 0) : cupEvaluation c a b = 0 := by
  have : Subsingleton (singularHomology 2 (UnitSphere 4)) :=
    subsingleton_singularHomology_sphere (m := 4) (by simp) (by decide) (by decide)
  obtain ⟨β, hβ⟩ := exists_twoCocycle_eq_coboundary ha
  exact cupEvaluation_eq_zero_of_exact hβ hb hc

end Canon
