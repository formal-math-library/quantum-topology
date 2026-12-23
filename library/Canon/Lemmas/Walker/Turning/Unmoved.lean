/-
Walker's correction term of two handlebodies that are not moved.
-/
import Canon.Lemmas.Walker.Frames.Basis
import Canon.Lemmas.Walker.Frames.NullVectors
import Canon.Lemmas.Walker.Meeting.Differential
import Canon.Lemmas.Walker.Turning.Lifting
import Canon.Lemmas.Walker.Turning.Unique

/-!
# Two handlebodies that are not moved

The normal vectors of the representations of the group of a surface that come from a free group, as
from that of a handlebody, are the crossed homomorphisms that come from it.  They depend
continuously on the character, so the Lagrangian subspaces have continuous arguments and Walker's
correction term of two handlebodies is unique.

## Main results

* `ComparisonTheorems.Walker.normalVectors_range_comp`
* `ComparisonTheorems.Walker.exists_isArgument_range`
* `ComparisonTheorems.Walker.IsCorrectionTerm.unique_of_range`
-/

open Function Matrix SU2Rep Set
open scoped ComplexConjugate Real

namespace ComparisonTheorems.Walker

open Casson.IsCassonOrientation

variable {g : ℕ} {F G G₁ G₂ : Type*} [Group F] [Group G] [Group G₁] [Group G₂]

/-- Crossed homomorphisms of a free group are normal vectors. -/
theorem IsCrossed.mem_normalVectors (x : FreeGroupBasis (Fin g) G) {χ : G →* Circle} {w : G → ℂ}
    (hw : IsCrossed χ w) : w ∈ normalVectors univ χ := by
  have hu : (fun γ => su2Mat 0 (w γ).re (w γ).im) ∈ cocycles (abelianRep χ) := by
    refine ⟨fun γ => su2Mat_mem _ _ _, fun γ δ => ?_⟩
    have h1 : (abelianRep χ γ).1 = diagonal ![(χ γ : ℂ), ((χ γ)⁻¹ : Circle)] :=
      Gauge.coe_torusSU2 (χ γ)
    have h2 : (abelianRep χ γ)⁻¹.1 =
        diagonal ![(((χ γ)⁻¹ : Circle) : ℂ), ((χ γ)⁻¹⁻¹ : Circle)] := by
      rw [← Gauge.coe_torusSU2, map_inv]
      rfl
    have h3 : ∀ z : ℂ, su2Mat 0 z.re z.im = !![0, z; -conj z, 0] := fun z => by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [su2Mat, Complex.ext_iff]
    have h4 : conj (χ γ : ℂ) = (χ γ : ℂ)⁻¹ := by rw [← Circle.coe_inv_eq_conj, Circle.coe_inv]
    simp only [h3, h1, h2, hw γ δ]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, h4] <;> ring
  obtain ⟨τ, h0, -, hτ⟩ := exists_curve_hasVelocity x hu
  exact ⟨τ, _, fun _ => trivial, h0, hτ, fun γ => by simp [su2Mat]⟩

/-- **The normal vectors of the representations that come from a free group** are the crossed
homomorphisms that come from it. -/
theorem normalVectors_range_comp (x : FreeGroupBasis (Fin g) G) {q : F →* G} (hq : Surjective q)
    (χ : G →* Circle) :
    normalVectors (range fun σ : G →* specialUnitaryGroup (Fin 2) ℂ => σ.comp q) (χ.comp q) =
      (fun w => w ∘ q) '' {w | IsCrossed χ w} := by
  rw [← image_univ, normalVectors_image_comp hq]
  exact congrArg _ (Subset.antisymm (fun w => isCrossed_of_mem_normalVectors) fun w hw =>
    IsCrossed.mem_normalVectors x hw)

/-- The Lagrangian subspaces of the representations that come from a free group have a continuous
argument, along continuous families of logarithms. -/
theorem exists_isArgument_range (c : FreeGroupBasis (Fin (2 * g)) F) {q : F →* G}
    (hq : Surjective q) (hR : q (commutatorProd (evenTerms c) (oddTerms c) g) = 1)
    (x : FreeGroupBasis (Fin g) G) {S : Type*} [TopologicalSpace S] [SimplyConnectedSpace S]
    [LocallyPathConnectedSpace S] {y : S → Fin g → ℝ} (hy : Continuous y) :
    ∃ T, IsArgument (evenTerms c) (oddTerms c) (fun s => basisLogarithm x q (y s))
      (fun s => normalVectors (range fun σ : G →* specialUnitaryGroup (Fin 2) ℂ => σ.comp q)
        (character (basisLogarithm x q (y s)))) T := by
  obtain ⟨B, ha, hb⟩ := exists_basis_evenTerms_oddTerms c
  let η : S → G →* Circle := fun s => x.lift fun i => Circle.exp (2 * π * y s i)
  have hη (s) : character (basisLogarithm x q (y s)) = (η s).comp q :=
    character_basisLogarithm x _ _
  have hηc (i) : Continuous fun s => η s (x i) := by
    have h1 (s) : η s (x i) = Circle.exp (2 * π * y s i) := by simp [η]
    simp only [h1]
    fun_prop
  let N (s : S) : (Fin g → ℂ) →ₗ[ℂ] F → ℂ :=
    Fintype.linearCombination ℂ fun k => crossedHom x (η s) (Pi.single k 1) ∘ q
  have hN (s) (u : Fin g → ℂ) : N s u = crossedHom x (η s) u ∘ q := by
    rw [crossedHom_eq_sum]
    ext γ
    simp [N, Fintype.linearCombination_apply]
  rw [ha, hb] at hR ⊢
  obtain ⟨V, hV⟩ := exists_hasMatrix B (v := fun s => basisLogarithm x q (y s))
    (L := fun s => normalVectors (range fun σ : G →* specialUnitaryGroup (Fin 2) ℂ => σ.comp q)
      (character (basisLogarithm x q (y s)))) (N := N)
    (fun k => (continuous_basisLogarithm x _ _).comp hy)
    (fun s => by
      rw [hη, normalVectors_range_comp x hq]
      ext z
      constructor
      · rintro ⟨w, hw, rfl⟩
        refine ⟨fun i => w (x i), (hN s _).trans (congrArg (· ∘ q) ?_)⟩
        exact isCrossed_ext x (isCrossed_crossedHom _ _ _) hw fun i => crossedHom_basis _ _ _ i
      · rintro ⟨u, rfl⟩
        exact ⟨_, isCrossed_crossedHom x _ u, (hN s u).symm⟩)
    (fun s u u' h => by
      rw [hN, hN] at h
      have h1 := hq.injective_comp_right h
      funext i
      rw [← crossedHom_basis x (η s) u i, h1, crossedHom_basis])
    (fun u γ => by
      simp only [hN]
      exact continuous_of_isCrossed x hηc (fun s => isCrossed_crossedHom _ _ _)
        (fun i => by simpa only [crossedHom_basis] using continuous_const) (q γ))
    (fun s z => isCrossed_of_mem_normalVectors) fun s z => hermitianForm_self_eq_zero (by
      rintro _ ⟨σ, rfl⟩
      rw [MonoidHom.comp_apply, hR, map_one])
  exact exists_isArgument hV

/-- **The correction term of two handlebodies that are not moved is unique.** -/
theorem IsCorrectionTerm.unique_of_range {c : FreeGroupBasis (Fin (2 * g)) F} {q₁ : F →* G₁}
    {q₂ : F →* G₂} (hq₁ : Surjective q₁) (hq₂ : Surjective q₂)
    (hR₁ : q₁ (commutatorProd (evenTerms c) (oddTerms c) g) = 1)
    (hR₂ : q₂ (commutatorProd (evenTerms c) (oddTerms c) g) = 1) (x₁ : FreeGroupBasis (Fin g) G₁)
    (x₂ : FreeGroupBasis (Fin g) G₂) {χ : F →* Circle} {r r' : ℝ}
    (h : IsCorrectionTerm c
      (fun _ => range fun σ : G₁ →* specialUnitaryGroup (Fin 2) ℂ => σ.comp q₁)
      (range fun σ : G₂ →* specialUnitaryGroup (Fin 2) ℂ => σ.comp q₂) χ r)
    (h' : IsCorrectionTerm c
      (fun _ => range fun σ : G₁ →* specialUnitaryGroup (Fin 2) ℂ => σ.comp q₁)
      (range fun σ : G₂ →* specialUnitaryGroup (Fin 2) ℂ => σ.comp q₂) χ r') : r = r' := by
  obtain ⟨T₁, hT₁⟩ := exists_isArgument_range c hq₁ hR₁ x₁ (S := ℝ × (Fin g → ℝ)) continuous_snd
  obtain ⟨T₂, hT₂⟩ := exists_isArgument_range c hq₂ hR₂ x₂ continuous_id
  exact h.unique_of_isArgument h' hq₁ hq₂ hR₁ hR₂ subset_rfl subset_rfl hT₁ hT₂

end ComparisonTheorems.Walker
