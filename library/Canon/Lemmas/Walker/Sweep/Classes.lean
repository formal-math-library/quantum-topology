/-
The maps of irreducible classes of the sides of the sweep are smooth and proper.
-/
import Canon.Lemmas.Walker.BaseCase.Count
import Canon.Lemmas.Walker.Stability.Pairs
import Canon.Lemmas.Walker.Sweep.Family
import Canon.Lemmas.Walker.Sweep.Sum

/-!
# The classes of the sides of the sweep

A smooth map of representations that commutes with conjugation induces a smooth and proper map of
the manifolds of irreducible classes, if it induces one at all.  This applies to the sides of the
sweep.

## Main results

* `ComparisonTheorems.Walker.Sweep.contMDiff_and_isProperMap_of_classes`
* `ComparisonTheorems.Walker.Sweep.contMDiff_and_isProperMap_fst`,
  `ComparisonTheorems.Walker.Sweep.contMDiff_and_isProperMap_snd`: the two sides at the end of the sweep.
* `ComparisonTheorems.Walker.Sweep.contMDiff_and_isProperMap_bend`: the bent sides.
-/

open Matrix SU2Rep Function
open scoped Manifold ContDiff

noncomputable section

namespace ComparisonTheorems.Walker.Sweep

variable {Γ G : Type*} [Group Γ] [Group G] {m n : ℕ} [HasTraceCharts G m] [HasTraceCharts Γ n]
  {v : irreducibleLocus G → irreducibleLocus Γ}

/-- **The map of irreducible classes** of a smooth map of representations that commutes with
conjugation is smooth and proper. -/
theorem contMDiff_and_isProperMap_of_classes (hG : HasTangentCharts G m)
    {f : (G →* specialUnitaryGroup (Fin 2) ℂ) → Γ →* specialUnitaryGroup (Fin 2) ℂ}
    (hf : ∀ γ : Γ, ∃ (k : ℕ) (δ : Fin k → G)
      (F : ℝ × (Fin k → Fin 2 → Fin 2 → ℂ) → Fin 2 → Fin 2 → ℂ),
      ContDiff ℝ ∞ F ∧ ∀ t σ, F (t, fun i p q => (σ (δ i)).1 p q) = fun p q => (f σ γ).1 p q)
    (hfc : ∀ k σ, f (SU2Rep.conj k σ) = SU2Rep.conj k (f σ))
    (hv : ∀ σ (hσ : RepSpace.mk σ ∈ irreducibleLocus G),
      (v ⟨RepSpace.mk σ, hσ⟩).1 = RepSpace.mk (f σ)) :
    ContMDiff (𝓡 m) (𝓡 n) ∞ v ∧ IsProperMap v := by
  have := t2Space_repSpace (Γ := Γ)
  have := Manifold.locallyCompact_of_finiteDimensional (M := irreducibleLocus Γ) (𝓡 n)
  have hs : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 m)) (𝓡 n) ∞ fun z : ℝ × irreducibleLocus G => v z.2 :=
    contMDiff_classes (f := fun _ => f) hG hf fun _ => hv
  exact ⟨hs.comp (contMDiff_const (c := (0 : ℝ)).prodMk contMDiff_id),
    isProperMap_of_isCompact_setOf (F := fun z : ℝ × irreducibleLocus G => v z.2) hs.continuous
      (fun S hS => isCompact_setOf_mem_of_family (f := fun _ => f)
        (continuous_of_smoothFamily (f := fun _ => f) hf)
        (fun t σ hσ => isIrreducible_of_eq (φ := id) (fun _ _ => rfl) hfc injective_id rfl hσ)
        (fun _ => hv) isCompact_singleton hS) (Set.mem_singleton (0 : ℝ))⟩

variable {g : ℕ} {a b : Fin g → Γ} {i : Fin g} (hG : HasTangentCharts G m)
  (hab : IsStandardGenerators a b) {x : Fin g → G} {δ e : ℝ}
include hG hab

/-- The case of a commuting pair on one handle. -/
theorem contMDiff_and_isProperMap_sideRep
    {P Q : specialUnitaryGroup (Fin 2) ℂ → specialUnitaryGroup (Fin 2) ℂ}
    (hPQ : IsCommutingPair P Q)
    (hP : ∃ F : ℝ × (Fin 2 → Fin 2 → ℂ) → Fin 2 → Fin 2 → ℂ, ContDiff ℝ ∞ F ∧
      ∀ s (A : specialUnitaryGroup (Fin 2) ℂ), F (s, fun p q => A.1 p q) = fun p q => (P A).1 p q)
    (hQ : ∃ F : ℝ × (Fin 2 → Fin 2 → ℂ) → Fin 2 → Fin 2 → ℂ, ContDiff ℝ ∞ F ∧
      ∀ s (A : specialUnitaryGroup (Fin 2) ℂ), F (s, fun p q => A.1 p q) = fun p q => (Q A).1 p q)
    (hv : ∀ σ (hσ : RepSpace.mk σ ∈ irreducibleLocus G),
      (v ⟨RepSpace.mk σ, hσ⟩).1 = RepSpace.mk (sideRep hab i P Q (σ ∘ x))) :
    ContMDiff (𝓡 m) (𝓡 n) ∞ v ∧ IsProperMap v :=
  contMDiff_and_isProperMap_of_classes hG
    (exists_contDiff_sideRep hab (P := fun _ => P) (Q := fun _ => Q) (fun _ => hPQ.commute) hP hQ)
    (fun k σ => sideRep_conj hab hPQ k (σ ∘ x)) hv

/-- The first of the two sides at the end of the sweep. -/
theorem contMDiff_and_isProperMap_fst (he : |e| = 1)
    (hv : ∀ σ (hσ : RepSpace.mk σ ∈ irreducibleLocus G),
      (v ⟨RepSpace.mk σ, hσ⟩).1 = RepSpace.mk (sideRep hab i id (slide e) (σ ∘ x))) :
    ContMDiff (𝓡 m) (𝓡 n) ∞ v ∧ IsProperMap v :=
  contMDiff_and_isProperMap_sideRep hG hab ⟨fun A => commute_slide (Commute.refl A) e,
      fun _ _ => rfl, slide_conj e, fun _ _ h _ => h⟩
    ⟨Prod.snd, contDiff_snd, fun _ _ => rfl⟩
    ⟨fun _ p q => (slide e 1).1 p q, contDiff_const, fun _ A => by rw [slide_eq_slide he 1 A]⟩ hv

/-- The second of the two sides at the end of the sweep. -/
theorem contMDiff_and_isProperMap_snd (he : |e| = 1)
    (hv : ∀ σ (hσ : RepSpace.mk σ ∈ irreducibleLocus G),
      (v ⟨RepSpace.mk σ, hσ⟩).1 = RepSpace.mk (sideRep hab i (slide e) (fun A => A⁻¹) (σ ∘ x))) :
    ContMDiff (𝓡 m) (𝓡 n) ∞ v ∧ IsProperMap v := by
  obtain ⟨W, hW, hWu⟩ := exists_contDiff_lift ((FreeGroup.of (0 : Fin 1))⁻¹)
  refine contMDiff_and_isProperMap_sideRep hG hab
    ⟨fun A => (commute_slide (Commute.refl A) e).symm.inv_right, slide_conj e, fun B A => by group,
      fun _ _ _ h => Commute.inv_right_iff.1 h⟩
    ⟨fun _ p q => (slide e 1).1 p q, contDiff_const, fun _ A => by rw [slide_eq_slide he 1 A]⟩
    ⟨fun z => W fun _ => z.2, hW.comp (contDiff_pi.2 fun _ => contDiff_snd), fun _ A => ?_⟩ hv
  exact (hWu fun _ => A).trans (by simp)

/-- The bent sides. -/
theorem contMDiff_and_isProperMap_bend (hδ : 0 < δ) (hδ' : δ ≤ 1) (he : |e| = 1) {s : ℝ}
    (hv : ∀ σ (hσ : RepSpace.mk σ ∈ irreducibleLocus G), (v ⟨RepSpace.mk σ, hσ⟩).1 =
      RepSpace.mk (sideRep hab i (bendBy δ e s) (fun A => (bendBy δ (-e) s A)⁻¹) (σ ∘ x))) :
    ContMDiff (𝓡 m) (𝓡 n) ∞ v ∧ IsProperMap v := by
  refine contMDiff_and_isProperMap_of_classes hG (fun γ => ?_) (bentSide_conj hab hδ hδ' he s) hv
  obtain ⟨k, η, F, hF, h⟩ := exists_contDiff_bentSide (i := i) (x := x) hab hδ hδ' he γ
  exact ⟨k, η, fun z => F (s, z.2), hF.comp (contDiff_const.prodMk contDiff_snd), fun _ => h s⟩

end ComparisonTheorems.Walker.Sweep
