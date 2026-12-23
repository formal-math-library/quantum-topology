/-
Uniqueness of the first coefficient of the R-matrix of a semisimple theory.
-/
import Canon.Lemmas.StableMappingClass.Moduli.Assembly.GraphValues

/-!
# Uniqueness of `R₁`

Two `R`-matrices that give the same semisimple theory from its degree-zero part have the same
entries off the diagonal, in the idempotents, by the integrals over `M(0, 4)`.  The integrals over
`M(1, 1)` then give the diagonal, as `A - B + 1/2 = 1/2` for `A = ∫ ψ₂²` over `M(1, 2)` and
`B = ∫ ψ` over `M(1, 1)`.

## Main results

* `StableMappingClass.Moduli.coeff_one_eq_of_facts`: uniqueness, from the facts about the spaces.
-/

open DirectSum AlgebraicTopology Finset ModuliIntersectionData

noncomputable section

namespace StableMappingClass.Moduli

variable {M : ModuliIntersectionData.{1}} {V : Type} [AddCommGroup V] [Module ℂ V]
  [FiniteDimensional ℂ V] {F : UnitalCohFT M V}

/-- The stable graph of `M(0, 4)` separating the first two legs from the last two. -/
def splitSphere : StableGraph 0 4 :=
  ⟨2, 1, fun _ => 0, fun _ s => if s then 1 else 0, ![0, 0, 1, 1], two_pos,
    fun v w => by
      have h : ∀ v : Fin 2, Relation.EqvGen (fun a b => ∃ e : Fin 1,
          (if false then (1 : Fin 2) else 0) = a ∧ (if true then (1 : Fin 2) else 0) = b) 0 v :=
        fun v => by
          obtain rfl | rfl : v = 0 ∨ v = 1 := by omega
          · exact Relation.EqvGen.refl 0
          · exact Relation.EqvGen.rel _ _ ⟨0, rfl, rfl⟩
      exact Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ (h v)) (h w),
    rfl, by decide⟩

/-- **Uniqueness of `R₁`**: on data with these integrals, one point in `M(0, 3)`, empty unstable
spaces, the boundary meeting every component of `M(0, 4)`, `M(0, 5)`, `M(1, 1)` and `M(1, 2)`, and
`∫ ψ₂² = ∫ ψ`, two `R`-matrices that reconstruct a semisimple theory have the same linear term. -/
theorem coeff_one_eq_of_facts (M : ModuliIntersectionData.{1}) (H : IntegralFacts M)
    [Subsingleton (M.space 0 3)]
    (hstable : ∀ g n, Nonempty (M.space g n) → 2 < 2 * g + n)
    (h04 : ∀ x : M.space 0 4, ∃ y ∈ M.toModularGluingData.boundary 0 4, Joined y x)
    (h05 : ∀ x : M.space 0 5, ∃ y ∈ M.toModularGluingData.boundary 0 5, Joined y x)
    (h11 : ∀ x : M.space 1 1, ∃ y ∈ M.toModularGluingData.boundary 1 1, Joined y x)
    (h12 : ∀ x : M.space 1 2, ∃ y ∈ M.toModularGluingData.boundary 1 2, Joined y x)
    (hAB : M.integral 1 2 (M.psiClass (1 : Fin 2) ^ 2) = M.integral 1 1 (M.psiClass (0 : Fin 1)))
    (V : Type) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] (F : UnitalCohFT M V)
    (hF : F.IsSemisimple) (R R' : RMatrix F.pairing) (Θ Θ' : M.ClassFamily V)
    (hΘ : M.IsTranslation (R.translationCoeff F.unit) (fun g n => ⇑(F.degreeZero.omega g n)) Θ)
    (hΩ : M.IsRMatrixAction F.pairing_nondegenerate R Θ (fun g n => ⇑(F.omega g n)))
    (hΘ' : M.IsTranslation (R'.translationCoeff F.unit) (fun g n => ⇑(F.degreeZero.omega g n)) Θ')
    (hΩ' : M.IsRMatrixAction F.pairing_nondegenerate R' Θ' (fun g n => ⇑(F.omega g n))) :
    PowerSeries.coeff 1 R.series = PowerSeries.coeff 1 R'.series := by
  have : Nonempty (M.space 0 3) := by
    by_contra h
    have : IsEmpty (M.space 0 3) := not_nonempty_iff.1 h
    have h1 : (1 : ComplexCohomology (M.space 0 3)) = 0 :=
      eq_of_valueAt_eq ComplexCohomology.degreeZero_one (map_zero _) fun x => isEmptyElim x
    exact one_ne_zero (α := ℂ) (by rw [← H.integral_one, h1, map_zero])
  obtain ⟨f⟩ :=
    exists_frame ⟨this, fun a b => Subsingleton.elim a b ▸ Joined.refl a⟩ hF
  have v03 := f.hasTQFTValues_zero_three
  have step : ∀ g n, (∀ x : M.space g n, ∃ y ∈ M.toModularGluingData.boundary g n, Joined y x) →
      (∀ g' n', 2 < 2 * g' + n' → g' ≤ g → 3 * g' + n' < 3 * g + n → f.HasTQFTValues g' n') →
      f.HasTQFTValues g n := fun g n h hsmall => f.hasTQFTValues_of_boundary hstable h hsmall
  have v04 := step 0 4 h04 fun g' n' hs hg hlt => by
    obtain ⟨rfl, rfl⟩ : g' = 0 ∧ n' = 3 := by omega
    exact v03
  have v05 := step 0 5 h05 fun g' n' hs hg hlt => by
    obtain ⟨rfl, rfl | rfl⟩ : g' = 0 ∧ (n' = 3 ∨ n' = 4) := by omega
    exacts [v03, v04]
  have v11 := step 1 1 h11 fun g' n' hs hg hlt => by
    obtain ⟨rfl, rfl⟩ : g' = 0 ∧ n' = 3 := by omega
    exact v03
  have v12 := step 1 2 h12 fun g' n' hs hg hlt => by
    obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ :
        (g' = 0 ∧ n' = 3) ∨ (g' = 0 ∧ n' = 4) ∨ (g' = 1 ∧ n' = 1) := by omega
    exacts [v03, v04, v11]
  let D : Module.End ℂ V := PowerSeries.coeff 1 R.series - PowerSeries.coeff 1 R'.series
  have hD : ∀ u, f.coord (D u) = f.coord (PowerSeries.coeff 1 R.series u) -
      f.coord (PowerSeries.coeff 1 R'.series u) := fun u => by
    simp [D, LinearMap.sub_apply]
  have hoff : ∀ a b, a ≠ b → f.coord (D (f.basis a)) b = 0 := fun a b hab => by
    have h := (f.integral_zero_four H R hΘ v04 v05 hΩ hab).symm.trans
      (f.integral_zero_four H R' hΘ' v04 v05 hΩ' hab)
    have hsum : (∑ Γ : StableGraph 0 4, if Γ.numEdges = 1 ∧ Γ.legVertex 0 = Γ.legVertex 1 ∧
        Γ.legVertex 2 = Γ.legVertex 3 then (Γ.weight : ℂ) else 0) ≠ 0 := by
      have hq : 0 < ∑ Γ : StableGraph 0 4, if Γ.numEdges = 1 ∧ Γ.legVertex 0 = Γ.legVertex 1 ∧
          Γ.legVertex 2 = Γ.legVertex 3 then Γ.weight else 0 := by
        refine Finset.sum_pos' (fun Γ _ => ?_) ⟨splitSphere, Finset.mem_univ _, ?_⟩
        · split_ifs
          · exact div_nonneg zero_le_one (Nat.cast_nonneg _)
          · exact le_rfl
        · rw [if_pos ⟨rfl, rfl, rfl⟩]
          exact div_pos one_pos (Nat.cast_pos.2 (by positivity))
      have hc := (Rat.cast_ne_zero (α := ℂ)).2 hq.ne'
      simpa [apply_ite (Rat.cast : ℚ → ℂ), Rat.cast_sum] using hc
    have h' := mul_left_cancel₀ hsum h
    simp only [f.pairing_eq, f.coord_basis, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, if_true] at h'
    rw [hD, Pi.sub_apply, sub_eq_zero]
    exact mul_left_cancel₀ (f.theta_ne_zero b) h'
  have hdiag : ∀ a, f.coord (D (f.basis a)) a = 0 := fun a => by
    have h := (f.integral_one_one H R hΘ v11 v12 hΩ a).symm.trans
      (f.integral_one_one H R' hΘ' v11 v12 hΩ' a)
    have h1 : f.coord (D F.unit) a = f.coord (D (f.basis a)) a := by
      have hu : F.unit = ∑ b, f.basis b := f.coord.injective <| funext fun c => by
        simp [map_sum, Finset.sum_apply, f.coord_basis, f.coord_unit]
      rw [hu, map_sum, map_sum, Finset.sum_apply, Finset.sum_eq_single a]
      · exact fun b _ hb => hoff b a hb
      · simp
    have h2 : ∑ b, f.coord (D (f.basis a)) b = f.coord (D (f.basis a)) a := by
      rw [Finset.sum_eq_single a]
      · exact fun b _ hb => hoff a b (Ne.symm hb)
      · simp
    simp only [hD, Pi.sub_apply, Finset.sum_sub_distrib] at h1 h2 ⊢
    rw [hAB] at h
    linear_combination 2 * h - 2 * (M.integral 1 1 (M.psiClass (0 : Fin 1))) * h1 +
      2 * (M.integral 1 1 (M.psiClass (0 : Fin 1))) * h2
  refine sub_eq_zero.1 (f.basis.ext fun a => f.coord.injective (funext fun b => ?_))
  rw [LinearMap.zero_apply, map_zero, Pi.zero_apply]
  rcases eq_or_ne a b with rfl | hab
  exacts [hdiag a, hoff a b hab]

end StableMappingClass.Moduli
