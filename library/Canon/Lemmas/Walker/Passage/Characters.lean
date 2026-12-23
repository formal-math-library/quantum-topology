/-
Finitely many characters come from both handlebodies of a rational homology sphere.
-/
import Canon.Lemmas.Walker.BaseCase.Homology
import Canon.Lemmas.Walker.Passage.Compact
import Canon.Lemmas.Walker.Perturbation.Near

/-!
# The common characters of the two handlebodies

The characters of the surface that come from both handlebodies are those of the first homology group
of the manifold.  Their order divides the determinant of the homology matrix, so there are finitely
many of them if this is not `0`.

## Main results

* `ComparisonTheorems.Walker.zpow_det_homologyMatrix_eq_one`
* `ComparisonTheorems.Walker.finite_setOf_abelianRep_mem`
-/

open Casson.IsCassonOrientation (homologyMatrix exponentSum)
open Function Set
open Matrix (specialUnitaryGroup)

namespace ComparisonTheorems.Walker

/-- If the products of the powers `y q ^ M q s` are `1`, then the order of every `y q` divides the
determinant of `M`. -/
theorem zpow_det_eq_one {n A : Type*} [Fintype n] [DecidableEq n] [CommGroup A] (M : Matrix n n ℤ)
    {y : n → A} (h : ∀ s, ∏ q, y q ^ M q s = 1) (q : n) : y q ^ M.det = 1 := by
  have h1 : ∀ r, y r ^ (M.det • (1 : Matrix n n ℤ)) r q = ∏ s, (y r ^ M r s) ^ M.adjugate s q := by
    intro r
    rw [← Matrix.mul_adjugate, Matrix.mul_apply]
    simp only [← zpow_mul]
    exact map_prod (zpowersHom _ (y r)) (fun s => Multiplicative.ofAdd (M r s * M.adjugate s q))
      Finset.univ
  have h2 : y q ^ M.det = ∏ r, y r ^ (M.det • (1 : Matrix n n ℤ)) r q := by
    rw [Finset.prod_eq_single q (fun r _ hr => by simp [hr]) (by simp)]
    simp
  rw [h2, Finset.prod_congr rfl fun r _ => h1 r, Finset.prod_comm]
  exact Finset.prod_eq_one fun s _ => by rw [Finset.prod_zpow, h s, one_zpow]

variable {g : ℕ} {F Γ G₁ G₂ : Type*} [Group F] [Group Γ] [Group G₁] [Group G₂]

/-- The value of a homomorphism to an abelian group, from its values on a free basis. -/
theorem apply_eq_prod_exponentSum {G A : Type*} [Group G] [CommGroup A]
    (x : FreeGroupBasis (Fin g) G) (f : G →* A) (γ : G) :
    f γ = ∏ k, f (x k) ^ exponentSum x γ k := by
  simpa using congrArg (Abelianization.lift f) (abelianization_eq_prod_exponentSum x γ)

/-- The order of a homomorphism to an abelian group that comes from both handlebodies divides the
determinant of the homology matrix. -/
theorem zpow_det_homologyMatrix_eq_one {A : Type*} [CommGroup A] {c : Fin (2 * g) → F}
    {x₁ : FreeGroupBasis (Fin g) G₁} {x₂ : FreeGroupBasis (Fin g) G₂} {j₁ : F →* G₁}
    {j₂ : F →* G₂} {f₁ : G₁ →* A} {f₂ : G₂ →* A} (h : ∀ γ, f₁ (j₁ γ) = f₂ (j₂ γ)) (γ : G₁) :
    f₁ γ ^ (homologyMatrix c x₁ x₂ j₁ j₂).det = 1 := by
  let y : Fin (2 * g) → A := fun q =>
    if h : (q : ℕ) < g then f₁ (x₁ ⟨q, h⟩) else (f₂ (x₂ ⟨q - g, by omega⟩))⁻¹
  have hy : ∀ s, ∏ q, y q ^ homologyMatrix c x₁ x₂ j₁ j₂ q s = 1 := fun s => by
    have h1 := h (c s)
    rw [apply_eq_prod_exponentSum x₁, apply_eq_prod_exponentSum x₂, ← mul_inv_eq_one,
      ← Finset.prod_inv_distrib] at h1
    rw [← Equiv.prod_comp (finSumFinEquiv.trans (finCongr (two_mul g).symm)),
      Fintype.prod_sum_type]
    refine Eq.trans ?_ h1
    congr 1 <;> exact Finset.prod_congr rfl fun k _ => by simp [y, homologyMatrix]
  rw [apply_eq_prod_exponentSum x₁, ← Finset.prod_zpow]
  refine Finset.prod_eq_one fun k _ => ?_
  have h2 := zpow_det_eq_one _ hy ⟨k, by omega⟩
  simp only [y, Fin.is_lt, dif_pos, Fin.eta] at h2
  rw [zpow_comm, h2, one_zpow]

/-- A character is determined by its abelian representation. -/
theorem abelianRep_injective : Injective (abelianRep (F := F)) := fun χ ψ h =>
  MonoidHom.ext fun γ => Circle.ext (by
    simpa [abelianRep, Gauge.coe_torusSU2] using
      congrArg (fun A : specialUnitaryGroup (Fin 2) ℂ => A.1 0 0) (DFunLike.congr_fun h γ))

/-- An abelian representation that comes from a handlebody comes from a character of its group. -/
theorem exists_comp_eq_of_abelianRep_mem {p : F →* Γ} {j : Γ →* G₁} (hp : Surjective p)
    (hj : Surjective j) {χ : F →* Circle} (h : abelianRep χ ∈ movedRestrictions p j id) :
    ∃ χ' : G₁ →* Circle, χ = χ'.comp (j.comp p) := by
  obtain ⟨σ, hσ⟩ := h
  obtain ⟨χ', rfl⟩ : ∃ χ', σ = abelianRep χ' := exists_eq_abelianRep fun γ => by
    obtain ⟨δ, rfl⟩ := (hj.comp hp) γ
    have h1 := congrArg (fun A : specialUnitaryGroup (Fin 2) ℂ => A.1 0 1) (DFunLike.congr_fun hσ δ)
    simpa [abelianRep, Gauge.coe_torusSU2] using h1
  exact ⟨χ', abelianRep_injective hσ.symm⟩

/-- **The common characters of the two handlebodies are finite in number**, if the determinant of
the homology matrix is not `0`. -/
theorem finite_setOf_abelianRep_mem {Φ : ℝ → Equiv.Perm (Γ →* specialUnitaryGroup (Fin 2) ℂ)}
    (hΦ : IsStratifiedIsotopy Φ) (s : ℝ) {c : FreeGroupBasis (Fin (2 * g)) F} {p : F →* Γ}
    {j₁ : Γ →* G₁} {j₂ : Γ →* G₂} {x₁ : FreeGroupBasis (Fin g) G₁} {x₂ : FreeGroupBasis (Fin g) G₂}
    (hp : Surjective p) (hj₁ : Surjective j₁) (hj₂ : Surjective j₂)
    (h : (homologyMatrix c x₁ x₂ (j₁.comp p) (j₂.comp p)).det ≠ 0) :
    {χ | abelianRep χ ∈ movedRestrictions p j₁ (Φ s) ∩ movedRestrictions p j₂ id}.Finite := by
  set d := (homologyMatrix c x₁ x₂ (j₁.comp p) (j₂.comp p)).det
  have hfin : {z : Circle | z ^ d.natAbs = 1}.Finite :=
    ((Polynomial.nthRootsFinset d.natAbs (1 : ℂ)).finite_toSet.preimage
      Circle.coe_injective.injOn).subset fun z hz => by
        rw [mem_preimage, Finset.mem_coe, Polynomial.mem_nthRootsFinset (by omega)]
        exact_mod_cast congrArg ((↑) : Circle → ℂ) hz
  refine ((Set.Finite.pi' fun _ => hfin).preimage (f := fun (χ : F →* Circle) k => χ (c k))
    fun χ _ ψ _ h => c.ext_hom χ ψ fun k => congrFun h k).subset ?_
  rintro χ ⟨h1, h2⟩ k
  rw [← mul_one (Φ s), abelianRep_mem_movedRestrictions_mul_iff hp fun ρ => hΦ.map_reducible s]
    at h1
  obtain ⟨χ₁, e₁⟩ := exists_comp_eq_of_abelianRep_mem hp hj₁ h1
  obtain ⟨χ₂, e₂⟩ := exists_comp_eq_of_abelianRep_mem hp hj₂ h2
  have h3 := zpow_det_homologyMatrix_eq_one (c := c) (x₁ := x₁) (x₂ := x₂) (j₁ := j₁.comp p)
    (j₂ := j₂.comp p) (f₁ := χ₁) (f₂ := χ₂) (fun γ => DFunLike.congr_fun (e₁.symm.trans e₂) γ)
    (j₁ (p (c k)))
  exact pow_natAbs_eq_one.2 (e₁ ▸ h3)

end ComparisonTheorems.Walker
