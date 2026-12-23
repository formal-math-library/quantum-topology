/-
Stratified isotopies with several parameters.
-/
import Canon.Lemmas.Walker.Frames.Existence
import Canon.Lemmas.Walker.Perturbation.Clean
import Canon.Lemmas.Walker.Turning.Lifting

/-!
# Stratified isotopies with several parameters

The representations of a surface group are moved by isotopies with several parameters: the times of
several isotopies, one after the other.  The vectors normal to the moved representations of a free
group have a unitary matrix, which depends continuously on all parameters and on the character.

## Main definition

* `ComparisonTheorems.Walker.IsStratifiedFamily φ`

## Main results

* `ComparisonTheorems.Walker.IsStratifiedFamily.mul`
* `ComparisonTheorems.Walker.isStratifiedFamily_twistProd`
* `ComparisonTheorems.Walker.IsStratifiedFamily.exists_hasMatrix`
-/

open Matrix Function
open scoped ContDiff

noncomputable section

namespace ComparisonTheorems.Walker

variable {g m : ℕ} {T T' F Γ G : Type*} [NormedAddCommGroup T] [NormedSpace ℝ T]
  [NormedAddCommGroup T'] [NormedSpace ℝ T'] [Group F] [Group Γ] [Group G]

/-- A family `φ` of permutations of `Hom(Γ, SU(2))` with parameters in a normed space is smooth
together with its inverses, commutes with conjugation and fixes the reducible representations. -/
structure IsStratifiedFamily (φ : T → Equiv.Perm (Γ →* specialUnitaryGroup (Fin 2) ℂ)) : Prop where
  /-- The family is smooth. -/
  smooth : ∀ γ : Γ, ∃ (k : ℕ) (δ : Fin k → Γ)
    (E : T × (Fin k → Fin 2 → Fin 2 → ℂ) → Fin 2 → Fin 2 → ℂ),
    ContDiff ℝ ∞ E ∧ ∀ t ρ, E (t, fun i p q => (ρ (δ i)).1 p q) = fun p q => (φ t ρ γ).1 p q
  /-- The family of the inverses is smooth. -/
  smooth_symm : ∀ γ : Γ, ∃ (k : ℕ) (δ : Fin k → Γ)
    (E : T × (Fin k → Fin 2 → Fin 2 → ℂ) → Fin 2 → Fin 2 → ℂ), ContDiff ℝ ∞ E ∧
      ∀ t ρ, E (t, fun i p q => (ρ (δ i)).1 p q) = fun p q => ((φ t).symm ρ γ).1 p q
  /-- The members commute with conjugation. -/
  map_conj : ∀ t k ρ, φ t (SU2Rep.conj k ρ) = SU2Rep.conj k (φ t ρ)
  /-- The members fix the reducible representations. -/
  map_reducible : ∀ t ρ, ¬SU2Rep.IsIrreducible ρ → φ t ρ = ρ

/-- Smooth families of maps compose. -/
theorem exists_contDiff_comp
    {φ ψ : T → (Γ →* specialUnitaryGroup (Fin 2) ℂ) → Γ →* specialUnitaryGroup (Fin 2) ℂ}
    (hφ : ∀ γ : Γ, ∃ (k : ℕ) (δ : Fin k → Γ)
      (E : T × (Fin k → Fin 2 → Fin 2 → ℂ) → Fin 2 → Fin 2 → ℂ),
      ContDiff ℝ ∞ E ∧ ∀ t ρ, E (t, fun i p q => (ρ (δ i)).1 p q) = fun p q => (φ t ρ γ).1 p q)
    (hψ : ∀ γ : Γ, ∃ (k : ℕ) (δ : Fin k → Γ)
      (E : T × (Fin k → Fin 2 → Fin 2 → ℂ) → Fin 2 → Fin 2 → ℂ),
      ContDiff ℝ ∞ E ∧ ∀ t ρ, E (t, fun i p q => (ρ (δ i)).1 p q) = fun p q => (ψ t ρ γ).1 p q)
    (γ : Γ) : ∃ (k : ℕ) (δ : Fin k → Γ)
      (E : T × (Fin k → Fin 2 → Fin 2 → ℂ) → Fin 2 → Fin 2 → ℂ), ContDiff ℝ ∞ E ∧
        ∀ t ρ, E (t, fun i p q => (ρ (δ i)).1 p q) = fun p q => (φ t (ψ t ρ) γ).1 p q := by
  obtain ⟨k, δ, E, hE, hEφ⟩ := hφ γ
  choose l ε D hD hDψ using fun i => hψ (δ i)
  let e := Fintype.equivFin ((i : Fin k) × Fin (l i))
  let ε' : (i : Fin k) × Fin (l i) → Γ := fun s => ε s.1 s.2
  refine ⟨_, ε' ∘ e.symm, fun z => E (z.1, fun i => D i (z.1, fun j => z.2 (e ⟨i, j⟩))), ?_,
    fun t ρ => ?_⟩
  · exact hE.comp (contDiff_fst.prodMk (contDiff_pi.2 fun i => (hD i).comp
      (contDiff_fst.prodMk (contDiff_pi.2 fun j => (contDiff_apply ℝ _ _).comp contDiff_snd))))
  · simp only [Function.comp_apply, Equiv.symm_apply_apply]
    rw [← hEφ]
    exact congrArg (fun z => E (t, z)) (funext fun i => hDψ i t ρ)

namespace IsStratifiedFamily

variable {φ ψ : T → Equiv.Perm (Γ →* specialUnitaryGroup (Fin 2) ℂ)}

/-- Families with several parameters compose. -/
theorem mul (hφ : IsStratifiedFamily φ) (hψ : IsStratifiedFamily ψ) :
    IsStratifiedFamily fun t => φ t * ψ t where
  smooth := exists_contDiff_comp (φ := fun t ρ => φ t ρ) (ψ := fun t ρ => ψ t ρ) hφ.smooth hψ.smooth
  smooth_symm := exists_contDiff_comp (φ := fun t ρ => (ψ t).symm ρ) (ψ := fun t ρ => (φ t).symm ρ)
    hψ.smooth_symm hφ.smooth_symm
  map_conj t k ρ := by simp only [Equiv.Perm.mul_apply, hψ.map_conj, hφ.map_conj]
  map_reducible t ρ hρ := by
    rw [Equiv.Perm.mul_apply, hψ.map_reducible t ρ hρ, hφ.map_reducible t ρ hρ]

/-- The parameters may be changed smoothly. -/
theorem reparam (hφ : IsStratifiedFamily φ) {τ : T' → T} (hτ : ContDiff ℝ ∞ τ) :
    IsStratifiedFamily fun t => φ (τ t) where
  smooth γ := by
    obtain ⟨k, δ, E, hE, h⟩ := hφ.smooth γ
    exact ⟨k, δ, fun z => E (τ z.1, z.2), hE.comp ((hτ.comp contDiff_fst).prodMk contDiff_snd),
      fun t => h (τ t)⟩
  smooth_symm γ := by
    obtain ⟨k, δ, E, hE, h⟩ := hφ.smooth_symm γ
    exact ⟨k, δ, fun z => E (τ z.1, z.2), hE.comp ((hτ.comp contDiff_fst).prodMk contDiff_snd),
      fun t => h (τ t)⟩
  map_conj t := hφ.map_conj (τ t)
  map_reducible t := hφ.map_reducible (τ t)

end IsStratifiedFamily

/-- A stratified isotopy is a family with one parameter. -/
theorem IsStratifiedIsotopy.isStratifiedFamily
    {Φ : ℝ → Equiv.Perm (Γ →* specialUnitaryGroup (Fin 2) ℂ)} (hΦ : IsStratifiedIsotopy Φ) :
    IsStratifiedFamily Φ :=
  ⟨hΦ.smooth, hΦ.smooth_symm, hΦ.map_conj, fun t _ => hΦ.map_reducible t⟩

/-- The composites of twists form a family whose parameters are the times of the twists. -/
theorem isStratifiedFamily_twistProd (C : Fin m → HandleCurve Γ g) :
    IsStratifiedFamily (twistProd C) := by
  induction m with
  | zero =>
    have h : twistProd C = fun _ => 1 := funext fun s => by simp [twistProd]
    rw [h]
    exact IsStratifiedIsotopy.one.isStratifiedFamily.reparam (τ := fun _ => (0 : ℝ)) contDiff_const
  | succ m ih =>
    simp only [funext (twistProd_succ C)]
    exact ((C 0).isStratifiedIsotopy_twist.isStratifiedFamily.reparam (contDiff_apply ℝ ℝ 0)).mul
      ((ih (C ∘ Fin.succ)).reparam (contDiff_pi.2 fun i => contDiff_apply ℝ ℝ i.succ))

/-- A family of homomorphisms of a free group to the real numbers is continuous if it is so on a
basis. -/
theorem continuous_logarithm {S ι : Type*} [TopologicalSpace S] (x : FreeGroupBasis ι G)
    {w : S → Additive G →+ ℝ} (hw : ∀ i, Continuous fun s => w s (.ofMul (x i))) (γ : G) :
    Continuous fun s => w s (.ofMul γ) := by
  refine basis_induction (p := fun γ => Continuous fun s => w s (.ofMul γ)) x ?_ hw
    (fun γ δ hγ hδ => ?_) (fun γ hγ => ?_) γ
  · simpa only [ofMul_one, map_zero] using continuous_const
  · simp only [ofMul_mul, map_add]
    exact hγ.add hδ
  · simp only [ofMul_inv, map_neg]
    exact hγ.neg

/-- **The unitary matrices of the vectors normal to moved representations** depend continuously on
the parameters of the movement and on a logarithm of the character. -/
theorem IsStratifiedFamily.exists_hasMatrix_of_character_eq
    {φ : T → Equiv.Perm (Γ →* specialUnitaryGroup (Fin 2) ℂ)} (hφ : IsStratifiedFamily φ)
    {a b : Fin g → F} {B : FreeGroupBasis (Fin g ⊕ Fin g) F} (ha : a = fun i => B (.inl i))
    (hb : b = fun i => B (.inr i)) {p : F →* Γ} (hp : Surjective p)
    (hR : p (SU2Rep.commutatorProd a b g) = 1) {j : Γ →* G} (hj : Surjective j)
    (x : FreeGroupBasis (Fin g) G) {S : Type*} [TopologicalSpace S] {τ : S → T} (hτ : Continuous τ)
    {w : S → Additive G →+ ℝ} (hw : ∀ i, Continuous fun s => w s (.ofMul (x i)))
    {v : S → Additive F →+ ℝ} (hv : ∀ k, Continuous fun s => v s (.ofMul (B k)))
    (hχ : ∀ s, character (v s) = (character (w s)).comp (j.comp p)) :
    ∃ V : C(S, unitaryGroup (Fin g) ℂ), ∀ s, HasMatrix a b (v s) (V s).1
      (normalVectors (movedRestrictions p j (φ (τ s))) (character (v s))) := by
  subst ha hb
  obtain ⟨N, hNi, hN, hNc⟩ := exists_normalMap_moved hφ.smooth hφ.smooth_symm hφ.map_conj
    hφ.map_reducible hp hj x
  refine Walker.exists_hasMatrix B hv (fun s => by rw [hχ, hN])
    (fun s => hNi (τ s) (character (w s))) (fun y γ =>
      continuous_comp_character x (h := fun t η => N t η y γ) (hNc y γ) hτ fun i =>
        Circle.exp.continuous.comp (continuous_const.mul (hw i)))
    (fun s z hz => isCrossed_of_mem_normalVectors hz)
    fun s z hz => hermitianForm_self_eq_zero ?_ hz
  rintro _ ⟨σ, rfl⟩
  change φ (τ s) (σ.comp j) (p _) = 1
  rw [hR, map_one]

/-- The unitary matrices of the vectors normal to moved representations, for a logarithm that comes
from the free group. -/
theorem IsStratifiedFamily.exists_hasMatrix
    {φ : T → Equiv.Perm (Γ →* specialUnitaryGroup (Fin 2) ℂ)} (hφ : IsStratifiedFamily φ)
    {a b : Fin g → F} {B : FreeGroupBasis (Fin g ⊕ Fin g) F} (ha : a = fun i => B (.inl i))
    (hb : b = fun i => B (.inr i)) {p : F →* Γ} (hp : Surjective p)
    (hR : p (SU2Rep.commutatorProd a b g) = 1) {j : Γ →* G} (hj : Surjective j)
    (x : FreeGroupBasis (Fin g) G) {S : Type*} [TopologicalSpace S] {τ : S → T} (hτ : Continuous τ)
    {w : S → Additive G →+ ℝ} (hw : ∀ i, Continuous fun s => w s (.ofMul (x i)))
    {v : S → Additive F →+ ℝ} (hv : ∀ s γ, v s (.ofMul γ) = w s (.ofMul (j (p γ)))) :
    ∃ V : C(S, unitaryGroup (Fin g) ℂ), ∀ s, HasMatrix a b (v s) (V s).1
      (normalVectors (movedRestrictions p j (φ (τ s))) (character (v s))) :=
  hφ.exists_hasMatrix_of_character_eq ha hb hp hR hj x hτ hw
    (fun k => by simpa only [hv] using continuous_logarithm x hw _)
    fun s => MonoidHom.ext fun γ => congrArg (fun r => Circle.exp (2 * Real.pi * r)) (hv s γ)

end ComparisonTheorems.Walker

end
