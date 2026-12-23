import Canon.Lemmas.SatakeTheory.CoarseFunctor.CompactGeneration.Bundles.GoodBundle
import Canon.Lemmas.SatakeTheory.CoarseFunctor.CompactGeneration.Detect.FormExact
import Canon.Lemmas.SatakeTheory.CoarseFunctor.CompactGeneration.Detect.UniversalSmooth
import Canon.Lemmas.SatakeTheory.CoarseFunctor.CompactGeneration.Detection.FunctionalDet
import Canon.Lemmas.SatakeTheory.CoarseFunctor.CompactGeneration.Detection.TwistedSymmetric
import Mathlib.Algebra.Algebra.Rat
import Mathlib.Algebra.Lie.DirectSum
import Mathlib.LinearAlgebra.DirectSum.Finite

/-!
# The algebra of functionals on the sections of a bundle

Over a family of torsors on a two-chart curve with a frame there is an algebra with two systems of
functionals on the sections of the bundle over a divisor, whose determinants are units.  The Atiyah
algebra of the family acts on it by derivations for which the functionals are horizontal.

## Main results

* `SatakeTheory.CoarseFunctor.Detection.exists_functionalAlgebra`
-/

universe u v w

noncomputable section

open DirectSum Polynomial
open HopfAlgebra (AffineTorsor IsSelfPairing)
open ClassicalLanglands (IsFlatConnection)
open ClassicalLanglands.BunG (TwoChartTorsor)
open ClassicalLanglands.Picard (TwoChartCurve)
open SatakeTheory.CoarseFunctor.Detect

attribute [local instance] SatakeTheory.CoarseFunctor.Point.tensorLieRingModule
  SymmetricAlgebra.lieRingModule

namespace SatakeTheory.CoarseFunctor.Detection

section DirectSum

variable {A : Type u} [CommRing A] {L : Type v} [LieRing L] [Module A L] [LieRingModule L A]
  [LieRinehartRing A L] {ι : Type*} {M : ι → Type w} [∀ i, AddCommGroup (M i)]
  [∀ i, Module A (M i)] [∀ i, LieRingModule L (M i)]

/-- A direct sum of flat connections is flat. -/
instance [∀ i, IsFlatConnection A L (M i)] : IsFlatConnection A L (⨁ i, M i) where
  smul_lie a x m := by
    ext i
    rw [lie_module_bracket_apply, DirectSum.smul_apply, lie_module_bracket_apply,
      IsFlatConnection.smul_lie]
  lie_smul x a m := by
    ext i
    rw [lie_module_bracket_apply, DirectSum.add_apply, DirectSum.smul_apply, DirectSum.smul_apply,
      DirectSum.smul_apply, lie_module_bracket_apply, IsFlatConnection.lie_smul]

omit [LieRingModule L A] [LieRinehartRing A L] [Module A L] in
/-- The inclusions of the summands are horizontal. -/
theorem lof_lie [DecidableEq ι] (i : ι) (x : L) (m : M i) :
    lof A ι M i ⁅x, m⁆ = ⁅x, lof A ι M i m⁆ := by
  ext j
  rw [lie_module_bracket_apply]
  by_cases h : i = j
  · subst h
    simp
  · simp [lof_eq_of, of_eq_of_ne _ _ _ (Ne.symm h)]

end DirectSum

attribute [local instance] AffineTorsor.rowsModule

variable {k H : Type u} [Field k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  {C : TwoChartCurve k} {n : ℕ} {c : Fin n → Fin n → H} {σ : Equiv.Perm (Fin n)}
  (hσ : IsSelfPairing c σ) {R : Type u} [CommRing R] [Algebra k R] {T : TwoChartTorsor H C R}
  {b : ℕ} {v : Fin b → T.P₀.rows c × T.P₁.rows c} {m : ℤ} [Module.Finite R (Atiyah T)]
  [Module.Projective R (Atiyah T)]

/-- The forms of the good bundles are additive in the exponents. -/
def goodForms (hv : T.IsFrame c m v) (χ : closedForms R (Atiyah T)) :
    ℤ × ℕ →+ closedForms R (Atiyah T) where
  toFun p := goodForm hv χ p.1 (2 * p.2)
  map_zero' := by simp [goodForm]
  map_add' p q := by
    simp only [goodForm, Prod.fst_add, Prod.snd_add, add_smul, mul_add]
    abel

/-- **The algebra of functionals.**  Forms with values in its tensor product with a complex are
exact if those with values in the tensor products with the good bundles of large exponent are. -/
theorem exists_functionalAlgebra (τ₁ τ₂ : C.A₁ →ₗ[k] k) (hv : T.IsFrame c m v)
    (χ : closedForms R (Atiyah T)) (I : Ideal C.A₀) (a₁ a₂ : ℕ) (J : Type) :
    ∃ (B : Type u) (_ : CommRing B) (_ : Algebra R B) (_ : LieRingModule (Atiyah T) B)
      (_ : IsFlatConnection R (Atiyah T) B) (r₁ : Fin a₁ → EvalModule T.P₀ c I →ₗ[R] B)
      (r₂ : Fin a₂ → EvalModule T.P₀ c I →ₗ[R] B) (u : Bˣ) (y : J → B),
      (∀ (x : Atiyah T) (f g : B), ⁅x, f * g⁆ = ⁅x, f⁆ * g + f * ⁅x, g⁆) ∧
        (∀ l (x : Atiyah T) e, r₁ l ⁅x, e⁆ = ⁅x, r₁ l e⁆) ∧
        (∀ l (x : Atiyah T) e, r₂ l ⁅x, e⁆ = ⁅x, r₂ l e⁆) ∧
        (∀ x : Atiyah T, ⁅x, (u : B)⁆ = χ.1 x • (u : B)) ∧ (∀ (x : Atiyah T) j, ⁅x, y j⁆ = 0) ∧
        IsUnit (functionalDet hσ τ₁ v r₁) ∧ IsUnit (functionalDet hσ τ₂ v r₂) ∧
        (∀ (S : Type u) [CommRing S] [Algebra R S] (s₁ : Fin a₁ → EvalModule T.P₀ c I →ₗ[R] S)
          (s₂ : Fin a₂ → EvalModule T.P₀ c I →ₗ[R] S) (w : Sˣ) (z : J → S),
          IsUnit (functionalDet hσ τ₁ v s₁) → IsUnit (functionalDet hσ τ₂ v s₂) →
            ∃ φ : B →ₐ[R] S, (∀ l e, φ (r₁ l e) = s₁ l e) ∧ (∀ l e, φ (r₂ l e) = s₂ l e) ∧
              φ u = w ∧ ∀ j, φ (y j) = z j) ∧
        (∀ (K : Type u) [AddCommGroup K] [Module R K] [LieRingModule (Atiyah T) K]
          [IsFlatConnection R (Atiyah T) K] (δ : Module.End R K) (l₀ : ℤ → ℤ → ℕ),
          (∀ (i e : ℤ) (l j : ℕ), l₀ i e ≤ l → (j : ℤ) = e + l * (a₁ + a₂) →
            IsFormExact (Atiyah T) (δ.lTensor (GoodBundle hv χ I i l j))) →
              IsFormExact (Atiyah T) (δ.lTensor B)) ∧
        (FDComod.IsComatrix (k := k) c → ∀ [Module.Finite k (C.A₀ ⧸ I)] [IsNoetherianRing R]
          [Finite J], Algebra.Smooth R B) := by
  let E := EvalModule T.P₀ c I
  let P := ⨁ _ : Fin a₁ ⊕ Fin a₂, E
  let inc (l : Fin a₁ ⊕ Fin a₂) : E →ₗ[R] P := lof R _ (fun _ ↦ E) l
  have hinc (l) (x : Atiyah T) (e : E) : inc l ⁅x, e⁆ = ⁅x, inc l e⁆ :=
    lof_lie (A := R) (M := fun _ ↦ E) l x e
  let d₁ := functionalDet hσ τ₁ v fun l ↦ SymmetricAlgebra.ι R P ∘ₗ inc (.inl l)
  let d₂ := functionalDet hσ τ₂ v fun l ↦ SymmetricAlgebra.ι R P ∘ₗ inc (.inr l)
  have hs (x : Atiyah T) : ⁅x, d₁ * d₂⁆ = -((goodForms hv χ (0, 1)).1 x • (d₁ * d₂)) := by
    have h : (goodForms hv χ (0, 1)).1 x = -(4 * (frameTrace hv).1 x) := by
      simp [goodForms, goodForm]
    rw [SymmetricAlgebra.lie_mul, lie_functionalDet hσ τ₁ _ (fun l ↦ hinc _) hv,
      lie_functionalDet hσ τ₂ _ (fun l ↦ hinc _) hv, h, neg_smul, neg_neg, mul_smul_comm,
      mul_smul_comm, mul_comm d₂, ← add_smul]
    congr 1
    ring
  have hlift {S : Type u} [CommRing S] [Algebra R S] (ρ : P →ₗ[R] S) :
      SymmetricAlgebra.lift ρ (d₁ * d₂) = functionalDet hσ τ₁ v (fun l ↦ ρ ∘ₗ inc (.inl l)) *
        functionalDet hσ τ₂ v fun l ↦ ρ ∘ₗ inc (.inr l) := by
    rw [map_mul, map_functionalDet, map_functionalDet]
    congr 2 <;> exact funext fun l ↦ LinearMap.ext fun e ↦ SymmetricAlgebra.lift_ι_apply _ _
  let _ : Algebra ℚ R := ((algebraMap k R).comp (algebraMap ℚ k)).toAlgebra
  have hD : SymmetricAlgebra.parts R P (d₁ * d₂) = monomial (2 * a₁ + 2 * a₂) (d₁ * d₂) := by
    rw [map_mul, parts_functionalDet, parts_functionalDet, monomial_mul_monomial, Fintype.card_fin,
      Fintype.card_fin]
  have h := exists_twistedSymmetric J (goodForms hv χ) (inc := inc) (proj := component R _ _) hinc
    (fun l x p ↦ lie_module_bracket_apply x p l) sum_univ_of hs hD
  obtain ⟨B, _, _, _, _, r, u, y', y, hB, hr, hu, hy, hunit₀, huniv, hex⟩ := h
  have hunit := hunit₀
  rw [hlift, IsUnit.mul_iff] at hunit
  refine ⟨B, inferInstance, inferInstance, inferInstance, inferInstance,
    fun l ↦ r ∘ₗ inc (.inl l), fun l ↦ r ∘ₗ inc (.inr l), u, y, hB, fun l x e ↦ ?_, fun l x e ↦ ?_,
    fun x ↦ ?_, hy, hunit.1, hunit.2, fun S _ _ s₁ s₂ w z h₁ h₂ ↦ ?_,
    fun K _ _ _ _ δ l₀ hK ↦ hex K δ fun p j ↦ ?_, fun hc _ _ _ ↦ ?_⟩
  · exact (congrArg r (hinc _ x e)).trans (hr x _)
  · exact (congrArg r (hinc _ x e)).trans (hr x _)
  · rw [hu]
    simp [goodForms, goodForm]
  · let ρ : P →ₗ[R] S := toModule R _ S (Sum.elim s₁ s₂)
    have hρ (l) (e : E) : ρ (inc l e) = Sum.elim s₁ s₂ l e :=
      toModule_lof (M := fun _ ↦ E) R l e
    obtain ⟨φ, ⟨hφ, hφu, -, hφy⟩, -⟩ := huniv S ρ w 1 z (by
      rw [hlift]
      refine IsUnit.mul ?_ ?_
      · convert h₁
        exact LinearMap.ext (hρ _)
      · convert h₂
        exact LinearMap.ext (hρ _))
    exact ⟨φ, fun l e ↦ (hφ _).trans (hρ _ e), fun l e ↦ (hφ _).trans (hρ _ e), hφu, hφy⟩
  · let e : ℤ := j - 2 * p.2 * (a₁ + a₂)
    have hp (N : ℕ) : p + N • ((0, 1) : ℤ × ℕ) = (p.1, p.2 + N) := by ext <;> simp
    refine ⟨l₀ p.1 e, hK _ e _ _ ?_ ?_⟩
    · rw [hp]
      show l₀ p.1 e ≤ 2 * (p.2 + l₀ p.1 e)
      omega
    · rw [hp]
      push_cast
      ring
  · obtain ⟨_, _⟩ := EvalModule.finite_projective T.P₀ hc I
    exact SymmetricAlgebra.smooth_of_universal hunit₀ huniv

end SatakeTheory.CoarseFunctor.Detection
