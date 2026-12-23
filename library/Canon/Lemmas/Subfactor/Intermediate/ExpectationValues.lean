/-
The two expectations of the planar algebra of a tower on the projections of an intermediate
sequence.
-/
import Canon.Lemmas.PlanarAlgebra.RelabelOperations
import Canon.Lemmas.Subfactor.Intermediate.LeftExpectation
import Canon.Lemmas.Subfactor.Intermediate.Tower
import Canon.Lemmas.Subfactor.TowerPresentationProperties
import Canon.Lemmas.Subfactor.TowerPresentationUnique
import Canon.Subfactor.TowerPlanarAlgebra

/-!
# Expectations of the intermediate projections

In a planar algebra of a tower the expectation of `(T 0)' ∩ T n` onto `(T 1)' ∩ T n` takes `e 1`
to `δ⁻²` and the projection `f 1` of an intermediate sequence to its constant, at every level
`n ≥ 2`; the expectation of a level onto the one below takes `e n` to `τ` and `f n` to its
constant.

* `Subfactor.Intermediate.leftExpectation_gen`, `rightExpectation_gen`.
-/

namespace Subfactor

namespace Intermediate

open Tower PlanarAlgebraB

universe u

variable {B : Type u} [Ring B] [StarRing B] [Algebra ℂ B] [StarModule ℂ B]
  {T : ℕ → StarSubalgebra ℂ B} {e : ℕ → B} {tr : B →ₗ[ℂ] ℂ} {Q : ℕ → StarSubalgebra ℂ B}
  {f : ℕ → B} {ρ : ℕ → ℂ}

/-- The expectation of a level onto the one below on its last projections. -/
theorem rightExpectation_gen (h : IsAlgebraicJonesTower T e tr) (hs : IsSequence T e tr Q f ρ)
    {m : ℕ} {E : B → B} (hE : IsTraceExpectation tr (T (m + 1)) (T (m + 2)) E) :
    E (e (m + 1)) = tr (e 1) • (1 : B) ∧ E (f (m + 1)) = ρ m • (1 : B) :=
  ⟨hE.apply_eq (h.e_mem m) ((T (m + 1)).smul_mem (one_mem _) _) fun z hz => by
      rw [mul_smul_comm, mul_one, map_smul, smul_eq_mul, h.markov m z hz],
    hE.apply_eq (hs.f_mem h le_rfl) ((T (m + 1)).smul_mem (one_mem _) _) fun z hz => by
      rw [mul_smul_comm, mul_one, map_smul, smul_eq_mul, hs.tr_mul h m hz]⟩

variable {incl : ∀ k, relativeCommutant (T 0) (T k) →ₐ[ℂ] relativeCommutant (T 0) (T (k + 1))}
  (Φ : Presentation ℂ (fun k => relativeCommutant (T 0) (T k))
    (fun k => relativeCommutant (T 0) (T k)) incl) {δ : ℂ} {E' : ℕ → B → B}

/-- The left expectations of two neighbouring levels agree on the smaller one. -/
theorem leftExpectation_succ
    (hbox : ∀ (k : ℕ) (x : relativeCommutant (T 0) (T k)),
      Φ.toFun k (MonoidAlgebra.of ℂ _ (TangleB.box x)) = x)
    (hincl : ∀ (k : ℕ) (x : relativeCommutant (T 0) (T k)), (incl k x : B) = x) (hδ : δ ≠ 0)
    (hcap : ∀ (k : ℕ) (x : relativeCommutant (T 0) (T (k + 1))),
      (Φ.toFun (k + 1) (MonoidAlgebra.of ℂ _ (TangleB.capLeft (TangleB.box x))) : B) =
        δ • E' (k + 1) x)
    {k : ℕ} (x : relativeCommutant (T 0) (T (k + 1))) : E' (k + 2) x = E' (k + 1) x := by
  refine smul_right_injective B hδ (Eq.trans ?_ (hcap k x))
  have h1 := IsAlgebraicJonesTower.toFun_capLeft Φ hbox hcap (k := k + 1)
    (TangleB.box x).addStrand
  rw [Φ.map_addStrand, hbox, hincl, TangleB.capLeft_addStrand, Φ.map_addStrand, hincl] at h1
  exact h1.symm

/-- The left expectations on the first projections. -/
theorem leftExpectation_gen (h : IsAlgebraicJonesTower T e tr) (hs : IsSequence T e tr Q f ρ)
    (hbox : ∀ (k : ℕ) (x : relativeCommutant (T 0) (T k)),
      Φ.toFun k (MonoidAlgebra.of ℂ _ (TangleB.box x)) = x)
    (hincl : ∀ (k : ℕ) (x : relativeCommutant (T 0) (T k)), (incl k x : B) = x) (hδ : δ ≠ 0)
    (hτ : tr (e 1) = (δ ^ 2)⁻¹)
    (hjones : ∀ k i : ℕ, 1 ≤ i → i + 1 ≤ k →
      (Φ.toFun k (MonoidAlgebra.of ℂ _ (TangleB.jonesE k i)) : B) = δ • e i)
    (hE' : ∀ k, IsTraceExpectation tr (relativeCommutant (T 1) (T k))
      (relativeCommutant (T 0) (T k)) (E' k))
    (hcap : ∀ (k : ℕ) (x : relativeCommutant (T 0) (T (k + 1))),
      (Φ.toFun (k + 1) (MonoidAlgebra.of ℂ _ (TangleB.capLeft (TangleB.box x))) : B) =
        δ • E' (k + 1) x) (n : ℕ) :
    E' (n + 2) (e 1) = tr (e 1) • (1 : B) ∧ E' (n + 2) (f 1) = ρ 0 • (1 : B) := by
  obtain ⟨he1, hf1⟩ := e_f_mem_relativeCommutant h hs (le_refl 1)
  have hle : ∀ m, relativeCommutant (T 0) (T 2) ≤ relativeCommutant (T 0) (T (m + 2)) :=
    fun m x hx => ⟨hx.1, h.mono_le (by omega) hx.2⟩
  have he : ∀ m, E' (m + 2) (e 1) = tr (e 1) • (1 : B) := fun m => by
    have h1 := IsAlgebraicJonesTower.toFun_capLeft Φ hbox hcap (k := m + 1)
      (TangleB.jonesE (m + 2) 1)
    rw [TangleB.capLeft_jonesE, Φ.toFun_of_one, hjones _ _ le_rfl (by omega),
      (hE' _).apply_smul _ (hle m he1), smul_smul, ← sq] at h1
    rw [hτ, eq_inv_smul_iff₀ (pow_ne_zero _ hδ)]
    exact h1.symm
  refine ⟨he n, ?_⟩
  induction n with
  | zero => exact hs.leftExpectation_f_one h (hE' 2) hf1 he1 (he 0)
  | succ n ih =>
    rw [← ih]
    exact leftExpectation_succ Φ hbox hincl hδ hcap ⟨f 1, hle n hf1⟩

end Intermediate

end Subfactor
