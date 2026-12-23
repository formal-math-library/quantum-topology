/-
Towers on the Hilbert space of their trace.
-/
import Canon.Lemmas.SmallIndexSubfactors.Composite.TensorTowerData
import Canon.Lemmas.Subfactor.JonesTowerRestart
import Canon.Lemmas.Subfactor.JonesTowerStructure
import Canon.Subfactor.TowerLimit

/-!
# Towers with a trace vector

A tower of von Neumann algebras with the laws of the iterated basic construction, whose trace is
the functional of a vector, is a Jones tower of its first two levels exactly when these are
factors of type II₁ and the vector is cyclic for the levels.

## Main results

* `ofJonesTower`: a Jones tower on the Hilbert space of its trace is such a tower.
* `existsUnique_jonesTower_iff`: the converse.
-/

open scoped InnerProductSpace
open SmallIndexSubfactors Subfactor VonNeumannAlgebra

namespace Published3.Links.Subfactor

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

/-- A Jones tower on the Hilbert space of its trace, as a tower with a trace vector. -/
def ofJonesTower {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {N M : VonNeumannAlgebra H} (J : JonesTower N M E) : VectorTower E where
  level := J.level
  proj := J.proj
  tr := J.tr
  vec := J.vec
  algebraic := J.isJonesTower.isAlgebraic
  tr_eq := J.tr_eq

/-- The trace of a tower with a trace vector is a trace of every level. -/
theorem isTrace_level (A : VectorTower E) (k : ℕ) : (A.level k).IsTrace fun x => A.tr x := by
  refine ⟨⟨Pi.single 0 A.vec, ?_, fun x _ => ?_⟩, A.algebraic.tr_one,
    A.algebraic.tr_mul_comm k, fun x hx h => A.algebraic.eq_zero_of_tr_star_mul_self hx h⟩
  · refine summable_of_ne_finset_zero (s := {0}) fun n hn => ?_
    rw [Pi.single_eq_of_ne (by simpa using hn), norm_zero, zero_pow two_ne_zero]
  · refine (A.tr_eq x).trans ((tsum_eq_single 0 fun n hn => ?_).trans ?_).symm
    · rw [Pi.single_eq_of_ne hn, inner_zero_left]
    · rw [Pi.single_eq_same]

/-- A Jones tower on the Hilbert space of its trace is determined by its tower with a trace
vector. -/
theorem ofJonesTower_injective {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {N M : VonNeumannAlgebra H} :
    Function.Injective (ofJonesTower : JonesTower N M E → VectorTower E) := by
  rintro ⟨l, p, t, hJ, v, ht, hv, m, hm, hm'⟩ ⟨l', p', t', hJ', v', ht', hv', n, hn, hn'⟩ h
  obtain ⟨rfl, rfl, rfl, rfl⟩ : l = l' ∧ p = p' ∧ t = t' ∧ v = v' := by
    simpa only [ofJonesTower, VectorTower.mk.injEq] using h
  obtain rfl : m = n := le_antisymm (hm' _ hn) (hn' _ hm)
  rfl

/-- **Towers with a trace vector and Jones towers.** A tower with a trace vector is the Jones
tower of its first two levels, on the Hilbert space of its trace and in one way only, exactly when
these levels are factors of type II₁ and the vector is cyclic for the levels. -/
theorem existsUnique_jonesTower_iff (A : VectorTower E) :
    (∃! J : JonesTower (A.level 0) (A.level 1) E, ofJonesTower J = A) ↔
      (A.level 0).IsIIOneFactor ∧ (A.level 1).IsIIOneFactor ∧
        Dense {ξ : E | ∃ k, ∃ x ∈ A.level k, x A.vec = ξ} := by
  constructor
  · rintro ⟨J, hJ, -⟩
    refine ⟨J.isJonesTower.1, J.isJonesTower.2.1, ?_⟩
    have h := J.dense
    have e1 : J.level = A.level := congrArg VectorTower.level hJ
    have e2 : J.vec = A.vec := congrArg VectorTower.vec hJ
    rwa [e1, e2] at h
  · rintro ⟨h0, h1, hd⟩
    have hidx : jonesIndex (A.level 0) (A.level 1) ≠ ⊤ := by
      rw [A.algebraic.jonesIndex_eq h0.1 (A.algebraic.mono 0) (isTrace_level A 1)
        (StarAlgEquiv.refl ℂ (A.level 1).toStarSubalgebra) (fun _ => Iff.rfl) fun _ => rfl]
      exact ENNReal.ofReal_ne_top
    have hle : ∀ P : VonNeumannAlgebra E, (∀ i, A.level (i + 2) ≤ P) → bicommutant A.union ≤ P :=
      fun P hP => bicommutant_le fun a ha => by
        obtain ⟨k, hk⟩ := A.exists_mem_level ha
        exact hP k (A.algebraic.mono_le (Nat.le_add_right k 2) hk)
    refine ⟨{ level := A.level
              proj := A.proj
              tr := A.tr
              isJonesTower := isJonesTower_of_isAlgebraicJonesTower h0 h1 (A.algebraic.mono 0) hidx
                A.algebraic ⟨StarAlgEquiv.refl ℂ (A.level 1).toStarSubalgebra, fun _ => Iff.rfl,
                  fun τ hτ x => IsTrace.eq_of_isFactor h1.1 hτ (isTrace_level A 1) x.2⟩
              vec := A.vec
              tr_eq := A.tr_eq
              dense := hd
              limit := bicommutant A.union
              level_le_limit := fun i x hx => mem_bicommutant_of_mem (A.mem_union hx)
              limit_le := hle }, rfl, fun J hJ => ofJonesTower_injective hJ⟩

end Published3.Links.Subfactor
