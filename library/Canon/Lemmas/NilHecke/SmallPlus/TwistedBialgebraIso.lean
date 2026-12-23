import Canon.Algebra.PDG.GrothendieckGroup
import Canon.Algebra.TwistedBialgebraIso
import Canon.Lemmas.NilHecke.SmallPlus.TwistedBialgebra

/-!
# Families isomorphic to the twisted bialgebra `u⁺_O`

A linear equivalence of `⨁ n, K n` with `u⁺_O` under which every `E^(n)` comes from `K n` and
every element of `K n` goes to a multiple of `E^(n)` is an isomorphism of twisted bialgebras for
the products and coproducts it carries back (`SmallQuantumPlus.exists_isTwistedBialgebraIso`).
-/

noncomputable section

open scoped TensorProduct DirectSum

namespace SmallQuantumPlus

variable (p : ℕ) [Fact p.Prime] {K : ℕ → Type*} [∀ n, AddCommGroup (K n)]
  [∀ n, Module (SmallQuantumRing p) (K n)]
  (Φ : (⨁ n, K n) ≃ₗ[SmallQuantumRing p] SmallQuantumPlus p)

/-- The product in degrees `m` and `n` carried back along `Φ`. -/
def pullMul (m n : ℕ) : K m →ₗ[SmallQuantumRing p] K n →ₗ[SmallQuantumRing p] K (m + n) :=
  ((LinearMap.mul (SmallQuantumRing p) (SmallQuantumPlus p)).compl₁₂
      (Φ.toLinearMap ∘ₗ DirectSum.lof (SmallQuantumRing p) ℕ K m)
      (Φ.toLinearMap ∘ₗ DirectSum.lof (SmallQuantumRing p) ℕ K n)).compr₂
    (DirectSum.component (SmallQuantumRing p) ℕ K (m + n) ∘ₗ Φ.symm.toLinearMap)

/-- The coproduct in degrees `m` and `n` carried back along `Φ`. -/
def pullComul (m n : ℕ) :
    K (m + n) →ₗ[SmallQuantumRing p] K m ⊗[SmallQuantumRing p] K n :=
  TensorProduct.map (DirectSum.component (SmallQuantumRing p) ℕ K m ∘ₗ Φ.symm.toLinearMap)
      (DirectSum.component (SmallQuantumRing p) ℕ K n ∘ₗ Φ.symm.toLinearMap) ∘ₗ
    comul p ∘ₗ Φ.toLinearMap ∘ₗ DirectSum.lof (SmallQuantumRing p) ℕ K (m + n)

/-- Such an equivalence is an isomorphism of twisted bialgebras. -/
theorem exists_isTwistedBialgebraIso (cls : ∀ n, K n)
    (hcls : ∀ n, Φ (DirectSum.lof (SmallQuantumRing p) ℕ K n (cls n)) = dividedPower p n)
    (hspan : ∀ n (x : K n), ∃ r : SmallQuantumRing p, r • cls n = x) :
    ∃ _ : GradedAlgebra (piece p),
      IsTwistedBialgebraIso (SmallQuantumRing.q p ^ 2)
        ((AddMonoidHom.mul (R := ℕ)).compr₂ (Nat.castAddMonoidHom ℤ)) (piece p) (comul p)
        (cls 0) (pullMul p Φ) (pullComul p Φ) Φ := by
  obtain ⟨inst, h⟩ := exists_gradedAlgebra_isTwistedBialgebra p
  have hmem : ∀ n x, Φ (DirectSum.lof (SmallQuantumRing p) ℕ K n x) ∈ piece p n := fun n x => by
    obtain ⟨r, rfl⟩ := hspan n x
    rw [map_smul, map_smul, hcls]
    exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)
  have hpiece : ∀ n y, y ∈ piece p n →
      Φ (DirectSum.lof (SmallQuantumRing p) ℕ K n
        (DirectSum.component (SmallQuantumRing p) ℕ K n (Φ.symm y))) = y := fun n y hy => by
    obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.1 hy
    rw [← hcls n, ← map_smul, ← map_smul, Φ.symm_apply_apply, DirectSum.component.lof_self]
  exact ⟨inst, h, hmem, (hcls 0).trans (dividedPower_zero_eq_one p),
    fun m n x y => hpiece _ _ ((gradedMonoid_piece p).mul_mem (hmem m x) (hmem n y)),
    fun _ _ _ => rfl⟩

end SmallQuantumPlus

namespace PDG

open CategoryTheory

universe u

variable {k : Type u} [Field k] {p : ℕ} [Fact p.Prime] [CharP k p] (A : ℕ → Alg k p 2)
  (P : ∀ n, Mod (A n)) [∀ n, _root_.Module (SmallQuantumRing p) (GrothendieckGroup (A n))]
  (Φ : (⨁ n, GrothendieckGroup (A n)) ≃ₗ[SmallQuantumRing p] SmallQuantumPlus p)

/-- An equivalence sending the free generators `[P n]` to the divided powers is an isomorphism of
twisted bialgebras for the products and coproducts it carries back. -/
theorem exists_isTwistedBialgebraIso_of_categorification
    (hP : ∀ n, n < p → IsCompact.{u} (toDerived (P n)))
    (hfree : ∀ n (hn : n < p), Function.Bijective fun r : SmallQuantumRing p =>
      r • GrothendieckGroup.of (toDerived (P n)) (hP n hn))
    (hzero : ∀ n, p ≤ n → Subsingleton (GrothendieckGroup (A n)))
    (hΦ : ∀ n (hn : n < p),
      Φ (DirectSum.lof (SmallQuantumRing p) ℕ (fun r => GrothendieckGroup (A r)) n
          (GrothendieckGroup.of (toDerived (P n)) (hP n hn))) =
        SmallQuantumPlus.dividedPower p n) :
    ∃ _ : GradedAlgebra (SmallQuantumPlus.piece p),
      IsTwistedBialgebraIso (SmallQuantumRing.q p ^ 2)
        ((AddMonoidHom.mul (R := ℕ)).compr₂ (Nat.castAddMonoidHom ℤ)) (SmallQuantumPlus.piece p)
        (SmallQuantumPlus.comul p)
        (GrothendieckGroup.of (toDerived (P 0)) (hP 0 (Fact.out : p.Prime).pos))
        (SmallQuantumPlus.pullMul p Φ) (SmallQuantumPlus.pullComul p Φ) Φ := by
  let cls : ∀ n, GrothendieckGroup (A n) := fun n =>
    if hn : n < p then GrothendieckGroup.of (toDerived (P n)) (hP n hn) else 0
  suffices h : (∀ n, Φ (DirectSum.lof (SmallQuantumRing p) ℕ (fun r => GrothendieckGroup (A r)) n
      (cls n)) = SmallQuantumPlus.dividedPower p n) ∧ ∀ n (x : GrothendieckGroup (A n)),
        ∃ r : SmallQuantumRing p, r • cls n = x by
    obtain ⟨i, h'⟩ := SmallQuantumPlus.exists_isTwistedBialgebraIso p Φ cls h.1 h.2
    exact ⟨i, by simpa only [cls, dif_pos (Fact.out : p.Prime).pos] using h'⟩
  refine ⟨fun n => ?_, fun n x => ?_⟩
  · by_cases hn : n < p
    · simp only [cls, dif_pos hn, hΦ n hn]
    · simp only [cls, dif_neg hn, map_zero,
        SmallQuantumPlus.dividedPower_eq_zero_of_le p (not_lt.1 hn)]
  · by_cases hn : n < p
    · obtain ⟨r, hr⟩ := (hfree n hn).2 x
      exact ⟨r, by simpa only [cls, dif_pos hn] using hr⟩
    · have := hzero n (not_lt.1 hn)
      exact ⟨0, Subsingleton.elim _ _⟩

end PDG

end
