/-
Maps between two modules that commute with the endomorphisms of the target come from endomorphisms
of the source, checked at the prime ideals of height at most one.
-/
import Canon.Lemmas.StatementNotions.GenusOne.FreeLattices

/-!
# The double centraliser by codimension one

Lemmas only: let `Q` and `Z` be modules over a commutative algebra `H` over a Noetherian unique
factorisation domain `R`, and let `E` be an algebra of endomorphisms of `Q` that is free over `R`.
If at each prime ideal of `R` of height at most one `E` is the algebra of all endomorphisms, `Q` is
projective and `Z` is a generator over `H`, then the maps from `Hom_H(Q, Z)` to itself that commute
with the endomorphisms of `Z` are the elements of `E`.

## Main result

* `StatementNotions.GenusOne.exists_forall_eq_comp`
-/

namespace StatementNotions.GenusOne

section

variable {R H Q Z : Type*} [CommRing R] [CommRing H] [Algebra R H] [AddCommGroup Q] [Module R Q]
  [Module H Q] [IsScalarTower R H Q] [AddCommGroup Z] [Module R Z] [Module H Z]
  [IsScalarTower R H Z]

/-- A map between two modules over a commutative algebra `H` that commutes with the endomorphisms
of the target is, up to scalars, composition with an endomorphism of the source, where the source
is projective and the target is a generator up to scalars. -/
theorem exists_smul_eq_comp {f : (Q →ₗ[H] Z) →+ Q →ₗ[H] Z}
    (hf : ∀ (g : Module.End H Z) φ, f (g ∘ₗ φ) = g ∘ₗ f φ) {s t : R} {n k : ℕ} {q : Fin n → Q}
    {m : Fin n → Q →ₗ[H] H} (hm : ∀ x, ∑ i, m i x • q i = s • x) {z : Fin k → Z}
    {l : Fin k → Z →ₗ[H] H} (hl : ∑ i, l i (z i) = algebraMap R H t) :
    ∃ g : Module.End H Q, ∀ φ, (t * s) • f φ = φ ∘ₗ g := by
  have hs (r : R) (φ : Q →ₗ[H] Z) : f (r • φ) = r • f φ := by
    have h := hf (r • 1) φ
    rwa [LinearMap.smul_comp, LinearMap.smul_comp, Module.End.one_eq_id, LinearMap.id_comp,
      LinearMap.id_comp] at h
  have h1 (m : Q →ₗ[H] H) (y : Z) :
      t • f (m.smulRight y) = (∑ i, l i ∘ₗ f (m.smulRight (z i))).smulRight y := by
    have h2 : t • m.smulRight y = ∑ i, (l i).smulRight y ∘ₗ m.smulRight (z i) := by
      ext x
      simp only [LinearMap.smul_apply, LinearMap.smulRight_apply, LinearMap.sum_apply,
        LinearMap.comp_apply, map_smul]
      rw [← Finset.smul_sum, ← Finset.sum_smul, hl, algebraMap_smul, smul_comm]
    rw [← hs, h2, map_sum]
    ext x
    simp only [hf, LinearMap.smulRight_apply, LinearMap.sum_apply, LinearMap.comp_apply,
      Finset.sum_smul]
  refine ⟨∑ j, (∑ i, l i ∘ₗ f ((m j).smulRight (z i))).smulRight (q j), fun φ ↦ ?_⟩
  have h2 : s • φ = ∑ j, (m j).smulRight (φ (q j)) := by
    ext x
    simp only [LinearMap.smul_apply, LinearMap.sum_apply, LinearMap.smulRight_apply, ← map_smul,
      ← map_sum, hm]
    rw [LinearMap.map_smul_of_tower]
  rw [mul_smul, ← hs, h2, map_sum, Finset.smul_sum, Finset.sum_congr rfl fun j _ ↦ h1 (m j) _]
  ext x
  simp only [LinearMap.sum_apply, LinearMap.smulRight_apply, LinearMap.comp_apply, map_sum,
    map_smul]

end

/-- **The double centraliser by codimension one.** Let `E` act faithfully on `Q`, and let `E` and
`B` give all endomorphisms of `Q` and `Z`, `Q` be projective and `Z` a generator over `H`, in each
case after inverting an element outside each given prime ideal of height at most one. Then each
map from `Hom_H(Q, Z)` to itself that commutes with `B` is composition with an element of `E`. -/
theorem exists_forall_eq_comp {R H E B Q Z : Type*} [CommRing R] [IsDomain R] [IsNoetherianRing R]
    [UniqueFactorizationMonoid R] [CommRing H] [Algebra R H] [Ring E] [Algebra R E]
    [Module.Free R E] [Ring B] [Algebra R B] [AddCommGroup Q] [Module R Q] [Module H Q]
    [IsScalarTower R H Q] [AddCommGroup Z] [Module R Z] [Module H Z] [IsScalarTower R H Z]
    [Module.IsTorsionFree R Q] [Module.IsTorsionFree R Z]
    (ρ : E →ₐ[R] Module.End H Q) (hρ : Function.Injective ρ) (β : B →ₐ[R] Module.End H Z)
    (hβ : ∀ g : Module.End H Z, ∃ s : R, s ≠ 0 ∧ ∃ b, β b = s • g)
    (h : ∀ (ξ : Ideal R) [ξ.IsPrime], ξ.height ≤ 1 →
      (∀ g : Module.End H Q, ∃ s ∉ ξ, ∃ a, ρ a = s • g) ∧
      (∃ s ∉ ξ, ∃ (n : ℕ) (q : Fin n → Q) (l : Fin n → Q →ₗ[H] H), ∀ x, ∑ i, l i x • q i = s • x) ∧
      ∃ s ∉ ξ, ∃ (n : ℕ) (z : Fin n → Z) (l : Fin n → Z →ₗ[H] H),
        ∑ i, l i (z i) = algebraMap R H s)
    (f : (Q →ₗ[H] Z) →+ Q →ₗ[H] Z) (hf : ∀ b φ, f (β b ∘ₗ φ) = β b ∘ₗ f φ) :
    ∃ a, ∀ φ, f φ = φ ∘ₗ ρ a := by
  have : Module.IsTorsionFree R (Q →ₗ[H] Z) := inferInstance
  have hs (r : R) (φ : Q →ₗ[H] Z) : f (r • φ) = r • f φ := by
    have h := hf (algebraMap R B r) φ
    rwa [AlgHom.commutes, Algebra.algebraMap_eq_smul_one, LinearMap.smul_comp, LinearMap.smul_comp,
      Module.End.one_eq_id, LinearMap.id_comp, LinearMap.id_comp] at h
  have hg (g : Module.End H Z) (φ : Q →ₗ[H] Z) : f (g ∘ₗ φ) = g ∘ₗ f φ := by
    obtain ⟨s, hs0, b, hb⟩ := hβ g
    refine smul_right_injective _ hs0 ?_
    have h1 := hf b φ
    rwa [hb, LinearMap.smul_comp, LinearMap.smul_comp, hs] at h1
  -- near a prime ideal of height at most one
  have hloc (ξ : Ideal R) [ξ.IsPrime] (hξ : ξ.height ≤ 1) :
      ∃ s ∉ ξ, ∃ a, ∀ φ, s • f φ = φ ∘ₗ ρ a := by
    obtain ⟨h1, ⟨s, hs, n, q, m, hm⟩, t, ht, k, z, l, hl⟩ := h ξ hξ
    obtain ⟨g, hg⟩ := exists_smul_eq_comp hg hm hl
    obtain ⟨r, hr, a, ha⟩ := h1 g
    refine ⟨r * (t * s), ?_, a, fun φ ↦ ?_⟩
    · simp only [Ideal.IsPrime.mul_mem_iff_mem_or_mem, not_or]
      exact ⟨hr, ht, hs⟩
    · rw [mul_smul, hg, ha, LinearMap.comp_smul]
  -- an element of `E` that acts by zero on all maps is zero
  have hz (a : E) (ha : ∀ φ : Q →ₗ[H] Z, φ ∘ₗ ρ a = 0) : a = 0 := by
    obtain ⟨-, ⟨s, hs, n, q, m, hm⟩, t, ht, k, z, l, hl⟩ := h ⊥ (by simp)
    rw [Ideal.mem_bot] at hs ht
    refine hρ ?_
    rw [map_zero]
    ext x
    have h1 (j : Fin n) : t • m j (ρ a x) = 0 := by
      rw [Algebra.smul_def, ← hl, Finset.sum_mul]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      have := congr(l i ($(ha ((m j).smulRight (z i))) x))
      simpa [mul_comm] using this
    refine smul_right_injective _ (mul_ne_zero ht hs) ?_
    simp only [mul_smul, ← hm, Finset.smul_sum, LinearMap.zero_apply, smul_zero]
    exact Finset.sum_eq_zero fun j _ ↦ by rw [← smul_assoc, h1, zero_smul]
  let τ : E →ₗ[R] (Q →ₗ[H] Z) → Q →ₗ[H] Z :=
    { toFun := fun a φ ↦ φ ∘ₗ ρ a
      map_add' := fun a b ↦ funext fun φ ↦ by rw [map_add, LinearMap.comp_add, Pi.add_apply]
      map_smul' := fun r a ↦ funext fun φ ↦ by
        rw [map_smul, LinearMap.comp_smul, RingHom.id_apply, Pi.smul_apply] }
  have hτ : Function.Injective τ :=
    (injective_iff_map_eq_zero τ).2 fun a ha ↦ hz a fun φ ↦ congrFun ha φ
  obtain ⟨a, ha⟩ := mem_range_of_forall_height_le_one hτ (m := f) fun ξ _ hξ ↦ by
    obtain ⟨s, hs, a, ha⟩ := hloc ξ hξ
    exact ⟨s, hs, a, funext fun φ ↦ (ha φ).symm⟩
  exact ⟨a, fun φ ↦ (congrFun ha φ).symm⟩

end StatementNotions.GenusOne
