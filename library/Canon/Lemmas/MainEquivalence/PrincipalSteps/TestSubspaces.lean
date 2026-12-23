import Canon.Lemmas.MainEquivalence.PrincipalSteps.Complements
import Canon.Lemmas.SatakeTheory.CoarseFunctor.CompactGeneration.Bundles.UnitFrame
import Canon.MainEquivalence.Jets

/-!
# Finitely many subspaces that test sections near a point

Subspaces of tuples of functions near a point that contain no multiples of a high power of the
coordinate, and all functions modulo a low power, have complements in a finite set, whose size does
not depend on a shift of the powers by weights.

## Main results

* `MainEquivalence.exists_tests`
-/

noncomputable section

universe u

open Submodule
open ClassicalLanglands.Picard (TwoChartCurve)
open SatakeTheory.CoarseFunctor (finite_quotient_span_s_pow)

namespace MainEquivalence

section Linear

variable {K V E W : Type*} [Field K] [AddCommGroup V] [Module K V] [AddCommGroup E] [Module K E]
  [AddCommGroup W] [Module K W] (τ : V →ₗ[K] E) (p : V →ₗ[K] W)

/-- The rank of a map is not less than that of a map with larger kernel. -/
theorem finrank_range_le_of_ker_le {τ : V →ₗ[K] E} {p : V →ₗ[K] W} [FiniteDimensional K W]
    (h : p.ker ≤ τ.ker) : Module.finrank K τ.range ≤ Module.finrank K p.range := by
  have := Module.Finite.equiv p.quotKerEquivRange.symm
  rw [← τ.quotKerEquivRange.finrank_eq, ← p.quotKerEquivRange.finrank_eq]
  exact LinearMap.finrank_le_finrank_of_surjective (factor_surjective h)

variable {Γ : Submodule K E} {Λ G : Submodule K W}

/-- Complements along a correspondence of vector spaces. -/
theorem isCompl_map_comap (h₁ : Γ ⊔ τ.range = ⊤) (h₂ : Disjoint Γ (p.ker.map τ))
    (h : IsCompl ((Γ.comap τ).map p) Λ) : IsCompl Γ ((Λ.comap p).map τ) := by
  refine ⟨disjoint_def.2 ?_, codisjoint_iff.2 (eq_top_iff.2 fun v _ => ?_)⟩
  · rintro _ hΓ ⟨x, hx, rfl⟩
    exact disjoint_def.1 h₂ _ hΓ ⟨x, disjoint_def.1 h.1 _ ⟨x, hΓ, rfl⟩ hx, rfl⟩
  · obtain ⟨γ, hγ, _, ⟨x, rfl⟩, rfl⟩ := mem_sup.1 (h₁.ge (mem_top (x := v)))
    obtain ⟨_, ⟨y, hy, rfl⟩, l, hl, hxy⟩ := mem_sup.1 (h.2.eq_top.ge (mem_top (x := p x)))
    refine mem_sup.2 ⟨γ + τ y, add_mem hγ hy, τ (x - y), ⟨x - y, ?_, rfl⟩, ?_⟩
    · change p (x - y) ∈ Λ
      rwa [map_sub, ← hxy, add_sub_cancel_left]
    · rw [map_sub]
      abel

/-- The complements along a correspondence are not larger modulo a subspace. -/
theorem finrank_map_mkQ_le [FiniteDimensional K W] (hp : Function.Surjective p) :
    Module.finrank K (((Λ.comap p).map τ).map ((G.comap p).map τ).mkQ) ≤
      Module.finrank K (Λ.map G.mkQ) := by
  have h := finrank_range_le_of_ker_le (τ := (((G.comap p).map τ).mkQ ∘ₗ τ).domRestrict (Λ.comap p))
    (p := (G.mkQ ∘ₗ p).domRestrict (Λ.comap p)) fun x hx => ?_
  · rwa [LinearMap.range_domRestrict, LinearMap.range_domRestrict, map_comp, map_comp,
      map_comap_eq_of_surjective hp] at h
  · exact (Quotient.mk_eq_zero _).2 ⟨x, (Quotient.mk_eq_zero G).1 hx, rfl⟩

/-- The quotients by subspaces in correspondence. -/
theorem finrank_quotient_map_comap_le [FiniteDimensional K E] (hp : Function.Surjective p) :
    Module.finrank K (W ⧸ ((Γ.comap τ).map p ⊔ G)) ≤
      Module.finrank K (E ⧸ (Γ ⊔ (G.comap p).map τ)) := by
  have h := finrank_range_le_of_ker_le (τ := ((Γ.comap τ).map p ⊔ G).mkQ ∘ₗ p)
    (p := (Γ ⊔ (G.comap p).map τ).mkQ ∘ₗ τ) fun x hx => ?_
  · rw [LinearMap.range_comp, LinearMap.range_eq_top.2 hp, Submodule.map_top, range_mkQ,
      finrank_top] at h
    exact h.trans (finrank_le _)
  · obtain ⟨γ, hγ, _, ⟨y, hy, rfl⟩, h⟩ := mem_sup.1 ((Quotient.mk_eq_zero _).1 hx)
    refine (Quotient.mk_eq_zero _).2 (mem_sup.2 ⟨p (x - y), ⟨x - y, ?_, rfl⟩, p y, hy, ?_⟩)
    · change τ (x - y) ∈ Γ
      rwa [map_sub, ← h, add_sub_cancel_right]
    · rw [map_sub, sub_add_cancel]

end Linear

variable {k : Type u} [Field k] (C : TwoChartCurve k) {n : ℕ}

/-- The classes near the zeros of the coordinate `s` of multiples of powers of `s`. -/
def multiplesMap (e : ℕ) (d : Fin n → ℕ) : (Fin n → C.A₁) →ₗ[k] Fin n → C.Jets e :=
  LinearMap.pi fun i => (Ideal.Quotient.mkₐ k _).toLinearMap ∘ₗ
    LinearMap.mulLeft k (C.s ^ d i) ∘ₗ LinearMap.proj i

/-- The classes of functions near the zeros of the coordinate. -/
theorem multiplesMap_zero_apply (e : ℕ) (x : Fin n → C.A₁) (i : Fin n) :
    multiplesMap C e 0 x i = Ideal.Quotient.mk _ (x i) :=
  congrArg (Ideal.Quotient.mk _) ((congrArg (· * x i) (pow_zero C.s)).trans (one_mul _))

/-- Multiples of powers of the coordinate in two neighbourhoods of its zeros. -/
theorem map_comap_multiples {e l c : ℕ} (hc : c ≤ l) (d : Fin n → ℕ) :
    ((C.multiples l fun _ => c).comap (multiplesMap C l 0)).map (multiplesMap C e d) =
      C.multiples e fun i => d i + c := by
  ext v
  constructor
  · rintro ⟨x, hx, rfl⟩ i
    obtain ⟨y, hy⟩ := hx i
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective y
    rw [multiplesMap_zero_apply, ← map_mul, Ideal.Quotient.eq, Ideal.mem_span_singleton] at hy
    have h := (dvd_sub_left (dvd_mul_right _ _)).1 ((pow_dvd_pow _ hc).trans hy)
    rw [pow_add]
    exact map_dvd (Ideal.Quotient.mk _) (mul_dvd_mul_left _ h)
  · intro hv
    choose y hy using hv
    choose x hx using fun i => Ideal.Quotient.mk_surjective (y i)
    refine ⟨fun i => C.s ^ c * x i, fun i => ⟨Ideal.Quotient.mk _ (x i), ?_⟩, funext fun i => ?_⟩
    · rw [multiplesMap_zero_apply, map_mul]
    · rw [hy, ← hx, ← map_mul, pow_add, mul_assoc]
      rfl

/-- **Finitely many subspaces test the sections near a point.** -/
theorem exists_tests (n : ℕ) {A B m₀ : ℤ} (hA : m₀ ≤ A) (hB : -B ≤ m₀) (b : ℕ) :
    ∃ N : ℕ, ∀ (a : Fin n → ℤ) (m : ℤ) (e : ℕ), (∀ i, A + a i ≤ m) →
      ∃ 𝓛 : Fin N → Submodule k (Fin n → C.Jets e),
        (∀ i, Module.finrank k
          ((𝓛 i).map (C.multiples e fun i ↦ (m - a i - m₀).toNat).mkQ) ≤ b) ∧
        ∀ Γ : Submodule k (Fin n → C.Jets e),
          Γ ⊔ C.multiples e (fun i ↦ (m - a i - A).toNat) = ⊤ →
          Disjoint Γ (C.multiples e fun i ↦ (m - a i + B).toNat) →
          Module.finrank k (_ ⧸ Γ ⊔ C.multiples e fun i ↦ (m - a i - m₀).toNat) ≤ b →
          ∃ i, IsCompl Γ (𝓛 i) := by
  classical
  have (e : ℕ) := finite_quotient_span_s_pow C e
  obtain ⟨𝓛, h𝓛⟩ := exists_finite_complements
    (C.multiples (n := n) (A + B).toNat fun _ => (A - m₀).toNat)
  refine ⟨𝓛.card, fun a m e ha => ?_⟩
  let p : (Fin n → C.A₁) →ₗ[k] Fin n → C.Jets (A + B).toNat := multiplesMap C _ 0
  let τ : (Fin n → C.A₁) →ₗ[k] Fin n → C.Jets e := multiplesMap C e fun i => (m - a i - A).toNat
  have hp : Function.Surjective p := fun v => by
    choose x hx using fun i => Ideal.Quotient.mk_surjective (v i)
    exact ⟨x, funext fun i => (multiplesMap_zero_apply C _ x i).trans (hx i)⟩
  have key {c : ℕ} {d : ℤ} (hc : c ≤ (A + B).toNat) (hd : d = A - c) :
      ((C.multiples _ fun _ => c).comap p).map τ = C.multiples e fun i ↦ (m - a i - d).toNat := by
    refine (map_comap_multiples C hc _).trans (congrArg _ (funext fun i => ?_))
    have := ha i
    omega
  have h₀ : τ.range = C.multiples e fun i ↦ (m - a i - A).toNat := by
    rw [← key (Nat.zero_le _) (sub_zero A).symm, LinearMap.range_eq_map]
    exact congrArg (map τ) (top_le_iff.1 fun x _ i => by
      rw [pow_zero, map_one]
      exact one_dvd _).symm
  have h₁ : ((C.multiples _ fun _ => (A - m₀).toNat).comap p).map τ =
      C.multiples e fun i ↦ (m - a i - m₀).toNat := key (by omega) (by omega)
  have h₂ : p.ker.map τ = C.multiples e fun i ↦ (m - a i + B).toNat := by
    have h := key (d := -B) le_rfl (by omega)
    simp only [sub_neg_eq_add] at h
    rw [← h]
    refine congrArg (map τ) (le_antisymm (fun x hx i => ?_) fun x hx => funext fun i => ?_)
    · rw [LinearMap.mem_ker.1 hx]
      exact dvd_zero _
    · refine zero_dvd_iff.1 ((zero_dvd_iff.2 ?_).trans (hx i))
      exact Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton_self _)
  rw [← h₀, ← h₁, ← h₂]
  have h (Λ : Submodule k (Fin n → C.Jets (A + B).toNat)) : ∃ L : Submodule k (Fin n → C.Jets e),
      Module.finrank k (L.map (((C.multiples _ fun _ => (A - m₀).toNat).comap p).map τ).mkQ) ≤ b ∧
        (Module.finrank k (((Λ.comap p).map τ).map
          (((C.multiples _ fun _ => (A - m₀).toNat).comap p).map τ).mkQ) ≤ b →
            L = (Λ.comap p).map τ) := by
    by_cases h : Module.finrank k (((Λ.comap p).map τ).map
      (((C.multiples _ fun _ => (A - m₀).toNat).comap p).map τ).mkQ) ≤ b
    · exact ⟨_, h, fun _ => rfl⟩
    · exact ⟨⊥, by rw [Submodule.map_bot, finrank_bot]; exact b.zero_le, fun h' => (h h').elim⟩
  choose L hL hL' using h
  refine ⟨fun i => L (𝓛.equivFin.symm i), fun i => hL _, fun Γ h₃ h₄ h₅ => ?_⟩
  obtain ⟨Λ, hΛ, h, h'⟩ := h𝓛 ((Γ.comap τ).map p)
  refine ⟨𝓛.equivFin ⟨Λ, hΛ⟩, ?_⟩
  beta_reduce
  rw [Equiv.symm_apply_apply, hL' _ ((finrank_map_mkQ_le τ p hp).trans (h'.trans_le
    ((finrank_quotient_map_comap_le τ p hp).trans h₅)))]
  exact isCompl_map_comap τ p h₃ h₄ h

end MainEquivalence
