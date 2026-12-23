import Mathlib.LinearAlgebra.SymmetricAlgebra.Basic
import Mathlib.RingTheory.LocalRing.MaximalIdeal.Basic

/-!
# Maps of a symmetric algebra to the fractions of a valuation ring

Let `M` be a finitely generated module and `φ` a map of its symmetric algebra to the field of
fractions of a valuation ring `D` with maximal ideal `(t)`, with values in `D` on the scalars.
Either the values of `φ` on `M` are divisible by `t`, or a multiple of them by an element of `D`
gives a map to `D` with the value `1` on an element of `M`.

## Main results

* `SymmetricAlgebra.exists_lift_dvd_or_exists_lift_eq_one`
-/

namespace SymmetricAlgebra

variable {C M D K : Type*} [CommRing C] [AddCommGroup M] [Module C M] [CommRing D] [CommRing K]
  {θ : C →+* D} {m : D →+* K} {φ : SymmetricAlgebra C M →+* K}

/-- The value of a multiple of a generator. -/
theorem map_ι_smul (hφ : φ.comp (algebraMap C _) = m.comp θ) (a : C) (ξ : M) :
    φ (ι C M (a • ξ)) = m (θ a) * φ (ι C M ξ) := by
  rw [map_smul, Algebra.smul_def, map_mul]
  exact congrArg (· * _) (RingHom.congr_fun hφ a)

/-- **A map of a symmetric algebra whose multiple has values in a subring on the generators lifts
to the subring.** -/
theorem exists_lift_of_mul (hφ : φ.comp (algebraMap C _) = m.comp θ) (hm : Function.Injective m)
    (e : K) (h : ∀ ξ, ∃ d, m d = e * φ (ι C M ξ)) :
    ∃ φ' : SymmetricAlgebra C M →+* D, φ'.comp (algebraMap C _) = θ ∧
      ∀ ξ, m (φ' (ι C M ξ)) = e * φ (ι C M ξ) := by
  let _ : Algebra C D := θ.toAlgebra
  choose f hf using h
  let l : M →ₗ[C] D :=
    { toFun := f
      map_add' := fun x y => hm (by rw [map_add, hf, hf, hf, map_add, map_add, mul_add])
      map_smul' := fun a x => hm (by
        rw [hf, map_ι_smul hφ, RingHom.id_apply, Algebra.smul_def, map_mul, hf, mul_left_comm]
        rfl) }
  refine ⟨(SymmetricAlgebra.lift l).toRingHom, RingHom.ext (SymmetricAlgebra.lift l).commutes,
    fun ξ => ?_⟩
  rw [← hf]
  exact congrArg m (SymmetricAlgebra.lift_ι_apply l ξ)

/-- **Over a valuation ring one generator divides the values of all.** -/
theorem exists_forall_eq_mul [Module.Finite C M] (hφ : φ.comp (algebraMap C _) = m.comp θ)
    (hval : ∀ a b : K, (∃ d, a = m d * b) ∨ ∃ d, b = m d * a) :
    ∃ ξ₀, ∀ ξ, ∃ d, φ (ι C M ξ) = m d * φ (ι C M ξ₀) := by
  suffices h : ∀ N : Submodule C M, N.FG → ∃ ξ₀, ∀ ξ ∈ N, ∃ d, φ (ι C M ξ) = m d * φ (ι C M ξ₀) by
    obtain ⟨ξ₀, h⟩ := h ⊤ Module.Finite.fg_top
    exact ⟨ξ₀, fun ξ => h ξ trivial⟩
  intro N hN
  induction N, hN using Submodule.fg_induction with
  | singleton x =>
    refine ⟨x, fun ξ hξ => ?_⟩
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hξ
    exact ⟨_, map_ι_smul hφ a x⟩
  | sup N₁ N₂ _ _ h₁ h₂ =>
    obtain ⟨x, hx⟩ := h₁
    obtain ⟨y, hy⟩ := h₂
    rcases hval (φ (ι C M x)) (φ (ι C M y)) with ⟨d, hd⟩ | ⟨d, hd⟩
    · refine ⟨y, fun ξ hξ => ?_⟩
      obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hξ
      obtain ⟨p, hp⟩ := hx a ha
      obtain ⟨q, hq⟩ := hy b hb
      exact ⟨p * d + q, by rw [map_add, map_add, hp, hq, hd, map_add, map_mul]; ring⟩
    · refine ⟨x, fun ξ hξ => ?_⟩
      obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hξ
      obtain ⟨p, hp⟩ := hx a ha
      obtain ⟨q, hq⟩ := hy b hb
      exact ⟨p + q * d, by rw [map_add, map_add, hp, hq, hd, map_add, map_mul]; ring⟩

/-- **A map of a symmetric algebra over a valuation ring** to the field of fractions has values on
the generators divisible by `t`, or a multiple of it has values in the ring, one of them `1`. -/
theorem exists_lift_dvd_or_exists_lift_eq_one [Module.Finite C M] [IsLocalRing D] {t : D}
    (ht : IsLocalRing.maximalIdeal D = Ideal.span {t}) (hm : Function.Injective m)
    (hφ : φ.comp (algebraMap C _) = m.comp θ)
    (hval : ∀ a b : K, (∃ d, a = m d * b) ∨ ∃ d, b = m d * a) :
    (∃ φ' : SymmetricAlgebra C M →+* D, φ'.comp (algebraMap C _) = θ ∧ m.comp φ' = φ ∧
      ∀ ξ, t ∣ φ' (ι C M ξ)) ∨
    ∃ (φ' : SymmetricAlgebra C M →+* D) (d : D), φ'.comp (algebraMap C _) = θ ∧
      (∀ ξ, m (φ' (ι C M ξ)) = m d * φ (ι C M ξ)) ∧ ∃ ξ, φ' (ι C M ξ) = 1 := by
  obtain ⟨ξ₀, h₀⟩ := exists_forall_eq_mul hφ hval
  have key : (∃ d, φ (ι C M ξ₀) = m (t * d)) ∨ ∃ d, 1 = m d * φ (ι C M ξ₀) := by
    rcases hval (φ (ι C M ξ₀)) 1 with ⟨d, hd⟩ | h
    · rw [mul_one] at hd
      by_cases hu : IsUnit d
      · obtain ⟨e, he⟩ := hu.exists_left_inv
        exact .inr ⟨e, by rw [hd, ← map_mul, he, map_one]⟩
      · obtain ⟨e, rfl⟩ := Ideal.mem_span_singleton.1
          (ht.le ((IsLocalRing.mem_maximalIdeal d).2 hu))
        exact .inl ⟨e, hd⟩
    · exact .inr h
  rcases key with ⟨e, he⟩ | ⟨e, he⟩
  · obtain ⟨φ', h₁, h₂⟩ := exists_lift_of_mul hφ hm 1 fun ξ => by
      obtain ⟨d, hd⟩ := h₀ ξ
      exact ⟨t * (d * e), by rw [hd, he, map_mul, map_mul, map_mul]; ring⟩
    refine .inl ⟨φ', h₁, ?_, fun ξ => ?_⟩
    · let _ : Algebra C K := (m.comp θ).toAlgebra
      let F : SymmetricAlgebra C M →ₐ[C] K :=
        { m.comp φ' with commutes' := fun r => congrArg m (RingHom.congr_fun h₁ r) }
      let G : SymmetricAlgebra C M →ₐ[C] K := { φ with commutes' := RingHom.congr_fun hφ }
      have h : F = G := SymmetricAlgebra.algHom_ext
        (LinearMap.ext fun ξ => (h₂ ξ).trans (one_mul _))
      exact RingHom.ext (AlgHom.congr_fun h)
    · obtain ⟨d, hd⟩ := h₀ ξ
      exact ⟨d * e, hm (by rw [h₂, hd, he, map_mul, map_mul, map_mul]; ring)⟩
  · obtain ⟨φ', h₁, h₂⟩ := exists_lift_of_mul hφ hm (m e) fun ξ => by
      obtain ⟨d, hd⟩ := h₀ ξ
      exact ⟨d, by rw [hd, mul_left_comm, ← he, mul_one]⟩
    exact .inr ⟨φ', e, h₁, h₂, ξ₀, hm (by rw [h₂, ← he, map_one])⟩

end SymmetricAlgebra
