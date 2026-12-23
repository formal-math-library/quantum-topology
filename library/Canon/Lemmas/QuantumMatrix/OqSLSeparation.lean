import Canon.Lemmas.QuantumMatrix.FRTComodule
import Canon.Lemmas.QuantumMatrix.OqSLCoeff
import Canon.Lemmas.QuantumMatrix.WordSpanSum
import Canon.Lemmas.QuantumSchurWeyl.SpecialTorus

/-!
# Functionals that separate `O_q(SL_n)`

Let an algebra `U` act on the spaces of words of all lengths, onto the operators commuting with
the exchanges, with elements acting as the torus of `sl_n`. If `q` is not a root of unity, a map
from `O_q(SL_n)` to the functionals on `U` that sends the monomials to the matrix coefficients of
these actions is injective, and its image is the span of the matrix coefficients.

## Main results

* `QuantumGroup.OqSL.injective_of_wordActions`, `QuantumGroup.OqSL.range_eq_of_wordActions`.
-/

universe u

open HeckeAlgebraB.TensorRep (bas op posL posR hom_ext_bas)

namespace QuantumGroup

namespace OqSL

open OqM QuantumSchurWeyl

variable {k : Type u} [Field k] {q : kˣ} {n : ℕ}

/-- The operators commuting with the generators of the Hecke algebra commute with Jimbo's
exchanges. -/
theorem commute_exchange_of_commute_op {m : ℕ} {ψ : Module.End k ((Fin m → Fin n) →₀ k)}
    (hψ : ∀ i : Fin (m - 1),
      Commute (op ((q : k) ^ 2) (q : k) (fun _ : Fin n => (q : k) ^ 2) (posL i) (posR i)) ψ)
    (u v : Fin m) (huv : (v : ℕ) = u + 1) : Commute ψ (exchange (q : k) u v) := by
  have hu : posL (⟨u, by omega⟩ : Fin (m - 1)) = u := Fin.ext rfl
  have hv : posR (⟨u, by omega⟩ : Fin (m - 1)) = v := Fin.ext (by simp only [posR]; omega)
  have := (hψ ⟨u, by omega⟩).symm.smul_right ((q : k)⁻¹)
  rw [hu, hv] at this
  simpa [exchange, pow_two] using this

section Separation

variable {U : Type*} [Semiring U] [Algebra k U]

/-- A family of actions with the raising and lowering operators and the torus of `sl_n` among
their operators reaches every operator that commutes with the exchanges, and tells lengths of
different residues apart. -/
theorem exists_sigma_eq (hroot : ∀ j : ℕ, 0 < j → q ^ j ≠ 1) {s : ℕ}
    (σ : ∀ m, U →ₐ[k] Module.End k ((Fin m → Fin n) →₀ k))
    (hK : ∀ a b : Fin n, (b : ℕ) = a + 1 → ∃ x : U, ∀ m, σ m x =
      diagonal fun g : Fin m → Fin n => (q : k) ^ ((letterCount g a : ℤ) - letterCount g b))
    (hE : ∀ a b : Fin n, (b : ℕ) = a + 1 → ∀ m, ∃ x : U, σ m x = raise (q : k) a b)
    (hF : ∀ a b : Fin n, (b : ℕ) = a + 1 → ∀ m, ∃ x : U, σ m x = lower (q : k) a b)
    (r₀ : Fin n) {ψ : Module.End k ((Fin ((r₀ : ℕ) + n * s) → Fin n) →₀ k)}
    (hψ : ∀ i : Fin ((r₀ : ℕ) + n * s - 1),
      Commute (op ((q : k) ^ 2) (q : k) (fun _ : Fin n => (q : k) ^ 2) (posL i) (posR i)) ψ) :
    ∃ x : U, σ _ x = ψ ∧ ∀ r : Fin n, r ≠ r₀ → σ ((r : ℕ) + n * s) x = 0 := by
  classical
  have hq : (q : k) ≠ 0 := q.ne_zero
  have hroot' : ∀ j : ℕ, 0 < j → (q : k) ^ j ≠ 1 := fun j hj h =>
    hroot j hj (Units.ext (by simpa using h))
  obtain ⟨x, hx⟩ := (actionAlgebra_le hq hroot' (σ _).range
    (fun a b hab => let ⟨x, hx⟩ := hK a b hab; ⟨x, hx _⟩) (fun a b hab => hE a b hab _)
    (fun a b hab => hF a b hab _))
    (mem_actionAlgebra_of_commute hq hroot' (commute_exchange_of_commute_op hψ))
  let G := Σ r : Fin n, (Fin ((r : ℕ) + n * s) → Fin n)
  let D : (G → k) →ₐ[k] ∀ r : Fin n, Module.End k ((Fin ((r : ℕ) + n * s) → Fin n) →₀ k) :=
    AlgHom.pi fun r => diagonal.comp (AlgHom.pi fun g => Pi.evalAlgHom k (fun _ : G => k) ⟨r, g⟩)
  have hz : (fun x : G => if x.1 = r₀ then (1 : k) else 0) ∈
      ((AlgHom.pi fun r : Fin n => σ ((r : ℕ) + n * s)).range).comap D := by
    refine mem_of_separates _ _ ?_
    rintro ⟨r, f⟩ ⟨r', g⟩ hne
    by_contra hcon
    push Not at hcon
    refine hne ?_
    suffices r = r' by simp [this]
    have hd : ∀ a b : Fin n, (b : ℕ) = a + 1 →
        (letterCount f a : ℤ) - letterCount f b = letterCount g a - letterCount g b := by
      intro a b hab
      obtain ⟨y, hy⟩ := hK a b hab
      refine zpow_injective_of_root hq hroot' (hcon (fun x : G =>
        (q : k) ^ ((letterCount x.2 a : ℤ) - letterCount x.2 b)) ⟨y, funext fun r => hy _⟩)
    have h := letterCount_sub_const hd r₀
    have hr := r.isLt
    have hr' := r'.isLt
    have hdvd : (n : ℤ) ∣ (r : ℤ) - r' :=
      ⟨(letterCount f r₀ : ℤ) - letterCount g r₀, by push_cast at h; linarith⟩
    exact Fin.ext (by
      have := Int.eq_zero_of_abs_lt_dvd hdvd (abs_sub_lt_iff.2 ⟨by omega, by omega⟩)
      omega)
  obtain ⟨z, hz⟩ := hz
  have hz' : ∀ r : Fin n, σ ((r : ℕ) + n * s) z = if r = r₀ then 1 else 0 := by
    intro r
    have h := congrFun hz r
    refine hom_ext_bas fun f => ?_
    have h' := LinearMap.congr_fun h (bas f)
    change σ _ z (bas f) = diagonal (fun _ => if r = r₀ then (1 : k) else 0) (bas f) at h'
    rw [h', diagonal_bas]
    split_ifs <;> simp
  exact ⟨x * z, by rw [map_mul, hz', if_pos rfl, mul_one]; exact hx,
    fun r hr => by rw [map_mul, hz', if_neg hr, mul_zero]⟩

/-- A map to functionals that sends the monomials to matrix coefficients of actions reaching the
commutants of the exchanges is injective. -/
theorem injective_of_wordActions (hn : 0 < n) (hroot : ∀ j : ℕ, 0 < j → q ^ j ≠ 1)
    (σ : ∀ m, U →ₐ[k] Module.End k ((Fin m → Fin n) →₀ k))
    (hK : ∀ a b : Fin n, (b : ℕ) = a + 1 → ∃ x : U, ∀ m, σ m x =
      diagonal fun g : Fin m → Fin n => (q : k) ^ ((letterCount g a : ℤ) - letterCount g b))
    (hE : ∀ a b : Fin n, (b : ℕ) = a + 1 → ∀ m, ∃ x : U, σ m x = raise (q : k) a b)
    (hF : ∀ a b : Fin n, (b : ℕ) = a + 1 → ∀ m, ∃ x : U, σ m x = lower (q : k) a b)
    (φ : (OqSL k q n).1 →ₗ[k] (U →ₗ[k] k))
    (hφ : ∀ (m : ℕ) (I J : Fin m → Fin n) (x : U),
      φ (toOqSL (OqM.mono I J)) x = σ m x (bas J) I) :
    Function.Injective φ := by
  rw [injective_iff_map_eq_zero]
  intro a ha
  obtain ⟨s, b, hb, rfl⟩ := exists_eq_sum_wordSpan hn a
  have hc : ∀ r : Fin n, ∃ c : (Fin ((r : ℕ) + n * s) → Fin n) → (Fin ((r : ℕ) + n * s) → Fin n) →
      k, ∑ I, ∑ J, c I J • (OqM.mono I J : OqM k q n) = b r := by
    intro r
    have h := hb r
    rw [degree_eq_span_mono, Submodule.mem_span_range_iff_exists_fun] at h
    obtain ⟨c, hc⟩ := h
    exact ⟨fun I J => c (I, J), by rw [← hc, Fintype.sum_prod_type]⟩
  choose c hc using hc
  refine Finset.sum_eq_zero fun r _ => ?_
  suffices b r = 0 by rw [this, map_zero]
  rw [← hc r]
  refine FRT.sum_smul_mono_eq_zero_of_forall_commute q fun ψ hψ => ?_
  obtain ⟨x, hx, hx₀⟩ := exists_sigma_eq hroot σ hK hE hF r hψ
  have h : φ (∑ r', toOqSL (b r')) x = 0 := by rw [ha, LinearMap.zero_apply]
  rw [map_sum, LinearMap.sum_apply, Finset.sum_eq_single r ?_ (by simp)] at h
  · simpa [← hc r, map_sum, LinearMap.sum_apply, hφ, hx] using h
  · intro r' _ hr'
    simp [← hc r', map_sum, LinearMap.sum_apply, hφ, hx₀ r' hr']

/-- The image of such a map is the span of the matrix coefficients. -/
theorem range_eq_of_wordActions
    (σ : ∀ m, U →ₐ[k] Module.End k ((Fin m → Fin n) →₀ k))
    (φ : (OqSL k q n).1 →ₗ[k] (U →ₗ[k] k))
    (hφ : ∀ (m : ℕ) (I J : Fin m → Fin n) (x : U),
      φ (toOqSL (OqM.mono I J)) x = σ m x (bas J) I) :
    LinearMap.range φ = Submodule.span k {f : U →ₗ[k] k | ∃ (m : ℕ) (I J : Fin m → Fin n),
      ∀ x, f x = σ m x (bas J) I} := by
  refine le_antisymm ?_ (Submodule.span_le.2 ?_)
  · rw [LinearMap.range_eq_map, ← iSup_wordSpan, Submodule.map_iSup, iSup_le_iff]
    intro m
    rw [wordSpan_eq_span_mono, Submodule.map_span, Submodule.span_le]
    rintro _ ⟨_, ⟨p, rfl⟩, rfl⟩
    exact Submodule.subset_span ⟨m, p.1, p.2, fun x => hφ m p.1 p.2 x⟩
  · rintro f ⟨m, I, J, hf⟩
    exact ⟨toOqSL (OqM.mono I J), LinearMap.ext fun x => (hφ m I J x).trans (hf x).symm⟩

end Separation

end OqSL

end QuantumGroup
