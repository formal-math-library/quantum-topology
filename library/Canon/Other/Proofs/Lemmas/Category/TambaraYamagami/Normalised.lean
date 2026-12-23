import Canon.Other.Proofs.Category.TambaraYamagami.Category
import Canon.Other.Proofs.Lemmas.Category.TambaraYamagami.UnitSymbols

/-!
# Normalised 6j-symbols with Tambara–Yamagami fusion rules

Let 6j-symbols have the fusion rules of a Tambara–Yamagami category and be normalised by
`F (a, b, m) = 1`, `F (a, m, m) = 1` at the unit summand of `m ⊗ m`, and likewise for `(m, m, b)`.
The pentagon equation then makes them the symbols of a datum `(χ, τ)`.
-/

universe v u

namespace Canon.TambaraYamagamiDatum

open FusionSymbols

variable {k : Type v} [Field k] {A : Type u} [Group A] [Fintype A]
  {S : FusionSymbols k (Option A)} (hfus : S.fusion = fusion) (hunit : S.unit = some 1)
  (h₁ : ∀ a b, S.F (some a) (some b) none none (some (a * b)) none = 1)
  (h₂ : ∀ c, S.F (some c) none none (some c) none (some 1) = 1)
  (h₃ : ∀ b, S.F none none (some b) (some b) (some 1) none = 1)

include hfus h₁ in
/-- The symbol of three group elements is one. -/
theorem F_some_some_some (a b c : A) :
    S.F (some a) (some b) (some c) (some (a * b * c)) (some (a * b)) (some (b * c)) = 1 := by
  have h := S.pentagon (some a) (some b) (some c) none none (some (a * b))
    (some (a * b * c)) none none
  have h₁' := h₁ a (b * c)
  rw [← mul_assoc] at h₁'
  simpa [hfus, fusion, h₁, h₁'] using h.symm

include hfus h₁ h₂ in
/-- The symbol of `(a, m, m)` is one on every summand. -/
theorem F_some_none_none (a d : A) :
    S.F (some a) none none (some (a * d)) none (some d) = 1 := by
  have key : ∀ a b d, S.F (some (a * b)) none none (some (a * b * d)) none (some d) =
      S.F (some a) none none (some (a * b * d)) none (some (b * d)) *
        S.F (some b) none none (some (b * d)) none (some d) := by
    intro a b d
    have h := S.pentagon (some a) (some b) none none (some (a * b * d)) (some (a * b)) none
      (some d) (some (b * d))
    simpa [hfus, fusion, h₁, F_some_some_some hfus h₁] using h
  have h := key a d 1
  simpa [h₂] using h.symm

include hfus h₁ h₂ h₃ in
/-- The symbol of `(m, m, b)` is one on every summand. -/
theorem F_none_none_some (d b : A) :
    S.F none none (some b) (some (d * b)) (some d) none = 1 := by
  have h := S.pentagon (some d) none none (some b) (some (d * b)) none (some d) none (some b)
  rw [Finset.sum_eq_single_of_mem (some 1) (by simp [hfus, fusion])] at h
  · have hω := F_some_some_some hfus h₁ d 1 b
    simp only [mul_one, one_mul] at hω
    rw [F_some_none_none hfus h₁ h₂, h₃, hω, h₂, mul_one, mul_one, mul_one] at h
    exact h
  · intro q _ hq
    rw [S.F_eq_zero (some d) none none (some d) none q]
    · simp
    · rcases q with _ | e <;> simp_all [fusion]

include hfus h₁ h₂ h₃ in
/-- The symbol of `(m, a, b)` is one. -/
theorem F_none_some_some (a b : A) :
    S.F none (some a) (some b) none none (some (a * b)) = 1 := by
  have h := S.pentagon none none (some a) (some b) (some (a * b)) (some 1) (some a)
    (some (a * b)) none
  have hω := F_some_some_some hfus h₁ 1 a b
  have hq := F_none_none_some hfus h₁ h₂ h₃ a b
  simp only [one_mul] at hω
  simpa [hfus, fusion, hω, h₃, hq] using h.symm

include hfus h₁ in
/-- The symbol of `(a, m, c)` is multiplicative in `a`. -/
theorem F_some_none_some_mul_left (a b c : A) :
    S.F (some (a * b)) none (some c) none none none =
      S.F (some a) none (some c) none none none * S.F (some b) none (some c) none none none := by
  have h := S.pentagon (some a) (some b) none (some c) none (some (a * b)) none none none
  simpa [hfus, fusion, h₁] using h

include hfus h₁ h₂ h₃ in
/-- The symbol of `(a, m, c)` is multiplicative in `c`. -/
theorem F_some_none_some_mul_right (a b c : A) :
    S.F (some a) none (some (b * c)) none none none =
      S.F (some a) none (some b) none none none * S.F (some a) none (some c) none none none := by
  have h := S.pentagon (some a) none (some b) (some c) none none none (some (b * c)) none
  simpa [hfus, fusion, F_none_some_some hfus h₁ h₂ h₃] using h

include hfus in
/-- The symbol of `(a, m, b)` does not vanish. -/
theorem F_some_none_some_ne_zero (a b : A) : S.F (some a) none (some b) none none none ≠ 0 :=
  S.F_ne_zero_of_unique (by simp [hfus, fusion]) (by simp [hfus, fusion]) (by simp [hfus, fusion])
    fun q' h _ => by simpa [hfus, fusion] using h

include hfus in
/-- The symbol of `(m, a, m)` does not vanish on any summand. -/
theorem F_none_some_none_ne_zero (a c : A) : S.F none (some a) none (some c) none none ≠ 0 :=
  S.F_ne_zero_of_unique (by simp [hfus, fusion]) (by simp [hfus, fusion]) (by simp [hfus, fusion])
    fun q' h _ => by simpa [hfus, fusion] using h

include hfus h₂ in
/-- The symbol of `(m, a, m)` on the summand `c` is that of `(c, m, a)` times its value on the
unit summand. -/
theorem F_none_some_none_eq_mul (a c : A) :
    S.F none (some a) none (some c) none none =
      S.F (some c) none (some a) none none none * S.F none (some a) none (some 1) none none := by
  have h := S.pentagon (some c) none (some a) none (some c) none none none (some 1)
  simpa [hfus, fusion, h₂] using h

include hfus h₃ in
/-- The symbol of `(m, a, m)` on the summand `c` is its value on the unit summand times that of
`(a, m, c)`. -/
theorem F_none_some_none_eq_mul' (a c : A) :
    S.F none (some a) none (some c) none none =
      S.F none (some a) none (some 1) none none * S.F (some a) none (some c) none none none := by
  have h := S.pentagon none (some a) none (some c) (some c) none (some 1) none none
  simpa [hfus, fusion, h₃] using h

include hfus h₂ h₃ in
/-- The symbol of `(a, m, b)` is symmetric in `a` and `b`. -/
theorem F_some_none_some_comm (a b : A) :
    S.F (some a) none (some b) none none none = S.F (some b) none (some a) none none none := by
  refine mul_left_cancel₀ (F_none_some_none_ne_zero hfus a 1) ?_
  rw [← F_none_some_none_eq_mul' hfus h₃, F_none_some_none_eq_mul hfus h₂, mul_comm]

include hfus hunit h₁ h₂ h₃ in
/-- The matrix of `(m, m, m)` is a constant divided by the symbols of `(d, m, g)`. -/
theorem F_none_none_none (d g : A) :
    S.F none none none none (some d) (some g) * S.F (some d) none (some g) none none none =
      S.F none none none none (some 1) (some 1) := by
  have hd : ∀ d g, S.F none none none none (some d) (some 1) =
      S.F (some d) none (some g) none none none * S.F none none none none (some d) (some g) := by
    intro d g
    have h := S.pentagon none none none (some g) none (some d) none none (some g)
    rw [Finset.sum_eq_single_of_mem (some 1) (by simp [hfus, fusion])] at h
    · have h3 := F_none_some_some hfus h₁ h₂ h₃ 1 g
      simp only [one_mul] at h3
      rw [h3, h₃, mul_one, mul_one] at h
      exact h.symm
    · intro q _ hq
      rw [S.F_eq_zero none none (some g) (some g) q none]
      · simp
      · rcases q with _ | e <;> simp_all [fusion]
  have he : ∀ a, S.F none none none none (some 1) (some 1) =
      S.F none none none none (some a) (some 1) := by
    intro a
    have h := S.pentagon (some a) none none none none none (some a) (some 1) none
    rw [Finset.sum_eq_single_of_mem (some 1) (by simp [hfus, fusion])] at h
    · have hl : S.F (some a) none (some 1) none none none = 1 :=
        hunit ▸ S.F_unit_last (by simp [hfus, fusion])
      have h1 := h₁ a 1
      simp only [mul_one] at h1
      rw [hl, h₂, h1, mul_one, one_mul, one_mul] at h
      exact h.symm
    · intro q _ hq
      rw [S.F_eq_zero (some a) none none (some a) none q]
      · simp
      · rcases q with _ | e <;> simp_all [fusion]
  rw [mul_comm, ← hd d g, ← he d]

include hfus hunit h₁ h₂ h₃ in
/-- The constant of the matrix of `(m, m, m)` does not vanish. -/
theorem F_none_none_none_one_ne_zero : S.F none none none none (some 1) (some 1) ≠ 0 := by
  intro h0
  classical
  have hp : (some 1 : Option A) ∈ S.fusion none none := by simp [hfus, fusion]
  have hw : (none : Option A) ∈ S.fusion (some 1) none := by simp [hfus, fusion]
  have h := S.sum_F_mul_Finv hp hw hp hw
  rw [if_pos rfl, Finset.sum_eq_zero] at h
  · exact zero_ne_one h
  · intro q hq
    rcases q with _ | g
    · simp [hfus, fusion] at hq
    · have h' := F_none_none_none hfus hunit h₁ h₂ h₃ 1 g
      rw [h0, mul_eq_zero, or_iff_left (F_some_none_some_ne_zero hfus 1 g)] at h'
      rw [h', zero_mul]

include hfus hunit h₁ h₂ h₃ in
/-- The symbol of `(m, a, m)` on the summand `c` equals that of `(a, m, c)`. -/
theorem F_none_some_none (a c : A) :
    S.F none (some a) none (some c) none none = S.F (some a) none (some c) none none none := by
  suffices h : S.F none (some a) none (some 1) none none = 1 by
    rw [F_none_some_none_eq_mul' hfus h₃, h, one_mul]
  have h := S.pentagon none (some a) none none none none (some 1) (some 1) (some a)
  have hM := F_none_none_none hfus hunit h₁ h₂ h₃ 1 a
  have hl : S.F (some 1) none (some a) none none none = 1 := by
    rw [← hunit]
    exact S.F_unit_first (by simp [hfus, fusion])
  rw [hl, mul_one] at hM
  have h3 := F_none_some_some hfus h₁ h₂ h₃ a 1
  simp only [mul_one] at h3
  rw [h3, mul_one, hfus] at h
  simp only [fusion, Finset.sum_singleton, h₂, mul_one, hM] at h
  exact mul_right_cancel₀ (F_none_none_none_one_ne_zero hfus hunit h₁ h₂ h₃)
    (h.symm.trans (one_mul _).symm)

include hfus hunit h₁ h₂ h₃ in
/-- The square of the constant times the sum over `g` of the symbols of `(g, m, c)` is one for `c
= 1` and zero otherwise. -/
theorem tau_sq_sum (c : A) [Decidable (c = 1)] :
    S.F none none none none (some 1) (some 1) ^ 2 *
      ∑ g, S.F (some g) none (some c) none none none = if c = 1 then 1 else 0 := by
  have h := S.pentagon none none none none (some c) (some 1) none (some 1) none
  rw [hfus] at h
  simp only [fusion, Finset.sum_map, Function.Embedding.some_apply] at h
  have hL : S.F (some 1) none none (some c) none (some 1) *
      S.F none none (some 1) (some c) (some 1) none = if c = 1 then 1 else 0 := by
    split_ifs with hc
    · rw [hc, h₂, h₃, mul_one]
    · rw [S.F_eq_zero (some 1) none none (some c) none (some 1)]
      · simp
      · simp [hfus, fusion, hc]
  rw [hL] at h
  rw [h, Finset.mul_sum]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [F_none_some_none hfus hunit h₁ h₂ h₃]
  have hl : S.F (some g) none (some 1) none none none = 1 :=
    hunit ▸ S.F_unit_last (by simp [hfus, fusion])
  have hl' : S.F (some 1) none (some g) none none none = 1 := by
    rw [← hunit]
    exact S.F_unit_first (by simp [hfus, fusion])
  have e₁ := F_none_none_none hfus hunit h₁ h₂ h₃ 1 g
  have e₂ := F_none_none_none hfus hunit h₁ h₂ h₃ g 1
  rw [hl', mul_one] at e₁
  rw [hl, mul_one] at e₂
  rw [e₁, e₂]
  ring

include hfus hunit h₁ h₂ h₃ in
/-- Normalised symbols with these fusion rules are those of a datum. -/
theorem exists_symbols_eq :
    ∃ D : TambaraYamagamiDatum k A, ∀ x y z w p q, S.F x y z w p q = D.symbols x y z w p q := by
  classical
  have hne := F_some_none_some_ne_zero hfus
  let χ : A →* A →* kˣ := MonoidHom.mk'
    (fun a => MonoidHom.mk' (fun b => Units.mk0 _ (hne a b)) fun b c => Units.ext <| by
      simpa using F_some_none_some_mul_right hfus h₁ h₂ h₃ a b c)
    fun a b => MonoidHom.ext fun c => Units.ext <| by
      simpa using F_some_none_some_mul_left hfus h₁ a b c
  have hχ : ∀ a b, (χ a b : k) = S.F (some a) none (some b) none none none := fun _ _ => rfl
  let D : TambaraYamagamiDatum k A :=
    { chi := χ
      chi_symm := fun a b => Units.ext (F_some_none_some_comm hfus h₂ h₃ a b)
      chi_nondegenerate := by
        refine (injective_iff_map_eq_one χ).2 fun a ha => by_contra fun hne1 => ?_
        have h := tau_sq_sum hfus hunit h₁ h₂ h₃ a
        have h' := tau_sq_sum hfus hunit h₁ h₂ h₃ 1
        have hs : ∀ g c, c = a ∨ c = 1 → S.F (some g) none (some c) none none none = 1 := by
          intro g c hc
          rw [← hχ]
          rcases hc with rfl | rfl
          · rw [show χ g c = χ c g from Units.ext (F_some_none_some_comm hfus h₂ h₃ g c), ha]
            simp
          · simp
        rw [if_neg hne1] at h
        rw [if_pos rfl] at h'
        simp only [hs _ _ (Or.inl rfl)] at h
        simp only [hs _ _ (Or.inr rfl), h] at h'
        exact zero_ne_one h'
      tau := S.F none none none none (some 1) (some 1)
      tau_sq := by
        have h := tau_sq_sum hfus hunit h₁ h₂ h₃ 1
        have hs : ∀ g, S.F (some g) none (some 1) none none none = 1 := fun g => by
          rw [← hχ]
          simp
        simpa [hs] using h }
  refine ⟨D, fun x y z w p q => ?_⟩
  by_cases hall : p ∈ S.fusion x y ∧ w ∈ S.fusion p z ∧ q ∈ S.fusion y z ∧ w ∈ S.fusion x q
  swap
  · rw [S.F_eq_zero _ _ _ _ _ _ hall, D.symbols_eq_zero _ _ _ _ _ _ (by rwa [hfus] at hall)]
  rw [hfus] at hall
  rcases x with _ | x <;> rcases y with _ | y <;> rcases z with _ | z <;>
    rcases w with _ | w <;> rcases p with _ | p <;> rcases q with _ | q <;>
    simp [fusion, symbols] at hall ⊢
  all_goals first
    | exact F_none_some_none hfus hunit h₁ h₂ h₃ _ _
    | exact (eq_mul_inv_iff_mul_eq₀ (hne _ _)).2 (F_none_none_none hfus hunit h₁ h₂ h₃ _ _)
    | (subst_vars; rw [if_pos rfl]; exact F_none_some_some hfus h₁ h₂ h₃ _ _)
    | (obtain ⟨rfl, rfl, rfl, -⟩ := hall
       rw [if_pos ⟨rfl, rfl, rfl⟩]
       exact F_some_some_some hfus h₁ _ _ _)
    | (obtain ⟨rfl, rfl⟩ := hall; simpa using h₁ _ _)
    | (subst_vars; simp [F_some_none_none hfus h₁ h₂, F_none_none_some hfus h₁ h₂ h₃, hχ, D])

end Canon.TambaraYamagamiDatum
