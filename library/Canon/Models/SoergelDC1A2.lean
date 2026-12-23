import Canon.RepresentationTheory.Coxeter.Realization

namespace SoergelDC1A2

open Module

section SimplyLaced

variable {k h : Type*} [CommRing k] [AddCommGroup h] [Module k h]

/-- A reflection with `f x = 2` is an involution. -/
theorem preReflection_mul_self_aux {x : h} {f : Dual k h} (hf : f x = 2) :
    preReflection x f * preReflection x f = 1 :=
  LinearMap.ext fun v ↦ involutive_preReflection hf v

/-- Orthogonal reflections commute: `(s t)² = 1`. -/
theorem preReflection_mul_pow_two {x y : h} {f g : Dual k h} (hf : f x = 2)
    (hg : g y = 2) (hfy : f y = 0) (hgx : g x = 0) :
    (preReflection x f * preReflection y g) ^ 2 = 1 := by
  ext v
  simp only [pow_two, Module.End.mul_apply, preReflection_apply, map_sub, map_smul,
    hf, hg, hfy, hgx, Module.End.one_apply]
  module

/-- Reflections with pairings `-1, -1` satisfy `(s t)³ = 1`. -/
theorem preReflection_mul_pow_three {x y : h} {f g : Dual k h} (hf : f x = 2)
    (hg : g y = 2) (hfy : f y = -1) (hgx : g x = -1) :
    (preReflection x f * preReflection y g) ^ 3 = 1 := by
  ext v
  simp only [pow_succ, pow_zero, one_mul, Module.End.mul_apply, preReflection_apply, map_sub,
    map_smul, hf, hg, hfy, hgx, Module.End.one_apply]
  module

/-- Off the diagonal the type `A_n` Coxeter matrix takes the values `3` and `2`. -/
theorem A_of_ne {n : ℕ} {i j : Fin n} (hij : i ≠ j) :
    CoxeterMatrix.A n i j = 3 ∨ CoxeterMatrix.A n i j = 2 := by
  change (if i = j then 1 else _) = 3 ∨ (if i = j then 1 else _) = 2
  rw [if_neg hij]
  split_ifs <;> simp

/-- The pairing `⟨e_i - e_{i+1}, x_j - x_{j+1}⟩` is the `A_n` Cartan entry. -/
theorem typeA_pairing {n : ℕ} (i j : Fin n) :
    (LinearMap.proj (R := k) (φ := fun _ ↦ k) j.castSucc -
        LinearMap.proj (R := k) (φ := fun _ ↦ k) j.succ)
      (Pi.single i.castSucc 1 - Pi.single i.succ 1) =
      if i = j then 2 else if CoxeterMatrix.A n i j = 3 then -1 else 0 := by
  change _ = if i = j then 2 else
    if (if i = j then 1 else if (j : ℕ) + 1 = i ∨ (i : ℕ) + 1 = j then 3 else 2) = 3 then -1
      else 0
  simp only [LinearMap.sub_apply, LinearMap.coe_proj, Function.eval, Pi.sub_apply,
    Pi.single_apply, Fin.ext_iff, Fin.val_castSucc, Fin.val_succ]
  split_ifs <;> first | omega | norm_num

/-- A realization of a simply-laced Coxeter matrix from roots and coroots whose pairing is its
Cartan matrix (`2`, `-1`, `0` for `m = 1, 3, 2`). -/
noncomputable def simplyLaced {ι : Type*} [DecidableEq ι] (M : CoxeterMatrix ι)
    (hM : ∀ i j, i ≠ j → M i j = 3 ∨ M i j = 2) [Module.Free k h] [Module.Finite k h]
    (a : ι → h) (α : ι → Dual k h)
    (hα : ∀ i j, α j (a i) = if i = j then 2 else if M i j = 3 then -1 else 0) :
    M.Realization k h where
  coroot := a
  root := α
  root_coroot i := by rw [hα, if_pos rfl]
  isLiftable i j := by
    by_cases hij : i = j
    · subst hij
      rw [M.diagonal, pow_one]
      exact preReflection_mul_self_aux (by rw [hα, if_pos rfl])
    · have hji : j ≠ i := Ne.symm hij
      rcases hM i j hij with h3 | h2
      · rw [h3]
        exact preReflection_mul_pow_three (by rw [hα, if_pos rfl]) (by rw [hα, if_pos rfl])
          (by rw [hα, if_neg hji, M.symmetric, if_pos h3])
          (by rw [hα, if_neg hij, if_pos h3])
      · rw [h2]
        exact preReflection_mul_pow_two (by rw [hα, if_pos rfl]) (by rw [hα, if_pos rfl])
          (by rw [hα, if_neg hji, M.symmetric, h2]; simp)
          (by rw [hα, if_neg hij, h2]; simp)
  twoColorQuantum_eq_zero i j hij _ := by
    rw [hα, hα, if_neg hij, if_neg (Ne.symm hij), M.symmetric j i]
    rcases hM i j hij with h3 | h2
    · rw [h3, if_pos rfl]
      simp [CoxeterMatrix.Realization.twoColorQuantum]
    · rw [h2]
      simp [CoxeterMatrix.Realization.twoColorQuantum]

end SimplyLaced

/-- Elias–Khovanov's realization of `A_n` for `DC_1` on `𝔥 = k^{n+1}`: `α_i^∨ = e_i - e_{i+1}`,
`α_i = x_i - x_{i+1}`. -/
noncomputable def dcRealization (k : Type*) [CommRing k] (n : ℕ) :
    (CoxeterMatrix.A n).Realization k (Fin (n + 1) → k) :=
  simplyLaced _ (fun _ _ ↦ A_of_ne) (fun i ↦ Pi.single i.castSucc 1 - Pi.single i.succ 1)
    (fun i ↦ LinearMap.proj (R := k) (φ := fun _ ↦ k) i.castSucc -
      LinearMap.proj (R := k) (φ := fun _ ↦ k) i.succ) fun i j ↦ typeA_pairing i j

/-- `dcRealization` is a realization of `DC_1`: `α_i^∨ = e_i - e_{i+1}`, `α_i = x_i - x_{i+1}`. -/
theorem dcRealization_hP (k : Type*) [CommRing k] (n : ℕ) :
    ∀ i, (dcRealization k n).coroot i = Pi.single i.castSucc 1 - Pi.single i.succ 1 ∧
      (dcRealization k n).root i = LinearMap.proj (R := k) (φ := fun _ ↦ k) i.castSucc -
        LinearMap.proj (R := k) (φ := fun _ ↦ k) i.succ :=
  fun _ ↦ ⟨rfl, rfl⟩

end SoergelDC1A2
