import Canon.Lemmas.Subfactor.Haagerup.FusionKernel
import Canon.Lemmas.Subfactor.Haagerup.FusionSquare

/-!
# The tensor square of the kernel of a conditional expectation, along a twist of order three

Let `E` be a conditional expectation of an algebra `M` onto a subalgebra `N`, `θ` an automorphism
of `N` of order three, and `u`, `v`, `t` finite families of `M` such that `v` is a left basis of
the kernel of `E` with coefficients `E (y u_i)`. The twist `T y = ∑ l, θ (E (y u_l)) t_l`
(`Subfactor.fusionTwist`) satisfies `T (n y) = θ n · T y` and, on the kernel of `E`,
`T (y n) = T y · θ⁻¹ n`. Hence the pairings `G 1 y y' = T² ((1 - E) (T y · T² y'))` and
`G 2 y y' = T ((1 - E) (T² y · T y'))` (`Subfactor.fusionPairing`) are balanced over `N`, linear
over `N` on the left, and linear over `N` on the right up to the twists `θ⁻¹`, `θ⁻²`.

## Main results

* `Subfactor.fusionPairing_mul_left`, `Subfactor.fusionPairing_balanced`,
  `Subfactor.fusionPairing_one_mul_right`, `Subfactor.fusionPairing_two_mul_right`: the laws of
  the pairings.
* `Subfactor.nonempty_tensor_iso_of_twist`: if `Y`, `Y₁`, `Y₂` are bimodules over `N` realised
  in `M` as the kernel of `E` with the right action untwisted, twisted by `θ⁻¹` and twisted by
  `θ⁻²`, and finite families `a`, `b` invert the pairings on generators, then
  `Y ⊗ Y ≅ (N ⊞ Y) ⊞ (Y₁ ⊞ Y₂)`: the map is
  `y ⊗ y' ↦ (E (y y'), y y' - E (y y'), G 1 y y', G 2 y y')` and its inverse is
  `(n, z₀, z₁, z₂) ↦ ∑ i, (n a_i + ∑ g l, E (z_g u_l) b g l i) ⊗ v_i`
  (`Subfactor.nonempty_tensor_iso_of_pairings`).
-/

open CategoryTheory MonoidalCategory Limits MulOpposite TensorProduct

namespace Subfactor

universe u

variable {M : Type u} [Ring M] [Algebra ℂ M]

/-! ### The pairings -/

section Pairing

variable (N : Subalgebra ℂ M) (E : M →ₗ[ℂ] M) (hEN : ∀ x, E x ∈ N) (θ : ↥N ≃ₐ[ℂ] ↥N)
  {ι : Type} [Fintype ι] (u t : ι → M)

/-- The pairing `fusionPairing` in degree `1`: the product of the twist of `y` and the second twist
of `y'`, minus its expectation, twisted twice. -/
theorem fusionPairing_one (y y' : M) :
    fusionPairing N E hEN θ u t 1 y y' =
      fusionTwist N E hEN θ u t (fusionTwist N E hEN θ u t
        (fusionTwist N E hEN θ u t y *
            fusionTwist N E hEN θ u t (fusionTwist N E hEN θ u t y') -
          E (fusionTwist N E hEN θ u t y *
            fusionTwist N E hEN θ u t (fusionTwist N E hEN θ u t y')))) :=
  rfl

/-- The pairing `fusionPairing` in degree `2`: the product of the second twist of `y` and the twist
of `y'`, minus its expectation, twisted once. -/
theorem fusionPairing_two (y y' : M) :
    fusionPairing N E hEN θ u t 2 y y' =
      fusionTwist N E hEN θ u t
        (fusionTwist N E hEN θ u t (fusionTwist N E hEN θ u t y) *
            fusionTwist N E hEN θ u t y' -
          E (fusionTwist N E hEN θ u t (fusionTwist N E hEN θ u t y) *
            fusionTwist N E hEN θ u t y')) :=
  rfl

/-- The twist `fusionTwist` is additive. -/
theorem fusionTwist_add (y y' : M) :
    fusionTwist N E hEN θ u t (y + y') =
      fusionTwist N E hEN θ u t y + fusionTwist N E hEN θ u t y' := by
  rw [← fusionTwistₗ_apply, map_add, fusionTwistₗ_apply, fusionTwistₗ_apply]

/-- The pairing `fusionPairing` is additive in its first argument. -/
theorem fusionPairing_add_left (g : Fin 3) (m₁ m₂ m' : M) :
    fusionPairing N E hEN θ u t g (m₁ + m₂) m' =
      fusionPairing N E hEN θ u t g m₁ m' + fusionPairing N E hEN θ u t g m₂ m' := by
  fin_cases g
  · exact add_mul m₁ m₂ m'
  · show fusionPairing N E hEN θ u t 1 (m₁ + m₂) m' =
      fusionPairing N E hEN θ u t 1 m₁ m' + fusionPairing N E hEN θ u t 1 m₂ m'
    simp only [fusionPairing_one, fusionTwist_add, add_mul, map_add, add_sub_add_comm]
  · show fusionPairing N E hEN θ u t 2 (m₁ + m₂) m' =
      fusionPairing N E hEN θ u t 2 m₁ m' + fusionPairing N E hEN θ u t 2 m₂ m'
    simp only [fusionPairing_two, fusionTwist_add, add_mul, map_add, add_sub_add_comm]

/-- The pairing `fusionPairing` is additive in its second argument. -/
theorem fusionPairing_add_right (g : Fin 3) (m m₁' m₂' : M) :
    fusionPairing N E hEN θ u t g m (m₁' + m₂') =
      fusionPairing N E hEN θ u t g m m₁' + fusionPairing N E hEN θ u t g m m₂' := by
  fin_cases g
  · exact mul_add m m₁' m₂'
  · show fusionPairing N E hEN θ u t 1 m (m₁' + m₂') =
      fusionPairing N E hEN θ u t 1 m m₁' + fusionPairing N E hEN θ u t 1 m m₂'
    simp only [fusionPairing_one, fusionTwist_add, mul_add, map_add, add_sub_add_comm]
  · show fusionPairing N E hEN θ u t 2 m (m₁' + m₂') =
      fusionPairing N E hEN θ u t 2 m m₁' + fusionPairing N E hEN θ u t 2 m m₂'
    simp only [fusionPairing_two, fusionTwist_add, mul_add, map_add, add_sub_add_comm]

variable (hEl : ∀ a ∈ N, ∀ x, E (a * x) = a * E x)

include hEl

/-- For `g = 1, 2` the pairing `G g` takes its values in the kernel of `E`. -/
theorem apply_fusionPairing (ht : ∀ i, E (t i) = 0) {g : Fin 3} (hg : g ≠ 0) (m m' : M) :
    E (fusionPairing N E hEN θ u t g m m') = 0 := by
  fin_cases g
  · exact absurd rfl hg
  · exact map_fusionTwist hEN θ u t hEl ht _
  · exact map_fusionTwist hEN θ u t hEl ht _

variable (hθ : ∀ n, θ (θ (θ n)) = n)

include hθ

/-- The pairings are linear over `N` on the left. -/
theorem fusionPairing_mul_left (g : Fin 3) (n : ↥N) (m m' : M) :
    fusionPairing N E hEN θ u t g (n * m) m' = n * fusionPairing N E hEN θ u t g m m' := by
  have Tl := fusionTwist_mul_left hEN θ u t hEl
  fin_cases g
  · exact mul_assoc _ m m'
  · show fusionPairing N E hEN θ u t 1 (n * m) m' = n * fusionPairing N E hEN θ u t 1 m m'
    rw [fusionPairing_one, fusionPairing_one, Tl, mul_assoc, hEl _ (θ n).2, ← mul_sub, Tl, Tl,
      hθ]
  · show fusionPairing N E hEN θ u t 2 (n * m) m' = n * fusionPairing N E hEN θ u t 2 m m'
    rw [fusionPairing_two, fusionPairing_two, Tl, Tl, mul_assoc, hEl _ (θ (θ n)).2, ← mul_sub,
      Tl, hθ]

variable (ht : ∀ i, E (t i) = 0) (v : ι → M)
  (hbasis : ∀ y, E y = 0 → ∑ i, E (y * u i) * v i = y)
  (hT2 : ∀ k, ∀ n : ↥N, fusionTwist N E hEN θ u t (v k * n) = t k * (θ.symm n : ↥N))

include ht hbasis hT2

/-- The pairings are balanced over `N` on the kernel of `E`. -/
theorem fusionPairing_balanced (g : Fin 3) (n : ↥N) {m : M} (hm : E m = 0) (m' : M) :
    fusionPairing N E hEN θ u t g (m * n) m' = fusionPairing N E hEN θ u t g m (n * m') := by
  have Tl := fusionTwist_mul_left hEN θ u t hEl
  have Tk := map_fusionTwist hEN θ u t hEl ht
  have Tr : ∀ {y : M}, E y = 0 → ∀ n : ↥N, fusionTwist N E hEN θ u t (y * n) =
      fusionTwist N E hEN θ u t y * (θ.symm n : ↥N) :=
    fun hy n => fusionTwist_mul_right hEN hEl hbasis hT2 hy n
  have hs1 : ∀ n, θ.symm n = θ (θ n) := fun n => θ.symm_apply_eq.mpr (hθ n).symm
  fin_cases g
  · exact mul_assoc m _ m'
  · show fusionPairing N E hEN θ u t 1 (m * n) m' = fusionPairing N E hEN θ u t 1 m (n * m')
    rw [fusionPairing_one, fusionPairing_one, Tr hm, Tl, Tl, hs1, mul_assoc]
  · show fusionPairing N E hEN θ u t 2 (m * n) m' = fusionPairing N E hEN θ u t 2 m (n * m')
    rw [fusionPairing_two, fusionPairing_two, Tr hm, Tr (Tk m), Tl, hs1 (θ.symm n),
      θ.apply_symm_apply, mul_assoc]

variable (hE1 : ∀ a ∈ N, E a = a) (hEr : ∀ a ∈ N, ∀ x, E (x * a) = E x * a)

include hE1 hEr

/-- On the kernel of `E` the pairing `G 1` is linear over `N` on the right, up to `θ⁻¹`. -/
theorem fusionPairing_one_mul_right (n : ↥N) (m : M) {m' : M} (hm' : E m' = 0) :
    fusionPairing N E hEN θ u t 1 m (m' * n) =
      fusionPairing N E hEN θ u t 1 m m' * (θ.symm n : ↥N) := by
  have Tk := map_fusionTwist hEN θ u t hEl ht
  have Tr : ∀ {y : M}, E y = 0 → ∀ n : ↥N, fusionTwist N E hEN θ u t (y * n) =
      fusionTwist N E hEN θ u t y * (θ.symm n : ↥N) :=
    fun hy n => fusionTwist_mul_right hEN hEl hbasis hT2 hy n
  have EE : ∀ x, E (x - E x) = 0 := fun x => by rw [map_sub, hE1 _ (hEN x), sub_self]
  have hs3 : ∀ n, θ.symm (θ.symm (θ.symm n)) = n := fun n => by
    rw [θ.symm_apply_eq.mpr (hθ n).symm, θ.symm_apply_apply, θ.symm_apply_apply]
  rw [fusionPairing_one, fusionPairing_one, Tr hm', Tr (Tk m'), ← mul_assoc,
    hEr _ (θ.symm (θ.symm n)).2, ← sub_mul, Tr (EE _), Tr (Tk _), hs3]

omit hθ ht in
/-- On the kernel of `E` the pairing `G 2` is linear over `N` on the right, up to `θ⁻²`. -/
theorem fusionPairing_two_mul_right (n : ↥N) (m : M) {m' : M} (hm' : E m' = 0) :
    fusionPairing N E hEN θ u t 2 m (m' * n) =
      fusionPairing N E hEN θ u t 2 m m' * (θ.symm (θ.symm n) : ↥N) := by
  have Tr : ∀ {y : M}, E y = 0 → ∀ n : ↥N, fusionTwist N E hEN θ u t (y * n) =
      fusionTwist N E hEN θ u t y * (θ.symm n : ↥N) :=
    fun hy n => fusionTwist_mul_right hEN hEl hbasis hT2 hy n
  have EE : ∀ x, E (x - E x) = 0 := fun x => by rw [map_sub, hE1 _ (hEN x), sub_self]
  rw [fusionPairing_two, fusionPairing_two, Tr hm', ← mul_assoc, hEr _ (θ.symm n).2,
    ← sub_mul, Tr (EE _)]

end Pairing

/-! ### The tensor square -/

/-- **The tensor square of the kernel.** Let `E` be a conditional expectation of `M` onto `N`,
`θ` an automorphism of `N` of order three, `u`, `v` a finite left basis of the kernel of `E` and
`t` a family of the kernel with `T (v k n) = t k θ⁻¹ n` for the twist `T` of
`Subfactor.fusionTwist`. Let `Y`, `Y₁`, `Y₂` be bimodules over `N` realised in `M` as the kernel
of `E`, with the left action of `N` by multiplication and the right action by multiplication, by
multiplication twisted by `θ⁻¹`, and by multiplication twisted by `θ⁻²`. If families `a`, `b` of
the kernel invert `y ⊗ y' ↦ (E (y y'), y y' - E (y y'), G 1 y y', G 2 y y')` on the generators
`v k ⊗ v j`, then `Y ⊗ Y ≅ (N ⊞ Y) ⊞ (Y₁ ⊞ Y₂)`. -/
theorem nonempty_tensor_iso_of_twist (N : Subalgebra ℂ M) (E : M →ₗ[ℂ] M) (hEN : ∀ x, E x ∈ N)
    (hE1 : ∀ a ∈ N, E a = a) (hEl : ∀ a ∈ N, ∀ x, E (a * x) = a * E x)
    (hEr : ∀ a ∈ N, ∀ x, E (x * a) = E x * a)
    (θ : ↥N ≃ₐ[ℂ] ↥N) (hθ : ∀ n, θ (θ (θ n)) = n)
    {ι : Type} [Fintype ι] (u v t a : ι → M) (b : Fin 3 → ι → ι → M)
    (hv : ∀ i, E (v i) = 0) (ht : ∀ i, E (t i) = 0) (ha : ∀ i, E (a i) = 0)
    (hb : ∀ g l i, E (b g l i) = 0)
    (hbasis : ∀ y, E y = 0 → ∑ i, E (y * u i) * v i = y)
    (hT2 : ∀ k, ∀ n : ↥N, fusionTwist N E hEN θ u t (v k * n) = t k * (θ.symm n : ↥N))
    (ha1 : ∑ i, a i * v i = 1)
    (ha2 : ∀ g : Fin 3, g ≠ 0 → ∑ i, fusionPairing N E hEN θ u t g (a i) (v i) = 0)
    (hb1 : ∀ g l, ∑ i, b g l i * v i = if g = 0 then v l else 0)
    (hb2 : ∀ g l, ∀ g' : Fin 3, g' ≠ 0 →
      ∑ i, fusionPairing N E hEN θ u t g' (b g l i) (v i) = if g = g' then v l else 0)
    (hinv : ∀ k j i, E (v k * v j) * a i +
        ∑ g : Fin 3, ∑ l, E ((if g = 0 then v k * v j - E (v k * v j)
          else fusionPairing N E hEN θ u t g (v k) (v j)) * u l) * b g l i =
      v k * E (v j * u i))
    (Y Y₁ Y₂ : BimodCatB ℂ ↥N)
    (j : Y →+ M) (hj : Function.Injective j) (hjE : ∀ m, E m = 0 ↔ ∃ y, j y = m)
    (hjs : ∀ (n n' : ↥N) (y : Y), j ((n ⊗ₜ[ℂ] op n') • y) = n * j y * n')
    (j₁ : Y₁ →+ M) (hj₁ : Function.Injective j₁) (hj₁E : ∀ m, E m = 0 ↔ ∃ y, j₁ y = m)
    (hj₁s : ∀ (n n' : ↥N) (y : Y₁),
      j₁ ((n ⊗ₜ[ℂ] op n') • y) = n * j₁ y * (θ.symm n' : ↥N))
    (j₂ : Y₂ →+ M) (hj₂ : Function.Injective j₂) (hj₂E : ∀ m, E m = 0 ↔ ∃ y, j₂ y = m)
    (hj₂s : ∀ (n n' : ↥N) (y : Y₂),
      j₂ ((n ⊗ₜ[ℂ] op n') • y) = n * j₂ y * (θ.symm (θ.symm n') : ↥N)) :
    Nonempty (Y ⊗ Y ≅ (𝟙_ (BimodCatB ℂ ↥N) ⊞ Y) ⊞ (Y₁ ⊞ Y₂)) := by
  have hE11 : E 1 = 1 := hE1 1 N.one_mem
  have EE : ∀ x, E (x - E x) = 0 := fun x => by rw [map_sub, hE1 _ (hEN x), sub_self]
  -- the three realisations, as additive equivalences with the kernel
  have key : ∀ {Z : BimodCatB ℂ ↥N} (jZ : Z →+ M), Function.Injective jZ →
      (∀ m, E m = 0 ↔ ∃ z, jZ z = m) → ∃ e : Z ≃+ LinearMap.ker E, ∀ z, (e z : M) = jZ z := by
    intro Z jZ hinj hker
    refine ⟨AddEquiv.ofBijective (jZ.codRestrict (LinearMap.ker E)
      fun z => LinearMap.mem_ker.mpr ((hker _).mpr ⟨z, rfl⟩))
      ⟨fun z z' h => hinj (congrArg Subtype.val h), fun m => ?_⟩, fun z => rfl⟩
    obtain ⟨z, hz⟩ := (hker m).mp (LinearMap.mem_ker.mp m.2)
    exact ⟨z, Subtype.ext hz⟩
  obtain ⟨e, he⟩ := key j hj hjE
  obtain ⟨e₁, he₁⟩ := key j₁ hj₁ hj₁E
  obtain ⟨e₂, he₂⟩ := key j₂ hj₂ hj₂E
  have hes : ∀ (n : ↥N) (n' : (↥N)ᵐᵒᵖ) (y : Y),
      (e ((n ⊗ₜ[ℂ] n') • y) : M) = n * e y * (unop n' : ↥N) := fun n n' y => by
    rw [he, he, ← hjs n (unop n') y, op_unop]
  refine nonempty_tensor_iso_of_pairings N E hEN hE1 hEl hEr
    ![id, θ.symm, fun n => θ.symm (θ.symm n)]
    (fun g y y' => if g = 0 then y * y' - E (y * y') else fusionPairing N E hEN θ u t g y y')
    ?_ ?_ ?_ ?_ ?_ ?_ u v a b hv ha hb hbasis ?_ ?_ ?_ ?_ hinv e hes e hes e₁ ?_ e₂ ?_
  · -- values in the kernel
    intro g y y'
    by_cases hg : g = 0
    · rw [if_pos hg, EE]
    · rw [if_neg hg, apply_fusionPairing N E hEN θ u t hEl ht hg]
  · -- additivity on the left
    intro g x y y'
    by_cases hg : g = 0
    · simp only [if_pos hg, add_mul, map_add, add_sub_add_comm]
    · simp only [if_neg hg, fusionPairing_add_left]
  · -- additivity on the right
    intro g y x' y'
    by_cases hg : g = 0
    · simp only [if_pos hg, mul_add, map_add, add_sub_add_comm]
    · simp only [if_neg hg, fusionPairing_add_right]
  · -- linearity on the left
    intro g n y y'
    by_cases hg : g = 0
    · simp only [if_pos hg]
      rw [mul_assoc, hEl n n.2, mul_sub]
    · simp only [if_neg hg]
      exact fusionPairing_mul_left N E hEN θ u t hEl hθ g n y y'
  · -- balancedness
    intro g n y y' hy
    by_cases hg : g = 0
    · simp only [if_pos hg]
      rw [mul_assoc]
    · simp only [if_neg hg]
      exact fusionPairing_balanced N E hEN θ u t hEl hθ ht v hbasis hT2 g n hy y'
  · -- twisted linearity on the right
    intro g n y y' hy'
    fin_cases g
    · show y * (y' * n) - E (y * (y' * n)) = (y * y' - E (y * y')) * n
      rw [← mul_assoc, hEr n n.2, sub_mul]
    · exact fusionPairing_one_mul_right N E hEN θ u t hEl hθ ht v hbasis hT2 hE1 hEr n y hy'
    · exact fusionPairing_two_mul_right N E hEN θ u t hEl v hbasis hT2 hE1 hEr n y hy'
  · rw [← map_sum, ha1, hE11]
  · intro g
    by_cases hg : g = 0
    · simp only [if_pos hg]
      rw [Finset.sum_sub_distrib, ← map_sum, ha1, hE11, sub_self]
    · simp only [if_neg hg]
      exact ha2 g hg
  · intro g l
    rw [← map_sum, hb1]
    split_ifs
    · exact hv l
    · exact map_zero E
  · intro g l g'
    have h0 : E (if g = 0 then v l else 0) = 0 := by
      split_ifs
      · exact hv l
      · exact map_zero E
    by_cases hg' : g' = 0
    · simp only [if_pos hg']
      rw [Finset.sum_sub_distrib, ← map_sum, hb1, h0, sub_zero, hg']
    · simp only [if_neg hg']
      exact hb2 g l g' hg'
  · intro n n' y
    show (e₁ ((n ⊗ₜ[ℂ] n') • y) : M) = n * e₁ y * (θ.symm (unop n') : ↥N)
    rw [he₁, he₁, ← hj₁s n (unop n') y, op_unop]
  · intro n n' y
    show (e₂ ((n ⊗ₜ[ℂ] n') • y) : M) = n * e₂ y * (θ.symm (θ.symm (unop n')) : ↥N)
    rw [he₂, he₂, ← hj₂s n (unop n') y, op_unop]

end Subfactor
