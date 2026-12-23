import Canon.Lemmas.MainEquivalence.DeepCoweights.LeastVector
import Mathlib.Data.Int.Interval
import Mathlib.Data.Pi.Interval
import Mathlib.Data.Rat.Floor

/-!
# The order of the deep coweights

Above each coweight there is a least deep one. These least deep coweights are enumerated along their
order, so that the coweights are exhausted step by step. A step adds the coweights beneath a deep
one with the same entries at some roots. Up to central coweights of the Levi subgroups there are
finitely many steps. This holds for every matrix like a Cartan matrix.

## Main result

* `MainEquivalence.exists_deep_steps`
-/

open Matrix

namespace MainEquivalence

/-- **The steps.** The vectors beneath `θ n` and beneath no earlier step are those with its entries
at `J n`, each deep vector above one of them is above `θ n`, and up to multiples of the vectors
`w j` there are finitely many steps. -/
theorem exists_deep_steps {I : Type*} [Fintype I] {C : I → I → ℚ}
    (hC : ∀ i j, i ≠ j → C i j ≤ 0)
    (hA : ∀ v : I → ℚ, (∀ i, v i < 0 → 0 ≤ ∑ j, C i j * v j) → 0 ≤ v) (N : ℚ)
    (w : I → I → ℤ) (hw : ∀ l i, i ≠ l → ∑ j, C i j * w l j = 0)
    (hw' : ∀ l, 0 < ∑ j, C l j * w l j) :
    ∃ (S : Set ℕ) (θ : ℕ → I → ℤ) (J : ℕ → Set I) (F : Finset ℕ),
      (∀ n ∈ S, ∀ i, N ≤ ∑ j, C i j * θ n j) ∧
      (∀ n ∈ S, ∀ t ≤ θ n, (∀ m ∈ S, m < n → ¬t ≤ θ m) ↔ ∀ j ∈ J n, t j = θ n j) ∧
      (∀ n ∈ S, ∀ t ≤ θ n, (∀ j ∈ J n, t j = θ n j) → ∀ ζ : I → ℤ, t ≤ ζ →
        (∀ i, N + ∑ i, |C i i| ≤ ∑ j, C i j * ζ j) → θ n ≤ ζ) ∧
      (∀ t, ∃ n ∈ S, t ≤ θ n) ∧
      ∀ n ∈ S, ∃ m ∈ F, m ∈ S ∧ J n = J m ∧
        ∃ c : I → ℕ, (∀ j ∉ J n, c j = 0) ∧ θ n = θ m + ∑ j, c j • w j := by
  classical
  let A : Matrix I I ℚ := .of C
  replace hA : ∀ v, (∀ j, v j < 0 → 0 ≤ (A *ᵥ v) j) → 0 ≤ v := hA
  let M := N + ∑ i, |C i i|
  let D (η : I → ℚ) : Set I := {j | M < (A *ᵥ η) j}
  let T : Set (I → ℚ) :=
    {η | ∃ t : I → ℤ, IsLeast {η | (fun i ↦ (t i : ℚ)) ≤ η ∧ ∀ i, M ≤ (A *ᵥ η) i} η}
  have hT (η : T) j : M ≤ (A *ᵥ η) j := η.2.elim fun t h ↦ h.1.2 j
  have hD (η : T) {j} (hj : j ∈ D η) : (⌊η.1 j⌋ : ℚ) = η.1 j := by
    obtain ⟨η, t, h⟩ := η
    simp [eq_of_isLeast_deep hC h hj]
  have hle {t : I → ℤ} {η : I → ℚ} : (t ≤ fun i ↦ ⌊η i⌋) ↔ (fun i ↦ (t i : ℚ)) ≤ η :=
    forall_congr' fun i ↦ Int.le_floor
  have hinj : Function.Injective fun η : T ↦ (D η, fun i ↦ ⌊η.1 i⌋) := by
    have key (η η' : T) (h : D η = D η') (h' : ∀ i, ⌊η.1 i⌋ = ⌊η'.1 i⌋) : η.1 ≤ η'.1 := by
      refine sub_nonneg.1 (hA _ fun j hj ↦ ?_)
      have hj' : j ∉ D η := fun hj' ↦ by
        have h₁ := hD η hj'
        have h₂ := hD η' (h ▸ hj')
        rw [Pi.sub_apply, ← h₁, ← h₂, h', sub_self] at hj
        exact hj.false
      have h₁ : (A *ᵥ η) j ≤ M := not_lt.1 hj'
      simpa [mulVec_sub] using h₁.trans (hT η' j)
    intro η η' h
    obtain ⟨h, h'⟩ := Prod.ext_iff.1 h
    exact Subtype.ext ((key η η' h (congrFun h')).antisymm
      (key η' η h.symm fun i ↦ (congrFun h' i).symm))
  obtain ⟨a, -, ha⟩ := exists_eq_mulVec_eq hA ∅ fun _ ↦ M
  have hfin (ζ : I → ℚ) : {η : T | η.1 ≤ ζ}.Finite := by
    refine Set.Finite.of_finite_image (f := fun η : T ↦ (D η, fun i ↦ ⌊η.1 i⌋)) ?_ hinj.injOn
    refine (Set.finite_univ.prod (Set.finite_Icc (fun i ↦ ⌊a i⌋) fun i ↦ ⌊ζ i⌋)).subset ?_
    rintro _ ⟨η, hη, rfl⟩
    have h : a ≤ η.1 := sub_nonneg.1 (hA _ fun j _ ↦ by
      simpa [mulVec_sub, ha j (Set.notMem_empty j)] using hT η j)
    exact ⟨trivial, fun i ↦ Int.floor_mono (h i), fun i ↦ Int.floor_mono (hη i)⟩
  have : Countable T := hinj.countable
  obtain ⟨r, hr, hr'⟩ := exists_injective_monotone_nat fun t : T ↦ hfin t
  let θ : ℕ → I → ℤ := Function.extend r (fun η i ↦ ⌊η.1 i⌋) 0
  let J : ℕ → Set I := Function.extend r (fun η ↦ D η) fun _ ↦ ∅
  have hθ (η : T) : θ (r η) = fun i ↦ ⌊η.1 i⌋ := hr.extend_apply _ _ _
  have hJ (η : T) : J (r η) = D η := hr.extend_apply _ _ _
  let d : I → ℚ := fun l ↦ ∑ j, C l j * w l j
  obtain ⟨b, -, hb⟩ := exists_eq_mulVec_eq hA ∅ fun i ↦ M + d i
  refine ⟨Set.range r, θ, J, (hfin b).toFinset.image r, ?_, ?_, ?_, fun t ↦ ?_, ?_⟩
  · rintro _ ⟨η, rfl⟩ i
    have h₁ : M ≤ ∑ j, C i j * η.1 j := hT η i
    have h₂ : ∑ j, C i j * Int.fract (η.1 j) ≤ |C i i| := by
      refine (Finset.sum_le_sum fun j _ ↦ ?_ : _ ≤ ∑ j, if i = j then |C i i| else 0).trans
        (by simp)
      have h₀ := Int.fract_nonneg (η.1 j)
      split_ifs with h
      · subst h
        nlinarith [abs_nonneg (C i i), le_abs_self (C i i), Int.fract_lt_one (η.1 i)]
      · exact mul_nonpos_of_nonpos_of_nonneg (hC i j h) h₀
    have h₃ : |C i i| ≤ ∑ i, |C i i| :=
      Finset.single_le_sum (fun i _ ↦ abs_nonneg (C i i)) (Finset.mem_univ i)
    have h₄ : ∑ j, C i j * θ (r η) j = ∑ j, C i j * η.1 j - ∑ j, C i j * Int.fract (η.1 j) := by
      rw [← Finset.sum_sub_distrib, hθ]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [← mul_sub, Int.self_sub_fract]
    rw [h₄]
    linarith
  · rintro _ ⟨η, rfl⟩ t ht
    rw [hθ, hle] at ht
    simp only [Set.forall_mem_range, hθ, hle, hJ]
    obtain ⟨ζ, hζ⟩ := exists_isLeast_deep hA (N := M) fun i ↦ (t i : ℚ)
    refine ⟨fun h j hj ↦ ?_, fun h η' hη' h' ↦ hη'.not_ge (hr' ?_)⟩
    · have : ⟨ζ, t, hζ⟩ = η := by
        by_contra hne
        exact h _ (lt_of_le_of_ne (hr' (hζ.2 ⟨ht, hT η⟩)) (hr.ne hne)) hζ.1.1
      subst this
      simp [eq_of_isLeast_deep hC hζ hj]
    · exact (isLeast_deep_of_eq hA (hT η) ht fun j hj ↦ by rw [h j hj, hD η hj]).2 ⟨h', hT η'⟩
  · rintro _ ⟨η, rfl⟩ t ht h ζ htζ hζ
    rw [hθ] at ht h ⊢
    have h' := (isLeast_deep_of_eq hA (hT η) (hle.1 ht) fun j hj ↦ by
      rw [h j (by rwa [hJ]), hD η hj]).2 ⟨fun i ↦ Int.cast_le.2 (htζ i), hζ⟩
    exact fun i ↦ Int.cast_le.1 ((Int.floor_le (η.1 i)).trans (h' i))
  · obtain ⟨ζ, hζ⟩ := exists_isLeast_deep hA (N := M) fun i ↦ (t i : ℚ)
    exact ⟨_, ⟨⟨ζ, t, hζ⟩, rfl⟩, by rw [hθ, hle]; exact hζ.1.1⟩
  · rintro _ ⟨η, rfl⟩
    have hd l : 0 < d l := hw' l
    let x (i : I) : ℚ := ((A *ᵥ η.1) i - M) / d i
    let c (i : I) : ℕ := ⌈x i⌉₊ - 1
    let s : I → ℤ := ∑ j, c j • w j
    let ζ : I → ℚ := η.1 - fun i ↦ (s i : ℚ)
    have hx i : x i * d i = (A *ᵥ η.1) i - M := div_mul_cancel₀ _ (hd i).ne'
    have h₀ {i} (h : i ∉ D η) : x i = 0 ∧ c i = 0 := by
      have : x i = 0 := by simp [x, (hT η i).antisymm (not_lt.1 h)]
      simp [c, this]
    have hc i : (c i : ℚ) ≤ x i ∧ x i ≤ c i + 1 ∧ (i ∈ D η → (c i : ℚ) < x i) := by
      by_cases h : i ∈ D η
      · have h₁ : c i + 1 = ⌈x i⌉₊ :=
          Nat.sub_add_cancel (Nat.ceil_pos.2 (div_pos (sub_pos.2 h) (hd i)))
        have h₂ : (c i : ℚ) < x i := Nat.lt_ceil.1 (h₁ ▸ Nat.lt_succ_self _)
        exact ⟨h₂.le, (Nat.le_ceil _).trans (by exact_mod_cast h₁.ge), fun _ ↦ h₂⟩
      · simp [h₀ h, h]
    have hζ i : (A *ᵥ ζ) i = M + (x i - c i) * d i := by
      have h : (A *ᵥ fun i ↦ (s i : ℚ)) i = ∑ l, c l * ∑ j, C i j * w l j := by
        simp only [mulVec, dotProduct, s, Finset.sum_apply, Finset.mul_sum, Pi.smul_apply]
        push_cast [nsmul_eq_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun j _ ↦ mul_left_comm _ _ _
      rw [mulVec_sub, Pi.sub_apply, h, Finset.sum_eq_single i (fun l _ h ↦ by
        rw [hw l i h.symm, mul_zero]) (by simp), sub_mul, hx]
      ring
    have hDζ : D ζ = D η := by
      ext i
      change M < (A *ᵥ ζ) i ↔ _
      rw [hζ, lt_add_iff_pos_right, mul_pos_iff_of_pos_right (hd i), sub_pos]
      by_cases h : i ∈ D η
      · simp [h, (hc i).2.2 h]
      · simp [h, h₀ h]
    have hfloor i : ⌊ζ i⌋ = ⌊η.1 i⌋ - s i := Int.floor_sub_intCast _ _
    have hζT : ζ ∈ T := ⟨fun i ↦ ⌊ζ i⌋, isLeast_deep_of_eq hA
      (fun i ↦ by rw [hζ]; nlinarith [hd i, (hc i).1]) (fun i ↦ Int.floor_le _) fun j hj ↦ by
        have := hD η (hDζ.le hj)
        simp [ζ, this]⟩
    refine ⟨r ⟨ζ, hζT⟩, Finset.mem_image_of_mem _ ((hfin b).mem_toFinset.2 ?_), ⟨_, rfl⟩, ?_, c,
      fun j hj ↦ (h₀ (hJ η ▸ hj)).2, ?_⟩
    · refine sub_nonneg.1 (hA _ fun i _ ↦ ?_)
      rw [mulVec_sub, Pi.sub_apply, hb i (Set.notMem_empty i), hζ]
      nlinarith [hd i, (hc i).2.1]
    · rw [hJ, hJ, hDζ]
    · rw [hθ, hθ]
      ext i
      simp [hfloor, s]

end MainEquivalence
