import Canon.Lemmas.QuantumSchurWeyl.DoubleCentralizer

/-!
# The torus of `sl_N` on tensor space

On the words of one length the functions `g ↦ q ^ (#a - #b)`, for neighbouring letters `a`, `b`,
separate the weights when `q` is not a root of unity.  Hence they generate, with the raising and
lowering operators, the whole algebra of the action of `gl_N`.
-/

namespace QuantumSchurWeyl

open HeckeAlgebraB HeckeAlgebraB.TensorRep

variable {K : Type*} [Field K]

/-- A subalgebra of functions on a finite set contains every function whose differences in value
are detected by its members. -/
theorem mem_of_separates {G : Type*} [Fintype G] (S : Subalgebra K (G → K)) (φ : G → K)
    (h : ∀ x y, φ x ≠ φ y → ∃ ψ ∈ S, ψ x ≠ ψ y) : φ ∈ S := by
  classical
  have hbump : ∀ x, ∃ e ∈ S, e x = 1 ∧ ∀ y, φ x ≠ φ y → e y = 0 := by
    intro x
    choose ψ hψ hne using h x
    refine ⟨∏ y : {y // φ x ≠ φ y}, (ψ y.1 y.2 - algebraMap K _ (ψ y.1 y.2 y.1)) *
      algebraMap K _ (ψ y.1 y.2 x - ψ y.1 y.2 y.1)⁻¹, ?_, ?_, fun y hy => ?_⟩
    · exact prod_mem fun y _ => mul_mem (sub_mem (hψ _ _) (S.algebraMap_mem _)) (S.algebraMap_mem _)
    · rw [Finset.prod_apply]
      refine Finset.prod_eq_one fun y _ => ?_
      simp [mul_inv_cancel₀ (sub_ne_zero.2 (hne y.1 y.2))]
    · rw [Finset.prod_apply]
      exact Finset.prod_eq_zero (Finset.mem_univ (⟨y, hy⟩ : {y // φ x ≠ φ y})) (by simp)
  choose e he he₁ he₀ using hbump
  let lev : K → G → K := fun c => 1 - ∏ x : {x // φ x = c}, (1 - e x.1)
  have hlev : ∀ c y, lev c y = if φ y = c then 1 else 0 := by
    intro c y
    simp only [lev, Pi.sub_apply, Pi.one_apply, Finset.prod_apply]
    split_ifs with hy
    · rw [Finset.prod_eq_zero (Finset.mem_univ (⟨y, hy⟩ : {x // φ x = c})) (by simp [he₁]),
        sub_zero]
    · rw [Finset.prod_eq_one fun x _ => by rw [he₀ x.1 y (x.2.symm ▸ fun h' => hy h'.symm), sub_zero],
        sub_self]
  have hsum : φ = ∑ c ∈ Finset.univ.image φ, c • lev c := by
    funext y
    simp [Finset.sum_apply, hlev]
  rw [hsum]
  refine Subalgebra.sum_mem _ fun c _ => S.smul_mem ?_ c
  exact sub_mem (one_mem S) (prod_mem fun x _ => sub_mem (one_mem S) (he x.1))

variable {N n : ℕ}

/-- Two weights with the same differences at neighbouring letters differ by a multiple of the
weight of the word with every letter once. -/
theorem letterCount_sub_const {m : ℕ} {f : Fin n → Fin N} {g : Fin m → Fin N}
    (h : ∀ a b : Fin N, (b : ℕ) = a + 1 →
      (letterCount f a : ℤ) - letterCount f b = letterCount g a - letterCount g b) (a : Fin N) :
    (N : ℤ) * ((letterCount f a : ℤ) - letterCount g a) = (n : ℤ) - m := by
  have hN : 0 < N := a.pos
  have hconst : ∀ (i : ℕ) (hi : i < N), (letterCount f ⟨i, hi⟩ : ℤ) - letterCount g ⟨i, hi⟩ =
      (letterCount f ⟨0, hN⟩ : ℤ) - letterCount g ⟨0, hN⟩ := by
    intro i
    induction i with
    | zero => intro _; rfl
    | succ i ih =>
      intro hi
      have := h ⟨i, by omega⟩ ⟨i + 1, hi⟩ rfl
      have := ih (by omega)
      omega
  have tot : ∀ {l : ℕ} (w : Fin l → Fin N), (∑ b, (letterCount w b : ℤ)) = l := by
    intro l w
    rw [← Nat.cast_sum]
    simp only [letterCount]
    rw [← Finset.card_eq_sum_card_fiberwise fun x _ => Finset.mem_univ (w x)]
    simp
  calc (N : ℤ) * ((letterCount f a : ℤ) - letterCount g a)
      = ∑ b : Fin N, ((letterCount f b : ℤ) - letterCount g b) := by
        rw [Finset.sum_congr rfl fun b _ => (hconst b.1 b.2).trans (hconst a.1 a.2).symm]
        simp [mul_sub]
    _ = (n : ℤ) - m := by rw [Finset.sum_sub_distrib, tot, tot]

variable {q : K}

/-- Different integral powers of `q` are different. -/
theorem zpow_injective_of_root (hq : q ≠ 0) (hroot : ∀ k : ℕ, 0 < k → q ^ k ≠ 1) :
    Function.Injective fun k : ℤ => q ^ k := by
  intro i j hij
  have h : q ^ (i - j) = 1 := by
    rw [zpow_sub₀ hq]
    exact div_eq_one_iff_eq (zpow_ne_zero _ hq) |>.2 hij
  obtain ⟨d, hd | hd⟩ := (i - j).eq_nat_or_neg <;> rcases Nat.eq_zero_or_pos d with h0 | h0
  · omega
  · exact absurd (by rw [← zpow_natCast, ← hd, h]) (hroot d h0)
  · omega
  · exact absurd (by rw [← zpow_natCast, ← neg_neg (d : ℤ), ← hd, zpow_neg, h, inv_one])
      (hroot d h0)

/-- An algebra with the raising and lowering operators and the torus of `sl_N` contains the
whole algebra of the action. -/
theorem actionAlgebra_le (hq : q ≠ 0) (hroot : ∀ k : ℕ, 0 < k → q ^ k ≠ 1)
    (S : Subalgebra K (Module.End K ((Fin n → Fin N) →₀ K)))
    (hK : ∀ a b : Fin N, (b : ℕ) = a + 1 →
      diagonal (fun g => q ^ ((letterCount g a : ℤ) - letterCount g b)) ∈ S)
    (hE : ∀ a b : Fin N, (b : ℕ) = a + 1 → raise q a b ∈ S)
    (hF : ∀ a b : Fin N, (b : ℕ) = a + 1 → lower q a b ∈ S) :
    actionAlgebra q ≤ S := by
  refine Algebra.adjoin_le ?_
  rintro x (⟨a, rfl⟩ | ⟨a, b, hab, rfl | rfl⟩)
  · refine mem_of_separates (S.comap diagonal) _ fun f g hfg => ?_
    by_contra hcon
    push Not at hcon
    refine hfg ?_
    have h : ∀ c d : Fin N, (d : ℕ) = c + 1 →
        (letterCount f c : ℤ) - letterCount f d = letterCount g c - letterCount g d :=
      fun c d hcd => zpow_injective_of_root hq hroot (hcon _ (hK c d hcd))
    have h' := letterCount_sub_const h a
    rw [sub_self, mul_eq_zero] at h'
    have : (letterCount f a : ℤ) = letterCount g a := by
      rcases h' with h' | h'
      · have := a.pos; omega
      · omega
    simp [Nat.cast_inj.1 this]
  · exact hE a b hab
  · exact hF a b hab

end QuantumSchurWeyl
