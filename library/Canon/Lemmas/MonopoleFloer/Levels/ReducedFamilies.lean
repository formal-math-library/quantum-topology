/-
Families of complexes which are close to reduced ones.
-/
import Canon.Lemmas.MonopoleFloer.Levels.LogFamilies

/-!
# Complexes which are close to reduced ones

For large perturbations let some complexes of a family be close to complexes with a certain
property.  Then these complexes make a family, too, and its levels are those of the given family.

## Main result

* `MonopoleFloer.LevelComplex.exists_areLogClose`
-/

open Filter

namespace MonopoleFloer.LevelComplex

variable {N : ℕ} {R : Type*} [CommRing R]

/-- **Families of reduced complexes.**  Let the complexes of a family be close to complexes with the
property `Q`, for finite sets of degrees, up to the error `ζ`. Then there is a family of complexes
with this property whose levels agree with those of the given family up to `ζ`. -/
theorem exists_areLogClose {D₀ : ℝ → ℝ → Set (LevelComplex N R)} (hm : ∀ r, Monotone (D₀ r))
    (h₀ : AreLogClose D₀ D₀ 0 0) {ζ : ℝ} (hζ : 0 ≤ ζ) {Q : Set ℤ → ℝ → LevelComplex N R → Prop}
    (hQ : ∀ {S S' η η' K}, S ⊆ S' → η' ≤ η → Q S' η' K → Q S η K)
    (hl : ∀ {S η K}, η < 1 → Q S η K → ∀ k ∈ S, ∀ x, K.degree x = k → -1 < K.level x k)
    (h : ∀ S : Set ℤ, S.Finite → ∀ η > 0, ∀ᶠ r in atTop, ∀ δ > 0, ∃ K ∈ D₀ r δ, ∃ K',
      (∀ q, IsClose S q (ζ + η) K K') ∧ Q S η K') :
    ∃ D : ℝ → ℝ → Set (LevelComplex N R), (∀ r, Monotone (D r)) ∧ AreLogClose D₀ D 0 ζ ∧
      ∀ S : Set ℤ, S.Finite → ∀ η > 0, ∀ᶠ r in atTop, ∀ δ > 0, ∃ K ∈ D r δ, Q S η K := by
  classical
  let S (n : ℕ) : Set ℤ := Set.Icc (-n) n
  let η (n : ℕ) : ℝ := 1 / (n + 1)
  let D (n : ℕ) (r δ : ℝ) : Set (LevelComplex N R) :=
    {K' | ∃ K ∈ D₀ r δ, (∀ q, IsClose (S n) q (ζ + η n) K K') ∧ Q (S n) (η n) K'}
  -- the degrees and the errors for the perturbation `r`
  let n (r : ℝ) : ℕ := Nat.findGreatest (fun n => ∀ δ > 0, (D n r δ).Nonempty) ⌈r⌉₊
  have hn (T : Set ℤ) (hT : T.Finite) (ξ : ℝ) (hξ : 0 < ξ) :
      ∀ᶠ r in atTop, T ⊆ S (n r) ∧ η (n r) ≤ ξ ∧ ∀ δ > 0, (D (n r) r δ).Nonempty := by
    obtain ⟨a, ha⟩ := exists_nat_one_div_lt hξ
    obtain ⟨b, hb⟩ := (hT.image Int.natAbs).bddAbove
    filter_upwards [h (S (max a b)) (Set.finite_Icc _ _) (η (max a b)) Nat.one_div_pos_of_nat,
      eventually_ge_atTop ((max a b : ℕ) : ℝ)] with r h1 hr
    have h2 (δ : ℝ) (hδ : 0 < δ) : (D (max a b) r δ).Nonempty := by
      obtain ⟨K, hK, K', hK'⟩ := h1 δ hδ
      exact ⟨K', K, hK, hK'⟩
    have hr' : max a b ≤ ⌈r⌉₊ := Nat.cast_le.1 (hr.trans (Nat.le_ceil r))
    have h3 : max a b ≤ n r := Nat.le_findGreatest hr' h2
    refine ⟨fun k hk => abs_le.1 ?_, (Nat.one_div_le_one_div ((le_max_left a b).trans h3)).trans
      ha.le, Nat.findGreatest_spec (P := fun n => ∀ δ > 0, (D n r δ).Nonempty) hr' h2⟩
    have h4 := (hb (Set.mem_image_of_mem _ hk)).trans ((le_max_right a b).trans h3)
    rw [Int.abs_eq_natAbs]
    exact_mod_cast h4
  refine ⟨fun r => D (n r) r, fun r δ δ' hδ K' ⟨K, hK, h1⟩ => ⟨K, hm r hδ hK, h1⟩,
    fun T hT a B ε hB hε => ?_, fun T hT ξ hξ => ?_⟩
  · filter_upwards [h₀ T hT a B (ε / 2) hB (half_pos hε), hn T hT (min (1 / 2) (ε / 2))
      (by positivity)] with r ⟨δ, hδ, h1⟩ ⟨h2, h3, _⟩
    refine ⟨δ, hδ, fun K hK K' ⟨K₁, hK₁, h4, h5⟩ => ?_⟩
    obtain ⟨h6, h7, h8⟩ := h1 K hK K₁ hK₁
    have h9 k hk := hl (by linarith [h3.trans (min_le_left _ _)]) h5 k (h2 hk)
    have h10 : 0 ≤ ζ + η (n r) := add_nonneg hζ Nat.one_div_pos_of_nat.le
    have h11 : IsClose T (Real.exp a) (ζ + η (n r)) (K₁.withLevel fun l => l + B)
        (K'.withLevel fun l => l + B) := sub_add_cancel (Real.exp a) B ▸
      IsClose.withLevel_add (f := id) (f' := id) ((h4 (Real.exp a - B)).mono h2 le_rfl le_rfl) B
    refine ⟨h6, h9, (h8.trans (by linarith) h10 ?_).mono subset_rfl le_rfl
      (by linarith [h3.trans (min_le_right _ _)])⟩
    simp only [sub_zero]
    refine h11.log h10 (fun k hk x hx => ?_) fun k hk x hx => ?_
    · show 1 ≤ K₁.level x k + B
      linarith [h7 k hk x hx]
    · show 1 ≤ K'.level x k + B
      linarith [h9 k hk x hx]
  · filter_upwards [hn T hT ξ hξ] with r ⟨h1, h2, h3⟩ δ hδ
    obtain ⟨K', hK'⟩ := h3 δ hδ
    exact ⟨K', hK', hQ h1 h2 hK'.choose_spec.2.2⟩

end MonopoleFloer.LevelComplex
