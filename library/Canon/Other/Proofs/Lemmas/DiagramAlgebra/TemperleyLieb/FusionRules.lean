import Canon.Other.Proofs.Lemmas.Category.Split.Multiplicity
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.TemperleyLieb.ClebschGordan
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.TemperleyLieb.RootOfUnity
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.TemperleyLieb.Semisimplification

/-!
# Multiplicities in the semisimplification at a root of unity

When the first vanishing Chebyshev value has index `k + 1`, the object of `a` strands tensored
with that of `b` strands contains the object of `c` strands as prescribed by the truncated
Clebsch–Gordan rule: recursion on `b` through the decomposition next to one strand.
-/

noncomputable section

universe u

namespace Canon.TL

open CategoryTheory CategoryTheory.Idempotents Module Polynomial MonoidalCategory

section Functor

variable {R : Type u} [CommRing R] {δ : R}

instance (Q : Karoubi (Mat_ (TLCat δ))) : (tensorRight Q).Additive where
  map_add {_ _} f g := Karoubi.hom_ext _ _ (Mat_.hom_ext _ _ fun i j =>
    add_tensorHom (f.f i.1 j.1) (g.f i.1 j.1) (Q.p i.2 j.2))

instance (Q : Karoubi (Mat_ (TLCat δ))) : (tensorRight Q).Linear R where
  map_smul f r := Karoubi.hom_ext _ _ (Mat_.hom_ext _ _ fun i j =>
    smul_tensorHom (f.f i.1 j.1) (Q.p i.2 j.2) r)

instance (Q : Karoubi (Mat_ (TLCat δ))) :
    (tensorRight ((semisimplificationFunctor δ).obj Q)).Additive where
  map_add {X Y} f g := by
    obtain ⟨f, rfl⟩ := (semisimplificationFunctor δ).map_surjective (X := X.as) (Y := Y.as) f
    obtain ⟨g, rfl⟩ := (semisimplificationFunctor δ).map_surjective (X := X.as) (Y := Y.as) g
    exact (congrArg _ (Functor.map_add _).symm).trans
      ((tensorRight Q ⋙ semisimplificationFunctor δ).map_add (f := f) (g := g))

instance (Q : Karoubi (Mat_ (TLCat δ))) :
    (tensorRight ((semisimplificationFunctor δ).obj Q)).Linear R where
  map_smul {X Y} f r := by
    obtain ⟨f, rfl⟩ := (semisimplificationFunctor δ).map_surjective (X := X.as) (Y := Y.as) f
    exact (congrArg _ (Functor.map_smul _ r f).symm).trans
      ((tensorRight Q ⋙ semisimplificationFunctor δ).map_smul r f)

/-- Maps into the product of two images are those into the image of the product. -/
theorem finrank_hom_imageFunctor_tensor {K : Type u} [Field K] {δ : K}
    (Z : Semisimplification δ) (X Y : Karoubi (TLCat δ)) :
    finrank K (Z ⟶ (imageFunctor δ).obj X ⊗ (imageFunctor δ).obj Y) =
      finrank K (Z ⟶ (imageFunctor δ).obj (X ⊗ Y)) :=
  (Linear.homCongr K (Iso.refl Z) (tensorIso X Y)).finrank_eq

end Functor

/-- The truncated Clebsch–Gordan rule: whether the colour `c` occurs in the product of the colours
`a` and `b` at level `k`, as a number. -/
def truncatedCG (k a b c : ℕ) : ℕ :=
  if a ≤ b + c ∧ b ≤ a + c ∧ c ≤ a + b ∧ a + b + c ≤ 2 * k ∧ (a + b + c) % 2 = 0 then 1 else 0

/-- The truncated Clebsch–Gordan coefficients satisfy the recursion of tensoring with the
two-dimensional simple object. -/
theorem truncatedCG_recursion {k a b c : ℕ} (ha : a ≤ k) (hb : b + 2 ≤ k) (hc : c ≤ k) :
    truncatedCG k a b c + truncatedCG k a (b + 2) c =
      (if c + 1 ≤ k then truncatedCG k a (b + 1) (c + 1) else 0) +
        (if 1 ≤ c then truncatedCG k a (b + 1) (c - 1) else 0) := by
  unfold truncatedCG
  split_ifs <;> omega

/-- Summing a function against the indicator of the neighbours of `c` gives its values at the
neighbours inside the range. -/
theorem sum_mul_adjacent {k c : ℕ} (hc : c ≤ k) (g : ℕ → ℕ) :
    ∑ d : Fin (k + 1), g d * (if c + 1 = d ∨ c = (d : ℕ) + 1 then 1 else 0) =
      (if c + 1 ≤ k then g (c + 1) else 0) + (if 1 ≤ c then g (c - 1) else 0) := by
  have key : ∀ n, ∑ d ∈ Finset.range n, g d * (if c + 1 = d ∨ c = d + 1 then 1 else 0) =
      (if c + 1 < n then g (c + 1) else 0) + (if 1 ≤ c ∧ c - 1 < n then g (c - 1) else 0) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, ih]
      rcases Nat.lt_trichotomy n (c + 1) with h | rfl | h
      · by_cases h' : c = n + 1
        · subst h'
          simp [show ¬(n + 1 + 1 < n) by omega, show ¬(n + 1 + 1 < n + 1) by omega]
        · split_ifs <;> omega
      · split_ifs <;> omega
      · split_ifs <;> omega
  rw [Fin.sum_univ_eq_sum_range fun d => g d * (if c + 1 = d ∨ c = d + 1 then 1 else 0), key]
  congr 1 <;> exact if_congr (by omega) rfl rfl

variable {K : Type u} [Field K] {δ : K} {k : ℕ}

variable (hu : ∀ j : ℕ, 1 ≤ j → j < k + 1 → (Chebyshev.S K j).eval δ ≠ 0)
  (h0 : (Chebyshev.S K (k + 1 : ℕ)).eval δ = 0) {P : ℕ → Karoubi (TLCat δ)}
  (hP : ∀ (j : ℕ) (hj : j ≤ k + 1), P j = idempotentObj (jonesWenzl δ j)
    (isJonesWenzl_jonesWenzl_of_le hu hj).isIdempotentElem)
include hu h0 hP

/-- The objects of `0, …, k` strands form a splitting family of the semisimplification. -/
theorem isSplittingFamily_semisimplification_jonesWenzl :
    IsSplittingFamily K fun j : Fin (k + 1) => (imageFunctor δ).obj (P j) := by
  convert (isSplittingIdempotents_jonesWenzl hu h0).isSplittingFamily_semisimplification
    (fun j => (isJonesWenzl_jonesWenzl_of_le hu j.isLt.le).isIdempotentElem) using 2
  rename_i j
  rw [hP j j.isLt.le]

/-- Multiplicities in a single object. -/
theorem finrank_hom_jonesWenzl {j c : ℕ} (hj : j ≤ k + 1) (hc : c ≤ k) :
    finrank K ((imageFunctor δ).obj (P c) ⟶ (imageFunctor δ).obj (P j)) =
      if c = j then 1 else 0 := by
  have fam := isSplittingFamily_semisimplification_jonesWenzl hu h0 hP
  rcases Nat.lt_or_eq_of_le hj with hlt | rfl
  · split_ifs with h
    · subst h
      exact fam.finrank_end_eq_one ⟨c, hlt⟩
    · have : Subsingleton
          ((imageFunctor δ).obj (P c) ⟶ (imageFunctor δ).obj (P j)) :=
        subsingleton_of_forall_eq 0 (fam.eq_zero ⟨c, Nat.lt_succ_of_le hc⟩ ⟨j, hlt⟩
          fun e => h (congrArg Fin.val e))
      exact Module.finrank_zero_of_subsingleton
  · rw [if_neg (by omega)]
    have hz : 𝟙 ((imageFunctor δ).obj (P (k + 1))) = 0 := by
      rw [hP _ le_rfl, ← CategoryTheory.Functor.map_id, imageFunctor_map_eq_zero_iff]
      exact isNegligible_jonesWenzl hu h0
    have : Subsingleton ((imageFunctor δ).obj (P c) ⟶
        (imageFunctor δ).obj (P (k + 1))) :=
      subsingleton_of_forall_eq 0 fun f => by rw [← Category.comp_id f, hz, Limits.comp_zero]
    exact Module.finrank_zero_of_subsingleton

omit h0 in
/-- The decomposition of an object next to one strand. -/
theorem exists_decomposition_jonesWenzl (hk : 1 ≤ k) {b : ℕ} (hb : b + 1 ≤ k) :
    ∃ (p₀ : (P (b + 1) ⊗ P 1) ⟶ P b) (i₀ : P b ⟶ (P (b + 1) ⊗ P 1))
      (p₂ : (P (b + 1) ⊗ P 1) ⟶ P (b + 2))
      (i₂ : P (b + 2) ⟶ (P (b + 1) ⊗ P 1)),
      p₀ ≫ i₀ + p₂ ≫ i₂ = 𝟙 _ ∧ i₀ ≫ p₀ = 𝟙 _ ∧ i₂ ≫ p₂ = 𝟙 _ ∧ i₀ ≫ p₂ = 0 ∧ i₂ ≫ p₀ = 0 := by
  rw [hP (b + 1) (by omega), hP 1 (by omega), hP b (by omega), hP (b + 2) (by omega)]
  have hsplit := isSplitFamily_jonesWenzlFamily (δ := δ) (n := b + 2)
    fun l h1 h2 => (hu l h1 (by omega)).isUnit
  have hun : ∀ n ≤ k + 1, ∀ l, 1 ≤ l → l < n → IsUnit ((Chebyshev.S K l).eval δ) :=
    fun n hn l h1 h2 => (hu l h1 (by omega)).isUnit
  refine exists_decomposition_tensorObj_one _ _ _
    (isJonesWenzl_jonesWenzl_of_le hu (by omega : b ≤ k + 1))
    (isJonesWenzl_jonesWenzl_of_le hu (by omega : b + 1 ≤ k + 1))
    (isJonesWenzl_jonesWenzl_of_le hu (by omega : b + 2 ≤ k + 1))
    (closureTrace_jonesWenzl_ne_zero hu (by omega))
    (fun x => hsplit.orth ⟨b, by omega⟩ ⟨b + 2, by omega⟩ (by simp [Fin.ext_iff]) x)
    (fun x => hsplit.orth ⟨b + 2, by omega⟩ ⟨b, by omega⟩ (by simp [Fin.ext_iff]) x) ?_
  rw [asHom_jonesWenzl_add_two, closureTrace_jonesWenzl b (hun b (by omega)),
    closureTrace_jonesWenzl (b + 1) (hun (b + 1) (by omega)), Ring.inverse_eq_inv', div_eq_mul_inv]

/-- Maps into an image of an object next to one strand. -/
theorem finrank_hom_map_tensorObj_one (hk : 1 ≤ k) (H : Karoubi (TLCat δ) ⥤ Semisimplification δ)
    [H.Additive] [H.Linear K] {c : ℕ} (hc : c ≤ k) {b : ℕ} (hb : b + 1 ≤ k) :
    finrank K ((imageFunctor δ).obj (P c) ⟶ H.obj (P (b + 1) ⊗ P 1)) =
      finrank K ((imageFunctor δ).obj (P c) ⟶ H.obj (P b)) +
        finrank K ((imageFunctor δ).obj (P c) ⟶ H.obj (P (b + 2))) := by
  have fam := isSplittingFamily_semisimplification_jonesWenzl hu h0 hP
  have := fam.finite_hom ⟨c, Nat.lt_succ_of_le hc⟩ (H.obj (P b))
  have := fam.finite_hom ⟨c, Nat.lt_succ_of_le hc⟩ (H.obj (P (b + 2)))
  obtain ⟨p₀, i₀, p₂, i₂, h₁, h₂, h₃, h₄, h₅⟩ := exists_decomposition_jonesWenzl hu hP hk hb
  exact finrank_hom_map_of_decomposition H h₁ h₂ h₃ h₄ h₅

/-- Multiplicities in an object next to one strand. -/
theorem finrank_hom_tensor_one (hk : 1 ≤ k) {c d : ℕ} (hc : c ≤ k) (hd : d ≤ k) :
    finrank K ((imageFunctor δ).obj (P c) ⟶
        (imageFunctor δ).obj (P d ⊗ P 1)) =
      if c + 1 = d ∨ c = d + 1 then 1 else 0 := by
  cases d with
  | zero =>
    have e : (P 0 ⊗ P 1) = P 1 := by
      rw [hP 0 (by omega), hP 1 (by omega)]
      refine Karoubi.ext rfl ?_
      show tensorHom δ (𝟙 (TLCat.of δ 0)) (𝟙 (TLCat.of δ 1)) ≫ eqToHom _ = eqToHom _ ≫ 𝟙 _
      rw [tensorHom_id_id, Category.id_comp]
      exact (Category.comp_id _).symm
    rw [e, finrank_hom_jonesWenzl hu h0 hP (by omega) hc]
    exact if_congr (by omega) rfl rfl
  | succ b =>
    rw [finrank_hom_map_tensorObj_one hu h0 hP hk _ hc hd,
      finrank_hom_jonesWenzl hu h0 hP (by omega) hc, finrank_hom_jonesWenzl hu h0 hP (by omega) hc]
    split_ifs <;> omega

/-- The multiplicities follow the truncated Clebsch–Gordan rule. -/
theorem finrank_hom_tensor (hk : 1 ≤ k) {a : ℕ} (ha : a ≤ k) : ∀ b ≤ k, ∀ c ≤ k,
    finrank K ((imageFunctor δ).obj (P c) ⟶
        (imageFunctor δ).obj (P a ⊗ P b)) = truncatedCG k a b c := by
  have fam := isSplittingFamily_semisimplification_jonesWenzl hu h0 hP
  intro b
  induction b using Nat.strong_induction_on with
  | _ b ih =>
    intro hb c hc
    match b, ih, hb with
    | 0, _, _ =>
      have e : (P a ⊗ P 0) = P a := by
        rw [hP 0 (by omega), hP a (by omega)]
        refine Karoubi.ext rfl ?_
        show tensorHom δ (jonesWenzl δ a).asHom (𝟙 (TLCat.of δ 0)) ≫ eqToHom _ =
          eqToHom _ ≫ (jonesWenzl δ a).asHom
        rw [tensorHom_id_zero]
        exact (Category.comp_id _).trans (Category.id_comp _).symm
      rw [e, finrank_hom_jonesWenzl hu h0 hP (by omega) hc, truncatedCG]
      split_ifs <;> omega
    | 1, _, _ =>
      rw [finrank_hom_tensor_one hu h0 hP hk hc ha, truncatedCG]
      split_ifs <;> omega
    | b + 2, ih, hb =>
      have hleft := finrank_hom_map_tensorObj_one hu h0 hP hk
        (tensorLeft (P a) ⋙ imageFunctor δ) hc (b := b) (by omega)
      have hassoc : finrank K ((imageFunctor δ).obj (P c) ⟶
            (imageFunctor δ).obj ((P a ⊗ P (b + 1)) ⊗ P 1)) =
          finrank K ((imageFunctor δ).obj (P c) ⟶
            (imageFunctor δ).obj (P a ⊗ P (b + 1) ⊗ P 1)) :=
        (Linear.homCongr K (Iso.refl _)
          ((imageFunctor δ).mapIso (α_ _ _ _))).finrank_eq
      have hright := fam.finrank_hom_map
        (tensorRight ((semisimplificationFunctor δ).obj ((karoubiEmbedding δ).obj (P 1))))
        (Z := (imageFunctor δ).obj (P c))
        (fun d => fam.finite_hom ⟨c, Nat.lt_succ_of_le hc⟩ _)
        ((imageFunctor δ).obj (P a ⊗ P (b + 1)))
      have hsum : finrank K ((imageFunctor δ).obj (P c) ⟶
            (imageFunctor δ).obj ((P a ⊗ P (b + 1)) ⊗ P 1)) =
          (if c + 1 ≤ k then truncatedCG k a (b + 1) (c + 1) else 0) +
            (if 1 ≤ c then truncatedCG k a (b + 1) (c - 1) else 0) := by
        refine ((finrank_hom_imageFunctor_tensor _ _ _).symm.trans
          (hright.trans (Finset.sum_congr rfl fun d _ => ?_))).trans
          (sum_mul_adjacent hc fun d => truncatedCG k a (b + 1) d)
        exact congrArg₂ (· * ·) (ih (b + 1) (by omega) (by omega) d (Nat.le_of_lt_succ d.isLt))
          ((finrank_hom_imageFunctor_tensor _ _ _).trans
            (finrank_hom_tensor_one hu h0 hP hk hc (Nat.le_of_lt_succ d.isLt)))
      have key : truncatedCG k a b c + finrank K ((imageFunctor δ).obj (P c) ⟶
            (imageFunctor δ).obj (P a ⊗ P (b + 2))) =
          truncatedCG k a b c + truncatedCG k a (b + 2) c := by
        rw [truncatedCG_recursion ha hb hc, ← hsum, hassoc, ← ih b (by omega) (by omega) c hc]
        exact hleft.symm
      exact Nat.add_left_cancel key

end Canon.TL

end
