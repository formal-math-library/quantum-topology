import Mathlib.Analysis.Complex.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.LinearAlgebra.Matrix.Notation

/-!
# Five matrices with disjoint supports

A five-dimensional algebra of five-by-five matrices spanned by matrices with disjoint supports,
which contains the all-ones matrix `J` and commutes with it, is the algebra of matrices invariant
under the translations of a labelling of the five indices by `ℤ/5`.

## Main results

* `SmallIndexSubfactors.exists_equiv_zmod_of_disjoint_supports`: the labelling.
-/

open Matrix

namespace SmallIndexSubfactors

/-- Five matrices with disjoint nonempty supports whose span contains the all-ones matrix partition
the entries: there is a colouring such that the span consists of the matrices constant on each
colour. -/
theorem exists_colouring {A : Subalgebra ℂ (Matrix (Fin 5) (Fin 5) ℂ)}
    (η : Fin 5 → Matrix (Fin 5) (Fin 5) ℂ) (hmem : ∀ k, η k ∈ A)
    (hspan : ∀ M ∈ A, ∃ v : Fin 5 → ℂ, M = ∑ k, v k • η k) (hne : ∀ k, η k ≠ 0)
    (hdisj : ∀ k l g h, k ≠ l → η k g h = 0 ∨ η l g h = 0)
    (hJ : (of fun _ _ => (1 : ℂ)) ∈ A) :
    ∃ col : Fin 5 → Fin 5 → Fin 5, (∀ k, ∃ g h, col g h = k) ∧
      ∀ M, M ∈ A ↔ ∀ g h g' h', col g h = col g' h' → M g h = M g' h' := by
  classical
  obtain ⟨c, hc⟩ := hspan _ hJ
  have hone : ∀ g h, ∑ k, c k * η k g h = 1 := fun g h => by
    simpa [Matrix.sum_apply] using (congrFun (congrFun hc g) h).symm
  have hex : ∀ g h, ∃ k, η k g h ≠ 0 := fun g h => by
    by_contra hk
    push Not at hk
    simpa [hk] using hone g h
  choose col hcol using hex
  have hzero : ∀ k g h, col g h ≠ k → η k g h = 0 := fun k g h hk =>
    (hdisj (col g h) k g h hk).resolve_left (hcol g h)
  have hcval : ∀ g h, c (col g h) * η (col g h) g h = 1 := fun g h => by
    rw [← hone g h, Finset.sum_eq_single (col g h)]
    · exact fun k _ hk => by rw [hzero k g h hk.symm, mul_zero]
    · exact fun hk => absurd (Finset.mem_univ _) hk
  refine ⟨col, fun k => ?_, fun M => ⟨fun hM g h g' h' he => ?_, fun hM => ?_⟩⟩
  · by_contra hk
    push Not at hk
    exact hne k (Matrix.ext fun g h => hzero k g h (hk g h))
  · obtain ⟨v, rfl⟩ := hspan M hM
    have key : ∀ g h, (∑ k, v k • η k) g h = v (col g h) * η (col g h) g h := fun g h => by
      simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
      rw [Finset.sum_eq_single (col g h)]
      · exact fun k _ hk => by rw [hzero k g h hk.symm, mul_zero]
      · exact fun hk => absurd (Finset.mem_univ _) hk
    have hval : η (col g h) g h = η (col g h) g' h' := by
      have hg := hcval g h
      have hg' := hcval g' h'
      rw [← he] at hg'
      exact mul_left_cancel₀ (left_ne_zero_of_mul_eq_one hg) (hg.trans hg'.symm)
    rw [key, key, hval, he]
  · let f : Fin 5 → ℂ := fun k => if hk : ∃ g h, col g h = k then
      M hk.choose hk.choose_spec.choose else 0
    have hf : ∀ g h, f (col g h) = M g h := fun g h => by
      have hk : ∃ g' h', col g' h' = col g h := ⟨g, h, rfl⟩
      simp only [f, dif_pos hk]
      exact hM _ _ _ _ hk.choose_spec.choose_spec
    have hM' : M = ∑ k, (f k * c k) • η k := Matrix.ext fun g h => by
      simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
      rw [Finset.sum_eq_single (col g h), mul_assoc, hcval, mul_one, hf]
      · exact fun k _ hk => by rw [hzero k g h hk.symm, mul_zero]
      · exact fun hk => absurd (Finset.mem_univ _) hk
    rw [hM']
    exact sum_mem fun k _ => A.smul_mem (hmem k) _

/-- In a colouring whose algebra commutes with the all-ones matrix every colour meets each row
and each column exactly once. -/
theorem bijective_colouring {A : Subalgebra ℂ (Matrix (Fin 5) (Fin 5) ℂ)}
    {col : Fin 5 → Fin 5 → Fin 5} (hsurj : ∀ k, ∃ g h, col g h = k)
    (hA : ∀ M, M ∈ A ↔ ∀ g h g' h', col g h = col g' h' → M g h = M g' h')
    (hcomm : ∀ M ∈ A, M * (of fun _ _ => (1 : ℂ)) = (of fun _ _ => (1 : ℂ)) * M) :
    (∀ g, Function.Bijective (col g)) ∧ ∀ h, Function.Bijective fun g => col g h := by
  classical
  have key : ∀ k g h, (Finset.univ.filter fun x => col g x = k).card =
      (Finset.univ.filter fun x => col x h = k).card := fun k g h => by
    have hM : (of fun a b => if col a b = k then (1 : ℂ) else 0) ∈ A :=
      (hA _).2 fun a b a' b' he => by simp only [Matrix.of_apply, he]
    have := congrFun (congrFun (hcomm _ hM) g) h
    simp only [Matrix.mul_apply, Matrix.of_apply, mul_one, one_mul, Finset.sum_boole] at this
    exact_mod_cast this
  refine ⟨fun g => Finite.surjective_iff_bijective.1 fun k => ?_,
    fun h => Finite.surjective_iff_bijective.1 fun k => ?_⟩
  · obtain ⟨a, b, hab⟩ := hsurj k
    have hpos : 0 < (Finset.univ.filter fun x => col x b = k).card :=
      Finset.card_pos.2 ⟨a, by simp [hab]⟩
    rw [← key k g b] at hpos
    obtain ⟨x, hx⟩ := Finset.card_pos.1 hpos
    exact ⟨x, (Finset.mem_filter.1 hx).2⟩
  · obtain ⟨a, b, hab⟩ := hsurj k
    have hpos : 0 < (Finset.univ.filter fun x => col a x = k).card :=
      Finset.card_pos.2 ⟨b, by simp [hab]⟩
    rw [key k a h] at hpos
    obtain ⟨x, hx⟩ := Finset.card_pos.1 hpos
    exact ⟨x, (Finset.mem_filter.1 hx).2⟩

/-- **The translations.** An algebra spanned by five matrices with disjoint supports, containing
the all-ones matrix and commuting with it, consists of the matrices invariant under the
translations of some labelling of the indices by `ℤ/5`; the label `0` can be prescribed. -/
theorem exists_equiv_zmod_of_disjoint_supports {A : Subalgebra ℂ (Matrix (Fin 5) (Fin 5) ℂ)}
    (η : Fin 5 → Matrix (Fin 5) (Fin 5) ℂ) (hmem : ∀ k, η k ∈ A)
    (hspan : ∀ M ∈ A, ∃ v : Fin 5 → ℂ, M = ∑ k, v k • η k) (hne : ∀ k, η k ≠ 0)
    (hdisj : ∀ k l g h, k ≠ l → η k g h = 0 ∨ η l g h = 0)
    (hJ : (of fun _ _ => (1 : ℂ)) ∈ A)
    (hcomm : ∀ M ∈ A, M * (of fun _ _ => (1 : ℂ)) = (of fun _ _ => (1 : ℂ)) * M) (g₀ : Fin 5) :
    ∃ e : ZMod 5 ≃ Fin 5, e 0 = g₀ ∧
      ∀ M, M ∈ A ↔ ∀ a b k, M (e (a + k)) (e (b + k)) = M (e a) (e b) := by
  classical
  obtain ⟨col, hsurj, hA⟩ := exists_colouring η hmem hspan hne hdisj hJ
  obtain ⟨hrow, hcolumn⟩ := bijective_colouring hsurj hA hcomm
  -- the permutation of a colour
  choose σ hσ using fun k g => (hrow g).2 k
  have hσ' : ∀ k g h, col g h = k ↔ h = σ k g := fun k g h =>
    ⟨fun he => (hrow g).1 (he.trans (hσ k g).symm), fun he => by rw [he, hσ]⟩
  have hσinj : ∀ k, Function.Injective (σ k) := fun k a b he => by
    refine (hcolumn (σ k a)).1 ?_
    change col a (σ k a) = col b (σ k a)
    rw [hσ, he, hσ]
  let P : Fin 5 → Equiv.Perm (Fin 5) := fun k =>
    Equiv.ofBijective (σ k) (Finite.injective_iff_bijective.1 (hσinj k))
  have hP : ∀ k g, P k g = σ k g := fun _ _ => rfl
  have hdet : ∀ k l g, P k g = P l g → k = l := fun k l g he => by
    rw [← hσ k g, ← hσ l g, ← hP, ← hP, he]
  -- the product of two colours is a colour
  have hprod : ∀ a b, ∃ c, P b * P a = P c := fun a b => by
    have hInd : ∀ k, (of fun g h => if col g h = k then (1 : ℂ) else 0) ∈ A := fun k =>
      (hA _).2 fun g h g' h' he => by simp only [Matrix.of_apply, he]
    have hmul := (hA _).1 (A.mul_mem (hInd a) (hInd b))
    have hval : ∀ g h, ((of fun g h => if col g h = a then (1 : ℂ) else 0) *
        (of fun g h => if col g h = b then (1 : ℂ) else 0) : Matrix (Fin 5) (Fin 5) ℂ) g h =
          if h = σ b (σ a g) then 1 else 0 := fun g h => by
      simp only [Matrix.mul_apply, Matrix.of_apply, hσ', ite_mul, one_mul, zero_mul,
        Finset.sum_ite_eq', Finset.mem_univ, if_true]
    refine ⟨col g₀ (σ b (σ a g₀)), Equiv.ext fun g => ?_⟩
    have h1 := hmul g₀ (σ b (σ a g₀)) g (σ (col g₀ (σ b (σ a g₀))) g) (hσ _ g).symm
    rw [hval, hval, if_pos rfl] at h1
    by_contra hne'
    rw [if_neg fun h2 => hne' h2.symm] at h1
    exact one_ne_zero h1
  -- the colour of the diagonal
  have hdiag : ∀ g, σ (col g₀ g₀) g = g := fun g => by
    have h1 := (hA 1).1 A.one_mem g₀ g₀ g (σ (col g₀ g₀) g) (hσ _ g).symm
    rw [Matrix.one_apply_eq] at h1
    by_contra hne'
    rw [Matrix.one_apply_ne (Ne.symm hne')] at h1
    exact one_ne_zero h1
  let H : Submonoid (Equiv.Perm (Fin 5)) :=
    { carrier := Set.range P
      one_mem' := ⟨col g₀ g₀, Equiv.ext fun g => hdiag g⟩
      mul_mem' := by
        rintro _ _ ⟨b, rfl⟩ ⟨a, rfl⟩
        obtain ⟨c, hc⟩ := hprod a b
        exact ⟨c, hc.symm⟩ }
  let K : Subgroup (Equiv.Perm (Fin 5)) :=
    { H with
      inv_mem' := fun {x} hx => by
        have hx1 : x ^ (orderOf x - 1) * x = 1 := by
          rw [← pow_succ, Nat.sub_add_cancel (orderOf_pos x), pow_orderOf_eq_one]
        rw [inv_eq_of_mul_eq_one_left hx1]
        exact H.pow_mem hx _ }
  have hPinj : Function.Injective P := fun k l he => hdet k l g₀ (by rw [he])
  have hcard : Nat.card K = 5 := by
    change Nat.card (Set.range P) = 5
    rw [Nat.card_range_of_injective hPinj, Nat.card_eq_fintype_card, Fintype.card_fin]
  obtain ⟨k₁, hk₁⟩ := exists_ne (col g₀ g₀)
  set τ := P k₁ with hτ
  have hτK : ∀ n : ℕ, τ ^ n ∈ K := fun n => pow_mem (show τ ∈ K from ⟨k₁, rfl⟩) n
  have hτ5 : τ ^ 5 = 1 := by
    have := pow_card_eq_one' (x := (⟨τ, ⟨k₁, rfl⟩⟩ : K))
    rw [hcard] at this
    exact congrArg Subtype.val this
  have hτord : orderOf τ = 5 := by
    have := Fact.mk Nat.prime_five
    refine orderOf_eq_prime hτ5 fun h1 => hk₁ (hdet _ _ g₀ ?_)
    rw [← hτ, h1, hP, hdiag]
    rfl
  have hinj : Function.Injective fun a : ZMod 5 => (τ ^ a.val) g₀ := fun a b he => by
    obtain ⟨ka, hka⟩ := hτK a.val
    obtain ⟨kb, hkb⟩ := hτK b.val
    have he' : (τ ^ a.val) g₀ = (τ ^ b.val) g₀ := he
    rw [← hka, ← hkb] at he'
    have h5 : τ ^ a.val = τ ^ b.val := by rw [← hka, ← hkb, hdet _ _ _ he']
    refine ZMod.val_injective 5 (pow_injOn_Iio_orderOf ?_ ?_ h5)
    · rw [hτord]; exact a.val_lt
    · rw [hτord]; exact b.val_lt
  let e : ZMod 5 ≃ Fin 5 := Equiv.ofBijective _
    ((Fintype.bijective_iff_injective_and_card _).2 ⟨hinj, by simp⟩)
  have he : ∀ a, e a = (τ ^ a.val) g₀ := fun _ => rfl
  have hstep : ∀ a d : ZMod 5, e (a + d) = (τ ^ d.val) (e a) := fun a d => by
    rw [he, he, ← Equiv.Perm.mul_apply, ← pow_add, ← pow_mod_orderOf τ (d.val + a.val), hτord,
      ZMod.val_add, Nat.add_comm d.val]
  choose kk hkk using fun d : ZMod 5 => hτK d.val
  have hcolval : ∀ a b : ZMod 5, col (e a) (e b) = kk (b - a) := fun a b => by
    rw [hσ', ← hP, hkk, ← hstep, add_sub_cancel]
  refine ⟨e, by rw [he, ZMod.val_zero, pow_zero]; rfl,
    fun M => ⟨fun hM a b k => ?_, fun hM => ?_⟩⟩
  · exact (hA M).1 hM _ _ _ _ (by rw [hcolval, hcolval, add_sub_add_right_eq_sub])
  refine (hA M).2 fun g h g' h' hgh => ?_
  obtain ⟨a, rfl⟩ := e.surjective g
  obtain ⟨b, rfl⟩ := e.surjective h
  obtain ⟨a', rfl⟩ := e.surjective g'
  obtain ⟨b', rfl⟩ := e.surjective h'
  rw [hcolval, hcolval] at hgh
  have hkinj : Function.Injective kk := fun x y hxy => by
    refine add_left_cancel (a := (0 : ZMod 5)) (e.injective ?_)
    rw [hstep, hstep, ← hkk, ← hkk, hxy]
  have hd := hkinj hgh
  have := hM a b (a' - a)
  rw [add_sub_cancel, show b + (a' - a) = b' by rw [← sub_eq_zero]; linear_combination hd] at this
  exact this.symm

end SmallIndexSubfactors
