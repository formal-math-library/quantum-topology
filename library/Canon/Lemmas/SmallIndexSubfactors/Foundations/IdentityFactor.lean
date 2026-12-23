import Canon.Lemmas.Semisimple.SchurClass
import Mathlib.CategoryTheory.Preadditive.Biproducts

/-!
# The identity of a sum of orthonormal objects

An object of a Schur class for which Parseval's identity holds with respect to an orthonormal
family has an identity that is a sum of composites through members of the family, each member
being used as often as it occurs.

## Main result

* `SmallIndexSubfactors.exists_sum_comp_eq_id`
-/

open CategoryTheory Limits Module
open CategoryTheory.ObjectProperty.IsSchurClass (finrank_hom_congr)

universe v u

namespace SmallIndexSubfactors

variable {k : Type*} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [HasBinaryBiproducts C] {K : ObjectProperty C}

/-- **The identity factors through the summands.** If `dim End Z` is the sum of the squares of
the multiplicities of an orthonormal family in `Z`, the identity of `Z` is a sum of composites
through members of the family, as many through each as its multiplicity. -/
theorem exists_sum_comp_eq_id (hK : K.IsSchurClass k) {ι : Type*}
    [Fintype ι] [DecidableEq ι] {T : ι → C} (hT : ∀ a, K (T a))
    (horth : ∀ a b, finrank k (T a ⟶ T b) = if a = b then 1 else 0) {Z : C} (hZ : K Z)
    (h : finrank k (Z ⟶ Z) = ∑ a, finrank k (T a ⟶ Z) ^ 2) :
    ∃ (n : ℕ) (idx : Fin n → ι) (f : ∀ t, Z ⟶ T (idx t)) (g : ∀ t, T (idx t) ⟶ Z),
      ∑ t, f t ≫ g t = 𝟙 Z ∧
        ∀ w : ι → ℕ, ∑ t, w (idx t) = ∑ a, finrank k (T a ⟶ Z) * w a := by
  induction hN : ∑ a, finrank k (T a ⟶ Z) generalizing Z with
  | zero =>
    have h0 : ∀ a, finrank k (T a ⟶ Z) = 0 := fun a =>
      (Finset.sum_eq_zero_iff.1 hN) a (Finset.mem_univ a)
    have hz := hK.isZero_of_finrank_end_eq_zero hZ (by simp [h, h0])
    exact ⟨0, Fin.elim0, fun t => t.elim0, fun t => t.elim0, hz.eq_of_src _ _,
      fun w => by simp [h0]⟩
  | succ N ih =>
    obtain ⟨a, ha⟩ : ∃ a, finrank k (T a ⟶ Z) ≠ 0 := by
      by_contra hcon
      simp only [not_exists, not_not] at hcon
      simp [hcon] at hN
    obtain ⟨Z', hZ', ⟨e⟩⟩ := hK.exists_iso_biprod (hT a) hZ (by rw [horth, if_pos rfl]) ha
    have hm : ∀ b, finrank k (T b ⟶ Z) = (if b = a then 1 else 0) + finrank k (T b ⟶ Z') :=
      fun b => by
        rw [finrank_hom_congr (Iso.refl (T b)) e, hK.finrank_hom_biprod (hT a) hZ' (hT b), horth]
    have hN' : ∑ b, finrank k (T b ⟶ Z') = N := by
      simp only [hm, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true] at hN
      omega
    have h' : finrank k (Z' ⟶ Z') = ∑ b, finrank k (T b ⟶ Z') ^ 2 := by
      rw [finrank_hom_congr e e, hK.finrank_biprod_hom (hT a) hZ' (hK.prop_biprod (hT a) hZ'),
        hK.finrank_hom_biprod (hT a) hZ' (hT a), hK.finrank_hom_biprod (hT a) hZ' hZ',
        horth, if_pos rfl, hK.finrank_comm hZ' (hT a)] at h
      have hsq : ∀ b, finrank k (T b ⟶ Z) ^ 2 =
          (if b = a then 1 + 2 * finrank k (T b ⟶ Z') else 0) + finrank k (T b ⟶ Z') ^ 2 :=
        fun b => by rw [hm b]; split_ifs <;> ring
      simp only [hsq, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true] at h
      omega
    obtain ⟨n, idx, f, g, hsum, hw⟩ := ih hZ' h' hN'
    refine ⟨n + 1, Fin.cons a idx,
      Fin.cons (α := fun t => Z ⟶ T (Fin.cons (α := fun _ => ι) a idx t)) (e.hom ≫ biprod.fst)
        fun t => e.hom ≫ biprod.snd ≫ f t,
      Fin.cons (α := fun t => T (Fin.cons (α := fun _ => ι) a idx t) ⟶ Z) (biprod.inl ≫ e.inv)
        fun t => g t ≫ biprod.inr ≫ e.inv, ?_, fun w => ?_⟩
    · rw [Fin.sum_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ]
      calc (e.hom ≫ biprod.fst) ≫ biprod.inl ≫ e.inv +
            ∑ t, (e.hom ≫ biprod.snd ≫ f t) ≫ g t ≫ biprod.inr ≫ e.inv
          = e.hom ≫ (biprod.fst ≫ biprod.inl +
              biprod.snd ≫ (∑ t, f t ≫ g t) ≫ biprod.inr) ≫ e.inv := by
            simp [Preadditive.add_comp, Preadditive.comp_add, Preadditive.sum_comp,
              Preadditive.comp_sum]
        _ = 𝟙 Z := by simp [hsum, biprod.total]
    · rw [Fin.sum_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ, hw, hm, add_mul, Finset.sum_add_distrib, ite_mul,
        one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true]

end SmallIndexSubfactors
