/-
A functor from the spider of SL_n webs is full if it is full on powers of 1⁺.
-/
import Canon.Lemmas.CategoryTheory.Monoidal.SurjectiveOfRetracts
import Canon.Lemmas.WebCategory.CKM.Strands
import Canon.Lemmas.WebCategory.CKM.Words

/-!
# Fullness from powers of `1⁺`

A linear monoidal functor from the spider that is surjective on the endomorphisms of every power
of `1⁺`, and whose values on two powers that are not congruent modulo `n` have no morphisms
between them, is full.

* `Skein.CKM.full_of_ones`: this statement.
-/

universe u v' u'

open CategoryTheory MonoidalCategory Skein Skein.PlanarWebSignature Skein.PlanarWebCategory

namespace Skein.CKM

variable {n : ℕ} {K : Type u} [Field K] (v : Kˣ) (hn : 1 < n) (hv : ∀ i : ℤ, v ^ i = 1 → i = 0)
  {D : Type u'} [Category.{v'} D] [Preadditive D] [Linear K D] [MonoidalCategory D]
  [MonoidalPreadditive D] [MonoidalLinear K D]
  (F : Spider n v ⥤ D) [F.Additive] [F.Linear K] [F.Monoidal]

include hn hv in
/-- A linear monoidal functor is full when it is full on the powers of `1⁺`. -/
theorem full_of_ones
    (hend : ∀ m, Function.Surjective
      (F.map : ((⟨ones hn m⟩ : Spider n v) ⟶ ⟨ones hn m⟩) → _))
    (hzero : ∀ a b : ℕ, ¬(n : ℤ) ∣ (a : ℤ) - b →
      ∀ g : F.obj (⟨ones hn a⟩ : Spider n v) ⟶ F.obj ⟨ones hn b⟩, g = 0) :
    F.Full := by
  have hend' : ∀ {X Y : Spider n v} (N : ℕ), X = ⟨ones hn N⟩ → Y = ⟨ones hn N⟩ →
      Function.Surjective (F.map : (X ⟶ Y) → _) := by
    rintro X Y N rfl rfl
    exact hend N
  have hones : ∀ a b, Function.Surjective
      (F.map : ((⟨ones hn a⟩ : Spider n v) ⟶ ⟨ones hn b⟩) → _) := by
    intro a b g
    by_cases hab : (n : ℤ) ∣ (a : ℤ) - b
    swap
    · exact ⟨0, by rw [hzero a b hab g]; exact F.map_zero _ _⟩
    obtain ⟨e, he⟩ := hab
    obtain ⟨i, l, hil⟩ : ∃ i l : ℕ, n * l + a = n * i + b := by
      rcases le_total 0 e with h | h
      · obtain ⟨d, rfl⟩ := Int.eq_ofNat_of_zero_le h
        exact ⟨d, 0, by zify; linarith⟩
      · obtain ⟨d, hd⟩ := Int.eq_ofNat_of_zero_le (neg_nonneg.2 h)
        obtain rfl : e = -(d : ℤ) := by omega
        exact ⟨0, d, by zify; linarith⟩
    let d := detData v hn hv
    refine map_surjective_of_unit_retracts F (P := ⟨ones hn (d.size l)⟩)
      (Q := ⟨ones hn (d.size i)⟩) (u := (d.powC l :)) (u' := (d.powD l :)) (w := (d.powC i :))
      (w' := (d.powD i :)) (pow_ne_zero l d.c_ne_zero) (pow_ne_zero i d.c_ne_zero)
      (d.comp_powD_powC l) (d.comp_powD_powC i) (hend' (n * l + a) ?_ ?_) g
    · exact congrArg PlanarWebCategory.mk
        ((ones_add hn _ a).symm.trans (by rw [d.size_eq]; rfl))
    · exact congrArg PlanarWebCategory.mk
        ((ones_add hn _ b).symm.trans (by rw [d.size_eq, hil]; rfl))
  refine ⟨fun {X Y} g => ?_⟩
  obtain ⟨r, hr, hX⟩ := exists_toWord_fromWord v hn hv X.word
  obtain ⟨s, hs, hY⟩ := exists_toWord_fromWord v hn hv Y.word
  exact map_surjective_of_retracts F (A := ⟨ones hn (wordCount X.word)⟩)
    (B := ⟨ones hn (wordCount Y.word)⟩) (i := homMk _ (toWord_mem hn X.word))
    (r := homMk _ (fromWord_mem hn X.word)) (j := homMk _ (toWord_mem hn Y.word))
    (s := homMk _ (fromWord_mem hn Y.word)) hr hs hX.mk_eq hY.mk_eq (hones _ _) g

end Skein.CKM
