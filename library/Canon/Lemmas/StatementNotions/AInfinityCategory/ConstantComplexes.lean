/-
A∞ categories whose complexes of morphisms do not depend on the interval.
-/
import Canon.Lemmas.StatementNotions.AInfinityCategory.Category
import Canon.Lemmas.StatementNotions.OneBall.Affine

/-!
# A∞ `1`-categories whose complexes do not depend on the interval

Composition commutes with the homeomorphisms of intervals, and these can move an inner point of an
interval to any other.  So if the complexes of morphisms do not depend on the interval, then neither
do the composition and the product morphisms, and the A∞ `1`-category is a differential graded
category whose identities are strictly idempotent, and identities up to homotopy.

## Main results

* `PLBlob.OneBall.exists_hom_apply_eq`: moving an inner point.
* `PLBlob.GluingMap.eq_of_isNatural_const`: natural gluing maps on constant functors.
* `PLBlob.AInfinityCategory.exists_eq_const`: the differential graded category.
-/

open CategoryTheory MonoidalCategory Set

universe w v u

noncomputable section

namespace PLBlob

/-- There is a homeomorphism of two intervals that carries a given inner point to a given inner
point. -/
theorem OneBall.exists_hom_apply_eq {a b c a' b' c' : ℝ} (hab : a < b) (hbc : b < c)
    (hab' : a' < b') (hbc' : b' < c') : ∃ h : OneBall.mk (hab.trans hbc) ⟶ .mk (hab'.trans hbc'),
      (h.1 ⟨b, hab.le, hbc.le⟩ : ℝ) = b' := by
  let s := (b' - a') / (b - a)
  let t := (c' - b') / (c - b)
  have hs : 0 < s := div_pos (sub_pos.2 hab') (sub_pos.2 hab)
  have ht : 0 < t := div_pos (sub_pos.2 hbc') (sub_pos.2 hbc)
  have hs' : s * (a - b) = a' - b' := by
    linarith [div_mul_cancel₀ (b' - a') (sub_pos.2 hab).ne']
  have ht' : t * (c - b) = c' - b' := div_mul_cancel₀ _ (sub_pos.2 hbc).ne'
  let p (r : ℝ) (x : Icc a c) : (univ : Set ℝ) := ⟨r * (x - b) + b', mem_univ _⟩
  have hp (r : ℝ) : IsPL (p r) :=
    isPL_of_affine (by fun_prop) (r • (AffineMap.id ℝ ℝ - AffineMap.const ℝ ℝ b) +
      AffineMap.const ℝ ℝ b') fun x => by simp [p]
  let f (x : ℝ) : ℝ := min (s * (x - b)) 0 + max (t * (x - b)) 0 + b'
  have hf (x : ℝ) : x ≤ b ∧ f x = s * (x - b) + b' ∨ b ≤ x ∧ f x = t * (x - b) + b' := by
    obtain h | h := le_total x b
    · exact .inl ⟨h, by simp [f, min_eq_left (mul_nonpos_of_nonneg_of_nonpos hs.le (sub_nonpos.2 h)),
        max_eq_right (mul_nonpos_of_nonneg_of_nonpos ht.le (sub_nonpos.2 h))]⟩
    · exact .inr ⟨h, by simp [f, min_eq_right (mul_nonneg hs.le (sub_nonneg.2 h)),
        max_eq_left (mul_nonneg ht.le (sub_nonneg.2 h))]⟩
  have hm : StrictMono f := fun x y hxy => by
    obtain ⟨h, e⟩ | ⟨h, e⟩ := hf x <;> obtain ⟨h', e'⟩ | ⟨h', e'⟩ := hf y <;> rw [e, e']
    · nlinarith
    · obtain rfl | h := h.eq_or_lt
      · nlinarith
      · nlinarith [mul_pos hs (sub_pos.2 h), mul_nonneg ht.le (sub_nonneg.2 h')]
    · linarith
    · nlinarith
  have ha : f a = a' := by
    obtain ⟨h, e⟩ | ⟨h, e⟩ := hf a <;> linarith
  have hc : f c = c' := by
    obtain ⟨h, e⟩ | ⟨h, e⟩ := hf c <;> linarith
  obtain ⟨h, hh⟩ := OneBall.exists_hom (hab.trans hbc) (hab'.trans hbc')
    (fun x => ⟨f x, ha.symm.trans_le (hm.monotone x.2.1), (hm.monotone x.2.2).trans_eq hc⟩)
    (.of_eq_or (hp s) (hp t) (by fun_prop) fun x => (hf x).imp And.right And.right)
    (fun _ _ h => hm h) ha hc
  exact ⟨h, (congrArg Subtype.val (hh _)).trans (by simp [f])⟩

/-- Natural gluing maps on constant functors do not depend on the intervals. -/
theorem GluingMap.eq_of_isNatural_const {C : Type u} [Category.{v} C] [MonoidalCategory C]
    {F G H : C} {m : GluingMap ((Functor.const OneBall).obj F) ((Functor.const OneBall).obj G)
      ((Functor.const OneBall).obj H)} (hm : m.IsNatural) {a b c a' b' c' : ℝ} (hab : a < b)
    (hbc : b < c) (hab' : a' < b') (hbc' : b' < c') : m hab hbc = m hab' hbc' := by
  obtain ⟨h, hh⟩ := OneBall.exists_hom_apply_eq hab hbc hab' hbc'
  obtain ⟨f, g, hf, hg⟩ := OneBall.exists_restrict hab hbc hab' hbc' h hh
  exact (Category.comp_id _).symm.trans ((hm hab hbc hab' hbc' f g h hf hg).trans (by simp))

/-- **An A∞ `1`-category whose complexes do not depend on the interval is a differential graded
category**: composition and product morphisms do not depend on the intervals either, composition is
strictly associative, and the product morphisms are strictly idempotent and identities up to
homotopy. -/
theorem AInfinityCategory.exists_eq_const {K : Type w} [CommRing K] {Obj : Type}
    {C : Obj → Obj → ChainComplex (ModuleCat.{w} K) ℕ}
    (A : AInfinityCategory fun x y => (Functor.const OneBall).obj (C x y)) :
    ∃ (comp : ∀ x y z, C x y ⊗ C y z ⟶ C x z) (one : ∀ x, 𝟙_ _ ⟶ C x x),
      (A.comp = fun x y z _ _ _ _ _ => comp x y z) ∧ (A.product = fun x _ => one x) ∧
        (∀ x y z t, comp x y z ▷ _ ≫ comp x z t =
          (α_ _ _ _).hom ≫ _ ◁ comp y z t ≫ comp x y t) ∧
        (∀ x, (λ_ _).inv ≫ (one x ⊗ₘ one x) ≫ comp x x x = one x) ∧
        (∀ x y, Nonempty (Homotopy ((λ_ _).inv ≫ one x ▷ _ ≫ comp x x y) (𝟙 _))) ∧
        ∀ x y, Nonempty (Homotopy ((ρ_ _).inv ≫ _ ◁ one y ≫ comp x y y) (𝟙 _)) := by
  have hc : A.comp = fun x y z _ _ _ _ _ => A.comp x y z zero_lt_one one_lt_two := by
    funext x y z a b c hab hbc
    exact GluingMap.eq_of_isNatural_const (A.comp_natural x y z) _ _ _ _
  have hp : A.product = fun x _ => A.product x .unit := by
    funext x J
    obtain ⟨f⟩ := OneBall.nonempty_hom .unit J
    exact (A.product_map x f).symm.trans (Category.comp_id _)
  refine ⟨_, _, hc, hp, fun x y z t => ?_, fun x => ?_, fun x y => ?_, fun x y => ?_⟩
  · have e := A.comp_assoc x y z t zero_lt_one one_lt_two (show (2 : ℝ) < 3 by norm_num)
    rw [hc] at e
    exact e
  · have e := A.product_comp x zero_lt_one one_lt_two
    rw [hp] at e
    exact e
  · obtain ⟨f, -⟩ := OneBall.exists_upperHalf
    have e := A.nonempty_homotopy x y one_half_pos.le one_half_lt_one le_rfl f
    rw [GluingMap.padAbove_self, Category.id_comp, GluingMap.padBelow, dif_pos one_half_pos, hc,
      hp] at e
    exact e.map fun e => (Homotopy.ofEq (Category.id_comp _).symm).trans e
  · obtain ⟨f, -⟩ := OneBall.exists_lowerHalf
    have e := A.nonempty_homotopy x y le_rfl one_half_pos one_half_lt_one.le f
    rw [GluingMap.padBelow_self, Category.comp_id, GluingMap.padAbove, dif_pos one_half_lt_one, hc,
      hp] at e
    exact e.map fun e => (Homotopy.ofEq (Category.id_comp _).symm).trans e

end PLBlob

end
