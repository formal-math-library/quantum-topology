import Canon.DerivedGeometry.DifferentialOperatorSheaf
import Canon.Lemmas.ClassicalLanglands.CurveBridge.AffineOpen
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Krichever.Residue

/-!
# Functions on a punctured neighbourhood of a point of a curve

Let `W₀` be the complement of a rational point `x` of a smooth projective curve, `W₁` an open that
contains `x` and `s` a function on `W₁` with a simple zero at `x` and no others. If the expansions
of functions on `W₀` have arbitrary coefficients outside a set `J` of integers that is bounded
below, then for large `n` every function on `W₀ ⊓ W₁` is the sum of a function on `W₁` and of
`s ^ n` times a function on `W₀`.

## Main results

* `SatakeTheory.CoarseFunctor.exists_restrictSections_eq`: functions on `W₀ ⊓ W₁` whose expansions
  have no poles.
* `SatakeTheory.CoarseFunctor.exists_zpow_mul_add_eq`: functions on `W₀ ⊓ W₁` as sums.
-/

universe u

open AlgebraicGeometry AlgebraicSet CategoryTheory ClassicalLanglands CurveField LaurentSeries
open DerivedGeometry

namespace SatakeTheory.CoarseFunctor

variable {k : Type u} [Field k] [IsAlgClosed k] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] [AlgebraicGeometry.IsIntegral X.left]
  {x : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X}
  [IsDiscreteValuationRing (X.left.presheaf.stalk (ratPointImage x))]
  {t : X.left.presheaf.stalk (ratPointImage x)} (ht : IsUniformizerAt x t)

/-- A rational function whose expansion has no poles is regular at the point. -/
theorem mem_range_of_coeff_laurentExpansion {f : X.left.functionField}
    (hf : ∀ m < 0, (ht.laurentExpansion f).coeff m = 0) :
    f ∈ (algebraMap (X.left.presheaf.stalk (ratPointImage x)) X.left.functionField).range := by
  let _ := functionFieldAlgebra X.hom
  have := CurveBridge.isCurveField X.hom
  have := SmoothOfRelativeDimension.smooth (n := 1) X.hom
  have := LocallyOfFiniteType.isLocallyNoetherian X.hom
  rcases eq_or_ne f 0 with rfl | h
  · exact zero_mem _
  let p : closedPoints X.left := ⟨ratPointImage x, isClosed_singleton_ratPointImage x⟩
  refine (CurveBridge.mem_toPlace_ring_iff X.hom p f).1 (mem_ring_of_ord_nonneg _ ?_)
  rw [← CurveBridge.ord_toPlace X.hom p f, ← ht.order_laurentExpansion h]
  refine le_of_not_gt fun h' => HahnSeries.coeff_order_eq_zero.not.2 ((map_ne_zero _).2 h) (hf _ h')

omit [IsAlgClosed k] [IsSmoothProjectiveCurve X.hom]
  [IsDiscreteValuationRing (X.left.presheaf.stalk (ratPointImage x))] in
theorem germToFunctionField_restrictSections {U V : X.left.Opens} (h : V ≤ U) [Nonempty U]
    [Nonempty V] (a : Γ(X.left, U)) : X.left.germToFunctionField V (restrictSections X h a) =
      X.left.germToFunctionField U a :=
  TopCat.Presheaf.germ_res_apply X.left.presheaf (homOfLE h) _ _ a

omit [IsAlgClosed k] [IsSmoothProjectiveCurve X.hom] in
/-- The Laurent series of a function near the point is its power series. -/
theorem laurentExpansion_germToFunctionField {U : X.left.Opens} [Nonempty U]
    (hx : ratPointImage x ∈ U) (a : Γ(X.left, U)) :
    ht.laurentExpansion (X.left.germToFunctionField U a) =
      HahnSeries.ofPowerSeries ℤ k (ht.expansion (X.left.presheaf.germ U _ hx a)) :=
  (congrArg ht.laurentExpansion (TopCat.Presheaf.germ_stalkSpecializes_apply X.left.presheaf hx
    (genericPoint_specializes (ratPointImage x)) a).symm).trans (ht.laurentExpansion_algebraMap _)

/-- Functions on the overlap of two opens with regular expansion at the point extend. -/
theorem exists_restrictSections_eq {W₀ W₁ : X.left.Opens} (hW₀ : ∀ y, y ∈ W₀ ↔ y ≠ ratPointImage x)
    [hne : Nonempty (W₀ ⊓ W₁ : X.left.Opens)] {g : Γ(X.left, W₀ ⊓ W₁)}
    (hg : ∀ m < 0, (ht.laurentExpansion (X.left.germToFunctionField (W₀ ⊓ W₁) g)).coeff m = 0) :
    ∃ b : Γ(X.left, W₁), restrictSections X inf_le_right b = g := by
  have : Nonempty W₁ := hne.map fun y => ⟨y.1, y.2.2⟩
  obtain ⟨b, hb⟩ := CurveBridge.exists_germToFunctionField_eq (U := W₁)
    (X.left.germToFunctionField (W₀ ⊓ W₁) g) fun y hy => by
      by_cases h : y = ratPointImage x
      · subst h
        exact mem_range_of_coeff_laurentExpansion ht hg
      · have hy' : y ∈ W₀ ⊓ W₁ := ⟨(hW₀ y).2 h, hy⟩
        exact ⟨X.left.presheaf.germ (W₀ ⊓ W₁) y hy' g, TopCat.Presheaf.germ_stalkSpecializes_apply
          X.left.presheaf hy' (genericPoint_specializes y) g⟩
  exact ⟨b, Scheme.germToFunctionField_injective X.left (W₀ ⊓ W₁)
    ((germToFunctionField_restrictSections inf_le_right b).trans hb)⟩

section Power

variable {W₀ W₁ : X.left.Opens} [hne : Nonempty (W₀ ⊓ W₁ : X.left.Opens)] {s : Γ(X.left, W₁)}
  (hx : ratPointImage x ∈ W₁) (hs : X.left.presheaf.germ W₁ _ hx s = t)
  {u : Γ(X.left, W₀ ⊓ W₁)ˣ} (hu : u = restrictSections X (inf_le_right : W₀ ⊓ W₁ ≤ W₁) s)

include hs hu

/-- The expansions of the powers of the uniformiser. -/
theorem laurentExpansion_zpow (n : ℤ) : ht.laurentExpansion (X.left.germToFunctionField (W₀ ⊓ W₁)
    ((u ^ n : Γ(X.left, W₀ ⊓ W₁)ˣ) : Γ(X.left, W₀ ⊓ W₁))) = HahnSeries.single n 1 := by
  have : Nonempty W₁ := hne.map fun y => ⟨y.1, y.2.2⟩
  let E : Γ(X.left, W₀ ⊓ W₁) →+* k⸨X⸩ :=
    ht.laurentExpansion.comp (X.left.germToFunctionField (W₀ ⊓ W₁)).hom
  have hE : E u = HahnSeries.single 1 1 := by
    refine (congrArg E hu).trans ((congrArg ht.laurentExpansion
      ((germToFunctionField_restrictSections inf_le_right s).trans ?_)).trans
        (isExpansion_laurentExpansion ht).2.2.2)
    subst hs
    exact (TopCat.Presheaf.germ_stalkSpecializes_apply X.left.presheaf hx
      (genericPoint_specializes (ratPointImage x)) s).symm
  have h1 : E (u ^ n : Γ(X.left, W₀ ⊓ W₁)ˣ) = E u ^ n := by
    have := congrArg Units.val (map_zpow (Units.map E.toMonoidHom) u n)
    rwa [Units.val_zpow_eq_zpow_val] at this
  exact h1.trans ((congrArg (· ^ n) hE).trans (RatFunc.single_zpow n).symm)

/-- The coefficients of a function on the complement of the point that is `u ^ n` times a function
on the neighbourhood. -/
theorem coeff_eq_coeff_sub [Nonempty W₀] [Nonempty W₁] {n : ℤ} {a : Γ(X.left, W₀)}
    {b : Γ(X.left, W₁)} (h : restrictSections X inf_le_left a =
      ((u ^ n : Γ(X.left, W₀ ⊓ W₁)ˣ) : Γ(X.left, W₀ ⊓ W₁)) * restrictSections X inf_le_right b)
    (i : ℤ) : (ht.laurentExpansion (X.left.germToFunctionField W₀ a)).coeff i =
      (ht.laurentExpansion (X.left.germToFunctionField W₁ b)).coeff (i - n) := by
  rw [← germToFunctionField_restrictSections (inf_le_left : W₀ ⊓ W₁ ≤ W₀), h, map_mul, map_mul,
    laurentExpansion_zpow ht hx hs hu, germToFunctionField_restrictSections,
    HahnSeries.coeff_single_mul, one_mul]

/-- A function on the complement of the point without coefficients below `n` is `u ^ n` times a
function on the neighbourhood. -/
theorem exists_eq_zpow_mul (hW₀ : ∀ y, y ∈ W₀ ↔ y ≠ ratPointImage x) [Nonempty W₀] {n : ℤ}
    {a : Γ(X.left, W₀)}
    (ha : ∀ m < n, (ht.laurentExpansion (X.left.germToFunctionField W₀ a)).coeff m = 0) :
    ∃ b : Γ(X.left, W₁), restrictSections X inf_le_left a =
      ((u ^ n : Γ(X.left, W₀ ⊓ W₁)ˣ) : Γ(X.left, W₀ ⊓ W₁)) * restrictSections X inf_le_right b := by
  obtain ⟨b, hb⟩ := exists_restrictSections_eq ht hW₀ (W₁ := W₁)
    (g := ((u ^ (-n) : Γ(X.left, W₀ ⊓ W₁)ˣ) : Γ(X.left, W₀ ⊓ W₁)) *
      restrictSections X inf_le_left a) fun m hm => by
    rw [map_mul, map_mul, laurentExpansion_zpow ht hx hs hu, germToFunctionField_restrictSections,
      HahnSeries.coeff_single_mul, one_mul]
    exact ha _ (by lia)
  exact ⟨b, by rw [hb, ← mul_assoc, ← Units.val_mul, ← zpow_add, add_neg_cancel, zpow_zero,
    Units.val_one, one_mul]⟩

/-- **Functions on the overlap** of the complement of a point with a neighbourhood are sums of a
function on the neighbourhood and of `u ^ n` times a function on the complement, if functions on the
complement have arbitrary coefficients outside `J`. -/
theorem exists_zpow_mul_add_eq (hW₀ : ∀ y, y ∈ W₀ ↔ y ≠ ratPointImage x) [Nonempty W₀]
    {J : Set ℤ} {M n : ℤ} (hJ : ∀ m ∈ J, -M ≤ m) (hn : M ≤ n)
    (h : ∀ w : k⸨X⸩, ∃ a : Γ(X.left, W₀), ∀ m ∉ J,
      (ht.laurentExpansion (X.left.germToFunctionField W₀ a)).coeff m = w.coeff m)
    (g : Γ(X.left, W₀ ⊓ W₁)) : ∃ a b, ((u ^ n : Γ(X.left, W₀ ⊓ W₁)ˣ) : Γ(X.left, W₀ ⊓ W₁)) *
      restrictSections X (inf_le_left : W₀ ⊓ W₁ ≤ W₀) a +
        restrictSections X (inf_le_right : W₀ ⊓ W₁ ≤ W₁) b = g := by
  let E : Γ(X.left, W₀ ⊓ W₁) →+* k⸨X⸩ :=
    ht.laurentExpansion.comp (X.left.germToFunctionField (W₀ ⊓ W₁)).hom
  let v (n : ℤ) : Γ(X.left, W₀ ⊓ W₁) := ((u ^ n : Γ(X.left, W₀ ⊓ W₁)ˣ) : Γ(X.left, W₀ ⊓ W₁))
  have hv (n : ℤ) : E (v n) = HahnSeries.single n 1 := laurentExpansion_zpow ht hx hs hu n
  obtain ⟨a, ha⟩ := h (E (v (-n) * g))
  let a' : Γ(X.left, W₀ ⊓ W₁) := restrictSections X inf_le_left a
  have ha' (m) (hm : m ∉ J) : (E (v (-n) * g)).coeff m = (E a').coeff m := by
    rw [← ha m hm]
    exact (congrArg (fun f => (ht.laurentExpansion f).coeff m)
      (germToFunctionField_restrictSections inf_le_left a)).symm
  obtain ⟨b, hb⟩ := exists_restrictSections_eq ht hW₀ (W₁ := W₁) (g := g - v n * a') fun m hm => by
    change (E (g - v n * a')).coeff m = 0
    have h1 : v n * v (-n) = 1 := by
      rw [← Units.val_mul, ← zpow_add, add_neg_cancel, zpow_zero, Units.val_one]
    have h2 : g - v n * a' = v n * (v (-n) * g - a') := by
      rw [mul_sub, ← mul_assoc, h1, one_mul]
    rw [h2, map_mul, hv, map_sub, HahnSeries.coeff_single_mul, one_mul, HahnSeries.coeff_sub,
      ha' _ fun h' => by linarith [hJ _ h'], sub_self]
  exact ⟨a, b, by rw [hb]; exact add_sub_cancel _ _⟩

end Power

end SatakeTheory.CoarseFunctor
