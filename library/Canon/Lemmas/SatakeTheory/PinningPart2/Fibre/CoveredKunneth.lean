import Canon.Lemmas.Homology.ExtExternalDevissage
import Canon.Lemmas.Homology.ExtExternalSymmetry

/-!
# Objects covered by objects with a Künneth formula

Let every object of a class be the quotient of an object on which the external product of
extensions is bijective by one of the class.  Then the product is bijective on the class: by
induction on the degree, with no bound on the length of the resolutions.  The external product of
two composites is, up to the sign of the degrees, the composite of the external products.

## Main results

* `ExtExternal.kunneth_of_cover`: the class has a Künneth formula.
* `ExtExternal.pairing_comp_comp`: products of composites.
-/

universe w₁ w₂ w₃ t v₁ v₂ v₃ u₁ u₂ u₃

open CategoryTheory Limits Abelian
open scoped DirectSum TensorProduct

noncomputable section

namespace ExtExternal

variable {k : Type t} [Field k] {C₁ : Type u₁} [Category.{v₁} C₁] [Abelian C₁] [Linear k C₁]
  [HasExt.{w₁} C₁] {C₂ : Type u₂} [Category.{v₂} C₂] [Abelian C₂] [Linear k C₂] [HasExt.{w₂} C₂]
  {D : Type u₃} [Category.{v₃} D] [Abelian D] [Linear k D] [HasExt.{w₃} D]
  (B : C₁ ⥤ C₂ ⥤ D) [∀ X, (B.obj X).Additive] [∀ X, (B.obj X).Linear k]
  [∀ X, PreservesFiniteLimits (B.obj X)] [∀ X, PreservesFiniteColimits (B.obj X)]
  [∀ Y, (B.flip.obj Y).Additive] [∀ Y, (B.flip.obj Y).Linear k]
  [∀ Y, PreservesFiniteLimits (B.flip.obj Y)] [∀ Y, PreservesFiniteColimits (B.flip.obj Y)]
  {X' : C₁} {Y Y' : C₂} {S : ShortComplex C₁} (hS : S.ShortExact)

include hS in
/-- The product is injective in degree zero on a quotient of an object where it is. -/
theorem injective_product_zero
    (h₂ : Function.Injective (product (k := k) B X' Y Y' S.X₂ 0)) :
    Function.Injective (product (k := k) B X' Y Y' S.X₃ 0) := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  refine pullback_zero_injective X' Y Y' hS ?_
  rw [map_zero]
  exact h₂ (by rw [product_pullback, hx, Ext.comp_zero, map_zero])

include hS in
/-- The product is injective in the degree `n + 1` on a quotient if it is bijective on the middle
term and injective on the kernel in degree `n`. -/
theorem injective_product_succ (n : ℕ)
    (h₂ : ∀ m, Function.Bijective (product (k := k) B X' Y Y' S.X₂ m))
    (h₁ : Function.Injective (product (k := k) B X' Y Y' S.X₁ n)) :
    Function.Injective (product (k := k) B X' Y Y' S.X₃ (n + 1)) := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  obtain ⟨y, rfl⟩ := exists_connecting_of_pullback_eq_zero X' Y Y' hS n x ((h₂ _).1 (by
    rw [product_pullback, hx, Ext.comp_zero, map_zero]))
  rw [product_connecting] at hx
  obtain ⟨z, hz⟩ := Ext.contravariant_sequence_exact₁ (hS.map_of_exact (B.flip.obj Y)) _ _
    (add_comm 1 n) hx
  obtain ⟨w, rfl⟩ := (h₂ n).2 z
  rw [← h₁ ((product_pullback B S.f n w).trans hz), connecting_pullback_eq_zero]

include hS in
/-- The product is surjective in the degree `n` on a quotient if it is bijective on the middle
term, injective on the kernel in degree `n` and surjective on it in lower degrees. -/
theorem surjective_product_of_cover (n : ℕ)
    (h₂ : ∀ m, Function.Bijective (product (k := k) B X' Y Y' S.X₂ m))
    (h₁ : Function.Injective (product (k := k) B X' Y Y' S.X₁ n))
    (h₁' : ∀ m < n, Function.Surjective (product (k := k) B X' Y Y' S.X₁ m)) :
    Function.Surjective (product (k := k) B X' Y Y' S.X₃ n) := by
  intro z
  have hB := hS.map_of_exact (B.flip.obj Y)
  obtain ⟨w, hw⟩ := (h₂ n).2 ((Ext.mk₀ ((B.map S.g).app Y)).comp z (zero_add n))
  have hf : pullback S.f n w = 0 := h₁ (by
    rw [product_pullback, hw, map_zero, Ext.mk₀_comp_mk₀_assoc, ← NatTrans.comp_app,
      ← B.map_comp, show (B.map (S.f ≫ S.g)).app Y = 0 by
        rw [S.zero]; exact (B.flip.obj Y).map_zero _ _, Ext.mk₀_zero, Ext.zero_comp])
  obtain ⟨v, rfl⟩ := (exact_pullback X' Y Y' hS n w).1 hf
  rw [product_pullback] at hw
  have hd : (Ext.mk₀ ((B.map S.g).app Y)).comp
      (z - product (k := k) B X' Y Y' S.X₃ n v) (zero_add n) = 0 := by
    rw [sub_eq_add_neg, Ext.comp_add, Ext.comp_neg, hw, add_neg_cancel]
  cases n with
  | zero =>
    have : Epi ((B.map S.g).app Y) := hB.epi_g
    exact ⟨v, (sub_eq_zero.1 (Ext.precomp_mk₀_injective_of_epi _ ((B.map S.g).app Y)
      (hd.trans (map_zero _).symm))).symm⟩
  | succ n =>
    obtain ⟨u, hu⟩ := Ext.contravariant_sequence_exact₃ hB _ _ hd (add_comm 1 n)
    obtain ⟨y, rfl⟩ := h₁' n n.lt_succ_self u
    exact ⟨v + connecting hS n y, by rw [map_add, product_connecting, hu, add_sub_cancel]⟩

omit hS in
/-- **A class covered by objects with a Künneth formula, with kernels in the class, has one.** -/
theorem kunneth_of_cover (T : ObjectProperty C₁)
    (hT : ∀ M, T M → ∃ S : ShortComplex C₁, S.ShortExact ∧ S.X₃ = M ∧ T S.X₁ ∧
      kunneth k B X' Y Y' S.X₂) {M : C₁} (hM : T M) : kunneth k B X' Y Y' M := by
  have hinj : ∀ n (M : C₁), T M → Function.Injective (product (k := k) B X' Y Y' M n) := by
    intro n
    induction n with
    | zero =>
      intro M hM
      obtain ⟨S, hS, rfl, -, h₂⟩ := hT M hM
      exact injective_product_zero B hS (h₂ 0).1
    | succ n ih =>
      intro M hM
      obtain ⟨S, hS, rfl, h₁, h₂⟩ := hT M hM
      exact injective_product_succ B hS n h₂ (ih _ h₁)
  intro n
  refine ⟨hinj n M hM, ?_⟩
  induction n using Nat.strong_induction_on generalizing M with
  | _ n ih =>
    obtain ⟨S, hS, rfl, h₁, h₂⟩ := hT M hM
    exact surjective_product_of_cover B hS n h₂ (hinj n _ h₁) fun m hm => ih m hm h₁

omit hS in
variable [EnoughInjectives C₁] [EnoughInjectives C₂] in
/-- The external product of two composites is, up to sign, the composite of the products. -/
theorem pairing_comp_comp {X₁ X : C₁} {Y₁ Y₂ : C₂} {i j p q p' q' m n r : ℕ} (hp : i + p = p')
    (hq : j + q = q') (hm : i + j = m) (hn : p + q = n) (hr : p' + q' = r)
    (α : Ext.{w₁} X₁ X i) (β : Ext.{w₂} Y₁ Y j) (a : Ext.{w₁} X X' p) (b : Ext.{w₂} Y Y₂ q) :
    pairing (k := k) B hr (α.comp a hp) (β.comp b hq) =
      (-1 : ℤ) ^ (p * j) •
        (pairing (k := k) B hm α β).comp (pairing (k := k) B hn a b) (by omega) := by
  rw [pairing_precomp B hp (q := q') (n := p + q') rfl hr α a (β.comp b hq),
    pairing_precomp_right B hq hn rfl a β b, comp_zsmul]
  congr 1
  rw [pairing_apply B hm, Ext.comp_assoc _ _ _ hm _ (by omega)]

end ExtExternal

end
