import Canon.Lemmas.LanglandsSatake.Convolution.ExtAction
import Canon.Lemmas.SatakeTheory.PinningPart2.Fibre.CoveredKunneth

/-!
# Surjectivity and vanishing through an external product

Let `B` be an exact bifunctor for which the external product of classes is surjective. Vanishing
of extensions in one parity passes to the product, and so does the surjectivity of composition
with a class: if every extension out of `X₁` is `α` followed by one out of `X` and every one out of
`Y₁` is `β` followed by one out of `Y`, every extension out of `B(X₁, Y₁)` is the product of `α`
and `β` followed by one out of `B(X, Y)`.

## Main results

* `ExtExternal.subsingleton_of_parity`
* `ExtExternal.surjective_pairing_comp`
* `ExtExternal.pairing_naturality`
* `ExtExternal.surjective_comp_of_product`: the same through an isomorphism with a product.
-/

universe w₁ w₂ w₃ w₄ w₅ w₆ w₇ t v₁ v₂ v₃ v₄ v₅ v₆ v₇ u₁ u₂ u₃ u₄ u₅ u₆ u₇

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
  {X₁ X X' : C₁} {Y₁ Y Y' : C₂}

/-- Compatibilities of classes along three isomorphisms compose. -/
theorem comp_chain {A : Type u₇} [Category.{v₇} A] [Abelian A] [HasExt.{w₇} A]
    {a a₁ a₂ a₃ m m₁ m₂ m₃ : A} {p : ℕ} {R : Ext a m p} {E : Ext a₁ m₁ p} {Q : Ext a₂ m₂ p}
    {P : Ext a₃ m₃ p} (e₁ : a ≅ a₁) (f₁ : m ≅ m₁) (e₂ : a₁ ≅ a₂) (f₂ : m₁ ≅ m₂) (e₃ : a₃ ⟶ a₂)
    (f₃ : m₃ ⟶ m₂)
    (h₁ : R.comp (Ext.mk₀ f₁.hom) (add_zero p) = (Ext.mk₀ e₁.hom).comp E (zero_add p))
    (h₂ : E.comp (Ext.mk₀ f₂.hom) (add_zero p) = (Ext.mk₀ e₂.hom).comp Q (zero_add p))
    (h₃ : P.comp (Ext.mk₀ f₃) (add_zero p) = (Ext.mk₀ e₃).comp Q (zero_add p)) :
    (Ext.mk₀ (e₃ ≫ e₂.inv ≫ e₁.inv)).comp R (zero_add p) =
      P.comp (Ext.mk₀ (f₃ ≫ f₂.inv ≫ f₁.inv)) (add_zero p) := by
  have h₁' : (Ext.mk₀ e₁.inv).comp R (zero_add p) =
      E.comp (Ext.mk₀ f₁.inv) (add_zero p) := by
    simpa using congrArg (fun c => ((Ext.mk₀ e₁.inv).comp c (zero_add p)).comp
      (Ext.mk₀ f₁.inv) (add_zero p)) h₁
  have h₂' : (Ext.mk₀ e₂.inv).comp E (zero_add p) =
      Q.comp (Ext.mk₀ f₂.inv) (add_zero p) := by
    simpa using congrArg (fun c => ((Ext.mk₀ e₂.inv).comp c (zero_add p)).comp
      (Ext.mk₀ f₂.inv) (add_zero p)) h₂
  simp only [← Ext.mk₀_comp_mk₀, Ext.comp_assoc_of_second_deg_zero]
  rw [h₁', ← Ext.comp_assoc_of_third_deg_zero _ E, h₂', ← Ext.comp_assoc_of_third_deg_zero,
    ← Ext.comp_assoc_of_third_deg_zero, ← h₃]
  simp

/-- Where the product is surjective, a subgroup which holds the products of pairs holds every
class. -/
theorem mem_of_surjective_product {n : ℕ}
    (h : Function.Surjective (product (k := k) B X' Y Y' X n))
    (S : AddSubgroup (Ext.{w₃} ((B.obj X).obj Y) ((B.obj X').obj Y') n))
    (hS : ∀ p q (hpq : p + q = n) (a : Ext.{w₁} X X' p) (b : Ext.{w₂} Y Y' q),
      pairing (k := k) B hpq a b ∈ S) (z : Ext.{w₃} ((B.obj X).obj Y) ((B.obj X').obj Y') n) :
    z ∈ S := by
  obtain ⟨x, rfl⟩ := h z
  induction x using DirectSum.induction_on with
  | zero => rw [map_zero]; exact S.zero_mem
  | add a b ha hb => rw [map_add]; exact S.add_mem ha hb
  | of pq y =>
    induction y using TensorProduct.induction_on with
    | zero => rw [map_zero, map_zero]; exact S.zero_mem
    | add a b ha hb => rw [map_add, map_add]; exact S.add_mem ha hb
    | tmul a b =>
      rw [← DirectSum.lof_eq_of k, product_lof]
      exact hS _ _ pq.2 a b

/-- **Parities add up under a surjective product.** -/
theorem subsingleton_of_parity {n e₁ e₂ : ℕ}
    (h : Function.Surjective (product (k := k) B X' Y Y' X n))
    (h₁ : ∀ q, Odd (q + e₁) → Subsingleton (Ext.{w₁} X X' q))
    (h₂ : ∀ q, Odd (q + e₂) → Subsingleton (Ext.{w₂} Y Y' q)) (hn : Odd (n + (e₁ + e₂))) :
    Subsingleton (Ext.{w₃} ((B.obj X).obj Y) ((B.obj X').obj Y') n) := by
  refine subsingleton_of_forall_eq 0 fun z => AddSubgroup.mem_bot.1 ?_
  refine mem_of_surjective_product B h ⊥ (fun p q hpq a b => AddSubgroup.mem_bot.2 ?_) z
  rcases Nat.even_or_odd (p + e₁) with hp | hp
  · have := h₂ q (by
      rw [Nat.odd_iff] at hn ⊢
      rw [Nat.even_iff] at hp
      omega)
    rw [Subsingleton.elim b 0, map_zero]
  · have := h₁ p hp
    rw [Subsingleton.elim a 0, map_zero, LinearMap.zero_apply]

/-- A surjective product has no classes below the sum of the bounds of the factors. -/
theorem subsingleton_of_lt {i j n : ℕ}
    (h : Function.Surjective (product (k := k) B X' Y Y' X n))
    (h₁ : ∀ q < i, Subsingleton (Ext.{w₁} X X' q))
    (h₂ : ∀ q < j, Subsingleton (Ext.{w₂} Y Y' q)) (hn : n < i + j) :
    Subsingleton (Ext.{w₃} ((B.obj X).obj Y) ((B.obj X').obj Y') n) := by
  refine subsingleton_of_forall_eq 0 fun z => AddSubgroup.mem_bot.1 ?_
  refine mem_of_surjective_product B h ⊥ (fun p q hpq a b => AddSubgroup.mem_bot.2 ?_) z
  by_cases hp : p < i
  · have := h₁ p hp
    rw [Subsingleton.elim a 0, map_zero, LinearMap.zero_apply]
  · have := h₂ q (by omega)
    rw [Subsingleton.elim b 0, map_zero]

variable [EnoughInjectives C₁] [EnoughInjectives C₂]

/-- **Composition with a product of two classes is onto** when composition with each is and the
product is. -/
theorem surjective_pairing_comp {i j m : ℕ} (hm : i + j = m) (α : Ext.{w₁} X₁ X i)
    (β : Ext.{w₂} Y₁ Y j) {n r : ℕ} (hnr : m + n = r)
    (h : Function.Surjective (product (k := k) B X' Y₁ Y' X₁ r))
    (hα : ∀ q q' (hq : i + q = q'), Function.Surjective fun a : Ext.{w₁} X X' q => α.comp a hq)
    (hα₀ : ∀ q < i, Subsingleton (Ext.{w₁} X₁ X' q))
    (hβ : ∀ q q' (hq : j + q = q'), Function.Surjective fun b : Ext.{w₂} Y Y' q => β.comp b hq)
    (hβ₀ : ∀ q < j, Subsingleton (Ext.{w₂} Y₁ Y' q)) :
    Function.Surjective fun c : Ext.{w₃} ((B.obj X).obj Y) ((B.obj X').obj Y') n =>
      (pairing (k := k) B hm α β).comp c hnr := by
  intro z
  let f := (pairing (k := k) B hm α β).precomp ((B.obj X').obj Y') hnr
  refine mem_of_surjective_product B h f.range (fun p' q' hpq a b => ?_) z
  by_cases hp : p' < i
  · have := hα₀ p' hp
    rw [Subsingleton.elim a 0, map_zero, LinearMap.zero_apply]
    exact f.range.zero_mem
  by_cases hq : q' < j
  · have := hβ₀ q' hq
    rw [Subsingleton.elim b 0, map_zero]
    exact f.range.zero_mem
  obtain ⟨a', rfl⟩ := hα (p' - i) p' (by omega) a
  obtain ⟨b', rfl⟩ := hβ (q' - j) q' (by omega) b
  rw [pairing_comp_comp B (by omega) (by omega) hm (n := n) (by omega) hpq α β a' b']
  exact f.range.zsmul_mem ⟨_, rfl⟩ _

section Naturality

variable {C₁' : Type u₄} [Category.{v₄} C₁'] [Abelian C₁'] [Linear k C₁'] [HasExt.{w₄} C₁']
  {C₂' : Type u₅} [Category.{v₅} C₂'] [Abelian C₂'] [Linear k C₂'] [HasExt.{w₅} C₂']
  {D' : Type u₆} [Category.{v₆} D'] [Abelian D'] [Linear k D'] [HasExt.{w₆} D']
  (B' : C₁' ⥤ C₂' ⥤ D') [∀ X, (B'.obj X).Additive] [∀ X, (B'.obj X).Linear k]
  [∀ X, PreservesFiniteLimits (B'.obj X)] [∀ X, PreservesFiniteColimits (B'.obj X)]
  [∀ Y, (B'.flip.obj Y).Additive] [∀ Y, (B'.flip.obj Y).Linear k]
  [∀ Y, PreservesFiniteLimits (B'.flip.obj Y)] [∀ Y, PreservesFiniteColimits (B'.flip.obj Y)]
  (F₁ : C₁ ⥤ C₁') [F₁.Additive] [PreservesFiniteLimits F₁] [PreservesFiniteColimits F₁]
  (F₂ : C₂ ⥤ C₂') [F₂.Additive] [PreservesFiniteLimits F₂] [PreservesFiniteColimits F₂]
  (F₃ : D ⥤ D') [F₃.Additive] [PreservesFiniteLimits F₃] [PreservesFiniteColimits F₃]
  (τ : F₁.prod F₂ ⋙ Functor.uncurry.obj B' ⟶ Functor.uncurry.obj B ⋙ F₃)

/-- An exact functor carrying one bifunctor to another, naturally in both variables, carries
products to products. -/
theorem pairing_naturality {p q n : ℕ} (h : p + q = n) (α : Ext.{w₁} X₁ X p)
    (β : Ext.{w₂} Y₁ Y q) :
    (pairing (k := k) B' h (α.mapExactFunctor F₁) (β.mapExactFunctor F₂)).comp
        (Ext.mk₀ (τ.app (X, Y))) (add_zero n) =
      (Ext.mk₀ (τ.app (X₁, Y₁))).comp ((pairing (k := k) B h α β).mapExactFunctor F₃)
        (zero_add n) := by
  let τ₁ : F₁ ⋙ B'.flip.obj (F₂.obj Y₁) ⟶ B.flip.obj Y₁ ⋙ F₃ :=
    { app := fun a => τ.app (a, Y₁)
      naturality := fun a b f => by
        simpa using τ.naturality (show (a, Y₁) ⟶ (b, Y₁) from (f, 𝟙 Y₁)) }
  let τ₂ : F₂ ⋙ B'.obj (F₁.obj X) ⟶ B.obj X ⋙ F₃ :=
    { app := fun b => τ.app (X, b)
      naturality := fun a b f => by
        simpa using τ.naturality (show (X, a) ⟶ (X, b) from (𝟙 X, f)) }
  rw [pairing_apply, pairing_apply, Ext.mapExactFunctor_comp]
  rw [Ext.comp_assoc _ _ _ h (add_zero q) (by omega),
    show Ext.mk₀ (τ.app (X, Y)) = Ext.mk₀ (τ₂.app Y) from rfl,
    LanglandsSatake.ExtAction.mapExactFunctor_square F₂ _ _ F₃ τ₂ β,
    ← Ext.comp_assoc _ _ _ (add_zero p) (zero_add q) (by omega),
    show Ext.mk₀ (τ₂.app Y₁) = Ext.mk₀ (τ₁.app X) from rfl,
    LanglandsSatake.ExtAction.mapExactFunctor_square F₁ _ _ F₃ τ₁ α,
    Ext.comp_assoc _ _ _ (zero_add p) h (by omega)]

end Naturality

section Layer

variable {P : Type u₇} [Category.{v₇} P] [Abelian P] [HasExt.{w₇} P]
  {R : P ⥤ D} [R.Additive] [PreservesFiniteLimits R] [PreservesFiniteColimits R]
  {G : P ⥤ P} {F₁ : C₁ ⥤ C₁} {F₂ : C₂ ⥤ C₂} {F₃ : D ⥤ D}

variable {B} {M Z : P}
  (σ : F₁.prod F₂ ⋙ Functor.uncurry.obj B ≅ Functor.uncurry.obj B ⋙ F₃)
  (ρ : G ⋙ R ≅ R ⋙ F₃) (θM : R.obj M ≅ (B.obj X).obj Y) (θZ : R.obj Z ≅ (B.obj X').obj Y')

/-- The product of the images as the image of an object which is a product. -/
def productIso : (B.obj (F₁.obj X)).obj (F₂.obj Y) ≅ (G ⋙ R).obj M :=
  σ.app (X, Y) ≪≫ F₃.mapIso θM.symm ≪≫ (ρ.app M).symm

/-- A class out of the image of an object which is a product as a class on the product. -/
def productClass {n : ℕ} (c : Ext.{w₇} (G.obj M) Z n) :
    Ext.{w₃} ((B.obj (F₁.obj X)).obj (F₂.obj Y)) ((B.obj X').obj Y') n :=
  ((Ext.mk₀ (productIso σ ρ θM).hom).comp (c.mapExactFunctor R) (zero_add n)).comp
    (Ext.mk₀ θZ.hom) (add_zero n)

omit [Abelian C₁] [Abelian C₂] [HasExt.{w₁} C₁] [HasExt.{w₂} C₂] [∀ X, (B.obj X).Additive]
  [∀ X, PreservesFiniteLimits (B.obj X)] [∀ X, PreservesFiniteColimits (B.obj X)]
  [∀ Y, (B.flip.obj Y).Additive] [∀ Y, PreservesFiniteLimits (B.flip.obj Y)]
  [∀ Y, PreservesFiniteColimits (B.flip.obj Y)] [EnoughInjectives C₁] [EnoughInjectives C₂] in
/-- These are bijectively the classes on the product where the functor to it is bijective. -/
theorem bijective_productClass {n : ℕ}
    (hR : Function.Bijective (R.mapExtAddHom (G.obj M) Z n)) :
    Function.Bijective (productClass σ ρ θM θZ (n := n)) := by
  refine Function.Bijective.comp (g := fun a => ((Ext.mk₀ (productIso σ ρ θM).hom).comp a
    (zero_add n)).comp (Ext.mk₀ θZ.hom) (add_zero n)) ?_ hR
  exact Function.bijective_iff_has_inverse.2
    ⟨fun b => ((Ext.mk₀ (productIso σ ρ θM).inv).comp b (zero_add n)).comp (Ext.mk₀ θZ.inv)
      (add_zero n), fun a => by simp, fun b => by simp⟩

variable [EnoughInjectives P] [G.Additive] [PreservesFiniteLimits G] [PreservesFiniteColimits G]
  [F₁.Additive] [PreservesFiniteLimits F₁] [PreservesFiniteColimits F₁]
  [F₂.Additive] [PreservesFiniteLimits F₂] [PreservesFiniteColimits F₂]
  [F₃.Additive] [PreservesFiniteLimits F₃] [PreservesFiniteColimits F₃]
  {N : P} (θN : R.obj N ≅ (B.obj X₁).obj Y₁)

/-- Along `productIso` the image of a class that is a product is the product of the images. -/
theorem productIso_comp {p q n : ℕ} (h : p + q = n) {v : Ext.{w₇} N M n}
    {α : Ext.{w₁} X₁ X p} {β : Ext.{w₂} Y₁ Y q}
    (hv : (v.mapExactFunctor R).comp (Ext.mk₀ θM.hom) (add_zero n) =
      (Ext.mk₀ θN.hom).comp (pairing (k := k) B h α β) (zero_add n)) :
    (Ext.mk₀ (productIso σ ρ θN).hom).comp ((v.mapExactFunctor G).mapExactFunctor R) (zero_add n) =
      (pairing (k := k) B h (α.mapExactFunctor F₁) (β.mapExactFunctor F₂)).comp
        (Ext.mk₀ (productIso σ ρ θM).hom) (add_zero n) := by
  have h₁ := LanglandsSatake.ExtAction.mapExactFunctor_square G R R F₃ ρ.hom v
  have h₂ : ((v.mapExactFunctor R).mapExactFunctor F₃).comp (Ext.mk₀ (F₃.map θM.hom))
      (add_zero n) = (Ext.mk₀ (F₃.map θN.hom)).comp
        ((pairing (k := k) B h α β).mapExactFunctor F₃) (zero_add n) := by
    simpa only [Ext.mapExactFunctor_comp, Ext.mapExactFunctor_mk₀] using
      congrArg (fun c => c.mapExactFunctor F₃) hv
  exact comp_chain (ρ.app N) (ρ.app M) (F₃.mapIso θN) (F₃.mapIso θM) _ _ h₁ h₂
    (pairing_naturality B B F₁ F₂ F₃ σ.hom h α β)

include σ ρ θM θZ θN in
/-- **Composition with the image of a product class is onto** when composition with the images
of its factors is and the product is. -/
theorem surjective_comp_of_product {i j m : ℕ} (hm : i + j = m) {v : Ext.{w₇} N M m}
    {α : Ext.{w₁} X₁ X i} {β : Ext.{w₂} Y₁ Y j}
    (hv : (v.mapExactFunctor R).comp (Ext.mk₀ θM.hom) (add_zero m) =
      (Ext.mk₀ θN.hom).comp (pairing (k := k) B hm α β) (zero_add m))
    {n r : ℕ} (hnr : m + n = r)
    (hRM : Function.Bijective (R.mapExtAddHom (G.obj M) Z n))
    (hRN : Function.Bijective (R.mapExtAddHom (G.obj N) Z r))
    (h : Function.Surjective (product (k := k) B X' (F₂.obj Y₁) Y' (F₁.obj X₁) r))
    (hα : ∀ q q' (hq : i + q = q'), Function.Surjective
      fun a : Ext.{w₁} (F₁.obj X) X' q => (α.mapExactFunctor F₁).comp a hq)
    (hα₀ : ∀ q < i, Subsingleton (Ext.{w₁} (F₁.obj X₁) X' q))
    (hβ : ∀ q q' (hq : j + q = q'), Function.Surjective
      fun b : Ext.{w₂} (F₂.obj Y) Y' q => (β.mapExactFunctor F₂).comp b hq)
    (hβ₀ : ∀ q < j, Subsingleton (Ext.{w₂} (F₂.obj Y₁) Y' q)) :
    Function.Surjective fun b : Ext.{w₇} (G.obj M) Z n => (v.mapExactFunctor G).comp b hnr := by
  intro z
  obtain ⟨c, hc⟩ := surjective_pairing_comp B hm _ _ hnr h hα hα₀ hβ hβ₀
    (productClass σ ρ θN θZ z)
  obtain ⟨b, rfl⟩ := (bijective_productClass σ ρ θM θZ hRM).2 c
  refine ⟨b, (bijective_productClass σ ρ θN θZ hRN).1 (Eq.trans ?_ hc)⟩
  simp only [productClass, Ext.mapExactFunctor_comp]
  rw [← Ext.comp_assoc _ _ _ (zero_add m) hnr (by omega), productIso_comp σ ρ θM θN hm hv,
    Ext.comp_assoc _ _ _ (add_zero m) (zero_add n) (by omega), Ext.comp_assoc_of_third_deg_zero]

end Layer

end ExtExternal

end
