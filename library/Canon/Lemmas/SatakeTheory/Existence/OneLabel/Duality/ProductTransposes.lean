import Canon.Lemmas.Homology.ExtExternalSymmetry
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Duality.LeastClasses
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Duality.Transposition

/-!
# Transposes of classes between products

Let `B` be an exact bifunctor between categories with transposition, and let the product with a
fixed object `O` of the second variable lift to dualities.  A self-duality of `B(A, C)` is
normalised if the transposes of the classes `B(A, O) ⟶ B(A, C)` given by classes `O ⟶ C` of least
degree are those given by their transposes.  Then the transpose of the product of a class of least
degree with `C` is the product of its transpose with `C`.

## Main definitions

* `SatakeTheory.Transposition.IsLeft`: normalised self-dualities, up to a constant.

## Main results

* `SatakeTheory.Transposition.IsLeft.smul_map_eq`: transposes of products with `C`.
* `SatakeTheory.Transposition.exists_isLeft`: existence.
* `SatakeTheory.Transposition.IsLeft.flip`: the other variable.
* `SatakeTheory.Transposition.IsLeft.transfer`: inverse images.
-/

noncomputable section

universe t t₀ t₁ t₂ t₃ t₄ w₀ w₁ w₂ w₃ w₄ v₀ v₁ v₂ v₃ v₄ u₀ u₁ u₂ u₃ u₄

open CategoryTheory Limits Abelian ExtExternal

namespace SatakeTheory.Transposition

section Rescale

variable {k : Type t} [Field k] {C : Type u₁} [Category.{v₁} C] [Abelian C] [Linear k C]
  [HasExt.{w₁} C] (T : Transposition.{t, t₁} k C)

/-- Self-dualities are rescaled by constants. -/
theorem exists_map_eq_smul {A : C} (ε : T.Dual A) {r : k} (hr : r ≠ 0) :
    ∃ ε' : T.Dual A, ∀ {X : C} (δ : T.Dual X) {n : ℕ} (x : Ext.{w₁} X A n),
      T.map δ ε' x = r • T.map δ ε x := by
  obtain ⟨f, hf⟩ : ∃ f : A ≅ A, f.inv = r • 𝟙 A :=
    ⟨⟨r⁻¹ • 𝟙 A, r • 𝟙 A, by simp [smul_smul, hr], by simp [smul_smul, hr]⟩, rfl⟩
  refine ⟨T.ofIso ε (Iso.refl A) f, fun {X} δ {n} x => ?_⟩
  have h := T.map_comp δ ε (T.ofIso ε (Iso.refl A) f) x (Ext.mk₀ (Iso.refl A).inv) (add_zero n)
  rwa [map_ofIso_inv, hf, Iso.refl_inv, Ext.comp_mk₀_id, Ext.mk₀_smul, Ext.smul_comp,
    Ext.mk₀_id_comp] at h

/-- Classes of least degree have transposes of least degree. -/
theorem subsingleton_ext_comm {A B : C} (δ : T.Dual A) (ε : T.Dual B) {n : ℕ}
    (h : ∀ q < n, Subsingleton (Ext.{w₁} A B q)) : ∀ q < n, Subsingleton (Ext.{w₁} B A q) :=
  fun q hq => (Equiv.ofBijective _ (T.bijective_map δ ε q)).symm.subsingleton_congr.2 (h q hq)

end Rescale

variable {k : Type t} [Field k]
  {C₁ : Type u₁} [Category.{v₁} C₁] [Abelian C₁] [Linear k C₁] [HasExt.{w₁} C₁]
  {C₂ : Type u₂} [Category.{v₂} C₂] [Abelian C₂] [Linear k C₂] [HasExt.{w₂} C₂]
  {D : Type u₃} [Category.{v₃} D] [Abelian D] [Linear k D] [HasExt.{w₃} D]
  (B : C₁ ⥤ C₂ ⥤ D) [∀ X, (B.obj X).Additive] [∀ X, (B.obj X).Linear k]
  [∀ X, PreservesFiniteLimits (B.obj X)] [∀ X, PreservesFiniteColimits (B.obj X)]
  [∀ Y, (B.flip.obj Y).Additive] [∀ Y, (B.flip.obj Y).Linear k]
  [∀ Y, PreservesFiniteLimits (B.flip.obj Y)] [∀ Y, PreservesFiniteColimits (B.flip.obj Y)]
  {T₁ : Transposition.{t, t₁} k C₁} {T₂ : Transposition.{t, t₂} k C₂}
  {T : Transposition.{t, t₃} k D} {O : C₂} (ω : T₂.Dual O) (ℓ : T₁.Lift T (B.flip.obj O))

/-- A self-duality of a product is **normalised**, up to a constant `r`, if the transposes of the
classes of least degree `O ⟶ C` multiplied with `A` are their transposes multiplied with `A`. -/
def IsLeft (r : k) {A : C₁} {C : C₂} (α : T₁.Dual A) (γ : T₂.Dual C)
    (ε : T.Dual ((B.obj A).obj C)) : Prop :=
  ∀ ⦃c : ℕ⦄ (x : Ext.{w₂} O C c), (∀ q < c, Subsingleton (Ext.{w₂} O C q)) →
    T.map (ℓ.dual α) ε (x.mapExactFunctor (B.obj A)) =
      r • (T₂.map ω γ x).mapExactFunctor (B.obj A)

variable {B ω ℓ} {A A' : C₁} {C : C₂} {α : T₁.Dual A} {α' : T₁.Dual A'} {γ : T₂.Dual C}
  {ε : T.Dual ((B.obj A).obj C)} {ε' : T.Dual ((B.obj A').obj C)}

/-- **The transpose of a product with `C`.** -/
theorem IsLeft.smul_map_eq [EnoughInjectives C₁] [EnoughInjectives C₂] {r s : k}
    (hε : IsLeft B ω ℓ r α γ ε) (hε' : IsLeft B ω ℓ s α' γ ε') {c : ℕ} {x : Ext.{w₂} O C c}
    (hx : x ≠ 0) (hc : ∀ q < c, Subsingleton (Ext.{w₂} O C q))
    (hC : ∀ e : C ⟶ C, ∃ r : k, r • 𝟙 C = e)
    (hB : ∀ n, Function.Surjective (product (k := k) B A C C A' n))
    (hB' : ∀ n, Function.Injective (product (k := k) B A C O A' n)) {n : ℕ}
    (hn : ∀ q < n, Subsingleton (Ext.{w₁} A' A q)) (y : Ext.{w₁} A A' n) :
    r • T.map ε ε' (y.mapExactFunctor (B.flip.obj C)) =
      s • (T₁.map α α' y).mapExactFunctor (B.flip.obj C) := by
  obtain ⟨z, hz⟩ := exists_mapExactFunctor_flip_eq B (hB n) hn hC
    (T.map ε ε' (y.mapExactFunctor (B.flip.obj C)))
  have hs : ((-1 : ℤ) ^ (n * c)) * (-1) ^ (n * c) = 1 := by rw [← mul_pow]; simp
  have h := smul_eq_of_comp ℓ α α' ε ε' (add_comm c n) (hε x hc) (hε' x hc) y
    (F := B.flip.obj C) hs ?_ (interchange B rfl (T₁.map α α' y) (T₂.map ω γ x)) hz.symm fun z hz =>
      (eq_zero_of_pairing_eq_zero B rfl (hB' (n + c)) hz).resolve_right fun h =>
        hx ((T₂.bijective_map ω γ c).1 (h.trans (map_zero _).symm))
  · rw [← hz]
    let F := (B.flip.obj C).mapExtLinearMap k A' A n
    exact (F.map_smul r z).symm.trans ((congrArg F h).trans (F.map_smul s _))
  · refine Eq.trans ?_ (congrArg ((-1 : ℤ) ^ (n * c) • ·) (interchange B rfl y x)).symm
    rw [smul_smul, hs, one_smul]

/-- **Normalised self-dualities of products exist**, if the classes `O ⟶ C` of least degree are a
line. -/
theorem exists_isLeft (α : T₁.Dual A) (γ : T₂.Dual C)
    (ε : T.Dual ((B.obj A).obj C)) (hA : ∀ e : A ⟶ A, ∃ r : k, r • 𝟙 A = e) (hA' : ¬ IsZero A)
    {c : ℕ} {x : Ext.{w₂} O C c} (hx : x ≠ 0) (hc : ∀ q < c, Subsingleton (Ext.{w₂} O C q))
    (hx' : ∀ y : Ext.{w₂} O C c, ∃ r : k, r • x = y)
    (hB : Function.Injective (product (k := k) B A O C A c))
    (hB' : Function.Surjective (product (k := k) B A C O A c)) :
    ∃ ε' : T.Dual ((B.obj A).obj C), IsLeft B ω ℓ 1 α γ ε' := by
  obtain ⟨y, hy⟩ := exists_mapExactFunctor_obj_eq B hB'
    (T₂.subsingleton_ext_comm ω γ hc) hA (T.map (ℓ.dual α) ε (x.mapExactFunctor (B.obj A)))
  obtain ⟨x', rfl⟩ := (T₂.bijective_map ω γ c).2 y
  obtain ⟨r, rfl⟩ := hx' x'
  rw [map_smul] at hy
  have hr : r ≠ 0 := by
    rintro rfl
    rw [zero_smul, Ext.mapExactFunctor_zero] at hy
    have h := (T.bijective_map (ℓ.dual α) ε c).1 (hy.symm.trans (map_zero _).symm)
    have h' : pairing (k := k) B (zero_add c) (Ext.mk₀ (𝟙 A)) x = 0 := by
      rw [pairing_apply, Ext.mapExactFunctor_mk₀, CategoryTheory.Functor.map_id, Ext.mk₀_id_comp, h]
    refine (eq_zero_of_pairing_eq_zero B (zero_add c) hB h').elim (fun h => hA' ?_) hx
    exact (IsZero.iff_id_eq_zero _).2 ((Ext.mk₀_eq_zero_iff _).1 h)
  obtain ⟨ε', hε'⟩ := T.exists_map_eq_smul ε (inv_ne_zero hr)
  refine ⟨ε', fun c' y hc' => ?_⟩
  by_cases hy' : y = 0
  · subst hy'
    rw [map_zero, Ext.mapExactFunctor_zero, Ext.mapExactFunctor_zero, map_zero, smul_zero]
  · obtain rfl : c' = c := by
      by_contra h
      rcases lt_or_gt_of_ne h with h | h
      · exact hy' ((hc _ h).elim _ _)
      · exact hx ((hc' _ h).elim _ _)
    obtain ⟨s, rfl⟩ := hx' y
    let F := (B.obj A).mapExtLinearMap k O C c'
    let G := (B.obj A).mapExtLinearMap k C O c'
    have h : T.map (ℓ.dual α) ε' (F x) = G (T₂.map ω γ x) := by
      refine (hε' _ _).trans ((congrArg (r⁻¹ • ·) (hy.symm.trans (G.map_smul r _))).trans ?_)
      rw [smul_smul, inv_mul_cancel₀ hr, one_smul]
    rw [one_smul]
    change T.map (ℓ.dual α) ε' (F (s • x)) = G (T₂.map ω γ (s • x))
    rw [map_smul, map_smul, map_smul, map_smul, h]

section Flip

variable {O₁ : C₁} {ω₁ : T₁.Dual O₁} {ℓ' : T₂.Lift T (B.flip.flip.obj O₁)} {s : k}
  (hs : T.map (ℓ.dual ω₁) (ℓ'.dual ω) (Ext.mk₀ (𝟙 ((B.obj O₁).obj O))) = s • Ext.mk₀ (𝟙 _))

include hs in
omit [∀ X, (B.obj X).Linear k] [∀ Y, (B.flip.obj Y).Linear k] in
/-- Where the product with the first variable lifts to dualities, these are normalised. -/
theorem isLeft_of_lift (γ : T₂.Dual C) : IsLeft B ω ℓ s ω₁ γ (ℓ'.dual γ) := fun c x _ => by
  have h := T.map_comp (ℓ.dual ω₁) (ℓ'.dual ω) (ℓ'.dual γ) (Ext.mk₀ (𝟙 ((B.obj O₁).obj O)))
    (x.mapExactFunctor (B.flip.flip.obj O₁)) (zero_add c)
  rw [hs, ℓ'.map_dual, Ext.comp_smul] at h
  exact (congrArg _ (Ext.mk₀_id_comp _).symm).trans (h.trans (congrArg _ (Ext.comp_mk₀_id _)))

include hs in
/-- **Normalised self-dualities are normalised in the other variable.** -/
theorem IsLeft.flip [EnoughInjectives C₁] [EnoughInjectives C₂] (hs' : s ≠ 0) {r : k}
    (hε : IsLeft B ω ℓ r α γ ε) {c : ℕ} {x : Ext.{w₂} O C c}
    (hx : x ≠ 0) (hc : ∀ q < c, Subsingleton (Ext.{w₂} O C q))
    (hC : ∀ e : C ⟶ C, ∃ r : k, r • 𝟙 C = e)
    (hB : ∀ n, Function.Surjective (product (k := k) B O₁ C C A n))
    (hB' : ∀ n, Function.Injective (product (k := k) B O₁ C O A n)) :
    IsLeft B.flip ω₁ ℓ' (s⁻¹ * r) γ α ε := fun n y hn => by
  have h := (isLeft_of_lift hs γ).smul_map_eq hε hx hc hC hB hB'
    (T₁.subsingleton_ext_comm ω₁ α hn) y
  rw [mul_smul, ← h, smul_smul, inv_mul_cancel₀ hs', one_smul]

end Flip

section Transfer

variable {C₀ : Type u₀} [Category.{v₀} C₀] [Abelian C₀] [Linear k C₀] [HasExt.{w₀} C₀]
  {D₀ : Type u₄} [Category.{v₄} D₀] [Abelian D₀] [Linear k D₀] [HasExt.{w₄} D₀]
  {B₀ : C₀ ⥤ C₂ ⥤ D₀} [∀ X, (B₀.obj X).Additive]
  [∀ X, PreservesFiniteLimits (B₀.obj X)] [∀ X, PreservesFiniteColimits (B₀.obj X)]
  [∀ Y, (B₀.flip.obj Y).Additive]
  [∀ Y, PreservesFiniteLimits (B₀.flip.obj Y)] [∀ Y, PreservesFiniteColimits (B₀.flip.obj Y)]
  {T₀ : Transposition.{t, t₀} k C₀} {S : Transposition.{t, t₄} k D₀}
  {ℓ₀ : T₀.Lift S (B₀.flip.obj O)} {J : D₀ ⥤ D} [J.Additive] [J.Linear k] [PreservesFiniteLimits J]
  [PreservesFiniteColimits J] (j : S.Lift T J) {M : C₀} {μ : T₀.Dual M}
  {δ : S.Dual ((B₀.obj M).obj C)} (τ : B₀.obj M ⋙ J ≅ B.obj A)

omit [∀ X, (B.obj X).Linear k] [∀ Y, (B.flip.obj Y).Linear k] in
/-- **The inverse image of a normalised self-duality is normalised.** -/
theorem IsLeft.transfer [EnoughInjectives C₂] {r s : k} (hδ : IsLeft B₀ ω ℓ₀ r μ γ δ)
    (hs : T.map (ℓ.dual α) (j.dual (ℓ₀.dual μ)) (Ext.mk₀ (τ.inv.app O)) =
      s • Ext.mk₀ (τ.hom.app O)) :
    IsLeft B ω ℓ (s * r) α γ (T.ofIso (j.dual δ) (τ.app C).symm (τ.app C)) := fun c x hc => by
  have h (X Y : C₂) {n : ℕ} (x : Ext.{w₂} X Y n) : x.mapExactFunctor (B.obj A) =
      (Ext.mk₀ (τ.inv.app X)).comp (((x.mapExactFunctor (B₀.obj M)).mapExactFunctor J).comp
        (Ext.mk₀ (τ.hom.app Y)) (add_zero n)) (zero_add n) := by
    rw [← LanglandsSatake.ExtAction.mapExactFunctor_comp_functor (B₀.obj M) J]
    exact Lift.mapExactFunctor_eq_of_iso τ.symm x
  have e : T.map (j.dual δ) (T.ofIso (j.dual δ) (τ.app C).symm (τ.app C))
      (Ext.mk₀ (τ.hom.app C)) = Ext.mk₀ (τ.inv.app C) :=
    T.map_ofIso_inv (j.dual δ) (τ.app C).symm (τ.app C)
  have h' := (J.mapExtLinearMap k _ _ c).map_smul r ((T₂.map ω γ x).mapExactFunctor (B₀.obj M))
  rw [h, h, T.map_comp _ (j.dual (ℓ₀.dual μ)), T.map_comp _ (j.dual δ), hs, e, j.map_dual, hδ x hc]
  refine (congrArg (fun z => ((Ext.mk₀ (τ.inv.app C)).comp z (zero_add c)).comp
    (s • Ext.mk₀ (τ.hom.app O)) (add_zero c)) h').trans ?_
  rw [Ext.comp_smul, Ext.comp_smul, Ext.smul_comp, smul_smul, Ext.comp_assoc_of_third_deg_zero]
  rfl

/-- **The transpose of a composite over a product of maps.** Let `x` be a class of least degree out
of the inverse image `A` of `M` and `y` a class with values in the product of `M` and `C`.  The
transpose of the composite of `x ⊠ C` with the inverse image of `y` is the composite of the
transposes, up to a constant. -/
theorem IsLeft.map_comp_eq [EnoughInjectives C₁] [EnoughInjectives C₂] {r s r' : k}
    (hδ : IsLeft B₀ ω ℓ₀ r μ γ δ) (hr : r ≠ 0) (hs : T.map (ℓ.dual α) (j.dual (ℓ₀.dual μ))
      (Ext.mk₀ (τ.inv.app O)) = s • Ext.mk₀ (τ.hom.app O)) (hs' : s ≠ 0)
    (hε : IsLeft B ω ℓ r' α' γ ε') {c : ℕ} {z : Ext.{w₂} O C c} (hz : z ≠ 0)
    (hc : ∀ q < c, Subsingleton (Ext.{w₂} O C q)) (hC : ∀ e : C ⟶ C, ∃ r : k, r • 𝟙 C = e)
    (hB : ∀ n, Function.Surjective (product (k := k) B A C C A' n))
    (hB' : ∀ n, Function.Injective (product (k := k) B A C O A' n)) {Y : D₀} (υ : S.Dual Y)
    {m n l : ℕ} (hn : ∀ q < n, Subsingleton (Ext.{w₁} A A' q)) (x : Ext.{w₁} A A' n)
    (y : Ext.{w₄} Y ((B₀.obj M).obj C) m) (h : m + n = l) (h' : n + m = l) :
    T.map (j.dual υ) ε' ((y.mapExactFunctor J).comp ((Ext.mk₀ (τ.hom.app C)).comp
        (x.mapExactFunctor (B.flip.obj C)) (zero_add n)) h) =
      ((s * r)⁻¹ * r') • ((T₁.map α α' x).mapExactFunctor (B.flip.obj C)).comp
        ((Ext.mk₀ (τ.inv.app C)).comp ((S.map υ δ y).mapExactFunctor J) (zero_add m)) h' := by
  have e : T.map (j.dual δ) (T.ofIso (j.dual δ) (τ.app C).symm (τ.app C))
      (Ext.mk₀ (τ.hom.app C)) = Ext.mk₀ (τ.inv.app C) :=
    T.map_ofIso_inv (j.dual δ) (τ.app C).symm (τ.app C)
  have h₁ := (hδ.transfer j τ hs).smul_map_eq hε hz hc hC hB hB'
    (T₁.subsingleton_ext_comm α α' hn) x
  have h₂ : T.map (T.ofIso (j.dual δ) (τ.app C).symm (τ.app C)) ε'
      (x.mapExactFunctor (B.flip.obj C)) =
        ((s * r)⁻¹ * r') • (T₁.map α α' x).mapExactFunctor (B.flip.obj C) := by
    rw [mul_smul, ← h₁, smul_smul, inv_mul_cancel₀ (mul_ne_zero hs' hr), one_smul]
  rw [T.map_comp _ (j.dual δ), T.map_comp _ (T.ofIso (j.dual δ) (τ.app C).symm (τ.app C)), e,
    j.map_dual, h₂, Ext.smul_comp, Ext.smul_comp, Ext.comp_assoc_of_second_deg_zero]

end Transfer

end SatakeTheory.Transposition
