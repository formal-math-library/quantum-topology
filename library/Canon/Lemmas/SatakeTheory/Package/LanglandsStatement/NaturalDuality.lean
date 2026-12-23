import Canon.Lemmas.CategoryTheory.Preadditive.DualityRetract
import Canon.Lemmas.LanglandsStatement.ExtensionByZero.Cohomology
import Canon.Lemmas.LanglandsStatement.SupportedExtUniv

/-!
# Duality from a natural bijection

A natural bijection `Hom(O, M) ≅ Hom(M, O⟦N⟧)^*` on a class of objects containing `O` is given by
composition followed by one functional, the image of the identity. For modules this makes the
Yoneda composition of `Ext^i(O, M)` with `Ext^j(M, O)`, `i + j = N`, a bijection onto the maps to
`Ext^N(O, O)` commuting with the endomorphisms of `O`: no connectedness is needed. Applied to the
natural bijection given by `f_! = f_*` for a proper map to the point, this is Poincaré duality.

## Main results

* `LanglandsStatement.exists_trace_of_natBijective`: the functional.
* `LanglandsStatement.bijective_ext_comp_of_natBijective`: the pairing of extensions.
* `LanglandsStatement.subsingleton_ext_of_natBijective`: no extensions above degree `N`.
* `LanglandsStatement.bijective_equivariantOfExt_univ`: `H^e = H_c^e` on the whole space.
-/

noncomputable section

open CategoryTheory Abelian Limits

universe w' w v u t u₀

namespace SatakePackage.LanglandsStatement

open _root_.LanglandsStatement

variable {k : Type t} [Field k]

/-- A natural bijection `Hom(O, M) ≅ Hom(M, O')^*` is composition followed by a functional. -/
theorem exists_trace_of_natBijective {D : Type u} [Category.{v} D] [Preadditive D] [Linear k D]
    {O O' : D} {P : ObjectProperty D} (hO : P O)
    (Φ : ∀ M, (O ⟶ M) → Module.Dual k (M ⟶ O'))
    (hbij : ∀ M, P M → Function.Bijective (Φ M))
    (hnat : ∀ ⦃M M'⦄, P M → P M' → ∀ (x : O ⟶ M) (f : M ⟶ M') (y : M' ⟶ O'),
      Φ M' (x ≫ f) y = Φ M x (f ≫ y)) :
    ∃ τ : Module.Dual k (O ⟶ O'), ∀ M, P M → Function.Bijective
      fun x : O ⟶ M => τ.comp (Linear.leftComp k O' x) := by
  refine ⟨Φ O (𝟙 O), fun M hM => ?_⟩
  have : (fun x : O ⟶ M => (Φ O (𝟙 O)).comp (Linear.leftComp k O' x)) = Φ M := by
    refine funext fun x => LinearMap.ext fun y => ?_
    simpa using (hnat hO hM (𝟙 O) x y).symm
  rw [this]
  exact hbij M hM

variable {C : Type u} [Category.{v} C] [Abelian C] [Linear k C] [HasExt.{w} C]
  [HasDerivedCategory.{w'} C]

open DerivedCategory

variable (O : C) (N : ℕ) {P : ObjectProperty (DerivedCategory C)}
  (hO : P ((singleFunctor C 0).obj O))
  (Φ : ∀ M, ((singleFunctor C 0).obj O ⟶ M) →
    Module.Dual k (M ⟶ ((singleFunctor C 0).obj O)⟦(N : ℤ)⟧))
  (hbij : ∀ M, P M → Function.Bijective (Φ M))
  (hnat : ∀ ⦃M M'⦄, P M → P M' → ∀ (x : (singleFunctor C 0).obj O ⟶ M) (f : M ⟶ M')
    (y : M' ⟶ ((singleFunctor C 0).obj O)⟦(N : ℤ)⟧), Φ M' (x ≫ f) y = Φ M x (f ≫ y))

include hO hbij hnat in
/-- A natural duality in the derived category makes composition of extensions followed by one
functional a perfect pairing. -/
theorem bijective_ext_comp_of_natBijective :
    ∃ τ : Module.Dual k (Ext O O N), ∀ M : C,
      (∀ a : ℤ, P (((singleFunctor C 0).obj M)⟦a⟧)) → ∀ i j (h : i + j = N),
        Function.Bijective fun x : Ext O M i => τ.comp (LanglandsStatement.yonedaMap k O N M i j h
            x) := by
  obtain ⟨τ, hτ⟩ := exists_trace_of_natBijective hO Φ hbij hnat
  refine ⟨τ.comp (Ext.homLinearEquiv (R := k)).toLinearMap, fun M hM i j h => ?_⟩
  let S := (singleFunctor C 0).obj O
  let L := (singleFunctor C 0).obj M
  -- shifting identifies the maps `M ⟶ O⟦j⟧` with the maps `M⟦i⟧ ⟶ O⟦N⟧`
  let ε := (shiftFunctorAdd' (DerivedCategory C) (j : ℤ) i N (by omega)).app S
  let e : Ext M O j → (L⟦(i : ℤ)⟧ ⟶ S⟦(N : ℤ)⟧) := fun y => y.hom⟦(i : ℤ)⟧' ≫ ε.inv
  have hadd : ∀ y y', e (y + y') = e y + e y' := fun y y' => by simp [e]
  have he : Function.Bijective e :=
    ((Ext.homEquiv.trans (Functor.FullyFaithful.ofFullyFaithful (shiftFunctor (DerivedCategory C)
      (i : ℤ))).homEquiv).trans ε.symm.homToEquiv).bijective
  let E : Ext M O j ≃ₗ[k] (L⟦(i : ℤ)⟧ ⟶ S⟦(N : ℤ)⟧) := LinearEquiv.ofBijective
    { toFun := e, map_add' := hadd, map_smul' := fun c y => by simp [e] } he
  have := ((LinearEquiv.dualMap E).bijective.comp (hτ _ (hM i))).comp
    (Ext.homEquiv (X := O) (Y := M) (n := i)).bijective
  convert this using 1
  refine funext fun x => LinearMap.ext fun y => ?_
  simp [E, e, ε, S, L, yonedaMap_apply, ShiftedHom.comp]

omit [Linear k C] [HasExt.{w} C] in
/-- There are no maps into a negative shift between objects in degree zero. -/
theorem subsingleton_hom_shift_of_neg (X Y : C) {a : ℤ} (ha : a < 0) :
    Subsingleton ((singleFunctor C 0).obj X ⟶ ((singleFunctor C 0).obj Y)⟦a⟧) := by
  have := (TStructure.t (C := C)).isGE_shift ((singleFunctor C 0).obj Y) 0 a (-a) (by omega)
  exact subsingleton_of_forall_eq 0 fun f =>
    TStructure.t.zero_of_isLE_of_isGE f 0 (-a) (by omega) inferInstance this

include hbij in
/-- A natural duality in the derived category kills extensions above degree `N` on both sides. -/
theorem subsingleton_ext_of_natBijective (M : C)
    (hM : ∀ a : ℤ, P (((singleFunctor C 0).obj M)⟦a⟧)) {i : ℕ} (hi : N < i) :
    Subsingleton (Ext O M i) ∧ Subsingleton (Ext M O i) := by
  let S := (singleFunctor C 0).obj O
  let L := (singleFunctor C 0).obj M
  let shift (X Y : DerivedCategory C) (a : ℤ) := (Functor.FullyFaithful.ofFullyFaithful
    (shiftFunctor (DerivedCategory C) a)).homEquiv (X := X) (Y := Y)
  constructor
  · -- `L⟦i⟧ ⟶ O⟦N⟧` is a map into a negative shift
    have : Subsingleton (L⟦(i : ℤ)⟧ ⟶ S⟦(N : ℤ)⟧) :=
      have := subsingleton_hom_shift_of_neg M O (a := (N : ℤ) - i) (by omega)
      (((shift L _ (i : ℤ)).trans
        ((shiftFunctorAdd' (DerivedCategory C) ((N : ℤ) - i) i N (by omega)).app S).symm.homToEquiv)
          ).symm.injective.subsingleton
    have : Subsingleton (S ⟶ L⟦(i : ℤ)⟧) := (hbij _ (hM i)).1.subsingleton
    exact Ext.homEquiv.injective.subsingleton
  · -- the dual of the maps `L⟦N - i⟧ ⟶ O⟦N⟧` is a space of maps into a negative shift
    have := subsingleton_hom_shift_of_neg O M (a := (N : ℤ) - i) (by omega)
    have hdual : Subsingleton (Module.Dual k (L⟦(N : ℤ) - i⟧ ⟶ S⟦(N : ℤ)⟧)) :=
      (hbij _ (hM _)).2.subsingleton
    have hz : Subsingleton (L⟦(N : ℤ) - i⟧ ⟶ S⟦(N : ℤ)⟧) := subsingleton_of_forall_eq 0 fun f =>
      (Module.forall_dual_apply_eq_zero_iff k f).1 fun φ => by
        rw [Subsingleton.elim φ 0, LinearMap.zero_apply]
    have : Subsingleton (L ⟶ S⟦(i : ℤ)⟧) := ((shift L _ ((N : ℤ) - i)).trans
      ((shiftFunctorAdd' (DerivedCategory C) (i : ℤ) ((N : ℤ) - i) N (by omega)).app
        S).symm.homToEquiv).injective.subsingleton
    exact Ext.homEquiv.injective.subsingleton

section

variable {X : TopCat.{u₀}} {R : Sheaf (Opens.grothendieckTopology X) RingCat.{u₀}}
  [Linear k (SheafOfModules.{u₀} R)] [HasExt.{w} (SheafOfModules.{u₀} R)]
  {O M : SheafOfModules.{u₀} R} {n : ℕ}

/-- With a functional making composition perfect for `M` and for `O`, restriction to the whole
space is bijective onto the maps commuting with the endomorphisms of `O`. -/
theorem bijective_equivariantOfExt_univ {Y : Set X} (hY : IsClosed Y) (hYu : Y = Set.univ)
    (τ : Module.Dual k (Ext O O (2 * n)))
    (hperfect : ∀ i j (h : i + j = 2 * n),
      Function.Bijective fun x : Ext O M i => τ.comp (LanglandsStatement.yonedaMap k O (2 * n) M i j
          h x))
    (hτ : Function.Injective
      fun z : Ext O O (2 * n) => τ.comp (LanglandsStatement.yonedaMap k O (2 * n) O (2 * n) 0
          (add_zero _) z))
    (hOM : ∀ i, 2 * n < i → Subsingleton (Ext O M i))
    (hMO : ∀ i, 2 * n < i → Subsingleton (Ext M O i)) (e : ℤ) :
    Function.Bijective ((SupportDual.equivariantOfExt (k := k) O hY n e).app M).hom := by
  subst hYu
  have := isIso_restrictToClosed_univ (M := M)
  let r := IntExt.precomp (k := k) (restrictToClosed M hY) O ((n : ℤ) - e)
  let r' := IntExt.precomp (k := k) (inv (restrictToClosed M hY)) O ((n : ℤ) - e)
  have hrr' : ∀ b, r' (r b) = b := fun b => by
    simp [r, r', ← IntExt.precomp_comp, IntExt.precomp_id]
  have hr'r : ∀ b, r (r' b) = b := fun b => by
    simp [r, r', ← IntExt.precomp_comp, IntExt.precomp_id]
  -- the pairing followed by the functional is perfect
  have key : Function.Bijective fun a : IntExt O M ((n : ℤ) + e) =>
      τ.comp (IntExt.comp (k := k) O M ((n : ℤ) + e) ((n : ℤ) - e) (2 * n) (by push_cast; ring)
        a) := by
    obtain hp | hp := lt_or_ge ((n : ℤ) + e) 0
    · have := subsingleton_intExt (A := O) (B := M) hp
      have : Subsingleton (IntExt M O ((n : ℤ) - e)) := ⟨fun φ φ' => funext fun m =>
        (hMO m.1 (by have := m.2; omega)).elim _ _⟩
      exact ⟨fun _ _ _ => Subsingleton.elim _ _, fun φ => ⟨0, LinearMap.ext fun b => by
        simp [Subsingleton.elim b 0]⟩⟩
    obtain hq | hq := lt_or_ge ((n : ℤ) - e) 0
    · have := subsingleton_intExt (A := M) (B := O) hq
      have : Subsingleton (IntExt O M ((n : ℤ) + e)) := ⟨fun φ φ' => funext fun m =>
        (hOM m.1 (by have := m.2; omega)).elim _ _⟩
      exact ⟨fun _ _ _ => Subsingleton.elim _ _, fun φ => ⟨0, LinearMap.ext fun b => by
        simp [Subsingleton.elim b 0]⟩⟩
    let e₁ := intExtEquiv (k := k) O M (Int.toNat_of_nonneg hp)
    let e₂ := intExtEquiv (k := k) M O (Int.toNat_of_nonneg hq)
    convert ((LinearEquiv.dualMap e₂).bijective.comp
      (hperfect ((n : ℤ) + e).toNat ((n : ℤ) - e).toNat (by omega))).comp e₁.bijective using 1
    refine funext fun a => LinearMap.ext fun b => ?_
    simp [e₁, e₂, intExtEquiv, IntExt.comp, hp, show e ≤ n by omega, yonedaMap_apply]
  refine ⟨fun a a' h => key.1 (LinearMap.ext fun b => ?_), fun φ => ?_⟩
  · have h' : IntExt.comp (k := k) O M ((n : ℤ) + e) ((n : ℤ) - e) (2 * n) (by push_cast; ring)
        a (r (r' b)) = IntExt.comp (k := k) O M ((n : ℤ) + e) ((n : ℤ) - e) (2 * n)
        (by push_cast; ring) a' (r (r' b)) :=
      LinearMap.congr_fun (congrArg Subtype.val h) (r' b)
    rw [hr'r b] at h'
    exact congrArg τ h'
  obtain ⟨φ, hφ⟩ := φ
  obtain ⟨a, ha⟩ := key.2 (τ.comp (φ.comp r'))
  refine ⟨a, Subtype.ext (LinearMap.ext fun b => sub_eq_zero.1 (hτ (LinearMap.ext fun f => ?_)))⟩
  -- test the difference against the endomorphisms of `O`
  obtain ⟨g, rfl⟩ := (Ext.mk₀_bijective O O).2 f
  simp only [map_zero, LinearMap.zero_apply, yonedaMap_apply, map_sub, LinearMap.sub_apply,
    LinearMap.comp_apply]
  rw [sub_eq_zero, ← hφ g b]
  refine (congrArg τ (IntExt.comp_postcomp (k := k) O M ((n : ℤ) + e) ((n : ℤ) - e) (2 * n)
    (by push_cast; ring) g a (r b)).symm).trans ?_
  rw [← IntExt.precomp_postcomp]
  have h' := LinearMap.congr_fun ha (r (IntExt.postcomp (k := k) _ g _ b))
  simp only [LinearMap.comp_apply, hrr'] at h'
  exact h'

variable [HasDerivedCategory.{w'} (SheafOfModules.{u₀} R)]
  {P : ObjectProperty (DerivedCategory (SheafOfModules.{u₀} R))} [P.IsClosedUnderIsomorphisms]

/-- A natural duality of `O` and `O⟦2n⟧` makes restriction to the whole space bijective onto the
maps commuting with the endomorphisms of `O`. -/
theorem bijective_equivariantOfExt_univ_of_hasNatDuality
    (hO : ∀ a : ℤ, P (((singleFunctor _ 0).obj O)⟦a⟧))
    (hd : HasNatDuality P k ((singleFunctor _ 0).obj O)
      (((singleFunctor _ 0).obj O)⟦((2 * n : ℕ) : ℤ)⟧))
    (hM : ∀ a : ℤ, P (((singleFunctor _ 0).obj M)⟦a⟧)) {Y : Set X} (hY : IsClosed Y)
    (hYu : Y = Set.univ) (e : ℤ) :
    Function.Bijective ((SupportDual.equivariantOfExt (k := k) O hY n e).app M).hom := by
  obtain ⟨Φ, hbij, hnat⟩ := hd
  have hO₀ : P ((singleFunctor _ 0).obj O) := P.prop_of_iso ((shiftFunctorZero _ ℤ).app _) (hO 0)
  obtain ⟨τ, hτ⟩ := bijective_ext_comp_of_natBijective O (2 * n) hO₀ Φ hbij hnat
  have h := fun i (hi : 2 * n < i) => subsingleton_ext_of_natBijective _ _ Φ hbij M hM hi
  exact bijective_equivariantOfExt_univ hY hYu τ (hτ M hM) (hτ _ hO _ 0 (add_zero _)).1
    (fun i hi => (h i hi).1) (fun i hi => (h i hi).2) e

end

end SatakePackage.LanglandsStatement
