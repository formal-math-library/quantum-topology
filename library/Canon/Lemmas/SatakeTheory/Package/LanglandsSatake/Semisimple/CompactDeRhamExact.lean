import Canon.LanglandsStatement.CompactSupportDeRham
import Canon.Lemmas.SatakeTheory.Package.LanglandsStatement.NaturalDuality

/-!
# Exactness of compactly supported de Rham cohomology

With a perfect trace, `H_c^j(Z, -)` is on each part the dual of the extensions with supports in
`Z`, so it is exact in the middle on short exact sequences of D-modules, and it keeps injections
and surjections when the extensions in the neighbouring degree vanish.

## Main results

* `LanglandsSatake.exact_compactDeRham`
* `LanglandsSatake.injective_compactDeRham`, `LanglandsSatake.surjective_compactDeRham`
-/

noncomputable section

universe u w

open CategoryTheory Limits Abelian AlgebraicGeometry DerivedGeometry ClassicalLanglands
  LanglandsStatement SatakePackage.LanglandsStatement DerivedCategory

namespace SatakePackage.LanglandsSatake

section Degree

variable {k : Type u} [Field k] {C : Type*} [Category C] [Abelian C] [Linear k C] [HasExt C]
  {S : ShortComplex C} (hS : S.ShortExact) (O : C)

include hS in
/-- Extensions into a fixed object are exact in the middle in an integer degree. -/
theorem exact_intExt_precomp (i : ℤ) :
    Function.Exact (IntExt.precomp (k := k) S.g O i) (IntExt.precomp (k := k) S.f O i) := by
  refine fun φ => ⟨fun h => ?_, ?_⟩
  · choose ψ hψ using fun m => Ext.contravariant_sequence_exact₂ hS O (φ m) (congrFun h m)
    exact ⟨ψ, funext hψ⟩
  · rintro ⟨ψ, rfl⟩
    rw [← IntExt.precomp_comp, S.zero]
    exact funext fun m => by simp [IntExt.precomp]

include hS in
/-- Extensions into a fixed object from the quotient inject when those from the submodule vanish
one degree below. -/
theorem injective_intExt_precomp (i : ℤ)
    (h : ∀ p : ℕ, (p : ℤ) + 1 = i → Subsingleton (Ext S.X₁ O p)) :
    Function.Injective (IntExt.precomp (k := k) S.g O i) := by
  refine (injective_iff_map_eq_zero _).2 fun φ hφ => funext fun ⟨m, hm⟩ => ?_
  rcases Nat.eq_zero_or_pos m with rfl | h0
  · have := hS.epi_g
    exact Ext.precomp_mk₀_injective_of_epi O S.g ((congrFun hφ ⟨0, hm⟩).trans
      (map_zero ((Ext.mk₀ S.g).precomp O (zero_add 0))).symm)
  · obtain ⟨p, rfl⟩ : ∃ p, m = 1 + p := ⟨m - 1, by omega⟩
    have := h p (by push_cast at hm; omega)
    obtain ⟨a, ha⟩ := Ext.contravariant_sequence_exact₃ hS O (φ ⟨1 + p, hm⟩)
      (congrFun hφ ⟨1 + p, hm⟩) rfl
    rw [← ha, Subsingleton.elim a 0, Ext.comp_zero]
    rfl

include hS in
/-- Extensions into a fixed object restrict onto those from the submodule when those from the
quotient vanish one degree above. -/
theorem surjective_intExt_precomp (i : ℤ)
    (h : ∀ p : ℕ, (p : ℤ) = i + 1 → Subsingleton (Ext S.X₃ O p)) :
    Function.Surjective (IntExt.precomp (k := k) S.f O i) := by
  intro φ
  choose ψ hψ using fun m : { m : ℕ // (m : ℤ) = i } =>
    have := h (1 + m.1) (by have := m.2; push_cast; omega)
    Ext.contravariant_sequence_exact₁ hS O (φ m) rfl (Subsingleton.elim _ _)
  exact ⟨ψ, funext hψ⟩

end Degree

section Trace

attribute [local instance low] CategoryTheory.sheafToPresheaf_isRightAdjoint

variable {k : Type u} [Field k] {T : TopCat.{u}}
  {R : Sheaf (Opens.grothendieckTopology T) RingCat.{u}} [Linear k (SheafOfModules.{u} R)]
  [HasExt.{u} (SheafOfModules.{u} R)] {O : SheafOfModules.{u} R} {n : ℕ}
  (τ : Ext.{u} O O (2 * n) →ₗ[k] k)
  (hτ : Function.Bijective ((yonedaMap k O (2 * n) O (2 * n) 0 (add_zero _)).compr₂ τ))
  {Z : Set T} (hZ : IsLocallyClosed Z) (j : ℤ) {S : ShortComplex (SheafOfModules.{u} R)}
  (hS : S.ShortExact)

/-- The functionals of equivariant maps are natural in the module. -/
theorem functional_map {M N : SheafOfModules.{u} R} (f : M ⟶ N)
    (φ : (SupportDual.equivariantFunctor k O hZ n j).obj M) :
    SupportDual.functional τ hZ j (((SupportDual.equivariantFunctor k O hZ n j).map f).hom φ) =
      (IntExt.precomp (k := k) ((extendByZero hZ).map f) O _).dualMap
        (SupportDual.functional τ hZ j φ) :=
  rfl

include hτ hS in
/-- Equivariant maps are exact in the middle. -/
theorem exact_equivariant :
    Function.Exact ((SupportDual.equivariantFunctor k O hZ n j).map S.f).hom
      ((SupportDual.equivariantFunctor k O hZ n j).map S.g).hom := by
  have hx := exact_intExt_precomp (k := k) (shortExact_map_extendByZero hZ hS) O ((n : ℤ) - j)
  have hb := fun M => SupportDual.bijective_functional (M := M) τ hτ hZ j
  refine fun y => ⟨fun hy => ?_, ?_⟩
  · have hzero := (functional_map τ hZ j S.g y).symm.trans ((congrArg _ hy).trans (map_zero _))
    have hmem : SupportDual.functional τ hZ j y ∈
        (IntExt.precomp (k := k) ((extendByZero hZ).map S.f) O ((n : ℤ) - j)).dualMap.range := by
      rw [LinearMap.range_dualMap_eq_dualAnnihilator_ker, Submodule.mem_dualAnnihilator]
      intro b hb'
      obtain ⟨c, rfl⟩ := (hx b).1 hb'
      exact LinearMap.congr_fun hzero c
    obtain ⟨ξ, hξ⟩ := hmem
    obtain ⟨x, rfl⟩ := (hb S.X₁).2 ξ
    exact ⟨x, (hb S.X₂).1 ((functional_map τ hZ j _ x).trans hξ)⟩
  · rintro ⟨x, rfl⟩
    refine (hb S.X₃).1 (LinearMap.ext fun c => ?_)
    refine ((LinearMap.congr_fun (functional_map τ hZ j S.g _) c).trans
      (LinearMap.congr_fun (functional_map τ hZ j S.f x) _)).trans ?_
    refine Eq.trans ?_ (LinearMap.congr_fun (map_zero (SupportDual.functional τ hZ j)) c).symm
    exact (congrArg (SupportDual.functional τ hZ j x) (hx.apply_apply_eq_zero c)).trans
      (map_zero (SupportDual.functional τ hZ j x))

include hτ hS in
/-- Equivariant maps keep injections when the extensions of the quotient vanish one degree
above. -/
theorem injective_equivariant
    (h : ∀ p : ℕ, (p : ℤ) = n - j + 1 → Subsingleton (Ext ((extendByZero hZ).obj S.X₃) O p)) :
    Function.Injective ((SupportDual.equivariantFunctor k O hZ n j).map S.f).hom := fun a b hab =>
  (SupportDual.bijective_functional τ hτ hZ j).1
    (LinearMap.dualMap_injective_of_surjective
      (surjective_intExt_precomp (k := k) (shortExact_map_extendByZero hZ hS) O _ h)
      (((functional_map τ hZ j _ a).symm.trans (congrArg _ hab)).trans (functional_map τ hZ j _ b)))

include hτ hS in
/-- Equivariant maps keep surjections when the extensions of the submodule vanish one degree
below. -/
theorem surjective_equivariant
    (h : ∀ p : ℕ, (p : ℤ) + 1 = n - j → Subsingleton (Ext ((extendByZero hZ).obj S.X₁) O p)) :
    Function.Surjective ((SupportDual.equivariantFunctor k O hZ n j).map S.g).hom := by
  intro y
  obtain ⟨ξ, hξ⟩ := LinearMap.dualMap_surjective_of_injective
    (injective_intExt_precomp (k := k) (shortExact_map_extendByZero hZ hS) O _ h)
    (SupportDual.functional τ hZ j y)
  obtain ⟨x, rfl⟩ := (SupportDual.bijective_functional τ hτ hZ j).2 ξ
  exact ⟨x, (SupportDual.bijective_functional τ hτ hZ j).1 ((functional_map τ hZ j _ x).trans hξ)⟩

end Trace

section Product

variable {C : Type*} [Category C] {R : Type u} [Ring R] {A B D : C}

/-- A functor to modules takes a pair of maps to an exact pair. -/
def ExactOn (F : C ⥤ ModuleCat.{u} R) (f : A ⟶ B) (g : B ⟶ D) : Prop :=
  Function.Exact (F.map f).hom (F.map g).hom

/-- A functor to modules takes a map to an injection. -/
def InjectiveOn (F : C ⥤ ModuleCat.{u} R) (f : A ⟶ B) : Prop :=
  Function.Injective (F.map f).hom

/-- A functor to modules takes a map to a surjection. -/
def SurjectiveOn (F : C ⥤ ModuleCat.{u} R) (f : A ⟶ B) : Prop :=
  Function.Surjective (F.map f).hom

/-- A functor to modules vanishes on an object. -/
def TrivialOn (F : C ⥤ ModuleCat.{u} R) (A : C) : Prop :=
  Subsingleton (F.obj A)

variable {F : ℕ → C ⥤ ModuleCat.{u} R} {f : A ⟶ B} {g : B ⟶ D}

/-- Products of exact pairs are exact. -/
theorem exactOn_moduleProduct (h : ∀ n, ExactOn (F n) f g) : ExactOn (moduleProduct F) f g := by
  refine fun y => ⟨fun hy => ?_, ?_⟩
  · choose x hx using fun n => (h n (y n)).1 (congrFun hy n)
    exact ⟨x, funext hx⟩
  · rintro ⟨x, rfl⟩
    exact funext fun n => (h n _).2 ⟨x n, rfl⟩

/-- Products of injections are injective. -/
theorem injectiveOn_moduleProduct (h : ∀ n, InjectiveOn (F n) f) :
    InjectiveOn (moduleProduct F) f := fun _ _ hab => funext fun n => h n (congrFun hab n)

/-- Products of surjections are surjective. -/
theorem surjectiveOn_moduleProduct (h : ∀ n, SurjectiveOn (F n) f) :
    SurjectiveOn (moduleProduct F) f := fun y => by
  choose x hx using fun n => h n (y n)
  exact ⟨x, funext hx⟩

/-- The factors of a product that vanishes on an object vanish on it. -/
theorem trivialOn_of_moduleProduct (h : TrivialOn (moduleProduct F) A) (n : ℕ) :
    TrivialOn (F n) A :=
  have : Subsingleton (∀ n, (F n).obj A) := h
  (Function.surjective_eval (β := fun m => ((F m).obj A : Type u)) n).subsingleton

end Product

section Duality

attribute [local instance low] CategoryTheory.sheafToPresheaf_isRightAdjoint

variable {k : Type u} [Field k] {T : TopCat.{u}}
  {R : Sheaf (Opens.grothendieckTopology T) RingCat.{u}}
  [Linear k (SheafOfModules.{u} R)] [HasExt.{u} (SheafOfModules.{u} R)]
  [HasDerivedCategory.{w} (SheafOfModules.{u} R)]
  {P : ObjectProperty (DerivedCategory (SheafOfModules.{u} R))} [P.IsClosedUnderIsomorphisms]
  {O : SheafOfModules.{u} R} {n : ℕ}
  (hO : ∀ a : ℤ, P (((singleFunctor (SheafOfModules.{u} R) 0).obj O)⟦a⟧))
  (hd : HasNatDuality P k ((singleFunctor (SheafOfModules.{u} R) 0).obj O)
    (((singleFunctor (SheafOfModules.{u} R) 0).obj O)⟦((2 * n : ℕ) : ℤ)⟧))
  {Z : Set T} (hZ : IsLocallyClosed Z) (j : ℤ) {S : ShortComplex (SheafOfModules.{u} R)}
  (hS : S.ShortExact)

include hO hd in
/-- A natural duality of `O` and `O⟦2n⟧` gives a perfect trace. -/
theorem exists_trace_of_hasNatDuality : ∃ τ : Ext O O (2 * n) →ₗ[k] k,
    Function.Bijective ((yonedaMap k O (2 * n) O (2 * n) 0 (add_zero _)).compr₂ τ) := by
  obtain ⟨Φ, hbij, hnat⟩ := hd
  obtain ⟨τ, hτ⟩ := bijective_ext_comp_of_natBijective O (2 * n)
    (P.prop_of_iso ((shiftFunctorZero _ ℤ).app _) (hO 0)) Φ hbij hnat
  exact ⟨τ, hτ _ hO _ 0 (add_zero _)⟩

include hO hd hS

/-- Equivariant maps are exact in the middle for a natural duality of `O` and `O⟦2n⟧`. -/
theorem exactOn_equivariantFunctor :
    ExactOn (SupportDual.equivariantFunctor k O hZ n j) S.f S.g :=
  (exists_trace_of_hasNatDuality hO hd).elim fun τ hτ => exact_equivariant τ hτ hZ j hS

/-- Equivariant maps keep injections for a natural duality of `O` and `O⟦2n⟧` when they vanish on
the quotient one degree below. -/
theorem injectiveOn_equivariantFunctor
    (h : TrivialOn (SupportDual.equivariantFunctor k O hZ n (j - 1)) S.X₃) :
    InjectiveOn (SupportDual.equivariantFunctor k O hZ n j) S.f :=
  (exists_trace_of_hasNatDuality hO hd).elim fun τ hτ =>
    have : Subsingleton (SupportDual.equivariant (k := k) O S.X₃ hZ n (j - 1)) := h
    injective_equivariant τ hτ hZ j hS fun _ hp =>
      subsingleton_ext_of_equivariant τ hτ hZ (j := j - 1) (by omega)

/-- Equivariant maps keep surjections for a natural duality of `O` and `O⟦2n⟧` when they vanish on
the submodule one degree above. -/
theorem surjectiveOn_equivariantFunctor
    (h : TrivialOn (SupportDual.equivariantFunctor k O hZ n (j + 1)) S.X₁) :
    SurjectiveOn (SupportDual.equivariantFunctor k O hZ n j) S.g :=
  (exists_trace_of_hasNatDuality hO hd).elim fun τ hτ =>
    have : Subsingleton (SupportDual.equivariant (k := k) O S.X₁ hZ n (j + 1)) := h
    surjective_equivariant τ hτ hZ j hS fun _ hp =>
      subsingleton_ext_of_equivariant τ hτ hZ (j := j + 1) (by omega)

end Duality

attribute [local instance] SheafOfModules.hasExt

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))} [Smooth X.hom]
  [IsProper X.hom] [HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf X))]
  (P : ObjectProperty (DerivedCategory (SheafOfModules.{u} (differentialOperatorSheaf X))))
  [P.IsClosedUnderIsomorphisms]
  (hO : ∀ n (a : ℤ), P (((singleFunctor _ 0).obj (structureModuleOfDim X n))⟦a⟧))
  (hd : ∀ n, HasNatDuality P k ((singleFunctor _ 0).obj (structureModuleOfDim X n))
    (((singleFunctor _ 0).obj (structureModuleOfDim X n))⟦((2 * n : ℕ) : ℤ)⟧))
  {Z : Set X.left} (hZ : IsLocallyClosed Z) (j : ℤ)
  {S : ShortComplex (SheafOfModules.{u} (differentialOperatorSheaf X))} (hS : S.ShortExact)

include hO hd hS

/-- **Compactly supported cohomology is exact in the middle.** -/
theorem exact_compactDeRham :
    Function.Exact ((compactDeRham X hZ j).map S.f).hom ((compactDeRham X hZ j).map S.g).hom :=
  exactOn_moduleProduct fun n => exactOn_equivariantFunctor (hO n) (hd n) hZ j hS

/-- **Compactly supported cohomology keeps injections** when the quotient has none one degree
below. -/
theorem injective_compactDeRham (h : Subsingleton ((compactDeRham X hZ (j - 1)).obj S.X₃)) :
    Function.Injective ((compactDeRham X hZ j).map S.f).hom :=
  injectiveOn_moduleProduct fun n => injectiveOn_equivariantFunctor (hO n) (hd n) hZ j hS
    (trivialOn_of_moduleProduct h n)

/-- **Compactly supported cohomology keeps surjections** when the submodule has none one degree
above. -/
theorem surjective_compactDeRham (h : Subsingleton ((compactDeRham X hZ (j + 1)).obj S.X₁)) :
    Function.Surjective ((compactDeRham X hZ j).map S.g).hom :=
  surjectiveOn_moduleProduct fun n => surjectiveOn_equivariantFunctor (hO n) (hd n) hZ j hS
    (trivialOn_of_moduleProduct h n)

end SatakePackage.LanglandsSatake

end
