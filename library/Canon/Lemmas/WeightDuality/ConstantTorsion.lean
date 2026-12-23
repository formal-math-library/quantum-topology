import Canon.Lemmas.StatementNotions.WebsterWilliamson.AdicHom.FractionSheaf
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Site.ConstantPresheaves
import Canon.Lemmas.WeightDuality.TorsionExt

/-!
# Extensions of torsion sheaves by the quotient of the fraction field

Let `R` be a Noetherian domain with fraction field `K`, and `a ≠ 0`. Multiplication by `a` is
surjective on `K ⧸ R` with kernel `R ⧸ a`, and the same holds for the constant sheaves on a quotient
stack. So the sheaves `Ext^j(V, K ⧸ R)` of torsion sheaves `V` are constructible if this holds for
`R ⧸ a`.

## Main result

* `WeightDuality.constructibleSheaf_extSheaf_fractionQuotient`
-/

open CategoryTheory DerivedCategory Limits Opposite WebsterWilliamson QuotientStack
open Supplements.WebsterWilliamson StatementNotions.WebsterWilliamson

noncomputable section

namespace WeightDuality

/-- Multiplication by `a` is surjective on the quotient of the fraction field by `R`, with kernel
`R ⧸ a`. -/
theorem exists_shortExact_fractionQuotient {R : Type} [CommRing R] [IsDomain R] {a : R}
    (ha : a ≠ 0) :
    ∃ (f : (ModuleCat.restrictScalars.{0} (algebraMap R (R ⧸ Ideal.span {a}))).obj
        (.of _ (R ⧸ Ideal.span {a})) ⟶ ModuleCat.of R (FractionQuotient R))
      (w : f ≫ (a • 𝟙 _) = 0), (ShortComplex.mk f (a • 𝟙 _) w).ShortExact := by
  let e := Submodule.quotEquivOfEq _ _ (pow_one (Ideal.span {a})).symm
  let f := FractionQuotient.ofPow ha 1 ∘ₗ e.toLinearMap
  have h : Function.Exact f (a • LinearMap.id : Module.End R (FractionQuotient R)) := fun x ↦ by
    refine Iff.trans ?_ ((FractionQuotient.exact_ofPow ha 1 x).trans e.surjective.exists)
    rw [pow_one]
    rfl
  exact ⟨ModuleCat.ofHom f, ModuleCat.hom_ext h.linearMap_comp_eq_zero,
    { exact := (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).2 h
      mono_f := (ModuleCat.mono_iff_injective _).2
        ((FractionQuotient.ofPow_injective ha 1).comp e.injective)
      epi_g := (ModuleCat.epi_iff_surjective _).2 (FractionQuotient.exists_smul_eq ha) }⟩

variable {k : Type} [Field k] [Fintype k] {S : QuotientStack k} {F : Type} [Field F] [Algebra k F]

section

variable [Algebra.IsAlgebraic k F] {R : Type} [CommRing R]

variable (S F R) in
/-- Constant sheaves commute with the restriction of scalars. -/
def constantSheafRestrictScalars {A : Type} [CommRing A] [Algebra R A] (N : ModuleCat.{0} A) :
    (restrictSheafScalars (lisseEtaleTopology S F) R A).obj ((Weil.constantSheaf S F A).obj N) ≅
      (Weil.constantSheaf S F R).obj
        ((ModuleCat.restrictScalars.{0} (algebraMap R A)).obj N) :=
  (fullyFaithfulSheafToPresheaf _ _).preimageIso (NatIso.ofComponents fun p ↦ Iso.refl
    (ModuleCat.of R (LocallyConstant (PrimeSpectrum p.unop.ring)
      ((ModuleCat.restrictScalars.{0} (algebraMap R A)).obj N))))

/-- Let multiplication by `a` be surjective on a module with kernel `N`. Then the same holds for the
constant sheaves. -/
theorem exists_shortExact_constantSheaf {a : R} {N : ModuleCat.{0} (R ⧸ Ideal.span {a})}
    {W : ModuleCat.{0} R} {f : (ModuleCat.restrictScalars.{0} (algebraMap R _)).obj N ⟶ W}
    {w : f ≫ (a • 𝟙 W) = 0} (h : (ShortComplex.mk f (a • 𝟙 W) w).ShortExact) :
    ∃ (i : (restrictSheafScalars (lisseEtaleTopology S F) R _).obj
        ((Weil.constantSheaf S F _).obj N) ⟶ (Weil.constantSheaf S F R).obj W)
      (w : i ≫ (a • 𝟙 _) = 0), (ShortComplex.mk i (a • 𝟙 _) w).ShortExact := by
  have h' : ((ShortComplex.mk f (a • 𝟙 W) w).map (Weil.constantSheaf S F R)).ShortExact :=
    (WeilModule.shortExact_constant_map S F h).map_of_exact (WeilModule.forget S F R)
  let e := constantSheafRestrictScalars S F R N
  let g := (Weil.constantSheaf S F R).map f
  have hg : g ≫ (a • 𝟙 ((Weil.constantSheaf S F R).obj W)) = 0 :=
    ((ShortComplex.mk f (a • 𝟙 W) w).map (Weil.constantSheaf S F R)).zero
  have w' : (e.hom ≫ g) ≫ (a • 𝟙 ((Weil.constantSheaf S F R).obj W)) = 0 := by
    rw [Category.assoc, hg, comp_zero]
  let T : ShortComplex.mk g (a • 𝟙 ((Weil.constantSheaf S F R).obj W)) hg ≅
      ShortComplex.mk (e.hom ≫ g) (a • 𝟙 ((Weil.constantSheaf S F R).obj W)) w' :=
    ShortComplex.isoMk e.symm (Iso.refl _) (Iso.refl _)
  exact ⟨e.hom ≫ g, w', ShortComplex.shortExact_of_iso T h'⟩

end

/-- The sheaves `Ext^j(V, K ⧸ R)` are constructible, and zero for large `j`, for the constructible
sheaves `V` that a power of `a` kills, if this holds for the sheaves `Ext^j(M, R ⧸ a)` of
constructible sheaves `M` of `R ⧸ a`-modules. -/
theorem constructibleSheaf_extSheaf_fractionQuotient [IsAlgClosure k F] {R : Type} [CommRing R]
    [IsDomain R] [IsNoetherianRing R] {a : R} (ha : a ≠ 0)
    [HasDerivedCategory (Sheaf (lisseEtaleTopology S F) (ModuleCat.{0} R))]
    [HasDerivedCategory (Sheaf (lisseEtaleTopology S F) (ModuleCat.{0} (R ⧸ Ideal.span {a})))]
    [LocallySmall.{0} (Plus (Sheaf (lisseEtaleTopology S F) (ModuleCat.{0} R)))]
    [LocallySmall.{0} (Plus (Sheaf (lisseEtaleTopology S F) (ModuleCat.{0} (R ⧸ Ideal.span {a}))))]
    (h : ∀ M, constructibleSheaf S F _ M → (∀ j : ℤ, constructibleSheaf S F _
        (((extSheaf _ _ j).obj (op ((Plus.singleFunctor _ 0).obj M))).obj
          ((Plus.singleFunctor _ 0).obj ((constantSheaf (lisseEtaleTopology S F) _).obj
            (.of (R ⧸ Ideal.span {a}) (R ⧸ Ideal.span {a})))))) ∧
      ∃ b : ℤ, ∀ j, b ≤ j → IsZero (((extSheaf _ _ j).obj (op ((Plus.singleFunctor _ 0).obj M))).obj
        ((Plus.singleFunctor _ 0).obj ((constantSheaf (lisseEtaleTopology S F) _).obj
          (.of (R ⧸ Ideal.span {a}) (R ⧸ Ideal.span {a}))))))
    {V : Sheaf (lisseEtaleTopology S F) (ModuleCat.{0} R)} (hV : constructibleSheaf S F R V) {e : ℕ}
    (he : a ^ e • 𝟙 V = 0) :
    (∀ j : ℤ, constructibleSheaf S F R (((extSheaf _ R j).obj
        (op ((Plus.singleFunctor _ 0).obj V))).obj ((Plus.singleFunctor _ 0).obj
          ((Weil.constantSheaf S F R).obj (.of _ (FractionQuotient R)))))) ∧
      ∃ b : ℤ, ∀ j, b ≤ j → IsZero (((extSheaf _ R j).obj
        (op ((Plus.singleFunctor _ 0).obj V))).obj ((Plus.singleFunctor _ 0).obj
          ((Weil.constantSheaf S F R).obj (.of _ (FractionQuotient R))))) := by
  obtain ⟨f, w, hf⟩ := exists_shortExact_fractionQuotient ha
  obtain ⟨i, w', hi⟩ := exists_shortExact_constantSheaf (S := S) (F := F) hf
  obtain ⟨c⟩ := Weil.nonempty_constantSheaf_iso S F (R ⧸ Ideal.span {a})
  refine constructibleSheaf_extSheaf (mem_nonZeroDivisors_of_ne_zero ha) hi (fun M hM ↦ ?_) hV he
  obtain ⟨h, b, hb⟩ := h M hM
  let c' (j : ℤ) := ((extSheaf _ _ j).obj (op ((Plus.singleFunctor _ 0).obj M))).mapIso
    ((Plus.singleFunctor _ 0).mapIso (c.app (.of (R ⧸ Ideal.span {a}) (R ⧸ Ideal.span {a}))))
  exact ⟨fun j ↦ (constructibleSheaf S F _).prop_of_iso (c' j).symm (h j), b,
    fun j hj ↦ (hb j hj).of_iso (c' j)⟩

end WeightDuality
