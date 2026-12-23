import Canon.Lemmas.Supplements.WebsterWilliamson.Towers.QuotientModules
import Canon.Lemmas.WeightDuality.CoefficientExt

/-!
# Extensions of torsion sheaves

Let `a` be a regular element of a Noetherian ring `R`, and `Q` a sheaf of `R`-modules on a quotient
stack on which multiplication by `a` is surjective, with kernel `N`. If the sheaves `Ext^j(M, N)`
over `R ⧸ a` are constructible for all constructible sheaves `M` of `R ⧸ a`-modules, then so are the
sheaves `Ext^j(V, Q)` over `R` for the constructible sheaves `V` of `R`-modules that a power of `a`
kills: `V` is an iterated extension of sheaves of `R ⧸ a`-modules.

## Main result

* `WeightDuality.constructibleSheaf_extSheaf`
-/

open CategoryTheory DerivedCategory Limits Opposite Pretriangulated WebsterWilliamson
  WebsterWilliamson.QuotientStack
open Supplements.WebsterWilliamson

noncomputable section

namespace WeightDuality

section

variable {C : Type 1} [Category.{0} C] [EssentiallySmall.{0} C] {J : GrothendieckTopology C}
  {R : Type} [CommRing R] [HasDerivedCategory (Sheaf J (ModuleCat.{0} R))]
  [LocallySmall.{0} (Plus (Sheaf J (ModuleCat.{0} R)))]
  {P : ObjectProperty (Sheaf J (ModuleCat.{0} R))} [IsClosedUnderExact P] [P.ContainsZero]
  {T : Triangle (Plus (Sheaf J (ModuleCat.{0} R)))} {L : Plus (Sheaf J (ModuleCat.{0} R))}

/-- If the sheaves `Ext^j(K, L)` have a property for two complexes `K` of a triangle and all `j`,
then also for the third one. -/
theorem prop_extSheaf_of_distTriang (hT : T ∈ distTriang _)
    (h₁ : ∀ j, P (((extSheaf J R j).obj (op T.obj₁)).obj L))
    (h₃ : ∀ j, P (((extSheaf J R j).obj (op T.obj₃)).obj L)) (j : ℤ) :
    P (((extSheaf J R j).obj (op T.obj₂)).obj L) := by
  let s (K : Plus (Sheaf J (ModuleCat.{0} R))) {a b : ℤ} (h : a + b = 0) :
      ((sheafMaps J R).obj (L⟦j⟧)).obj (op (K⟦a⟧)) ≅ ((extSheaf J R (j + b)).obj (op K)).obj L :=
    (sheafMapsShift J R (L⟦j⟧) h).app (op K) ≪≫
      ((sheafMaps J R).mapIso ((shiftFunctorAdd _ j b).symm.app L)).app (op K)
  have e₁ := exact_sheafMaps J R (L⟦j⟧) (rot_of_distTriang _ hT)
  have e₂ := exact_sheafMaps J R (L⟦j⟧) hT
  have e₃ := exact_sheafMaps J R (L⟦j⟧) (inv_rot_of_distTriang _ hT)
  exact IsClosedUnderExact.prop_of_exact e₁ e₂ e₃
    (P.prop_of_iso (s T.obj₁ (a := 1) (b := -1) (by lia)).symm (h₁ _)) (h₃ j) (h₁ j)
    (P.prop_of_iso (s T.obj₃ (a := -1) (b := 1) (by lia)).symm (h₃ _))

/-- If the sheaves `Ext^j(K, L)` are zero for two complexes `K` of a triangle, then also for the
complex between them. -/
theorem isZero_extSheaf_of_distTriang (hT : T ∈ distTriang _) {j : ℤ}
    (h₁ : IsZero (((extSheaf J R j).obj (op T.obj₁)).obj L))
    (h₃ : IsZero (((extSheaf J R j).obj (op T.obj₃)).obj L)) :
    IsZero (((extSheaf J R j).obj (op T.obj₂)).obj L) :=
  (exact_sheafMaps J R (L⟦j⟧) hT).isZero_of_both_zeros (h₃.eq_of_src _ _) (h₁.eq_of_tgt _ _)

end

variable {k : Type} [Field k] [Fintype k] {S : QuotientStack k} {F : Type} [Field F] [Algebra k F]
  [IsAlgClosure k F] {R : Type} [CommRing R]

variable (S F) in
/-- The restriction of scalars of a constructible sheaf is constructible. -/
theorem constructibleSheaf_restrictSheaf {R' : Type} [CommRing R'] (φ : R →+* R')
    {K : Sheaf (lisseEtaleTopology S F) (ModuleCat.{0} R')} (hK : constructibleSheaf S F R' K) :
    constructibleSheaf S F R ((WeilModule.restrictSheaf S F φ).obj K) := by
  obtain ⟨h, h'⟩ := constructibleSheaf_iff.1 hK
  refine constructibleSheaf_iff.2 ⟨fun p Z hZ hZ' ↦ ?_, h'⟩
  obtain ⟨U, hU, hU', hZU⟩ := h p Z hZ hZ'
  refine ⟨U, hU, hU', fun P hP ↦ ?_⟩
  obtain ⟨q, f, hf, hP', V, hV, h⟩ := hZU P hP
  exact ⟨q, f, hf, hP', { V with smul_mem' := fun c x hx ↦ V.smul_mem (φ c) hx }, hV, h⟩

open ComparisonTheorems.GeometricCanonicalBasis in
/-- Let multiplication by `a` be surjective on `Q`, with kernel `N`. If the sheaves `Ext^j(M, N)`
are constructible, and zero for large `j`, for all constructible sheaves `M` of `R ⧸ a`-modules,
then this also holds for `Ext^j(V, Q)` for all constructible sheaves `V` that a power of `a`
kills. -/
theorem constructibleSheaf_extSheaf [IsNoetherianRing R] {a : R} (ha : a ∈ nonZeroDivisors R)
    [HasDerivedCategory (Sheaf (lisseEtaleTopology S F) (ModuleCat.{0} R))]
    [HasDerivedCategory (Sheaf (lisseEtaleTopology S F) (ModuleCat.{0} (R ⧸ Ideal.span {a})))]
    [LocallySmall.{0} (Plus (Sheaf (lisseEtaleTopology S F) (ModuleCat.{0} R)))]
    [LocallySmall.{0} (Plus (Sheaf (lisseEtaleTopology S F) (ModuleCat.{0} (R ⧸ Ideal.span {a}))))]
    {Q : Sheaf (lisseEtaleTopology S F) (ModuleCat.{0} R)}
    {N : Sheaf (lisseEtaleTopology S F) (ModuleCat.{0} (R ⧸ Ideal.span {a}))}
    {i : (restrictSheafScalars _ R _).obj N ⟶ Q} {w : i ≫ (a • 𝟙 Q) = 0}
    (hS : (ShortComplex.mk i (a • 𝟙 Q) w).ShortExact)
    (h : ∀ M, constructibleSheaf S F _ M → (∀ j : ℤ, constructibleSheaf S F _
        (((extSheaf _ _ j).obj (op ((Plus.singleFunctor _ 0).obj M))).obj
          ((Plus.singleFunctor _ 0).obj N))) ∧ ∃ b : ℤ, ∀ j, b ≤ j → IsZero (((extSheaf _ _ j).obj
            (op ((Plus.singleFunctor _ 0).obj M))).obj ((Plus.singleFunctor _ 0).obj N)))
    {V : Sheaf (lisseEtaleTopology S F) (ModuleCat.{0} R)} (hV : constructibleSheaf S F R V) {e : ℕ}
    (he : a ^ e • 𝟙 V = 0) :
    (∀ j : ℤ, constructibleSheaf S F R (((extSheaf _ R j).obj
        (op ((Plus.singleFunctor _ 0).obj V))).obj ((Plus.singleFunctor _ 0).obj Q))) ∧
      ∃ b : ℤ, ∀ j, b ≤ j → IsZero (((extSheaf _ R j).obj
        (op ((Plus.singleFunctor _ 0).obj V))).obj ((Plus.singleFunctor _ 0).obj Q)) := by
  have h₁ {V : Sheaf (lisseEtaleTopology S F) (ModuleCat.{0} R)} (hV : constructibleSheaf S F R V)
      (hV' : a • 𝟙 V = 0) :
      (∀ j : ℤ, constructibleSheaf S F R (((extSheaf _ R j).obj
          (op ((Plus.singleFunctor _ 0).obj V))).obj ((Plus.singleFunctor _ 0).obj Q))) ∧
        ∃ b : ℤ, ∀ j, b ≤ j → IsZero (((extSheaf _ R j).obj
          (op ((Plus.singleFunctor _ 0).obj V))).obj ((Plus.singleFunctor _ 0).obj Q)) := by
    obtain ⟨M, ⟨m⟩⟩ := essImage_restrictSheafScalars _ hV'
    obtain ⟨hM, b, hb⟩ := h M (constructibleSheaf_of_restrictSheaf S F Ideal.Quotient.mk_surjective
      ((constructibleSheaf S F R).prop_of_iso m.symm hV))
    let r := restrictSheafScalars (lisseEtaleTopology S F) R (R ⧸ Ideal.span {a})
    have e' (j : ℤ) : Nonempty (((extSheaf _ R j).obj (op ((Plus.singleFunctor _ 0).obj V))).obj
        ((Plus.singleFunctor _ 0).obj Q) ≅ r.obj (((extSheaf _ _ j).obj
          (op ((Plus.singleFunctor _ 0).obj M))).obj ((Plus.singleFunctor _ 0).obj N))) := by
      obtain ⟨e⟩ := nonempty_extSheaf_iso _ ha hS j ((Plus.singleFunctor _ 0).obj M)
      exact ⟨((extSheaf _ R j).mapIso (((mapDerivedPlusSingleIso r 0).app M ≪≫
        (Plus.singleFunctor _ 0).mapIso m).op)).app ((Plus.singleFunctor _ 0).obj Q) ≪≫ e⟩
    exact ⟨fun j ↦ (constructibleSheaf S F R).prop_of_iso (e' j).some.symm
      (constructibleSheaf_restrictSheaf S F _ (hM j)),
        b, fun j hj ↦ (r.map_isZero (hb j hj)).of_iso (e' j).some⟩
  induction e generalizing V with
  | zero => exact h₁ hV (by rw [← one_smul R (𝟙 V), ← pow_zero a, he, smul_zero])
  | succ e ih =>
    let f : V ⟶ V := a • 𝟙 V
    have hf : Abelian.factorThruImage f ≫ kernel.ι (cokernel.π f) = f := Abelian.image.fac f
    have hS' : (ShortComplex.mk (kernel.ι (cokernel.π f)) (cokernel.π f)
        (kernel.condition _)).ShortExact := { exact := ShortComplex.exact_kernel _ }
    obtain ⟨h₂, b, hb⟩ := ih (V := kernel (cokernel.π f)) (prop_image f hV hV) <| by
      refine (cancel_epi (Abelian.factorThruImage f)).1
        ((cancel_mono (kernel.ι (cokernel.π f))).1 ?_)
      rw [Linear.comp_smul, Category.comp_id, Linear.smul_comp, hf, comp_zero, zero_comp, ← he,
        pow_succ, mul_smul]
    obtain ⟨h₃, c, hc⟩ := h₁ (V := cokernel f)
      (prop_of_epi (ShortComplex.exact_cokernel f) inferInstance hV hV) <| by
        refine (cancel_epi (cokernel.π f)).1 ?_
        rw [Linear.comp_smul, Category.comp_id, comp_zero, ← cokernel.condition f,
          Linear.smul_comp, Category.id_comp]
    have hδ := plusTriangle_distinguished hS'
    exact ⟨fun j ↦ prop_extSheaf_of_distTriang hδ (fun j ↦ h₂ j) (fun j ↦ h₃ j) j, max b c,
      fun j hj ↦ isZero_extSheaf_of_distTriang hδ (hb j ((le_max_left b c).trans hj))
        (hc j ((le_max_right b c).trans hj))⟩

end WeightDuality
