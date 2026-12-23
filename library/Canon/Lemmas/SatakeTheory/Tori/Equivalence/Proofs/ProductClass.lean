import Canon.Lemmas.LanglandsSpectral.RK1.Proofs.EvaluationClasses

/-!
# Classes of degree two that vanish on the classifying stack of `𝔾ₘ`

On `S × pt/𝔾ₘ`, where the unit of the sheaves on `S_dR` has only scalar endomorphisms and no
negative self-extensions, a class of degree two that vanishes on `pt/𝔾ₘ` over a point of `S` is
the pullback of a class from `S`.

See more: Drinfeld and Gaitsgory, *On some finiteness questions for algebraic stacks*, Section 7.

## Main results

* `SatakeTheory.Tori.exists_eq_pointClassPullback_fst`.
-/

universe u

open CategoryTheory CategoryTheory.Limits SSet Opposite InfinityCat InfinityFoundations
  DerivedGeometry DerivedGeometry.Prestack LanglandsSpectral LanglandsSpectral.RK1
  LanglandsStatement.RankOne ClassicalLanglands AlgebraicGeometry

noncomputable section

namespace SatakeTheory.Tori

attribute [local instance] DivisionRing.toRatAlgebra quasicategory_hoSheaves preadditive_hoSheaves
  hasShift_hoSheaves hasZeroObject_hoSheaves additive_shift_hoSheaves pretriangulated_hoSheaves

variable {k : Type u} [Field k] [CharZero k] {S : ClassicalPrestack k}

/-- The same for a prestack with a point that reaches it and has the automorphisms `𝔾ₘ`. -/
theorem exists_eq_pointClassPullback_fst_aux {X : ClassicalPrestack k}
    (G₀ : (ClassicalPrestack.base k).toBasedCategory ⥤ᵇ X.toBasedCategory)
    (e₀ : ∀ R : (ClassicalPrestack.base k).obj, {g : G₀.obj R ⟶ G₀.obj R // X.p.map g = 𝟙 _} ≃
      ((Scheme.schemePoints (CommRingCat.of k)).obj (gmSpec (CommRingCat.of k))).obj
        ((ClassicalPrestack.base k).p.obj R))
    (he : ∀ {R R' : (ClassicalPrestack.base k).obj} (m : R ⟶ R') (g : G₀.obj R ⟶ G₀.obj R)
      (hg : X.p.map g = 𝟙 _) (g' : G₀.obj R' ⟶ G₀.obj R') (hg' : X.p.map g' = 𝟙 _),
      G₀.map m ≫ g' = g ≫ G₀.map m →
        e₀ R' ⟨g', hg'⟩ = ((Scheme.schemePoints (CommRingCat.of k)).obj
          (gmSpec (CommRingCat.of k))).map ((ClassicalPrestack.base k).p.map m) (e₀ R ⟨g, hg⟩))
    (hG₀ : ∀ (x : X.obj) (p : PrimeSpectrum (X.p.obj x)),
      ∃ (z : (ClassicalPrestack.base k).obj) (b : X.obj) (m : x ⟶ b), Nonempty (G₀.obj z ⟶ b) ∧
        (X.p.map m).hom.toRingHom.Smooth ∧
          p ∈ Set.range (PrimeSpectrum.comap (X.p.map m).hom.toRingHom))
    (hneg : ∀ j : ℤ, j < 0 → ∀ e : unitSheaf S.deRham ⟶
      (hoPullback (toPoint S.deRham)).obj ((unitSheaf (point k))⟦j⟧), e = 0)
    (hend : ∀ φ : unitSheaf S.deRham ⟶ unitSheaf S.deRham, ∃ v, φ = scalarEnd S.deRham v)
    (s : (ClassicalPrestack.base k).toBasedCategory ⥤ᵇ S.toBasedCategory)
    {L : hoFunctor.obj (QCoh (point k) : SSet.{u + 1})} (i : L ≅ (unitSheaf (point k))⟦(2 : ℤ)⟧)
    (τ : unitSheaf (S.prod X).deRham ⟶ (hoPullback (toPoint (S.prod X).deRham)).obj L)
    (hτ : pointClassPullback (ClassicalPrestack.deRhamMap
      (ClassicalPrestack.prodLift (X.toFinal.comp s) (BasedFunctor.id _))) τ = 0) :
    ∃ σ : unitSheaf S.deRham ⟶ (hoPullback (toPoint S.deRham)).obj L,
      τ = pointClassPullback (ClassicalPrestack.deRhamMap
        (ClassicalPrestack.fiberProductFst S.toFinal X.toFinal)) σ := by
  obtain ⟨-, -, c₀, hc₀, -⟩ := exists_pointedClass G₀ e₀ he hG₀ i
  obtain ⟨-, -, c, -, hgen, -⟩ := exists_prodPointClass S G₀ e₀ he hG₀ hneg hend i
  let A := ClassicalPrestack.deRhamMap (prodAtlas S G₀)
  let B := ClassicalPrestack.deRhamMap
    (ClassicalPrestack.prodLift (X.toFinal.comp s) (BasedFunctor.id _))
  let p := ClassicalPrestack.deRhamMap (ClassicalPrestack.fiberProductFst S.toFinal X.toFinal)
  let q := ClassicalPrestack.deRhamMap (ClassicalPrestack.fiberProductSnd S.toFinal X.toFinal)
  have hAq : pointClassPullback A (pointClassPullback q c₀) = 0 :=
    (pointClassPullback_comp A q c₀).trans (pointClassPullback_of_base i S.toFinal G₀ c₀)
  have hBq : pointClassPullback B (pointClassPullback q c₀) = c₀ :=
    (pointClassPullback_comp B q c₀).trans (pointClassPullback_id c₀)
  let σ := pointClassPullback A τ
  have hAp : pointClassPullback A (pointClassPullback p σ) = σ :=
    (pointClassPullback_comp A p σ).trans (pointClassPullback_id σ)
  have hBp : pointClassPullback B (pointClassPullback p σ) = 0 :=
    (pointClassPullback_comp B p σ).trans (pointClassPullback_of_base i X.toFinal s σ)
  obtain ⟨v, hv⟩ := hgen (τ - pointClassPullback p σ)
    (by rw [pointClassPullback_sub, hAp, sub_self])
  obtain ⟨w, hw⟩ := hgen (pointClassPullback q c₀) hAq
  have h₀ : scalarEnd X.deRham v ≫ pointClassPullback B c = 0 := by
    rw [← pointClassPullback_scalarEnd_comp, ← hv, pointClassPullback_sub, hτ, hBp, sub_self]
  have h₁ : scalarEnd X.deRham w ≫ pointClassPullback B c = c₀ := by
    rw [← pointClassPullback_scalarEnd_comp, ← hw, hBq]
  have hv₀ : v = 0 := by
    by_contra hv₀
    have := isIso_of_ne_zero_point k v hv₀
    have : IsIso (scalarEnd X.deRham v) := by unfold RK1.scalarEnd; infer_instance
    refine hc₀ (h₁.symm.trans ?_)
    rw [(cancel_epi (scalarEnd X.deRham v)).1 (h₀.trans comp_zero.symm), comp_zero]
  refine ⟨σ, sub_eq_zero.1 (hv.trans ?_)⟩
  have := additive_hoPullback (toPoint (S.prod X).deRham)
  rw [hv₀]
  simp [RK1.scalarEnd]

/-- **Classes that vanish on `pt/𝔾ₘ` come from the other factor.** -/
theorem exists_eq_pointClassPullback_fst
    (hneg : ∀ j : ℤ, j < 0 → ∀ e : unitSheaf S.deRham ⟶
      (hoPullback (toPoint S.deRham)).obj ((unitSheaf (point k))⟦j⟧), e = 0)
    (hend : ∀ φ : unitSheaf S.deRham ⟶ unitSheaf S.deRham, ∃ v, φ = scalarEnd S.deRham v)
    (s : (ClassicalPrestack.base k).toBasedCategory ⥤ᵇ S.toBasedCategory)
    {L : hoFunctor.obj (QCoh (point k) : SSet.{u + 1})} (i : L ≅ (unitSheaf (point k))⟦(2 : ℤ)⟧)
    {X : ClassicalPrestack k} (hX : X = classifyingGm (CommRingCat.of k))
    (τ : unitSheaf (S.prod X).deRham ⟶ (hoPullback (toPoint (S.prod X).deRham)).obj L)
    (hτ : pointClassPullback (ClassicalPrestack.deRhamMap
      (ClassicalPrestack.prodLift (X.toFinal.comp s) (BasedFunctor.id _))) τ = 0) :
    ∃ σ : unitSheaf S.deRham ⟶ (hoPullback (toPoint S.deRham)).obj L,
      τ = pointClassPullback (ClassicalPrestack.deRhamMap
        (ClassicalPrestack.fiberProductFst S.toFinal X.toFinal)) σ := by
  obtain ⟨X', G₀, hX', -, ⟨e, he⟩, hr⟩ := exists_trivialPointGm_data (CommRingCat.of k)
  obtain rfl : X' = X := hX'.trans hX.symm
  exact exists_eq_pointClassPullback_fst_aux (k := k) G₀ e he hr hneg hend s i τ hτ

end SatakeTheory.Tori

end
