import Canon.Lemmas.SatakeTheory.CoarseFunctor.Krichever.Proofs.ColourSections

/-!
# Sections of sheaves and their vectors

Maps of sheaves and composites of pullbacks act on sections of sheaves and on the vectors of these
sections in the homotopy category of the symmetric monoidal sheaves in the same way.

## Main results

* `SatakeTheory.MainEquivalence.sectionVector_map`: maps of sheaves.
* `SatakeTheory.MainEquivalence.sectionVector_hoPullComp`: composites of pullbacks.
* `SatakeTheory.MainEquivalence.restrictVector_comp_map_eq_zero`: maps that kill a section.
-/

universe u

open CategoryTheory SSet DerivedGeometry DerivedGeometry.Prestack InfinityCat
  LanglandsSpectral.RankOne SatakeTheory.CoarseFunctor

noncomputable section

namespace SatakeTheory.MainEquivalence

/-- Two composites around two squares. -/
theorem comp_comp_eq_of_squares {D : Type*} [Category* D] {A₀ A₁ A₂ A₃ A₄ A₅ A₆ A₇ A₈ : D}
    (u : A₀ ⟶ A₁) (x : A₁ ⟶ A₂) {c : A₂ ⟶ A₃} {p : A₃ ⟶ A₄} {q : A₂ ⟶ A₅} {r : A₅ ⟶ A₆}
    {d : A₆ ⟶ A₄} (h : c ≫ p = q ≫ r ≫ d) {i : A₄ ⟶ A₇} {j : A₆ ⟶ A₈} {e : A₈ ⟶ A₇}
    (h' : j ≫ e = d ≫ i) {s : A₅ ⟶ A₈} (hs : s = r ≫ j) :
    u ≫ (x ≫ c) ≫ p ≫ i = (u ≫ x ≫ q ≫ s) ≫ e := by
  subst hs
  simp only [Category.assoc, h', reassoc_of% h]

/-- Composites with an isomorphism and its inverse. -/
theorem comp_inv_comp_eq {C : Type*} [Category* C] {A₀ A₁ A₂ A₃ : C} {y : A₀ ⟶ A₂} {s : A₀ ⟶ A₁}
    (e : A₁ ≅ A₂) (h : y = s ≫ e.hom) (c : A₁ ⟶ A₃) : (y ≫ e.inv) ≫ c = s ≫ c := by
  subst h
  simp

variable {k : Type u} [Field k] [CharZero k] [Quasicategory (DGAlgebra k)]
  {hm : IsCoCartesianFamily (moduleFamilyProj k)} {T T' Z B : Prestack k}

attribute [local instance] preadditiveColours

/-- Maps of sheaves act on the vectors of sections. -/
theorem sectionVector_map {K K' : StableHomotopy (isStableCategory_qcoh B)}
    {O O' : ColoursQCoh hm B} {i : (toColours hm B).obj K ≅ O} {i' : (toColours hm B).obj K' ≅ O'}
    {φ : K ⟶ K'} {ψ : O ⟶ O'}
    (h : (toColours hm B).map φ ≫ i'.hom = i.hom ≫ ψ) (m : T ⟶ B)
    (x : CoarseFunctor.unitObject T ⟶ (hoPull m).obj K) :
    sectionVector hm i' m (x ≫ (hoPull m).map φ) =
      sectionVector hm i m x ≫ (pullbackColourMap hm m).map ψ := by
  rw [sectionVector_apply, sectionVector_apply]
  have h₁ := (toColoursPull hm m).hom.naturality φ
  have h₂ := congrArg (pullbackColourMap hm m).map h
  rw [Functor.map_comp, Functor.map_comp] at h₂
  dsimp only [Functor.comp_map] at h₁
  simp only [Functor.map_comp, Category.assoc]
  rw [reassoc_of% h₁, h₂]

/-- The vectors of sections of a pullback of a pullback. -/
theorem sectionVector_hoPullComp {K : StableHomotopy (isStableCategory_qcoh B)}
    {O : ColoursQCoh hm B} (i : (toColours hm B).obj K ≅ O) (m : T ⟶ Z) {f : Z ⟶ B}
    {i' : (toColours hm Z).obj ((hoPull f).obj K) ≅ (pullbackColourMap hm f).obj O}
    (h : i'.hom = (toColoursPull hm f).hom.app K ≫ (pullbackColourMap hm f).map i.hom)
    (x : CoarseFunctor.unitObject T ⟶ (hoPull m).obj ((hoPull f).obj K)) :
    sectionVector hm i (m ≫ f) (x ≫ (hoPullComp (Eq.refl (m ≫ f))).hom.app K) =
      sectionVector hm i' m x ≫ ((colourPullbacks hm).comp (Eq.refl (m ≫ f))).hom.app O := by
  have h₃ := congrArg (pullbackColourMap hm m).map h
  rw [Functor.map_comp] at h₃
  rw [sectionVector_apply, sectionVector_apply, Functor.map_comp]
  exact comp_comp_eq_of_squares _ _ (map_hoPullComp_comp hm (Eq.refl (m ≫ f)) K)
    (((colourPullbacks hm).comp (Eq.refl (m ≫ f))).hom.naturality i.hom) h₃

/-- **Maps of sheaves kill the vector of a section** if they kill the section. -/
theorem restrictVector_comp_map_eq_zero {f : Z ⟶ B} {K : StableHomotopy (isStableCategory_qcoh B)}
    {K' : StableHomotopy (isStableCategory_qcoh Z)} {O : ColoursQCoh hm B} {O' : ColoursQCoh hm Z}
    (i : (toColours hm B).obj K ≅ O) (i' : (toColours hm Z).obj K' ≅ O') {m : T ⟶ B} {m' : T' ⟶ Z}
    {j : T' ⟶ T} (w : j ≫ m = m' ≫ f) (u : CoarseFunctor.unitObject T ⟶ (hoPull m).obj K)
    (h : ∀ (φ : (hoPull f).obj K ⟶ K')
      (x : CoarseFunctor.unitObject T' ⟶ (hoPull m').obj ((hoPull f).obj K)),
      x ≫ (hoPullComp (Eq.refl (m' ≫ f))).hom.app K = restrictSection w u →
        x ≫ (hoPull m').map φ = 0)
    (χ : (pullbackColourMap hm f).obj O ⟶ O') :
    (restrictVector (colourPullbacks hm) w (sectionVector hm i m u) ≫
      ((colourPullbacks hm).comp (Eq.refl (m' ≫ f))).inv.app O) ≫
        (pullbackColourMap hm m').map χ = 0 := by
  let a : (toColours hm Z).obj ((hoPull f).obj K) ≅ (pullbackColourMap hm f).obj O :=
    (toColoursPull hm f).app K ≪≫ (pullbackColourMap hm f).mapIso i
  let φ := (toColours hm Z).preimage (a.hom ≫ χ ≫ i'.inv)
  have hφ : (toColours hm Z).map φ ≫ i'.hom = a.hom ≫ χ := by
    rw [Functor.map_preimage]
    simp
  let x := restrictSection w u ≫ (hoPullComp (Eq.refl (m' ≫ f))).inv.app K
  have hx : x ≫ (hoPullComp (Eq.refl (m' ≫ f))).hom.app K = restrictSection w u :=
    (Category.assoc _ _ _).trans ((congrArg (restrictSection w u ≫ ·)
      (Iso.inv_hom_id_app (hoPullComp (Eq.refl (m' ≫ f))) K)).trans (Category.comp_id _))
  have h₁ : restrictVector (colourPullbacks hm) w (sectionVector hm i m u) =
      sectionVector hm a m' x ≫ ((colourPullbacks hm).comp (Eq.refl (m' ≫ f))).hom.app O := by
    rw [← sectionVector_restrictSection, ← hx]
    exact sectionVector_hoPullComp i m' rfl x
  refine (comp_inv_comp_eq (((colourPullbacks hm).comp (Eq.refl (m' ≫ f))).app O) h₁ _).trans ?_
  exact (sectionVector_map hφ m' x).symm.trans ((congrArg _ (h φ x hx)).trans (map_zero _))

end SatakeTheory.MainEquivalence
