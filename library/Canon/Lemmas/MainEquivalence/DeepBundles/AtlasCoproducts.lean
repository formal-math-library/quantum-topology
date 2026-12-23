import Canon.Lemmas.ClassicalLanglands.BunUnipotent.Algebras
import Canon.Lemmas.MainEquivalence.DeepBundles.FamilySections
import Canon.MainEquivalence.AtlasPoint

/-!
# Coproducts with an atlas of twisted points

Let `P → M` be a retraction of affine groups and `F` a family of torsors under `M` on a two-chart
curve.  An atlas of twisted points gives a family of torsors under `P` above `F`.  The coproduct of
this family with any other one exists and is an affine space over it.

## Main results

* `MainEquivalence.IsAtlasPoint.exists_coproduct`
-/

noncomputable section

universe u

open CategoryTheory HopfAlgebra ClassicalLanglands BunG BunUnipotent
open LanglandsSpectral LanglandsSpectral.ChartFamily
open ClassicalLanglands.Picard (TwoChartCurve)

namespace MainEquivalence

variable {k H L : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [CommRing L] [HopfAlgebra k L]
  {C : TwoChartCurve k} {i : H →ₐc[k] L} {r : L →ₐc[k] H} {F U : ChartFamily L C} {u : F ⟶ U}
  {E : TwoChartTorsor H C U.base} {κ : MapAlong r F ⟨U.base, E⟩}
  {σ₀ : HomAlong i (AlgHom.id k _) E.P₀ U.family.P₀}
  {σ₁ : HomAlong i (AlgHom.id k _) E.P₁ U.family.P₁} {s : twistedPoints i r U.family.P} {J : Type}
  {K : ∀ D : ChartFamily L C, (U ⟶ D) → twistedPoints i r D.family.P₀ →
    twistedPoints i r D.family.P₁ → J → D.base}

/-- The coordinates of a composite with a map out of an atlas. -/
theorem IsAtlasPoint.exists_coord_comp (hs : IsAtlasPoint u s K) (hσ : IsSplit u κ σ₀ σ₁ s)
    {V V₁ V' : ChartFamily L C} {φ : F ⟶ V} {D : TwoChartTorsor H C V.base}
    {D₁ : TwoChartTorsor H C V₁.base} {D' : TwoChartTorsor H C V'.base}
    {κ' : MapAlong r F ⟨V.base, D⟩} {τ₀ : HomAlong i (AlgHom.id k _) D.P₀ V.family.P₀}
    {τ₁ : HomAlong i (AlgHom.id k _) D.P₁ V.family.P₁} {g : twistedPoints i r V.family.P}
    (hτ : IsSplit φ κ' τ₀ τ₁ g) {χ : V.base ⟶ V₁.base} {v : TwoChartTorsor.Hom χ.hom D D₁}
    {θ : TwoChartTorsor.Hom χ.hom V.family V₁.family}
    {f : (⟨U.base, E⟩ : ChartFamily H C) ⟶ ⟨V₁.base, D₁⟩}
    (hf : κ.comp f = κ'.comp (⟨χ, v⟩ : (⟨V.base, D⟩ : ChartFamily H C) ⟶ ⟨V₁.base, D₁⟩))
    {p : (U ⟶ V₁) × twistedPoints i r V₁.family.P₀ × twistedPoints i r V₁.family.P₁}
    (hfp : IsMapOf σ₀ σ₁ (τ₀.map v.hom₀ θ.hom₀) (τ₁.map v.hom₁ θ.hom₁) f p)
    (hp : u ≫ p.1 = φ ≫ ⟨χ, θ⟩) {χ' : V.base ⟶ V'.base} {t : TwoChartTorsor.Hom χ'.hom D D'}
    (θ' : TwoChartTorsor.Hom χ'.hom V.family V'.family)
    {w : (⟨V₁.base, D₁⟩ : ChartFamily H C) ⟶ ⟨V'.base, D'⟩}
    (hw : (⟨χ, v⟩ : (⟨V.base, D⟩ : ChartFamily H C) ⟶ ⟨V₁.base, D₁⟩) ≫ w = ⟨χ', t⟩) :
    ∃ q, IsMapOf σ₀ σ₁ (τ₀.map t.hom₀ θ'.hom₀) (τ₁.map t.hom₁ θ'.hom₁) (f ≫ w) q ∧
      (u ≫ q.1 = φ ≫ ⟨χ', θ'⟩ ∧ mapTwisted V'.family.ι₀ q.2.1 * mapTwisted q.1.map.homOverlap s =
        mapTwisted θ'.homOverlap g * mapTwisted V'.family.ι₁ q.2.2) ∧
      ∀ a, K V' q.1 q.2.1 q.2.2 a = w.base (K V₁ p.1 p.2.1 p.2.2 a) := by
  have hw' : κ.comp (f ≫ w) =
      κ'.comp (⟨χ', t⟩ : (⟨V.base, D⟩ : ChartFamily H C) ⟶ ⟨V'.base, D'⟩) := by
    rw [← hw]
    exact congrArg (fun y : MapAlong r F _ => y.comp w) hf
  obtain ⟨q, hq, hq'⟩ := exists_isMapOf hσ (hτ.comp t θ') hw'
  refine ⟨q, hq, hq', ?_⟩
  obtain ⟨θw, hθw⟩ := θ.exists_agrees_factor (χ := w.base.hom) (χ' := χ'.hom)
    (congrArg (fun y => y.base.hom) hw) θ'
  have h := hfp.comp w.map θw
  have ht : (w.map.comp v).Agrees t := agrees_map_of_eq hw
  have h₀ : (τ₀.map v.hom₀ θ.hom₀).map w.map.hom₀ θw.hom₀ = τ₀.map t.hom₀ θ'.hom₀ :=
    τ₀.map_map_eq (c := t.hom₀) (d := θ'.hom₀) ht.2.1 hθw.2.1
  have h₁ : (τ₁.map v.hom₁ θ.hom₁).map w.map.hom₁ θw.hom₁ = τ₁.map t.hom₁ θ'.hom₁ :=
    τ₁.map_map_eq (c := t.hom₁) (d := θ'.hom₁) ht.2.2.1 hθw.2.2.1
  rw [h₀, h₁] at h
  obtain rfl := hq.right_unique h (u := u) (by
    let b : V₁ ⟶ V' := ⟨w.base, θw⟩
    have hθ : (⟨χ, θ⟩ : V ⟶ V₁) ≫ b = ⟨χ', θ'⟩ := hom_ext_of_agrees hθw
    rw [hq'.1, ← hθ, ← Category.assoc, ← hp, Category.assoc])
  exact hs.map_coord (⟨w.base, θw⟩ : V₁ ⟶ V') p.1 p.2.1 p.2.2

/-- **Coproducts with an atlas** exist and are affine spaces. -/
theorem IsAtlasPoint.exists_coproduct [Algebra.FinitePresentation k H]
    [Algebra.FinitePresentation k L] [Finite J] (hs : IsAtlasPoint u s K)
    (hσ : IsSplit u κ σ₀ σ₁ s)
    (hsec : ∀ {A : Type u} [CommRing A] [Algebra k A] {E : AffineTorsor k H A}
      {V : AffineTorsor k L A} (h : HomAlong r (AlgHom.id k A) V E),
      ∃ σ : HomAlong i (AlgHom.id k A) E V, σ.toAlgHom.comp h.toAlgHom = AlgHom.id k V.A)
    {D : ChartFamily H C} (κ' : MapAlong r F D) :
    ∃ (D₁ : ChartFamily H C) (v : D ⟶ D₁) (f : (⟨U.base, E⟩ : ChartFamily H C) ⟶ D₁) (n : ℕ)
      (x : Fin n → D₁.base), IsFreeExtension v.base x ∧ κ.comp f = κ'.comp v ∧
      ∀ {D' : ChartFamily H C} (t : D ⟶ D') (f' : (⟨U.base, E⟩ : ChartFamily H C) ⟶ D'),
        κ.comp f' = κ'.comp t → ∃! w : D₁ ⟶ D', v ≫ w = t ∧ f ≫ w = f' := by
  obtain ⟨T, φ, τ₀, τ₁, g, hτ⟩ := exists_isSplit (i := i) hsec κ'
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin J
  let R₁ : CommAlgCat.{u} k := .of k (MvPolynomial (Fin n) D.base)
  let j : D.base ⟶ R₁ := CommAlgCat.ofHom (IsScalarTower.toAlgHom k D.base _)
  have hx : IsFreeExtension j MvPolynomial.X := isFreeExtension_mvPolynomial D.base n
  obtain ⟨D₁, ⟨v⟩⟩ := D.family.exists_hom j.hom
  obtain ⟨T₁, ⟨θ⟩⟩ := T.exists_hom j.hom
  obtain ⟨p, ⟨⟨hp, hp'⟩, hz⟩, -⟩ := hs.existsUnique ⟨R₁, T₁⟩ (φ ≫ ⟨j, θ⟩)
    (mapTwisted θ.homOverlap g) (MvPolynomial.X ∘ e)
  obtain ⟨f, hf, hfp⟩ := exists_comp_eq_of_eq hσ (hτ.comp (V' := ⟨R₁, T₁⟩) v θ) hp hp'
  refine ⟨⟨R₁, D₁⟩, ⟨j, v⟩, f, n, MvPolynomial.X, hx, hf, fun {D'} t f' hf' => ?_⟩
  obtain ⟨T', ⟨θ'⟩⟩ := T.exists_hom t.base.hom
  let V' : ChartFamily L C := ⟨D'.base, T'⟩
  obtain ⟨p', hp₁, hp₂⟩ := exists_isMapOf hσ (hτ.comp (V' := V') t.map θ') hf'
  obtain ⟨h, ⟨hj, hh⟩, hu⟩ := hx D'.base t.base fun a => K V' p'.1 p'.2.1 p'.2.2 (e.symm a)
  obtain ⟨w, hw⟩ := v.exists_agrees_factor (χ := h.hom) (congrArg CommAlgCat.Hom.hom hj) t.map
  let w₀ : (⟨R₁, D₁⟩ : ChartFamily H C) ⟶ D' := ⟨h, w⟩
  have hw₀ : (⟨j, v⟩ : D ⟶ ⟨R₁, D₁⟩) ≫ w₀ = t := hom_ext_of_agrees hw
  refine ⟨w₀, ⟨hw₀, ?_⟩, ?_⟩
  · obtain ⟨q, hq, hq', hK⟩ := hs.exists_coord_comp hσ hτ hf hfp hp (V' := V') θ' hw₀
    have hqp : q = p' := (hs.existsUnique V' _ _ _).unique ⟨hq', rfl⟩ ⟨hp₂, funext fun a => by
      rw [hK, hz]
      exact ((hh (e a)).trans (by rw [e.symm_apply_apply])).symm⟩
    subst hqp
    exact hq.left_unique hp₁
  · rintro w' ⟨hw₁, hw₂⟩
    obtain ⟨q, hq, hq', hK⟩ := hs.exists_coord_comp hσ hτ hf hfp hp (V' := V') θ' hw₁
    rw [hw₂] at hq
    have hqp : q = p' := hq.right_unique hp₁ (hq'.1.trans hp₂.1.symm)
    subst hqp
    have hb : w'.base = h := hu _ ⟨congrArg (fun y => y.base) hw₁, fun a => by
      rw [hK, hz, Function.comp_apply, e.apply_symm_apply]⟩
    exact hom_ext_of_agrees (v.agrees_of_comp (congrArg CommAlgCat.Hom.hom hb)
      ((agrees_map_of_eq hw₁).trans hw.symm))

end MainEquivalence
