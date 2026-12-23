import Canon.Lemmas.MainEquivalence.Commutators.Proofs.DiagonalIntegrals
import Canon.Lemmas.MainEquivalence.Deformations.CoefficientSquares
import Canon.Lemmas.MainEquivalence.Deformations.PastedSquares

/-!
# Integrals of Gysin maps along squares of functors

Inverse images along composites are equal.  With these identifications the integral of a Gysin map
over two labels is a map between the values of representations.

## Main results

* `SatakeTheory.MainEquivalence.IsGysinOperator.integratesTo_of_identified`
* `SatakeTheory.MainEquivalence.IsGysinOperator.integratesTo_of_pastedSquare`: two squares.
* `SatakeTheory.MainEquivalence.IsGysinOperator.integratesTo_value`: values of representations.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory DerivedGeometry LanglandsStatement LanglandsSpectral
  AlgebraicGeometry SatakeTheory.Tori DerivedGeometry.Prestack
open Functor.LaxMonoidal Functor.OplaxMonoidal
open LanglandsTheory.RanTuples (Labels)

namespace SatakeTheory.MainEquivalence

/-- A map from the unit, along a composite. -/
theorem map_ε_comp_of_iso {S S' E : Type*} [Category* S] [Category* S'] [Category* E]
    [MonoidalCategory S] [MonoidalCategory S'] [MonoidalCategory E] {F : S ⥤ S'} [F.Monoidal]
    {K : S' ⥤ E} [K.Monoidal] {G : S ⥤ E} [G.Monoidal] (β : F ⋙ K ≅ G) [NatTrans.IsMonoidal β.hom]
    {H : S} (h : 𝟙_ S ⟶ H) :
    ε K ≫ K.map (ε F ≫ F.map h) = ε G ≫ G.map h ≫ β.inv.app H := by
  rw [← NatTrans.IsMonoidal.unit (τ := β.hom), Category.assoc, ← β.hom.naturality_assoc]
  simp

/-- Products of maps, along a composite. -/
theorem map_tensorHom_comp_of_iso {S D E : Type*} [Category* S] [Category* D] [Category* E]
    [MonoidalCategory S] [MonoidalCategory D] [MonoidalCategory E] {F : S ⥤ E} [F.Monoidal]
    {Δ : E ⥤ D} [Δ.Monoidal] {Q : S ⥤ D} [Q.Monoidal] {R : D ⥤ E} [R.Monoidal]
    (α : F ⋙ Δ ≅ Q) [NatTrans.IsMonoidal α.hom] (r : R ⋙ Δ ≅ 𝟭 D) [NatTrans.IsMonoidal r.hom]
    {N ℓ : S} {T ℓ' : D} (x : F.obj N ⟶ R.obj T) (y : F.obj ℓ ⟶ R.obj ℓ') :
    Δ.map (δ F N ℓ ≫ (x ⊗ₘ y) ≫ μ R T ℓ') ≫ r.hom.app (T ⊗ ℓ') = α.hom.app (N ⊗ ℓ) ≫ δ Q N ℓ ≫
      ((α.inv.app N ≫ Δ.map x ≫ r.hom.app T) ⊗ₘ (α.inv.app ℓ ≫ Δ.map y ≫ r.hom.app ℓ')) := by
  have h₁ := NatTrans.IsMonoidal.tensor (τ := r.hom) T ℓ'
  have h₂ := NatTrans.IsMonoidal.tensor (τ := α.hom) N ℓ
  simp only [Functor.comp_obj, comp_μ, Functor.id_obj, Category.assoc, id_μ, Category.comp_id]
    at h₁ h₂
  have h₃ : Δ.map (μ R T ℓ') ≫ r.hom.app (T ⊗ ℓ') = δ Δ _ _ ≫ (r.hom.app T ⊗ₘ r.hom.app ℓ') := by
    rw [← cancel_epi (μ Δ _ _), h₁, Functor.Monoidal.μ_δ_assoc]
  rw [← cancel_epi (Δ.map (μ F N ℓ)), ← cancel_epi (μ Δ _ _), reassoc_of% h₂]
  simp only [Functor.map_comp, Category.assoc, h₃]
  rw [Functor.Monoidal.map_μ_δ_assoc, ← δ_natural_assoc, Functor.Monoidal.μ_δ_assoc,
    Functor.Monoidal.μ_δ_assoc, tensorHom_comp_tensorHom, tensorHom_comp_tensorHom]
  simp

/-- Changes of coefficients. -/
theorem IntegratesTo.coefficients {D E : Type*} [Category* D] [Category* E] [MonoidalCategory D]
    [MonoidalCategory E] {R : D ⥤ E} [R.Monoidal] {H ℓ : D} {h : 𝟙_ E ⟶ R.obj H} {c : ℓ ⟶ H}
    {L L' : E} {T : D} {u : L' ⟶ R.obj (T ⊗ ℓ)} {M M' : D} {a : R.obj M ⟶ R.obj M' ⊗ L}
    {b : M ⟶ M' ⊗ T} {l : L ⟶ L'} (hab : IntegratesTo R h c (l ≫ u) a b) :
    IntegratesTo R h c u (a ≫ R.obj M' ◁ l) b := by
  unfold IntegratesTo at hab ⊢
  simpa only [Category.assoc, MonoidalCategory.whiskerLeft_comp] using hab

/-- Strict identifications of maps of coefficients. -/
theorem map_coefficients_eq {S D D' E E' : Type*} [Category* S] [Category* D] [Category* D']
    [Category* E] [Category* E'] {F : S ⥤ E'} {K : E' ⥤ E} {Δ : E ⥤ D} {Q : S ⥤ D} {R : D ⥤ E}
    {P : S ⥤ D'} {P' : D' ⥤ D} {J : D' ⥤ E} (α : (F ⋙ K) ⋙ Δ ≅ Q) (r : R ⋙ Δ ≅ 𝟭 D)
    (v : Q ≅ P ⋙ P') (f : J ⋙ Δ ≅ P') (hα : ∀ M, ∃ h, α.hom.app M = eqToHom h)
    (hr : ∀ M, ∃ h, r.hom.app M = eqToHom h) (hv : ∀ M, ∃ h, v.hom.app M = eqToHom h)
    (hf : ∀ M, ∃ h, f.hom.app M = eqToHom h) {N : S} {L : D'} (t : P.obj N ⟶ L) {T : D}
    (h₁ : K.obj (F.obj N) = J.obj (P.obj N)) (h₂ : J.obj L = R.obj T) (h₃ : P'.obj L = T) :
    α.inv.app N ≫ Δ.map (eqToHom h₁ ≫ J.map t ≫ eqToHom h₂) ≫ r.hom.app T =
      v.hom.app N ≫ P'.map t ≫ eqToHom h₃ := by
  have h := f.hom.naturality t
  obtain ⟨_, h₄⟩ := hf L
  obtain ⟨_, h₅⟩ := hf (P.obj N)
  obtain ⟨_, h₆⟩ := hα N
  obtain ⟨_, h₇⟩ := hr T
  obtain ⟨_, h₈⟩ := hv N
  have h₉ : Δ.map (J.map t) = f.hom.app (P.obj N) ≫ P'.map t ≫ f.inv.app L := by
    rw [← reassoc_of% h, Iso.hom_inv_id_app]
    exact (Category.comp_id _).symm
  rw [Δ.map_comp, Δ.map_comp, h₉, inv_app_eq_eqToHom α h₆, inv_app_eq_eqToHom f h₄, h₅, h₇, h₈]
  simp only [eqToHom_map, Category.assoc, eqToHom_trans, eqToHom_trans_assoc]

section

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))}
  {T : sheafColours (tuplesDeRham X (Labels.{u} 1))} {H ℓ : sheafColours (point k)}
  {τ : 𝟙_ _ ⟶ T} {χ : T ⟶ (constantColour _).obj ℓ}
  {h : 𝟙_ _ ⟶ (constantColour (tuplesDeRham X (Labels.{u} 0))).obj H} {c : ℓ ⟶ H}
  {W : Prestack k} {D E : Type*} [Category* D] [Category* E] [MonoidalCategory D]
  [MonoidalCategory E] {R : D ⥤ E} [R.Monoidal] {Δ : E ⥤ D} [Δ.Monoidal]
  {Q : sheafColours (spreadPrestack X W (Labels.{u} 0)) ⥤ D} [Q.Monoidal]
  {K : sheafColours (spreadPrestack X W (Labels.{u} 1)) ⥤ E} [K.Monoidal]
  {F : sheafColours (spreadPrestack X W (Labels.{u} 0)) ⥤ E} [F.Monoidal]
  {G : sheafColours (tuplesDeRham X (Labels.{u} 0)) ⥤ E} [G.Monoidal]
  (e : atLabel (X := X) (W := W) (⟨1⟩ : Labels.{u} 1) ⋙ K ≅ Q ⋙ R) (a : K ⋙ Δ ≅ atDiagonal X W ⋙ Q)
  [NatTrans.IsMonoidal a.hom] (r : R ⋙ Δ ≅ 𝟭 D) [NatTrans.IsMonoidal r.hom]
  (e' : atPoint X ⟨1⟩ ⋙ colourPullback (spreadProj X W _) ⋙ K ≅
    (colourPullback (spreadProj X W _) ⋙ Q) ⋙ R) {B : sheafColours (point k) ⥤ D}
  (j : constantColour _ ⋙ colourPullback (spreadProj X W (Labels.{u} 0)) ⋙ Q ≅ B)
  (α : F ⋙ Δ ≅ Q) [NatTrans.IsMonoidal α.hom] (β : atPoint X ⟨0⟩ ⋙
    colourPullback (spreadProj X W (Labels.{u} 1)) ⋙ K ≅ G) [NatTrans.IsMonoidal β.hom]
  (γ : atLabel (X := X) (W := W) (⟨0⟩ : Labels.{u} 1) ⋙ K ≅ F)

/-- Integrals of Gysin maps, with other coefficients. -/
theorem IsGysinOperator.integratesTo_of_identified (he : ∀ M, ∃ h, e.hom.app M = eqToHom h)
    (ha : ∀ M, ∃ h, a.hom.app M = eqToHom h) (hr : ∀ M, ∃ h, r.hom.app M = eqToHom h)
    (he' : ∀ M, ∃ h, e'.hom.app M = eqToHom h) (hj : ∀ M, ∃ h, j.hom.app M = eqToHom h)
    (hα : ∀ M, ∃ h, α.hom.app M = eqToHom h) (hβ : ∀ M, ∃ h, β.hom.app M = eqToHom h)
    (hγ : ∀ M, ∃ h, γ.hom.app M = eqToHom h) (hc : IsDiagonalClass τ χ h c)
    {M M' N : sheafColours (spreadPrestack X W (Labels.{u} 0))} {ω : M ⟶ M' ⊗ N}
    {θ : (atLabel (⟨1⟩ : Labels.{u} 1)).obj M ⟶ (atLabel (⟨1⟩ : Labels.{u} 1)).obj M' ⊗
      (atLabel (⟨0⟩ : Labels.{u} 1)).obj (N ⊗ (constantColour _).obj ℓ)}
    (hθ : IsGysinOperator τ χ ω θ) (hΔ : ∀ Z, Function.Injective (Δ.map :
      (R.obj (Q.obj M) ⊗ K.obj ((colourPullback (spreadProj X W (Labels.{u} 1))).obj T) ⟶ Z) → _))
    {T' : D} (x : F.obj N ⟶ R.obj T') (hℓ : F.obj ((constantColour _).obj ℓ) = R.obj (B.obj ℓ))
    (hH : G.obj ((constantColour _).obj H) = R.obj (B.obj H)) :
    IntegratesTo R (ε G ≫ G.map h ≫ eqToHom hH) (B.map c)
      (δ F N ((constantColour _).obj ℓ) ≫ (x ⊗ₘ eqToHom hℓ) ≫ μ R _ _)
      (transportedOperator e (γ.hom.app _) θ) ((Q.map ω ≫ δ Q _ _) ≫
        Q.obj M' ◁ (α.inv.app N ≫ Δ.map x ≫ r.hom.app T')) := by
  have h₁ := IsGysinOperator.integratesTo e a r e' j he ha hr he' hc hθ
    (T' := T') (t := α.inv.app N ≫ Δ.map x ≫ r.hom.app T') (u := γ.hom.app _ ≫
      δ F N ((constantColour _).obj ℓ) ≫ (x ⊗ₘ eqToHom hℓ) ≫ μ R _ _) ?_ hΔ
  · have h₂ := h₁.coefficients
    have h₄ : (ε G ≫ G.map h ≫ eqToHom hH) = (ε (colourPullback (spreadProj X W _) ⋙ K) ≫
        (colourPullback (spreadProj X W (Labels.{u} 1)) ⋙ K).map (ε (atPoint X ⟨0⟩) ≫
          (atPoint X ⟨0⟩).map h ≫ eqToHom ((atPoint_constantColour X _ H).trans
            (atPoint_constantColour X _ H).symm)) ≫ e'.hom.app _) ≫ R.map (j.hom.app H) := by
      have h₃ := map_ε_comp_of_iso (F := atPoint X ⟨0⟩)
        (K := colourPullback (spreadProj X W (Labels.{u} 1)) ⋙ K) β h
      obtain ⟨_, h₅⟩ := hβ ((constantColour _).obj H)
      obtain ⟨_, h₆⟩ := he' ((constantColour _).obj H)
      obtain ⟨_, h₇⟩ := hj H
      rw [← Category.assoc (ε (atPoint X ⟨0⟩)), CategoryTheory.Functor.map_comp, Category.assoc,
        Category.assoc, Category.assoc, ← Category.assoc (ε (colourPullback _ ⋙ K)), h₃,
        inv_app_eq_eqToHom β h₅, h₆, h₇, eqToHom_map, eqToHom_map]
      simp only [Category.assoc, eqToHom_trans]
    have h₅ : transportedOperator e (γ.hom.app (N ⊗ (constantColour _).obj ℓ)) θ =
        transportedOperator e (𝟙 _) θ ≫ R.obj (Q.obj M') ◁ γ.hom.app _ := by
      simp only [transportedOperator, Category.assoc]
      congr 3
      rw [tensorHom_id, ← MonoidalCategory.tensorHom_def]
    rw [h₄, h₅]
    exact h₂
  · have h₃ := map_tensorHom_comp_of_iso α r x (eqToHom hℓ)
    obtain ⟨_, h₅⟩ := hγ (N ⊗ (constantColour _).obj ℓ)
    obtain ⟨_, h₆⟩ := hα (N ⊗ (constantColour _).obj ℓ)
    obtain ⟨_, h₇⟩ := ha ((atLabel (⟨0⟩ : Labels.{u} 1)).obj (N ⊗ (constantColour _).obj ℓ))
    obtain ⟨_, h₈⟩ := hα ((constantColour _).obj ℓ)
    obtain ⟨_, h₉⟩ := hr (B.obj ℓ)
    obtain ⟨_, h₁⟩ := hj ℓ
    rw [Δ.map_comp, Category.assoc, h₃, inv_app_eq_eqToHom α h₈, h₅, h₆, h₇, h₉, h₁]
    simp only [eqToHom_map, eqToHom_trans_assoc, eqToHom_trans]

end

section

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))}
  {T : sheafColours (tuplesDeRham X (Labels.{u} 1))} {H ℓ : sheafColours (point k)}
  {τ : 𝟙_ _ ⟶ T} {χ : T ⟶ (constantColour _).obj ℓ}
  {h : 𝟙_ _ ⟶ (constantColour (tuplesDeRham X (Labels.{u} 0))).obj H} {c : ℓ ⟶ H}
  {W : Prestack k} {D D' E E' B' : Type*} [Category* D] [Category* E] [Category* D'] [Category* E']
  [Category* B'] [MonoidalCategory D] [MonoidalCategory E] [MonoidalCategory D']
  [MonoidalCategory E'] {R' : D' ⥤ E'}
  {R : D ⥤ E} [R.Monoidal] {Δ : E ⥤ D} [Δ.Monoidal]
  {Q : sheafColours (spreadPrestack X W (Labels.{u} 0)) ⥤ D'} [Q.Monoidal] {Q' : D' ⥤ D}
  [Q'.Monoidal] {K : sheafColours (spreadPrestack X W (Labels.{u} 1)) ⥤ E'} [K.Monoidal]
  {K' : E' ⥤ E} [K'.Monoidal]
  {F : sheafColours (spreadPrestack X W (Labels.{u} 0)) ⥤ E'} [F.Monoidal]
  {G : sheafColours (tuplesDeRham X (Labels.{u} 0)) ⥤ E} [G.Monoidal]
  (e : atLabel (X := X) (W := W) (⟨1⟩ : Labels.{u} 1) ⋙ K ≅ Q ⋙ R') (e' : R' ⋙ K' ≅ Q' ⋙ R)
  (a : (K ⋙ K') ⋙ Δ ≅ atDiagonal X W ⋙ Q ⋙ Q')
  [NatTrans.IsMonoidal a.hom] (r : R ⋙ Δ ≅ 𝟭 D) [NatTrans.IsMonoidal r.hom]
  (p : atPoint X ⟨1⟩ ⋙ colourPullback (spreadProj X W (Labels.{u} 1)) ≅
      colourPullback (spreadProj X W (Labels.{u} 0)) ⋙ atLabel (⟨1⟩ : Labels.{u} 1))
  {B : sheafColours (point k) ⥤ B'} {B₁ : B' ⥤ D}
  (j : constantColour _ ⋙ colourPullback (spreadProj X W (Labels.{u} 0)) ⋙ Q ⋙ Q' ≅ B ⋙ B₁)
  (α : (F ⋙ K') ⋙ Δ ≅ Q ⋙ Q') [NatTrans.IsMonoidal α.hom] (β : atPoint X ⟨0⟩ ⋙
    colourPullback (spreadProj X W (Labels.{u} 1)) ⋙ K ⋙ K' ≅ G) [NatTrans.IsMonoidal β.hom]
  (γ : atLabel (X := X) (W := W) (⟨0⟩ : Labels.{u} 1) ⋙ K ≅ F)

/-- Integrals of Gysin maps along two squares. -/
theorem IsGysinOperator.integratesTo_of_pastedSquare (he : ∀ M, ∃ h, e.hom.app M = eqToHom h)
    (he' : ∀ M, ∃ h, e'.hom.app M = eqToHom h)
    (ha : ∀ M, ∃ h, a.hom.app M = eqToHom h) (hr : ∀ M, ∃ h, r.hom.app M = eqToHom h)
    (hp : ∀ M, ∃ h, p.hom.app M = eqToHom h) (hj : ∀ M, ∃ h, j.hom.app M = eqToHom h)
    (hα : ∀ M, ∃ h, α.hom.app M = eqToHom h) (hβ : ∀ M, ∃ h, β.hom.app M = eqToHom h)
    (hγ : ∀ M, ∃ h, γ.hom.app M = eqToHom h) (hc : IsDiagonalClass τ χ h c)
    {M M' N : sheafColours (spreadPrestack X W (Labels.{u} 0))} {ω : M ⟶ M' ⊗ N}
    {θ : (atLabel (⟨1⟩ : Labels.{u} 1)).obj M ⟶ (atLabel (⟨1⟩ : Labels.{u} 1)).obj M' ⊗
      (atLabel (⟨0⟩ : Labels.{u} 1)).obj (N ⊗ (constantColour _).obj ℓ)}
    (hθ : IsGysinOperator τ χ ω θ) (hΔ : ∀ Z, Function.Injective (Δ.map :
      (R.obj (Q'.obj (Q.obj M)) ⊗ K'.obj (K.obj ((colourPullback
        (spreadProj X W (Labels.{u} 1))).obj T)) ⟶ Z) → _))
    {T' : D} (x : K'.obj (F.obj N) ⟶ R.obj T')
    (hℓ : K'.obj (F.obj ((constantColour _).obj ℓ)) = R.obj (B₁.obj (B.obj ℓ)))
    (hH : G.obj ((constantColour _).obj H) = R.obj (B₁.obj (B.obj H))) :
    IntegratesTo R (ε G ≫ G.map h ≫ eqToHom hH) (B₁.map (B.map c))
      (K'.map (δ F N ((constantColour _).obj ℓ)) ≫ δ K' _ _ ≫ (x ⊗ₘ eqToHom hℓ) ≫ μ R _ _)
      (transportedOperator e' (𝟙 _) (transportedOperator e (γ.hom.app _) θ))
      (withCoefficients Q' (Q.map ω ≫ δ Q M' N)
        (α.inv.app N ≫ Δ.map x ≫ r.hom.app T' : Q'.obj (Q.obj N) ⟶ T')) := by
  have he₁ := exists_pastedSquare_hom_app he he'
  have hγ' (M) : ∃ h, ((Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight γ K').hom.app M =
      eqToHom h := by
    obtain ⟨h, hM⟩ := hγ M
    exact ⟨congrArg K'.obj h, by simp [hM, eqToHom_map]⟩
  have h₁ := IsGysinOperator.integratesTo_of_identified (pastedSquare e e') a r
    (pastedSquare p (pastedSquare e e')) j α β
    ((Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight γ K') he₁ ha hr
      (exists_pastedSquare_hom_app hp he₁) hj hα hβ hγ' hc hθ hΔ x hℓ hH
  have h₂ := transportedOperator_pastedSquare e e'
    (γ.hom.app (N ⊗ (constantColour _).obj ℓ)) (𝟙 _) θ
  simp only [comp_δ, Functor.comp_map, Functor.comp_obj, Category.assoc, Iso.trans_hom,
    NatTrans.comp_app, Iso.symm_hom, Functor.associator_inv_app, Functor.isoWhiskerRight_hom,
    Functor.whiskerRight_app, Category.id_comp] at h₁
  rw [← h₂, Category.comp_id, withCoefficients, Q'.map_comp, Category.assoc]
  exact h₁

end

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))}
  {T : sheafColours (tuplesDeRham X (Labels.{u} 1))} {H ℓ : sheafColours (point k)}
  {τ : 𝟙_ _ ⟶ T} {χ : T ⟶ (constantColour _).obj ℓ}
  {h : 𝟙_ _ ⟶ (constantColour (tuplesDeRham X (Labels.{u} 0))).obj H} {c : ℓ ⟶ H}
  {W : Prestack k} {D D' D'' E E' B' : Type*} [Category* D] [Category* E] [Category* D']
  [Category* D''] [Category* E'] [Category* B'] [MonoidalCategory D] [MonoidalCategory E]
  [MonoidalCategory D'] [MonoidalCategory D''] [MonoidalCategory E'] {R' : D' ⥤ E'}
  {R : D ⥤ E} [R.Monoidal] {Δ : E ⥤ D} [Δ.Monoidal]
  {Q : sheafColours (spreadPrestack X W (Labels.{u} 0)) ⥤ D'} [Q.Monoidal] {Q' : D' ⥤ D}
  [Q'.Monoidal] {K : sheafColours (spreadPrestack X W (Labels.{u} 1)) ⥤ E'} [K.Monoidal]
  {K' : E' ⥤ E} [K'.Monoidal]
  {F : sheafColours (spreadPrestack X W (Labels.{u} 0)) ⥤ E'} [F.Monoidal]
  {G : sheafColours (tuplesDeRham X (Labels.{u} 0)) ⥤ E} [G.Monoidal]
  (e : atLabel (X := X) (W := W) (⟨1⟩ : Labels.{u} 1) ⋙ K ≅ Q ⋙ R') (e' : R' ⋙ K' ≅ Q' ⋙ R)
  (a : (K ⋙ K') ⋙ Δ ≅ atDiagonal X W ⋙ Q ⋙ Q')
  [NatTrans.IsMonoidal a.hom] (r : R ⋙ Δ ≅ 𝟭 D) [NatTrans.IsMonoidal r.hom]
  (p : atPoint X ⟨1⟩ ⋙ colourPullback (spreadProj X W (Labels.{u} 1)) ≅
      colourPullback (spreadProj X W (Labels.{u} 0)) ⋙ atLabel (⟨1⟩ : Labels.{u} 1))
  {B : sheafColours (point k) ⥤ B'} {B₁ : B' ⥤ D}
  (j : constantColour _ ⋙ colourPullback (spreadProj X W (Labels.{u} 0)) ⋙ Q ⋙ Q' ≅ B ⋙ B₁)
  (α : (F ⋙ K') ⋙ Δ ≅ Q ⋙ Q') [NatTrans.IsMonoidal α.hom] (β : atPoint X ⟨0⟩ ⋙
    colourPullback (spreadProj X W (Labels.{u} 1)) ⋙ K ⋙ K' ≅ G) [NatTrans.IsMonoidal β.hom]
  (γ : atLabel (X := X) (W := W) (⟨0⟩ : Labels.{u} 1) ⋙ K ≅ F)
  {P : sheafColours (spreadPrestack X W (Labels.{u} 0)) ⥤ D''} [P.Monoidal] {P' : D'' ⥤ D}
  [P'.Monoidal] {J : D'' ⥤ E} (v : Q ⋙ Q' ≅ P ⋙ P') [NatTrans.IsMonoidal v.hom] (f : J ⋙ Δ ≅ P')

/-- **Integrals of Gysin maps**, in terms of the values at one point. -/
theorem IsGysinOperator.integratesTo_value (he : ∀ M, ∃ h, e.hom.app M = eqToHom h)
    (he' : ∀ M, ∃ h, e'.hom.app M = eqToHom h)
    (ha : ∀ M, ∃ h, a.hom.app M = eqToHom h) (hr : ∀ M, ∃ h, r.hom.app M = eqToHom h)
    (hp : ∀ M, ∃ h, p.hom.app M = eqToHom h) (hj : ∀ M, ∃ h, j.hom.app M = eqToHom h)
    (hα : ∀ M, ∃ h, α.hom.app M = eqToHom h) (hβ : ∀ M, ∃ h, β.hom.app M = eqToHom h)
    (hγ : ∀ M, ∃ h, γ.hom.app M = eqToHom h) (hv : ∀ M, ∃ h, v.hom.app M = eqToHom h)
    (hf : ∀ M, ∃ h, f.hom.app M = eqToHom h) (hc : IsDiagonalClass τ χ h c)
    {M M' N : sheafColours (spreadPrestack X W (Labels.{u} 0))} {ω : M ⟶ M' ⊗ N}
    {θ : (atLabel (⟨1⟩ : Labels.{u} 1)).obj M ⟶ (atLabel (⟨1⟩ : Labels.{u} 1)).obj M' ⊗
      (atLabel (⟨0⟩ : Labels.{u} 1)).obj (N ⊗ (constantColour _).obj ℓ)}
    (hθ : IsGysinOperator τ χ ω θ) (hΔ : ∀ Z, Function.Injective (Δ.map :
      (R.obj (Q'.obj (Q.obj M)) ⊗ K'.obj (K.obj ((colourPullback
        (spreadProj X W (Labels.{u} 1))).obj T)) ⟶ Z) → _))
    {L : D''} (t : P.obj N ⟶ L) {T' : D} (h₁ : K'.obj (F.obj N) = J.obj (P.obj N))
    (h₂ : J.obj L = R.obj T') (h₃ : P'.obj L = T')
    (hℓ : K'.obj (F.obj ((constantColour _).obj ℓ)) = R.obj (B₁.obj (B.obj ℓ)))
    (hH : G.obj ((constantColour _).obj H) = R.obj (B₁.obj (B.obj H))) :
    IntegratesTo R (ε G ≫ G.map h ≫ eqToHom hH) (B₁.map (B.map c))
      (K'.map (δ F N ((constantColour _).obj ℓ)) ≫ δ K' _ _ ≫
        ((eqToHom h₁ ≫ J.map t ≫ eqToHom h₂) ⊗ₘ eqToHom hℓ) ≫ μ R _ _)
      (transportedOperator e' (𝟙 _) (transportedOperator e (γ.hom.app _) θ))
      (v.hom.app M ≫ withCoefficients P' (withCoefficients P ω t) (eqToHom h₃) ≫
        v.inv.app M' ▷ T') := by
  have h₀ := IsGysinOperator.integratesTo_of_pastedSquare e e' a r p j α β γ he he' ha hr hp hj hα
    hβ hγ hc hθ hΔ (eqToHom h₁ ≫ J.map t ≫ eqToHom h₂) hℓ hH
  have h₄ : withCoefficients P' (withCoefficients P ω t) (eqToHom h₃) ≫ v.inv.app M' ▷ T' =
      P'.map (withCoefficients P ω t) ≫ δ P' _ _ ≫ (v.inv.app M' ⊗ₘ eqToHom h₃) := by
    rw [withCoefficients, Category.assoc, Category.assoc, tensorHom_def']
  rw [h₄, ← withCoefficients_baseChange v ω t (eqToHom h₃),
    ← map_coefficients_eq α r v f hα hr hv hf t h₁ h₂ h₃]
  exact h₀

end SatakeTheory.MainEquivalence
