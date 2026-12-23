/-
Squares of the morphisms of hat tops over marked surfaces.
-/
import Canon.Lemmas.RefinedNotions.SignedNaturality.CircleGroups.Proofs.CornerSquares
import Canon.Lemmas.RefinedNotions.SignedNaturality.CircleGroups.Proofs.LowerSurfaces

/-!
# Squares over marked surfaces

The generators of two multi-diagrams are the names of points on marked surfaces.  If the complexes
on the points of a corner on the one surface are carried to those on the other one, then the
morphisms of hat tops of the generators commute with these maps.

## Main results

* `RefinedNotions.SignedNaturality.IsSurfaceUpperHom.comp_hom_eq`: the squares of the second corner.
* `RefinedNotions.SignedNaturality.IsSurfaceLowerHom.comp_hom_eq`: the squares of the first corner.
-/

open CategoryTheory Set Function HeegaardFloer HeegaardFloer.CurveFamily FloerAnalysis
open FurtherTheory.FloerNaturality FurtherProofs.FloerNaturality
open scoped Manifold ENNReal

noncomputable section

namespace RefinedNotions.SignedNaturality

/-- A square with a square over it and three squares between them. -/
theorem comp_eq_comp_of_over {C : Type*} [Category* C] {A B A' B' U V U' V' : C} {t : A ⟶ B}
    {t' : A' ⟶ B'} {φ : U ⟶ V} {φ' : U' ⟶ V'} {g : A ⟶ A'} {g' : B ⟶ B'} {k : U ⟶ U'} {k' : V ⟶ V'}
    {p : A ⟶ U} {q : B ⟶ V} {p' : A' ⟶ U'} {q' : B' ⟶ V'} [Mono q'] (e : φ ≫ k' = k ≫ φ')
    (h : t ≫ q = p ≫ φ) (h' : t' ≫ q' = p' ≫ φ') (hp : p ≫ k = g ≫ p') (hq : q ≫ k' = g' ≫ q') :
    t ≫ g' = g ≫ t' := by
  rw [← cancel_mono q', Category.assoc, Category.assoc, h', ← hq, reassoc_of% h, e,
    reassoc_of% hp]

variable {N N' : ℕ} {M : MultiDiagram N} {M' : MultiDiagram N'} {i j l : Fin N} {i' j' l' : Fin N'}
  {W : C(M.Surface, Circle)} {W' : C(M'.Surface, Circle)} {T : Set (Fin N)} {T' : Set (Fin N')}
  {m : Fin M.k} {m' : Fin M'.k} {X : MarkedSurface M.Surface} {X' : MarkedSurface M'.Surface}
  {hij : i ≠ j} {hjl : j ≠ l} {hil : i ≠ l} {hij' : i' ≠ j'} {hjl' : j' ≠ l'} {hil' : i' ≠ l'}

variable [Fact (1 ≤ (3 : ℝ≥0∞))] {Δ : MultiAnalyticData M} {Δ' : MultiAnalyticData M'}

section Upper

variable {S₁ : Set (M.Generator i j)} {S₃ : Set (M.Generator i l)} {S₁' : Set (M'.Generator i' j')}
  {S₃' : Set (M'.Generator i' l')} {P R : MarkedPath (M := M) X} {P' R' : MarkedPath (M := M') X'}

/-- **Squares of the second corner**: the morphisms of hat tops commute with the maps of the
complexes on the generators. -/
theorem IsSurfaceUpperHom.comp_hom_eq
    {ι₁ : markedPoint M X i j '' S₁ → markedPoint M' X' i' j' '' S₁'}
    {ι₃ : markedPoint M X i l '' S₃ → markedPoint M' X' i' l' '' S₃'}
    {ε₁ : markedPoint M X i j '' S₁ → ℤˣ} {ε₃ : markedPoint M X i l '' S₃ → ℤˣ}
    (h : SignRule.HasUpperSquare (D := markedMulti M X) (D' := markedMulti M' X') (sideRule W T X)
      (sideRule W' T' X') m m' hjl hjl' ι₁ ι₃ ε₁ ε₃ (markedMultiData X Δ) (markedMultiData X' Δ')
      P R P' R')
    (huniq : ∀ φ φ' : (SignRule.pathComplex (D := markedMulti M X) (sideRule W T X) m P
      (markedPoint M X i j '' S₁)).group ⟶ (SignRule.pathComplex (D := markedMulti M X)
        (sideRule W T X) m R (markedPoint M X i l '' S₃)).group,
      SignRule.IsUpperHom (D := markedMulti M X) (sideRule W T X) (markedMultiData X Δ) m hjl P R
        φ → SignRule.IsUpperHom (D := markedMulti M X) (sideRule W T X) (markedMultiData X Δ) m hjl
          P R φ' → φ = φ')
    (huniq' : ∀ φ φ' : (SignRule.pathComplex (D := markedMulti M' X') (sideRule W' T' X') m' P'
      (markedPoint M' X' i' j' '' S₁')).group ⟶ (SignRule.pathComplex (D := markedMulti M' X')
        (sideRule W' T' X') m' R' (markedPoint M' X' i' l' '' S₃')).group,
      SignRule.IsUpperHom (D := markedMulti M' X') (sideRule W' T' X') (markedMultiData X' Δ') m'
        hjl' P' R' φ → SignRule.IsUpperHom (D := markedMulti M' X') (sideRule W' T' X')
          (markedMultiData X' Δ') m' hjl' P' R' φ' → φ = φ')
    {t : (surfaceComplex (M.pair i j hij) W m S₁ P).group ⟶
      (surfaceComplex (M.pair i l hil) W m S₃ R).group}
    (ht : IsSurfaceUpperHom W T m hij hjl hil S₁ S₃ Δ P R t)
    {t' : (surfaceComplex (M'.pair i' j' hij') W' m' S₁' P').group ⟶
      (surfaceComplex (M'.pair i' l' hil') W' m' S₃' R').group}
    (ht' : IsSurfaceUpperHom W' T' m' hij' hjl' hil' S₁' S₃' Δ' P' R' t') {κ₁ : S₁ → S₁'}
    {κ₃ : S₃ → S₃'} {η₁ : S₁ → ℤˣ} {η₃ : S₃ → ℤˣ}
    (hκ₁ : ∀ x, (markedPoint M' X' i' j').image S₁' (κ₁ x) = ι₁ ((markedPoint M X i j).image S₁ x))
    (hκ₃ : ∀ x, (markedPoint M' X' i' l').image S₃' (κ₃ x) = ι₃ ((markedPoint M X i l).image S₃ x))
    (hη₁ : ∀ x, η₁ x = ε₁ ((markedPoint M X i j).image S₁ x))
    (hη₃ : ∀ x, η₃ x = ε₃ ((markedPoint M X i l).image S₃ x))
    (k₁ : (surfaceComplex (M.pair i j hij) W m S₁ P).IsCarriedBy
      (surfaceComplex (M'.pair i' j' hij') W' m' S₁' P') κ₁ η₁)
    (k₃ : (surfaceComplex (M.pair i l hil) W m S₃ R).IsCarriedBy
      (surfaceComplex (M'.pair i' l' hil') W' m' S₃' R') κ₃ η₃) :
    t ≫ ClassComplex.hom _ k₃.isMap = ClassComplex.hom _ k₁.isMap ≫ t' := by
  obtain ⟨K₁, K₃, φ, φ', hφ, hφ', e⟩ := h
  obtain ⟨ψ, h₁, h₃, hψ, e₁⟩ := ht
  obtain ⟨ψ', h₁', h₃', hψ', e₂⟩ := ht'
  obtain rfl := huniq _ _ hφ hψ
  obtain rfl := huniq' _ _ hφ' hψ'
  obtain rfl : η₁ = fun x => ε₁ ((markedPoint M X i j).image S₁ x) := funext hη₁
  obtain rfl : η₃ = fun x => ε₃ ((markedPoint M X i l).image S₃ x) := funext hη₃
  have := h₃'.mono_hom
  exact comp_eq_comp_of_over e e₁ e₂ (h₁.hom_comp_hom_of_names h₁' K₁ hκ₁)
    (h₃.hom_comp_hom_of_names h₃' K₃ hκ₃)

end Upper

section Lower

variable {S₂ : Set (M.Generator j l)} {S₃ : Set (M.Generator i l)} {S₂' : Set (M'.Generator j' l')}
  {S₃' : Set (M'.Generator i' l')} {Q R : MarkedPath (M := M) X} {Q' R' : MarkedPath (M := M') X'}

/-- **Squares of the first corner**: the morphisms of hat tops commute with the maps of the
complexes on the generators. -/
theorem IsSurfaceLowerHom.comp_hom_eq
    {ι₂ : markedPoint M X j l '' S₂ → markedPoint M' X' j' l' '' S₂'}
    {ι₃ : markedPoint M X i l '' S₃ → markedPoint M' X' i' l' '' S₃'}
    {ε₂ : markedPoint M X j l '' S₂ → ℤˣ} {ε₃ : markedPoint M X i l '' S₃ → ℤˣ}
    (h : SignRule.HasLowerSquare (D := markedMulti M X) (D' := markedMulti M' X') (sideRule W T X)
      (sideRule W' T' X') m m' hij hij' ι₂ ι₃ ε₂ ε₃ (markedMultiData X Δ) (markedMultiData X' Δ')
      Q R Q' R')
    (huniq : ∀ φ φ' : (SignRule.pathComplex (D := markedMulti M X) (sideRule W T X) m Q
      (markedPoint M X j l '' S₂)).group ⟶ (SignRule.pathComplex (D := markedMulti M X)
        (sideRule W T X) m R (markedPoint M X i l '' S₃)).group,
      SignRule.IsLowerHom (D := markedMulti M X) (sideRule W T X) (markedMultiData X Δ) m hij Q R
        φ → SignRule.IsLowerHom (D := markedMulti M X) (sideRule W T X) (markedMultiData X Δ) m hij
          Q R φ' → φ = φ')
    (huniq' : ∀ φ φ' : (SignRule.pathComplex (D := markedMulti M' X') (sideRule W' T' X') m' Q'
      (markedPoint M' X' j' l' '' S₂')).group ⟶ (SignRule.pathComplex (D := markedMulti M' X')
        (sideRule W' T' X') m' R' (markedPoint M' X' i' l' '' S₃')).group,
      SignRule.IsLowerHom (D := markedMulti M' X') (sideRule W' T' X') (markedMultiData X' Δ') m'
        hij' Q' R' φ → SignRule.IsLowerHom (D := markedMulti M' X') (sideRule W' T' X')
          (markedMultiData X' Δ') m' hij' Q' R' φ' → φ = φ')
    {t : (surfaceComplex (M.pair j l hjl) W m S₂ Q).group ⟶
      (surfaceComplex (M.pair i l hil) W m S₃ R).group}
    (ht : IsSurfaceLowerHom W T m hij hjl hil S₂ S₃ Δ Q R t)
    {t' : (surfaceComplex (M'.pair j' l' hjl') W' m' S₂' Q').group ⟶
      (surfaceComplex (M'.pair i' l' hil') W' m' S₃' R').group}
    (ht' : IsSurfaceLowerHom W' T' m' hij' hjl' hil' S₂' S₃' Δ' Q' R' t') {κ₂ : S₂ → S₂'}
    {κ₃ : S₃ → S₃'} {η₂ : S₂ → ℤˣ} {η₃ : S₃ → ℤˣ}
    (hκ₂ : ∀ x, (markedPoint M' X' j' l').image S₂' (κ₂ x) = ι₂ ((markedPoint M X j l).image S₂ x))
    (hκ₃ : ∀ x, (markedPoint M' X' i' l').image S₃' (κ₃ x) = ι₃ ((markedPoint M X i l).image S₃ x))
    (hη₂ : ∀ x, η₂ x = ε₂ ((markedPoint M X j l).image S₂ x))
    (hη₃ : ∀ x, η₃ x = ε₃ ((markedPoint M X i l).image S₃ x))
    (k₂ : (surfaceComplex (M.pair j l hjl) W m S₂ Q).IsCarriedBy
      (surfaceComplex (M'.pair j' l' hjl') W' m' S₂' Q') κ₂ η₂)
    (k₃ : (surfaceComplex (M.pair i l hil) W m S₃ R).IsCarriedBy
      (surfaceComplex (M'.pair i' l' hil') W' m' S₃' R') κ₃ η₃) :
    t ≫ ClassComplex.hom _ k₃.isMap = ClassComplex.hom _ k₂.isMap ≫ t' := by
  obtain ⟨K₂, K₃, φ, φ', hφ, hφ', e⟩ := h
  obtain ⟨ψ, h₂, h₃, hψ, e₁⟩ := ht
  obtain ⟨ψ', h₂', h₃', hψ', e₂⟩ := ht'
  obtain rfl := huniq _ _ hφ hψ
  obtain rfl := huniq' _ _ hφ' hψ'
  obtain rfl : η₂ = fun x => ε₂ ((markedPoint M X j l).image S₂ x) := funext hη₂
  obtain rfl : η₃ = fun x => ε₃ ((markedPoint M X i l).image S₃ x) := funext hη₃
  have := h₃'.mono_hom
  exact comp_eq_comp_of_over e e₁ e₂ (h₂.hom_comp_hom_of_names h₂' K₂ hκ₂)
    (h₃.hom_comp_hom_of_names h₃' K₃ hκ₃)

end Lower

end RefinedNotions.SignedNaturality
