/-
Lemmas only: composites of signed exchanges and changes of circles over marked surfaces.
-/
import Canon.Lemmas.RefinedNotions.SignedNaturality.CircleGroups.Proofs.LowerSurfaces
import Canon.Lemmas.RefinedNotions.SignedNaturality.Exchanges.Proofs.SignedExchanges

/-!
# Signed exchanges over marked surfaces

Over a marked surface signed exchanges of the upper circles compose with the changes of all circles
and with each other, on the generators of the multi-diagram itself.

## Main results

* `RefinedNotions.SignedNaturality.SignRule.IsUpperHom.comp_eq_double`,
  `RefinedNotions.SignedNaturality.IsSurfaceUpperHom.comp_eq_double`: two exchanges.
* `RefinedNotions.SignedNaturality.IsSignedExchange.comp_first_surface`,
  `RefinedNotions.SignedNaturality.IsSignedExchange.comp_second_surface`,
  `RefinedNotions.SignedNaturality.IsSignedExchange.comp_lower_surface`: changes of circles.
-/

open CategoryTheory Set HeegaardFloer HeegaardFloer.CurveFamily FloerAnalysis
open FurtherTheory.FloerNaturality FurtherProofs.FloerNaturality
open scoped Manifold ENNReal

noncomputable section

namespace RefinedNotions.SignedNaturality

variable [Fact (1 ≤ (3 : ℝ≥0∞))] {N : ℕ} {M : MultiDiagram N} {m : Fin M.k}
  {Δ : MultiAnalyticData M} {W : C(M.Surface, Circle)} {T : Set (Fin N)}
  {X : MarkedSurface M.Surface} {i i' j j' l l' o : Fin N}

/-- Products of hat tops for twisted signs, up to boundaries. -/
theorem SignRule.HasTopCycles.twist {D : MultiDiagram N} {σ : SignRule D.Surface D.d} {m : Fin D.k}
    {Δ : MultiAnalyticData D} {W : C(D.Surface, Circle)} {A : Set (Fin D.d → Circle → D.Surface)}
    {a b c : Fin N} (H : σ.HasTopCycles Δ m a b c) (h : D.curve a ∈ A ↔ D.curve b ∈ A)
    (h' : D.curve a ∈ A ↔ D.curve c ∈ A) :
    (σ.twist (classTwist W A)).HasTopCycles Δ m a b c := by
  intro J K hab hbc hac h₁ h₂ h₃ hK t u ht hu
  obtain ⟨h₀, θ, hθ, e⟩ := H h₁ h₂ h₃ hK ((isHatTop_twist_iff h).1 ht)
    ((isHatTop_twist_iff (h.symm.trans h')).1 hu)
  rw [IsTopCycle, product_twist_eq h h', differential_twist_eq h']
  exact ⟨h₀, θ, (isHatTop_twist_iff h').2 hθ, e⟩

/-- **Two exchanges** are one exchange, when products of hat tops of the three upper families are
hat tops, up to boundaries. -/
theorem SignRule.IsUpperHom.comp_eq_double {D : MultiDiagram N} {m : Fin D.k}
    {Δ : MultiAnalyticData D} {S₁ : Set (D.Generator i j)} {S₂ : Set (D.Generator i l)}
    {S₃ : Set (D.Generator i o)} (H : IsRectangleSetting D S₁ (torsionGenerators D m j l)
      (torsionGenerators D m l o) S₂ (torsionGenerators D m j o) S₃) {W : C(D.Surface, Circle)}
    {A : Set (Fin D.d → Circle → D.Surface)} (hjA : D.curve j ∉ A) (hlA : D.curve l ∉ A)
    (hoA : D.curve o ∉ A) (hc : IsUpperCorner D m S₁ S₃)
    (ht : (absoluteRule _ _).HasTopCycles Δ m j l o) {hij : i ≠ j} {hil : i ≠ l} {hio : i ≠ o}
    {hjl : j ≠ l} {hlo : l ≠ o} {hjo : j ≠ o} {P R V : D.PathOn}
    (hP : Δ.IsRegularPath 3 i j hij P) (hR : Δ.IsRegularPath 3 i l hil R)
    (hV : Δ.IsRegularPath 3 i o hio V)
    {φ : (((absoluteRule _ _).twist (classTwist W A)).pathComplex m P S₁).group ⟶
      (((absoluteRule _ _).twist (classTwist W A)).pathComplex m R S₂).group}
    {ψ : (((absoluteRule _ _).twist (classTwist W A)).pathComplex m R S₂).group ⟶
      (((absoluteRule _ _).twist (classTwist W A)).pathComplex m V S₃).group}
    {χ : (((absoluteRule _ _).twist (classTwist W A)).pathComplex m P S₁).group ⟶
      (((absoluteRule _ _).twist (classTwist W A)).pathComplex m V S₃).group}
    (hφ : ((absoluteRule _ _).twist (classTwist W A)).IsUpperHom Δ m hjl P R φ)
    (hψ : ((absoluteRule _ _).twist (classTwist W A)).IsUpperHom Δ m hlo R V ψ)
    (hχ : ((absoluteRule _ _).twist (classTwist W A)).IsUpperHom Δ m hjo P V χ) : φ ≫ ψ = χ :=
  hφ.comp_eq_of_hasTopCycles (isLawful_twist_absoluteRule _ m) H hc
    (ht.twist (iff_of_false hjA hlA) (iff_of_false hjA hoA)) hP hR hV hψ hχ

section General

variable {hij : i ≠ j} {hil : i ≠ l} {hio : i ≠ o} {hjl : j ≠ l} {hlo : l ≠ o} {hjo : j ≠ o}
  {S₁ : Set (M.Generator i j)} {S₃ : Set (M.Generator i l)} {P R : MarkedPath (M := M) X}

/-- **Composites over a marked surface** follow from those of the morphisms on its generators. -/
theorem IsSurfaceUpperHom.comp_eq_of {S : Set (M.Generator i o)} {V : MarkedPath (M := M) X}
    (h : ∀ φ ψ χ, SignRule.IsUpperHom (D := markedMulti M X) (S₁ := markedPoint M X i j '' S₁)
        (S₃ := markedPoint M X i l '' S₃) (sideRule W T X) (markedMultiData X Δ) m hjl P R φ →
      SignRule.IsUpperHom (D := markedMulti M X) (S₁ := markedPoint M X i l '' S₃)
        (S₃ := markedPoint M X i o '' S) (sideRule W T X) (markedMultiData X Δ) m hlo R V ψ →
      SignRule.IsUpperHom (D := markedMulti M X) (S₁ := markedPoint M X i j '' S₁)
        (S₃ := markedPoint M X i o '' S) (sideRule W T X) (markedMultiData X Δ) m hjo P V χ →
      φ ≫ ψ = χ)
    {φ : (surfaceComplex (M.pair i j hij) W m S₁ P).group ⟶
      (surfaceComplex (M.pair i l hil) W m S₃ R).group}
    {ψ : (surfaceComplex (M.pair i l hil) W m S₃ R).group ⟶
      (surfaceComplex (M.pair i o hio) W m S V).group}
    {χ : (surfaceComplex (M.pair i j hij) W m S₁ P).group ⟶
      (surfaceComplex (M.pair i o hio) W m S V).group}
    (hφ : IsSurfaceUpperHom W T m hij hjl hil S₁ S₃ Δ P R φ)
    (hψ : IsSurfaceUpperHom W T m hil hlo hio S₃ S Δ R V ψ)
    (hχ : IsSurfaceUpperHom W T m hij hjo hio S₁ S Δ P V χ) : φ ≫ ψ = χ := by
  obtain ⟨φ₀, k, _, hφ, e⟩ := hφ
  obtain ⟨ψ₀, _, k', hψ, e'⟩ := hψ
  obtain ⟨χ₀, _, _, hχ, e''⟩ := hχ
  have := k'.mono_hom
  exact (cancel_mono (ClassComplex.hom _ k'.isMap)).1 ((CommSq.horiz_comp ⟨e⟩ ⟨e'⟩).w.trans
    ((congrArg (ClassComplex.hom _ k.isMap ≫ ·) (h _ _ _ hφ hψ hχ)).trans e''.symm))

/-- Unique morphisms over a marked surface are unique on its generators. -/
theorem eq_of_forall_isSurfaceUpperHom (hi : i ∈ T) (hj : j ∉ T) (hl : l ∉ T)
    (h : ∀ φ φ', IsSurfaceUpperHom W T m hij hjl hil S₁ S₃ Δ P R φ →
      IsSurfaceUpperHom W T m hij hjl hil S₁ S₃ Δ P R φ' → φ = φ')
    {ψ ψ' : (SignRule.pathComplex (D := markedMulti M X) (sideRule W T X) m P
        (markedPoint M X i j '' S₁)).group ⟶ (SignRule.pathComplex (D := markedMulti M X)
          (sideRule W T X) m R (markedPoint M X i l '' S₃)).group}
    (hψ : SignRule.IsUpperHom (D := markedMulti M X) (sideRule W T X) (markedMultiData X Δ) m hjl P
      R ψ) (hψ' : SignRule.IsUpperHom (D := markedMulti M X) (sideRule W T X) (markedMultiData X Δ)
        m hjl P R ψ') : ψ = ψ' := by
  have h₁ := isCarriedBy_surfaceComplex (W := W) (m := m) hij hi hj P S₁
  have h₃ := isCarriedBy_surfaceComplex (W := W) (m := m) hil hi hl R S₃
  have := h₁.isIso_hom ((markedPoint M X i j).image S₁).surjective
  have := h₃.isIso_hom ((markedPoint M X i l).image S₃).surjective
  have key := h (ClassComplex.hom _ h₁.isMap ≫ ψ ≫ inv (ClassComplex.hom _ h₃.isMap))
    (ClassComplex.hom _ h₁.isMap ≫ ψ' ≫ inv (ClassComplex.hom _ h₃.isMap))
    ⟨ψ, h₁, h₃, hψ, by simp⟩ ⟨ψ', h₁, h₃, hψ', by simp⟩
  exact (cancel_mono _).1 ((cancel_epi _).1 key)

/-- **Two exchanges** over a marked surface are one exchange, when products of hat tops of the three
upper families are hat tops, up to boundaries. -/
theorem IsSurfaceUpperHom.comp_eq_double {S : Set (M.Generator i o)}
    (H : IsRectangleSetting (markedMulti M X) (markedPoint M X i j '' S₁)
      (torsionGenerators (markedMulti M X) m j l) (torsionGenerators (markedMulti M X) m l o)
      (markedPoint M X i l '' S₃) (torsionGenerators (markedMulti M X) m j o)
      (markedPoint M X i o '' S)) (hjT : j ∉ T) (hlT : l ∉ T) (hoT : o ∉ T)
    {V : MarkedPath (M := M) X} (hc : IsUpperCorner (markedMulti M X) m
      (markedPoint M X i j '' S₁) (markedPoint M X i o '' S))
    (ht : SignRule.HasTopCycles (D := markedMulti M X) (absoluteRule _ _) (markedMultiData X Δ) m
      j l o) (hP : (markedMultiData X Δ).IsRegularPath 3 i j hij P)
    (hR : (markedMultiData X Δ).IsRegularPath 3 i l hil R)
    (hV : (markedMultiData X Δ).IsRegularPath 3 i o hio V)
    {φ : (surfaceComplex (M.pair i j hij) W m S₁ P).group ⟶
      (surfaceComplex (M.pair i l hil) W m S₃ R).group}
    {ψ : (surfaceComplex (M.pair i l hil) W m S₃ R).group ⟶
      (surfaceComplex (M.pair i o hio) W m S V).group}
    {χ : (surfaceComplex (M.pair i j hij) W m S₁ P).group ⟶
      (surfaceComplex (M.pair i o hio) W m S V).group}
    (hφ : IsSurfaceUpperHom W T m hij hjl hil S₁ S₃ Δ P R φ)
    (hψ : IsSurfaceUpperHom W T m hil hlo hio S₃ S Δ R V ψ)
    (hχ : IsSurfaceUpperHom W T m hij hjo hio S₁ S Δ P V χ) : φ ≫ ψ = χ :=
  have h := injective_curve (markedMulti M X)
  hφ.comp_eq_of (fun _ _ _ h₁ h₂ h₃ => h₁.comp_eq_double H (mt h.mem_set_image.1 hjT)
    (mt h.mem_set_image.1 hlT) (mt h.mem_set_image.1 hoT) hc ht hP hR hV h₂ h₃) hψ hχ

end General

variable {U U' U'' : Set (Fin N)} {S : ∀ a b : Fin N, Set (M.Generator a b)}
  (H : IsSignedExchange (markedMulti M X) m U U' U'' fun a b => markedPoint M X a b '' S a b)
  {P P' R R' : MarkedPath (M := M) X}
include H

namespace IsSignedExchange

/-- **Exchanges after changes of the first upper circles** over a marked surface. -/
theorem comp_first_surface (hi : i ∈ U) (hj : j ∈ U') (hj' : j' ∈ U') (hl : l ∈ U'') (hjT : j ∉ T)
    (hjT' : j' ∉ T) (hlT : l ∉ T) {hij : i ≠ j} {hij' : i ≠ j'} {hil : i ≠ l} {hjj' : j ≠ j'}
    {hj'l : j' ≠ l} {hjl : j ≠ l} {S₁ : Set (M.Generator i j)} {S₂ : Set (M.Generator i j')}
    {S₃ : Set (M.Generator i l)} (e₁ : S i j = S₁) (e₂ : S i j' = S₂) (e₃ : S i l = S₃)
    (hP : (markedMultiData X Δ).IsRegularPath 3 i j hij P)
    (hP' : (markedMultiData X Δ).IsRegularPath 3 i j' hij' P')
    (hR : (markedMultiData X Δ).IsRegularPath 3 i l hil R)
    {φ : (surfaceComplex (M.pair i j hij) W m S₁ P).group ⟶
      (surfaceComplex (M.pair i j' hij') W m S₂ P').group}
    {φ' : (surfaceComplex (M.pair i j' hij') W m S₂ P').group ⟶
      (surfaceComplex (M.pair i l hil) W m S₃ R).group}
    {φ'' : (surfaceComplex (M.pair i j hij) W m S₁ P).group ⟶
      (surfaceComplex (M.pair i l hil) W m S₃ R).group}
    (hφ : IsSurfaceUpperHom W T m hij hjj' hij' S₁ S₂ Δ P P' φ)
    (hφ' : IsSurfaceUpperHom W T m hij' hj'l hil S₂ S₃ Δ P' R φ')
    (hφ'' : IsSurfaceUpperHom W T m hij hjl hil S₁ S₃ Δ P R φ'') : φ ≫ φ' = φ'' := by
  subst e₁ e₂ e₃
  have hc := injective_curve (markedMulti M X)
  exact hφ.comp_eq_of (fun _ _ _ h h' h'' => H.comp_first hi hj hj' hl
    (mt hc.mem_set_image.1 hjT) (mt hc.mem_set_image.1 hjT') (mt hc.mem_set_image.1 hlT) hP hP' hR h
      h' h'') hφ' hφ''

/-- **Exchanges before changes of the second upper circles** over a marked surface. -/
theorem comp_second_surface (hi : i ∈ U) (hj : j ∈ U') (hl : l ∈ U'') (hl' : l' ∈ U'') (hjT : j ∉ T)
    (hlT : l ∉ T) (hlT' : l' ∉ T) {hij : i ≠ j} {hil : i ≠ l} {hil' : i ≠ l'} {hll' : l ≠ l'}
    {hjl : j ≠ l} {hjl' : j ≠ l'} {S₁ : Set (M.Generator i j)} {S₂ : Set (M.Generator i l)}
    {S₃ : Set (M.Generator i l')} (e₁ : S i j = S₁) (e₂ : S i l = S₂) (e₃ : S i l' = S₃)
    (hP : (markedMultiData X Δ).IsRegularPath 3 i j hij P)
    (hR : (markedMultiData X Δ).IsRegularPath 3 i l hil R)
    (hR' : (markedMultiData X Δ).IsRegularPath 3 i l' hil' R')
    {φ : (surfaceComplex (M.pair i j hij) W m S₁ P).group ⟶
      (surfaceComplex (M.pair i l hil) W m S₂ R).group}
    {φ' : (surfaceComplex (M.pair i l hil) W m S₂ R).group ⟶
      (surfaceComplex (M.pair i l' hil') W m S₃ R').group}
    {φ'' : (surfaceComplex (M.pair i j hij) W m S₁ P).group ⟶
      (surfaceComplex (M.pair i l' hil') W m S₃ R').group}
    (hφ : IsSurfaceUpperHom W T m hij hjl hil S₁ S₂ Δ P R φ)
    (hφ' : IsSurfaceUpperHom W T m hil hll' hil' S₂ S₃ Δ R R' φ')
    (hφ'' : IsSurfaceUpperHom W T m hij hjl' hil' S₁ S₃ Δ P R' φ'') : φ ≫ φ' = φ'' := by
  subst e₁ e₂ e₃
  have hc := injective_curve (markedMulti M X)
  exact hφ.comp_eq_of (fun _ _ _ h h' h'' => H.comp_second hi hj hl hl'
    (mt hc.mem_set_image.1 hjT) (mt hc.mem_set_image.1 hlT) (mt hc.mem_set_image.1 hlT') hP hR hR' h
      h' h'') hφ' hφ''

/-- **Exchanges commute with changes of the lower circles** over a marked surface when they are
unique. -/
theorem comp_lower_surface (hi : i ∈ U) (hi' : i' ∈ U) (hj : j ∈ U') (hl : l ∈ U'') (hiT : i ∈ T)
    (hiT' : i' ∈ T) (hjT : j ∉ T) (hlT : l ∉ T) {hii' : i ≠ i'} {hij : i ≠ j} {hil : i ≠ l}
    {hi'j : i' ≠ j} {hi'l : i' ≠ l} {hjl : j ≠ l} {S₁ : Set (M.Generator i' j)}
    {S₂ : Set (M.Generator i j)} {S₃ : Set (M.Generator i' l)} {S₄ : Set (M.Generator i l)}
    (e₁ : S i' j = S₁) (e₂ : S i j = S₂) (e₃ : S i' l = S₃) (e₄ : S i l = S₄)
    (hP : (markedMultiData X Δ).IsRegularPath 3 i' j hi'j P)
    (hP' : (markedMultiData X Δ).IsRegularPath 3 i j hij P')
    (hR : (markedMultiData X Δ).IsRegularPath 3 i' l hi'l R)
    (hR' : (markedMultiData X Δ).IsRegularPath 3 i l hil R')
    (h : ∀ φ φ', IsSurfaceUpperHom W T m hij hjl hil S₂ S₄ Δ P' R' φ →
      IsSurfaceUpperHom W T m hij hjl hil S₂ S₄ Δ P' R' φ' → φ = φ')
    {φ : (surfaceComplex (M.pair i' j hi'j) W m S₁ P).group ⟶
      (surfaceComplex (M.pair i j hij) W m S₂ P').group}
    {φ' : (surfaceComplex (M.pair i' l hi'l) W m S₃ R).group ⟶
      (surfaceComplex (M.pair i l hil) W m S₄ R').group}
    {ψ : (surfaceComplex (M.pair i' j hi'j) W m S₁ P).group ⟶
      (surfaceComplex (M.pair i' l hi'l) W m S₃ R).group}
    {ψ' : (surfaceComplex (M.pair i j hij) W m S₂ P').group ⟶
      (surfaceComplex (M.pair i l hil) W m S₄ R').group}
    (hφ : IsSurfaceLowerHom W T m hii' hi'j hij S₁ S₂ Δ P P' φ)
    (hφ' : IsSurfaceLowerHom W T m hii' hi'l hil S₃ S₄ Δ R R' φ')
    (hψ : IsSurfaceUpperHom W T m hi'j hjl hi'l S₁ S₃ Δ P R ψ)
    (hψ' : IsSurfaceUpperHom W T m hij hjl hil S₂ S₄ Δ P' R' ψ') : φ ≫ ψ' = ψ ≫ φ' := by
  subst e₁ e₂ e₃ e₄
  obtain ⟨φ₀, k, _, hφ, e⟩ := hφ
  obtain ⟨φ₁, _, _, hφ', e'⟩ := hφ'
  obtain ⟨ψ₀, _, _, hψ, f⟩ := hψ
  obtain ⟨ψ₁, _, k', hψ', f'⟩ := hψ'
  have hc := injective_curve (markedMulti M X)
  have a := H.comp_lower hi hi' hj hl (mem_image_of_mem _ hiT) (mem_image_of_mem _ hiT')
    (mt hc.mem_set_image.1 hlT) hP hP' hR hR'
    (fun _ _ => eq_of_forall_isSurfaceUpperHom hiT hjT hlT h) hφ hφ' hψ hψ'
  have := k'.mono_hom
  exact (cancel_mono (ClassComplex.hom _ k'.isMap)).1 ((CommSq.horiz_comp ⟨e⟩ ⟨f'⟩).w.trans
    ((congrArg (ClassComplex.hom _ k.isMap ≫ ·) a).trans (CommSq.horiz_comp ⟨f⟩ ⟨e'⟩).w.symm))

end IsSignedExchange

end RefinedNotions.SignedNaturality
