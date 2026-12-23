/-
Composites of the squares of carried corners.
-/
import Canon.Lemmas.RefinedNotions.SignedNaturality.CircleGroups.Proofs.CarriedCorners

/-!
# Composites of carried corners

The points of a corner are carried to those of a second one, and these to those of a third one.  If
the morphism of a hat top in the second corner is unique, then the morphisms of the first and of the
third one commute with the composites.  Complexes that name the points of a corner otherwise are
carried with the same signs.

## Main results

* `RefinedNotions.SignedNaturality.ClassComplex.IsCarriedBy.of_names`: other names of the points.
* `RefinedNotions.SignedNaturality.SignRule.HasUpperSquare.trans`,
  `RefinedNotions.SignedNaturality.SignRule.HasLowerSquare.trans`: composites.
-/

open CategoryTheory Set Finsupp HeegaardFloer HeegaardFloer.CurveFamily FloerAnalysis
open FurtherProofs.FloerNaturality
open scoped ENNReal

noncomputable section

namespace RefinedNotions.SignedNaturality

namespace ClassComplex.IsCarriedBy

variable {A A' B B' : ClassComplex} {e : A.basis → A'.basis} {e' : B.basis → B'.basis}
  {ι : A'.basis → B'.basis} {κ : A.basis → B.basis} {ε : A'.basis → ℤˣ} (h : A.IsCarriedBy A' e 1)
  (h' : B.IsCarriedBy B' e' 1) (k : A'.IsCarriedBy B' ι ε) (hκ : ∀ x, e' (κ x) = ι (e x))
include h h' k hκ

/-- **Other names of the points**: a carried complex whose points are named otherwise. -/
theorem of_names : A.IsCarriedBy B κ fun x => ε (e x) where
  injective x y hxy := h.injective (k.injective (by rw [← hκ, ← hκ, hxy]))
  classes_iff {x y} := by rw [← h'.classes_iff, hκ, hκ, k.classes_iff, h.classes_iff]
  exists_eq {x v} hv := by
    rw [← h'.classes_iff, hκ] at hv
    obtain ⟨y, hy⟩ := k.exists_eq hv
    obtain ⟨z, rfl⟩ := h.exists_eq (k.classes_iff.1 (hy ▸ hv))
    exact ⟨z, h'.injective ((hκ z).trans hy)⟩
  entry x y := by
    have h1 := h'.entry (κ x) (κ y)
    have h2 := h.entry x y
    rw [hκ, hκ, k.entry] at h1
    simp only [Pi.one_apply, Units.val_one, one_mul] at h1 h2
    rw [← h1, h2]

/-- The morphisms. -/
theorem hom_comp_hom_of_names :
    hom _ h.isMap ≫ hom _ k.isMap = hom _ (h.of_names h' k hκ).isMap ≫ hom _ h'.isMap := by
  rw [h.hom_comp_hom k, (h.of_names h' k hκ).hom_comp_hom h']
  congr 1
  have e₁ : ι ∘ e = e' ∘ κ := funext fun x => (hκ x).symm
  have e₂ : (fun x => (1 : A.basis → ℤˣ) x * ε (e x)) =
      fun x => ε (e x) * (1 : B.basis → ℤˣ) (κ x) := funext fun x => mul_comm _ _
  rw [e₁, e₂]

end ClassComplex.IsCarriedBy

namespace SignRule

variable [Fact (1 ≤ (3 : ℝ≥0∞))] {n n' n'' : ℕ} {D : MultiDiagram n} {D' : MultiDiagram n'}
  {D'' : MultiDiagram n''} {σ : SignRule D.Surface D.d} {σ' : SignRule D'.Surface D'.d}
  {σ'' : SignRule D''.Surface D''.d} {m : Fin D.k} {m' : Fin D'.k} {m'' : Fin D''.k}
  {Δ : MultiAnalyticData D} {Δ' : MultiAnalyticData D'} {Δ'' : MultiAnalyticData D''}
  {i j l : Fin n} {i' j' l' : Fin n'} {i'' j'' l'' : Fin n''} {P Q R : D.PathOn}
  {P' Q' R' : D'.PathOn} {P'' Q'' R'' : D''.PathOn}

/-- **Composites of squares** of the second corner. -/
theorem HasUpperSquare.trans {hjl : j ≠ l} {hjl' : j' ≠ l'} {hjl'' : j'' ≠ l''}
    {S₁ : Set (D.Generator i j)} {S₃ : Set (D.Generator i l)} {S₁' : Set (D'.Generator i' j')}
    {S₃' : Set (D'.Generator i' l')} {S₁'' : Set (D''.Generator i'' j'')}
    {S₃'' : Set (D''.Generator i'' l'')} {ι₁ : S₁ → S₁'} {ι₃ : S₃ → S₃'} {ε₁ : S₁ → ℤˣ}
    {ε₃ : S₃ → ℤˣ} {κ₁ : S₁' → S₁''} {κ₃ : S₃' → S₃''} {η₁ : S₁' → ℤˣ} {η₃ : S₃' → ℤˣ}
    (h : HasUpperSquare σ σ' m m' hjl hjl' ι₁ ι₃ ε₁ ε₃ Δ Δ' P R P' R')
    (h' : HasUpperSquare σ' σ'' m' m'' hjl' hjl'' κ₁ κ₃ η₁ η₃ Δ' Δ'' P' R' P'' R'')
    (huniq : ∀ φ φ' : (σ'.pathComplex m' P' S₁').group ⟶ (σ'.pathComplex m' R' S₃').group,
      σ'.IsUpperHom Δ' m' hjl' P' R' φ → σ'.IsUpperHom Δ' m' hjl' P' R' φ' → φ = φ') :
    HasUpperSquare σ σ'' m m'' hjl hjl'' (κ₁ ∘ ι₁) (κ₃ ∘ ι₃) (fun x => ε₁ x * η₁ (ι₁ x))
      (fun x => ε₃ x * η₃ (ι₃ x)) Δ Δ'' P R P'' R'' := by
  obtain ⟨k₁, k₃, φ, φ', hφ, hφ', e⟩ := h
  obtain ⟨k₁', k₃', ψ, ψ', hψ, hψ', e'⟩ := h'
  obtain rfl := huniq _ _ hφ' hψ
  refine ⟨k₁.trans k₁', k₃.trans k₃', φ, ψ', hφ, hψ', ?_⟩
  exact ((congrArg (φ ≫ ·) (k₃.hom_comp_hom k₃').symm).trans
    (CommSq.horiz_comp ⟨e.symm⟩ ⟨e'.symm⟩).w.symm).trans
      (congrArg (· ≫ ψ') (k₁.hom_comp_hom k₁'))

/-- **Composites of squares** of the first corner. -/
theorem HasLowerSquare.trans {hij : i ≠ j} {hij' : i' ≠ j'} {hij'' : i'' ≠ j''}
    {S₂ : Set (D.Generator j l)} {S₃ : Set (D.Generator i l)} {S₂' : Set (D'.Generator j' l')}
    {S₃' : Set (D'.Generator i' l')} {S₂'' : Set (D''.Generator j'' l'')}
    {S₃'' : Set (D''.Generator i'' l'')} {ι₂ : S₂ → S₂'} {ι₃ : S₃ → S₃'} {ε₂ : S₂ → ℤˣ}
    {ε₃ : S₃ → ℤˣ} {κ₂ : S₂' → S₂''} {κ₃ : S₃' → S₃''} {η₂ : S₂' → ℤˣ} {η₃ : S₃' → ℤˣ}
    (h : HasLowerSquare σ σ' m m' hij hij' ι₂ ι₃ ε₂ ε₃ Δ Δ' Q R Q' R')
    (h' : HasLowerSquare σ' σ'' m' m'' hij' hij'' κ₂ κ₃ η₂ η₃ Δ' Δ'' Q' R' Q'' R'')
    (huniq : ∀ φ φ' : (σ'.pathComplex m' Q' S₂').group ⟶ (σ'.pathComplex m' R' S₃').group,
      σ'.IsLowerHom Δ' m' hij' Q' R' φ → σ'.IsLowerHom Δ' m' hij' Q' R' φ' → φ = φ') :
    HasLowerSquare σ σ'' m m'' hij hij'' (κ₂ ∘ ι₂) (κ₃ ∘ ι₃) (fun x => ε₂ x * η₂ (ι₂ x))
      (fun x => ε₃ x * η₃ (ι₃ x)) Δ Δ'' Q R Q'' R'' := by
  obtain ⟨k₂, k₃, φ, φ', hφ, hφ', e⟩ := h
  obtain ⟨k₂', k₃', ψ, ψ', hψ, hψ', e'⟩ := h'
  obtain rfl := huniq _ _ hφ' hψ
  refine ⟨k₂.trans k₂', k₃.trans k₃', φ, ψ', hφ, hψ', ?_⟩
  exact ((congrArg (φ ≫ ·) (k₃.hom_comp_hom k₃').symm).trans
    (CommSq.horiz_comp ⟨e.symm⟩ ⟨e'.symm⟩).w.symm).trans
      (congrArg (· ≫ ψ') (k₂.hom_comp_hom k₂'))

end SignRule

end RefinedNotions.SignedNaturality
