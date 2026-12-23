import Canon.Lemmas.SatakeTheory.CoarseFunctor.Transforms.Proofs.Characteristic

/-!
# Direct images along maps to a closed locus

The direct image of a crystal along a map that lands in a closed locus vanishes on the complement,
and has no characteristic covectors there.

## Main results

* `SatakeTheory.Transforms.IsDirectImage.isZero_of_cutOut`
* `SatakeTheory.Transforms.IsDirectImage.not_isCharacteristic`
-/

noncomputable section

universe u

open CategoryTheory Limits MonoidalCategory Pretriangulated DerivedGeometry
  DerivedGeometry.ClassicalPrestack LanglandsTheory.Kashiwara

namespace SatakeTheory.Transforms

variable {k : Type u} [Field k] [CharZero k] {X Y : ClassicalPrestack k}
  {f : X.toBasedCategory ⥤ᵇ Y.toBasedCategory} {M : Crystals X} {V : Crystals Y} {S O : Set Y.obj}

/-- **Direct images along maps to a closed locus** vanish on the complement. -/
theorem IsDirectImage.isZero_of_cutOut (h : IsDirectImage f M V) (hSO : CutOut Y S O)
    (hS : ∀ {a b : Y.obj}, (a ⟶ b) → a ∈ S → b ∈ S) (hO : ∀ {a b : Y.obj}, (a ⟶ b) → a ∈ O → b ∈ O)
    (hf : ∀ x, f.obj x ∈ S) : IsZero ((Crystals.pull (restrictPointsι Y (· ∈ O) hO)).obj V) := by
  obtain ⟨T, hT, rfl, h₁, h₃⟩ := Crystals.exists_triangle_cutOut hSO hS hO V
  obtain ⟨η, hη⟩ := h
  have e : (restrictPointsLift f hf).comp (restrictPointsι Y (· ∈ S) hS) = f := rfl
  have hf₃ : IsZero ((Crystals.pull f).obj T.obj₃) := by
    have h := (Crystals.pull (restrictPointsLift (hP := hS) f hf)).map_isZero h₃
    have e' := Crystals.pull_comp (restrictPointsLift (hP := hS) f hf)
      (restrictPointsι Y (· ∈ S) hS)
    rw [e] at e'
    rw [e']
    exact h
  have h₂ : T.mor₂ = 0 := (hη _).1 (hf₃.eq_of_tgt _ _)
  obtain ⟨r, hr⟩ := Triangle.coyoneda_exact₂ T hT (𝟙 _) (by rw [h₂, comp_zero])
  refine (IsZero.iff_id_eq_zero _).2 ?_
  rw [← CategoryTheory.Functor.map_id, hr, Functor.map_comp, h₁.eq_zero_of_tgt
    ((Crystals.pull (restrictPointsι Y (· ∈ O) hO)).map r), zero_comp]

variable [∀ (R : Type u) [CommRing R] [Algebra k R],
    HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]
  {A : Type u} [CommRing A] [Algebra k A] [IsNoetherianRing A]

/-- **Direct images along maps to a closed locus** have no covectors on the complement. -/
theorem IsDirectImage.not_isCharacteristic (h : IsDirectImage f M V) (hSO : CutOut Y S O)
    (hS : ∀ {a b : Y.obj}, (a ⟶ b) → a ∈ S → b ∈ S) (hO : ∀ {a b : Y.obj}, (a ⟶ b) → a ∈ O → b ∈ O)
    (hf : ∀ x, f.obj x ∈ S) {β : A →ₐ[k] End V} {y : Y.obj} [IsDomain (Y.p.obj y)] (hy : y ∈ O)
    (hy' : IsField (Y.p.obj y)) {χ : A →ₐ[k] Y.p.obj y} {ξ : Covector y} :
    ¬ Crystals.IsCharacteristic β χ ξ :=
  Crystals.not_isCharacteristic_of_isZero hSO hO (h.isZero_of_cutOut hSO hS hO hf) hy hy'

end SatakeTheory.Transforms

end
