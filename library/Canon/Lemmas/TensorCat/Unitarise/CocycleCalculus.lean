/-
The functional calculus of a natural 2-cocycle with positive eigenvalues.
-/
import Canon.Lemmas.TensorCat.Unitarise.EndCalculus

/-!
# Multiplicative functions of a positive 2-cocycle

A natural family `t X Y` of endomorphisms of the objects `X ⊗ Y` that are diagonalisable with
positive eigenvalues and satisfy the multiplicative cocycle identity stays one when a function
that is multiplicative on the positive real numbers is applied to it, for instance the square
root (`TensorCat.fcalc_twoCocycle`). The category need not be rigid and may have infinitely
many simple objects.
-/

universe v u

open CategoryTheory MonoidalCategory

namespace TensorCat

/-- The functional calculus of a multiplicative function, at a product of two commuting
diagonalisable elements. -/
theorem HasEigenvalues.fcalc_mul_mul {A : Type*} [Ring A] [Algebra ℂ A] {a b : A} {S T : Set ℂ}
    (h : HasEigenvalues a S) (h' : HasEigenvalues b T) (hab : Commute a b) {φ : ℂ → ℂ}
    (hφ : ∀ x ∈ S, ∀ y ∈ T, φ (x * y) = φ x * φ y) :
    fcalc φ (a * b) = fcalc φ a * fcalc φ b := by
  obtain ⟨n, E, ev, hE, hev⟩ := h
  obtain ⟨n', E', ev', hE', hev'⟩ := h'
  have hmem : ∀ x : ↥(Finset.univ.image ev), x.1 ∈ S := fun x => by
    obtain ⟨i, -, hi⟩ := Finset.mem_image.mp x.2
    exact hi ▸ hev i
  rw [(hE.spectral.mul_of_commute hE' fun x =>
    commute_aeval_of_commute hab.symm _).fcalc_eq, hE.spectral.fcalc_eq, hE'.fcalc_eq,
    Fintype.sum_prod_type, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun j _ => ?_
  rw [hφ _ (hmem x) _ (hev' j), smul_mul_smul_comm]

variable {D : Type u} [Category.{v} D] [Preadditive D] [Linear ℂ D] [MonoidalCategory D]
  [MonoidalPreadditive D] [MonoidalLinear ℂ D]

/-- A function that is multiplicative on the positive reals carries a natural 2-cocycle with
positive eigenvalues to a 2-cocycle. -/
theorem fcalc_twoCocycle (t : ∀ X Y : D, X ⊗ Y ⟶ X ⊗ Y)
    (nat : ∀ {X₁ X₂ Y₁ Y₂ : D} (f : X₁ ⟶ Y₁) (g : X₂ ⟶ Y₂),
      (f ⊗ₘ g) ≫ t Y₁ Y₂ = t X₁ X₂ ≫ (f ⊗ₘ g))
    (htE : ∀ X Y : D,
      HasEigenvalues (A := End (X ⊗ Y)) (t X Y) (((↑) : ℝ → ℂ) '' Set.Ioi 0))
    (coc : ∀ X Y Z : D,
      t X Y ▷ Z ≫ t (X ⊗ Y) Z ≫ (α_ X Y Z).hom = (α_ X Y Z).hom ≫ X ◁ t Y Z ≫ t X (Y ⊗ Z))
    {φ : ℂ → ℂ}
    (hφ : ∀ x ∈ ((↑) : ℝ → ℂ) '' Set.Ioi 0, ∀ y ∈ ((↑) : ℝ → ℂ) '' Set.Ioi 0,
      φ (x * y) = φ x * φ y)
    (X Y Z : D) :
    (show X ⊗ Y ⟶ X ⊗ Y from fcalc (A := End (X ⊗ Y)) φ (t X Y)) ▷ Z ≫
        (show (X ⊗ Y) ⊗ Z ⟶ (X ⊗ Y) ⊗ Z from fcalc (A := End ((X ⊗ Y) ⊗ Z)) φ (t (X ⊗ Y) Z)) ≫
          (α_ X Y Z).hom =
      (α_ X Y Z).hom ≫ X ◁ (show Y ⊗ Z ⟶ Y ⊗ Z from fcalc (A := End (Y ⊗ Z)) φ (t Y Z)) ≫
        (show X ⊗ (Y ⊗ Z) ⟶ X ⊗ (Y ⊗ Z) from
          fcalc (A := End (X ⊗ (Y ⊗ Z))) φ (t X (Y ⊗ Z))) := by
  let a₁ : End ((X ⊗ Y) ⊗ Z) := End.whiskerRightAlgHom (X ⊗ Y) Z (t X Y)
  let a₂ : End ((X ⊗ Y) ⊗ Z) := t (X ⊗ Y) Z
  let b₁ : End ((X ⊗ Y) ⊗ Z) :=
    End.conjAlgHom (α_ X Y Z).symm (End.whiskerLeftAlgHom X (Y ⊗ Z) (t Y Z))
  let b₂ : End ((X ⊗ Y) ⊗ Z) := End.conjAlgHom (α_ X Y Z).symm (t X (Y ⊗ Z))
  have ha₁ : HasEigenvalues a₁ (((↑) : ℝ → ℂ) '' Set.Ioi 0) := (htE X Y).map _
  have ha₂ : HasEigenvalues a₂ (((↑) : ℝ → ℂ) '' Set.Ioi 0) := htE (X ⊗ Y) Z
  have hb₁ : HasEigenvalues b₁ (((↑) : ℝ → ℂ) '' Set.Ioi 0) := ((htE Y Z).map _).map _
  have hb₂ : HasEigenvalues b₂ (((↑) : ℝ → ℂ) '' Set.Ioi 0) := (htE X (Y ⊗ Z)).map _
  have hca : Commute a₂ a₁ := by
    change t X Y ▷ Z ≫ t (X ⊗ Y) Z = t (X ⊗ Y) Z ≫ t X Y ▷ Z
    simpa only [tensorHom_id] using nat (t X Y) (𝟙 Z)
  have hcb : Commute b₂ b₁ := by
    change ((α_ X Y Z).hom ≫ X ◁ t Y Z ≫ (α_ X Y Z).inv) ≫
        ((α_ X Y Z).hom ≫ t X (Y ⊗ Z) ≫ (α_ X Y Z).inv) =
      ((α_ X Y Z).hom ≫ t X (Y ⊗ Z) ≫ (α_ X Y Z).inv) ≫
        ((α_ X Y Z).hom ≫ X ◁ t Y Z ≫ (α_ X Y Z).inv)
    have := nat (𝟙 X) (t Y Z)
    simp only [id_tensorHom] at this
    simp only [Category.assoc, Iso.inv_hom_id_assoc]
    rw [reassoc_of% this]
  have hab : a₂ * a₁ = b₂ * b₁ := by
    change t X Y ▷ Z ≫ t (X ⊗ Y) Z =
      ((α_ X Y Z).hom ≫ X ◁ t Y Z ≫ (α_ X Y Z).inv) ≫
        ((α_ X Y Z).hom ≫ t X (Y ⊗ Z) ≫ (α_ X Y Z).inv)
    simp only [Category.assoc, Iso.inv_hom_id_assoc]
    rw [← cancel_mono (α_ X Y Z).hom]
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
    exact coc X Y Z
  have h1 := ha₂.fcalc_mul_mul ha₁ hca hφ
  have h2 := hb₂.fcalc_mul_mul hb₁ hcb hφ
  rw [hab, h2] at h1
  have e1 : fcalc φ a₁ = End.whiskerRightAlgHom (X ⊗ Y) Z (fcalc φ (t X Y : End (X ⊗ Y))) :=
    (htE X Y).fcalc_map _ φ
  have e2 : fcalc φ b₁ = End.conjAlgHom (α_ X Y Z).symm
      (End.whiskerLeftAlgHom X (Y ⊗ Z) (fcalc φ (t Y Z : End (Y ⊗ Z)))) := by
    rw [← (htE Y Z).fcalc_map, ← ((htE Y Z).map _).fcalc_map]
  have e3 : fcalc φ b₂ =
      End.conjAlgHom (α_ X Y Z).symm (fcalc φ (t X (Y ⊗ Z) : End (X ⊗ (Y ⊗ Z)))) :=
    (htE X (Y ⊗ Z)).fcalc_map _ φ
  rw [e1, e2, e3] at h1
  have h3 :
      ((α_ X Y Z).hom ≫
          X ◁ (show Y ⊗ Z ⟶ Y ⊗ Z from fcalc (A := End (Y ⊗ Z)) φ (t Y Z)) ≫ (α_ X Y Z).inv) ≫
        ((α_ X Y Z).hom ≫
          (show X ⊗ (Y ⊗ Z) ⟶ X ⊗ (Y ⊗ Z) from
            fcalc (A := End (X ⊗ (Y ⊗ Z))) φ (t X (Y ⊗ Z))) ≫ (α_ X Y Z).inv) =
      (show X ⊗ Y ⟶ X ⊗ Y from fcalc (A := End (X ⊗ Y)) φ (t X Y)) ▷ Z ≫
        (show (X ⊗ Y) ⊗ Z ⟶ (X ⊗ Y) ⊗ Z from
          fcalc (A := End ((X ⊗ Y) ⊗ Z)) φ (t (X ⊗ Y) Z)) := h1
  rw [← Category.assoc, ← h3]
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id, Iso.inv_hom_id_assoc]

end TensorCat
