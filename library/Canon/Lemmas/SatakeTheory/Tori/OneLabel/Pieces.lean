import Canon.Lemmas.DerivedGeometry.ClassicalPrestack.DModCoproduct
import Canon.Lemmas.DerivedGeometry.IndProper.AdjointableCalculus
import Canon.Lemmas.InfinityCat.ProductHoEquivalence

/-!
# Classes of maps of D-modules on a prestack covered by disjoint pieces

When disjoint pieces cover a prestack in groupoids up to clopen decompositions, the classes of maps
of D-modules on it are the families of classes of maps of their restrictions to the pieces.

## Main results

* `SatakeTheory.Tori.isEquivalence_pi'_sheafPullback`
-/

universe u

open CategoryTheory Simplicial Opposite Limits SSet InfinityCat DerivedGeometry
open DerivedGeometry.ClassicalPrestack
open DerivedGeometry.Prestack (sheafPullback)

noncomputable section

namespace SatakeTheory.Tori

/-- An equivalence onto a product is one whatever the universe of the index. -/
theorem isEquivalence_piLift_of_uLift {I : Type} {A : SSet.{u + 1}} {Z : I → SSet.{u + 1}}
    [∀ i, Quasicategory (Z i)] (w : ∀ i, A ⟶ Z i)
    (h : IsEquivalence (Pi.lift fun i : ULift.{u + 1} I => w i.down)) :
    IsEquivalence (Pi.lift w) := by
  let Q : (∏ᶜ fun i : ULift.{u + 1} I => Z i.down) ≅ ∏ᶜ Z :=
    { hom := Pi.lift fun i => Pi.π (fun i : ULift.{u + 1} I => Z i.down) ⟨i⟩
      inv := Pi.lift fun i => Pi.π Z i.down
      hom_inv_id := Pi.hom_ext _ _ fun i => by simp
      inv_hom_id := Pi.hom_ext _ _ fun i => by simp }
  have e : (Pi.lift fun i : ULift.{u + 1} I => w i.down) ≫ Q.hom = Pi.lift w :=
    Pi.hom_ext _ _ fun i => (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (Pi.lift_π _ i)).trans
      ((Pi.lift_π _ (ULift.up i)).trans (Pi.lift_π w i).symm))
  have := Q.isIso_hom
  exact e ▸ h.comp (isEquivalence_of_isIso _)

variable {k : Type u} [CommRing k] [Algebra ℚ k] {I : Type} {P : I → ClassicalPrestack k}
  {X : ClassicalPrestack k} (F : ∀ i, (P i).toBasedCategory ⥤ᵇ X.toBasedCategory)

/-- **The homotopy category of D-modules on a prestack covered by disjoint pieces** is the product
of those on the pieces. -/
theorem isEquivalence_pi'_sheafPullback
    (hff : ∀ i (z z' : (P i).obj), IsReduced ((P i).p.obj z') → Nontrivial ((P i).p.obj z') →
      Function.Bijective ((F i).map : (z ⟶ z') → ((F i).obj z ⟶ (F i).obj z')))
    (hdisj : ∀ i j (z : (P i).obj) (z' : (P j).obj), IsReduced ((P j).p.obj z') →
      Nontrivial ((P j).p.obj z') → Nonempty ((F i).obj z ⟶ (F j).obj z') → i = j)
    (hcov : ∀ a : X.obj, IsReduced (X.p.obj a) → ∃ (n : ℕ) (e : Fin n → X.p.obj a),
      CompleteOrthogonalIdempotents e ∧ ∀ (l : Fin n) (b : X.obj) (φ : a ⟶ b),
        IsReduced (X.p.obj b) → (X.p.map φ).hom (e l) = 1 →
          ∃ i z, Nonempty ((F i).obj z ⟶ b)) :
    (Functor.pi' fun i => sheafPullback (deRhamMap (F i))).IsEquivalence := by
  have h := isEquivalence_piLift_dmodPullback (fun i : ULift.{u + 1} I => F i.down)
    (fun i => hff i.down)
    (fun i j z z' h₁ h₂ h₃ => ULift.ext _ _ (hdisj i.down j.down z z' h₁ h₂ h₃)) fun a ha => by
      obtain ⟨n, e, he, hb⟩ := hcov a ha
      exact ⟨n, e, he, fun l b φ h₁ h₂ => by
        obtain ⟨i, z, hz⟩ := hb l b φ h₁ h₂
        exact ⟨⟨i⟩, z, hz⟩⟩
  have := fun i => Prestack.quasicategory_qcoh (P i).deRham
  have := Prestack.quasicategory_qcoh X.deRham
  exact isEquivalence_pi'_of_isEquivalence_pi_lift
    (isEquivalence_piLift_of_uLift (fun i => dmodPullback (F i)) h)

end SatakeTheory.Tori

end
