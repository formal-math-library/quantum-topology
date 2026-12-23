import Canon.Lemmas.SatakeTheory.Unique.Lines.Products
import Canon.Lemmas.SatakeTheory.Existence.StepTuples

/-!
# The action of base objects over one label

An object `A` over a base colour with one label acts on an object `Y` over one step, by the product
of the pair `(A, Y)`.  The action is associative and unital, and the convolution of `A · Y` and
`B · Z` is the action of the product of `A` and `B` on that of `Y` and `Z`.

## Main definitions and results

* `SatakeTheory.IsAction P A y z`: the object `z` is `A · y`.
* `SatakeTheory.isAction_comp_iff`: associativity.
* `SatakeTheory.isConvolution_iff`: interchange with convolution.
-/

universe w v u

open CategoryTheory InfinityCat LanglandsStatement FactorisationOperad
open LanglandsTheory.UnitAssociative (steps)

namespace SatakeTheory

variable {𝒳 : Type u} [Category.{v} 𝒳] (P : 𝒳 ⥤ FactorisationOperad.{w})

/-- An object over one step is the action of a base object on another one. -/
abbrev IsAction (A y z : 𝒳) : Prop := IsProduct P ![false, true] true ![A, y] z

/-- A base object is the product of two others. -/
abbrev IsBaseProduct (A B C : 𝒳) : Prop := IsProduct P ![false, false] false ![A, B] C

/-- A base object is the unit. -/
abbrev IsBaseUnit (A : 𝒳) : Prop := IsProduct P ![] false ![] A

/-- An object over one step is the convolution of two others. -/
abbrev IsConvolution (y z w : 𝒳) : Prop := IsProduct P ![true, true] true ![y, z] w

variable {P} {A B C y z w y' z' x : 𝒳}

/-- The value of a product is known up to isomorphism. -/
theorem IsProduct.of_iso {n : ℕ} {ε : Fin n → Bool} {κ : Bool} {A : Fin n → 𝒳}
    (h : IsProduct P ε κ A y) (e : y ≅ z)
    (he : P.IsHomLift (𝟙 (single (FactorisationColour.whole 0 κ))) e.hom) : IsProduct P ε κ A z :=
  ⟨h.1, h.2.congr (fun a => Iso.refl (A a)) (fun a => IsHomLift.id (h.obj_eq a)) e he⟩

variable (hP : HasTuples P)

include hP

/-- Base objects act. -/
theorem exists_isAction (hA : P.obj A = single (FactorisationColour.whole 0 false))
    (hy : P.obj y = single (FactorisationColour.whole 0 true)) : ∃ z, IsAction P A y z := by
  have h : IsKindsMap ![false, true] (fun _ : Fin 1 => true) fun _ => some 0 :=
    ⟨by decide, by decide⟩
  obtain ⟨z, hz⟩ := hP.exists_isImage (kindsMap _ h) ![A, y] (Fin.forall_fin_two.2 ⟨hA, hy⟩)
  exact ⟨z, h, hz⟩

/-- **The action takes retracts to retracts** and isomorphic objects to isomorphic ones. -/
theorem IsAction.exists_maps (h : IsAction P A y z) (h' : IsAction P A y' z') {i : y ⟶ y'}
    {r : y' ⟶ y} (hi : P.IsHomLift (𝟙 (steps 1)) i) (hr : P.IsHomLift (𝟙 (steps 1)) r) :
    ∃ (i' : z ⟶ z') (r' : z' ⟶ z), P.IsHomLift (𝟙 (steps 1)) i' ∧ P.IsHomLift (𝟙 (steps 1)) r' ∧
      (i ≫ r = 𝟙 y → i' ≫ r' = 𝟙 z) ∧ (r ≫ i = 𝟙 y' → r' ≫ i' = 𝟙 z') := by
  have hA := IsHomLift.id (p := P) (h.obj_eq 0)
  obtain ⟨i', r', hi', hr', h₁, h₂⟩ := h.2.exists_maps hP h'.2
    (i := Fin.cons (𝟙 A) (Fin.cons i finZeroElim)) (r := Fin.cons (𝟙 A) (Fin.cons r finZeroElim))
    (Fin.forall_fin_two.2 ⟨hA, hi⟩) (Fin.forall_fin_two.2 ⟨hA, hr⟩)
  exact ⟨i', r', hi', hr', fun e => h₁ (Fin.forall_fin_two.2 ⟨Category.comp_id _, e⟩),
    fun e => h₂ (Fin.forall_fin_two.2 ⟨Category.comp_id _, e⟩)⟩

/-- **The action is associative.** -/
theorem isAction_comp_iff (h₁ : IsAction P B y z) (h₂ : IsBaseProduct P A B C) :
    IsAction P A z w ↔ IsAction P C y w :=
  (isProduct_pair_iff hP (ε := ![false, false, true]) (A := ![A, B, y])
    (isProduct_one hP (h₂.obj_eq 0)) h₁ (fun _ => 0) ![1, 2] ![0, 1, 1] (by decide) (by decide)
    (by decide) (by decide) (fun _ => rfl) (Fin.forall_fin_two.2 ⟨rfl, rfl⟩) (by decide)
    (by decide) (by decide)).trans (isProduct_pair_iff hP h₂ (isProduct_one hP (h₁.obj_eq 1))
      ![0, 1] (fun _ => 2) ![0, 0, 1] (by decide) (by decide) (by decide) (by decide)
      (Fin.forall_fin_two.2 ⟨rfl, rfl⟩) (fun _ => rfl) (by decide) (by decide) (by decide)).symm

/-- **The unit acts trivially.** -/
theorem IsBaseUnit.isAction (h : IsBaseUnit P A)
    (hy : P.obj y = single (FactorisationColour.whole 0 true)) : IsAction P A y y :=
  (isProduct_pair_iff hP h (isProduct_one hP hy) ![] (fun _ => 0) ![1] (by decide) (by decide)
    (by decide) (by decide) (fun i => i.elim0) (fun _ => rfl) (by decide) (by decide)
    (by decide)).2 (isProduct_one hP hy)

/-- **Interchange** of the action and convolution. -/
theorem isConvolution_iff (h₁ : IsAction P A y y') (h₂ : IsAction P B z z')
    (h₃ : IsBaseProduct P A B C) (h₄ : IsConvolution P y z w) :
    IsConvolution P y' z' x ↔ IsAction P C w x :=
  (isProduct_pair_iff hP (ε := ![false, true, false, true]) (A := ![A, y, B, z]) h₁ h₂ ![0, 1]
    ![2, 3] ![0, 0, 1, 1] (by decide) (by decide) (by decide) (by decide)
    (Fin.forall_fin_two.2 ⟨rfl, rfl⟩) (Fin.forall_fin_two.2 ⟨rfl, rfl⟩) (by decide) (by decide)
    (by decide)).trans (isProduct_pair_iff hP h₃ h₄ ![0, 2] ![1, 3] ![0, 1, 0, 1] (by decide)
      (by decide) (by decide) (by decide) (Fin.forall_fin_two.2 ⟨rfl, rfl⟩)
      (Fin.forall_fin_two.2 ⟨rfl, rfl⟩) (by decide) (by decide) (by decide)).symm

end SatakeTheory
