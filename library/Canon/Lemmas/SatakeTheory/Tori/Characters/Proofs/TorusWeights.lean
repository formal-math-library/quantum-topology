import Canon.Lemmas.SatakeTheory.Tori.Characters.Proofs.MultiplicativeWeights
import Canon.Lemmas.SatakeTheory.Tori.Proofs.Coordinates
import Canon.Lemmas.SatakeTheory.Tori.Proofs.InducedClasses

/-!
# Weights of split tori

The classifying stack of a split torus is the product of those of its coordinates.  So sheaves on
its product with any prestack `D` split into weights along the projection to `D`, by the products of
powers of a generating line bundle pulled back along the coordinates.

## Main results

* `SatakeTheory.Tori.hasWeights_torus`: the weights of a split torus.

See more: Gaitsgory–Raskin, *Proof of the geometric Langlands conjecture I*, 1.5.4.
-/

universe u

open CategoryTheory Simplicial Opposite SSet MonoidalCategory
open InfinityCat (AreNaturallyEquivalentOver)
open DerivedGeometry DerivedGeometry.Prestack LanglandsTheory LanglandsSpectral

noncomputable section

namespace SatakeTheory.Tori

variable {k : Type u} [Field k] [CharZero k]

omit [CharZero k] in
/-- A map of prestacks with a homotopy inverse is a pointwise equivalence. -/
theorem isPointwiseEquivalence_of_inverse {X Y : Prestack k} {f : X ⟶ Y} {g : Y ⟶ X}
    (h₁ : AreNaturallyEquivalentOver X.proj (f ≫ g).hom.left (𝟙 X : X ⟶ X).hom.left)
    (h₂ : AreNaturallyEquivalentOver Y.proj (g ≫ f).hom.left (𝟙 Y : Y ⟶ Y).hom.left) :
    IsPointwiseEquivalence f := by
  have := animatedAlgebras.quasicategory k
  have hq : ∀ W : Prestack k, SSet.Quasicategory W.points := fun W =>
    have := W.property.innerFibration
    SSet.quasicategory_of_innerFibration W.proj
  exact isWeakEquivalence_fibre_of_isEquivalence f ⟨hq _, hq _, Hom.points g,
    (InfinityCat.CatTransfer.areNaturallyEquivalentOver_symm
      (SSet.leftFibrations.isCoCartesianFibration X.property) h₁).areNaturallyEquivalent,
    h₂.areNaturallyEquivalent⟩

/-- A prestack equivalent to the point has one weight. -/
theorem hasWeights_of_isPointwiseEquivalence_toPoint {L : Type*} [Unique L] {B : Prestack k}
    (hB : IsPointwiseEquivalence (toPoint B)) : HasWeights B fun _ : L => 1 := fun Y D q p h => by
  have : IsIso (prod.snd (point k) D) := ⟨prod.lift (toPoint D) (𝟙 D),
    prod.hom_ext (toPoint_ext _ _)
      (by rw [Category.assoc, prod.lift_snd, Category.comp_id, Category.id_comp]),
    prod.lift_snd _ _⟩
  have hp : prod.lift q p ≫ prod.map (toPoint B) (𝟙 D) ≫ prod.snd (point k) D = p := by
    rw [prod.map_snd, Category.comp_id, prod.lift_snd]
  simp only [map_one]
  refine hasWeightsAlong_of_isPointwiseEquivalence ?_
  rw [← hp]
  exact h.comp ((hB.prodMap D).comp (isPointwiseEquivalence_of_isIso _))

variable {Z : Prestack k} {ζ : classifyingPoints k (AddMonoidAlgebra k ℤ) ⟶ Z.obj}
  {L₁ : (QCoh Z : SSet.{u + 1}) _⦋0⦌} {g : (SheafClasses Z)ˣ}

/-- **The weights of a split torus** are the products of powers of a generating line bundle pulled
back along the coordinates. -/
theorem hasWeights_torus (hζ : IsClassifyingStack k (AddMonoidAlgebra k ℤ) ζ)
    (hL : IsGeneratingLineBundle Z L₁) (hg : Units.val g = sheafClass L₁) (r : ℕ) :
    ∀ {H : Type u} [CommRing H] [HopfAlgebra k H] {BG : Prestack k}
      {η : classifyingPoints k H ⟶ BG.obj} (_ : IsClassifyingStack k H η)
      (e : H ≃ₐc[k] AddMonoidAlgebra k (Fin r → ℤ)) {f : Fin r → (BG ⟶ Z)}
      (_ : ∀ i, IsInducedClassifyingMap (coordinate e i) η ζ (f i)),
      HasWeights BG fun l : Fin r → ℤ => ∏ i, pullbackClass (f i) (Units.val (g ^ l i)) := by
  induction r with
  | zero =>
    intro H _ _ BG η hη e f _
    obtain ⟨θ, hθ⟩ := exists_isClassifyingStack_point (k := k)
      (H := AddMonoidAlgebra k (Fin 0 → ℤ)) fun R => ⟨fun p p' => Units.ext
        (WithConv.ofConv_injective (AddMonoidAlgebra.algHom_ext (fun n => by
          rw [show n = 0 from Subsingleton.elim _ _, ← AddMonoidAlgebra.one_def, map_one,
            map_one]) (Subsingleton.elim _ _)))⟩
    obtain ⟨t, ht⟩ := exists_inducedMap hη hθ (e.symm : _ →ₐc[k] H)
    obtain ⟨_, h₁, h₂⟩ := exists_inverse_of_isInducedClassifyingMap hθ hη e.symm.bijective ht
    obtain rfl : t = toPoint BG := toPoint_ext _ _
    exact (hasWeights_of_isPointwiseEquivalence_toPoint
      (isPointwiseEquivalence_of_inverse h₁ h₂)).reindex (Equiv.refl _) fun _ => Fin.prod_univ_zero _
  | succ r ih =>
    intro H _ _ BG η hη e f hf
    obtain ⟨Y, θ, -, hθ, -⟩ := exists_classifyingStack_point k (AddMonoidAlgebra k (Fin r → ℤ))
      (isEquivalence_toAnimated k)
    obtain ⟨f', hf'⟩ := exists_inducedMap hη hθ (remaining e)
    choose t ht using fun i => exists_inducedMap hθ hζ
      (coordinate (BialgEquiv.refl k (AddMonoidAlgebra k (Fin r → ℤ))) i)
    obtain ⟨_, h₁, h₂⟩ := exists_inverse_lift_of_isInducedClassifyingMap hη hζ hθ
      (bijective_pointsPair_coordinate e) (hf 0) hf'
    refine (((hasWeights_zpow hζ hL hg).prod (ih hθ (BialgEquiv.refl k _)
      ht)).of_isPointwiseEquivalence (isPointwiseEquivalence_of_inverse h₁ h₂)).reindex
        (Fin.consEquiv fun _ => ℤ).symm fun l => ?_
    have h : ∀ i, pullbackClass (f i.succ) = pullbackClass (f' ≫ t i) := fun i => by
      have h := isInducedClassifyingMap_comp hf' (ht i)
      rw [← coordinate_succ] at h
      exact pullbackClass_eq_of_areNaturallyEquivalentOver
        (areNaturallyEquivalentOver_of_induced hη hζ (hf i.succ) h)
    simp only [Fin.prod_univ_succ, map_mul, map_prod, pullbackClass_pullbackClass, prod.lift_fst,
      ← Category.assoc, prod.lift_snd, h]
    rfl

end SatakeTheory.Tori

end
