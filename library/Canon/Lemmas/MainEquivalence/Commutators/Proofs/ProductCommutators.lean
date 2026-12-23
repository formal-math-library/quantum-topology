import Canon.Lemmas.MainEquivalence.Commutators.Proofs.CrystalActions
import Canon.Lemmas.MainEquivalence.Commutators.Proofs.PullbackCommutators
import Canon.Lemmas.MainEquivalence.Commutators.Proofs.SpreadProducts

/-!
# Commutators with products of crystals and representations

A map of the colours of the unit and of another sheaf at a new point has commutators with the values
of representations.  The Leibniz rule gives the commutators with all products on the spread
prestack.

## Main results

* `SatakeTheory.MainEquivalence.ColourProduct.isCommutator`
-/

universe u

open CategoryTheory Limits MonoidalCategory AlgebraicGeometry DerivedGeometry
  DerivedGeometry.Prestack LanglandsStatement InfinityCat LanglandsSpectral
  LanglandsSpectral.RankOne SatakeTheory.CoarseFunctor
open CategoryTheory.Functor.OplaxMonoidal
open LanglandsTheory.RanTuples (Labels wholeObj)
open SatakeTheory.CoarseFunctor.SheafReading (sheafRelabel)

noncomputable section

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))} {W : Prestack k}
  {𝒳 : Type*} [Category* 𝒳] {Q : 𝒳 ⥤ FactorisationOperad.{u + 1}}
  {Φ : ((SSet.truncation 2).obj (representationFamily X W)).HomotopyCategory ⥤ 𝒳}
  {hΦ : KeepsOperations (indexFunctor (representationFamily.proj X W)) Q Φ}
  [∀ n, Preadditive (Q.Fiber (wholeObj.{u} n))]
  [∀ n, HasFiniteCoproducts (Q.Fiber (wholeObj.{u} n))]

attribute [local instance] quasicategory_dgAlgebra additiveColours

variable (X W) in
/-- The reading of representations. -/
abbrev spreadReading := representationReading X W (isCoCartesianFamily_moduleFamilyProj k)

variable [∀ n, (colourImage (spreadReading X W) hΦ n).Additive] {𝒜 : Type*} [Category* 𝒜]
  {V : 𝒜 ⥤ sheafColours (spreadPrestack X W (Labels.{u} 0))}
  {C : sheafColours (spreadPrestack X W (Labels.{u} 0))}
  {θ : ∀ U : 𝒜, (atLabel (⟨1⟩ : Labels.{u} 1)).obj (V.obj U) ⟶
    (atLabel (⟨1⟩ : Labels.{u} 1)).obj (V.obj U) ⊗ (atLabel (⟨0⟩ : Labels.{u} 1)).obj C}
  {κ : (colourImage (spreadReading X W) hΦ 0).obj (𝟙_ _) ⟶
    (colourImage (spreadReading X W) hΦ 0).obj C}

/-- **The Leibniz rule** gives the commutators with all products of crystals and representations. -/
theorem ColourProduct.isCommutator (hP : HasTuples (indexFunctor (representationFamily.proj X W)))
    (hQ : HasTuples Q) (hs : HasAdditiveJoins Q)
    {h : AreJointlySurjective (fun _ : Fin 1 => (0 : Fin 2)) fun _ : Fin 1 => 1}
    (h₁ : IsCommutator hΦ (𝟙_ _) h κ 0)
    (hθ : ∀ U, IsCommutator hΦ (V.obj U) h κ (atUnit (fun _ => 0) (θ U))) {m : ℕ}
    (M : ColourProduct 𝒜 X (Labels.{u} m)) :
    IsCommutator hΦ (M.spreadColour V) (areJointlySurjective_succ m) κ
      (atUnit (fun _ => 0) (M.commutator θ)) := by
  have : ∀ n, MonoidalPreadditive (ColoursQCoh (isCoCartesianFamily_moduleFamilyProj k)
    (spreadPrestack X W (Labels.{u} n))) := fun _ => monoidalPreadditive_colours _
  have : ∀ {m n : ℕ} (χ : Fin (m + 1) → Fin (n + 1)),
      (sheafRelabel (hm := isCoCartesianFamily_moduleFamilyProj k) (X := X) (W := W) χ).Additive :=
    fun _ => additive_colourPullback _
  have h₂ : IsCommutator hΦ (𝟙_ _) (areJointlySurjective_succ m) κ 0 :=
    isCommutator_unit hP hQ hs (h₁.congr_labels
      (funext fun i => congrArg Fin.succ (Subsingleton.elim 0 i))) m
  induction M with
  | crystal P =>
    obtain ⟨D⟩ := nonempty_baseAction_crystal (W := W) (isCoCartesianFamily_moduleFamilyProj k) P
    exact (h₂.of_baseAction hP hQ D).congr_map (congrArg _
      ((congrArg (_ ◁ η _ ≫ ·) (comp_zero (f := (ρ_ _).hom))).trans comp_zero))
  | value i U =>
    exact (hθ U).withCoefficients hP hQ hs h₂ (fun _ => i.down) ![0, i.down.succ] (fun _ => rfl)
      (fun _ => rfl) _ _
  | tensor M N hM hN =>
    exact IsCommutator.leibniz hP hQ (k₁ := fun i => .inl ⟨i, rfl⟩)
      (k₂ := fun i => .inr ⟨i, rfl⟩) (hs _ 0) (hs _ 1) hM hN

end SatakeTheory.MainEquivalence
