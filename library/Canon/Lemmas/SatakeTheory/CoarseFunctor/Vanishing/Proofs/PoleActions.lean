import Canon.Lemmas.SatakeTheory.CoarseFunctor.Coefficient.Proofs.TensorArrow
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.ClosedActions
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Curve.PoleNilpotence
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Curve.SingleCrystals
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.NoetherianGenerators

/-!
# Actions of crystals with zeros and with poles

Let the crystals on a curve, given as the derived category of D-modules, act on a triangulated
category with noetherian homology.  If compact generators of the crystals act by functors that keep
compact objects and have right adjoints with this property, then the crystals of operators with
zeros and with poles at the ends of an affine open act alike up to nilpotent maps.

## Main results

* `SatakeTheory.CoarseFunctor.exists_toIterate_single_eq_zero`
-/

universe w u v₁ v₂ u₁ u₂ t t'

open AlgebraicGeometry CategoryTheory Limits Pretriangulated Triangulated.CompactThick
open ClassicalLanglands DerivedGeometry
open DerivedCategory (singleFunctor)

noncomputable section

namespace SatakeTheory.CoarseFunctor

/-- What holds for the maps of all short exact sequences does not depend on the choice of zero
morphisms. -/
theorem forall_shortExact_of_zeroMorphisms {A : Type*} [Category* A] (z : HasZeroMorphisms A)
    {P : ∀ {a b c : A}, (a ⟶ b) → (b ⟶ c) → Prop}
    (h : ∀ S : ShortComplex A, S.ShortExact → P S.f S.g) [z' : HasZeroMorphisms A]
    (S : ShortComplex A) (hS : S.ShortExact) : P S.f S.g := by
  obtain rfl := Subsingleton.elim z z'
  exact h S hS

/-- **Crystals with zeros and with poles act alike up to nilpotent maps** if compact generators of
the crystals and the right adjoints of their actions keep compact objects. -/
theorem exists_toIterate_single_eq_zero {k : Type u} [Field k] [CharZero k]
    {X : Over (Spec (CommRingCat.of k))} [Smooth X.hom] [SmoothOfRelativeDimension 1 X.hom]
    [X.left.IsSeparated] [AlgebraicGeometry.IsIntegral X.left] [IsNoetherian X.left]
    {C : Type u₁} [Category.{v₁} C] [Preadditive C] [HasCoproducts.{u} C] [HasZeroObject C]
    [HasShift C ℤ] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]
    (hC : Vanishing.HasNoetherianHomology.{t', t, u} C)
    (hdet : ∀ Z : C, (∀ M, factorsFiniteSums.{u} C M → ∀ f : M ⟶ Z, f = 0) → IsZero Z)
    {D : Type u₂} [Category.{v₂} D] [Preadditive D] [HasCoproducts.{u} D] [HasZeroObject D]
    [HasShift D ℤ] [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D] [IsTriangulated D]
    [LocallySmall.{u} D] {ι : Type u} {G : ι → D} (hc : ∀ i, factorsFiniteSums.{u} D (G i))
    (hgen : ∀ X : D, (∀ (i : ι) (n : ℤ) (f : (G i)⟦n⟧ ⟶ X), f = 0) → IsZero X)
    {T : D ⥤ C ⥤ C} [∀ M, (T.flip.obj M).CommShift ℤ] [∀ M, (T.flip.obj M).IsTriangulated]
    [∀ M, PreservesColimitsOfShape (Discrete (ULift.{u} ℕ)) (T.flip.obj M)]
    [∀ X, (T.obj X).CommShift ℤ] [∀ X, (T.obj X).IsTriangulated] {R : D → C ⥤ C}
    (adj : ∀ X, T.obj X ⊣ R X)
    (hT : ∀ i M, factorsFiniteSums.{u} C M → factorsFiniteSums.{u} C ((T.obj (G i)).obj M))
    (hR : ∀ i (n : ℤ) M, factorsFiniteSums.{u} C M →
      factorsFiniteSums.{u} C ((R ((G i)⟦n⟧)).obj M))
    {W₀ W₁ : X.left.Opens} (h₀ : IsAffineOpen W₀) (h₁ : IsAffineOpen W₁) (hW : W₀ ⊔ W₁ = ⊤)
    (hne : (W₀ ⊓ W₁ : X.left.Opens) ≠ ⊥) {s : Γ(X.left, W₁)} (hs : X.left.basicOpen s = W₀ ⊓ W₁)
    {t : Γ(X.left, W₀)} {m : ℕ} (hm : m ≠ 0) {v : Γ(X.left, W₁)} (hv : IsUnit v)
    (ht : restrictSections X inf_le_left t *
      restrictSections X (inf_le_right : W₀ ⊓ W₁ ≤ W₁) (s ^ m) = restrictSections X inf_le_right v)
    [HasDerivedCategory.{w} (DModule X)] (E : DerivedCategory (DModule X) ⥤ D) [E.IsEquivalence]
    {y : C} (hy : factorsFiniteSums.{u} C y) : ∃ n₀, ∀ n ≥ n₀,
      toIterate (poleMap adj (poleModules hs.ge h₀ h₁ ⋙ singleFunctor _ 0 ⋙ E) n) y n = 0 := by
  have : E.Additive := Functor.additive_of_preserves_binary_products E
  have := preservesCoproducts_single E (ULift.{u} ℕ)
  let N (a : ℤ) : D := (singleFunctor _ 0 ⋙ E).obj ((poleModules hs.ge h₀ h₁).obj a)
  have hN (a : ℤ) : factorsFiniteSums.{u} D (N a) :=
    (congrArg (factorsFiniteSums.{u} D) (Functor.comp_obj (singleFunctor _ 0) E _)).mpr
      (factorsFiniteSums_single E (isCoherentDModule_glued h₀ h₁ hW (Units.isUnit _)))
  let (X : D) : (R X).CommShift ℤ := (adj X).rightAdjointCommShift ℤ
  have (X : D) : (adj X).CommShift ℤ := (adj X).commShift_of_leftAdjoint ℤ
  have (X : D) : (R X).IsTriangulated := (adj X).isTriangulated_rightAdjoint
  have hTN (a : ℤ) (M : C) (hM : factorsFiniteSums.{u} C M) :
      factorsFiniteSums.{u} C ((T.obj (N a)).obj M) :=
    factorsFiniteSums_of_generators hc hgen hT (hN a) hM
  have (a : ℤ) : PreservesColimitsOfShape (Discrete (ULift.{u} ℕ)) (R (N a)) :=
    preservesCoproducts_of_compact (adj (N a)) (fun M : { M // factorsFiniteSums.{u} C M } => M.1)
      (fun M n => ⟨⟨_, ObjectProperty.le_shift _ n _ M.2⟩, ⟨Iso.refl _⟩⟩)
      (fun Z hZ => hdet Z fun M hM => hZ ⟨M, hM⟩) (fun M => M.2) (fun M => hTN a _ M.2) _
  obtain ⟨κ, A, _, _, H, _, _, hA, hH, hfin⟩ := hC
  exact exists_toIterate_poleModules_eq_zero h₀ h₁ adj hA hH hfin hW hne hs hm hv ht
    (forall_shortExact_of_zeroMorphisms _ (P := fun f g => ∃ δ, Triangle.mk
      ((singleFunctor (DModule X) 0 ⋙ E).map f) ((singleFunctor (DModule X) 0 ⋙ E).map g) δ ∈
        distTriang D) fun S hS => exists_distinguished_single E hS) hTN
    (fun a M hM => factorsFiniteSums_rightAdjoint_of_generators hc hgen adj hR (hN a) hM) hy

end SatakeTheory.CoarseFunctor

end
