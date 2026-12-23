import Canon.Lemmas.MainEquivalence.Kernels.Proofs.ActedTorusStep
import Canon.Lemmas.MainEquivalence.Kernels.Proofs.CurveIntegrals
import Canon.Lemmas.MainEquivalence.LinearFunctions.Proofs.OpenTelescopes
import Canon.Lemmas.MainEquivalence.LinearFunctions.Proofs.RestrictedFunctions
import Canon.Lemmas.MainEquivalence.LinearFunctions.Proofs.SymmetricValues
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Exterior.Proofs.TwistedDetection

/-!
# Telescopes of labels for functions along affine maps

Let `L ⟶ Y` be an affine map whose functions are the symmetric algebra of functions linear in a
sheaf on `Y`.  A telescope of multiples of the functions, along a product of linear functions, is a
telescope of products of labels with powers of this sheaf.

## Main results

* `MainEquivalence.exists_telescope_ofSheafColours`: telescopes in the triangulated category.
* `MainEquivalence.exists_hasValues_colours`: the telescope of labels, with its values.
-/

universe u

open CategoryTheory MonoidalCategory Limits AlgebraicGeometry Simplicial DerivedGeometry
  DerivedGeometry.Prestack InfinityCat LanglandsStatement LanglandsSpectral
  LanglandsSpectral.RankOne Pretriangulated Triangulated.CompactThick SatakeTheory
  SatakeTheory.CoarseFunctor FrobeniusSchur SatakeTheory.MainEquivalence SatakeTheory.DerivedFoundations
  SatakeTheory.Tori BraidRep Functor.LaxMonoidal Functor.OplaxMonoidal

noncomputable section

namespace MainEquivalence

attribute [local instance] preadditiveColours hasShiftColours hasZeroObjectColours
  additiveShiftColours pretriangulatedColours hasCoproductsColours monoidalPreadditiveColours

variable {k : Type u} [Field k] [CharZero k] [SSet.Quasicategory (DGAlgebra k)]
  {hm : IsCoCartesianFamily (moduleFamilyProj k)}

/-- **Telescopes of sheaves**, in the triangulated homotopy category. -/
theorem exists_telescope_ofSheafColours {Y : Prestack k}
    [HasCoproducts.{u} (StableHomotopy (isStableCategory_qcoh Y))] {E : ℕ → ColoursQCoh hm Y}
    {s : ∀ m, E m ⟶ E (m + 1)} {A : ColoursQCoh hm Y} {a : _ ⟶ A} {b : A ⟶ _}
    (h : Triangle.mk (telescopeMap.{u} E s) a b ∈ distTriang (ColoursQCoh hm Y)) :
    ∃ b', Triangle.mk (telescopeMap.{u} (fun m => (ofSheafColours Y).obj (E m))
      fun m => (ofSheafColours Y).map (s m)) (Sigma.desc fun m => (ofSheafColours Y).map
        (Sigma.ι (fun m : ULift.{u} ℕ => E m.down) m ≫ a)) b' ∈
          distTriang (StableHomotopy (isStableCategory_qcoh Y)) := by
  let L : StableHomotopy (isStableCategory_qcoh Y) ⥤ ColoursQCoh hm Y := RankOne.hoToColours hm Y
  have : L.IsEquivalence := InfinityCat.Operators.isEquivalence_underlyingToColours _
  let : L.CommShift ℤ := (chosenColours hm Y).commShift
  have : L.IsTriangulated := (chosenColours hm Y).isTriangulated
  let i : L ⊣ L.inv := L.asEquivalence.toAdjunction
  let := i.rightAdjointCommShift ℤ
  have := i.commShift_of_leftAdjoint ℤ
  have : L.inv.IsTriangulated := i.isTriangulated_rightAdjoint
  obtain ⟨b', h'⟩ := exists_telescope_functor h L.inv (Iso.refl _)
  simp only [Iso.refl_hom, Category.comp_id] at h'
  exact ⟨b', h'⟩

variable (hm) in
/-- The functor to the triangulated homotopy category is an additive equivalence. -/
theorem isEquivalence_and_additive_ofSheafColours (Y : Prestack k) :
    (ofSheafColours Y).IsEquivalence ∧
      Functor.Additive (C := ColoursQCoh hm Y) (ofSheafColours Y) := by
  let L : StableHomotopy (isStableCategory_qcoh Y) ⥤ ColoursQCoh hm Y := RankOne.hoToColours hm Y
  have : L.IsEquivalence := InfinityCat.Operators.isEquivalence_underlyingToColours _
  let : L.CommShift ℤ := (chosenColours hm Y).commShift
  have : L.IsTriangulated := (chosenColours hm Y).isTriangulated
  have h : L.inv.IsEquivalence := inferInstance
  have i : L ⊣ L.inv := L.asEquivalence.toAdjunction
  exact ⟨h, i.right_adjoint_additive⟩

/-- **Telescopes of multiples of a symmetric algebra of functions**, as telescopes of labels. -/
theorem exists_hasValues_colours {L Y V : Prestack k} {g : L ⟶ Y}
    (hg : IsAffineMorphism (Hom.points g)) {p : V ⟶ L} {q : V ⟶ Y} (hq : p ≫ g = q)
    {𝒟 : Type*} [Category* 𝒟] [MonoidalCategory 𝒟] {Ψ : 𝒟 ⥤ ColoursQCoh hm Y} [Ψ.Monoidal]
    {J l : 𝒟} {C e A : ColoursQCoh hm Y} {ι : Ψ.obj J ⟶ C}
    {γ : (pullbackColourMap hm g).obj C ⟶ 𝟙_ _} {ε₁ : (pullbackColourMap hm g).obj e ⟶ 𝟙_ _}
    (hs : IsSymmetricAlgebra (pullbackColourMap hm g) γ ε₁)
    (hε : ∀ N, Function.Bijective fun φ : N ⟶ e => (pullbackColourMap hm g).map φ ≫ ε₁) {n : ℕ}
    (v : 𝟙_ 𝒟 ⟶ l ⊗ tensorPow J n) {κ : 𝟙_ _ ⟶ (Ψ ⋙ pullbackColourMap hm g).obj l}
    (hκ : vectorSection (Ψ ⋙ pullbackColourMap hm g) v (functionPower (Ψ ⋙ pullbackColourMap hm g)
      ((pullbackColourMap hm g).map ι ≫ γ) n) = κ)
    {σ : ∀ m, Ψ.obj (tensorPow l m) ⊗ e ⟶ Ψ.obj (tensorPow l (m + 1)) ⊗ e}
    (hσ : ∀ m, (pullbackColourMap hm g).map (σ m) ≫ vectorMul (pullbackColourMap hm g) (𝟙 _) ε₁ =
      vectorMul (pullbackColourMap hm g) (𝟙 _) ε₁ ≫
        sectionMul (Ψ ⋙ pullbackColourMap hm g) κ (tensorPowShift l m).hom) {a : _ ⟶ A} {b : A ⟶ _}
    (hT : Triangle.mk (telescopeMap.{u} (fun m => Ψ.obj (tensorPow l m) ⊗ e) σ) a b ∈
      distTriang (ColoursQCoh hm Y))
    {β : (pullbackColourMap hm q).obj A ⟶ 𝟙_ _} {φ : (Ψ ⋙ pullbackColourMap hm q).obj l ⟶ 𝟙_ _}
    (h : ∀ m, ∃ c : _ ⟶ 𝟙_ _, (pullbackColourMap hm q).map
      (Sigma.ι (fun m : ULift.{u} ℕ => Ψ.obj (tensorPow l m.down) ⊗ e) ⟨m⟩ ≫ a) ≫ β =
        eqToHom (colourPullback_obj_of_comp hq _) ≫ (pullbackColourMap hm p).map
          (vectorMul (pullbackColourMap hm g) (𝟙 _) ε₁) ≫ c ∧
        eqToHom (colourPullback_obj_of_comp hq _) ≫ c =
          functionPower (Ψ ⋙ pullbackColourMap hm q) φ m)
    [HasCoproducts.{u} (StableHomotopy (isStableCategory_qcoh Y))] :
    ∃ T : LabelTelescope.{u} ι (ofSheafColours Y) ((ofSheafColours Y).obj A),
      T.HasValues (pullbackColourMap hm q) β φ (restrictFunctionsOver hq γ) := by
  obtain ⟨τ, _, hτ⟩ := exists_pullbackColourMap_of_comp (hm := hm) hq
  obtain ⟨b', hT'⟩ := exists_telescope_ofSheafColours hT
  have hτ' (M : ColoursQCoh hm Y) : τ.inv.app M = eqToHom (colourPullback_obj_of_comp hq M) :=
    LanglandsSpectral.inv_app_eq_eqToHom (hτ M).choose_spec
  have := isIdempotentComplete_colours hm Y
  have (M : ColoursQCoh hm Y) : PreservesColimitsOfShape (Discrete ℕ) (tensorLeft M) :=
    have := preservesCoproducts_tensorLeft (hq := hm) M (ULift.{u} ℕ)
    preservesColimitsOfShape_of_equiv (Discrete.equivalence Equiv.ulift.{u}) _
  have : HasColimitsOfShape (Discrete ℕ) (ColoursQCoh hm Y) :=
    hasColimitsOfShape_of_equivalence (Discrete.equivalence Equiv.ulift.{u})
  let Q : ColoursQCoh hm Y ⥤ StableHomotopy (isStableCategory_qcoh Y) := ofSheafColours Y
  have hQ := isEquivalence_and_additive_ofSheafColours hm Y
  have : Q.IsEquivalence := hQ.1
  have : Q.Additive := hQ.2
  have hn (n : ℕ) (hn : n ≠ 0) (X : ColoursQCoh hm Y) : IsIso (n • 𝟙 X) :=
    @isIso_nsmul_id_sheafColours k _ _ Y (preadditiveColours hm Y) n hn X
  exact exists_hasValues_of_isSymmetricAlgebra (Q := Q) (ι := ι) (Ψ := Ψ) (l := l) τ hn hs
    (fun K N => (bijective_vectorMul hg hε K N).1) v hκ (σ := σ) hσ (A := A)
    (t := fun m => Sigma.ι (fun m : ULift.{u} ℕ => Ψ.obj (tensorPow l m.down) ⊗ e) ⟨m⟩ ≫ a)
    (b := b') hT' (β := β) (φ := φ) (fun m => by
      obtain ⟨c, h₁, h₂⟩ := h m
      exact ⟨c, (hτ' (Ψ.obj (tensorPow l m) ⊗ e)).symm ▸ h₁,
        (hτ' (Ψ.obj (tensorPow l m))).symm ▸ h₂⟩)
    (γ := restrictFunctionsOver hq γ) (congrArg (· ≫ _) (hτ' C))

end MainEquivalence

end
