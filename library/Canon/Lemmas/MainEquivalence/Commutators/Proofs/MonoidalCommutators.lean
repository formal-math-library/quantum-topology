import Canon.Lemmas.MainEquivalence.Commutators.Proofs.HeckeCommutators

/-!
# Commutators with the values of a monoidal functor

A monoidal functor sends the unit to a sheaf isomorphic to the unit.  So a map of Hecke colours that
has commutators with all values of a monoidal functor commutes with the unit: this hypothesis of the
Leibniz rule for products of crystals and representations follows from the others.

## Main results

* `SatakeTheory.MainEquivalence.IsCommutator.zero_of_iso`: maps that have a commutator with a sheaf
  isomorphic to the unit commute with the unit.
* `SatakeTheory.MainEquivalence.isCommutator_zero_of_monoidal`: **maps of Hecke colours** that have
  commutators with the values of a monoidal functor commute with the unit.
-/

universe u

open CategoryTheory Limits MonoidalCategory AlgebraicGeometry SSet DerivedGeometry
  DerivedGeometry.Prestack InfinityCat InfinityCat.Operators LanglandsStatement LanglandsSpectral
  LanglandsSpectral.RankOne LanglandsTheory FactorisationOperad SatakeTheory.CoarseFunctor
open InfinityCat.SegalFibration (mapHo)
open LanglandsTheory.RanTuples (Labels wholeObj)
open SatakeTheory.CoarseFunctor.SheafReading (sheafRelabel)

noncomputable section

namespace SatakeTheory.MainEquivalence

section Readings

variable {r s n : ℕ} {k : Type u} [Field k] [CharZero k] [SSet.Quasicategory (DGAlgebra k)]
  {hm : IsCoCartesianFamily (moduleFamilyProj k)} {X : Over (Spec (CommRingCat.of k))}
  {W : Prestack k} {𝒴 : Type*} [Category* 𝒴] {P : 𝒴 ⥤ FactorisationOperad.{u + 1}} {𝒞 : ℕ → Type*}
  [∀ n, Category* (𝒞 n)] {O : ∀ n, 𝒞 n ⥤ FinPtd.{u + 1}} {R : SheafReading hm X W P O}
  {𝒳 : Type*} [Category* 𝒳] {Q : 𝒳 ⥤ FactorisationOperad.{u + 1}} {Φ : 𝒴 ⥤ 𝒳}
  {hΦ : KeepsOperations P Q Φ} {A : ColoursQCoh hm (spreadPrestack X W (Labels.{u} r))}
  {V : ColoursQCoh hm (spreadPrestack X W (Labels.{u} s))} {φ : Fin (r + 1) → Fin (n + 1)}
  {ψ : Fin (s + 1) → Fin (n + 1)} {h : AreJointlySurjective φ ψ}
  [∀ n, Preadditive (Q.Fiber (wholeObj.{u} n))]
  [∀ n, HasFiniteCoproducts (Q.Fiber (wholeObj.{u} n))]
  [∀ n, Preadditive (ColoursQCoh hm (spreadPrestack X W (Labels.{u} n)))]
  [∀ n, (colourImage R hΦ n).Additive]

/-- **Maps commute with the unit** if they have a commutator with a sheaf isomorphic to it. -/
theorem IsCommutator.zero_of_iso (hP : HasTuples P) (hQ : HasTuples Q)
    {k₁ : AreJointlySurjective id ψ} {k₂ : AreJointlySurjective ψ id}
    (s₁ : MemberJoin.KeepsMemberSums Q (joinPair.{u + 1} k₁ (Equiv.refl _)) (0 : Fin 2))
    (s₂ : MemberJoin.KeepsMemberSums Q (joinPair.{u + 1} k₂ (Equiv.refl _)) (1 : Fin 2))
    {κ : (colourImage R hΦ r).obj (𝟙_ _) ⟶ (colourImage R hΦ r).obj A} (i : V ≅ 𝟙_ _)
    {x : (sheafRelabel ψ).obj V ⟶ (sheafRelabel ψ).obj V ⊗ (sheafRelabel φ).obj A}
    (hx : IsCommutator hΦ V h κ (atUnit φ x)) : IsCommutator hΦ (𝟙_ _) h κ 0 := by
  refine IsCommutator.zero_of_unit hP hQ s₁ s₂ (x := (sheafRelabel ψ).map i.inv ≫ x ≫
    (sheafRelabel ψ).map i.hom ▷ _) (hx.of_iso hP i ?_)
  have e : (sheafRelabel ψ).map i.hom ≫ (sheafRelabel ψ).map i.inv = 𝟙 _ := by
    rw [← Functor.map_comp, i.hom_inv_id, CategoryTheory.Functor.map_id]
  simp only [atUnit, Category.assoc]
  rw [← whisker_exchange_assoc, rightUnitor_naturality_assoc, reassoc_of% e]

end Readings

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {H : Type u} [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  [ConnectedSpace (PrimeSpectrum H)] {BG : Prestack k}
  {S : representationFamily X BG ⟶ (automorphicFamily k H X : SSet.{u + 1})}
  {hG : HopfAlgebra.IsReductive k H}

attribute [local instance] quasicategory_dgAlgebra additiveColours

variable {hS : PreservesValuesAndColimits (representationFamily.proj X BG)
    (automorphicFamily.proj k H X) S}
  {hΦ : KeepsOperations (indexFunctor (representationFamily.proj X BG))
    (indexFunctor (automorphicFamily.proj k H X)) (mapHo S)}
  {A : sheafColours (spreadPrestack X BG (Labels.{u} 0))}
  {U C : StableHomotopy (isStableCategory_qcoh (spreadPrestack X BG (Labels.{u} 0)))}
  {a : (toSheafColours (spreadPrestack X BG (Labels.{u} 0))).obj U ≅ 𝟙_ _}
  {c : (toSheafColours (spreadPrestack X BG (Labels.{u} 0))).obj C ≅ A}
  {κ : (hoSatake hG hS 0).obj U ⟶ (hoSatake hG hS 0).obj C}

/-- Maps of Hecke colours that have commutators with the values of a monoidal functor **commute with
the unit.** -/
theorem isCommutator_zero_of_monoidal
    [∀ n, Preadditive ((indexFunctor (automorphicFamily.proj k H X)).Fiber (wholeObj.{u} n))]
    {𝒜 : Type*} [Category* 𝒜] [MonoidalCategory 𝒜]
    {V : 𝒜 ⥤ sheafColours (spreadPrestack X BG (Labels.{u} 0))} [V.Monoidal]
    {θ : ∀ U : 𝒜, (atLabel (⟨1⟩ : Labels.{u} 1)).obj (V.obj U) ⟶
      (atLabel (⟨1⟩ : Labels.{u} 1)).obj (V.obj U) ⊗ (atLabel (⟨0⟩ : Labels.{u} 1)).obj A}
    {h : AreJointlySurjective (fun _ : Fin 1 => (0 : Fin 2)) fun _ : Fin 1 => 1}
    (hθ : ∀ U, IsCommutator hΦ (V.obj U) h (hoSatakeHom hG hS hΦ a c κ)
      (atUnit (fun _ => 0) (θ U))) :
    IsCommutator hΦ (𝟙_ _) h (hoSatakeHom hG hS hΦ a c κ) 0 := by
  have hA := isCoCartesianFibration_automorphicFamily X hG
  have := hA.1
  have (n : ℕ) : HasFiniteCoproducts
      ((indexFunctor (automorphicFamily.proj k H X)).Fiber (wholeObj.{u} n)) :=
    have := quasicategory_of_innerFibration (automorphicFamily.proj k H X)
    hasFiniteCoproducts_fiber (isStableCategory_fibre_automorphicFamily (X := X) hG
      (nerveEquiv.symm (wholeObj.{u} n)))
  have (n : ℕ) : (colourImage (spreadReading X BG) hΦ n).Additive := additive_colourImage hG hS hΦ
  have hs := hasAdditiveJoins_automorphicFamily (X := X) hG
  exact IsCommutator.zero_of_iso (hasTuples_representationFamily X BG)
    (hasTuples_automorphicFamily hG hA) (hs (fun i => .inl ⟨i, rfl⟩) 0)
    (hs (fun i => .inr ⟨i, rfl⟩) 1) (Functor.Monoidal.εIso V).symm (hθ (𝟙_ _))

end SatakeTheory.MainEquivalence
