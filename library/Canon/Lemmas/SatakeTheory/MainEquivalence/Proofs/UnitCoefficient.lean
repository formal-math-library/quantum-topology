import Canon.Lemmas.LanglandsStatement.Whittaker.GerbeStable
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Uniqueness.Proofs.CorepresentingEdge
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Uniqueness.Proofs.SectionsAdjoint
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Convolution.Proofs.LinearSheaves
import Canon.Lemmas.LanglandsStatement.LanglandsLaws

/-!
# The left adjoint of the Langlands functor at the structure sheaf

Global sections of the values of a Langlands functor are the coefficient. So the value of its left
adjoint at the structure sheaf corepresents the coefficient.

## Main results

* `SatakeTheory.MainEquivalence.nonempty_coyoneda_leftAdjoint_iso`
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry Simplicial Opposite ClassicalLanglands LanglandsStatement
  DerivedGeometry InfinityCat SSet SatakeTheory.CoarseFunctor LanglandsSpectral LanglandsTheory
open DerivedGeometry.Prestack (QCoh isStableCategory_qcoh structureSheaf)

/-- Let `T` have a left adjoint, and let the values of `R` have universal arrows to those of `T`
under `π`. Then the left adjoint at `π v` corepresents the maps from `v` to the values of `R`. -/
theorem CategoryTheory.Adjunction.nonempty_coyoneda_iso {C D Z : Type*} [Category.{u} C]
    [Category* D] [Category.{u} Z] {π : C ⥤ D} {T : Z ⥤ D} {R : Z ⥤ C} {ε : R ⋙ π ⟶ T}
    (hε : ∀ v z, Function.Bijective fun g : v ⟶ R.obj z => π.map g ≫ ε.app z) {e : D ⥤ Z}
    (adj : e ⊣ T) {o : D} {v : C} (i : π.obj v ≅ o) :
    Nonempty (coyoneda.obj (.op (e.obj o)) ≅ R ⋙ coyoneda.obj (.op v)) := by
  have h (z) (g : v ⟶ R.obj z) (g' : e.obj o ⟶ z)
      (hg : π.map g ≫ ε.app z = i.hom ≫ adj.homEquiv _ _ g') {z'} (f : z ⟶ z') :
      π.map (g ≫ R.map f) ≫ ε.app z' = i.hom ≫ adj.homEquiv _ _ (g' ≫ f) := by
    rw [Functor.map_comp, Category.assoc, ← Functor.comp_map, ε.naturality, reassoc_of% hg,
      Adjunction.homEquiv_naturality_right]
  let E (z) : (v ⟶ R.obj z) ≃ (π.obj v ⟶ T.obj z) := Equiv.ofBijective _ (hε v z)
  refine ⟨NatIso.ofComponents (fun z => (((adj.homEquiv _ z).trans i.symm.homFromEquiv).trans
    (E z).symm).toIso) fun {z z'} f => ?_⟩
  ext g
  exact (E z').injective (((E z').apply_symm_apply _).trans
    (h z _ g ((E z).apply_symm_apply (i.hom ≫ adj.homEquiv _ _ g)) f).symm)

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [Algebra.FiniteType k H] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {Hd : Type u} [CommRing Hd] [HopfAlgebra k Hd]
  [ConnectedSpace (PrimeSpectrum Hd)] {BG : Prestack k} {η : classifyingPoints k Hd ⟶ BG.obj}
  {L : StackLine (bunStack X (hopfGroup k H))}
  {S : representationFamily X BG ⟶ (automorphicFamily k H X : SSet.{u + 1})}
  {coeff : (halfTwisted L : SSet.{u + 1}) ⟶ QCoh (Prestack.point k)}
  {c : (halfTwisted L : SSet.{u + 1}) ⟶ QCoh (localSystems X BG)}

set_option maxHeartbeats 1000000 in
/-- **The value of the left adjoint at the structure sheaf corepresents the coefficient.** -/
theorem nonempty_coyoneda_leftAdjoint_iso (hGd : HopfAlgebra.IsReductive k Hd)
    (hη : IsClassifyingStack k Hd η) (hc : HasLanglandsLaws η S coeff c)
    {e : StableHomotopy (isStableCategory_qcoh (localSystems X BG)) ⥤
      StableHomotopy (isStableCategory_halfTwisted L)}
    (adj : e ⊣ StableHomotopy.map (isStableCategory_halfTwisted L)
      (isStableCategory_qcoh (localSystems X BG)) c) :
    Nonempty (coyoneda.obj (op (e.obj (unitObject (localSystems X BG)))) ≅
      StableHomotopy.map (isStableCategory_halfTwisted L)
        (isStableCategory_qcoh (Prestack.point k)) coeff ⋙
          coyoneda.obj (op (hoObj (structureSheaf (Prestack.point k))))) := by
  have := hGd.1
  have hLS := isPerfectArtinStack_localSystems (X := X) hGd hη
  have := (isStableCategory_halfTwisted L).quasicategory
  have := (isStableCategory_qcoh (localSystems X BG)).quasicategory
  have := (isStableCategory_qcoh (Prestack.point k)).quasicategory
  obtain ⟨i⟩ := nonempty_iso_of_sheafClass_eq_one
    (Prestack.sheafClass_structureSheaf (localSystems X BG))
  obtain ⟨_, _, _, _, h, hs⟩ := hc
  have h' := h
  obtain ⟨hΦ, _⟩ := h'
  try casesm* _ ∧ _, Exists _
  refine Exists.elim (exists_bijective_of_isRightAdjointOn
    (isRightAdjointOn_of_sections hLS ?_ ?_ hs))
    fun (ε : _ ⟶ StableHomotopy.map (isStableCategory_halfTwisted L)
      (isStableCategory_qcoh (localSystems X BG)) c) hε =>
        adj.nonempty_coyoneda_iso hε i.symm
  all_goals try with_reducible_and_instances assumption
  all_goals try exact hΦ.proj
  all_goals assumption

end SatakeTheory.MainEquivalence

end
