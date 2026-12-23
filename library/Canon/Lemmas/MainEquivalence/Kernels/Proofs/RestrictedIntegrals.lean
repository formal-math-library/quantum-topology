import Canon.Lemmas.MainEquivalence.Kernels.Proofs.IntegralBaseChange
import Canon.Lemmas.MainEquivalence.Kernels.Proofs.LabelFunctor
import Canon.Lemmas.MainEquivalence.Kernels.Proofs.PairedValues

/-!
# Integrals over the curve for a subgroup

Local systems of a subgroup give local systems of the group.  So a family of pairs of local systems
of a group can consist of all local systems of the subgroup on the one side and of a family `σ` on
the other.  There the integral over the curve of the values of a pair of representations of the
group is that of their restrictions to the subgroup, and labels at a point go to labels.

## Main results

* `SatakeTheory.MainEquivalence.exists_integral_iso`
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry DerivedGeometry DerivedGeometry.Prestack LanglandsStatement
  LanglandsSpectral MonoidalCategory SatakeTheory.CoarseFunctor Functor.OplaxMonoidal

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [CharZero k]

/-- The twofold pullback of a map of sheaves, with the identifications of objects. -/
theorem colourPullback_map_map_eqToHom {P S B : Prestack k} {f : P ⟶ S} {g : S ⟶ B} {m : P ⟶ B}
    (w : f ≫ g = m) {A A' : sheafColours B} (a : A ⟶ A') :
    (colourPullback f).map ((colourPullback g).map a) ≫
        eqToHom (colourPullback_obj_of_comp w A').symm =
      eqToHom (colourPullback_obj_of_comp w A).symm ≫ (colourPullback m).map a := by
  have h := (PullbackComp.sheaves k).naturality w a
  rwa [sheaves_iso, sheaves_iso] at h

variable {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom] {H H' : Type u} [CommRing H]
  [HopfAlgebra k H] [CommRing H'] [HopfAlgebra k H'] {φ : H →ₐc[k] H'} {B B' S T : Prestack k}
  {η : classifyingPoints k H ⟶ B.obj} {η' : classifyingPoints k H' ⟶ B'.obj} {G : _} {G' : _}
  (hG : IsRealisation η G) (hG' : IsRealisation η' G') {v : B' ⟶ B}
  {x : point k ⟶ schemeDeRham X} {σ : S ⟶ localSystems X B'}

/-- **The integral of the values** of two families of local systems, over a family of pairs of local
systems of a subgroup. -/
theorem exists_integral_iso (e : hG.sheaves ⋙ colourPullback v ≅ restrictRep φ ⋙ hG'.sheaves)
    {τ τ' : T ⟶ localSystems X B} {w : prod (localSystems X B') S ⟶ T}
    (h : w ≫ τ = prod.fst _ _ ≫ localSystemsMap X v)
    (h' : w ≫ τ' = prod.snd _ _ ≫ σ ≫ localSystemsMap X v) {U U' : FDComod.{u, u} k H} {C : _}
    {ζ : (colourPullback (familyValue τ)).obj (hG.sheaves.obj U) ⊗
      (colourPullback (familyValue τ')).obj (hG.sheaves.obj U') ⟶
        (colourPullback (prod.fst _ (schemeDeRham X))).obj C}
    (hζ : (colourPullback (prod.fst _ (schemeDeRham X))).IsUniversalArrowTo ζ)
    {W W' : FDComod.{u, u} k H'} (i : (restrictRep φ).obj U ≅ W) (i' : (restrictRep φ).obj U' ≅ W')
    {C' : _} {ζ' : (colourPullback (familyValue (prod.fst _ _))).obj (hG'.sheaves.obj W) ⊗
      (colourPullback (familyValue (prod.snd _ _ ≫ σ))).obj (hG'.sheaves.obj W') ⟶
        (colourPullback (prod.fst _ (schemeDeRham X))).obj C'}
    (hζ' : (colourPullback (prod.fst _ (schemeDeRham X))).IsUniversalArrowTo ζ')
    {θ : (valueLabels x hG.sheaves τ τ' ⋙ colourPullback w).obj (U, U') ⟶
      (labelFunctor φ hG' x σ ⋙ pointLabels x hG'.sheaves σ).obj (U, U')}
    (hθ : ∃ h₁ h₂, θ = δ (colourPullback w) _ _ ≫
      ((eqToHom h₁ ≫ (colourPullback (prod.fst _ _ ≫ evaluationAt x B')).map (e.hom.app U)) ⊗ₘ
        (eqToHom h₂ ≫ (colourPullback (prod.snd _ _)).map
          ((colourPullback (σ ≫ evaluationAt x B')).map (e.hom.app U'))))) :
    ∃ (j : (labelFunctor φ hG' x σ).obj (U, U') ≅ pointLabel x hG'.sheaves σ W W')
      (c : (colourPullback w).obj C ≅ C'), θ ≫ (pointLabels x hG'.sheaves σ).map j.hom ≫
        insertLabel x ζ' = (colourPullback w).map (insertValues x ζ) ≫ c.hom := by
  obtain ⟨h₁, h₂, rfl⟩ := hθ
  obtain ⟨c, h₃, h₄, hc⟩ := exists_insertValues_eq x h (h'.trans (Category.assoc _ _ _).symm) hζ hζ'
    (e.app U ≪≫ hG'.sheaves.mapIso i) (e.app U' ≪≫ hG'.sheaves.mapIso i')
  let j := Iso.prod i
    ((hG'.sheaves ⋙ colourPullback (σ ≫ evaluationAt x B')).toEssImage.mapIso i')
  have hj : (pointLabels x hG'.sheaves σ).map j.hom =
    (colourPullback (prod.fst _ _ ≫ evaluationAt x B')).map (hG'.sheaves.map i.hom) ⊗ₘ
      (colourPullback (prod.snd _ _)).map ((colourPullback (σ ≫ evaluationAt x B')).map
        (hG'.sheaves.map i'.hom)) := rfl
  refine ⟨j, c, ?_⟩
  rw [← hc, hj, insertLabel, ← id_tensorHom, Category.assoc]
  refine congrArg (δ (colourPullback w) _ _ ≫ ·) ?_
  rw [tensorHom_comp_tensorHom_assoc, tensorHom_comp_tensorHom_assoc]
  refine congrArg₂ (fun a b => (a ⊗ₘ b) ≫ _) (by simp) ?_
  have n := colourPullback_map_map_eqToHom (P := prod (localSystems X B') S) (f := prod.snd _ _)
    (g := σ ≫ evaluationAt x B') (Category.assoc _ _ _).symm (e.hom.app U' ≫ hG'.sheaves.map i'.hom)
  simp only [Functor.map_comp, Category.assoc] at n ⊢
  rw [n]
  simp

end SatakeTheory.MainEquivalence

end
