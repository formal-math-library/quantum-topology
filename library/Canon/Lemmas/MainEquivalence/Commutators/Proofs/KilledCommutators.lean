import Canon.Lemmas.MainEquivalence.Commutators.Proofs.HeckeCommutators
import Canon.Lemmas.MainEquivalence.Hecke.Proofs.HeckeColourColimits
import Canon.Lemmas.MainEquivalence.Hecke.Proofs.KilledIntegrals
import Canon.Lemmas.MainEquivalence.Hecke.Proofs.LeftAdjointColours

/-!
# Commutators with a map of Hecke colours that acts as zero

Let a map `κ` of Hecke colours with one label act as zero on the vacuum object, the value of the
left adjoint of a Langlands functor at the structure sheaf.  If a map `f` of sheaves on the spread
prestack is the difference of two products, where a fixed colour acts before or after `κ`, then the
integral of `f` kills all maps from shifts of the vacuum object.

See more: Gaitsgory–Raskin, *Proof of the geometric Langlands conjecture I*, 1.6.

## Main results

* `SatakeTheory.MainEquivalence.exists_isHeckeValue`: Hecke colours act on half-twisted crystals.
* `SatakeTheory.MainEquivalence.IsProductDifference.comp_map_eq_zero`
-/

universe u

open CategoryTheory AlgebraicGeometry Simplicial Opposite Limits MonoidalCategory
  CartesianMonoidalCategory DerivedGeometry InfinityCat LanglandsStatement SSet ClassicalLanglands
  LanglandsTheory LanglandsSpectral DerivedGeometry.Prestack SatakeTheory.ModuleFibre Pretriangulated
  LanglandsStatement.HeckeActionOperad SatakeTheory.CoarseFunctor
open LanglandsTheory.RanTuples (Labels wholeObj)

noncomputable section

namespace SatakeTheory.MainEquivalence

/-- **Values of Hecke colours** on half-twisted crystals exist. -/
theorem exists_isHeckeValue {k H : Type u} [Field k] [CharZero k] [CommRing H] [HopfAlgebra k H]
    [Algebra.FiniteType k H] {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
    {L : StackLine (bunStack X (hopfGroup k H))} {χ : RatioFamily.{u, u + 1} L} {hχ : IsDetRatio χ}
    (hC : leftFibrations (nerveMap (HeckeChain.toBase χ hχ)))
    (hL : leftFibrations (nerveMap (RootedChainPoint.toBase.{u} (k := k) (H := H) (X := X))))
    (hA : IsCoCartesianFibration (globalAutomorphicFamily.proj χ hχ)) (n : ℕ) :
    ∃ a : heckeColours k H X n ⊗ (halfTwisted L : SSet.{u + 1}) ⟶
      halfTwistedProd L (pointsStack X (Labels.{u} n)), IsHeckeValue hC a := by
  obtain ⟨a, ha⟩ := exists_crystalAction hC hL hA id
    (fst (heckeColours k H X n) (halfTwisted L : SSet.{u + 1})) (snd _ _ ≫ halfTwistedFst L _)
  exact ⟨a, (congrArg (fun m => ModuleFibre.IsAction χ hχ id _ m _) (Category.assoc _ _ _)).mp ha⟩

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {H : Type u} [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  [ConnectedSpace (PrimeSpectrum H)]
  {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  {Hd : Type u} [CommRing Hd] [HopfAlgebra k Hd] [Algebra.FiniteType k Hd]
  [ConnectedSpace (PrimeSpectrum Hd)]
  {P : HopfAlgebra.BorelTorus k H Λ} {Pd : HopfAlgebra.BorelTorus k Hd (Module.Dual ℤ Λ)}
  {BG : Prestack k} {η : classifyingPoints k Hd ⟶ BG.obj}
  {L : StackLine (bunStack X (hopfGroup k H))}
  {S : representationFamily X BG ⟶ (automorphicFamily k H X : SSet.{u + 1})}
  (hG : HopfAlgebra.IsReductive k H) (hGd : HopfAlgebra.IsReductive k Hd)
  (hη : IsClassifyingStack k Hd η) (hS : IsSatakeMap P Pd η S)
  {coeff : (halfTwisted L : SSet.{u + 1}) ⟶ QCoh (point k)}
  (hcoeff : IsCompactlyCorepresented coeff)
  {c : (halfTwisted L : SSet.{u + 1}) ⟶ QCoh (localSystems X BG)}
  (hc : HasLanglandsLaws η S coeff c)
  {e : StableHomotopy (isStableCategory_qcoh (localSystems X BG)) ⥤ HoHalfTwisted L}
  (adj : e ⊣ StableHomotopy.map (isStableCategory_halfTwisted L)
    (isStableCategory_qcoh (localSystems X BG)) c)
  {χ : RatioFamily.{u, u + 1} L} {hχ : IsDetRatio χ}
  {hC : leftFibrations (nerveMap (HeckeChain.toBase χ hχ))} {m : ℕ}
  {a₀ : heckeColours k H X 0 ⊗ (halfTwisted L : SSet.{u + 1}) ⟶
    halfTwistedProd L (pointsStack X (Labels.{u} 0))} (ha₀ : IsHeckeValue hC a₀)
  {C : StableHomotopy (isStableCategory_qcoh (spreadPrestack X BG (Labels.{u} 0)))}
  {κ : (hoSatake hG hS.1 0).obj (hoObj (structureSheaf _)) ⟶ (hoSatake hG hS.1 0).obj C}
  (hκ : ((hoHeckeValue hG a₀).map κ).app
    (e.obj (hoObj (structureSheaf (localSystems X BG)))) = 0)
  (hy : Triangulated.CompactThick.factorsFiniteSums.{u} (HoHalfTwisted L)
    (e.obj (hoObj (structureSheaf (localSystems X BG)))))

include hGd hη hcoeff hc adj ha₀ hκ hy

/-- **Commutators with a map that acts as zero** kill the maps from the vacuum object to integrals
of sheaves over the points of the curve. -/
theorem IsProductDifference.comp_map_eq_zero
    {I : StableHomotopy (isStableCategory_qcoh
        (localSystemsWithTuples X BG (Labels.{u} (m + 1)))) ⥤
      StableHomotopy (isStableCategory_qcoh (localSystems X BG))}
    (adjI : I ⊣ StableHomotopy.map _ _
      (underlyingPullback (forgetTuple X BG (Labels.{u} (m + 1)))))
    {A B : StableHomotopy (isStableCategory_qcoh (spreadPrestack X BG (Labels.{u} (m + 1))))}
    {d : A ⟶ B} (hd : IsProductDifference hG hS.1 κ d) {i : ℤ}
    (f : (e.obj (hoObj (structureSheaf (localSystems X BG))))⟦i⟧ ⟶
      e.obj (I.obj ((hoRestrictToTuple X BG (m + 1)).obj A))) :
    f ≫ e.map (I.map ((hoRestrictToTuple X BG (m + 1)).map d)) = 0 := by
  obtain ⟨v, D, D', hD, hD', p, q, p', q', hd⟩ := hd
  have hL := (leftFibrations_chains (X := X) hG).1
  have hA := Hecke.isCoCartesianFibration_globalAutomorphicFamily_of_reductive hG χ hχ
  have hU := isUnitalAt_satakeFamily_of_actsAsProjection hχ hC hL hA hS.1
    (fun n v hv => exists_equiv_unitColour_of_trivial hη n v hv)
    (actsAsProjection_satakeFamily_unitColour_of_isSatakeMap hG hS hχ hC hL hA)
  obtain ⟨a, ha⟩ := exists_isHeckeValue hC hL hA (m + 1)
  obtain ⟨T, hT, ⟨adjJ⟩⟩ := exists_halfTwistedIntegral X (Labels.{u} (m + 1)) L
  obtain ⟨θ⟩ := nonempty_colour_iso hG hGd hη hS hcoeff hc adj adjI adjJ ha
  have := additive_hoHeckeValue hG ha (e.obj (hoObj (structureSheaf (localSystems X BG))))
  obtain ⟨_, _⟩ := StableHomotopy.exists_isTriangulated_map
    (hC := isStableCategory_halfTwistedProd L _) (hD := isStableCategory_halfTwisted L) hT
  let F := (hoHeckeValue hG a).flip.obj (e.obj (hoObj (structureSheaf (localSystems X BG)))) ⋙
    StableHomotopy.map (isStableCategory_halfTwistedProd L _) (isStableCategory_halfTwisted L) T
  have h₁ : e.map (I.map ((hoRestrictToTuple X BG (m + 1)).map d)) ≫ θ.hom.app B =
    θ.hom.app A ≫ F.map ((hoSatake hG hS.1 (m + 1)).map d) := θ.hom.naturality d
  have h₂ : F.map ((StableHomotopy.map _
      (isStableCategory_fibre_automorphicFamily hG _) D').map κ) = 0 :=
    (congrArg (StableHomotopy.map _ _ T).map
      (map_colourProduct_eq_zero hG ha₀ ha hκ hD')).trans (Functor.map_zero _ _ _)
  have h₃ : (f ≫ θ.hom.app A ≫ F.map p.hom) ≫ F.map ((StableHomotopy.map _
      (isStableCategory_fibre_automorphicFamily hG _) D).map κ) = 0 :=
    comp_map_colourProduct_eq_zero hG hS.1 hU ha₀ hy ha hS.2.1 hκ hD adjJ _
  rw [← cancel_mono (θ.hom.app B), Category.assoc, h₁, hd, F.map_sub, F.map_comp, F.map_comp,
    F.map_comp p'.hom, F.map_comp _ q'.hom, h₂, zero_comp, comp_zero, sub_zero, zero_comp]
  simpa only [Category.assoc, zero_comp] using h₃ =≫ F.map q.hom

end SatakeTheory.MainEquivalence
