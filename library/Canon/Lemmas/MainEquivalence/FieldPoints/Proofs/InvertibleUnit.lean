import Canon.Lemmas.LanglandsTheory.DetRatio.Exists
import Canon.Lemmas.MainEquivalence.Action.Proofs.ExteriorFunctors
import Canon.Lemmas.MainEquivalence.Action.Proofs.LabelledLanglands
import Canon.Lemmas.MainEquivalence.FieldPoints.Proofs.KeptColours
import Canon.Lemmas.MainEquivalence.FieldPoints.Proofs.KeptImages
import Canon.Lemmas.MainEquivalence.FieldPoints.Proofs.LocalSystemPoints
import Canon.Lemmas.MainEquivalence.FieldPoints.Proofs.UnitBijective
import Canon.Lemmas.MainEquivalence.Kunneth.Proofs.BijectiveExteriors
import Canon.Lemmas.MainEquivalence.Kunneth.Proofs.ExteriorUnits
import Canon.Lemmas.MainEquivalence.Reducible.Proofs.ColourGenerators
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Colours.Proofs.ReductiveWeights

/-!
# Local systems over fields suffice for full faithfulness

Let `c` be a Langlands functor with a left adjoint `e`.  If `e` is bijective on the maps from the
structure sheaf of the stack of local systems to the direct images from local systems over fields,
then `e` is fully faithful.

By generation `e` is bijective on all maps from the structure sheaf, and on those from its exterior
products with crystals on the tuples of points of the curve.  The composite of `e` and `c`, with
tuples of points, commutes with the action of dualisable colours.  So the maps from a colour to the
values of the composite are those to the sheaves, naturally.  At a local system over a field they
form a vector space of finite dimension, so `e` is bijective on them.  Colours generate.

See more: Gaitsgory–Raskin, *Proof of the geometric Langlands conjecture I*, 1.6.

## Main results

* `SatakeTheory.MainEquivalence.keepsMapsFrom_of_isColour`: the maps from colours.
* `SatakeTheory.MainEquivalence.isIso_unit_of_localSystemPoints`: the theorem.
-/

universe u

open CategoryTheory AlgebraicGeometry Simplicial Opposite MonoidalCategory CartesianMonoidalCategory
  DerivedGeometry DerivedGeometry.Prestack InfinityCat LanglandsStatement SSet ClassicalLanglands
  LanglandsTheory LanglandsSpectral SatakeTheory.CoarseFunctor SatakeTheory.ModuleFibre MainEquivalence
open LanglandsTheory.RanTuples (Labels)
open CategoryTheory.Triangulated (factorsFiniteSums_obj)
open CategoryTheory.Triangulated.CompactThick (factorsFiniteSums)

noncomputable section

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {L : StackLine (bunStack X (hopfGroup k H))} {Hd : Type u} [CommRing Hd] [HopfAlgebra k Hd]
  [ConnectedSpace (PrimeSpectrum Hd)] {Λ : Type u} [AddCommGroup Λ]
  [Module.Free ℤ Λ] [Module.Finite ℤ Λ] {P : HopfAlgebra.BorelTorus k H Λ}
  {Pd : HopfAlgebra.BorelTorus k Hd (Module.Dual ℤ Λ)} {BG : Prestack k}
  {η : classifyingPoints k Hd ⟶ BG.obj}
  {S : representationFamily X BG ⟶ (automorphicFamily k H X : SSet.{u + 1})}
  {coeff : (halfTwisted L : SSet.{u + 1}) ⟶ QCoh (point k)}
  {c : (halfTwisted L : SSet.{u + 1}) ⟶ QCoh (localSystems X BG)}
  (hG : HopfAlgebra.IsReductive k H) (hGd : HopfAlgebra.IsReductive k Hd)
  (hη : IsClassifyingStack k Hd η) (hL : IsDetLine L) (hS : IsSatakeMap P Pd η S)
  (hc : SSet.PreservesSmallColimits.{u} c) (hc' : HasLanglandsLaws η S coeff c)
  {e : StableHomotopy (isStableCategory_qcoh (localSystems X BG)) ⥤
    StableHomotopy (isStableCategory_halfTwisted L)}
  (adj : e ⊣ StableHomotopy.map (isStableCategory_halfTwisted L)
    (isStableCategory_qcoh (localSystems X BG)) c)

include hG hGd hη hL hS hc hc' adj

/-- **Colours keep maps**: if the left adjoint of a Langlands functor is bijective on the maps from
the structure sheaf, the maps from a colour to the values of the composite are those to the
sheaves, naturally. -/
theorem keepsMapsFrom_of_isColour
    (hO : e.homBijective (hoObj (structureSheaf (localSystems X BG)))) {m : ℕ}
    {v : Labels.{u} m → SheafClasses BG} (hv : ∀ i, v i ∈ dualisableClasses BG)
    {N : StableHomotopy (isStableCategory_qcoh (tuplesDeRham X (Labels.{u} m)))}
    {E : StableHomotopy (isStableCategory_qcoh (localSystems X BG))}
    (hE : IsColour (Tori.universalMap X BG) v N E) :
    (e ⋙ StableHomotopy.map _ _ c).keepsMapsFrom E := by
  have : Algebra.Smooth k Hd := hGd.1
  have := quasicategory_dgAlgebra k
  have hm := isCoCartesianFamily_moduleFamilyProj k
  have hLS : IsPerfectArtinStack (localSystems X BG) := isPerfectArtinStack_localSystems hGd hη
  obtain ⟨hR, hC⟩ := leftFibrations_chains (X := X) hG
  obtain ⟨χ, hχ⟩ := exists_isDetRatio.{u, u + 1} hG hL
  have hA := Hecke.isCoCartesianFibration_globalAutomorphicFamily_of_reductive hG χ hχ
  have hU := isUnitalAt_satakeFamily_of_actsAsProjection hχ (hC L χ hχ) hR hA hS.1
    (fun n v hv => exists_equiv_unitColour_of_trivial hη n v hv)
    (actsAsProjection_satakeFamily_unitColour_of_isSatakeMap hG hS hχ (hC L χ hχ) hR hA)
  obtain ⟨c₁, hc₁⟩ := exists_labelledFunctor hG hS hLS hc' (hχ := hχ) (hC L χ hχ) m
  obtain ⟨T, hT⟩ := Operators.exists_tensorProduct
    (qcohMonoidal hm (rootedTuples L (m + 1)).deRham)
  obtain ⟨T', hT'⟩ := Operators.exists_tensorProduct
    (qcohMonoidal hm (localSystemsWithTuples X BG (Labels.{u} m)))
  obtain ⟨b, hb, -⟩ := exists_exteriorPairs (L := L) (ι := Labels.{u} m) hT
  have h := hc₁.areNaturallyEquivalent_exterior hS.2.1 hU hR hA hT hb hT'
  obtain ⟨e₁, adj₁, ⟨κ⟩⟩ := exists_leftAdjoint_tuples hG hL hLS hT hb hT' hc
    hc₁.preservesSmallColimits h adj
  -- exterior products of the structure sheaf
  obtain ⟨i₀⟩ := nonempty_exteriorSheaves_obj_structureSheaf_iso hT' N
  have h₁ := homBijective_tuples hG hL hLS hT hb hT' hc hc₁.preservesSmallColimits adj adj₁ κ
    (factorsFiniteSums_structureSheaf hLS) hO N
  have h₂ := hc₁.keepsMapsFrom_valuesClass hG
    (fun e _ hO N => isAction_of_sheafClass_eq_one (hC L χ hχ) hR hG hS hA e N hO) adj₁ hv
      ((e₁ ⋙ StableHomotopy.map _ (isStableCategory_qcoh _) c₁).keepsMapsFrom.prop_of_iso i₀
        (Functor.keepsMapsFrom_of_bijective adj₁ h₁))
  -- pullbacks of sheaves
  obtain ⟨i₁⟩ := nonempty_exteriorSheaves_structureSheaf_iso hT'
  obtain ⟨i₂⟩ := nonempty_tuples_comp_iso h κ
    (hoObj (structureSheaf (tuplesDeRham X (Labels.{u} m))))
  obtain ⟨θ, hθ⟩ := hE
  exact Functor.keepsMapsFrom_of_isUniversalArrowTo (Functor.isoWhiskerRight i₁.symm _ ≪≫ i₂ ≪≫
    Functor.isoWhiskerLeft _ i₁) hθ h₂

/-- **Bundles with connection over fields suffice**: if the left adjoint of a Langlands functor is
bijective on the maps from the structure sheaf to their direct images, it is fully faithful. -/
theorem isIso_unit_of_localSystemPoints [Algebra.FiniteType k Hd]
    {f : Over.mk (nerveMap (localSystemAlgebras X Hd) ≫ animatedAlgebras.ofAlgebraFunctor k) ⟶
      (localSystems X BG).obj} (hf : IsLocalSystemDictionary η f)
    (h : ∀ A : LocalSystemPoint X ((Spec (.of Hd)).asOver (Spec (.of k))),
      IsField A.toBunPoint.algebra → pointImages (localSystems X BG) (localSystemPoint f A).pt ≤
        e.homBijectiveFrom (hoObj (structureSheaf (localSystems X BG)))) : IsIso adj.unit := by
  have : Algebra.Smooth k Hd := hGd.1
  have hLS : IsPerfectArtinStack (localSystems X BG) := isPerfectArtinStack_localSystems hGd hη
  have := FurtherTheory.StableHomotopy.hasCoproducts.{u, u + 1}
    (hC := isStableCategory_halfTwisted L) (isCocomplete_halfTwisted L)
  have := FurtherTheory.StableHomotopy.hasCoproducts.{u, u + 1}
    (hC := isStableCategory_qcoh (localSystems X BG)) (isCocomplete_qcoh _)
  obtain ⟨_, _⟩ := StableHomotopy.exists_isTriangulated_map.{u}
    (hC := isStableCategory_halfTwisted L) (hD := isStableCategory_qcoh (localSystems X BG)) hc
  have := FurtherTheory.StableHomotopy.preservesCoproducts.{u, u + 1}
    (hC := isStableCategory_halfTwisted L) (hD := isStableCategory_qcoh (localSystems X BG))
    (isCocomplete_halfTwisted L) hc
  let := adj.leftAdjointCommShift ℤ
  have := adj.commShift_of_rightAdjoint ℤ
  have := adj.isTriangulated_leftAdjoint
  have (J : Type u) : Limits.PreservesColimitsOfShape (Discrete J) e :=
    adj.leftAdjoint_preservesColimits.1
  -- points over fields suffice for each compact sheaf
  have key {O : StableHomotopy (isStableCategory_qcoh (localSystems X BG))}
      (hO : factorsFiniteSums.{u} _ O)
      (h : ∀ A : LocalSystemPoint X ((Spec (.of Hd)).asOver (Spec (.of k))),
        IsField A.toBunPoint.algebra →
          pointImages (localSystems X BG) (localSystemPoint f A).pt ≤ e.homBijectiveFrom O) :
      e.homBijective O := fun N =>
    e.map_bijective_of_iso (Iso.refl _) ((shiftFunctorZero _ ℤ).app N)
      (homBijectiveFrom_of_localSystemPoints e hGd hη hf hO (factorsFiniteSums_obj adj hO) h N 0)
  have hO := key (factorsFiniteSums_structureSheaf hLS) h
  -- colours
  obtain ⟨I, x, l₀, h₀, hx, hw⟩ := exists_hasWeights_of_isReductive hGd hη
  have hd (l : I) : toSkeleton (x l) ∈ dualisableClasses BG :=
    have ⟨_, A, hA, _⟩ := hx l
    ⟨x l, A, hA, rfl⟩
  obtain ⟨J, E, hE, hdet, hcol⟩ := exists_colourGenerators X hη hGd hLS hw h₀ hd
  obtain ⟨s, hs⟩ := exists_isResolvedLift (D := nerveMap (localSystemAlgebras X Hd)) (Over.w f)
  have hb (i : J) : e.homBijective (E i) := key (hE i) fun A hA => by
    obtain ⟨m, l, N, hN⟩ := hcol i
    have := Triangulated.isLocalizing_homBijectiveFrom e (hE i) (factorsFiniteSums_obj adj (hE i))
    exact hs.pointImages_le_of_keepsMapsFrom hLS adj (hE i)
      (keepsMapsFrom_of_isColour hG hGd hη hL hS hc hc' adj hO (fun _ => hd _) hN)
      (j := ⟨A, trivial⟩) hA
  refine (NatTrans.isIso_iff_isIso_app _).2 fun N => ?_
  refine Triangulated.isIso_of_bijective_of_detects (fun i : J × ℤ => (E i.1)⟦i.2⟧)
    (fun i n => ⟨(i.1, i.2 + n), ⟨(shiftFunctorAdd _ i.2 n).app _⟩⟩)
    (fun Z hZ => hdet Z fun i => ⟨fun a b => ?_⟩) _ fun i => ?_
  · let j := (shiftFunctorZero (StableHomotopy (isStableCategory_qcoh (localSystems X BG))) ℤ).app
      (E i)
    exact (cancel_epi j.hom).1 ((hZ (i, 0) (j.hom ≫ a)).trans (hZ (i, 0) (j.hom ≫ b)).symm)
  · have h' : (fun g : (E i.1)⟦i.2⟧ ⟶ N => g ≫ adj.unit.app N) = adj.homEquiv _ _ ∘ e.map :=
      funext fun g => (adj.unit.naturality g).trans (adj.homEquiv_unit ..).symm
    exact h' ▸ (adj.homEquiv _ _).bijective.comp (e.homBijective_shift (hb i.1) i.2 N)

end SatakeTheory.MainEquivalence
