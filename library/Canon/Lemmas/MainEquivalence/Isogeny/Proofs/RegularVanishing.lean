import Canon.Lemmas.LanglandsTheory.RepresentationExistence.Proofs.Exists
import Canon.Lemmas.MainEquivalence.Isogeny.Proofs.SeparateRepresentations
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Strata.Proofs.StrataExtensions
import Canon.Lemmas.SatakeTheory.Existence.Assembly.Proofs.RegularValues
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Proofs.WindowValues
import Canon.Lemmas.SatakeTheory.Existence.Strata.Proofs.ColourCrystals

/-!
# Values of the regular representation vanish where those of representations do

The regular representation of a connected reductive group is a sum of finite-dimensional ones.  So a
functor on representations over one label that preserves colimits takes it to a sum of their values:
its crystal vanishes over a set of chains once the crystals of finite-dimensional representations
do.

## Main results

* `MainEquivalence.exists_isColimit_cofan_of_isEquivalence`: coproducts seen through an equivalence.
* `MainEquivalence.mem_zeroCrystals_of_isColimit_cofan`: coproducts of crystals without values.
* `MainEquivalence.colourCrystal_mem_of_stepObjects`: the regular representation.
-/

universe u

open CategoryTheory Limits Simplicial Opposite MonoidalCategory SSet InfinityCat DerivedGeometry
  DerivedGeometry.Prestack DerivedGeometry.TrivialTorsors AlgebraicGeometry HopfAlgebra
  ClassicalLanglands LanglandsStatement LanglandsSpectral SatakeTheory SatakeTheory.LocalHecke
  InfinityCat.mappingFibration
open LanglandsTheory.Kashiwara (zeroCrystals)
open LanglandsTheory.UnitAssociative (steps)
open InfinityCat.SegalFibration (mapHo)
open SSet.Truncated (HomotopyCategory)

noncomputable section

namespace MainEquivalence

/-- **Coproducts seen through an equivalence** `R`: if objects `g j` and `v` have the values under
`R` of the members and the point of a coproduct under `T`, then `v` is a coproduct of the `g j`, and
functors that preserve coproducts keep it. -/
theorem exists_isColimit_cofan_of_isEquivalence {𝒬 𝒮 ℛ 𝒞 J : Type*} [Category* 𝒬] [Category* 𝒮]
    [Category* ℛ] [Category* 𝒞] {T : 𝒬 ⥤ 𝒮} {R : ℛ ⥤ 𝒮} [R.IsEquivalence] (D : ℛ ⥤ 𝒞)
    [PreservesColimitsOfShape (Discrete J) T] [PreservesColimitsOfShape (Discrete J) D]
    {F : J → 𝒬} {c : Cofan F} (L : IsColimit c) {g : J → ℛ} {v : ℛ}
    (e : ∀ j, Nonempty (R.obj (g j) ≅ T.obj (F j))) (e' : Nonempty (R.obj v ≅ T.obj c.pt)) :
    ∃ c' : Cofan fun j => D.obj (g j), Nonempty (IsColimit c') ∧ c'.pt = D.obj v := by
  let G := T ⋙ R.inv ⋙ D
  let i {a : ℛ} {b : 𝒬} (e : Nonempty (R.obj a ≅ T.obj b)) : D.obj a ≅ G.obj b :=
    D.mapIso (R.asEquivalence.unitIso.app a ≪≫ R.inv.mapIso e.some)
  let ε : Discrete.functor (fun j => D.obj (g j)) ≅ Discrete.functor F ⋙ G :=
    Discrete.natIso fun j => i (e j.as)
  exact ⟨_, ⟨((IsColimit.precomposeHomEquiv ε _).symm
    (isColimitOfPreserves G L)).extendIso (i e').inv⟩, rfl⟩

variable {k : Type u} [Field k] [CharZero k]

/-- **A coproduct of crystals without values** over a set of points has none. -/
theorem mem_zeroCrystals_of_isColimit_cofan {P : ClassicalPrestack k} {A : Set P.obj} {J : Type u}
    {B : J → HoCrystals P} {c : Cofan B} (hc : IsColimit c)
    (h : ∀ j, (B j).as.as ∈ zeroCrystals P A) : c.pt.as.as ∈ zeroCrystals P A :=
  OneLabel.mem_zeroCrystals_iff.2 fun _ hy _ => CoarseFunctor.homologyVanishes_of_isColimit_cofan
    (T := P.deRham) hc fun j => OneLabel.mem_zeroCrystals_iff.1 (h j) _ hy _

variable {Hd : Type u} [IsAlgClosed k] [CommRing Hd] [HopfAlgebra k Hd]
  [Algebra.FiniteType k Hd] [ConnectedSpace (PrimeSpectrum Hd)] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {W : Prestack k}
  {f : spectralSpace X W ⟶ representationPoints X W}
  (hf : pairsEnd (partι (operationIncidence X) (tightIncidences X)) (spectralSpace X W) ≫
    (mappingFibration.uncurry f).left ≫ pullback.fst _ _ = tightValue X W)

variable {η : classifyingPoints k Hd ⟶ W.obj} {H : Type u} [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  (hL : leftFibrations (nerveMap (RootedChainPoint.toBase k H X)))
  [InnerFibration (sheafFamily.proj (automorphicPoints.toOperation k H X)
    (automorphicPoints.toAlgebras k H X))]

include hf in
/-- **The crystal of the regular representation** vanishes over a set of chains once those of
finite-dimensional representations do. -/
theorem colourCrystal_mem_of_stepObjects (hHd : IsReductive k Hd) (hH : IsReductive k H)
    (hη : IsClassifyingStack k Hd η)
    {T : sheafColours (pointSlice W (η.left.app _ (trivialTorsor k Hd))) ⥤ sheafColours W}
    (adj : colourPullback (pointSlice.toBase W (η.left.app _ (trivialTorsor k Hd))) ⊣ T)
    {Φ : representationFamily X W ⟶ localHeckeSheaves k H X}
    (hΦ : Φ ≫ sheafFamily.proj (automorphicPoints.toOperation k H X)
      (automorphicPoints.toAlgebras k H X) = representationFamily.proj X W)
    (hΦc : SSet.PreservesSmallColimits.{u}
      (InfinityCat.fibreMap Φ hΦ (nerveEquiv.symm (steps.{u + 1} 1))))
    {A : Set (localFibre hL (colourIdentity (steps 1) (0 : Fin 1))).obj}
    (hA : ∀ (V : FDComod.{u, u} k Hd) (F : (fibre (representationFamily.proj X W)
      (nerveEquiv.symm (steps.{u + 1} 1)) : SSet.{u + 1}) _⦋0⦌),
      IsGivenByRepresentation X η 0 (PowerRepresentation.ofComodule V) F.1 →
        (colourCrystal hL hH (steps 1) (0 : Fin 1)).app _ ((InfinityCat.fibreMap Φ hΦ _).app _ F) ∈
          zeroCrystals _ A)
    {v : (fibre (representationFamily.proj X W) (nerveEquiv.symm (steps.{u + 1} 1)) :
      SSet.{u + 1}) _⦋0⦌}
    (hv : stepObjects X (toSkeleton (T.obj (𝟙_ _)))
      ((mapHo (restrictToClasses f)).obj (HomotopyCategory.mk v.1))) :
    (colourCrystal hL hH (steps 1) (0 : Fin 1)).app _ ((InfinityCat.fibreMap Φ hΦ _).app _ v) ∈
      zeroCrystals _ A := by
  have := quasicategory_dgAlgebra k
  let s : (nerve FactorisationOperad.{u + 1}) _⦋0⦌ := nerveEquiv.symm (steps 1)
  have hV := leftFibrations_lift_spectralSpace X W
  have := (isCoCartesianFibration_spectralSheaves X W).1
  have := (isCoCartesianFibration_representationFamily X W).1
  have := quasicategory_qcoh W
  have := quasicategory_qcoh (localFibre hL (colourIdentity (steps 1) (0 : Fin 1))).deRham
  have := quasicategory_fibre (representationFamily.proj X W) s
  have := quasicategory_fibre (sheafFamily.proj (spectralSpace.toOperation X W)
    (spectralSpace.toAlgebras X W)) s
  have := quasicategory_fibre (sheafFamily.proj (automorphicPoints.toOperation k H X)
    (automorphicPoints.toAlgebras k H X)) s
  -- objects over one step are known from their classes
  have key {v w : (fibre (sheafFamily.proj (spectralSpace.toOperation X W)
      (spectralSpace.toAlgebras X W)) (nerveEquiv.symm (steps.{u + 1} 1)) : SSet.{u + 1}) _⦋0⦌}
      (h : colourClass hV v (0 : Fin 1) = colourClass hV w (0 : Fin 1)) :
      Nonempty (hoObj v ≅ hoObj w) := nonempty_iso_of_colourClass hV fun a => by
    obtain rfl : a = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
    exact h
  -- the regular representation is a sum of representations `V j`, with objects `g j`
  obtain ⟨w, hw, hvw⟩ := hv
  obtain ⟨E, hE⟩ := exists_sheafClass_eq (toSkeleton (T.obj (𝟙_ _)))
  obtain ⟨t, ht, htE⟩ := exists_stepObjects X W
  obtain ⟨J, V, F, c, hF, ⟨L⟩, hcE⟩ := exists_isColimit_regularSheaf hHd hη adj hE
  choose G hG using fun j => LanglandsTheory.exists_isGivenByRepresentation X 0 hη
    (PowerRepresentation.ofComodule (V j))
  let g (j) : (fibre (representationFamily.proj X W) s : SSet.{u + 1}) _⦋0⦌ :=
    ⟨G j, (vertex_mem_fibre_iff _ _ _).2 (hG j).choose⟩
  let R := InfinityCat.fibreMap (restrictToClasses f) (restrictToClasses_proj f) s
  have : (mapHo R).IsEquivalence := isEquivalence_mapHo_restrictToClasses hf hη.2.1.2.1 fun _ =>
    Setoid.ext fun i j => iff_of_true trivial (Subsingleton.elim (α := Fin 1) i j)
  have e (j) : Nonempty (hoObj (R.app _ (g j)) ≅ hoObj (t.app _ (F j))) :=
    key ((colourClass_eq_stepClass hV hη (isGivenAtLabels_restrictToClasses
      (isEquivalence_toAnimated k) hη.2.1.2.1 hf (hG j)) (hF j) _).trans (htE (F j)).symm)
  have e' : Nonempty (hoObj (R.app _ v) ≅ hoObj (t.app _ E)) := by
    obtain rfl : R.app _ v = w := Subtype.ext (congrArg (·.as.as) hvw)
    refine key (hw.trans ?_)
    rw [htE, hE]
    exact (classAtLabel_eq_pullbackClass _ _).symm
  -- its crystal is the sum of theirs
  let C := InfinityCat.fibreMap Φ hΦ s ≫ colourCrystal hL hH (steps 1) (0 : Fin 1)
  have hC : SSet.PreservesSmallColimits.{u} C := PresentableObj.preservesSmallColimits_comp hΦc
    (preservesSmallColimits_colourCrystal hL hH (steps 1) (0 : Fin 1))
  have : PreservesColimitsOfShape (Discrete J) (mapHo C) :=
    DiscreteDiagram.preservesCoproducts _
      (isCocomplete_fibre_sheafFamily (leftFibrations_representationPoints X W) _)
      (fun K hK D d hD => (preservesSmallColimits_iff.{u} _).1 hC _ (fun _ => hK) D d hD) J
  have : PreservesColimitsOfShape (Discrete J) (mapHo t) :=
    DiscreteDiagram.preservesCoproducts _ (isCocomplete_qcoh W)
      (fun K hK D d hD => (preservesSmallColimits_iff.{u} _).1 ht _ (fun _ => hK) D d hD) J
  obtain ⟨c', ⟨L'⟩, hc'⟩ := exists_isColimit_cofan_of_isEquivalence (T := mapHo t) (R := mapHo R)
    (mapHo C) L (g := fun j => hoObj (g j)) (v := hoObj v) e (hcE ▸ e')
  have h := mem_zeroCrystals_of_isColimit_cofan L' (A := A) fun j => hA (V j) (g j) (hG j)
  rw [hc'] at h
  exact h

end MainEquivalence

end
