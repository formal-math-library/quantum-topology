import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Convolution.Proofs.LinearSheaves
import Canon.Lemmas.SatakeTheory.MainEquivalence.Proofs.PointActions

/-!
# Representations act as sums of simple ones

Representations of the dual group act at a point of the curve on half-twisted crystals on bundles.
Their sheaves on the classifying stack depend on them by an additive functor, and the action is
additive in the sheaf.  So every representation acts as a sum of simple ones, naturally in the
crystal.

## Main definition and results

* `SatakeTheory.StableHomotopy.additive_map₂`: functors of two variables are additive in the first.
* `SatakeTheory.MainEquivalence.exists_representationFunctor`: the functor of the sheaves.
* `SatakeTheory.MainEquivalence.IsSimpleSheaf`: the sheaf of a simple representation.
* `SatakeTheory.MainEquivalence.exists_actionFunctor`: the functor of the actions.
* `SatakeTheory.MainEquivalence.exists_isSimpleSheaf_summands`: the sum of simple ones.
-/

universe w u

open CategoryTheory AlgebraicGeometry Simplicial Limits ClassicalLanglands SSet InfinityCat
  LanglandsStatement LanglandsSpectral LanglandsTheory DerivedGeometry SatakeTheory.Tori
  SatakeTheory.CoarseFunctor MonoidalCategory CartesianMonoidalCategory HopfAlgebra
  InfinityCat.Operators InfinityFoundations DerivedGeometry.Prestack DerivedGeometry.PerfectStacks
  DerivedGeometry.TrivialTorsors DerivedGeometry.ComoduleTuple
open LanglandsTheory.RanTuples (Labels)

noncomputable section

namespace SatakeTheory

/-- The functor of two variables of a map that preserves colimits in each of them is additive in
the first one. -/
theorem StableHomotopy.additive_map₂ [UnivLE.{w, u}] {A C D : SSet.{u}} {hA : IsStableCategory A}
    {hC : IsStableCategory C} {hD : IsStableCategory D} {T : A ⊗ C ⟶ D}
    (hT : PreservesColimitsInEachVariable.{w} T) : (map₂ hA hC hD T).Additive where
  map_add {X Y f g} := NatTrans.ext (funext fun M => by
    obtain ⟨_, _⟩ := exists_isTriangulated_map₂_flip_obj (hA := hA) (hD := hD) hT M
    exact ((map₂ hA hC hD T).flip.obj M).map_add)

namespace MainEquivalence

/-- **The sheaves of representations** on the classifying stack form an additive functor. -/
theorem exists_representationFunctor {k : Type u} [Field k] [CharZero k] {H : Type u} [CommRing H]
    [HopfAlgebra k H] [Algebra.FiniteType k H] {Z : Prestack k} {η : classifyingPoints k H ⟶ Z.obj}
    (hη : IsClassifyingStack k H η) :
    ∃ F : FDComod.{u, u} k H ⥤ StableHomotopy (isStableCategory_qcoh Z), F.Additive ∧
      ∀ (V : FDComod.{u, u} k H) {x : (QCoh Z : SSet.{u + 1}) _⦋0⦌},
        IsRepresentationClass η (degreeZero V) (sheafClass x) → Nonempty (F.obj V ≅ hoObj x) := by
  have := quasicategory_dgAlgebra k
  let hm := isCoCartesianFamily_moduleFamilyProj k
  let := HasDerivedCategory.standard (Comod.{u, u, u} k H)
  let := HasDerivedCategory.standard (ModuleCat.{u} k)
  obtain ⟨s, hs⟩ : ∃ s : nerve (TrivialTorsors k H) ⟶ (dgPoints Z : SSet.{u + 1}),
      IsResolvedLift (nerveMap (toBase k H)) η.left s := exists_isResolvedLift (Over.w η)
  obtain ⟨G, hG, hGe, hGR⟩ := exists_sectionsInverse hη hs
  obtain ⟨Φ, hΦ, ⟨φ⟩⟩ := exists_derived_sections_equivalence k H
  have hS := (isSymmetricMonoidal_sectionsProj k H).isCoCartesianFibration
  have hQ := (qcohMonoidal hm Z).isSymmetricMonoidal.isCoCartesianFibration
  have := hS.1
  have := hQ.1
  have hg : InfinityCat.IsEquivalence (InfinityCat.underlyingMap G hG.1) :=
    (hGe.isEquivalenceOver hS hQ hG.1).isEquivalence_underlyingMap
  let F : FDComod.{u, u} k H ⥤ StableHomotopy (isStableCategory_qcoh Z) :=
    toComod k H ⋙ representationClass k H (InfinityCat.underlyingMap G hG.1)
  have hF : PreservesFiniteCoproducts F := by
    have (n : ℕ) : PreservesColimitsOfShape (Discrete (ULift.{u} (Fin n))) F := by
      have := preservesColimitsOfShape_representationClass φ hg (ULift.{u} (Fin n))
      have : (toComod k H).Additive := { }
      have : PreservesColimitsOfShape (Discrete (ULift.{u} (Fin n))) (toComod k H) := inferInstance
      exact comp_preservesColimitsOfShape (toComod k H)
        (representationClass k H (InfinityCat.underlyingMap G hG.1))
    exact ⟨fun n => preservesColimitsOfShape_of_equiv (Discrete.equivalence Equiv.ulift) F⟩
  refine ⟨F, ?_, fun V x hx => ?_⟩
  · have := preservesBinaryBiproducts_of_preservesBinaryCoproducts F
    exact Functor.additive_of_preservesBinaryBiproducts F
  · obtain ⟨i⟩ := nonempty_iso_representationSheaf (hm := hm) hG V
    obtain ⟨j⟩ := sheafClass_eq_iff.1
      (hx.unique hη (isRepresentationClass_complexSheaf hs hG.1 hGR (degreeZero V)))
    let T : hoFunctor.obj (underlyingSSet (qcohMonoidal hm Z)) ⥤ sheafColours Z :=
      underlyingToColours (qcohMonoidal hm Z)
    have : T.IsEquivalence := isEquivalence_underlyingToColours (qcohMonoidal hm Z)
    have e : F.obj V ≅ hoObj (complexSheaf hG.1 (degreeZero V)) := T.preimageIso i
    exact ⟨e ≪≫ j.symm⟩

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {L : StackLine (bunStack X (hopfGroup k H))} {χ : RatioFamily.{u, u + 1} L} {hχ : IsDetRatio χ}
  {BG : Prestack k} {S : representationFamily X BG ⟶ (automorphicFamily k H X : SSet.{u + 1})}
  {hS : PreservesValuesAndColimits (representationFamily.proj X BG)
    (automorphicFamily.proj k H X) S}
  {hG : leftFibrations (nerveMap (HeckeChain.toBase χ hχ))}
  {b : (QCoh (spreadPrestack X BG (Labels.{u} 0)) : SSet.{u + 1}) ⊗
    (halfTwisted L : SSet.{u + 1}) ⟶ halfTwistedProd L (pointsStack X (Labels.{u} 0))}
  {Hd : Type u} [CommRing Hd] [HopfAlgebra k Hd] {η : classifyingPoints k Hd ⟶ BG.obj}

/-- The sheaf of a simple representation. -/
def IsSimpleSheaf (O : RepresentationSheaf X η) : Prop :=
  ∃ (V : FDComod.{u, u} k Hd) (c : SheafClasses BG), Simple V ∧
    IsRepresentationClass η (degreeZero V) c ∧
      sheafClass O.1 = pullbackClass (entryValue X BG ⟨0⟩) c

/-- **The actions of representations** form an additive functor. -/
theorem exists_actionFunctor [Algebra.FiniteType k Hd] (hH : IsReductive k H)
    (hη : IsClassifyingStack k Hd η) (hb : IsColourValue hS hG b) :
    ∃ Ψ : FDComod.{u, u} k Hd ⥤ HoHalfTwisted L ⥤ HoHalfTwistedProd L (pointsStack X _),
      Ψ.Additive ∧ ∀ {V : FDComod.{u, u} k Hd} {c : SheafClasses BG}
        {O : (QCoh (spreadPrestack X BG (Labels.{u} 0)) : SSet.{u + 1}) _⦋0⦌},
          IsRepresentationClass η (degreeZero V) c →
            sheafClass O = pullbackClass (entryValue X BG ⟨0⟩) c → Nonempty (Ψ.obj V ≅
              StableHomotopy.map _ (isStableCategory_halfTwistedProd L _)
                (lift (SSet.const O) (𝟙 _) ≫ b)) := by
  obtain ⟨F, _, hF⟩ := exists_representationFunctor hη
  let g := entryValue X BG (⟨0⟩ : Labels.{u} 0)
  let T := StableHomotopy.map₂ (isStableCategory_qcoh (spreadPrestack X BG (Labels.{u} 0)))
    (isStableCategory_halfTwisted L) (isStableCategory_halfTwistedProd L _) b
  have : T.Additive :=
    StableHomotopy.additive_map₂.{u, u + 1} (hb.preservesColimitsInEachVariable hH)
  refine ⟨F ⋙ hoPull g ⋙ T, inferInstance, fun {V c O} hc hO => ?_⟩
  obtain ⟨x, rfl⟩ := exists_sheafClass_eq c
  obtain ⟨i⟩ := hF V hc
  obtain ⟨j⟩ := sheafClass_eq_iff.1 (hO.trans (pullbackClass_sheafClass g x))
  exact ⟨T.mapIso ((hoPull g).mapIso i ≪≫ j.symm) ≪≫ eqToIso (StableHomotopy.map₂_obj b O)⟩

/-- **Representations act as sums of simple ones**, naturally in the crystal. -/
theorem exists_isSimpleSheaf_summands [ConnectedSpace (PrimeSpectrum Hd)] (hH : IsReductive k H)
    (hHd : IsReductive k Hd)
    (hη : IsClassifyingStack k Hd η) (hb : IsColourValue hS hG b) (O : RepresentationSheaf X η) :
    ∃ (n : ℕ) (O' : Fin n → RepresentationSheaf X η), (∀ i, IsSimpleSheaf (O' i)) ∧
      let V (O : RepresentationSheaf X η) : HoHalfTwisted L ⥤ HoHalfTwistedProd L _ :=
        StableHomotopy.map _ _ (lift (SSet.const O.1) (𝟙 _) ≫ b)
      ∃ (π : ∀ i, V O ⟶ V (O' i)) (ι : ∀ i, V (O' i) ⟶ V O), ∑ i, π i ≫ ι i = 𝟙 _ := by
  have : Algebra.Smooth k Hd := hHd.1
  obtain ⟨O, V, c, hc, hO⟩ := O
  obtain ⟨Ψ, _, key⟩ := exists_actionFunctor hH hη hb
  obtain ⟨n, W, B, hW, ⟨hB⟩, ⟨e⟩⟩ := (hHd.isActSemisimple V).isSemisimpleObject
  obtain ⟨φ, hφ, -⟩ := exists_representationClass hη
  let g := entryValue X BG (⟨0⟩ : Labels.{u} 0)
  choose O' hO' using fun i => exists_sheafClass_eq (pullbackClass g (φ (W i)))
  refine ⟨n, fun i => ⟨O' i, W i, φ (W i), hφ _, hO' i⟩,
    fun i => ⟨W i, φ (W i), hW i, hφ _, hO' i⟩, ?_⟩
  obtain ⟨i₀⟩ := key hc hO
  let i (j : Fin n) := (key (hφ (W j)) (hO' j)).some
  have h : ∑ j, (e.hom ≫ B.π j) ≫ B.ι j ≫ e.inv = 𝟙 V := by
    have h' := congrArg (fun f => e.hom ≫ f ≫ e.inv) (IsBilimit.total hB)
    simpa only [Preadditive.sum_comp, Preadditive.comp_sum, Category.assoc, Category.id_comp,
      Iso.hom_inv_id] using h'
  have h' : ∑ j, Ψ.map (e.hom ≫ B.π j) ≫ Ψ.map (B.ι j ≫ e.inv) = 𝟙 _ := by
    simp_rw [← Ψ.map_comp]
    rw [← Ψ.map_sum, h, Ψ.map_id]
  refine ⟨fun j => i₀.inv ≫ Ψ.map (e.hom ≫ B.π j) ≫ (i j).hom,
    fun j => (i j).inv ≫ Ψ.map (B.ι j ≫ e.inv) ≫ i₀.hom, ?_⟩
  have h'' := congrArg (fun f => i₀.inv ≫ f ≫ i₀.hom) h'
  simpa only [Preadditive.sum_comp, Preadditive.comp_sum, Category.assoc, Category.id_comp,
    Iso.inv_hom_id, Iso.hom_inv_id_assoc] using h''

end MainEquivalence

end SatakeTheory

end
