import Canon.Lemmas.SatakeTheory.Tori.Characters.Proofs.CharacterAdjoints
import Canon.Lemmas.SatakeTheory.Tori.Characters.Proofs.SingleLabel
import Canon.Lemmas.SatakeTheory.Tori.Characters.Proofs.TestPushforwards
import Canon.Lemmas.SatakeTheory.Tori.Fibres.Proofs.ModuleSheaves
import Canon.Lemmas.SatakeTheory.Tori.Orbit.AdjointValues
import Canon.Lemmas.SatakeTheory.Tori.Orbit.Proofs.ClassicalTruncation
import Canon.Lemmas.SatakeTheory.Tori.Orbit.Proofs.ConstantTuples
import Canon.Lemmas.SatakeTheory.Tori.Orbit.Proofs.ImageColimits

/-!
# Sections of modules without labels that come from local systems

Two families over the operators of Hecke actions are embedded in the sections of colours, one of
them the spectral family of a torus.  Let the modules of the other family be the sheaves on local
systems with tuples of points as well, and let colours with a character have the same values in both
families.  Then all sections of modules without labels of the second family come from the first one.

See more: Gaitsgory–Raskin, *Proof of the geometric Langlands conjecture I*, 1.5.4.

## Main results

* `SatakeTheory.Tori.isCoCartesianEdge_moduleValues`: values of sections along maps of labels.
* `SatakeTheory.Tori.exists_moduleValues`: values of sections in two families have the same parts.
* `SatakeTheory.Tori.vertexIso_of_smoothAlgebra`: sections at sheaves that generate.
* `SatakeTheory.Tori.map_mem_fibrewiseImage_module`: all sections.
-/

universe u

open CategoryTheory AlgebraicGeometry Simplicial Opposite Limits MonoidalCategory DerivedGeometry
  InfinityCat LanglandsStatement SSet LanglandsSpectral DerivedGeometry.Prestack
  LanglandsTheory.ModuleLabels LanglandsSpectral.RankOne
open LanglandsTheory.RanTuples (Labels)

noncomputable section

namespace SatakeTheory.Tori

attribute [local instance] DivisionRing.toRatAlgebra hasShiftColours

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))} {BG : Prestack k}
  {H : Type u} [CommRing H] [HopfAlgebra k H] {η : classifyingPoints k H ⟶ BG.obj}
  (hη : IsClassifyingStack k H η) {Λ : Type u} [AddCommGroup Λ]
  (ψ : Multiplicative Λ →* (SheafClasses BG)ˣ)
  (hψ : HasWeights BG fun l : Λ => (ψ (.ofAdd l)).val)
  {A : SSet.{u + 1}} {Q : A ⟶ nerve HeckeActionOperad.{u + 1}} (hQ : IsCoCartesianFibration Q)
  {D : ∀ n, (QCoh (localSystemsWithTuples X BG (ULift.{u} (Fin n))) : SSet.{u + 1}) ⟶
    fibre Q (nerveEquiv.symm (HeckeActionOperad.moduleObject n))}
  (hD : ∀ n, IsEquivalence (D n))
  (hDc : ∀ {m n} (f : HeckeActionOperad.moduleObject m ⟶ HeckeActionOperad.moduleObject n),
    Carries Q f (D m) (underlyingPullback (tupleChange X BG fun i : ULift.{u} (Fin m) =>
      ULift.up (f.label i.down)) ≫ D n))
  {colA : plainPart Q ⟶ representationFamily X BG}
  (YA : ColourEmbedding (plainProj Q) (representationFamily.proj X BG) colA)
  (hYA : ∀ {m : ℕ} (l : Fin 0 → Fin (m + 1))
    {E : (QCoh (spreadPrestack X BG (Labels m)) : SSet.{u + 1}) ⟶
      fibre (pullback.snd (representationFamily.proj X BG) (nerveMap LabelledOperator.colours))
        (nerveEquiv.symm ⟨PlainOperator.moduleObject 0, m, l⟩)}
    (_ : E ≫ (fibre _ _).ι ≫ pullback.fst _ _ = fromSpreadSheaves X BG m ≫ (fibre _ _).ι)
    {M : (QCoh (localSystemsWithTuples X BG (Labels m)) : SSet.{u + 1}) ⟶
      fibre (pullback.snd (plainProj Q) (nerveMap LabelledOperator.relabel))
        (nerveEquiv.symm ⟨PlainOperator.moduleObject 0, m, l⟩)}
    (_ : M ≫ (fibre _ _).ι ≫ pullback.fst _ _ ≫ pullback.fst _ _ = D (m + 1) ≫ (fibre _ _).ι)
    (c : Labels.{u} m → Λ), Nonempty (characterFunctor X ψ c ⋙
        (hoFunctor.map (E ≫ fibreMap YA.orbit YA.orbit_comp _)).toFunctor ≅
      characterFunctor X ψ c ⋙
        (hoFunctor.map (underlyingPullback (restrictToTuple X BG (Labels m)) ≫ M)).toFunctor))

include hη hψ hQ hD hDc hYA in
/-- **Values of sections over the module without labels** are joined by coCartesian edges along maps
of new labels. -/
theorem isCoCartesianEdge_moduleValues [IsProper X.hom] [SmoothOfRelativeDimension 1 X.hom]
    {b b' : NewLabels.{u + 1} 0} (f : b ⟶ b') {N : SSet.{u + 1}}
    (i : N ⟶ fibre (plainProj Q) (nerveEquiv.symm (PlainOperator.moduleObject.{u + 1} 0)))
    (x : N _⦋0⦌) : IsCoCartesianEdge (representationFamily.proj X BG)
      ((colourSectionValues (representationFamily.proj X BG) (PlainOperator.moduleObject 0)).app _
        ((nerve.edgeMk f).edge, (colourSectionsOver (representationFamily.proj X BG)
          (PlainOperator.moduleObject 0)).σ 0 ((i ≫ fibreMap YA.map YA.map_proj _).app _ x))) := by
  have : InnerFibration (plainProj Q) :=
    (IsCoCartesianFibration.of_isPullback (IsPullback.of_hasPullback _ _) hQ).1
  obtain ⟨E, hE, hE'⟩ := exists_newColours_of_spreadSheaves X BG b.label
  obtain ⟨M, hM, hMD⟩ := exists_relabelled ⟨PlainOperator.moduleObject 0, b.card, b.label⟩
    (hD (b.card + 1))
  exact YA.isCoCartesianEdge_fibreMap_map (isCoCartesianFibration_representationFamily X BG)
    (X := PlainOperator.moduleObject 0) (b := b) (b' := b') f (fun e he hec =>
      isCoCartesianEdge_adjoint_of_labels ψ ((NewLabels.over (PlainOperator.moduleObject 0)).map f)
        (fun _ => isZero_of_characters X ψ hη hψ) hE hE' hQ YA (hD (b'.card + 1)) (hDc _) hM hMD
        (fun l => nonempty_iso_obj_of_pullback (hYA b.label hE' hMD l)) hec he) i x

variable {colB : plainPart (spectralFamily.proj X BG) ⟶ representationFamily X BG}
  (YB : ColourEmbedding (plainProj (spectralFamily.proj X BG)) (representationFamily.proj X BG)
    colB)
  (hYB : ∀ {m : ℕ} (l : Fin 0 → Fin (m + 1))
    {E : (QCoh (spreadPrestack X BG (Labels m)) : SSet.{u + 1}) ⟶
      fibre (pullback.snd (representationFamily.proj X BG) (nerveMap LabelledOperator.colours))
        (nerveEquiv.symm ⟨PlainOperator.moduleObject 0, m, l⟩)}
    (_ : E ≫ (fibre _ _).ι ≫ pullback.fst _ _ = fromSpreadSheaves X BG m ≫ (fibre _ _).ι)
    {M : (QCoh (localSystemsWithTuples X BG (Labels m)) : SSet.{u + 1}) ⟶
      fibre (pullback.snd (plainProj (spectralFamily.proj X BG))
        (nerveMap LabelledOperator.relabel))
        (nerveEquiv.symm ⟨PlainOperator.moduleObject 0, m, l⟩)}
    (_ : M ≫ (fibre _ _).ι ≫ pullback.fst _ _ ≫ pullback.fst _ _ =
      fromTupleSheaves X BG (m + 1) ≫ (fibre _ _).ι),
    AreNaturallyEquivalent (underlyingPullback (restrictToTuple X BG (Labels m)) ≫ M)
      (E ≫ fibreMap YB.orbit YB.orbit_comp _))

  {i : (QCoh (localSystems X BG) : SSet.{u + 1}) ⟶
    fibre (plainProj Q) (nerveEquiv.symm (PlainOperator.moduleObject 0))}
  (hi : i ≫ (fibre _ _).ι ≫ pullback.fst _ _ =
    (underlyingPullback (forgetTuple X BG (ULift.{u} (Fin 0))) ≫ D 0) ≫ (fibre _ _).ι)
  {j : (QCoh (localSystems X BG) : SSet.{u + 1}) ⟶
    fibre (plainProj (spectralFamily.proj X BG)) (nerveEquiv.symm (PlainOperator.moduleObject 0))}
  (hj : j ≫ (fibre _ _).ι ≫ pullback.fst _ _ =
    (underlyingPullback (forgetTuple X BG (ULift.{u} (Fin 0))) ≫ fromTupleSheaves X BG 0) ≫
      (fibre _ _).ι)

include hη hψ hQ hD hDc hYA hYB hi hj

/-- **The values of sections of modules** of two families have the same parts for characters. -/
theorem exists_moduleValues [IsSmoothProjectiveCurve X.hom] (hH : HopfAlgebra.IsReductive k H) :
    ∃ (E : ∀ b : NewLabels.{u + 1} 0, (QCoh (spreadPrestack X BG (Labels b.card)) : SSet.{u + 1}) ⟶
        fibre (pullback.snd (representationFamily.proj X BG) (nerveMap LabelledOperator.colours))
          ((fibre _ _).ι.app _ ((NewLabels.toFibre _).app _ (nerveEquiv.symm b))))
      (F G : ∀ b : NewLabels.{u + 1} 0, (QCoh (localSystems X BG) : SSet.{u + 1}) ⟶
        (QCoh (spreadPrestack X BG (Labels b.card)) : SSet.{u + 1})),
      (∀ b, E b ≫ (fibre _ _).ι ≫ pullback.fst _ _ =
        fromSpreadSheaves X BG b.card ≫ (fibre _ _).ι) ∧
      (∀ b, AreNaturallyEquivalent (F b ≫ E b)
        ((j ≫ fibreMap YB.map YB.map_proj _) ≫ SectionFamily.fibreValue _)) ∧
      (∀ b, AreNaturallyEquivalent (G b ≫ E b)
        ((i ≫ fibreMap YA.map YA.map_proj _) ≫ SectionFamily.fibreValue _)) ∧
      ∀ b : NewLabels.{u + 1} 0, HaveSameParts
        (sheafPullback (restrictToTuple X BG (Labels.{u} b.card)))
        (sheafPullback (forgetTuple X BG (Labels.{u} b.card))) (characterFunctor X ψ)
        (sheafMap (F b)) (sheafMap (G b)) := by
  have hB := LanglandsTheory.SpectralFibration.isCoCartesianFibration_spectralFamily X BG
  have := (isCoCartesianFibration_representationFamily X BG).1
  have : InnerFibration (plainProj Q) :=
    (IsCoCartesianFibration.of_isPullback (IsPullback.of_hasPullback _ _) hQ).1
  have : InnerFibration (plainProj (spectralFamily.proj X BG)) :=
    (IsCoCartesianFibration.of_isPullback (IsPullback.of_hasPullback _ _) hB).1
  choose E hE hE' using fun b : NewLabels.{u + 1} 0 =>
    exists_newColours_of_spreadSheaves X BG b.label
  choose K hK hKD hiK using exists_relabelled_moduleSheaves hD hQ hDc YA hi
  choose L hL hLD hjL using exists_relabelled_moduleSheaves (isEquivalence_fromTupleSheaves X BG) hB
    (carries_fromTupleSheaves X BG) YB hj
  choose PA aA hPA using fun b : NewLabels.{u + 1} 0 => YA.exists_adjoint_fibreValue
    ((NewLabels.toFibre (PlainOperator.moduleObject 0)).app _ (nerveEquiv.symm b)) (hE b)
  choose PB aB hPB using fun b : NewLabels.{u + 1} 0 => YB.exists_adjoint_fibreValue
    ((NewLabels.toFibre (PlainOperator.moduleObject 0)).app _ (nerveEquiv.symm b)) (hE b)
  have := fun Z : Prestack k => quasicategory_qcoh Z
  refine ⟨E, fun b => (j ≫ SectionFamily.pairValue _ YB.restrict YB.restrict_comp) ≫ PB b,
    fun b => (i ≫ SectionFamily.pairValue _ YA.restrict YA.restrict_comp) ≫ PA b,
    hE', fun b => ?_, fun b => ?_, fun b =>
    haveSameParts_of_adjoint_values (aB b).some (aA b).some (hL b) (hK b)
      (hYB b.label (hE' b) (hLD b)) (hjL b) (hiK b)
      (isLeftAdjoint_characterFunctor X ψ hη hψ hH) (hYA b.label (hE' b) (hKD b))⟩
  · have h := (hPB b).comp_left j
    simp only [Category.assoc] at h ⊢
    exact h
  · have h := (hPA b).comp_left i
    simp only [Category.assoc] at h ⊢
    exact h

variable [IsAlgClosed k] [IsSmoothProjectiveCurve X.hom] (hH : HopfAlgebra.IsReductive k H)
  (hψc : ∀ l, (ψ l).val ∈ connectiveClasses BG) (hL : IsPerfectArtinStack (localSystems X BG))
  (x₀ : point k ⟶ tuplesDeRham X (Labels.{u} 0))

include hH hψc hL x₀

/-- **Sections of sheaves on local systems in two families are equivalent** at pushforwards from
smooth algebras. -/
theorem vertexIso_of_smoothAlgebra [Quasicategory (DGAlgebra k)]
    {hm : IsCoCartesianFamily (moduleFamilyProj k)} {R : CommAlgCat.{u} k} [Algebra.Smooth k R]
    {f : Prestack.Spec ((animatedAlgebras.ofAlgebraFunctor k).app (op ⦋0⦌)
      (ComposableArrows.mk₀ R)) ⟶ localSystems X BG}
    {S : ColoursQCoh hm _ ⥤ ColoursQCoh hm (localSystems X BG)} (adj : pullbackColourMap hm f ⊣ S)
    {n : ℤ} {y : (QCoh (localSystems X BG) : SSet.{u + 1}) _⦋0⦌}
    (g : (hoToColours hm _).obj (hoObj y) ≅ (S.obj (𝟙_ _))⟦n⟧) :
    (colourSectionsOver (representationFamily.proj X BG) (PlainOperator.moduleObject 0)).VertexIso
      ((j ≫ fibreMap YB.map YB.map_proj _).app _ y)
      ((i ≫ fibreMap YA.map YA.map_proj _).app _ y) := by
  have hB := LanglandsTheory.SpectralFibration.isCoCartesianFibration_spectralFamily X BG
  have : ConnectedSpace X.left := IsSmoothProjectiveCurve.connectedSpace X.hom
  have : Algebra.Smooth k H := hH.1
  have : Algebra.FiniteType k H := inferInstance
  have hP : IsPerfectArtinStack BG := isPerfectArtinStack_of_isClassifyingStack hη
  obtain ⟨E, F, G, hE, hF, hG, hp⟩ :=
    exists_moduleValues hη ψ hψ hQ hD hDc YA hYA YB hYB hi hj hH
  let : Unique (Labels.{u} 0) := inferInstanceAs (Unique (ULift.{u} (Fin 1)))
  obtain ⟨_, _, _, _, _, _, -, _, _, _, hT⟩ := exists_triangulated_qcohHo (k := k)
  let t : NewLabels.{u + 1} 0 := ⟨0, fun _ => 0⟩
  obtain ⟨φ⟩ := nonempty_iso_of_haveSameParts X hη.2.1 ψ hψ hP (hp t)
  have hβ := fibreProduct.isPullback_of_discrete (isDiscreteLeftFibration_nerveElements _ _)
    (spreadProj X BG (Labels.{u} 0)) x₀
  have := fun Z : Prestack k => quasicategory_qcoh Z
  obtain ⟨φ₀, hφ₀⟩ := exists_vertexIso_of_constantTuple X BG (fun T => ⟨(hT T).choose⟩)
    (a := j ≫ fibreMap YB.map YB.map_proj _) (a' := i ≫ fibreMap YA.map YA.map_proj _)
    (fun x {b b'} f => isCoCartesianEdge_moduleValues hη ψ hψ hB
      (isEquivalence_fromTupleSheaves X BG) (carries_fromTupleSheaves X BG) YB
      (fun {m} l {E} hE {M} hM c => by
        have := (exists_relabelled ⟨PlainOperator.moduleObject 0, m, l⟩
          (isEquivalence_fromTupleSheaves X BG (m + 1))).choose_spec.1.2.1
        exact (hYB l hE hM).nonempty_iso_hoFunctor.map fun p =>
          Functor.isoWhiskerLeft (characterFunctor X ψ c) p.symm) f j x)
    (fun x {b b'} f => isCoCartesianEdge_moduleValues hη ψ hψ hQ hD hDc YA hYA f i x)
    hE hF hG φ (fibreProduct.fst (spreadProj X BG (Labels.{u} 0)) x₀)
  exact hφ₀ y fun b => liftsUniquely_of_smoothAlgebra hη hP hL ψ hψ hψc hβ hT (hp b) (φ₀ b) adj g

omit hi hj in
/-- **All sections of modules without labels come from sheaves on local systems**, if those that do
are closed under small colimits. -/
theorem map_mem_fibrewiseImage_module {r : ℕ} (e : H ≃ₐc[k] AddMonoidAlgebra k (Fin r → ℤ))
    (hcol : IsClosedUnderSmallColimits.{u} (fibre (plainProj Q)
        (nerveEquiv.symm (PlainOperator.moduleObject.{u + 1} 0)) : SSet.{u + 1})
      {x | YA.map.app _ x.1 ∈ fibrewiseImage (SectionFamily.proj _ _) YB.map})
    (x : (fibre (plainProj Q) (nerveEquiv.symm (PlainOperator.moduleObject.{u + 1} 0)) :
      SSet.{u + 1}) _⦋0⦌) : YA.map.app _ x.1 ∈ fibrewiseImage (SectionFamily.proj _ _) YB.map := by
  have hr := isCoCartesianFibration_representationFamily X BG
  have : InnerFibration (plainProj (spectralFamily.proj X BG)) :=
    (IsCoCartesianFibration.of_isPullback (IsPullback.of_hasPullback _ _)
      (LanglandsTheory.SpectralFibration.isCoCartesianFibration_spectralFamily X BG)).1
  have := quasicategory_dgAlgebra k
  obtain ⟨i, hi, hi'⟩ := exists_moduleSheaves hD
  obtain ⟨j, -, hj⟩ := exists_moduleSheaves (isEquivalence_fromTupleSheaves X BG)
  obtain ⟨n, R, f, S, adj, hR, hgen⟩ :=
    exists_generation_smoothAlgebras (isCoCartesianFamily_moduleFamilyProj k) X hη e
  have := hi.1
  have := hi.2.1
  have key := hgen {y | YA.map.app _ (i.app _ y).1 ∈ fibrewiseImage (SectionFamily.proj _ _) YB.map}
    (fun K hK p c hp hc => by
      obtain ⟨c', ha, -, hc'⟩ := hi.preservesSmallColimits K hK p c hc
      have h := hcol K hK _ c' hp hc'
      rwa [ha] at h) fun l n y ⟨g⟩ =>
      have := hR l
      ⟨_, _, j.app _ y, rfl, vertexIso_of_smoothAlgebra hη ψ hψ hQ hD hDc YA hYA YB hYB hi' hj hH
        hψc hL x₀ (adj l) g⟩
  obtain ⟨-, -, i', -, hi'⟩ := hi
  obtain ⟨e₁, he₁⟩ := hi'.exists_edge x
  obtain ⟨y, e₂, he₂⟩ := (ColourEmbedding.map_mem_fibrewiseImage_iff hr _).1 (key (i'.app _ x))
  exact ⟨_, (fibreMap YA.map YA.map_proj _).app _ x, y, rfl,
    ⟨(nonempty_hoIso_of_edge e₂ he₂).some ≪≫ (nonempty_hoIso_of_edge
      (e₁.map (fibreMap YA.map YA.map_proj _)) (he₁.map _)).some⟩⟩

end SatakeTheory.Tori

end
