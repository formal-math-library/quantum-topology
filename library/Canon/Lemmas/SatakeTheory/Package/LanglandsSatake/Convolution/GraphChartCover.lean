import Canon.Lemmas.LanglandsSatake.Graph.JetDimension
import Canon.Lemmas.LanglandsSatake.Graph.JetSlice
import Canon.Lemmas.LanglandsSatake.Graph.SliceClosed
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Convolution.DerivedSupportedSections
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Convolution.LiftConcentration
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Convolution.SliceLocus
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Fibre.FamilySetting
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Graph.SectionSlice
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.HolonomicOperations

/-!
# The slices of local sections are charts of the locus of loop graphs

Round the point of every bounded loop the slice of a local section of loops by the universal jet
is a smooth closed subvariety of an open of the graph ambient that contains the locus of loop
graphs there and is smooth of relative dimension `d` over the lattices, `d` the dimension of the
jets. These opens cover the locus, so the sections with support on it of `q^! M`, for a holonomic
`M` vanishing off the bounded part, live in degree `-d` alone.

## Main results

* `LanglandsSatake.smoothOfRelativeDimension_jets`
* `LanglandsSatake.exists_sliceChart`: the slices.
* `LanglandsSatake.exists_graphChart`: the charts.
* `LanglandsSatake.isZero_homology_graphSections`: the concentration.
-/

noncomputable section

universe w u

open CategoryTheory Limits AlgebraicGeometry Topology TopologicalSpace DerivedGeometry
  ClassicalLanglands ClassicalLanglands.ProperComparison DerivedCategory LanglandsStatement

open AlgebraicGeometry (LoopGroup ArcGroup JetAlgebra)

open scoped TensorProduct

namespace SatakePackage.LanglandsSatake

open _root_.LanglandsSatake

open SatakePackage

attribute [local instance] zariskiTopologyPoints

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [ConnectedSpace (PrimeSpectrum H)] {X : Type u} [AddCommGroup X] [Module.Free ℤ X]
  [Module.Finite ℤ X] (hG : HopfAlgebra.IsReductive k H) (P : HopfAlgebra.BorelTorus k H X)
  (ρ : MatrixRealisation k H) (M N : ℕ)

include hG in
/-- **The jets of a connected reductive group are smooth of the dimension of the jets.** -/
theorem smoothOfRelativeDimension_jets (m : ℕ) :
    SmoothOfRelativeDimension (jetsDimension k H m) (affineJetScheme k H m).hom := by
  have : Algebra.Smooth k H := hG.1
  have : IsDomain H := HopfAlgebra.isDomain_of_connectedSpace k H
  have hd : ringKrullDim H = (Module.finrank H (Ω[H⁄k]) : ℕ) := by
    rw [Algebra.FiniteType.natCast_finrank_kaehlerDifferential k (A := H),
      IsLocalization.finrank_eq (R := H) (FractionRing H) (nonZeroDivisors H) le_rfl,
      IsLocalizedModule.finrank_eq (nonZeroDivisors H)
        (KaehlerDifferential.map k k H (FractionRing H)) le_rfl]
  have hs : Smooth (Spec.map (CommRingCat.ofHom (algebraMap k H))) :=
    (HasRingHomProperty.Spec_iff (P := @Smooth.{u})).2 (RingHom.smooth_algebraMap.2 inferInstance)
  have : IrreducibleSpace (Spec (CommRingCat.of H)) :=
    inferInstanceAs (IrreducibleSpace (PrimeSpectrum H))
  exact smoothOfRelativeDimension_affineJetScheme
    (smoothOfRelativeDimension_of_dimension (m := Module.finrank H (Ω[H⁄k]))
      (Spec.map (CommRingCat.ofHom (algebraMap k H)))
      ((PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim H).trans hd)) m

include hG P in
/-- **The slice round the point of a bounded loop.** -/
theorem exists_sliceChart {g : LoopGroup k H k} (hg : ρ.IsBounded N g) :
    ∃ (R : Type u) (_ : CommRing R) (_ : Algebra k R) (_ : Algebra.Smooth k R)
      (_ : Algebra.Smooth k (R ⊗[k] JetAlgebra k H (2 * M))) (D : SliceData ρ M (M + N) R)
      (u : Spec (CommRingCat.of R) ⟶ (ρ.latticeAmbient (M + N) k).left) (_ : IsOpenImmersion u)
      (i : parameterVariety k (R ⊗[k] JetAlgebra k H (2 * M)) ⟶
        restrictOpen (graphVariety ρ M (M + N))
          ((graphLattice ρ M (M + N)).left ⁻¹ᵁ u.opensRange)),
      u ≫ (ρ.latticeAmbient (M + N) k).hom = Spec.map (CommRingCat.ofHom (algebraMap k R)) ∧
      (∀ j, IsPointOf (u ≫ ρ.ambientFactor (M + N) k j) (LinearMap.ker (Matrix.fromRows
        ((D.image j).submatrix (Subtype.val : NonnegSlot ρ M j → _) id)
        (D.upper j)).mulVecLin)) ∧
      ρ.loopClosedPoint (M + N) g ∈ u.opensRange ∧ IsClosedImmersion (toSchemeHom i) ∧
      SmoothOfRelativeDimension (jetsDimension k H (2 * M))
        (Spec.map (CommRingCat.ofHom (algebraMap R (R ⊗[k] JetAlgebra k H (2 * M))))) ∧
      toSchemeHom i ≫ ((graphLattice ρ M (M + N)).left ⁻¹ᵁ u.opensRange).ι =
        D.point (fun j => jetSliceMatrix ρ M j R)
          (fun j => isUnit_det_jetSliceMatrix ρ M j R) ∧
      D.point (fun j => jetSliceMatrix ρ M j R) (fun j => isUnit_det_jetSliceMatrix ρ M j R) ≫
          (graphLattice ρ M (M + N)).left =
        Spec.map (CommRingCat.ofHom (algebraMap R (R ⊗[k] JetAlgebra k H (2 * M)))) ≫ u ∧
      (∀ p : (restrictOpen (graphVariety ρ M (M + N))
          ((graphLattice ρ M (M + N)).left ⁻¹ᵁ u.opensRange)).obj.left,
        ((graphLattice ρ M (M + N)).left ⁻¹ᵁ u.opensRange).ι p ∈ loopGraphLocus ρ M N →
          p ∈ Set.range (toSchemeHom i)) ∧
      ∀ x, (graphLattice ρ M (M + N)).left
          (((graphLattice ρ M (M + N)).left ⁻¹ᵁ u.opensRange).ι (toSchemeHom i x)) ∈
            closure (ρ.loopClosedPoint (M + N) '' {g | ρ.IsBounded N g}) →
        ((graphLattice ρ M (M + N)).left ⁻¹ᵁ u.opensRange).ι (toSchemeHom i x) ∈
          loopGraphLocus ρ M N := by
  have : Algebra.Smooth k H := hG.1
  obtain ⟨μ, hμ⟩ := hG.exists_isNormalizedIntegral
  obtain ⟨R, _, _, D, u, hu', hu, hpt, ⟨ψg, hψg⟩, hsec⟩ :=
    exists_sectionSlice ρ (M := M) hμ hg
  let S := R ⊗[k] JetAlgebra k H (2 * M)
  let C : ∀ j, Matrix (ρ.Slots j M) (ρ.Slots j M) S := fun j => jetSliceMatrix ρ M j R
  have hC : ∀ j, IsUnit (C j).det := fun j => isUnit_det_jetSliceMatrix ρ M j R
  have hpq : D.point C hC ≫ (graphLattice ρ M (M + N)).left =
      Spec.map (CommRingCat.ofHom (algebraMap R S)) ≫ u :=
    D.point_graphLattice C hC (fun j p q hp hq => jetSliceMatrix_eq_zero ρ M j R p q hp hq)
      (fun j => isUnit_det_jetSliceMatrix_nonneg ρ M j R) u hu hpt
  have hgen := adjoin_jetSliceMatrix ρ M R
  -- the slice is smooth of relative dimension `d` over the open
  have hdim := smoothOfRelativeDimension_jets hG (2 * M)
  have := smoothOfRelativeDimension_isStableUnderBaseChange.{u} (n := jetsDimension k H (2 * M))
  have hsmooth : SmoothOfRelativeDimension (jetsDimension k H (2 * M))
      (Spec.map (CommRingCat.ofHom (algebraMap R S))) :=
    MorphismProperty.of_isPullback (P := @SmoothOfRelativeDimension (jetsDimension k H (2 * M)))
      (isPullback_SpecMap_of_isPushout _ _ _ _
        (CommRingCat.isPushout_tensorProduct k R (JetAlgebra k H (2 * M)))).flip hdim
  have hsm : Smooth (Spec.map (CommRingCat.ofHom (algebraMap R S))) :=
    SmoothOfRelativeDimension.smooth (jetsDimension k H (2 * M)) _
  have := ρ.smooth_latticeAmbient (M + N) k
  have hR : Smooth (Spec.map (CommRingCat.ofHom (algebraMap k R))) := by
    rw [← hu]
    infer_instance
  have hkS : Smooth (Spec.map (CommRingCat.ofHom (algebraMap k S))) := by
    rw [IsScalarTower.algebraMap_eq k R S, CommRingCat.ofHom_comp, Spec.map_comp]
    infer_instance
  have : Algebra.Smooth k R :=
    RingHom.smooth_algebraMap.1 ((HasRingHomProperty.Spec_iff (P := @Smooth.{u})).1 hR)
  have : Algebra.Smooth k S :=
    RingHom.smooth_algebraMap.1 ((HasRingHomProperty.Spec_iff (P := @Smooth.{u})).1 hkS)
  let V := (graphLattice ρ M (M + N)).left ⁻¹ᵁ u.opensRange
  let κ := IsOpenImmersion.lift V.ι (D.point C hC)
    (D.range_point_subset_preimage C hC (graphLattice ρ M (M + N)) u hpq)
  have hκ : κ ≫ V.ι = D.point C hC := IsOpenImmersion.lift_fac _ _ _
  have hκc : IsClosedImmersion κ :=
    D.isClosedImmersion_point_preimage C hC hgen (graphLattice ρ M (M + N)) u hu hpq
  let i : parameterVariety k S ⟶ restrictOpen (graphVariety ρ M (M + N)) V :=
    ObjectProperty.homMk (Over.homMk κ (by
      change κ ≫ V.ι ≫ (graphAmbient ρ M (M + N)).hom = _
      rw [← Category.assoc, hκ]
      exact D.point_hom C hC))
  refine ⟨R, inferInstance, inferInstance, inferInstance, inferInstance, D, u, hu', i, hu, hpt,
    ?_, hκc, hsmooth, hκ, hpq, ?_, ?_⟩
  · refine ⟨Spec.map (CommRingCat.ofHom ψg.toRingHom) (IsLocalRing.closedPoint k), ?_⟩
    exact congrArg (fun f : Spec (CommRingCat.of k) ⟶ (ρ.latticeAmbient (M + N) k).left =>
      f (IsLocalRing.closedPoint k)) hψg
  · intro p hp
    have hclosed : ∀ q ∈ closure (Set.range (D.point C hC)), q ∈ V →
        q ∈ Set.range (D.point C hC) := fun q hq hqV => by
      have h : @Membership.mem V.toScheme (Set V.toScheme) _ (closure (Set.range κ))
          ⟨q, hqV⟩ := by
        rw [V.ι.isOpenEmbedding.isInducing.closure_eq_preimage_closure_image,
          ← Set.range_comp]
        rw [← hκ, Scheme.Hom.comp_base] at hq
        exact hq
      rw [κ.isClosedEmbedding.isClosed_range.closure_eq] at h
      obtain ⟨x, hx⟩ := h
      exact ⟨x, by rw [← hκ, Scheme.Hom.comp_apply, hx]; rfl⟩
    obtain ⟨x, hx⟩ := D.mem_range_point_of_mem_loopGraphLocus C hC u hu hsec
      (fun ψ η => ⟨Algebra.TensorProduct.lift ψ (ArcGroup.jetPoint η (2 * M))
          fun _ _ => Commute.all _ _,
        RingHom.ext fun r => by simp [S],
        fun j => by
          ext p q
          exact (Algebra.TensorProduct.lift_tmul ψ (ArcGroup.jetPoint η (2 * M))
            (fun _ _ => Commute.all _ _) (1 : R)
            (ρ.jetMatrix j M p q)).trans (by rw [map_one, one_mul]; rfl)⟩)
      hclosed hp p.2
    refine ⟨x, V.ι.isOpenEmbedding.injective ?_⟩
    exact (congrArg (fun f : Spec (CommRingCat.of S) ⟶ (graphAmbient ρ M (M + N)).left => f x)
      hκ).trans hx
  · intro x hx
    have hfx : V.ι (κ x) = D.point C hC x :=
      congrArg (fun f : Spec (CommRingCat.of S) ⟶ (graphAmbient ρ M (M + N)).left => f x) hκ
    change V.ι (κ x) ∈ _
    change (graphLattice ρ M (M + N)).left (V.ι (κ x)) ∈ _ at hx
    rw [hfx] at hx ⊢
    have : Algebra.FiniteType k S := (RingHom.finiteType_algebraMap (A := k) (B := S)).1
      ((HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType.{u})
        (φ := CommRingCat.ofHom (algebraMap k S))).1 inferInstance)
    refine D.point_mem_loopGraphLocus C hC u hu hsec hG P (fun ψ' => ?_) hpq hx
    obtain ⟨η, hη⟩ := ArcGroup.exists_jetPoint_eq (ψ'.comp
      (Algebra.TensorProduct.includeRight : JetAlgebra k H (2 * M) →ₐ[k] S))
    exact ⟨η, fun j => by rw [hη, AlgHom.coe_comp, ← Matrix.map_map]; rfl⟩

include hG P in
/-- **The chart round the point of a bounded loop.** -/
theorem exists_graphChart {g : LoopGroup k H k} (hg : ρ.IsBounded N g) :
    ∃ (U : (ρ.latticeAmbient (M + N) k).left.Opens) (Y : SmoothVariety k)
      (i : Y ⟶ restrictOpen (graphVariety ρ M (M + N))
        ((graphLattice ρ M (M + N)).left ⁻¹ᵁ U)),
      ρ.loopClosedPoint (M + N) g ∈ U ∧ IsClosedImmersion (toSchemeHom i) ∧
      SmoothOfRelativeDimension (jetsDimension k H (2 * M))
        (toSchemeHom i ≫ ((graphLattice ρ M (M + N)).left ⁻¹ᵁ U).ι ≫
          (graphLattice ρ M (M + N)).left) ∧
      (∀ p : (restrictOpen (graphVariety ρ M (M + N))
          ((graphLattice ρ M (M + N)).left ⁻¹ᵁ U)).obj.left,
        ((graphLattice ρ M (M + N)).left ⁻¹ᵁ U).ι p ∈ loopGraphLocus ρ M N →
          p ∈ Set.range (toSchemeHom i)) ∧
      ∀ x, (graphLattice ρ M (M + N)).left
          (((graphLattice ρ M (M + N)).left ⁻¹ᵁ U).ι (toSchemeHom i x)) ∈
            closure (ρ.loopClosedPoint (M + N) '' {g | ρ.IsBounded N g}) →
        ((graphLattice ρ M (M + N)).left ⁻¹ᵁ U).ι (toSchemeHom i x) ∈
          loopGraphLocus ρ M N := by
  obtain ⟨R, _, _, _, _, D, u, _, i, -, -, hgu, hic, hsm, hi, hpq, hrange, hover⟩ :=
    exists_sliceChart hG P ρ M N hg
  refine ⟨u.opensRange, _, i, hgu, hic, ?_, hrange, hover⟩
  refine (congrArg (fun f : Spec (CommRingCat.of _) ⟶ _ => SmoothOfRelativeDimension _ f)
    ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) hi).trans hpq))).mpr ?_
  exact inferInstanceAs (SmoothOfRelativeDimension (jetsDimension k H (2 * M) + 0) (_ ≫ u))

variable {M N}
  [∀ Z : Over (Spec (CommRingCat.of k)),
    HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf Z))]

omit [IsAlgClosed k] [CharZero k] [∀ Z : Over (Spec (CommRingCat.of k)),
    HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf Z))] in
/-- A module that vanishes at the opens inside `W` restricts to zero there. -/
private theorem isZero_restrictModules_of_isZeroOn {B : Over (Spec (CommRingCat.of k))}
    {A : SheafOfModules.{u} (differentialOperatorSheaf B)} (W : B.left.Opens)
    (hA : IsZeroOn A W) : IsZero ((restrictModules W (differentialOperatorSheaf B)).obj A) :=
  (IsZero.iff_id_eq_zero _).2 <| SheafOfModules.hom_ext <| PresheafOfModules.hom_ext fun O =>
    ModuleCat.hom_ext <| LinearMap.ext fun s => by
      have := hA (W.ι ''ᵁ O.unop) (fun y hy => by
        obtain ⟨x, -, rfl⟩ := hy
        exact x.2)
      exact Subsingleton.elim (α := dSections A (W.ι ''ᵁ O.unop)) _ _

/-- Concentration of the sections of `q^! M` with support on a closed subset with charts. -/
private theorem isZero_homology_of_charts {Z B : Over (Spec (CommRingCat.of k))}
    (hZ : smoothSeparated k Z) (hB : smoothSeparated k B) [Smooth Z.hom] [Smooth B.hom]
    [QuasiCompact Z.hom] (q : Z ⟶ B) (T : Closeds Z.left) (W : B.left.Opens)
    {A : SheafOfModules.{u} (differentialOperatorSheaf B)} (hA : IsHolonomicDModule A)
    (hAW : IsZeroOn A W) (d : ℕ) {ι : Type u} (V : ι → Z.left.Opens)
    (hV : ∀ p, p ∈ T.compl ∨ ∃ l, p ∈ V l) (X : ι → SmoothVariety k)
    (i : ∀ l, X l ⟶ restrictOpen ⟨Z, hZ⟩ (V l)) (hi : ∀ l, IsClosedImmersion (toSchemeHom (i l)))
    (hd : ∀ l, SmoothOfRelativeDimension d (toSchemeHom (i l) ≫ (V l).ι ≫ q.left))
    (hrange : ∀ l (p : (restrictOpen ⟨Z, hZ⟩ (V l)).obj.left),
      (V l).ι p ∈ T.compl ∨ p ∈ Set.range (toSchemeHom (i l)))
    (hover : ∀ l x, (V l).ι (toSchemeHom (i l) x) ∈ T.compl →
      q.left ((V l).ι (toSchemeHom (i l) x)) ∈ W) {n : ℤ} (hn : n ≠ -d) :
    IsZero ((homologyFunctor _ n).obj
      ((derivedSupportedSections T (differentialOperatorSheaf Z)).obj
        ((shriekPullback q).obj ((singleFunctor _ 0).obj A)))) := by
  obtain ⟨Z', rfl⟩ : ∃ Z' : SmoothVariety k, Z'.obj = Z := ⟨⟨Z, hZ⟩, rfl⟩
  obtain ⟨B', rfl⟩ : ∃ B' : SmoothVariety k, B'.obj = B := ⟨⟨B, hB⟩, rfl⟩
  obtain ⟨q', rfl⟩ : ∃ q' : Z' ⟶ B', q'.hom = q := ⟨ObjectProperty.homMk q, rfl⟩
  let D : Z'.obj.left.Opens := T.compl
  let := HasDerivedCategory.standard
    (SheafOfModules.{u} (restrictSheafRing D (differentialOperatorSheaf Z'.obj)))
  obtain ⟨J, adjJ, hJ, -⟩ := exists_derived_restrictModules_adjunction.{w, u + 1} D
    (differentialOperatorSheaf Z'.obj)
  obtain ⟨δ, hΔ⟩ := exists_distTriang_derivedSupportedSections adjJ
    ((shriekPullback q'.hom).obj ((singleFunctor _ 0).obj A))
  have hP : HolonomicPreservation.{w} k := holonomicPreservation
  obtain ⟨I⟩ := nonempty_holonomicInputs hP
  have : ∀ l, SmoothOfRelativeDimension d (toSchemeHom ((i l ≫ openInclusion Z' (V l)) ≫ q')) :=
    fun l => by
      change SmoothOfRelativeDimension _ ((toSchemeHom (i l) ≫ _) ≫ _)
      rw [Category.assoc]
      exact hd l
  exact isZero_homology_sectionsSupport hP I q' D adjJ W (holonomicComplexes_single _ hA)
    (isZero_restrictModules_of_isZeroOn W hAW) _ δ hΔ
    (supportOutside_derivedSupportedSections T (differentialOperatorSheaf Z'.obj) _) d V hV X i
    hrange hover hn

include hG P in
/-- **Concentration of the lift**: for a holonomic module vanishing off the loops of level `N`
the sections of `q^! M` with support on the locus of loop graphs live in degree `-d` alone. -/
theorem isZero_homology_graphSections
    {A : SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient (M + N) k))}
    (hA : IsHolonomicDModule A)
    (hAW : IsZeroOn A ⟨(closure (ρ.loopClosedPoint (M + N) '' {g | ρ.IsBounded N g}))ᶜ,
      isClosed_closure.isOpen_compl⟩)
    {n : ℤ} (hn : n ≠ -jetsDimension k H (2 * M)) :
    haveI := ρ.smooth_latticeAmbient (M + N) k
    IsZero ((homologyFunctor _ n).obj
      ((derivedSupportedSections (graphLocus ρ M (M + N)) (differentialOperatorSheaf _)).obj
        ((shriekPullback (graphLattice ρ M (M + N))).obj ((singleFunctor _ 0).obj A)))) := by
  have := ρ.smooth_latticeAmbient (M + N) k
  have hZ : (graphLocus ρ M (M + N) : Set (graphAmbient ρ M (M + N)).left) =
      loopGraphLocus ρ M N := coe_graphLocus ρ M N
  choose U Y i hgU hic hid hrange hover using fun g : {g : LoopGroup k H k // ρ.IsBounded N g} =>
    exists_graphChart hG P ρ M N g.2
  have hcl := closure_boundedPoints_inter_closedPoints hG P ρ (L := M + N) (N := N) (by omega)
  refine isZero_homology_of_charts (Z := graphAmbient ρ M (M + N))
    (B := ρ.latticeAmbient (M + N) k) (graphVariety ρ M (M + N)).property
    (ambientVariety ρ (M + N)).property (graphLattice ρ M (M + N)) _ _ hA hAW
    (jetsDimension k H (2 * M)) (fun g => (graphLattice ρ M (M + N)).left ⁻¹ᵁ U g)
    (fun p => ?_) Y i hic hid ?_ ?_ hn
  · by_cases hp : p ∈ loopGraphLocus ρ M N
    swap
    · exact Or.inl fun h => hp (hZ.subset h)
    refine Or.inr ?_
    by_contra hno
    simp only [not_exists] at hno
    have hq := graphLattice_mem_closure ρ M N hp
    have : JacobsonSpace (ρ.latticeAmbient (M + N) k).left :=
      LocallyOfFiniteType.jacobsonSpace (ρ.latticeAmbient (M + N) k).hom
    obtain ⟨y, ⟨hyC, hyU⟩, hyc⟩ := nonempty_inter_closedPoints
      (Z := closure (ρ.loopClosedPoint (M + N) '' {g | ρ.IsBounded N g}) ∩
        ((⨆ g, U g : (ρ.latticeAmbient (M + N) k).left.Opens) : Set _)ᶜ)
      ⟨(graphLattice ρ M (M + N)).left p, hq,
        fun h => (Opens.mem_iSup.1 h).elim fun g hg => hno g hg⟩
      (isClosed_closure.inter (⨆ g, U g).2.isClosed_compl).isLocallyClosed
    obtain ⟨g, hg, rfl⟩ := hcl.subset ⟨hyC, hyc⟩
    exact hyU (Opens.mem_iSup.2 ⟨⟨g, hg⟩, hgU ⟨g, hg⟩⟩)
  · intro g p
    by_cases hp : ((graphLattice ρ M (M + N)).left ⁻¹ᵁ U g).ι p ∈ loopGraphLocus ρ M N
    · exact Or.inr (hrange g p hp)
    · exact Or.inl fun h => hp (hZ.subset h)
  · intro g x hx hxW
    exact hx (hZ.ge (hover g x hxW))

end SatakePackage.LanglandsSatake

end
