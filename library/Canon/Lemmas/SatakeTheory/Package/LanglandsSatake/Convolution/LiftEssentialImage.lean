import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Convolution.GraphChartCover
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Convolution.InvariantLocalForm
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Convolution.LocalHomology
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Graph.LocalProductMaps
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Graph.RightActionSmooth
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Graph.SliceEquivariance
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.InverseImage.PullbackComposition

/-!
# The essential image of the lift to graphs, locally

Over the open of the window of a section of loops the locus of loop graphs is the section
translated by the jets. So a holonomic module on graphs which vanishes off the locus and is
invariant under the jets is there the lift of its inverse image along the section.

## Main results

* `LanglandsSatake.exists_openImmersion_extension`: modules on an open extend.
* `LanglandsSatake.exists_liftEssentialImage`
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry Topology TopologicalSpace DerivedGeometry
  DerivedCategory ClassicalLanglands ClassicalLanglands.ProperComparison LanglandsStatement

open AlgebraicGeometry (LoopGroup ArcGroup JetAlgebra)

open scoped TensorProduct

namespace SatakePackage.LanglandsSatake

open _root_.LanglandsSatake

open SatakePackage

attribute [local instance] zariskiTopologyPoints

section Extension

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {Y B : SmoothVariety k}

/-- **A holonomic module on an open extends to one vanishing where it does.** -/
theorem exists_openImmersion_extension (u : B ⟶ Y) [IsOpenImmersion (toSchemeHom u)]
    {T₀ : SheafOfModules.{u} (differentialOperatorSheaf B.obj)}
    (hT₀ : haveI := B.property.1; IsHolonomicDModule T₀) :
    haveI := Y.property.1
    ∃ T : SheafOfModules.{u} (differentialOperatorSheaf Y.obj), IsHolonomicDModule T ∧
      (∀ W : Y.obj.left.Opens, IsZeroOn T₀ (toSchemeHom u ⁻¹ᵁ W) → IsZeroOn T W) ∧
      Nonempty ((transferBimodule u.hom).sheafTensorOnSheaves.obj T ≅ T₀) := by
  let : ∀ T : Over (Spec (CommRingCat.of k)),
      HasDerivedCategory.{u + 1} (SheafOfModules.{u} (differentialOperatorSheaf T)) :=
    fun _ => HasDerivedCategory.standard _
  have := Y.property.1
  have := B.property.1
  have hP : HolonomicPreservation.{u + 1} k := holonomicPreservation
  obtain ⟨I⟩ := nonempty_holonomicInputs hP
  have := I.operations.isIso_openAdj_counit u
  let A₀ : Hol.{u + 1} B := ⟨_, holonomicComplexes_single B.obj hT₀⟩
  let A : Hol.{u + 1} Y := (hP.holPush u).obj A₀
  let T := (homologyFunctor _ 0).obj A.obj
  have hT : IsHolonomicDModule T := A.property.2 0
  have : IsOpenImmersion u.hom.left := ‹IsOpenImmersion (toSchemeHom u)›
  refine ⟨T, hT, fun W hW => ?_, ?_⟩
  · have hA : I.operations.vanishesOn Y W A :=
      I.operations.vanishesOn_push u
          ((vanishesOn_single_iff I _ A₀ hT₀.isQuasicoherent (Iso.refl _)).2 hW)
    obtain ⟨s⟩ := nonempty_shriekPullback_homology_iso (openInclusion Y W) A 0
    refine (vanishesOn_single_iff I W ⟨_, holonomicComplexes_single Y.obj hT⟩ hT.isQuasicoherent
      (Iso.refl _)).1 (IsZero.of_full_of_faithful_of_isZero (holonomicComplexes _).ι _ ?_)
    exact ((singleFunctor _ 0).map_isZero ((homologyFunctor _ 0).map_isZero
      ((holonomicComplexes _).ι.map_isZero hA))).of_iso s.symm
  · obtain ⟨s⟩ := nonempty_shriekPullback_homology_iso u A 0
    let ε : (hP.holPull u).obj A ≅ A₀ := (asIso (I.operations.openAdj u).counit).app A₀
    let a : (restrictDModules u.hom).mapDerivedCategory.obj ((singleFunctor _ 0).obj T) ≅
        (singleFunctor _ 0).obj ((restrictDModules u.hom).obj T) :=
      ((restrictDModules u.hom).mapDerivedCategorySingleFunctor 0).app T
    exact ⟨(sheafTensorTransferIso u.hom).app T ≪≫ (singleFunctor _ 0).preimageIso
      (a.symm ≪≫
        ((shriekPullbackOpenIso u.hom).app _).symm ≪≫ s.symm ≪≫ (singleFunctor _ 0).mapIso
          ((homologyFunctor _ 0).mapIso ((holonomicComplexes _).ι.mapIso ε) ≪≫
            (singleFunctorCompHomologyFunctorIso _ 0).app T₀))⟩

end Extension

section Translate

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] {ρ : MatrixRealisation k H}
  {a b : ℕ} {R S : Type u} [CommRing R] [CommRing S] [Algebra k R] [Algebra k S] [Algebra R S]
  [IsScalarTower k R S] (D : SliceData ρ a b R)
  (hone : ∀ j, IsUnit (1 : Matrix (ρ.Slots j a) (ρ.Slots j a) R).det)

/-- **The jets move the section of a slice to the slice.** -/
theorem SliceData.point_one_rightJetAction (φ : JetAlgebra k H (2 * a) →ₐ[k] S)
    (x : Spec (CommRingCat.of S) ⟶ (graphAmbient ρ a b ⨯ affineJetScheme k H (2 * a)).left)
    (hx : x ≫ (prod.fst : _ ⟶ graphAmbient ρ a b).left =
      Spec.map (CommRingCat.ofHom (algebraMap R S)) ≫ D.point (fun _ => 1) hone)
    (hφ : x ≫ (prod.snd : graphAmbient ρ a b ⨯ _ ⟶ affineJetScheme k H (2 * a)).left =
      Spec.map (CommRingCat.ofHom φ.toRingHom)) :
    x ≫ (rightJetAction ρ a b).left = D.point (fun j => (ρ.jetMatrix j a).map φ)
      (fun j => SliceData.isUnit_det_map_jetMatrix φ j) := by
  have hm : ∀ j, (1 : Matrix (ρ.Slots j a) (ρ.Slots j a) R).map (algebraMap R S) = 1 :=
    fun j => Matrix.map_one (algebraMap R S) (map_zero _) (map_one _)
  have hone' : ∀ j, IsUnit (1 : Matrix (ρ.Slots j a) (ρ.Slots j a) S).det := fun j => by simp
  have hx' : x ≫ (prod.fst : _ ⟶ graphAmbient ρ a b).left = D.point (fun _ => 1) hone' := by
    rw [hx, D.map_point (fun _ => (1 : Matrix _ _ R)) hone fun j => by rw [hm]; exact hone' j]
    simp only [hm]
  rw [D.point_rightJetAction (fun _ => 1) hone' φ x hx' hφ]
  congr 1
  exact funext fun j => Matrix.mul_one _

omit [Algebra R S] [IsScalarTower k R S] in
/-- The universal case: the slice over `R ⊗ JetAlgebra`. -/
theorem SliceData.point_one_rightJetAction_universal
    (x : Spec (CommRingCat.of (R ⊗[k] JetAlgebra k H (2 * a))) ⟶
      (graphAmbient ρ a b ⨯ affineJetScheme k H (2 * a)).left)
    (hx : x ≫ (prod.fst : _ ⟶ graphAmbient ρ a b).left =
      Spec.map (CommRingCat.ofHom (algebraMap R (R ⊗[k] JetAlgebra k H (2 * a)))) ≫
        D.point (fun _ => 1) hone)
    (hφ : x ≫ (prod.snd : graphAmbient ρ a b ⨯ _ ⟶ affineJetScheme k H (2 * a)).left =
      Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.includeRight :
        JetAlgebra k H (2 * a) →ₐ[k] R ⊗[k] JetAlgebra k H (2 * a)).toRingHom)) :
    x ≫ (rightJetAction ρ a b).left = D.point (fun j => jetSliceMatrix ρ a j R)
      (fun j => isUnit_det_jetSliceMatrix ρ a j R) := by
  unfold jetSliceMatrix
  exact D.point_one_rightJetAction hone _ x hx hφ

end Translate

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [ConnectedSpace (PrimeSpectrum H)] {X : Type u} [AddCommGroup X] [Module.Free ℤ X]
  [Module.Finite ℤ X] (hG : HopfAlgebra.IsReductive k H) (P : HopfAlgebra.BorelTorus k H X)
  (ρ : MatrixRealisation k H) {M N : ℕ}

include hG P in
/-- **The section of a slice, moved by the jets.** -/
theorem exists_equivariantChart {g : LoopGroup k H k} (hg : ρ.IsBounded N g) :
    ∃ (B Y : SmoothVariety k) (u : B ⟶ ambientVariety ρ (M + N))
      (_ : IsOpenImmersion (toSchemeHom u))
      (i : Y ⟶ restrictOpen (graphVariety ρ M (M + N))
        ((graphLattice ρ M (M + N)).left ⁻¹ᵁ (toSchemeHom u).opensRange))
      (π : Y ⟶ B) (σ : B ⟶ graphVariety ρ M (M + N))
      (θ : Y.obj ⟶ graphAmbient ρ M (M + N) ⨯ affineJetScheme k H (2 * M)),
      IsAffineOpen (toSchemeHom u).opensRange ∧
      ρ.loopClosedPoint (M + N) g ∈ (toSchemeHom u).opensRange ∧
      IsClosedImmersion (toSchemeHom i) ∧
      SmoothOfRelativeDimension (jetsDimension k H (2 * M)) (toSchemeHom π) ∧
      toSchemeHom σ ≫ (graphLattice ρ M (M + N)).left = toSchemeHom u ∧
      θ ≫ rightJetAction ρ M (M + N) = (i ≫ openInclusion _ _).hom ∧
      θ ≫ prod.fst = (π ≫ σ).hom ∧
      (i ≫ openInclusion _ _).hom ≫ graphLattice ρ M (M + N) = π.hom ≫ u.hom ∧
      (∀ p : (restrictOpen (graphVariety ρ M (M + N))
          ((graphLattice ρ M (M + N)).left ⁻¹ᵁ (toSchemeHom u).opensRange)).obj.left,
        ((graphLattice ρ M (M + N)).left ⁻¹ᵁ (toSchemeHom u).opensRange).ι p ∈
            loopGraphLocus ρ M N →
          p ∈ Set.range (toSchemeHom i)) ∧
      ∀ x, (graphLattice ρ M (M + N)).left
          (((graphLattice ρ M (M + N)).left ⁻¹ᵁ (toSchemeHom u).opensRange).ι (toSchemeHom i x)) ∈
            closure (ρ.loopClosedPoint (M + N) '' {g | ρ.IsBounded N g}) →
        ((graphLattice ρ M (M + N)).left ⁻¹ᵁ (toSchemeHom u).opensRange).ι (toSchemeHom i x) ∈
          loopGraphLocus ρ M N := by
  classical
  have : Algebra.Smooth k H := hG.1
  obtain ⟨R, _, _, _, _, D, u, hu', i, hu, hpt, hgu, hic, hsm, hi, hpq, hrange, hover⟩ :=
    exists_sliceChart hG P ρ M N hg
  let ι₂ : JetAlgebra k H (2 * M) →ₐ[k] R ⊗[k] JetAlgebra k H (2 * M) :=
    Algebra.TensorProduct.includeRight
  have hone : ∀ j, IsUnit (1 : Matrix (ρ.Slots j M) (ρ.Slots j M) R).det := fun j => by simp
  let σ : parameterVariety k R ⟶ graphVariety ρ M (M + N) :=
    ObjectProperty.homMk (D.pointHom (fun _ => 1) hone)
  have hσ : D.point (fun _ => (1 : Matrix _ _ R)) hone ≫ (graphLattice ρ M (M + N)).left = u := by
    have h := D.point_graphLattice (fun _ => (1 : Matrix _ _ R)) hone
      (fun j p q hp hq => Matrix.one_apply_ne fun h => hq (h ▸ hp))
      (fun j => by rw [Matrix.submatrix_one _ Subtype.val_injective]; simp) u hu hpt
    rwa [show CommRingCat.ofHom (algebraMap R R) = 𝟙 _ from rfl, Spec.map_id,
      Category.id_comp] at h
  let π : parameterVariety k (R ⊗[k] JetAlgebra k H (2 * M)) ⟶ parameterVariety k R :=
    ObjectProperty.homMk (Over.homMk
      (Spec.map (CommRingCat.ofHom (algebraMap R (R ⊗[k] JetAlgebra k H (2 * M))))) (by
      change Spec.map _ ≫ Spec.map _ = Spec.map _
      rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, ← IsScalarTower.algebraMap_eq]))
  let τ : baseOver k (R ⊗[k] JetAlgebra k H (2 * M)) ⟶ affineJetScheme k H (2 * M) :=
    Over.homMk (Spec.map (CommRingCat.ofHom ι₂.toRingHom)) (by
      change Spec.map _ ≫ Spec.map _ = Spec.map _
      rw [← Spec.map_comp]
      congr 1
      ext c
      exact ι₂.commutes c)
  let uB : parameterVariety k R ⟶ ambientVariety ρ (M + N) :=
    ObjectProperty.homMk (Over.homMk u hu)
  let θ : (parameterVariety k (R ⊗[k] JetAlgebra k H (2 * M))).obj ⟶
      graphAmbient ρ M (M + N) ⨯ affineJetScheme k H (2 * M) := prod.lift (π ≫ σ).hom τ
  have h₁ : θ ≫ prod.fst = (π ≫ σ).hom := prod.lift_fst _ _
  have h₂ : θ ≫ prod.snd = τ := prod.lift_snd _ _
  let x : Spec (CommRingCat.of (R ⊗[k] JetAlgebra k H (2 * M))) ⟶
      (graphAmbient ρ M (M + N) ⨯ affineJetScheme k H (2 * M)).left := θ.left
  have hx : x ≫ (prod.fst : _ ⟶ graphAmbient ρ M (M + N)).left =
      Spec.map (CommRingCat.ofHom (algebraMap R (R ⊗[k] JetAlgebra k H (2 * M)))) ≫
        D.point (fun _ => 1) hone := congrArg Over.Hom.left h₁
  have hy : x ≫ (prod.snd : graphAmbient ρ M (M + N) ⨯ _ ⟶ affineJetScheme k H (2 * M)).left =
      Spec.map (CommRingCat.ofHom ι₂.toRingHom) := congrArg Over.Hom.left h₂
  have hr : x ≫ (rightJetAction ρ M (M + N)).left = toSchemeHom i ≫
      ((graphLattice ρ M (M + N)).left ⁻¹ᵁ u.opensRange).ι :=
    (D.point_one_rightJetAction_universal hone x hx hy).trans hi.symm
  have hq : (toSchemeHom i ≫ ((graphLattice ρ M (M + N)).left ⁻¹ᵁ u.opensRange).ι) ≫
      (graphLattice ρ M (M + N)).left = toSchemeHom π ≫ u := (congrArg (· ≫ _) hi).trans hpq
  exact ⟨parameterVariety k R, parameterVariety k (R ⊗[k] JetAlgebra k H (2 * M)), uB, hu', i, π,
    σ, θ, isAffineOpen_opensRange u, hgu, hic, hsm, hσ, Over.OverMorphism.ext hr, h₁,
    Over.OverMorphism.ext hq, hrange, hover⟩

include hG P in
/-- **Invariant modules on the locus are locally lifts**: round the point of every bounded loop
there is an affine open `U` of the window over whose preimage every holonomic module vanishing off
the locus and invariant under the jets is the lift of a module vanishing off the bounded loops. -/
theorem exists_liftEssentialImage {g : LoopGroup k H k} (hg : ρ.IsBounded N g) :
    ∃ U : (ρ.latticeAmbient (M + N) k).left.Opens,
      ρ.loopClosedPoint (M + N) g ∈ U ∧ IsAffineOpen U ∧
      ∀ F : SheafOfModules.{u} (differentialOperatorSheaf (graphAmbient ρ M (M + N))),
        haveI := smooth_graphAmbient ρ M (M + N)
        IsHolonomicDModule F → IsZeroOn F (graphLocus ρ M (M + N)).compl →
        IsInvariantAlong (rightJetAction ρ M (M + N)) prod.fst F →
        haveI := ρ.smooth_latticeAmbient (M + N) k
        ∃ T : SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient (M + N) k)),
          IsHolonomicDModule T ∧
          IsZeroOn T ⟨(closure (ρ.loopClosedPoint (M + N) '' {g | ρ.IsBounded N g}))ᶜ,
            isClosed_closure.isOpen_compl⟩ ∧
          Nonempty ((restrictDModules (openInclusion (graphVariety ρ M (M + N))
              ((graphLattice ρ M (M + N)).left ⁻¹ᵁ U)).hom).obj F ≅
            (restrictDModules (openInclusion (graphVariety ρ M (M + N))
              ((graphLattice ρ M (M + N)).left ⁻¹ᵁ U)).hom).obj
                ((graphLift ρ M (M + N)).obj T)) := by
  have : Algebra.Smooth k H := hG.1
  have := JetAlgebra.smooth k H (2 * M)
  have := smooth_graphAmbient ρ M (M + N)
  have := ρ.smooth_latticeAmbient (M + N) k
  obtain ⟨B, Y, u, _, i, π, σ, θ, haff, hgu, hic, hsm, hσ, hr, hp, hq, hrange, hover⟩ :=
    exists_equivariantChart hG P ρ (M := M) hg
  let Z : SmoothVariety k :=
    ⟨graphAmbient ρ M (M + N), (graphVariety ρ M (M + N)).property⟩
  let J := parameterVariety k (JetAlgebra k H (2 * M))
  let d := jetsDimension k H (2 * M)
  have := smoothOfRelativeDimension_jets hG (2 * M)
  let r : prodVariety Z J ⟶ Z := ObjectProperty.homMk (rightJetAction ρ M (M + N))
  have : SmoothOfRelativeDimension d (toSchemeHom r) :=
    smoothOfRelativeDimension_rightJetAction ρ M (M + N) d
  have : SmoothOfRelativeDimension d (toSchemeHom (prodVarietyFst Z J)) :=
    smoothOfRelativeDimension_prod_fst M d (graphAmbient ρ M (M + N))
  have : SmoothOfRelativeDimension d (toSchemeHom π) := hsm
  refine ⟨(toSchemeHom u).opensRange, hgu, haff, fun F hF hF0 hinv => ?_⟩
  let E := graphLocus ρ M (M + N)
  have hE : (E : Set (graphAmbient ρ M (M + N)).left) = loopGraphLocus ρ M N :=
    coe_graphLocus ρ M N
  let V : Z.obj.left.Opens :=
    (graphLattice ρ M (M + N)).left ⁻¹ᵁ (toSchemeHom u).opensRange
  let i' : Y ⟶ restrictOpen Z V := i
  have : IsClosedImmersion (toSchemeHom i') := hic
  let θ' : Y ⟶ prodVariety Z J := ObjectProperty.homMk θ
  have hrange' : ∀ q, V.ι q ∈ E.compl ∨ q ∈ Set.range (toSchemeHom i') := fun q =>
    (em (V.ι q ∈ loopGraphLocus ρ M N)).symm.imp (fun h hq => h (hE.subset hq)) (hrange q)
  obtain ⟨T₀, hT₀, hzero, ⟨e⟩⟩ := exists_restrict_iso_embeddingImage_transferPullback r
    (prodVarietyFst Z J) V i' π σ θ' d d (ObjectProperty.hom_ext _ hr)
    (ObjectProperty.hom_ext _ hp) hF hinv E.compl hF0 hrange'
  obtain ⟨T, hT, hTzero, ⟨eT⟩⟩ := exists_openImmersion_extension u hT₀
  let W : (ρ.latticeAmbient (M + N) k).left.Opens :=
    ⟨(closure (ρ.loopClosedPoint (M + N) '' {g | ρ.IsBounded N g}))ᶜ,
      isClosed_closure.isOpen_compl⟩
  have hTW : IsZeroOn T W := by
    refine hTzero W fun O hO => hzero _ hF0 O fun x hx hxE => hO hx ?_
    have h := graphLattice_mem_closure ρ M N (hE.subset hxE)
    exact (congrArg (fun f : B.obj.left ⟶ (ρ.latticeAmbient (M + N) k).left => f x ∈
      closure (ρ.loopClosedPoint (M + N) '' {g | ρ.IsBounded N g})) hσ).mp h
  refine ⟨T, hT, hTW, ?_⟩
  have hdim : SmoothOfRelativeDimension d
      ((i' ≫ openInclusion Z V).hom ≫ graphLattice ρ M (M + N)).left := by
    rw [show (i' ≫ openInclusion Z V).hom ≫ graphLattice ρ M (M + N) = π.hom ≫ u.hom from hq]
    exact inferInstanceAs (SmoothOfRelativeDimension (d + 0) (toSchemeHom π ≫ toSchemeHom u))
  have : SmoothOfRelativeDimension (jetsDimension k H (2 * M))
      ((i' ≫ openInclusion ⟨graphAmbient ρ M (M + N), Z.property⟩ V).hom ≫
        graphLattice ρ M (M + N)).left := hdim
  have : IsClosedImmersion (toSchemeHom
      (Y := restrictOpen ⟨graphAmbient ρ M (M + N), Z.property⟩ V) i') := hic
  obtain ⟨eL⟩ := nonempty_restrict_graphLift_iso ρ M (M + N) Z.property
    (ambientVariety ρ (M + N)).property W hT hTW V i' (fun q hq => hrange q (hE.subset hq))
    fun x hx hxW => hx (hE.superset (hover x hxW))
  exact ⟨e ≪≫ ((transferBimoduleLeft i'.hom).embeddingImage.mapIso
    ((transferBimodule π.hom).sheafTensorOnSheaves.mapIso eT.symm ≪≫
      (transferPullbackCompIso π.hom u.hom).app T ≪≫
        (transferPullbackCongr hq).symm.app T)) ≪≫ eL.symm⟩

end SatakePackage.LanglandsSatake

end
