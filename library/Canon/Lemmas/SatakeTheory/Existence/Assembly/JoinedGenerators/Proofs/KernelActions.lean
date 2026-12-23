import Canon.Lemmas.SatakeTheory.Existence.Assembly.JoinedGenerators.FibreRetracts
import Canon.Lemmas.SatakeTheory.Existence.Assembly.JoinedGenerators.Proofs.ColourTensor
import Canon.Lemmas.SatakeTheory.Existence.Assembly.JoinedGenerators.Proofs.SeparateMiddle
import Canon.Lemmas.SatakeTheory.Existence.KernelTensor

/-!
# Products of kernels with the regular representation

Over a tuple with one colour that has separate labels let `x` be the exterior power of the regular
representation of an affine group, a sheaf on the spectral space.  Its product with a kernel only
depends on the pullback of the kernel along the trivial bundles.  If the unit `z` is a direct
summand of `x` and its product with the kernel comes from the local Hecke spaces, then the inclusion
into the product of `x` with the kernel is final.

## Main results

* `SatakeTheory.isFinalFrom_kernelTensor`: final arrows.
* `SatakeTheory.exists_iso_kernelTensor`: products with two kernels.
-/

universe u

open CategoryTheory AlgebraicGeometry Opposite Simplicial MonoidalCategory InfinityCat SSet
  DerivedGeometry DerivedGeometry.Prestack LanglandsStatement ClassicalLanglands
  CartesianMonoidalCategory LanglandsSpectral LanglandsTheory
open Limits (pullback)
open SSet.Truncated (HomotopyCategory)
open InfinityCat.SegalFibration (mapHo mapHo_comp)
open SatakeTheory.LocalHecke (colourIdentity)

noncomputable section

namespace SatakeTheory

variable {k H : Type u} [Field k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]

section Kernel

variable {V : Over (operationTuples X).left} {K : nerve FactorisationOperad.{u + 1} ⟶
  middleSheaves k H V} (hK : K ≫ middleSheaves.proj k H V = 𝟙 _)

/-- The object of a kernel over a tuple. -/
def kernelAt (s : (nerve FactorisationOperad.{u + 1}) _⦋0⦌) :
    (fibre (middleSheaves.proj k H V) s : SSet.{u + 1}) _⦋0⦌ :=
  ⟨K.app _ s, (vertex_mem_fibre_iff _ _ _).2
    (ConcreteCategory.congr_hom (NatTrans.congr_app hK (op ⦋0⦌)) s)⟩

/-- Tensoring with a kernel over a tuple is tensoring with its object. -/
theorem fibreMap_kernelTensor (τ : PointwiseTensor (moduleFamilyProj k))
    (s : (nerve FactorisationOperad.{u + 1}) _⦋0⦌) :
    fibreMap (kernelTensor V H τ K hK) (kernelTensor_proj V H τ K hK) s ≫ Subcomplex.ι _ =
      lift (fibreMap (middleSheaves.fromSpace k H V) (middleSheaves.fromSpace_proj k H V) s)
        (SSet.const (kernelAt hK s)) ≫ fibrePair _ _ s ≫ sheafTensor _ _ τ := by
  have e : (fibre (spaceSheaves.proj V) s).ι ≫ kernelPair V H K hK =
      lift (fibreMap (middleSheaves.fromSpace k H V) (middleSheaves.fromSpace_proj k H V) s)
        (SSet.const (kernelAt hK s)) ≫ fibrePair _ _ s := by
    refine Limits.pullback.hom_ext ?_ ?_
    · rw [kernelPair, fibrePair]
      simp only [Category.assoc, pullback.lift_fst, lift_fst_assoc]
      exact (Subcomplex.lift_ι _ _).symm
    · rw [kernelPair, fibrePair]
      simp only [Category.assoc, pullback.lift_snd, lift_snd_assoc]
      rw [← Category.assoc, fibre_ι_comp, SSet.const_comp, SSet.const_comp]
      rfl
  rw [InfinityCat.fibreMap, Subcomplex.lift_ι, kernelTensor, ← Category.assoc, e, Category.assoc]

end Kernel

variable {W : Prestack k} {π : point k ⟶ W} {R : SheafClasses W} (hR : InducesProducts π R)
  (hA : leftFibrations (lift (automorphicPoints.toOperation k H X)
    (automorphicPoints.toAlgebras k H X)))
  (hM : leftFibrations (lift (middleSpace.toOperation k H (spectralSpace X W))
    (middleSpace.toAlgebras k H (spectralSpace X W))))
  {Y : FactorisationOperad.{u + 1}} {r : Fin Y.index.card} (hr : ∀ r', r' = r)
  (hY : (Y.colour r).cluster = ⊥) {J : Type*} [Fintype J]
  (e : J ≃ labelPresheaf.{u}.obj (op (colourIdentity Y r)))
  [InnerFibration (sheafFamily.proj (automorphicPoints.toOperation k H X)
    (automorphicPoints.toAlgebras k H X))]
  [InnerFibration (middleSheaves.proj k H (spectralSpace X W))]

include hR hA hr hY in
/-- **Exterior powers of the regular representation are induced** along a functor to the sheaves on
the local Hecke spaces, pullback along the trivial bundles. -/
theorem exists_isInducedAlong : ∃ E : sheafColours (colourPrestack hM Y r) ⥤
      ((truncation 2).obj (fibre (sheafFamily.proj (automorphicPoints.toOperation k H X)
        (automorphicPoints.toAlgebras k H X)) (nerveEquiv.symm Y) : SSet.{u + 1})).HomotopyCategory,
    Nonempty (sheavesAt hM Y r ⋙ E ≅ mapHo (InfinityCat.fibreMap
      (middleSheaves.toChains k H (spectralSpace.ofPoint_hom X π))
        (middleSheaves.toChains_proj k H (spectralSpace.ofPoint_hom X π)) (nerveEquiv.symm Y))) ∧
    ∀ C, toSkeleton C =
        ∏ j, pullbackClass (middlePoint hM (colourIdentity Y r) ≫ spectralValue X W (e j)) R →
      IsInducedAlong E C := by
  have := isEquivalence_sheavesAt hA Y r hr
  let ρ := colourIdentity Y r
  let t := trivialPairs hA hM ρ π
  let B := ((truncation 2).obj (fibre (sheafFamily.proj (automorphicPoints.toOperation k H X)
    (automorphicPoints.toAlgebras k H X)) (nerveEquiv.symm Y) : SSet.{u + 1})).HomotopyCategory
  let V : sheafColours (chainsPrestack hA ρ) ⥤ B := (sheavesAt hA Y r).inv
  have : V.IsEquivalence := (sheavesAt hA Y r).isEquivalence_inv
  have h {Z : SSet.{u + 1}} (f : (automorphicPoints k H X).left ⟶ Z) :=
    middleSpace.ofSection_toChains_assoc k H (spectralSpace.ofPoint_hom X π) f
  obtain ⟨i⟩ := nonempty_sheavesAt_pullback hM hA Y r (h _) (h _)
  have key : ∀ C : sheafColours (middlePrestack hM ρ), toSkeleton C =
      ∏ j, pullbackClass (middlePoint hM ρ ≫ spectralValue X W (e j)) R →
        IsInducedAlong (colourPullback t ⋙ V) C := fun C hC =>
    ((isInducedClass_trivialPairs hA hM π hR hY e C hC).comp (B := 𝟙_ _)
      ((isInducedAlong_unit V).of_iso (.refl _)
        (Functor.Monoidal.εIso (colourPullback t)))).of_iso (.refl _) (ρ_ C)
  exact ⟨colourPullback t ⋙ V, ⟨(Functor.associator _ _ _).symm ≪≫
    i.symm.compInverseIso (H := (sheavesAt hA Y r).asEquivalence)⟩, key⟩

variable {K : nerve FactorisationOperad.{u + 1} ⟶ middleSheaves k H (spectralSpace X W)}
  (hK : K ≫ middleSheaves.proj k H (spectralSpace X W) = 𝟙 _)
  (τ : PointwiseTensor (moduleFamilyProj k))

omit [InnerFibration (sheafFamily.proj (automorphicPoints.toOperation k H X)
    (automorphicPoints.toAlgebras k H X))] in
/-- The sheaf at a colour of the pullback to the middle space of one on the spectral space. -/
theorem toSkeleton_sheavesAt_fromSpace (r : Fin Y.index.card) (x) :
    toSkeleton ((sheavesAt hM Y r).obj ((mapHo (InfinityCat.fibreMap
        (middleSheaves.fromSpace k H (spectralSpace X W))
          (middleSheaves.fromSpace_proj k H (spectralSpace X W)) (nerveEquiv.symm Y))).obj x)) =
      pullbackClass (middlePoint hM (colourIdentity Y r))
        (toSkeleton ((sheavesAt (leftFibrations_lift_spectralSpace X W) Y r).obj x)) := by
  obtain ⟨i⟩ := nonempty_sheavesAt_pullback (leftFibrations_lift_spectralSpace X W) hM Y r
    (toSpace_toOperation H (spectralSpace X W)) (toSpace_toAlgebras H (spectralSpace X W))
  exact (CategoryTheory.toSkeleton_eq_toSkeleton_iff.2 ⟨i.app x⟩).trans
    (Tori.toSkeleton_colourPullback _ _)

omit [InnerFibration (sheafFamily.proj (automorphicPoints.toOperation k H X)
    (automorphicPoints.toAlgebras k H X))] in
include hM hr in
/-- **The product of a unit with a kernel** is the kernel. -/
theorem exists_iso_kernelTensor_unit
    {z : (fibre (spaceSheaves.proj (spectralSpace X W)) (nerveEquiv.symm Y) : SSet.{u + 1}) _⦋0⦌}
    (hz : colourClass (leftFibrations_lift_spectralSpace X W) z r = 1) :
    ∃ κ : (nerveHoFunctor K).obj Y ≅
        (mapHo (kernelTensor (spectralSpace X W) H τ K hK)).obj (HomotopyCategory.mk z.1),
      (indexFunctor (middleSheaves.proj k H (spectralSpace X W))).IsHomLift (𝟙 Y) κ.hom := by
  have := isEquivalence_sheavesAt hM Y r hr
  let V := sheavesAt hM Y r
  have : Quasicategory (fibre (spaceSheaves.proj (spectralSpace X W)) (nerveEquiv.symm Y) :
      SSet.{u + 1}) := (isEquivalence_fromFibre (ω := spectralSpace.toOperation X W)
    (a := spectralSpace.toAlgebras X W) Y).1
  obtain ⟨t⟩ := nonempty_sheavesAt_tensor hM Y r τ (fibreMap_kernelTensor hK τ (nerveEquiv.symm Y))
  obtain ⟨i⟩ := CategoryTheory.toSkeleton_eq_toSkeleton_iff.1
    ((toSkeleton_sheavesAt_fromSpace hM r (HomotopyCategory.mk z)).trans
      ((congrArg _ hz).trans (map_one _)))
  let κ := V.preimageIso ((λ_ (V.obj (HomotopyCategory.mk (kernelAt hK _)))).symm ≪≫
    whiskerRightIso i.symm _ ≪≫ (t.app (HomotopyCategory.mk z)).symm)
  exact ⟨(fibreHo (middleSheaves.proj k H (spectralSpace X W)) Y).mapIso κ,
    (isFibreModel_fibreHo Y).isHomLift κ.hom⟩

include hR hA hM hr hY in
/-- Final arrows to the product of a kernel with the exterior power of the regular representation,
in the fibres. -/
theorem bijective_kernelTensor {z x : ((truncation 2).obj (fibre (spaceSheaves.proj
      (spectralSpace X W)) (nerveEquiv.symm Y) : SSet.{u + 1})).HomotopyCategory} (s : Retract z x)
    (hz : toSkeleton ((sheavesAt (leftFibrations_lift_spectralSpace X W) Y r).obj z) = 1)
    (hx : toSkeleton ((sheavesAt (leftFibrations_lift_spectralSpace X W) Y r).obj x) =
      ∏ j, pullbackClass (spectralValue X W (e j)) R) {b}
    (η : (mapHo (InfinityCat.fibreMap (middleSheaves.fromChains k H (spectralSpace X W))
        (middleSheaves.fromChains_proj k H (spectralSpace X W)) (nerveEquiv.symm Y))).obj b ≅
      (mapHo (InfinityCat.fibreMap (kernelTensor (spectralSpace X W) H τ K hK)
        (kernelTensor_proj (spectralSpace X W) H τ K hK) (nerveEquiv.symm Y))).obj z) (c) :
    Function.Bijective fun ψ : c ⟶ b => (mapHo (InfinityCat.fibreMap
        (middleSheaves.fromChains k H (spectralSpace X W))
          (middleSheaves.fromChains_proj k H (spectralSpace X W)) (nerveEquiv.symm Y))).map ψ ≫
      η.hom ≫ (mapHo (InfinityCat.fibreMap (kernelTensor (spectralSpace X W) H τ K hK)
        (kernelTensor_proj (spectralSpace X W) H τ K hK) (nerveEquiv.symm Y))).map s.i := by
  have := isEquivalence_sheavesAt hM Y r hr
  let V := sheavesAt hM Y r
  let F₀ := mapHo (InfinityCat.fibreMap (middleSheaves.fromChains k H (spectralSpace X W))
    (middleSheaves.fromChains_proj k H (spectralSpace X W)) (nerveEquiv.symm Y))
  let T := mapHo (InfinityCat.fibreMap (kernelTensor (spectralSpace X W) H τ K hK)
    (kernelTensor_proj (spectralSpace X W) H τ K hK) (nerveEquiv.symm Y))
  let Q := mapHo (InfinityCat.fibreMap (middleSheaves.fromSpace k H (spectralSpace X W))
    (middleSheaves.fromSpace_proj k H (spectralSpace X W)) (nerveEquiv.symm Y)) ⋙ V
  obtain ⟨E, ⟨i⟩, hE⟩ := exists_isInducedAlong hR hA hM hr hY e
  have : Quasicategory (fibre (spaceSheaves.proj (spectralSpace X W)) (nerveEquiv.symm Y) :
      SSet.{u + 1}) := (isEquivalence_fromFibre (ω := spectralSpace.toOperation X W)
    (a := spectralSpace.toAlgebras X W) Y).1
  obtain ⟨t⟩ := nonempty_sheavesAt_tensor hM Y r τ (fibreMap_kernelTensor hK τ (nerveEquiv.symm Y))
  have h₁ : toSkeleton (Q.obj z) = 1 :=
    (toSkeleton_sheavesAt_fromSpace hM r z).trans ((congrArg _ hz).trans (map_one _))
  have h₂ : toSkeleton (Q.obj x) = ∏ j, pullbackClass (middlePoint hM (colourIdentity Y r) ≫
      spectralValue X W (e j)) R :=
    (toSkeleton_sheavesAt_fromSpace hM r x).trans ((congrArg _ hx).trans ((map_prod _ _ _).trans
      (Finset.prod_congr rfl fun j _ => pullbackClass_pullbackClass _ _ _)))
  have h₀ : InfinityCat.fibreMap (middleSheaves.fromChains k H (spectralSpace X W))
      (middleSheaves.fromChains_proj k H (spectralSpace X W)) (nerveEquiv.symm Y) ≫
        InfinityCat.fibreMap (middleSheaves.toChains k H (spectralSpace.ofPoint_hom X π))
          (middleSheaves.toChains_proj k H (spectralSpace.ofPoint_hom X π)) (nerveEquiv.symm Y) =
      𝟙 _ := (cancel_mono (Subcomplex.ι _)).1 ((Category.assoc _ _ _).trans
    ((congrArg (_ ≫ ·) (Subcomplex.lift_ι _ _)).trans ((Subcomplex.lift_ι_assoc _ _ _).trans
      ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·)
        (middleSheaves.fromChains_toChains k H (spectralSpace.ofPoint_hom X π))).trans
          ((Category.comp_id _).trans (Category.id_comp _).symm))))))
  let F₀E : (F₀ ⋙ V) ⋙ E ≅ 𝟭 _ := Functor.isoWhiskerLeft F₀ i ≪≫ eqToIso
    ((mapHo_comp _ _).symm.trans ((congrArg mapHo h₀).trans
      (congrArg Cat.Hom.toFunctor (hoFunctor.map_id _))))
  let hV : (F₀ ⋙ V).obj b ≅ Q.obj z ⊗ V.obj (HomotopyCategory.mk (kernelAt hK _)) :=
    V.mapIso η ≪≫ t.app z
  have key := (hE (Q.obj x) h₂).bijective_comp F₀E (s.map Q)
    (CategoryTheory.toSkeleton_eq_toSkeleton_iff.1 h₁).some hV c
  refine (Function.Bijective.of_comp_iff' ((t.app x).homToEquiv.bijective.comp
    ((Functor.FullyFaithful.ofFullyFaithful V).map_bijective _ _)) _).1 ?_
  refine (congrArg Function.Bijective (funext fun ψ => ?_)).mp key
  have h {C : Type _} [Category C] {a₁ a₂ a₃ a₄ a₅ a₆ : C} (f : a₁ ⟶ a₂) (g : a₂ ⟶ a₃) (m : a₃ ⟶ a₄)
      (t : a₃ ⟶ a₅) (t' : a₄ ⟶ a₆) (w : a₅ ⟶ a₆) (h : m ≫ t' = t ≫ w) :
      f ≫ (g ≫ t) ≫ w = (f ≫ g ≫ m) ≫ t' := by
    rw [Category.assoc, Category.assoc, Category.assoc, h]
  exact (h (V.map (F₀.map ψ)) (V.map η.hom) (V.map (T.map s.i)) (t.hom.app z) (t.hom.app x) _
    (t.hom.naturality s.i)).trans (congrArg (· ≫ t.hom.app x)
      ((V.map_comp _ _).trans (congrArg (_ ≫ ·) (V.map_comp _ _))).symm)

variable {x : (fibre (spaceSheaves.proj (spectralSpace X W)) (nerveEquiv.symm Y) :
    SSet.{u + 1}) _⦋0⦌} (hx : colourClass (leftFibrations_lift_spectralSpace X W) x r =
    ∏ j, pullbackClass (spectralValue X W (e j)) R)

include hR hA hM hr hY hx

/-- **Final arrows to the product of a kernel with the exterior power of the regular
representation.** -/
theorem isFinalFrom_kernelTensor
    {z : (fibre (spaceSheaves.proj (spectralSpace X W)) (nerveEquiv.symm Y) : SSet.{u + 1}) _⦋0⦌}
    (hz : colourClass (leftFibrations_lift_spectralSpace X W) z r = 1)
    (s : Retract (HomotopyCategory.mk (V := (truncation 2).obj (spaceSheaves (spectralSpace X W)))
      z.1) (HomotopyCategory.mk x.1))
    (hi : (indexFunctor (spaceSheaves.proj (spectralSpace X W))).IsHomLift (𝟙 Y) s.i)
    (hs : (indexFunctor (spaceSheaves.proj (spectralSpace X W))).IsHomLift (𝟙 Y) s.r) {b}
    (η : (mapHo (middleSheaves.fromChains k H (spectralSpace X W))).obj b ≅
      (mapHo (kernelTensor (spectralSpace X W) H τ K hK)).obj (HomotopyCategory.mk z.1))
    (hη : (indexFunctor (middleSheaves.proj k H (spectralSpace X W))).IsHomLift (𝟙 Y) η.hom) :
    IsFinalFrom (indexFunctor (sheafFamily.proj (automorphicPoints.toOperation k H X)
        (automorphicPoints.toAlgebras k H X)))
      (indexFunctor (middleSheaves.proj k H (spectralSpace X W)))
      (mapHo (middleSheaves.fromChains k H (spectralSpace X W))) Y
      (η.hom ≫ (mapHo (kernelTensor (spectralSpace X W) H τ K hK)).map s.i) :=
  have : InnerFibration (spaceSheaves.proj (spectralSpace X W)) :=
    innerFibration_sheafFamily_proj (leftFibrations_lift_spectralSpace X W)
  isFinalFrom_of_fibre (middleSheaves.fromChains_proj k H (spectralSpace X W))
    (kernelTensor_proj (spectralSpace X W) H τ K hK)
    (fun s _ η c => bijective_kernelTensor hR hA hM hr hY e hK τ s hz hx η c) s hi hs η hη

/-- **The product of the exterior power of the regular representation with a kernel** only depends
on the pullback of the kernel along the trivial bundles. -/
theorem exists_iso_kernelTensor {K' : nerve FactorisationOperad.{u + 1} ⟶
      middleSheaves k H (spectralSpace X W)}
    (hK' : K' ≫ middleSheaves.proj k H (spectralSpace X W) = 𝟙 _)
    (h : K ≫ middleSheaves.toChains k H (spectralSpace.ofPoint_hom X π) =
      K' ≫ middleSheaves.toChains k H (spectralSpace.ofPoint_hom X π)) :
    ∃ κ : (mapHo (kernelTensor (spectralSpace X W) H τ K hK)).obj (HomotopyCategory.mk x.1) ≅
        (mapHo (kernelTensor (spectralSpace X W) H τ K' hK')).obj (HomotopyCategory.mk x.1),
      (indexFunctor (middleSheaves.proj k H (spectralSpace X W))).IsHomLift (𝟙 Y) κ.hom := by
  have := isEquivalence_sheavesAt hM Y r hr
  let V := sheavesAt hM Y r
  let s : (nerve FactorisationOperad.{u + 1}) _⦋0⦌ := nerveEquiv.symm Y
  have : Quasicategory (fibre (spaceSheaves.proj (spectralSpace X W)) s : SSet.{u + 1}) :=
    (isEquivalence_fromFibre (ω := spectralSpace.toOperation X W)
      (a := spectralSpace.toAlgebras X W) Y).1
  let C := V.obj ((mapHo (InfinityCat.fibreMap (middleSheaves.fromSpace k H (spectralSpace X W))
    (middleSheaves.fromSpace_proj k H (spectralSpace X W)) s)).obj (HomotopyCategory.mk x))
  obtain ⟨E, ⟨i⟩, hE⟩ := exists_isInducedAlong hR hA hM hr hY e
  obtain ⟨t⟩ := nonempty_sheavesAt_tensor hM Y r τ (fibreMap_kernelTensor hK τ s)
  obtain ⟨t'⟩ := nonempty_sheavesAt_tensor hM Y r τ (fibreMap_kernelTensor hK' τ s)
  have hC : toSkeleton C = ∏ j, pullbackClass (middlePoint hM (colourIdentity Y r) ≫
      spectralValue X W (e j)) R :=
    (toSkeleton_sheavesAt_fromSpace hM r (HomotopyCategory.mk x)).trans ((congrArg _ hx).trans
      ((map_prod _ _ _).trans (Finset.prod_congr rfl fun j _ => pullbackClass_pullbackClass _ _ _)))
  have hv : (InfinityCat.fibreMap (middleSheaves.toChains k H (spectralSpace.ofPoint_hom X π))
        (middleSheaves.toChains_proj k H (spectralSpace.ofPoint_hom X π)) s).app (op ⦋0⦌)
          (kernelAt hK s) =
      (InfinityCat.fibreMap (middleSheaves.toChains k H (spectralSpace.ofPoint_hom X π))
        (middleSheaves.toChains_proj k H (spectralSpace.ofPoint_hom X π)) s).app (op ⦋0⦌)
          (kernelAt hK' s) :=
    have h₀ : (K ≫ middleSheaves.toChains k H (spectralSpace.ofPoint_hom X π)).app (op ⦋0⦌) s =
        (K' ≫ middleSheaves.toChains k H (spectralSpace.ofPoint_hom X π)).app (op ⦋0⦌) s :=
      ConcreteCategory.congr_hom (NatTrans.congr_app h (op ⦋0⦌)) s
    Subtype.ext h₀
  let hκ : E.obj (V.obj (HomotopyCategory.mk (kernelAt hK s))) ≅
      E.obj (V.obj (HomotopyCategory.mk (kernelAt hK' s))) :=
    i.app (HomotopyCategory.mk (kernelAt hK s)) ≪≫ eqToIso (congrArg (fun v =>
      HomotopyCategory.mk (V := (truncation 2).obj (fibre (sheafFamily.proj
        (automorphicPoints.toOperation k H X) (automorphicPoints.toAlgebras k H X)) s :
          SSet.{u + 1})) v) hv) ≪≫ (i.app (HomotopyCategory.mk (kernelAt hK' s))).symm
  obtain ⟨j⟩ := (hE C hC).nonempty_iso hκ
  let κ := V.preimageIso (t.app (HomotopyCategory.mk x) ≪≫ j ≪≫
    (t'.app (HomotopyCategory.mk x)).symm)
  exact ⟨(fibreHo (middleSheaves.proj k H (spectralSpace X W)) Y).mapIso κ,
    (isFibreModel_fibreHo Y).isHomLift κ.hom⟩

end SatakeTheory

end
