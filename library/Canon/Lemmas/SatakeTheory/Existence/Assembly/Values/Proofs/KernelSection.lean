import Canon.Lemmas.InfinityCat.FreeSections.Reflection
import Canon.Lemmas.InfinityCat.NerveHoFunctor
import Canon.Lemmas.SatakeTheory.Existence.Eigen.CoendSection
import Canon.Lemmas.SatakeTheory.Existence.Middle.Proofs.ActionFunctor
import Canon.Lemmas.SatakeTheory.Existence.Middle.Proofs.ActionSums
import Canon.Lemmas.SatakeTheory.Existence.Middle.Proofs.MiddleSums

/-!
# Tensoring with a kernel that is a coend over one label

Let a kernel on the middle spaces have over one label the coend of a monoidal functor `E` of two
variables.  Then tensoring with the kernel carries the values of a monoidal functor `r` to the
sheaves on the tuples with a bundle for each class of labels to the coends of the products of `r`
with the values of `E`.

## Main definitions and results

* `InfinityCat.indexFunctor_comp_nerveHoFunctor`: maps through a nerve, on homotopy categories.
* `SatakeTheory.withKernel`: the pair of a sheaf and the kernel.
* `SatakeTheory.exists_isCoendImage_kernelTensor`: the coends.
-/

universe v u v₁ u₁

open CategoryTheory AlgebraicGeometry Simplicial Opposite Limits MonoidalCategory DerivedGeometry
  InfinityCat ClassicalLanglands LanglandsStatement SSet LanglandsSpectral LanglandsTheory
open LanglandsTheory.UnitAssociative (steps)
open SSet.Truncated (HomotopyCategory)
open InfinityCat.SegalFibration (mapHo mapHo_comp)
open InfinityCat.FreeSections (mapHo_id)

noncomputable section

namespace InfinityCat

/-- A map to a nerve followed by a map out of it. -/
theorem indexFunctor_comp_nerveHoFunctor {J : Type u} [Category.{v} J] {X Y : SSet.{max u v}}
    (p : X ⟶ nerve J) (φ : nerve J ⟶ Y) : indexFunctor p ⋙ nerveHoFunctor φ = mapHo (p ≫ φ) := by
  refine HomotopyCategory.functor_ext
    (fun x => congrArg (fun v : (nerve J) _⦋0⦌ => HomotopyCategory.mk (V := (truncation 2).obj Y)
      (φ.app (op ⦋0⦌) v)) (nerveEquiv.symm_apply_apply (p.app _ x))) fun x y e => ?_
  let e' := Edge.ofTruncated e
  refine Eq.trans ?_ (homMk_congr ((nerve.edgeMk (arrowBelow p e')).map φ) ((e'.map p).map φ)
    (congrArg (φ.app (op ⦋0⦌)) (nerveEquiv.symm_apply_apply (p.app _ x)))
    (congrArg (φ.app (op ⦋0⦌)) (nerveEquiv.symm_apply_apply (p.app _ y)).symm)
    (congrArg (φ.app (op ⦋1⦌)) (mk₁_arrowBelow p e')))
  exact congrArg (nerveHoFunctor φ).map (indexFunctor_map p e')

end InfinityCat

namespace SatakeTheory

/-- The components of an equality of functors lie over identities. -/
theorem isHomLift_hom_app_of_eq {𝒜 : Type*} [Category* 𝒜] {𝒳 : Type*} [Category* 𝒳] {𝒮 : Type*}
    [Category* 𝒮] (P : 𝒳 ⥤ 𝒮) {F G : 𝒜 ⥤ 𝒳} (h : F = G) {a : 𝒜} {R : 𝒮} (ha : P.obj (G.obj a) = R) :
    P.IsHomLift (𝟙 R) ((eqToIso h).hom.app a) := by
  subst h
  exact IsHomLift.id ha

section

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  (V : Over (operationTuples X).left) (H : Type u) [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] (τ : PointwiseTensor (moduleFamilyProj k))
  (K : nerve FactorisationOperad.{u + 1} ⟶ middleSheaves k H V)
  (hK : K ≫ middleSheaves.proj k H V = 𝟙 _)

/-- The pair of a sheaf on a space over the tuples and the kernel over its operator. -/
def withKernel :
    spaceSheaves V ⟶ Limits.pullback (spaceSheaves.proj V) (middleSheaves.proj k H V) :=
  pullback.lift (𝟙 _) (spaceSheaves.proj V ≫ K)
    (by rw [Category.id_comp, Category.assoc, hK, Category.comp_id])

omit [CharZero k] in
theorem withKernel_fst : withKernel V H K hK ≫ pullback.fst _ _ = 𝟙 _ :=
  pullback.lift_fst _ _ _

omit [CharZero k] in
theorem withKernel_snd : withKernel V H K hK ≫ pullback.snd _ _ = spaceSheaves.proj V ≫ K :=
  pullback.lift_snd _ _ _

/-- Tensoring with the kernel is the action on it. -/
theorem withKernel_spaceAction :
    withKernel V H K hK ≫ spaceAction V H τ = kernelTensor V H τ K hK := by
  rw [spaceAction, kernelTensor, ← Category.assoc]
  refine congrArg (· ≫ _) (pullback.hom_ext ?_ ?_)
  · simp only [actionPair, kernelPair, withKernel, Category.assoc, pullback.lift_fst,
      pullback.lift_fst_assoc, Category.id_comp]
  · simp only [actionPair, kernelPair, withKernel, Category.assoc, pullback.lift_snd]

/-- Its first member is the sheaf. -/
def withKernelFst :
    mapHo (withKernel V H K hK) ⋙ mapHo (pullback.fst (spaceSheaves.proj V) _) ≅ 𝟭 _ :=
  eqToIso ((mapHo_comp _ _).symm.trans
    ((congrArg mapHo (withKernel_fst V H K hK)).trans (mapHo_id _)))

/-- Its second member is the kernel over the operator of the sheaf. -/
def withKernelSnd :
    mapHo (withKernel V H K hK) ⋙ mapHo (pullback.snd _ (middleSheaves.proj k H V)) ≅
      indexFunctor (spaceSheaves.proj V) ⋙ nerveHoFunctor K :=
  eqToIso ((mapHo_comp _ _).symm.trans ((congrArg mapHo (withKernel_snd V H K hK)).trans
    (indexFunctor_comp_nerveHoFunctor _ _).symm))

omit [CharZero k] in
theorem isHomLift_withKernelFst (a : ((truncation 2).obj (spaceSheaves V)).HomotopyCategory) :
    (indexFunctor (spaceSheaves.proj V)).IsHomLift
      (𝟙 ((indexFunctor (spaceSheaves.proj V)).obj a)) ((withKernelFst V H K hK).hom.app a) :=
  isHomLift_hom_app_of_eq _ _ rfl

omit [CharZero k] in
theorem isHomLift_withKernelSnd (a : ((truncation 2).obj (spaceSheaves V)).HomotopyCategory) :
    (indexFunctor (middleSheaves.proj k H V)).IsHomLift
      (𝟙 ((indexFunctor (spaceSheaves.proj V)).obj a)) ((withKernelSnd V H K hK).hom.app a) :=
  isHomLift_hom_app_of_eq _ _ ((congrArg nerveEquiv (ConcreteCategory.congr_hom
    (NatTrans.congr_app hK (op ⦋0⦌)) _)).trans (nerveEquiv.apply_symm_apply _))

end

/-- The first member of an arrow of pairs is invertible when it is given by an isomorphism. -/
theorem PairOver.HasMaps.isIso {𝒮 𝒳 𝒜 ℬ : Type*} [Category* 𝒮] [Category* 𝒳] [Category* 𝒜]
    [Category* ℬ] {Φ : 𝒳 ⥤ 𝒜} {Ψ : 𝒳 ⥤ ℬ} {A : 𝒜 ⥤ 𝒮} {B : ℬ ⥤ 𝒮} {R S : 𝒮} {a a' : 𝒜} {b b' : ℬ}
    {x : PairOver Φ Ψ A B R a b} {y : PairOver Φ Ψ A B S a' b'} {u : x.obj ⟶ y.obj} {φ : a ⟶ a'}
    {ψ : b ⟶ b'} (hu : x.HasMaps y u φ ψ) [IsIso φ] : IsIso (Φ.map u) := by
  have e : Φ.map u = x.fst.hom ≫ φ ≫ y.fst.inv := by
    rw [← hu.1]
    simp [fstMap]
  rw [e]
  infer_instance

/-- Second members of arrows of pairs form coproducts when they are given by coproducts. -/
theorem PairOver.HasMaps.isFiberSum {𝒮 𝒳 𝒜 ℬ : Type*} [Category* 𝒮] [Category* 𝒳] [Category* 𝒜]
    [Category* ℬ] {Φ : 𝒳 ⥤ 𝒜} {Ψ : 𝒳 ⥤ ℬ} {A : 𝒜 ⥤ 𝒮} {B : ℬ ⥤ 𝒮} {S : 𝒮} {Λ : Type*} {a : Λ → 𝒜}
    {a' : 𝒜} {b : Λ → ℬ} {b' : ℬ} {x : ∀ l, PairOver Φ Ψ A B S (a l) (b l)}
    {y : PairOver Φ Ψ A B S a' b'} {u : ∀ l, (x l).obj ⟶ y.obj} {φ : ∀ l, a l ⟶ a'}
    {ψ : ∀ l, b l ⟶ b'} (hu : ∀ l, (x l).HasMaps y (u l) (φ l) (ψ l)) (h : IsFiberSum B S ψ) :
    IsFiberSum B S fun l => Ψ.map (u l) := by
  have := fun l => (x l).isHomLift_snd
  have := y.isHomLift_snd
  refine h.of_iso (fun l => (x l).snd.symm) y.snd.symm (fun l => IsHomLift.lift_id_inv B S _)
    (IsHomLift.lift_id_inv B S _) fun l => ?_
  rw [← (hu l).2]
  simp [sndMap]

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  (hH : HopfAlgebra.IsReductive k H) (W : Prestack k) (τ : PointwiseTensor (moduleFamilyProj k))
  (K : nerve FactorisationOperad.{u + 1} ⟶ middleSheaves k H (spectralSpace X W))
  (hK : K ≫ middleSheaves.proj k H (spectralSpace X W) = 𝟙 _)
  {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
  {E : OneLabelFunctor (Cᵒᵖ × C) (indexFunctor (middleSheaves.proj k H (spectralSpace X W)))}
  {κ : ∀ U, E.toFunctor.obj (op U, U) ⟶ (nerveHoFunctor K).obj (steps 1)}
  (hκ : IsCoendSection E (nerveHoFunctor K) κ)
  (r : OneLabelFunctor C (indexFunctor (spaceSheaves.proj (spectralSpace X W))))

include hκ in
/-- **Tensoring with a kernel that is a coend over one label** gives coends. -/
theorem exists_isCoendImage_kernelTensor {Λ : Type u} {V : Λ → C}
    (hs : IsFiberSum (indexFunctor (middleSheaves.proj k H (spectralSpace X W))) (steps 1)
      fun l => κ (V l)) :
    ∃ ι, IsCoendImage (M := indexFunctor (middleSheaves.proj k H (spectralSpace X W))) r
      (mapHo (kernelTensor (spectralSpace X W) H τ K hK)) (actionFunctor hH W τ r E) V ι := by
  have := quasicategory_middleSheaves (X := X) hH W
  have := quasicategory_actionPairs (X := X) hH W
  have h := isPullbackFunctor_fibreProduct (spaceSheaves.proj (spectralSpace X W))
    (middleSheaves.proj k H (spectralSpace X W))
  have hP := mapHomotopyCategory_comp_indexFunctor (middleSheaves.proj k H (spectralSpace X W))
    (pullback.snd (spaceSheaves.proj (spectralSpace X W)) (middleSheaves.proj k H _))
  let u := hκ.pairArrow h hP r (withKernelFst _ H K hK) (withKernelSnd _ H K hK)
    (isHomLift_withKernelFst _ H K hK) (isHomLift_withKernelSnd _ H K hK)
  have hs' : ∀ A, KeepsSums (indexFunctor (middleSheaves.proj k H (spectralSpace X W))) fun l =>
      (mapHo (spaceAction (spectralSpace X W) H τ)).map (u A (V l)) := fun A => by
    have hu := fun l => hκ.hasMaps_pairArrow h hP r (withKernelFst _ H K hK)
      (withKernelSnd _ H K hK) (isHomLift_withKernelFst _ H K hK) (isHomLift_withKernelSnd _ H K hK)
        A (V l)
    have h₁ := PairOver.HasMaps.isFiberSum hu hs
    have h₂ : ∀ l, IsIso ((mapHo (pullback.fst (spaceSheaves.proj (spectralSpace X W))
      (middleSheaves.proj k H _))).map (u A (V l))) := fun l => (hu l).isIso
    have hul := fun l => hκ.isHomLift_pairArrow h hP r (withKernelFst _ H K hK)
      (withKernelSnd _ H K hK) (isHomLift_withKernelFst _ H K hK) (isHomLift_withKernelSnd _ H K hK)
        A l
    have : InnerFibration (spaceSheaves.proj (spectralSpace X W)) :=
      (isCoCartesianFibration_spectralSheaves X W).1
    have := (isCoCartesianFibration_middleSheaves (X := X) hH W).1
    refine keepsSums_middleSheaves hH W (fun l => ?_) (isFiberSum_spaceAction_of_snd τ
      (leftFibrations_middleSpace W (leftFibrations_chains (X := X) hH).1) (steps 1)
      (IsHomLift.codomain_eq _ (𝟙 (steps 1)) (u A (𝟙_ C))) (fun l => hul (V l)) h₁)
    have : (mapHo (spaceAction (spectralSpace X W) H τ) ⋙
        indexFunctor (middleSheaves.proj k H (spectralSpace X W))).IsHomLift (𝟙 (steps 1))
          (u A (V l)) := by
      rw [mapHomotopyCategory_comp_indexFunctor, spaceAction_proj]
      exact hul (V l)
    exact isHomLift_map_of_comp (mapHo (spaceAction (spectralSpace X W) H τ)) _ _ (u A (V l))
  rw [← withKernel_spaceAction, mapHo_comp]
  exact ⟨_, hκ.isCoendImage h hP r (withKernelFst _ H K hK) (withKernelSnd _ H K hK)
    (isHomLift_withKernelFst _ H K hK) (isHomLift_withKernelSnd _ H K hK)
    ((mapHomotopyCategory_comp_indexFunctor _ _).trans (congrArg _ (spaceAction_proj _ H τ)))
    (fun _ _ _ x => KeepsTransports.keepsAt (isCoCartesianFibration_actionPairs hH W)
      (spaceAction_proj _ H τ) (fun _ _ he => isCoCartesianEdge_spaceAction hH W τ he) x)
    ((hasTuples_spectralSheaves X W).of_isPullbackFunctor (hasTuples_middleSheaves hH W) h hP)
    (hasTuples_middleSheaves hH W) (hasTuples_middleSheaves hH W).hasStepTuples hs'⟩

end SatakeTheory
