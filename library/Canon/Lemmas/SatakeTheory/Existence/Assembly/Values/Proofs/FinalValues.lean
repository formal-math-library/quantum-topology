import Canon.Lemmas.SatakeTheory.Existence.Assembly.Values.Proofs.KernelSection
import Canon.Lemmas.SatakeTheory.Existence.Assembly.Values.Proofs.KernelUnits
import Canon.Lemmas.SatakeTheory.Existence.Invariants.DualInvariants
import Canon.Lemmas.SatakeTheory.Existence.Invariants.Proofs.InvariantValues
import Canon.Lemmas.SatakeTheory.Existence.Invariants.Proofs.SummandArrows
import Canon.Lemmas.SatakeTheory.Existence.Representations.Proofs.UnitValue
import Canon.Lemmas.SatakeTheory.Existence.RightAdjointOver
import Canon.Lemmas.SatakeTheory.Existence.SpectralPush.Proofs.FullSheaves

/-!
# Tensoring with the kernel and pushing forward

Let `r` give the sheaves of the representations of a reductive group on the tuples with a bundle for
each class of labels, and let `S` be a monoidal functor to the crystals on the local Hecke spaces
over one label.  The kernel of both is the coend of the products of `r U'`, for the dual `U'` of
`U`, with `S U`.  Tensored with the kernel, `r V` has over one label the final arrow from `S V`, as
only the summand of the trivial representation has invariants.  The products of these arrows are
final too.  So the push-forward of `r V` tensored with the kernel is `S V`, and push-forward keeps
the convolutions.

## Main results

* `SatakeTheory.exists_isFinalFrom_kernelTensor_mul`: final arrows with their products.
* `SatakeTheory.exists_isFinalFrom_kernelTensor`: final arrows from the values of `S`.
* `SatakeTheory.exists_iso_pushforward`: the values of the push-forward over one label.
* `SatakeTheory.keepsAt_pushforward_pair`: their convolutions are kept.
-/

universe u

open CategoryTheory AlgebraicGeometry Simplicial Opposite Limits MonoidalCategory DerivedGeometry
  InfinityCat ClassicalLanglands LanglandsStatement SSet LanglandsSpectral LanglandsTheory
open LanglandsTheory.UnitAssociative (steps)
open SSet.Truncated (HomotopyCategory)
open InfinityCat.SegalFibration (mapHo mapHo_comp mapHo_comp_indexFunctor)

noncomputable section

namespace SatakeTheory

/-- Final arrows between isomorphic objects. -/
theorem IsFinalFrom.of_isos {𝒴 ℳ 𝒮 : Type*} [Category* 𝒴] [Category* ℳ] [Category* 𝒮] {Q : 𝒴 ⥤ 𝒮}
    {M : ℳ ⥤ 𝒮} {F : 𝒴 ⥤ ℳ} (hF : F ⋙ M = Q) {s : 𝒮} {a a' : 𝒴} {y y' : ℳ} {c : F.obj a ⟶ y}
    (hc : IsFinalFrom Q M F s c) (i : a' ≅ a) (hi : Q.IsHomLift (𝟙 s) i.hom) (j : y ≅ y')
    (hj : M.IsHomLift (𝟙 s) j.hom) : IsFinalFrom Q M F s (F.map i.hom ≫ c ≫ j.hom) := by
  subst hF
  have hid : ∀ {x y z : ℳ} (f : x ⟶ y) (g : y ⟶ z), M.IsHomLift (𝟙 s) f → M.IsHomLift (𝟙 s) g →
      M.IsHomLift (𝟙 s) (f ≫ g) := fun f g _ _ => by
    simpa using (inferInstance : M.IsHomLift (𝟙 s ≫ 𝟙 s) (f ≫ g))
  have hi' := isHomLift_map_of_comp F M (𝟙 s) i.hom
  have hj' : M.IsHomLift (𝟙 s) j.inv := inferInstance
  refine ⟨hid _ _ hi' (hid _ _ hc.isHomLift hj), fun b d hd => ?_⟩
  obtain ⟨ψ, ⟨hψ, hψd⟩, hu⟩ := hc.existsUnique (d ≫ j.inv) (hid _ _ hd hj')
  have hk : ∀ {x y z : 𝒴} (f : x ⟶ y) (g : y ⟶ z), (F ⋙ M).IsHomLift (𝟙 s) f →
      (F ⋙ M).IsHomLift (𝟙 s) g → (F ⋙ M).IsHomLift (𝟙 s) (f ≫ g) := fun f g _ _ => by
    simpa using (inferInstance : (F ⋙ M).IsHomLift (𝟙 s ≫ 𝟙 s) (f ≫ g))
  refine ⟨ψ ≫ i.inv, ⟨hk _ _ hψ inferInstance, ?_⟩, fun χ ⟨hχ, hχd⟩ => ?_⟩
  · rw [← F.map_comp_assoc, Category.assoc, i.inv_hom_id, Category.comp_id, ← Category.assoc, hψd,
      Category.assoc, j.inv_hom_id, Category.comp_id]
  · rw [Iso.eq_comp_inv]
    refine hu _ ⟨hk _ _ hχ hi, ?_⟩
    rw [F.map_comp, Category.assoc, Iso.eq_comp_inv]
    simpa using hχd

variable {k H A : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] [CommRing A] [HopfAlgebra k A]
  [Algebra.FiniteType k A] [ConnectedSpace (PrimeSpectrum A)]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  (hH : HopfAlgebra.IsReductive k H) (hA : HopfAlgebra.IsReductive k A) {W : Prestack k}
  {η : classifyingPoints k A ⟶ W.obj} (hη : IsClassifyingStack k A η)

include hH hA hη

/-- **Maps between crystals over one label** are the maps between their pullbacks to the middle
spaces. -/
theorem existsUnique_fromChainsHo_map
    {a b : ((truncation 2).obj (localHeckeSheaves k H X)).HomotopyCategory}
    (d : (fromChainsHo k H X W).obj b ⟶ (fromChainsHo k H X W).obj a)
    (hd : (indexFunctor (middleSheaves.proj k H (spectralSpace X W))).IsHomLift (𝟙 (steps 1)) d) :
    ∃! ψ : b ⟶ a, (indexFunctor (sheafFamily.proj (automorphicPoints.toOperation k H X)
      (automorphicPoints.toAlgebras k H X))).IsHomLift (𝟙 (steps 1)) ψ ∧
        (fromChainsHo k H X W).map ψ = d := by
  have := quasicategory_dgAlgebra k
  have hq : IsCoCartesianFamily (moduleFamilyProj k) := isCoCartesianFamily_moduleFamilyProj k
  have ha : (indexFunctor (sheafFamily.proj (automorphicPoints.toOperation k H X)
      (automorphicPoints.toAlgebras k H X))).obj a = steps 1 := by
    rw [← fromChainsHo_comp W]
    exact IsHomLift.codomain_eq (indexFunctor (middleSheaves.proj k H (spectralSpace X W)))
      (𝟙 (steps 1)) d
  have h := isFinalFrom_id_fromChains (leftFibrations_chains (X := X) hH).1
    (isFullyFaithfulPullback_prodSnd (hq := hq) hA hη) (Y := steps 1)
    (inferInstanceAs (Subsingleton (Fin 1))) (0 : Fin 1) (fun _ => Setoid.ext fun i j =>
      ⟨fun _ => Subsingleton.elim (α := Fin 1) i j, fun _ => trivial⟩) ha
  simpa using h.existsUnique d hd

variable [RightRigidCategory (FDComod.{u, u} k A)] (τ : PointwiseTensor (moduleFamilyProj k))
  {S : OneLabelFunctor (FDComod.{u, u} k A) (indexFunctor (sheafFamily.proj
    (automorphicPoints.toOperation k H X) (automorphicPoints.toAlgebras k H X)))}
  {r : OneLabelFunctor (FDComod.{u, u} k A) (indexFunctor (spaceSheaves.proj (spectralSpace X W)))}
  (hr : ∀ V, ∃ O, r.toFunctor.obj V = HomotopyCategory.mk O ∧
    IsGivenAtLabels X η 0 (PowerRepresentation.ofComodule V) O)

include hr

/-- **There is only one map** from a crystal over one label to the values of the kernel at simple
representations other than the trivial one. -/
theorem hom_eq_of_kernelFunctor {V : FDComod.{u, u} k A} [Simple V] (hV : IsEmpty (V ≅ 𝟙_ _))
    (U : FDComod.{u, u} k A) {b : ((truncation 2).obj (localHeckeSheaves k H X)).HomotopyCategory}
    {d d' : (fromChainsHo k H X W).obj b ⟶ (actionFunctor hH W τ r
      (kernelFunctor hH W S τ r)).toFunctor.obj (𝟙_ _, (op V, U))}
    (hd : (indexFunctor (middleSheaves.proj k H (spectralSpace X W))).IsHomLift (𝟙 (steps 1)) d)
    (hd' : (indexFunctor (middleSheaves.proj k H (spectralSpace X W))).IsHomLift (𝟙 (steps 1)) d') :
    d = d' := by
  have : Quasicategory (sheafFamily (spectralSpace.toOperation X W)
    (spectralSpace.toAlgebras X W)) := quasicategory_spaceSheaves W
  obtain ⟨O, hO, e, he⟩ := exists_iso_structureSheaf hη hr (Iso.refl _)
  obtain ⟨i, hi⟩ := hO.exists_iso_actionFunctor hH τ (F := r) (G := kernelFunctor hH W S τ r)
    (V := (𝟙_ _, (op V, U))) e he
  obtain ⟨O', e', hO'⟩ := hr ((opRightDualFunctor _).obj (op V))
  have e₂ : (middleFunctor hH W S).toFunctor.obj U =
      (fromChainsHo k H X W).obj (S.toFunctor.obj U) :=
    Functor.congr_obj (show (middleFunctor hH W S).toFunctor = S.toFunctor ⋙ _ from rfl) U
  have h₂ : (indexFunctor (middleSheaves.proj k H (spectralSpace X W))).IsHomLift (𝟙 (steps 1))
      (eqToIso e₂).hom :=
    IsHomLift.eqToHom_domain_lift_id e₂ (OneLabelFunctor.obj_toFunctor (middleFunctor hH W S) U)
  exact (cancel_mono i.hom).1 (hom_eq_of_isGivenAtLabels hH τ hA hη (eq_zero_of_simple_dual hV) hO'
    (F := r.precomp (hasTuples_spectralSheaves X W) (opRightDualFunctor _))
    (G := middleFunctor hH W S) (V := (op V, U)) (eqToIso e')
    (IsHomLift.eqToHom_domain_lift_id e' (OneLabelFunctor.obj_toFunctor r _)) (eqToIso e₂) h₂
    (isHomLift_comp hd hi (Category.comp_id _).symm)
    (isHomLift_comp hd' hi (Category.comp_id _).symm))

variable (K : nerve FactorisationOperad.{u + 1} ⟶ middleSheaves k H (spectralSpace X W))
  (hK : K ≫ middleSheaves.proj k H (spectralSpace X W) = 𝟙 _)
  {κ : ∀ U, (kernelFunctor hH W S τ r).toFunctor.obj (op U, U) ⟶ (nerveHoFunctor K).obj (steps 1)}
  (hκ : IsCoendSection (kernelFunctor hH W S τ r) (nerveHoFunctor K) κ)
  {Λ : Type u} {V : Λ → FDComod.{u, u} k A} [∀ l, Simple (V l)]
  (hs : IsFiberSum (indexFunctor (middleSheaves.proj k H (spectralSpace X W))) (steps 1)
    fun l => κ (V l))
  {l₀ : Λ} (e₀ : V l₀ ≅ 𝟙_ _) (hne : ∀ l, l ≠ l₀ → IsEmpty (V l ≅ 𝟙_ _))
  (hV : ∀ U : FDComod.{u, u} k A, ∃ (n : ℕ) (s : Fin n → Λ) (j : ∀ i, V (s i) ⟶ U)
    (q : ∀ i, U ⟶ V (s i)), ∑ i, q i ≫ j i = 𝟙 U)
  [Preadditive ((indexFunctor (middleSheaves.proj k H (spectralSpace X W))).Fiber (steps 1))]
  (hG : ∀ U, IsBiadditive (CategoryTheory.Prod.sectR U _ ⋙
    (actionFunctor hH W τ r (kernelFunctor hH W S τ r)).toFiber))

include hκ hs e₀ hne hV hG

/-- **Tensored with the kernel, the values of `r` have final arrows**, as have their products. -/
theorem exists_isFinalFrom_kernelTensor_mul (U U' : FDComod.{u, u} k A) :
    ∃ (c : (fromChainsHo k H X W).obj (S.pair U U') ⟶
        (mapHo (kernelTensor (spectralSpace X W) H τ K hK)).obj (r.pair U U'))
      (c' : (fromChainsHo k H X W).obj (S.toFunctor.obj (U ⊗ U')) ⟶
        (mapHo (kernelTensor (spectralSpace X W) H τ K hK)).obj (r.toFunctor.obj (U ⊗ U'))),
      IsFinalFrom (indexFunctor (sheafFamily.proj (automorphicPoints.toOperation k H X)
        (automorphicPoints.toAlgebras k H X)))
        (indexFunctor (middleSheaves.proj k H (spectralSpace X W))) (fromChainsHo k H X W)
        (steps 2) c ∧
      IsFinalFrom (indexFunctor (sheafFamily.proj (automorphicPoints.toOperation k H X)
        (automorphicPoints.toAlgebras k H X)))
        (indexFunctor (middleSheaves.proj k H (spectralSpace X W))) (fromChainsHo k H X W)
        (steps 1) c' ∧
      (fromChainsHo k H X W).map (S.mul U U') ≫ c' =
        c ≫ (mapHo (kernelTensor (spectralSpace X W) H τ K hK)).map (r.mul U U') := by
  have : Quasicategory (sheafFamily (spectralSpace.toOperation X W)
    (spectralSpace.toAlgebras X W)) := quasicategory_spaceSheaves W
  have : Algebra.Smooth k A := hA.1
  have hr' := fun {V : FDComod.{u, u} k A} (i : V ≅ 𝟙_ _) => exists_iso_structureSheaf hη hr i
  obtain ⟨ι, h⟩ := exists_isCoendImage_kernelTensor hH W τ K hK hκ r hs
  refine IsCoendImage.exists_isFinalFrom_mul (fun U => ?_) (hasTuples_spectralSheaves X W)
    (hasTuples_localHeckeSheaves hH) (hasTuples_middleSheaves hH W)
    ((mapHomotopyCategory_comp_indexFunctor _ _).trans
      (congrArg _ (kernelTensor_proj (spectralSpace X W) H τ K hK)))
    (fromChainsHo_comp W) (fun _ _ => keepsAt_fromChainsHo hH W) h hG hV e₀ S
    (fun U U' _ => exists_iso_actionFunctor_kernelFunctor hH τ hr' U U') (fun U => ?_)
    (fun a b d hd => existsUnique_fromChainsHo_map hH hA hη d hd)
    (fun l hl U b d d' hd hd' => hom_eq_of_kernelFunctor hH hA hη τ hr (hne l hl) U hd hd')
    (fun B L i hi hil hB b d hd => existsUnique_fromChains_summand
      (leftFibrations_chains (X := X) hH).1 (isPerfectArtinStack_of_isClassifyingStack hη)
        (fun D hD φ hφ => hi (𝟙 _) (fun _ => Option.some_ne_none _) hD φ hφ) hil hB hd) U U'
  · have := dualPairing (op U)
    exact ⟨(opRightDualFunctor _).obj (op U), ⟨BraidedCategory.exactPairing_swap U _⟩⟩
  · obtain ⟨O, hO, e, he⟩ := hr' (Iso.refl _)
    obtain ⟨i, hi⟩ := hO.exists_iso_actionFunctor hH τ (F := r) (G := kernelFunctor hH W S τ r)
      (V := (𝟙_ _, (op (𝟙_ _), U))) e he
    obtain ⟨j, hj⟩ := exists_iso_kernelFunctor_unit hH τ (S := S) hr' U
    exact ⟨j ≪≫ i.symm, isHomLift_comp hj (IsHomLift.lift_id_inv _ _ i) (Category.comp_id _).symm⟩

/-- **Tensored with the kernel, the value of `r` has a final arrow from that of `S`.** -/
theorem exists_isFinalFrom_kernelTensor (U : FDComod.{u, u} k A) :
    ∃ c : (fromChainsHo k H X W).obj (S.toFunctor.obj U) ⟶
        (mapHo (kernelTensor (spectralSpace X W) H τ K hK)).obj (r.toFunctor.obj U),
      IsFinalFrom (indexFunctor (sheafFamily.proj (automorphicPoints.toOperation k H X)
        (automorphicPoints.toAlgebras k H X)))
        (indexFunctor (middleSheaves.proj k H (spectralSpace X W))) (fromChainsHo k H X W)
        (steps 1) c := by
  obtain ⟨-, c, -, hc, -⟩ :=
    exists_isFinalFrom_kernelTensor_mul hH hA hη τ hr K hK hκ hs e₀ hne hV hG (𝟙_ _) U
  have hT := (mapHomotopyCategory_comp_indexFunctor _ _).trans
    (congrArg _ (kernelTensor_proj (spectralSpace X W) H τ K hK))
  exact ⟨_, hc.of_isos (fromChainsHo_comp W) (S.toFunctor.mapIso (λ_ U).symm)
    (S.isHomLift_map (λ_ U).inv)
    ((mapHo (kernelTensor (spectralSpace X W) H τ K hK)).mapIso (r.toFunctor.mapIso (λ_ U)))
    (IsCoendImage.isHomLift_map hT _ _ (r.isHomLift_map (λ_ U).hom))⟩

variable {G : middleSheaves k H (spectralSpace X W) ⟶ localHeckeSheaves k H X}
  (hG' : IsRightAdjointOver (sheafFamily.proj _ _) (middleSheaves.proj k H (spectralSpace X W))
    (middleSheaves.fromChains k H (spectralSpace X W)) G)

include hG'

/-- **The values over one label** of tensoring with the kernel and pushing forward. -/
theorem exists_iso_pushforward (U : FDComod.{u, u} k A) :
    ∃ i : S.toFunctor.obj U ≅
        (mapHo (kernelTensor (spectralSpace X W) H τ K hK ≫ G)).obj (r.toFunctor.obj U),
      (indexFunctor (sheafFamily.proj (automorphicPoints.toOperation k H X)
        (automorphicPoints.toAlgebras k H X))).IsHomLift (𝟙 (steps 1)) i.hom := by
  obtain ⟨c, hc⟩ := exists_isFinalFrom_kernelTensor hH hA hη τ hr K hK hκ hs e₀ hne hV hG U
  obtain ⟨σ, hσ⟩ := hG'.exists_counit
  rw [mapHo_comp]
  have hcl := hc.isHomLift
  have h := hσ ((mapHo (kernelTensor (spectralSpace X W) H τ K hK)).obj (r.toFunctor.obj U))
  rw [IsHomLift.codomain_eq (indexFunctor (middleSheaves.proj k H (spectralSpace X W)))
    (𝟙 (steps 1)) c] at h
  obtain ⟨i, hi, -⟩ := hc.exists_iso h
  exact ⟨i, hi⟩

/-- **Convolutions over one label are kept** by tensoring with the kernel and pushing forward. -/
theorem keepsAt_pushforward_pair (U U' : FDComod.{u, u} k A) :
    KeepsAt (indexFunctor (spaceSheaves.proj (spectralSpace X W)))
      (indexFunctor (sheafFamily.proj (automorphicPoints.toOperation k H X)
        (automorphicPoints.toAlgebras k H X)))
      (mapHo (kernelTensor (spectralSpace X W) H τ K hK ≫ G)) (convolveSteps 1) (r.pair U U') := by
  obtain ⟨c, c', hc, hc', h⟩ :=
    exists_isFinalFrom_kernelTensor_mul hH hA hη τ hr K hK hκ hs e₀ hne hV hG U U'
  obtain ⟨σ, hσ⟩ := hG'.exists_counit
  have hT : mapHo (kernelTensor (spectralSpace X W) H τ K hK) ⋙
      indexFunctor (middleSheaves.proj k H (spectralSpace X W)) =
        indexFunctor (spaceSheaves.proj (spectralSpace X W)) :=
    (mapHo_comp_indexFunctor _ _).trans
      (congrArg _ (kernelTensor_proj (spectralSpace X W) H τ K hK))
  have := quasicategory_localHeckeSheaves (X := X) hH
  rw [mapHo_comp]
  let σ' : (mapHo (kernelTensor (spectralSpace X W) H τ K hK) ⋙ mapHo G) ⋙ fromChainsHo k H X W ⟶
      mapHo (kernelTensor (spectralSpace X W) H τ K hK) :=
    { app := fun x => σ.app ((mapHo (kernelTensor (spectralSpace X W) H τ K hK)).obj x)
      naturality := fun _ _ f => σ.naturality _ }
  refine KeepsAt.of_final (fromChainsHo_comp W) (fun _ _ f a => keepsAt_fromChainsHo hH W f a)
    (hasLifts_indexFunctor (isCoCartesianFibration_localHeckeSheaves hH)) ?_ σ' (fun x => ?_)
    (r.mul U U') hc hc' (S.mul U U') h
  · rw [Functor.assoc, mapHo_comp_indexFunctor, hG'.comp_proj, hT]
  · rw [← hT]
    exact hσ _

end SatakeTheory
