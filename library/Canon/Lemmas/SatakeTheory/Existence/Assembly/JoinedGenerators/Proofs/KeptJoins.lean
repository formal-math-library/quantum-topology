import Canon.Lemmas.SatakeTheory.Existence.Assembly.JoinedGenerators.FinalJoins
import Canon.Lemmas.SatakeTheory.Existence.Assembly.JoinedGenerators.Proofs.JoinedClasses
import Canon.Lemmas.SatakeTheory.Existence.Assembly.JoinedGenerators.Proofs.KernelActions
import Canon.Lemmas.SatakeTheory.Existence.Assembly.Proofs.KernelStrata
import Canon.Lemmas.SatakeTheory.Existence.Assembly.Proofs.OneStepKept
import Canon.Lemmas.SatakeTheory.Existence.Assembly.Proofs.RegularValues
import Canon.Lemmas.SatakeTheory.Existence.Assembly.Values.Proofs.ConvolvedGenerators
import Canon.Lemmas.SatakeTheory.Existence.Middle.Proofs.PushedTuples

/-!
# Joins of copies of the regular representation

Over the spaces of tuples with a point of the classifying stack of a connected reductive group for
each class of labels, the regular representation over one step has joins for all colours with
separate labels.  Tensoring with a kernel and pushing forward to the local Hecke spaces keeps them.

For a kernel that comes from the local Hecke spaces the unit, a direct summand of the regular
representation, has a value there, and its inclusion gives final arrows over one step and over the
joins.  For a general kernel the products with the regular representation only depend on the
pullback of the kernel along the trivial bundles, which is also that of a kernel from the local
Hecke spaces.

## Main definitions and results

* `SatakeTheory.KeepsAt.of_isFinalFrom_join`: kept joins from final arrows to isomorphic ones.
* `SatakeTheory.constantKernel`: the kernel from the local Hecke spaces.
* `SatakeTheory.exists_isFinalFrom_joinLabels`: final arrows to joins.
* `SatakeTheory.keepsAt_joinLabels_kernelTensor`: joins are kept.
-/

universe w u

open CategoryTheory AlgebraicGeometry Simplicial Opposite MonoidalCategory DerivedGeometry
  DerivedGeometry.Prestack DerivedGeometry.TrivialTorsors InfinityCat ClassicalLanglands
  LanglandsStatement SSet LanglandsSpectral LanglandsTheory FactorisationOperad
open LanglandsTheory.UnitAssociative (steps)
open SSet.Truncated (HomotopyCategory)
open InfinityCat.SegalFibration (mapHo mapHo_comp mapHo_comp_indexFunctor)

noncomputable section

namespace SatakeTheory

section Formal

variable {𝒳 𝒴 ℳ : Type*} [Category* 𝒳] [Category* 𝒴] [Category* ℳ]
  {P : 𝒳 ⥤ FactorisationOperad.{w}} {Q : 𝒴 ⥤ FactorisationOperad.{w}}
  {M : ℳ ⥤ FactorisationOperad.{w}} {F : 𝒴 ⥤ ℳ} {T : 𝒳 ⥤ ℳ} {n : ℕ}
  {d : FactorisationColour.{w}} {f : steps n ⟶ single d}
  (hQ : HasTuples Q) (hM : HasTuples M) (hF : F ⋙ M = Q) (hT : T ⋙ M = P)
  (hk : ∀ ⦃X Y : FactorisationOperad.{w}⦄ (f : X ⟶ Y) a, KeepsAt Q M F f a)

include hQ hM hF hT hk in
/-- **Kept joins from final arrows to isomorphic ones.** -/
theorem KeepsAt.of_isFinalFrom_join {S : 𝒳 ⥤ 𝒴} (hS : S ⋙ Q = P) {T' : 𝒳 ⥤ ℳ} (hT' : T' ⋙ M = P)
    (σ : S ⋙ F ⟶ T') (hσ : ∀ x, IsFinalFrom Q M F (P.obj x) (σ.app x)) {x x' w : 𝒳}
    (hx : P.obj x = steps n) (κ : T.obj w ≅ T'.obj w) (hκ : M.IsHomLift (𝟙 (steps 1)) κ.hom)
    (m : Fin n → (x ⟶ w)) (hm : ∀ a, P.IsStronglyCocartesian (singleStep a) (m a)) (φ : x ⟶ x')
    (hφ : P.IsStronglyCocartesian f φ)
    (hks : ∀ a : Fin n, KeepsAt P M T (singleStep a) x ∧ KeepsAt P M T' (singleStep a) x)
    (hkf : KeepsAt P M T f x ∧ KeepsAt P M T' f x)
    (h : ∃ (b b' : 𝒴) (γ : b ⟶ b') (c : F.obj b ⟶ T.obj x) (c' : F.obj b' ⟶ T.obj x'),
      Q.IsStronglyCocartesian f γ ∧ IsFinalFrom Q M F (steps n) c ∧
        IsFinalFrom Q M F (single d) c' ∧ F.map γ ≫ c' = c ≫ T.map φ) :
    KeepsAt P Q S f x := by
  obtain ⟨b, b', γ, c, c', hγ, hc, hc', e⟩ := h
  have hTx : M.obj (T.obj x) = steps n := (congrArg (fun G : 𝒳 ⥤ _ => G.obj x) hT).trans hx
  have hTx' : M.obj (T'.obj x) = steps n := (congrArg (fun G : 𝒳 ⥤ _ => G.obj x) hT').trans hx
  obtain ⟨μ, hμ, hμm⟩ := hM.hasStepTuples.exists_iso (fun a => T.map (m a) ≫ κ.hom)
    (fun a => T'.map (m a)) hTx hTx' (fun a => by
      have := (hks a).1 _ (hm a)
      exact isStronglyCocartesian_comp_isIso _ _ _) fun a => (hks a).2 _ (hm a)
  have h₁ := hkf.1 φ hφ
  have h₂ := hkf.2 φ hφ
  have : M.IsStronglyCocartesian f (μ.hom ≫ T'.map φ) := by
    simpa using (inferInstance : M.IsStronglyCocartesian (𝟙 (steps n) ≫ f) (μ.hom ≫ T'.map φ))
  obtain ⟨μ', hμ', hμφ⟩ := Functor.exists_iso_of_isStronglyCocartesian (π := M) (f := f) (T.map φ)
    (μ.hom ≫ T'.map φ)
  exact .of_final hF hk (fun R S f x hx => hQ.hasImages f x hx) hS σ hσ φ (hc.comp_iso μ hμ)
    (hc'.comp_iso μ' hμ') γ (by rw [reassoc_of% e, hμφ, Category.assoc])

end Formal

/-- Only one step goes to a member. -/
theorem goesTo_singleStep {n : ℕ} {a : Fin n} {x x' : HeckeLabel (steps.{w} n)}
    {y : HeckeLabel (steps.{w} 1)} : GoesTo (singleStep a) x y → GoesTo (singleStep a) x' y →
      x.1 = x'.1 := fun ⟨h, _⟩ ⟨h', _⟩ =>
  Subtype.ext ((eq_of_selectSteps_index.{w} h).symm.trans (eq_of_selectSteps_index.{w} h'))

/-- Different labels stay apart when they join to their tuple. -/
theorem goesTo_joinLabels {Y : FactorisationOperad.{w}}
    {x x' : HeckeLabel (steps.{w} (labelCount Y))} {y : HeckeLabel Y} :
    GoesTo (joinLabels Y) x y → GoesTo (joinLabels Y) x' y → x.1 = x'.1 := fun ⟨h, e⟩ ⟨h', e'⟩ =>
  Subtype.ext ((eq_numberOf h x.2).trans ((congrArg (numberOf y.1.1 y.1.2) (e.trans e'.symm)).trans
    (eq_numberOf h' x'.2).symm))

section Constant

variable {k H : Type u} [Field k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom] {W : Prestack k}
  (π : point k ⟶ W) (K : nerve FactorisationOperad.{u + 1} ⟶ middleSheaves k H (spectralSpace X W))

/-- **The kernel from the local Hecke spaces** with the same pullback along the trivial bundles. -/
def constantKernel : nerve FactorisationOperad.{u + 1} ⟶ middleSheaves k H (spectralSpace X W) :=
  (K ≫ middleSheaves.toChains k H (spectralSpace.ofPoint_hom X π)) ≫
    middleSheaves.fromChains k H (spectralSpace X W)

/-- It has the same pullback along the trivial bundles. -/
theorem constantKernel_toChains :
    constantKernel π K ≫ middleSheaves.toChains k H (spectralSpace.ofPoint_hom X π) =
      K ≫ middleSheaves.toChains k H (spectralSpace.ofPoint_hom X π) := by
  rw [constantKernel, Category.assoc, middleSheaves.fromChains_toChains, Category.comp_id]

variable {K}

/-- It is a kernel. -/
theorem constantKernel_proj (hK : K ≫ middleSheaves.proj k H (spectralSpace X W) = 𝟙 _) :
    constantKernel π K ≫ middleSheaves.proj k H (spectralSpace X W) = 𝟙 _ := by
  rw [constantKernel, Category.assoc, middleSheaves.fromChains_proj, Category.assoc,
    middleSheaves.toChains_proj, hK]

end Constant

variable {k H A : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] [CommRing A] [HopfAlgebra k A]
  [Algebra.FiniteType k A] [ConnectedSpace (PrimeSpectrum A)]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  (hH : HopfAlgebra.IsReductive k H) (hA : HopfAlgebra.IsReductive k A) {W : Prestack k}
  {η : classifyingPoints k A ⟶ W.obj} (hη : IsClassifyingStack k A η)
  {T : sheafColours (pointSlice W (η.left.app _ (trivialTorsor k A))) ⥤ sheafColours W}
  (adj : colourPullback (pointSlice.toBase W (η.left.app _ (trivialTorsor k A))) ⊣ T)

include hH in
/-- The kernel from the local Hecke spaces is universal where the given one is. -/
theorem isStronglyCocartesian_constantKernel (π : point k ⟶ W)
    {K : nerve FactorisationOperad.{u + 1} ⟶ middleSheaves k H (spectralSpace X W)}
    {Y Z : FactorisationOperad.{u + 1}} {f : Y ⟶ Z}
    (hf : (indexFunctor (middleSheaves.proj k H (spectralSpace X W))).IsStronglyCocartesian f
      ((nerveHoFunctor K).map f)) :
    (indexFunctor (middleSheaves.proj k H (spectralSpace X W))).IsStronglyCocartesian f
      ((nerveHoFunctor (constantKernel π K)).map f) :=
  keepsAt_fromChainsHo hH W f _ _ (keepsAt_toChainsHo hH (π := π) f _ _ hf)

omit [IsSmoothProjectiveCurve X.hom] in
include hA hη adj in
/-- **The unit is a direct summand of the regular representation** over one step. -/
theorem exists_retract_stepObjects : ∃ (z x : (fibre (spaceSheaves.proj (spectralSpace X W))
      (nerveEquiv.symm (steps 1)) : SSet.{u + 1}) _⦋0⦌),
    colourClass (leftFibrations_lift_spectralSpace X W) z (0 : Fin 1) =
        firstLabelClass X 1 (U := steps 1) (a := (0 : Fin 1)) rfl ∧
      colourClass (leftFibrations_lift_spectralSpace X W) x (0 : Fin 1) =
        firstLabelClass X (toSkeleton (T.obj (𝟙_ _))) (U := steps 1) (a := (0 : Fin 1)) rfl ∧
      Nonempty (Retract (hoObj z) (hoObj x)) := by
  have hV := leftFibrations_lift_spectralSpace X W
  have : InnerFibration (spaceSheaves.proj (spectralSpace X W)) :=
    innerFibration_sheafFamily_proj hV
  obtain ⟨r⟩ := nonempty_retract_trivialTorsor hA hη adj
  obtain ⟨z, hz⟩ := exists_colourClass hV (Y := steps 1) fun a => firstLabelClass X 1 (a := a) rfl
  obtain ⟨x, hx⟩ := exists_colourClass hV (Y := steps 1) fun a =>
    firstLabelClass X (toSkeleton (T.obj (𝟙_ _))) (a := a) rfl
  refine ⟨z, x, hz (0 : Fin 1), hx (0 : Fin 1), nonempty_retract_of_colourClass hV fun a => ?_⟩
  let f := spectralValue X W (stepLabel (U := steps 1) (a := a) rfl)
  obtain ⟨i⟩ := CategoryTheory.toSkeleton_eq_toSkeleton_iff.1
    ((hz a).trans (Tori.toSkeleton_colourPullback f (𝟙_ (sheafColours W))).symm)
  refine ((hx a).trans (Tori.toSkeleton_colourPullback f _).symm).symm ▸
    isRetractOfClass_toSkeleton.2 ⟨(Retract.ofIso i).trans (r.map (colourPullback f))⟩

variable (τ : PointwiseTensor (moduleFamilyProj k))
  {K : nerve FactorisationOperad.{u + 1} ⟶ middleSheaves k H (spectralSpace X W)}
  (hK : K ≫ middleSheaves.proj k H (spectralSpace X W) = 𝟙 _)
  {d : FactorisationColour.{u + 1}} (hd : d.isHecke = true) (hc : d.cluster = ⊥)

section

variable {π : point k ⟶ W} {R : SheafClasses W} (hR : InducesProducts π R)
  (hKs : ∀ {n : ℕ} (a : Fin n), (indexFunctor (middleSheaves.proj k H
    (spectralSpace X W))).IsStronglyCocartesian (singleStep a)
      ((nerveHoFunctor K).map (singleStep a)))
  (hKd : (indexFunctor (middleSheaves.proj k H (spectralSpace X W))).IsStronglyCocartesian
    (joinLabels (single d)) ((nerveHoFunctor K).map (joinLabels (single d))))
  {z w : (fibre (spaceSheaves.proj (spectralSpace X W))
    (nerveEquiv.symm (steps 1)) : SSet.{u + 1}) _⦋0⦌}
  (hz : colourClass (leftFibrations_lift_spectralSpace X W) z (0 : Fin 1) =
    firstLabelClass X 1 (U := steps 1) (a := (0 : Fin 1)) rfl)
  (hw : colourClass (leftFibrations_lift_spectralSpace X W) w (0 : Fin 1) =
    firstLabelClass X R (U := steps 1) (a := (0 : Fin 1)) rfl)
  (r : Retract (hoObj z) (hoObj w))

include hH hR hKs hKd hz hw r hd hc in
/-- **Final arrows to joins of copies of the regular representation**, for a kernel that comes from
the local Hecke spaces over one step. -/
theorem exists_isFinalFrom_joinLabels
    {a₀ : ((truncation 2).obj (localHeckeSheaves k H X)).HomotopyCategory}
    (θ : (mapHo (middleSheaves.fromChains k H (spectralSpace X W))).obj a₀ ≅
      (mapHo (kernelTensor (spectralSpace X W) H τ K hK)).obj (HomotopyCategory.mk z.1))
    (hθ : (indexFunctor (middleSheaves.proj k H (spectralSpace X W))).IsHomLift (𝟙 (steps 1)) θ.hom)
    {x x' : ((truncation 2).obj (spaceSheaves (spectralSpace X W))).HomotopyCategory}
    (m : Fin (labelCount (single d)) → (x ⟶ HomotopyCategory.mk w.1))
    (hm : ∀ a, (indexFunctor (spaceSheaves.proj (spectralSpace X W))).IsStronglyCocartesian
      (singleStep a) (m a)) (φ : x ⟶ x')
    (hφ : (indexFunctor (spaceSheaves.proj (spectralSpace X W))).IsStronglyCocartesian
      (joinLabels (single d)) φ) :
    ∃ (b b' : ((truncation 2).obj (localHeckeSheaves k H X)).HomotopyCategory) (γ : b ⟶ b')
      (c : (mapHo (middleSheaves.fromChains k H (spectralSpace X W))).obj b ⟶
        (mapHo (kernelTensor (spectralSpace X W) H τ K hK)).obj x)
      (c' : (mapHo (middleSheaves.fromChains k H (spectralSpace X W))).obj b' ⟶
        (mapHo (kernelTensor (spectralSpace X W) H τ K hK)).obj x'),
      (indexFunctor (sheafFamily.proj (automorphicPoints.toOperation k H X)
        (automorphicPoints.toAlgebras k H X))).IsStronglyCocartesian (joinLabels (single d)) γ ∧
      IsFinalFrom (indexFunctor (sheafFamily.proj (automorphicPoints.toOperation k H X)
        (automorphicPoints.toAlgebras k H X))) (indexFunctor (middleSheaves.proj k H _))
        (mapHo (middleSheaves.fromChains k H (spectralSpace X W)))
        (steps (labelCount (single d))) c ∧
      IsFinalFrom (indexFunctor (sheafFamily.proj (automorphicPoints.toOperation k H X)
        (automorphicPoints.toAlgebras k H X))) (indexFunctor (middleSheaves.proj k H _))
        (mapHo (middleSheaves.fromChains k H (spectralSpace X W))) (single d) c' ∧
      (mapHo (middleSheaves.fromChains k H (spectralSpace X W))).map γ ≫ c' =
        c ≫ (mapHo (kernelTensor (spectralSpace X W) H τ K hK)).map φ := by
  have hL := (leftFibrations_chains (X := X) hH).1
  have hM := leftFibrations_middleSpace W hL
  have hC := leftFibrations_localPoints hL
  have := quasicategory_middleSheaves (X := X) hH W
  have := (isCoCartesianFibration_localHeckeSheaves (X := X) hH).1
  have := (isCoCartesianFibration_middleSheaves (X := X) hH W).1
  have hp : IsCoCartesianFibration (spaceSheaves.proj (spectralSpace X W)) :=
    isCoCartesianFibration_spectralSheaves X W
  have : InnerFibration (spaceSheaves.proj (spectralSpace X W)) := hp.1
  have hP : HasTuples (indexFunctor (spaceSheaves.proj (spectralSpace X W))) :=
    hasTuples_spectralSheaves X W
  have hu (r' : Fin 1) : r' = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
  let r' := r.map (fibreHo (spaceSheaves.proj (spectralSpace X W)) (steps 1))
  have hi := (isFibreModel_fibreHo (p := spaceSheaves.proj (spectralSpace X W))
    (steps 1)).isHomLift r.i
  have hr := (isFibreModel_fibreHo (p := spaceSheaves.proj (spectralSpace X W))
    (steps 1)).isHomLift r.r
  refine exists_isFinalFrom_join hP (hasTuples_localHeckeSheaves hH) (hasTuples_middleSheaves hH W)
    (fromChainsHo_comp W) ((mapHo_comp_indexFunctor _ _).trans
      (congrArg _ (kernelTensor_proj (spectralSpace X W) H τ K hK)))
    (fun _ _ f a => keepsAt_fromChainsHo hH W f a)
    (fun a => (keepsTransports_kernelTensor hH τ K hK (hKs a)).keepsAt hp
      (kernelTensor_proj _ _ _ _ _))
    ((keepsTransports_kernelTensor hH τ K hK hKd).keepsAt hp (kernelTensor_proj _ _ _ _ _))
    r' hi hr θ hθ (isFinalFrom_kernelTensor hR hC hM (Y := steps 1) (r := (0 : Fin 1)) hu
      cluster_steps_one oneLabelEquiv hK τ (hw.trans (firstLabelClass_eq_prod X R))
      (hz.trans (map_one _)) r' hi hr θ hθ) ?_ m hm
    (IsHomLift.domain_eq (indexFunctor (spaceSheaves.proj (spectralSpace X W)))
      (joinLabels (single d)) φ) φ hφ
  intro y y' s hy hy' hi hr b η hη
  obtain ⟨y, rfl⟩ := exists_fibre_vertex_mk y (IsHomLift.domain_eq
    (indexFunctor (spaceSheaves.proj (spectralSpace X W))) (𝟙 (single d)) s.i)
  obtain ⟨y', rfl⟩ := exists_fibre_vertex_mk y' (IsHomLift.codomain_eq
    (indexFunctor (spaceSheaves.proj (spectralSpace X W))) (𝟙 (single d)) s.i)
  exact isFinalFrom_kernelTensor hR hC hM (Y := single d) (r := (0 : Fin 1)) hu hc
    (stepLabelEquiv hd) hK τ (hy'.colourClass_eq hd hp hP hw) ((hy.colourClass_eq hd hp hP hz).trans
      (Finset.prod_eq_one fun _ _ => map_one _)) s hi hr η hη

end

variable
  (hKu : ∀ {Y Z : FactorisationOperad.{u + 1}} (f : Y ⟶ Z), (∃ c, IsSeparateAt Z c) →
    (∀ {x x' u}, GoesTo f x u → GoesTo f x' u → x.1 = x'.1) →
      (indexFunctor (middleSheaves.proj k H (spectralSpace X W))).IsStronglyCocartesian f
        ((nerveHoFunctor K).map f))
  {G : middleSheaves k H (spectralSpace X W) ⟶ localHeckeSheaves k H X}
  (hG : IsRightAdjointOver (sheafFamily.proj _ _) (middleSheaves.proj k H (spectralSpace X W))
    (middleSheaves.fromChains k H (spectralSpace X W)) G)

include hH hA hη adj hKu hG hd hc

/-- **Joins of copies of the regular representation are kept** by tensoring with a kernel and
pushing forward. -/
theorem keepsAt_joinLabels_kernelTensor
    {x : ((truncation 2).obj (spaceSheaves (spectralSpace X W))).HomotopyCategory}
    (hx : HasStepsIn (indexFunctor (spaceSheaves.proj (spectralSpace X W)))
      (stepObjects X (toSkeleton (T.obj (𝟙_ _)))) (steps (labelCount (single d))) x) :
    KeepsAt (indexFunctor (spaceSheaves.proj (spectralSpace X W)))
      (indexFunctor (sheafFamily.proj (automorphicPoints.toOperation k H X)
        (automorphicPoints.toAlgebras k H X)))
      (mapHo (kernelTensor (spectralSpace X W) H τ K hK ≫ G)) (joinLabels (single d)) x := by
  have hM := leftFibrations_middleSpace W (leftFibrations_chains (X := X) hH).1
  have := quasicategory_localHeckeSheaves (X := X) hH
  have := quasicategory_middleSheaves (X := X) hH W
  have := (isCoCartesianFibration_localHeckeSheaves (X := X) hH).1
  have := (isCoCartesianFibration_middleSheaves (X := X) hH W).1
  have hp : IsCoCartesianFibration (spaceSheaves.proj (spectralSpace X W)) :=
    isCoCartesianFibration_spectralSheaves X W
  have hP : HasTuples (indexFunctor (spaceSheaves.proj (spectralSpace X W))) :=
    hasTuples_spectralSheaves X W
  let P := indexFunctor (spaceSheaves.proj (spectralSpace X W))
  let M := indexFunctor (middleSheaves.proj k H (spectralSpace X W))
  -- the kernel and that from the local Hecke spaces
  obtain ⟨π, hπ⟩ := exists_isTrivialTorsorPoint k _ (isEquivalence_toAnimated (k := k)) η
  have hR := inducesProducts_trivialTorsor hη hπ adj
  have hK' := constantKernel_proj π hK
  have hKs {n : ℕ} (a : Fin n) : M.IsStronglyCocartesian (singleStep a)
      ((nerveHoFunctor K).map (singleStep a)) :=
    hKu _ ⟨(0 : Fin 1), fun _ => Subsingleton.elim (α := Fin 1) _ _, cluster_steps_one⟩
      goesTo_singleStep
  have hKd : M.IsStronglyCocartesian (joinLabels (single d))
      ((nerveHoFunctor K).map (joinLabels (single d))) :=
    hKu _ ⟨(0 : Fin 1), fun _ => Subsingleton.elim (α := Fin 1) _ _, hc⟩ goesTo_joinLabels
  have hs {Y Z : FactorisationOperad.{u + 1}} {f : Y ⟶ Z} (hf : M.IsStronglyCocartesian f
      ((nerveHoFunctor K).map f)) := And.intro
    ((keepsTransports_kernelTensor hH τ _ hK' (isStronglyCocartesian_constantKernel hH π
      hf)).keepsAt hp (kernelTensor_proj _ _ _ _ _) x)
    ((keepsTransports_kernelTensor hH τ K hK hf).keepsAt hp (kernelTensor_proj _ _ _ _ _) x)
  -- the unit and the regular representation over one step
  obtain ⟨z, w, hz, hw, ⟨r⟩⟩ := exists_retract_stepObjects (X := X) hA hη adj
  have hu (r' : Fin 1) : r' = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
  let a₀ := (nerveHoFunctor (K ≫ middleSheaves.toChains k H (spectralSpace.ofPoint_hom X π))).obj
    (steps 1)
  obtain ⟨θ, hθ⟩ : ∃ θ : (mapHo (middleSheaves.fromChains k H (spectralSpace X W))).obj a₀ ≅
      (mapHo (kernelTensor (spectralSpace X W) H τ (constantKernel π K) hK')).obj
        (HomotopyCategory.mk z.1), M.IsHomLift (𝟙 (steps 1)) θ.hom :=
    exists_iso_kernelTensor_unit hM (Y := steps 1) (r := (0 : Fin 1)) hu hK' τ
      (hz.trans (map_one _))
  obtain ⟨κ, hκ⟩ := exists_iso_kernelTensor hR (leftFibrations_localPoints
    (leftFibrations_chains (X := X) hH).1) hM (Y := steps 1) (r := (0 : Fin 1)) hu cluster_steps_one
      oneLabelEquiv hK' τ (hw.trans (firstLabelClass_eq_prod X _)) hK (constantKernel_toChains π K)
  obtain ⟨σ, hσ⟩ := hG.exists_counit
  let S := mapHo (kernelTensor (spectralSpace X W) H τ K hK)
  have hS : mapHo (kernelTensor (spectralSpace X W) H τ K hK) ⋙
      indexFunctor (middleSheaves.proj k H (spectralSpace X W)) =
        indexFunctor (spaceSheaves.proj (spectralSpace X W)) :=
    (mapHo_comp_indexFunctor _ _).trans
      (congrArg _ (kernelTensor_proj (spectralSpace X W) H τ K hK))
  let σ' : (S ⋙ mapHo G) ⋙ fromChainsHo k H X W ⟶ S :=
    { app := fun x => σ.app (S.obj x)
      naturality := fun _ _ f => σ.naturality _ }
  -- the members of the tuple
  rw [mapHo_comp]
  intro x' φ hφ
  have hx₀ := IsHomLift.domain_eq P (joinLabels (single d)) φ
  have hm : ∀ a : Fin (labelCount (single d)), ∃ m : x ⟶ HomotopyCategory.mk w.1,
      P.IsStronglyCocartesian (singleStep a) m := fun a => by
    obtain ⟨v, m, hm⟩ := hP.hasImages (singleStep a) x hx₀
    obtain ⟨i, hi⟩ : ∃ i : v ≅ HomotopyCategory.mk w.1, P.IsHomLift (𝟙 (steps 1)) i.hom :=
      exists_iso_of_stepObjects (hx a ⟨rfl, rfl⟩ m (stepAt_steps.{u + 1} a ⟨rfl, rfl⟩ ▸ hm))
        ⟨w, hw, rfl⟩
    exact ⟨m ≫ i.hom, isStronglyCocartesian_comp_isIso _ _ _⟩
  choose m hm using hm
  refine KeepsAt.of_isFinalFrom_join (hasTuples_localHeckeSheaves hH) (hasTuples_middleSheaves hH W)
    (fromChainsHo_comp W) ((mapHo_comp_indexFunctor _ _).trans
      (congrArg _ (kernelTensor_proj (spectralSpace X W) H τ (constantKernel π K) hK')))
    (fun _ _ f a => keepsAt_fromChainsHo hH W f a) ?_ hS σ' (fun x => ?_) hx₀ κ hκ m hm φ hφ
    (fun a => hs (hKs a)) (hs hKd) (exists_isFinalFrom_joinLabels hH τ hK' hd hc hR
      (fun a => isStronglyCocartesian_constantKernel hH π (hKs a))
      (isStronglyCocartesian_constantKernel hH π hKd) hz hw r θ hθ m hm φ hφ)
    φ hφ
  · rw [Functor.assoc, mapHo_comp_indexFunctor, hG.comp_proj, hS]
  · rw [← hS]
    exact hσ _

end SatakeTheory

end
