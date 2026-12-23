import Canon.Lemmas.LanglandsTheory.DetRatio.Exists
import Canon.Lemmas.MainEquivalence.DirectImage.Proofs.CompositeImages
import Canon.Lemmas.MainEquivalence.DirectImage.Proofs.FixedPushforward
import Canon.Lemmas.MainEquivalence.Families.Proofs.LinearShifts
import Canon.Lemmas.MainEquivalence.FiniteAction.Proofs.ConnectiveCones
import Canon.Lemmas.MainEquivalence.FiniteAction.Proofs.FamilyCharts
import Canon.Lemmas.MainEquivalence.FiniteAction.Proofs.PoleIdeal
import Canon.Lemmas.MainEquivalence.Separated.Proofs.IrreducibleGraph
import Canon.Lemmas.MainEquivalence.Slice.Proofs.SliceCodirection
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Convolution.Proofs.FramedStructure

/-!
# Cones of moves of slice families

The multiplicative group moves a slice family over the affine scheme `S₀` of its parameters. Let `N`
be the cone of `φ - 1` on the direct image of the functions on the family in `S₀ × LS`, where `φ` is
the move by a scalar of infinite order. The functions that `φ` fixes are finite over the charts of a
stack of connections with poles, so the direct image of `N` there has a dual. So the value at `N` of
the left adjoint of the Langlands functor is finite on charts, over the parameters and the
differential operators. It does not vary along the curve, as the value at the family does not.

## Main results

* `SatakeTheory.MainEquivalence.HasNoCodirectionFor.of_functor`: cones in a category on which an
  algebra acts.
* `SatakeTheory.MainEquivalence.hasNoCodirection_of_sliceCone`: the value at `N` does not vary along
  the curve.
* `SatakeTheory.MainEquivalence.hasFiniteCharts_of_sliceCone`: it is finite on charts.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry Simplicial Opposite SSet InfinityCat DerivedGeometry
  LanglandsStatement LanglandsTheory ClassicalLanglands HopfAlgebra MonoidalCategory LanglandsSpectral
  LanglandsSpectral.RankOne DerivedGeometry.Prestack Pretriangulated MainEquivalence
  SatakeTheory.HeckeKernel
open LanglandsTheory.RanTuples (Labels)
open SatakeTheory.CoarseFunctor hiding unitObject
open SatakeTheory.CoarseFunctor.Joint (HasFiniteCharts)

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
  [∀ (R : Type u) [CommRing R] [Algebra k R],
    HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {H : Type u} [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  [ConnectedSpace (PrimeSpectrum H)]
  {Hd : Type u} [CommRing Hd] [HopfAlgebra k Hd]
  {BG : Prestack k} {η : classifyingPoints k Hd ⟶ BG.obj}
  {L : StackLine (bunStack X (hopfGroup k H))}
  {S : representationFamily X BG ⟶ (automorphicFamily k H X : SSet.{u + 1})}

section

variable {b : (QCoh (spreadPrestack X BG (Labels.{u} 0)) : SSet.{u + 1}) ⊗
    (halfTwisted L : SSet.{u + 1}) ⟶ halfTwistedProd L (pointsStack X (Labels.{u} 0))}
  {χ : RatioFamily.{u, u + 1} L} {hχ : IsDetRatio χ}
  {hS : PreservesValuesAndColimits (representationFamily.proj X BG)
    (automorphicFamily.proj k H X) S}
  {hC : leftFibrations (nerveMap (HeckeChain.toBase χ hχ))}
  {A : Type u} [CommRing A] [Algebra k A] [IsNoetherianRing A]
  {C : Type*} [Category* C] [Preadditive C] [CategoryTheory.Linear k C] [Limits.HasZeroObject C]
  [HasShift C ℤ] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]

/-- **Cones of maps in a category on which an algebra acts**: their values do not vary along the
curve if those of the source and the target do not. -/
theorem HasNoCodirectionFor.of_functor (hG : HopfAlgebra.IsReductive k H)
    (hb : IsColourValue hS hC b) (P : C ⥤ StableHomotopy (isStableCategory_halfTwisted L))
    [P.CommShift ℤ] [P.IsTriangulated] (φ : A →ₐ[k] CatCenter C)
    (hφ : ∀ (a : A) (M : C), (φ a).app (M⟦(1 : ℤ)⟧) = (shiftFunctor C (1 : ℤ)).map ((φ a).app M))
    {T : Triangle C} (hT : T ∈ distTriang C)
    (α : ∀ M, A →ₐ[k] End ((ofHalfTwisted L).obj (P.obj M)))
    (hα : ∀ M a, α M a = (ofHalfTwisted L).map (P.map ((φ a).app M)))
    (h₁ : HasNoCodirectionFor η b (α T.obj₁)) (h₂ : HasNoCodirectionFor η b (α T.obj₂)) :
    HasNoCodirectionFor η b (α T.obj₃) := by
  let κ := (P.commShiftIso (1 : ℤ)).app T.obj₁
  let α₁ := (((ofHalfTwisted L).mapIso κ).conjAlgHom k).comp (α (T.obj₁⟦(1 : ℤ)⟧))
  have h (a : A) : P.map ((φ a).app (T.obj₁⟦(1 : ℤ)⟧)) ≫ κ.hom =
      κ.hom ≫ (P.map ((φ a).app T.obj₁))⟦(1 : ℤ)⟧' := by
    rw [hφ]
    exact (P.commShiftIso (1 : ℤ)).hom.naturality _
  have hα₁ (a : A) : α₁ a = (ofHalfTwisted L).map ((P.map ((φ a).app T.obj₁))⟦(1 : ℤ)⟧' ) := by
    change (ofHalfTwisted L).map κ.inv ≫ α _ a ≫ (ofHalfTwisted L).map κ.hom = _
    rw [hα, ← Functor.map_comp, ← Functor.map_comp, h, Iso.inv_hom_id_assoc]
  have h₃ : HasNoCodirectionFor η b α₁ := HasNoCodirectionFor.shift hG hb h₁ fun a f hf =>
    (hα₁ a).trans <| congrArg (fun f => (ofHalfTwisted L).map (f⟦(1 : ℤ)⟧' ))
      ((ofHalfTwisted L).map_injective (hf.trans (hα _ a)).symm)
  refine fun {V c} => HasNoCodirectionFor.of_distTriang hG hb
    (rot_of_distTriang _ (P.map_distinguished _ hT)) (fun a => ?_) (fun a => ?_) h₂ h₃
  · change α T.obj₂ a ≫ (ofHalfTwisted L).map (P.map T.mor₂) =
      (ofHalfTwisted L).map (P.map T.mor₂) ≫ α T.obj₃ a
    rw [hα, hα, ← Functor.map_comp, ← Functor.map_comp, ← Functor.map_comp, ← Functor.map_comp]
    exact congrArg (fun f => (ofHalfTwisted L).map (P.map f)) ((φ a).naturality T.mor₂).symm
  · change α T.obj₃ a ≫ (ofHalfTwisted L).map (P.map T.mor₃ ≫ κ.hom) =
      (ofHalfTwisted L).map (P.map T.mor₃ ≫ κ.hom) ≫ α₁ a
    rw [hα, hα₁, ← Functor.map_comp, ← Functor.map_comp, Category.assoc, ← h, ← P.map_comp_assoc,
      ← P.map_comp_assoc]
    exact congrArg (fun f => (ofHalfTwisted L).map (P.map f ≫ κ.hom))
      ((φ a).naturality T.mor₃).symm

end

attribute [local instance] preadditiveColours hasShiftColours hasZeroObjectColours
  additiveShiftColours pretriangulatedColours monoidalPreadditiveColours commShiftPullback
  isTriangulated_pullbackColourMap isTriangulatedColours hasCoproductsColours linearColours
  monoidalLinearColours linear_pullbackColourMap commShiftToColours isTriangulated_toColours

variable {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  [ConnectedSpace (PrimeSpectrum Hd)]
  (hG : HopfAlgebra.IsReductive k H) {P : HopfAlgebra.BorelTorus k H Λ}
  (hGd : HopfAlgebra.IsReductive k Hd) {Pd : HopfAlgebra.BorelTorus k Hd (Module.Dual ℤ Λ)}
  (hη : IsClassifyingStack k Hd η) (hL : IsDetLine L) (hS : IsSatakeMap P Pd η S)
  {coeff : (halfTwisted L : SSet.{u + 1}) ⟶ Prestack.QCoh (Prestack.point k)}
  {c : (halfTwisted L : SSet.{u + 1}) ⟶ Prestack.QCoh (localSystems X BG)}
  (hc : SSet.PreservesSmallColimits.{u} c) (hc' : HasLanglandsLaws η S coeff c)
  {e : StableHomotopy (isStableCategory_qcoh (localSystems X BG)) ⥤
    StableHomotopy (isStableCategory_halfTwisted L)}
  (adj : e ⊣ StableHomotopy.map (isStableCategory_halfTwisted L)
    (isStableCategory_qcoh (localSystems X BG)) c)
  [Quasicategory (DGAlgebra k)] {hm : IsCoCartesianFamily (moduleFamilyProj k)}
  {f : Over.mk (nerveMap (localSystemAlgebras X Hd) ≫ animatedAlgebras.ofAlgebraFunctor k) ⟶
    (localSystems X BG).obj}
  {S₀ : Prestack k} {x₀ : DiscretePoint S₀.proj} (hx₀ : IsStronglyInitial x₀.pt)
  {s : x₀.R} (Y : SliceFamily Hd X s)
  {v : (Prestack.prod S₀ (localSystems X BG)).points _⦋0⦌}
  (hv : (Hom.points (Prestack.prod.snd S₀ (localSystems X BG))).app _ v =
    (localSystemPoint f Y.family).pt)
  {a : Edge x₀.pt ((Hom.points (Prestack.prod.fst S₀ (localSystems X BG))).app _ v)}
  (ha : S₀.proj.app _ a.edge = (discreteEdge (CommAlgCat.ofHom Y.param)).edge)
  {G : ColoursQCoh hm (pointSlice _ v) ⥤ ColoursQCoh hm (Prestack.prod S₀ (localSystems X BG))}
  (adjG : pullbackColourMap hm (pointSlice.toBase _ v) ⊣ G)
  {F : ColoursQCoh hm (Prestack.prod S₀ (localSystems X BG)) ⥤ ColoursQCoh hm (localSystems X BG)}
  (adjF : pullbackColourMap hm (Prestack.prod.snd S₀ (localSystems X BG)) ⊣ F)
  {ρ : x₀.R →ₐ[k] End (𝟙_ (ColoursQCoh hm S₀))} (hρ : Function.Surjective ρ)
  {h : pointSlice _ v ⟶ pointSlice _ v} (w : h ≫ pointSlice.toBase _ v = pointSlice.toBase _ v)
  {N : ColoursQCoh hm (Prestack.prod S₀ (localSystems X BG))} {p : G.obj (𝟙_ _) ⟶ N}
  {d : N ⟶ (G.obj (𝟙_ _))⟦(1 : ℤ)⟧}
  (hN : Triangle.mk (directImageMap adjG adjG h w - 𝟙 _) p d ∈ distTriang _)
  {β : x₀.R →ₐ[k] End ((ofHalfTwisted L).obj (e.obj ((toColours hm _).inv.obj (F.obj N))))}
  (hβ : ∀ r, β r = (ofHalfTwisted L).map
    (e.map ((toColours hm _).inv.map (F.map ((fstAction ρ _ r).app N)))))

include hG hGd hη hL hS hc hc' adj hx₀ hv ha hρ adjF hN hβ

/-- **The value at the cone** does not vary along the curve. -/
theorem hasNoCodirection_of_sliceCone [IsNoetherianRing x₀.R] : HasNoCodirection η S β := by
  let aE : toColours hm (localSystems X BG) ⊣ (toColours hm (localSystems X BG)).inv :=
    (toColours hm (localSystems X BG)).asEquivalence.toAdjunction
  let := aE.rightAdjointCommShift ℤ
  have := aE.commShift_of_leftAdjoint ℤ
  have := aE.isTriangulated_rightAdjoint
  let := adjF.rightAdjointCommShift ℤ
  have := adjF.commShift_of_leftAdjoint ℤ
  have := adjF.isTriangulated_rightAdjoint
  obtain ⟨_, _⟩ := StableHomotopy.exists_isTriangulated_map (hC := isStableCategory_halfTwisted L)
    (hD := isStableCategory_qcoh (localSystems X BG)) hc
  let := adj.leftAdjointCommShift ℤ
  have := adj.commShift_of_rightAdjoint ℤ
  have := adj.isTriangulated_leftAdjoint
  have : F.Linear k := adjF.linear_rightAdjoint
  have : (toColours hm (localSystems X BG)).inv.Linear k := aE.linear_rightAdjoint
  have := linear_leftAdjoint_of_hasLanglandsLaws hG hGd hη hL hS hc' adj
  let p₀ := F ⋙ (toColours hm (localSystems X BG)).inv
  let β₀ (M) : x₀.R →ₐ[k] End ((ofHalfTwisted L).obj ((p₀ ⋙ e).obj M)) :=
    ((p₀ ⋙ e ⋙ ofHalfTwisted L).mapEndAlgHom M).comp ((CatCenter.toEnd M).comp (fstAction ρ _))
  obtain rfl : β = β₀ N := AlgHom.ext hβ
  obtain ⟨χ, hχ⟩ := exists_isDetRatio.{u, u + 1} hG hL
  obtain ⟨hL', hC⟩ := leftFibrations_chains (X := X) hG
  obtain ⟨b, hb⟩ := exists_isColourValue hS.1 (hC L χ hχ) (L := L) hL'
    (Hecke.isCoCartesianFibration_globalAutomorphicFamily_of_reductive hG χ hχ) 0
  have hE : HasNoCodirectionFor η b (β₀ (G.obj (𝟙_ _))) := hasNoCodirection_of_sliceFamily hG hGd
    hη hL hS hc hc' adj f hx₀ Y hv ha adjG adjF hρ (fun _ => rfl) hb
  exact ⟨χ, hχ, hS.1, hC L χ hχ, b, hb, HasNoCodirectionFor.of_functor hG hb (p₀ ⋙ e)
    (fstAction ρ _) (fun _ M => (map_unitScalar_shift _ M 1).symm) hN β₀ (fun _ _ => rfl) hE hE⟩

/-- **The value at the cone** is finite on charts. -/
theorem hasFiniteCharts_of_sliceCone [Algebra.FiniteType k Hd] (hf : IsLocalSystemDictionary η f)
    [Algebra.Smooth k x₀.R] [Algebra.Smooth k Y.family.toBunPoint.algebra] {b₀ : ℤ}
    (hb₀ : ∀ E, connectiveHo (localSystems X BG) E → (halfTwistedTStructure hG L).le b₀ (e.obj E))
    {g : Multiplicative (ULift.{u} ℤ) →* Y.family.toBunPoint.algebra} {c₀ : k}
    (hg : g (.ofAdd ⟨1⟩) = algebraMap k _ c₀) (hc₀ : ∀ n : ℕ, 0 < n → c₀ ^ n ≠ 1)
    {γ : Edge v v} (hγ : (Hom.points (Prestack.prod.snd S₀ (localSystems X BG))).app _ γ.edge =
      f.left.app (op ⦋1⦌) (ComposableArrows.mk₁ (ObjectProperty.homMk (Y.move g (𝟙 _)) :
        (⟨Y.family, trivial⟩ : ObjectProperty.FullSubcategory _) ⟶ ⟨Y.family, trivial⟩)))
    (hh : (Hom.points h).app _ (pointSlice.identityPoint _ v) = altSlice.edgeVertex v γ) :
    HasFiniteCharts β := by
  have : Algebra.Smooth k Hd := hGd.1
  obtain ⟨R, hR, ι, u, h', hY, hs, ha', I, hI, hIc, hId⟩ :=
    exists_poleModel_isUnitFibre (X := X) hη hGd hm
  obtain ⟨_, _⟩ := StableHomotopy.exists_isTriangulated_map (hC := isStableCategory_halfTwisted L)
    (hD := isStableCategory_qcoh (localSystems X BG)) hc
  have := FurtherTheory.StableHomotopy.preservesCoproducts.{u, u + 1}
    (hC := isStableCategory_halfTwisted L) (hD := isStableCategory_qcoh (localSystems X BG))
    (isCocomplete_halfTwisted L) hc
  have := adj.left_adjoint_additive
  have := linear_leftAdjoint_of_hasLanglandsLaws hG hGd hη hL hS hc' adj
  have : (e ⋙ ofHalfTwisted L).Linear k := inferInstance
  obtain ⟨y₀, hy₀⟩ :=
    exists_isStronglyInitial_dgPoints_of_point (isEquivalence_toAnimated k) ⟨_, hx₀⟩
  have hS₀ : IsPerfectArtinStack S₀ := isPerfectArtinStack_of_isStronglyInitial hy₀
  obtain ⟨K, ⟨adjK⟩⟩ := (isLeftAdjoint_pullbackColourMap (hm := hm)
    (isAffineMorphism_idProdMap ha' S₀)).exists_rightAdjoint
  let := adjK.rightAdjointCommShift ℤ
  have := adjK.commShift_of_leftAdjoint ℤ
  have := adjK.isTriangulated_rightAdjoint
  have hT : Triangle.mk (K.map (directImageMap adjG adjG h w - 𝟙 _)) (K.map p)
    (K.map d ≫ (K.commShiftIso (1 : ℤ)).hom.app _) ∈ distTriang _ := K.map_distinguished _ hN
  have hW := isPerfectArtinStack_prod hS₀ (isPerfectArtinStack_localSystems (X := X) hGd hη)
  have hE : isConnective hm _ (K.obj (G.obj (𝟙_ _))) :=
    isConnective_pushforward (isAffineMorphism_idProdMap ha' S₀) adjK <|
      isConnective_pushforward (isAffineMorphism_forget_points (isEquivalence_toAnimated k)
        hW.1.2.1 v) adjG (isConnective_unit _)
  refine hasFiniteCharts_of_exactPairing hG hy₀
    (fun n hn => subsingleton_unit_shift_hom_unit hx₀ x₀.over hn) hρ adjF hY
      (isPerfectArtinStack_localSystems hGd hη) ha' hI hIc hId adj hb₀ adjK
        (isConnective_of_distTriang hT hE hE) ?_ β hβ
  have hV := isPerfectArtinStack_prod hS₀ hY
  have w' : h ≫ pointSlice.toBase _ v ≫ Prestack.prod.map (𝟙 S₀) (CoarseFunctor.toOpenPole h') =
      pointSlice.toBase _ v ≫ Prestack.prod.map (𝟙 S₀) (CoarseFunctor.toOpenPole h') := by
    rw [← Category.assoc, w]
  have hK : K.map (directImageMap adjG adjG h w - 𝟙 _) = _ := K.map_sub.trans
    (congrArg₂ (· - ·) (map_directImageMap adjG adjG adjK h w w') (K.map_id _))
  rw [hK] at hT
  refine exists_exactPairing_of_fixedFunctions hV.1 ?_ _ (HomInitial.isStronglyInitial_identity _)
    (w := w') (fun x hx => hasFiniteFixedFunctions hη hf hR h' hs hx₀ Y hg hc₀ hv ha hγ w hh x hx)
    _ hT
  refine hV.1.isSmoothStack_iff.2 fun _ => CoarseFunctor.isSmoothOverBase_prod hs hx₀ ?_
  rw [x₀.over]
  exact ⟨discreteEdge (CommAlgCat.ofHom (Algebra.ofId k x₀.R)),
    isSmooth_discreteEdge (RingHom.smooth_algebraMap.2 ‹_›)⟩

end SatakeTheory.MainEquivalence
