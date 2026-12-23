import Canon.Lemmas.LanglandsTheory.RanTuples.Spread.Sections
import Canon.Lemmas.MainEquivalence.Kernels.Proofs.CanonicalLoops
import Canon.Lemmas.MainEquivalence.Kernels.Proofs.GluedChains
import Canon.Lemmas.MainEquivalence.Kernels.Proofs.LoopPoints
import Canon.Lemmas.MainEquivalence.Kernels.Proofs.SliceRoots
import Canon.Lemmas.MainEquivalence.Kernels.Proofs.SliceValues

/-!
# Values of crystals at the bundles that loops make of a bundle

Let `Θ` give, for crystals `Ξ` on the gerbe of square roots, the crystals on loops over the slice
of a bundle `b` that agree with `Ξ` at the modifications of `b` along canonical points of the affine
Grassmannian.  Then the value of `Θ` at any loop is the value of `Ξ` at a root over the bundle that
the loop makes of `b`.

## Main results

* `SatakeTheory.MainEquivalence.exists_regluedRoot`: the values at bundles changed by loops.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry ClassicalLanglands HopfAlgebra LanglandsStatement
  LanglandsSpectral DerivedGeometry SSet LanglandsTheory LanglandsTheory.Hecke
open LanglandsTheory.RanTuples (Labels)
open DerivedGeometry.ClassicalPrestack (dmodPullback)
open DerivedGeometry.Prestack (isStableCategory_qcoh)
open SatakeTheory.CoarseFunctor SatakeTheory.ModuleFibre SatakeTheory.OneLabel SatakeTheory.OpenWindow
open SatakeTheory.CoarseFunctor.Joint (chartComplex derivedPullback)
open SatakeTheory.PointFibre (ratPoint)

namespace SatakeTheory.MainEquivalence

/-- The values at a cone under the bundles of roots, over some root of it. -/
theorem IsSliceCone.exists_root_value {k : Type u} [Field k] [CharZero k]
    [∀ (R : Type u) [CommRing R] [Algebra k R],
      HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]
    {Y V Z : ClassicalPrestack k} {G : Y.toBasedCategory ⥤ᵇ V.toBasedCategory}
    (hff : ∀ z z' : Y.obj, Function.Bijective (G.map : (z ⟶ z') → (G.obj z ⟶ G.obj z')))
    (hG : ∀ x : V.obj, IsReduced (V.p.obj x) → ∀ p : PrimeSpectrum (V.p.obj x),
      ∃ (y : V.obj) (m : x ⟶ y), (∃ z, Nonempty (G.obj z ⟶ y)) ∧
        (V.p.map m).hom.toRingHom.Smooth ∧
          p ∈ Set.range (PrimeSpectrum.comap (V.p.map m).hom.toRingHom))
    {L : StackLine Z} {R : Y.toBasedCategory ⥤ᵇ (squareRootGerbe L).toBasedCategory}
    {𝒟 : Type*} [Category* 𝒟] {Θ : 𝒟 ⥤ StableHomotopy (isStableCategory_qcoh V.deRham)}
    {Ξ : 𝒟 ⥤ StableHomotopy (isStableCategory_qcoh (squareRootGerbe L).deRham)}
    (i : Θ ⋙ StableHomotopy.map _ (isStableCategory_qcoh Y.deRham) (dmodPullback G) ≅
      Ξ ⋙ StableHomotopy.map _ (isStableCategory_qcoh Y.deRham) (dmodPullback R))
    {v : V.obj} [Algebra.Smooth k (V.p.obj v)] {z : Z.obj} {e : V.p.obj v ⟶ Z.p.obj z}
    {t : ∀ a : (sliceTotal G v).obj, z ⟶ (squareRootGerbeProj L).obj (R.obj a.1)}
    (ht : IsSliceCone G (R.comp (squareRootGerbeProj L)) v z e t) (he : IsIso e) :
    ∃ (P : (squareRootGerbe L).obj) (j : z ⟶ (squareRootGerbeProj L).obj P) (_ : IsIso j)
      (_ : Algebra.Smooth k ((squareRootGerbe L).p.obj P)),
      Nonempty (Θ ⋙ chartComplex v ⋙ derivedPullback (e ≫ Z.p.map j).hom ≅
        Ξ ⋙ chartComplex P) := by
  have := isReduced_of_smooth k (V.p.obj v)
  obtain ⟨P, j, hj, m, hm, -⟩ := IsSliceCone.exists_root hG hff ht
  have hj' : IsIso (Z.p.map j) := inferInstance
  have he' : @IsIso _ _ (V.p.obj v) ((squareRootGerbe L).p.obj P) (e ≫ Z.p.map j) :=
    @IsIso.comp_isIso _ _ _ _ _ _ _ he hj'
  have hP : Algebra.Smooth k ((squareRootGerbe L).p.obj P) :=
    .of_equiv (CommAlgCat.algEquivOfIso (@asIso _ _ _ _ (e ≫ Z.p.map j) he'))
  exact ⟨P, j, hj, hP, hm.nonempty_value_iso hff hG i⟩

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [Algebra.FinitePresentation k H] [ConnectedSpace (PrimeSpectrum H)]
  (hH : HopfAlgebra.IsReductive k H)
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom] (𝒜 : HalfFormAtlas X)
  (F : AdjointForm k H) {L : StackLine (bunStack X (hopfGroup k H))}
  {χ : RatioFamily.{u, u + 1} L} {hχ : IsDetRatio χ}
  (hG : leftFibrations (nerveMap (HeckeChain.toBase χ hχ)))
  {x : Labels.{u} 0 → (testScheme (CommAlgCat.of k k) ⟶ X)}
  {t : X.left.presheaf.stalk (ratPointImage (ratPoint (x ⟨0⟩)))}
  {ht : IsUniformizerAt (ratPoint (x ⟨0⟩)) t}
  (hL : leftFibrations (nerveMap (RootedChainPoint.toBase.{u} (k := k) (H := H) (X := X))))

variable [∀ (R : Type u) [CommRing R] [Algebra k R],
    HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]

/-- The values at the bundles that loops make of a bundle with a section on the disc. -/
theorem exists_regluedRoot_of_frame {b : (squareRootGerbe L).obj}
    (r : DiscFrame ht ((squareRootGerbeProj L).obj b)) {𝒟 : Type*} [Category* 𝒟]
    {Θ : 𝒟 ⥤ StableHomotopy
      (isStableCategory_qcoh ((framedChains k H 1).prod (sliceBase b)).deRham)}
    {Ξ : 𝒟 ⥤ StableHomotopy (isStableCategory_qcoh (squareRootGerbe L).deRham)}
    (i : Θ ⋙ StableHomotopy.map _ (isStableCategory_qcoh _)
        (dmodPullback (timesMap (canonicalLoops hH 𝒜 F ht) (sliceBase b))) ≅
      Ξ ⋙ StableHomotopy.map _ (isStableCategory_qcoh _) (dmodPullback
        (modifiedRoot hH 𝒜 F hG (e := (id : Fin (0 + 1) → Fin (0 + 1))) r.discSection hL)))
    (v : ((framedChains k H 1).prod (sliceBase b)).obj)
    [Algebra.Smooth k (((framedChains k H 1).prod (sliceBase b)).p.obj v)] :
    ∃ (c : RegluedRoot L r.offPoint (loopBase v) (loopSection k H _ (v.fst.loop 0)))
      (_ : Algebra.Smooth k ((squareRootGerbe L).p.obj c.point)),
      Nonempty (Θ ⋙ chartComplex v ⋙ derivedPullback c.hom.map.hom ≅ Ξ ⋙ chartComplex c.point) := by
  have h₀ := Glueing.nonempty
    ((r.offPoint.push (loopBase v)).move (loopSection k H _ (v.fst.loop 0)))
  obtain ⟨F₀⟩ := h₀
  have h₁ := exists_isSliceCone_glueing hH 𝒜 F hG hL r v F₀
  obtain ⟨s, hs⟩ := h₁
  have h₂ := hs.exists_root_value
    (fun P P' => bijective_timesMap_map (canonicalLoops hH 𝒜 F ht) (sliceBase b) P P'
      (bijective_canonicalLoops_map hH 𝒜 F ht P.fst P'.fst))
    (exists_timesMap_hom (sliceBase b) (exists_canonicalLoops_hom hH 𝒜 F ht)) i
    (inferInstanceAs (IsIso (𝟙 v.fst.base)))
  obtain ⟨P, j, hj, hP, h⟩ := h₂
  exact ⟨⟨P, F₀, j, @Functor.map_isIso _ _ _ _ _ _ (bunStack X (hopfGroup k H)).p j hj⟩, hP, h⟩

/-- **The values at the bundles that loops make of a bundle** `E` with a section near the point. -/
theorem exists_regluedRoot {E : OffPoint (hopfGroup k H) (pointCover ht)}
    (c₀ : RegluedRoot L E (𝟙 E.algebra) (loopSection k H E.algebra 1)) {𝒟 : Type*} [Category* 𝒟]
    {Θ : 𝒟 ⥤ StableHomotopy
      (isStableCategory_qcoh ((framedChains k H 1).prod (sliceBase c₀.point)).deRham)}
    {Ξ : 𝒟 ⥤ StableHomotopy (isStableCategory_qcoh (squareRootGerbe L).deRham)}
    (i : Θ ⋙ StableHomotopy.map _ (isStableCategory_qcoh _)
        (dmodPullback (timesMap (canonicalLoops hH 𝒜 F ht) (sliceBase c₀.point))) ≅
      Ξ ⋙ StableHomotopy.map _ (isStableCategory_qcoh _) (dmodPullback
        (modifiedRoot hH 𝒜 F hG (e := (id : Fin (0 + 1) → Fin (0 + 1))) c₀.discSection hL)))
    {S : CommAlgCat.{u} k} [hS : Algebra.Smooth k S] (f : E.algebra ⟶ S) (g : LoopGroup k H S) :
    ∃ (c : RegluedRoot L E f (loopSection k H S g))
      (_ : Algebra.Smooth k ((squareRootGerbe L).p.obj c.point)), c₀.HasValues Θ Ξ c := by
  have : Algebra.Smooth k
    (((framedChains k H 1).prod (sliceBase c₀.point)).p.obj (c₀.loopPoint f g)) := hS
  have h := exists_regluedRoot_of_frame hH 𝒜 F hG hL (frameUnder c₀.glueing c₀.hom) i
    (c₀.loopPoint f g)
  obtain ⟨c, hc, h⟩ := h
  exact Eq.subst (motive := fun f' => ∃ (c : RegluedRoot L E f' (loopSection k H S g))
      (_ : Algebra.Smooth k ((squareRootGerbe L).p.obj c.point)),
      Nonempty (Θ ⋙ chartComplex (c₀.loopPoint f g) ⋙ derivedPullback c.hom.map.hom ≅
        Ξ ⋙ chartComplex c.point)) (c₀.hom_loopBase f g) ⟨c.ofHom c₀.toFrame, hc, h⟩

end SatakeTheory.MainEquivalence

end
