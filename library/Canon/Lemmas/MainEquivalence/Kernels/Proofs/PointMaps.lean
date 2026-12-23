import Canon.Lemmas.MainEquivalence.Kernels.Proofs.PartDiscs
import Canon.Lemmas.MainEquivalence.Kernels.Proofs.StepCrystals

/-!
# Chains with a part that changes a bundle by a point of the affine Grassmannian

A family of points of the affine Grassmannian, with canonical roots, changes a bundle that has a
section over the disc at a rational point.  When a family of chains has this change as a part, its
discs map to the points, over the colours and with the frames off the point.

## Main results

* `SatakeTheory.MainEquivalence.exists_pointMaps`
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry ClassicalLanglands HopfAlgebra LanglandsStatement
  LanglandsSpectral DerivedGeometry SSet LanglandsTheory LanglandsTheory.Hecke InfinityCat
open DerivedGeometry.ClassicalPrestack (elementsPrestack elementsProj fiberProductFst
  fiberProductSnd prodLift restrictPointsι)
open LanglandsStatement.HeckeActionOperad SatakeTheory.HeckeKernel SatakeTheory.Tori
open SatakeTheory.CoarseFunctor SatakeTheory.ModuleFibre SatakeTheory.OneLabel SatakeTheory.OpenWindow
open SatakeTheory.PointFibre (ratPoint)
open SatakeTheory.LocalHecke (localFibre)

namespace SatakeTheory.MainEquivalence

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] (hH : IsReductive k H)
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom] (𝒜 : HalfFormAtlas X)
  (F : AdjointForm k H) {L : StackLine (bunStack X (hopfGroup k H))}
  {χ : RatioFamily.{u, u + 1} L} {hχ : IsDetRatio χ}
  (hG : leftFibrations (nerveMap (HeckeChain.toBase χ hχ))) {s : ℕ} {e : Fin 1 → Fin s}
  {x : ULift.{u} (Fin (mapOperation (colourAction.{u + 1} 0 e)).tgt.size) →
    (testScheme (CommAlgCat.of k k) ⟶ X)}
  {b : (squareRootGerbe L).obj} (σ : DiscSection (x ⟨e 0⟩) ((squareRootGerbeProj L).obj b))
  (hL : leftFibrations (nerveMap (RootedChainPoint.toBase.{u} (k := k) (H := H) (X := X))))
  {Z : ClassicalPrestack k}

/-- The chains by which a family of points changes the bundle. -/
abbrev modifiedChains (p : Z.toBasedCategory ⥤ᵇ
    ((canonicalFibre hH 𝒜 F (x ⟨e 0⟩)).prod (sliceBase b)).toBasedCategory) :
    Z.toBasedCategory ⥤ᵇ (actionFibre L e).toBasedCategory :=
  p.comp ((modifiedChain hH 𝒜 F hG σ hL).comp (sliceChains L e x b))

/-- The points of the affine Grassmannian of a family. -/
abbrev familyPoint (p : Z.toBasedCategory ⥤ᵇ
    ((canonicalFibre hH 𝒜 F (x ⟨e 0⟩)).prod (sliceBase b)).toBasedCategory) :
    Z.toBasedCategory ⥤ᵇ (chartedFibre 𝒜 F (x ⟨e 0⟩) hH).toBasedCategory :=
  (p.comp (fiberProductFst _ _)).comp (elementsProj _ _)

variable (p : Z.toBasedCategory ⥤ᵇ
    ((canonicalFibre hH 𝒜 F (x ⟨e 0⟩)).prod (sliceBase b)).toBasedCategory)

/-- The points of the Grassmannian of the chains are the given ones. -/
theorem nonempty_pointHom : Nonempty ((p.comp (modifiedChain hH 𝒜 F hG σ hL)).comp
    (toGrassmannianFibre hG σ hH hL) ⟶
      (familyPoint hH 𝒜 F p).comp (restrictPointsι _ _ (isChartedAt.map hH))) := by
  obtain ⟨θ⟩ := nonempty_modifiedChain_hom hH 𝒜 F hG σ hL
  exact ⟨BasedCategory.whiskerLeft p (BasedCategory.whiskerRight θ (fiberProductSnd _ _))⟩

variable {p hL} in
/-- They lie over the identities of the colour and of the algebra. -/
theorem isMapOver_pointHom (θ : (p.comp (modifiedChain hH 𝒜 F hG σ hL)).comp
    (toGrassmannianFibre hG σ hH hL) ⟶
      (familyPoint hH 𝒜 F p).comp (restrictPointsι _ _ (isChartedAt.map hH))) (z : Z.obj) :
    IsMapOver (RootedChainPoint.toBase k H X)
      (𝟙 (ColourOperation.toFactorisation.obj (actingColour.{u} s))) (θ.app z).hom.hom.hom :=
  ⟨colourDisc_operation hG _, RootedGrassmannianPoint.operation_eq _,
    (((p.comp (modifiedChain hH 𝒜 F hG σ hL)).comp (toGrassmannianFibre hG σ hH hL)).w_obj
      z).trans (((familyPoint hH 𝒜 F p).comp (restrictPointsι _ _ (isChartedAt.map hH))).w_obj
        z).symm, Prod.ext ((θ.app z).hom.hom.operation_eq.trans
          ((congrArg (_ ≫ ·) (Category.id_comp _)).trans (eqToHom_trans _ _)).symm)
      ((@IsHomLift.fac' _ _ _ _ _ _ _ _ _ _ _ (θ.isHomLift' z)).trans
        ((congrArg (_ ≫ ·) (Category.id_comp _)).trans (eqToHom_trans _ _)))⟩

section Maps

variable {p hL} {ρ : ModuleOperation.{u + 1}}
  {W : Z.toBasedCategory ⥤ᵇ (rootedCurveFibre L ρ).toBasedCategory} {κ : ColourOperation.{u + 1}}
  {K : Z.toBasedCategory ⥤ᵇ
    (localFibre hL (ColourOperation.toFactorisation.obj κ)).toBasedCategory}
  {w : DiscMaps χ hχ (chainFamily W) (K.toFunctor ⋙ overColour hL κ)}
  {t : ModuleOperation.toOperation.obj ρ ⟶ κ.whole}
  (hw : ∀ z, IsMapOver (HeckeChain.toBase χ hχ) t (w.app z))
  {o : ρ ⟶ mapOperation (colourAction.{u + 1} 0 e)} {g : κ ⟶ actingColour.{u} s}
  (ht : t ≫ (KeptOperation.toWhole algebraEmbedding).map g =
    ModuleOperation.toOperation.map o ≫ toActing.{u} e)
  (i : W.comp (rootedCurveTransport L o) ⟶ modifiedChains hH 𝒜 F hG σ hL p)
  {q : ∀ z, b ⟶ (rootFunctor L (GlobalCut.start ρ)).obj (W.obj z)}
  (hq : ∀ z, StartsTo (toTransport L o (W.obj z) ≫ (i.app z).1) (q z)
    ((modifiedChain hH 𝒜 F hG σ hL).obj (p.obj z)).2)
  (hκ : HasOneLabel (ColourOperation.toFactorisation.obj κ)) {l : Fin ρ.tgt.size}
  (hl : ActsAt ρ l)

include hw ht hq in
/-- **The discs of a chain with a part that is the change of a bundle by a point** of the affine
Grassmannian map to this point, with the frames off the point. -/
theorem exists_pointMaps :
    ∃ ν : K.toFunctor ⋙ Functor.Fiber.fiberInclusion ⟶
        (familyPoint hH 𝒜 F p).toFunctor ⋙ chartedRoots hH 𝒜 F (x ⟨e 0⟩),
      (∀ z, IsMapOver (RootedChainPoint.toBase k H X) (ColourOperation.toFactorisation.map g)
        (ν.app z)) ∧
      ∃ hx : ∀ z i, (K.obj z).1.chain.points i =
          constPoint (x ⟨e 0⟩) (K.obj z).1.chain.algebra,
        ∀ z, OuterChain.IsOuterHom
          (curveOuter σ (q z) (familyDisc w z) hl
            (LoopFamilies.isHecke_of_eq (K.obj z).2 hκ.isHecke) (hx z))
          (OuterChain.ofPoint ((familyPoint hH 𝒜 F p).obj z).obj.obj.obj
            ((familyPoint hH 𝒜 F p).obj z).obj.property)
          (RootedChainPoint.Hom.chain (ν.app z)) := by
  obtain ⟨n, hn, hz⟩ := exists_partDiscs hG hw ht i
  obtain ⟨θ⟩ := nonempty_pointHom hH 𝒜 F hG σ hL p
  have hs (z : Z.obj) : Subsingleton (FactorisationOperation.Label
      ((K.toFunctor ⋙ overColour hL κ).obj z).point.chain.operation) := by
    have key : ∀ {ρ σ : FactorisationOperation.{u + 1}}, ρ = σ →
        Subsingleton (FactorisationOperation.Label σ) →
          Subsingleton (FactorisationOperation.Label ρ) := by
      rintro _ _ rfl h
      exact h
    exact key (K.obj z).2 hκ.subsingleton
  refine ⟨{ app z := (n.app z).point ≫ (θ.app z).hom.hom.hom, naturality z z' f := ?_ },
    fun z => ((hn z).comp (isMapOver_pointHom hH 𝒜 F hG σ θ z)).congr (Category.comp_id _),
    fun z i => ?_, fun z => ?_⟩
  · have h₁ := congrArg RootedColourChain.Hom.point (n.naturality f)
    have h₂ := congrArg (fun ψ => RootedGrassmannianPoint.Hom.hom ψ.hom.hom) (θ.naturality f)
    exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h₁).trans
      ((Category.assoc _ _ _).trans ((congrArg ((n.app z).point ≫ ·) h₂).trans
        (Category.assoc _ _ _).symm)))
  · obtain ⟨_, _, h, h'⟩ := hn z
    exact eq_constPoint_of_hom (h := h) (RootedChainPoint.Hom.chain (n.app z).point)
      (congrArg Prod.snd h')
      (colourDisc_points hG ((p.comp (modifiedChain hH 𝒜 F hG σ hL)).obj z).1) i
  · exact (isOuterHom_fibrePoint hG σ (hq z) (hz z)).comp
      (OuterChain.isOuterHom_ofPoint (θ.app z).hom.hom)

end Maps

end SatakeTheory.MainEquivalence
