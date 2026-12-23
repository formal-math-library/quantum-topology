import Canon.Lemmas.MainEquivalence.Deformations.Proofs.SheafFunctor
import Canon.Lemmas.MainEquivalence.Isogeny.FieldLabels
import Canon.Lemmas.MainEquivalence.Kernels.Proofs.PowerKernels
import Canon.Lemmas.MainEquivalence.Kernels.Proofs.UnitKernelMaps

/-!
# Maps between the kernels of representations of a power

Sheaves of representations of a power of the dual group act by kernels.  The kernel of the trivial
representation has no maps to those of other irreducible representations, and its maps to itself are
seen where labels agree.

## Main results

* `MainEquivalence.IsActionKernel.eq_zero_of_simple`
* `MainEquivalence.IsActionKernel.eq_zero_of_transport`
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry MonoidalCategory HopfAlgebra DerivedGeometry
  InfinityCat LanglandsStatement LanglandsSpectral LanglandsTheory SSet SatakeTheory
  SatakeTheory.HeckeKernel LanglandsTheory.Hecke SatakeTheory.CoarseFunctor SatakeTheory.MainEquivalence
  SatakeTheory.ModuleFibre LanglandsStatement.HeckeActionOperad ClassicalLanglands
open DerivedGeometry.ClassicalPrestack (animatedPointsMap classifyingHom deRhamMap)
open DerivedGeometry.Prestack (isStableCategory_qcoh pullbackClass sheafClass)
open LanglandsTheory.RanTuples (Labels)

namespace MainEquivalence.IsActionKernel

variable {k H A' Λ B : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H]
  [HopfAlgebra k H] [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ] [CommRing A'] [HopfAlgebra k A']
  [ConnectedSpace (PrimeSpectrum A')] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] (hH : IsReductive k H) (hA' : IsReductive k A')
  {P : Pinning k H Λ} {Pd : Pinning k A' (Module.Dual ℤ Λ)} (hdual : P.IsDual Pd)
  {BG : Prestack k} {η : classifyingPoints k A' ⟶ BG.obj} (hη : IsClassifyingStack k A' η)
  {S : representationFamily X BG ⟶ (automorphicFamily k H X : SSet.{u + 1})}
  (hS : IsSatakeMap P.toBorelTorus Pd.toBorelTorus η S)
  {L : StackLine (bunStack X (hopfGroup k H))} {χ : RatioFamily.{u, u + 1} L} {hχ : IsDetRatio χ}
  {hG : leftFibrations (nerveMap (HeckeChain.toBase χ hχ))}
  (hL : leftFibrations (nerveMap (RootedChainPoint.toBase.{u} (k := k) (H := H) (X := X))))
  {hp : S ≫ automorphicFamily.proj k H X = representationFamily.proj X BG} {n s : ℕ}
  {e : Fin (n + 1) → Fin s} (he : Function.Injective e)
  {𝒦 : sheafColours (spreadPrestack X BG (Labels.{u} n)) ⥤
    StableHomotopy (isStableCategory_qcoh (labelsActionFibre L e).deRham)}
  (h : IsActionKernel hp hG e 𝒦) [CommRing B] [HopfAlgebra k B]
  {b : affineGroupFunctor k B ≅ powerGroup k A' (n + 1)} {q : Fin (n + 1) → (A' →ₐc[k] B)}
  (hb : ∀ (R : CommAlgCat.{u} k) (g : HopfAlgebra.Points k B R) i,
    (b.hom.app R).hom g i = pointsPrecomp (q i) R g) {G : _}
  (hR : IsRealisation (Z := prestackPower BG (n + 1))
    (animatedPointsMap (classifyingHom b.hom) ≫ powerClassifyingMap η (n + 1)) G)

include h hL in
omit [IsAlgClosed k] [ConnectedSpace (PrimeSpectrum H)] in
/-- The classes of the kernels of inverse images. -/
theorem isActionKernelClass_colourPullback {Z : Prestack k}
    (φ : spreadPrestack X BG (Labels.{u} n) ⟶ Z) (M : sheafColours Z) :
    IsActionKernelClass S hG e (pullbackClass φ (toSkeleton M))
      (sheafClass (𝒦.obj ((colourPullback φ).obj M)).as.as) :=
  SatakeTheory.Tori.toSkeleton_colourPullback φ M ▸ h.isActionKernelClass hL _

include h hL in
omit [IsAlgClosed k] [ConnectedSpace (PrimeSpectrum H)] [ConnectedSpace (PrimeSpectrum A')] in
/-- The kernel of the trivial representation. -/
theorem isActionKernelClass_one : IsActionKernelClass S hG e 1 (sheafClass (𝒦.obj
    ((colourPullback (spreadValues X BG n)).obj (hR.sheaves.obj (𝟙_ _)))).as.as) := by
  have h₁ := h.isActionKernelClass_colourPullback hL (spreadValues X BG n) (hR.sheaves.obj (𝟙_ _))
  have h₂ : toSkeleton (hR.sheaves.obj (𝟙_ _)) = 1 :=
    toSkeleton_eq_toSkeleton_iff.2 ⟨(Functor.Monoidal.εIso hR.sheaves).symm⟩
  rwa [h₂, map_one] at h₁

include hH hA' hdual hη hS hL he h hb in
/-- **No maps from the kernel of the trivial representation** to those of other irreducible
representations. -/
theorem eq_zero_of_simple {U : FDComod.{u, u} k B} [Simple U] (hU : IsEmpty (U ≅ 𝟙_ _))
    (g : 𝒦.obj ((colourPullback (spreadValues X BG n)).obj (hR.sheaves.obj (𝟙_ _))) ⟶
      𝒦.obj ((colourPullback (spreadValues X BG n)).obj (hR.sheaves.obj U))) : g = 0 :=
  (nonempty_canonicalSquareRoot X).elim fun θ =>
    eq_zero_of_isActionKernelClass_power hL hH θ hA' hdual hη hS he hb hU
      (hR.isRepresentationClass_sheaves U) (h.isActionKernelClass_one hL hR)
        (h.isActionKernelClass_colourPullback hL _ _) g

include hH hS hL h in
omit [ConnectedSpace (PrimeSpectrum A')] in
/-- **Maps of the kernel of the trivial representation** are seen where labels agree. -/
theorem eq_zero_of_transport {Y Z : HeckeActionOperad.{u + 1}} {f : Y ⟶ Z}
    (o : mapOperation f ⟶ mapOperation (colourAction n e))
    (r : 𝒦.obj ((colourPullback (spreadValues X BG n)).obj (hR.sheaves.obj (𝟙_ _))) ⟶
      𝒦.obj ((colourPullback (spreadValues X BG n)).obj (hR.sheaves.obj (𝟙_ _))))
    (hr : (hoPull (deRhamMap (rootedCurveTransport L o))).map r = 0) : r = 0 :=
  (h.isActionKernelClass_one hL hR).eq_zero_of_transport hL hH hS
    (h.isActionKernelClass_one hL hR) o hr

end MainEquivalence.IsActionKernel

end
