import Canon.Lemmas.MainEquivalence.DegreeParts.Proofs.CollidedColours
import Canon.Lemmas.MainEquivalence.Families.Proofs.CoverChains
import Canon.Lemmas.MainEquivalence.StandardChains.Proofs.GluedChains

/-!
# Kernels of Hecke colours over ordered zeros

Pairs of bundles that agree off some points are chains by which a Hecke colour acts at the points.
If the value of the colour on discs is given by a sheaf on the curve at the labels, smooth locally,
so is its kernel on the pairs, at the points.

## Main results

* `MainEquivalence.alongMap_obj`: classes at images of points.
* `MainEquivalence.sheafClass_labelsChainSheaf_of_value`: the class of the kernel.
* `MainEquivalence.agreeLocally_extensionLabels`: the kernel on pairs of bundles.
-/

noncomputable section

universe u

open CategoryTheory Simplicial Opposite SSet AlgebraicGeometry HopfAlgebra DerivedGeometry
  InfinityCat LanglandsStatement LanglandsTheory LanglandsSpectral MonoidalCategory
  CartesianMonoidalCategory
open ClassicalLanglands hiding schemePrestack
open DerivedGeometry.ClassicalPrestack (deRhamMap)
open DerivedGeometry.Prestack (QCoh SheafClasses sheafClass pullbackClass)
open LanglandsTheory.RanTuples (Labels)
open SatakeTheory SatakeTheory.HeckeKernel SatakeTheory.LocalHecke SatakeTheory.MainEquivalence
open SatakeTheory.ModuleFibre SatakeTheory.OneLabel SatakeTheory.Tori

namespace MainEquivalence

section Transport

variable {k : Type u} [Field k] [CharZero k] {Z Z' : ClassicalPrestack k}
  {G : Z.toBasedCategory ⥤ᵇ Z'.toBasedCategory} {a : Z.obj}

/-- The class of a crystal at an image of a point. -/
theorem alongMap_obj (c : SheafClasses Z'.deRham) :
    alongMap (eqToHom (G.w_obj a)) (pullbackClass (deRhamMap (pointsTo (G.obj a))) c) =
      pullbackClass (deRhamMap ((pointsTo a).comp G)) c := by
  obtain ⟨α⟩ := nonempty_pointsAlong_pointsTo_natTrans (G := BasedFunctor.id Z'.toBasedCategory)
    (G' := G) (a := G.obj a) (b := a) (f := eqToHom (G.w_obj a)) (m := 𝟙 (G.obj a))
    (IsHomLift.of_fac' _ _ _ rfl (G.w_obj a) ((Z'.p.map_id _).trans (by simp; rfl)))
  exact (Prestack.pullbackClass_pullbackClass _ _ c).trans
    (DFunLike.congr_fun (SatakeTheory.Tori.pullbackClass_eq_of_natTrans α) c)

end Transport

section Covers

variable {k H : Type u} [Field k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {hL : leftFibrations (nerveMap (RootedChainPoint.toBase k H X))}
  [InnerFibration (automorphicFamily.proj k H X)] {BG : Prestack k}
  {S : representationFamily X BG ⟶ (automorphicFamily k H X : SSet.{u + 1})}
  (hS : PreservesValuesAndColimits (representationFamily.proj X BG)
    (automorphicFamily.proj k H X) S)
  {L : StackLine (bunStack X (hopfGroup k H))} {χ : RatioFamily.{u, u + 1} L} {hχ : IsDetRatio χ}
  (hG : leftFibrations (nerveMap (HeckeChain.toBase χ hχ))) {n s : ℕ} {e : Fin (n + 1) → Fin s}
  {v₀ : partPoints (Limits.pullback.fst (automorphicPoints.toAlgebras k H X) (toAnimated k) ≫
      automorphicPoints.toOperation k H X) (colourChain.{u} n) ⟶ moduleFamily k}
  (hv₀ : IsCorrespondenceSection
    (Limits.pullback.fst (automorphicPoints.toAlgebras k H X) (toAnimated k) ≫
      automorphicPoints.toOperation k H X)
    (Limits.pullback.snd (automorphicPoints.toAlgebras k H X) (toAnimated k)) (moduleFamilyProj k)
    (colourChain.{u} n) v₀)
  {N : (QCoh (spreadPrestack X BG (Labels.{u} n)) : SSet.{u + 1}) _⦋0⦌}
  (hN : (S.app _ ((fromSpreadSheaves X BG n).app _ N).1).1 = ⟨_, v₀, hv₀⟩)

include hN in
/-- **The kernel of the colour of a sheaf near tuples** has the class of its value on discs. -/
theorem sheafClass_labelsChainSheaf_of_value : sheafClass (labelsChainSheaf hG e hv₀) =
    pullbackClass (deRhamMap (labelsChainDisc hL hG e))
      (pullbackClass (chainsIso hL _).hom (valueClass hL hS N)) := by
  rw [sheafClass_labelsChainSheaf, labelsSheaf_eq_pullback hL hG hv₀,
    ← Prestack.pullbackClass_sheafClass,
    sheafClass_labelsDiscSheaf hL hv₀ hN (twistedIndex_value hS _)]
  exact (pullbackClass_deRhamMap_comp _ _ _).symm

variable [IsAlgClosed k] {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  {T : BorelTorus k H Λ} {κ : Λ →+ ℤ} {R A : CommAlgCat.{u} k}
  {U U' : Over (Spec (CommRingCat.of k))} {p : U ⟶ (algSpec (.of k)).obj (op A)} {v : U ⟶ X}
  [Mono (lift v p)] {D : ClassicalPrestack k}
  {β : D.toBasedCategory ⥤ᵇ (rootedPairsOff L p v).toBasedCategory}
  {Φ : D.toBasedCategory ⥤ᵇ (affineBase R).toBasedCategory}
  {φ : (affineBase R).toBasedCategory ⥤ᵇ (affineBase A).toBasedCategory}
  (hΦ : Φ.comp φ = β.comp (pairsToBase L)) {p' : U' ⟶ (algSpec (.of k)).obj (op R)} {q : U' ⟶ U}
  (hq : IsPullback q p' p ((algSpec (.of k)).map (affineMap φ).op))
  {z : Fin (mapOperation (colourAction.{u + 1} n e)).tgt.size →
    ((algSpec (.of k)).obj (op R) ⟶ X)}
  (d : graphsComplement (fun j => z (actionLabels e j)) ⟶ U')
  (hd : d ≫ lift (q ≫ v) p' = graphsComplementι fun j => z (actionLabels e j))
  {l : SheafClasses (LanglandsStatement.schemeDeRham X)}

include hN in
/-- **The kernel of a colour over ordered zeros** has the values of a sheaf on the curve at the
zeros, if it has them on discs. -/
theorem agreeLocally_extensionLabels (a : D.obj)
    (h : AgreeLocally (pullbackClass (deRhamMap (pointsTo ((labelsChainDisc hL hG e).obj
        (((extensionLabels hΦ hq d hd).chains (isStep_colourAction e)).obj a))))
          (pullbackClass (chainsIso hL _).hom (valueClass hL hS N)))
      (∏ i, weightValue T κ l (labelPoint hL i ((labelsChainDisc hL hG e).obj
        (((extensionLabels hΦ hq d hd).chains (isStep_colourAction e)).obj a))))) :
    AgreeLocally (pullbackClass (deRhamMap (pointsTo a))
        (pullbackClass (deRhamMap ((extensionLabels hΦ hq d hd).chains (isStep_colourAction e)))
          (sheafClass (labelsChainSheaf hG e hv₀))))
      (∏ i : Fin (n + 1), weightValue T κ l
        (testHom (fromBase Φ a) ≫ z (actionLabels e ⟨i⟩))) := by
  let ψ := (extensionLabels hΦ hq d hd).chains (isStep_colourAction e)
  let G := ψ.comp (labelsChainDisc hL hG e)
  rw [sheafClass_labelsChainSheaf_of_value hS hG hv₀ hN, ← pullbackClass_deRhamMap_comp,
    ← pullbackClass_deRhamMap_comp]
  refine (congrArg₂ AgreeLocally (alongMap_obj (G := G) (a := a) _)
    ((map_prod _ _ _).trans (Finset.prod_congr rfl fun i _ => ?_))).mp (h.map (eqToHom (G.w_obj a)))
  refine (alongMap_weightValue T κ l _ _).trans (congrArg (weightValue T κ l) ?_)
  obtain ⟨h', hi⟩ := labelPoint_labelsChainDisc hL hG (ψ.obj a) i
  have h₁ := ((extensionLabels hΦ hq d hd).fitted (isStep_colourAction e) a).points_eq
    (actionLabels e ⟨i⟩)
  refine (congrArg (testHom (eqToHom _) ≫ ·)
    (hi.trans (congrArg (testHom (eqToHom h') ≫ ·) h₁))).trans ?_
  have key {R₁ R₂ R₃ R₄ : CommAlgCat.{u} k} (h₁ : R₁ = R₂) (h₂ : R₂ = R₃) (h₃ : R₃ = R₄)
      (h₄ : R₄ = R₁) (f : R ⟶ R₄) (x : testScheme R ⟶ X) : testHom (eqToHom h₃) ≫
        testHom (eqToHom h₂) ≫ testHom (eqToHom h₁) ≫ testHom (f ≫ eqToHom h₄) ≫ x =
          testHom f ≫ x := by
    subst h₁ h₂ h₃
    simp [PuncturedDiscData.testHom_id]
  exact key _ h' (G.w_obj a) (β.w_obj a).symm (fromBase Φ a) (z (actionLabels e ⟨i⟩))

end Covers

end MainEquivalence

end
