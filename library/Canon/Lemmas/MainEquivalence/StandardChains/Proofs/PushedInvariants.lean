import Canon.Lemmas.MainEquivalence.DeepBundles.UniversalBundle
import Canon.Lemmas.MainEquivalence.MovingDivisors.Proofs.PushPairs
import Canon.Lemmas.MainEquivalence.MovingDivisors.Proofs.RootLifts
import Canon.Lemmas.MainEquivalence.Push.CommonPush
import Canon.Lemmas.MainEquivalence.StandardChains.Proofs.InvariantLines
import Canon.Lemmas.MainEquivalence.Zeros.Proofs.ZerosMap

/-!
# Invariants of the kernel of a colour at a bundle and its push

A Hecke colour acts at the zeros of a section of a line, once they are ordered.  So the invariants
of its kernel are a sheaf on pairs of bundles that agree off the zeros.  At a bundle and its push
they are the product of the values of a sheaf on the curve at the zeros, up to finite order, if the
kernel is this product, smooth locally.

## Main definition and results

* `SatakeTheory.MainEquivalence.smooth_fromBase_pairsToBase`: smooth pairs over the base.
* `SatakeTheory.MainEquivalence.HasPushValues`: the values of the invariants.
* `SatakeTheory.MainEquivalence.hasPushValues_of_agreeLocally`: a criterion for them.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry Opposite
open ClassicalLanglands DerivedGeometry LanglandsSpectral LanglandsStatement LanglandsTheory
open InfinityCat HopfAlgebra SSet Simplicial SatakeTheory.HeckeKernel SatakeTheory.ModuleFibre
open SatakeTheory.CoarseFunctor SatakeTheory.OneLabel
open DerivedGeometry.Prestack (SheafClasses pullbackClass)
open DerivedGeometry.ClassicalPrestack (deRhamMap fiberProduct fiberProductFst fiberProductSnd)
open LanglandsTheory.BunPicard (inducedFunctor)
open _root_.MainEquivalence

namespace SatakeTheory.MainEquivalence

attribute [local instance] StatementNotions.isAffineHom_asOver StatementNotions.flat_asOver
  StatementNotions.locallyOfFinitePresentation_asOver HopfAlgebra.finiteType_addMonoidAlgebra

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [Algebra.FinitePresentation k H]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ] {P : BorelTorus k H Λ}
  {L : StackLine (bunStack X (hopfGroup k H))}
  {R : BunPoint X P.borelGroup ⥤ (squareRootGerbe L).obj}
  (i : R ⋙ (squareRootGerbeProj L).toFunctor ≅ inducedFunctor X P.borelInclusion)
  (r : AddMonoidAlgebra k Λ →ₐc[k] H ⧸ P.borel)
  {χ : RatioFamily.{u, u + 1} L} {hχ : IsDetRatio χ}
  (hG : leftFibrations (nerveMap (HeckeChain.toBase χ hχ))) {n : ℕ}
  {v₀ : partPoints (Limits.pullback.fst (automorphicPoints.toAlgebras k H X) (toAnimated k) ≫
      automorphicPoints.toOperation k H X) (colourChain.{u} n) ⟶ moduleFamily k}
  (hv₀ : IsCorrespondenceSection
    (Limits.pullback.fst (automorphicPoints.toAlgebras k H X) (toAnimated k) ≫
      automorphicPoints.toOperation k H X)
    (Limits.pullback.snd (automorphicPoints.toAlgebras k H X) (toAnimated k)) (moduleFamilyProj k)
    (colourChain.{u} n) v₀)
  (c : Contraction P.borelGroup) (c' : Contraction P.torusGroup) (κ : Λ →+ ℤ)
  (l : SheafClasses (CrystalPoint.schemePrestack X).deRham)

variable {i} in
omit [CharZero k] [IsSmoothProjectiveCurve X.hom] in
/-- Pairs of bundles over the base are smooth if the first bundle is. -/
theorem smooth_fromBase_pairsToBase {S : CommAlgCat.{u} k} {U : Over (Spec (CommRingCat.of k))}
    {p : U ⟶ (algSpec (.of k)).obj (op S)} {v : U ⟶ X} {a : (rootedPairsOff L p v).obj}
    {V : BunPoint X P.torusGroup} {f : S ⟶ V.algebra} {E : BundlesOfType X (groupMap r) V}
    (hf : (f ≫ E.hom.map).hom.toRingHom.Smooth) (o : rootOfType i f E ≅ a.fst) :
    (fromBase (pairsToBase L) a).hom.toRingHom.Smooth := by
  have h : fromBase (pairsToBase L) a = (f ≫ E.hom.map) ≫ (i.inv.app E.right).map ≫
      (squareRootGerbe (lineOver L S)).p.map o.hom :=
    (fromBase_comp _ (rootBase L S) a).trans ((Category.comp_id _).trans
      ((fromBase_comp_map (rootBase L S) o.hom).symm.trans
        ((congrArg (· ≫ _) ((fromBase_rootPoint _ _).trans (Category.assoc _ _ _).symm)).trans
          (Category.assoc _ _ _))))
  have key {A B : CommAlgCat.{u} k} (e : A ≅ B) : e.hom.hom.toRingHom.Smooth :=
    .of_bijective (CommAlgCat.algEquivOfIso e).bijective
  rw [h]
  exact hf.comp ((key ((bunStack X (hopfGroup k H)).p.mapIso (i.symm.app E.right))).comp
    (key ((squareRootGerbe (lineOver L S)).p.mapIso o)))

/-- At a pair of a bundle and its push along a section of a line, **the invariants of the sheaf of
the colour `v₀` over the ordered zeros** are the product of the values of `l` at the zeros, up to
finite order. -/
def HasPushValues : Prop :=
  ∀ {V W : BunPoint X P.torusGroup} [IsDomain V.algebra] [Algebra.Smooth k V.algebra]
    {t : TypePush c' V W} [Mono (lift t.sec.partToCurve t.sec.partToBase)]
    {f : V.algebra ⟶ W.algebra} {hf : f ≫ t.base = 𝟙 _}
    {a : (rootedPairsOff L t.sec.partToBase t.sec.partToCurve).obj}
    (_ : t.sectionMap.IsPushPair (groupMap r) i c hf a)
    (_ : (fromBase (pairsToBase L) a).hom.toRingHom.Smooth)
    -- the ordered zeros
    {Z : Over (Spec (CommRingCat.of k))} {p : Z ⟶ (algSpec (.of k)).obj (op V.algebra)}
    {y : ULift.{u} (Fin (n + 1)) → (Z ⟶ X)} {b : Equiv.Perm (ULift.{u} (Fin (n + 1))) → (Z ⟶ Z)}
    (_ : t.sec.IsOrderedZeros p y b) {A : CommAlgCat.{u} k} [Algebra.Smooth k A]
    (e : (algSpec (.of k)).obj (op A) ≅ Z)
    {φ : (affineBase A).toBasedCategory ⥤ᵇ (affineBase V.algebra).toBasedCategory}
    (_ : (affineMap φ).hom.toRingHom.Finite)
    (_ : e.hom ≫ p = (algSpec (.of k)).map (affineMap φ).op)
    {β : Equiv.Perm (ULift.{u} (Fin (n + 1))) →
      ((affineBase A).toBasedCategory ⥤ᵇ (affineBase A).toBasedCategory)}
    (_ : β 1 = BasedFunctor.id _) {hβ : ∀ σ τ, (β σ).comp (β τ) = β (σ * τ)}
    {hβφ : ∀ σ, (β σ).comp φ = φ}
    (_ : ∀ {F : Type u} [Field F] [IsAlgClosed F] [Algebra k F]
      (x x' : (affineBase (.of k F)).toBasedCategory ⥤ᵇ (affineBase A).toBasedCategory),
        x.comp φ = x'.comp φ → ∃ σ, x.comp (β σ) = x')
    {U : Over (Spec (CommRingCat.of k))} {p' : U ⟶ (algSpec (.of k)).obj (op A)}
    {q : U ⟶ t.sec.part}
    (hq : IsPullback q p' t.sec.partToBase ((algSpec (.of k)).map (affineMap φ).op))
    (d : graphsComplement (fun j => e.hom ≫ y j) ⟶ U)
    (hd : d ≫ lift (q ≫ t.sec.partToCurve) p' = graphsComplementι _)
    -- the kernel and its invariants
    {M : ActedSheaf (deRhamMap_moveFirst_comp hβ hβφ
      (pairsToBase (p := t.sec.partToBase) (v := t.sec.partToCurve) L))}
    (_ : ∀ {F : Type u} [Field F] [IsAlgClosed F] [Algebra k F]
      (x : (affineBase (.of k F)).toBasedCategory ⥤ᵇ (fiberProduct φ
        (pairsToBase (p := t.sec.partToBase) (v := t.sec.partToCurve) L)).toBasedCategory) (σ),
      x.comp (moveFirst (pairsToBase L) (hβφ σ)) = x →
        ∃ h, (colourPullback (deRhamMap x)).map (M.move σ).hom = eqToHom h)
    (_ : M.obj ≅ (colourPullback (deRhamMap ((coverLabels L (z := fun j => e.hom ≫ y ⟨j⟩) hq d
      hd).chains (isStep_colourAction.{u} id)))).obj
        ((toSheafColours _).obj (hoObj (labelsChainSheaf hG id hv₀))))
    {K : sheafColours (rootedPairsOff L t.sec.partToBase t.sec.partToCurve).deRham}
    {ξ : M.obj ⟶ (colourPullback (deRhamMap (fiberProductSnd φ (pairsToBase L)))).obj K}
    (_ : IsUniversalInvariant (fun _ : Unit => M.toBase fun σ =>
      deRhamMap_moveFirst_snd (pairsToBase L) (hβφ σ)) fun _ => ξ)
    -- the line of the zeros
    {l₀ : SheafClasses (affineBase V.algebra).deRham} (_ : IsUnit l₀)
    (_ : pullbackClass (deRhamMap φ) l₀ = ∏ j, weightValue P κ l (e.hom ≫ y j)),
    ∃ m ≠ 0, toSkeleton ((colourPullback (deRhamMap (pointsTo a))).obj K) ^ m =
      pullbackClass (deRhamMap ((pointsTo a).comp (pairsToBase L))) l₀ ^ m

variable {i r hG c c' κ l} in
/-- **The invariants have these values** if the kernel of the colour has them over the ordered
zeros, smooth locally. -/
theorem hasPushValues_of_agreeLocally
    [∀ (R : Type u) [CommRing R] [Algebra k R],
      HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]
    (h : ∀ {V W : BunPoint X P.torusGroup} {t : TypePush c' V W}
      [Mono (lift t.sec.partToCurve t.sec.partToBase)] {f : V.algebra ⟶ W.algebra}
      {hf : f ≫ t.base = 𝟙 _} {a : (rootedPairsOff L t.sec.partToBase t.sec.partToCurve).obj}
      (_ : t.sectionMap.IsPushPair (groupMap r) i c hf a) {A : CommAlgCat.{u} k}
      {φ : (affineBase A).toBasedCategory ⥤ᵇ (affineBase V.algebra).toBasedCategory}
      {U : Over (Spec (CommRingCat.of k))} {p' : U ⟶ (algSpec (.of k)).obj (op A)}
      {q : U ⟶ t.sec.part}
      (hq : IsPullback q p' t.sec.partToBase ((algSpec (.of k)).map (affineMap φ).op))
      {z : Fin (n + 1) → ((algSpec (.of k)).obj (op A) ⟶ X)}
      (d : graphsComplement (fun j : ULift.{u} (Fin (n + 1)) => z j.down) ⟶ U)
      (hd : d ≫ lift (q ≫ t.sec.partToCurve) p' = graphsComplementι _)
      (_ : (t.sec.pullback (X ◁ (algSpec (.of k)).map (affineMap φ).op)).HasZeros
        fun j : ULift.{u} (Fin (n + 1)) => z j.down)
      {w : (fiberProduct φ (pairsToBase (p := t.sec.partToBase) (v := t.sec.partToCurve) L)).obj}
      [Algebra.Smooth k ((fiberProduct φ
        (pairsToBase (p := t.sec.partToBase) (v := t.sec.partToCurve) L)).p.obj w)]
      (_ : a ⟶ (fiberProductSnd φ (pairsToBase L)).obj w),
      AgreeLocally (pullbackClass (deRhamMap (pointsTo w))
          (pullbackClass (deRhamMap ((coverLabels L hq d hd).chains (isStep_colourAction.{u} id)))
            (Prestack.sheafClass (labelsChainSheaf hG id hv₀))))
        (∏ j : Fin (n + 1), weightValue P κ l
          (testHom (fromBase (fiberProductFst φ (pairsToBase L)) w) ≫ z j))) :
    HasPushValues i r hG hv₀ c c' κ l := by
  intro V W _ _ t _ f hf a hp hx Z p y b hy A _ e φ hφ he β hβ₁ hβ hβφ hβt U p' q hq d hd M hM i₁
    K ξ hξ l₀ hl₀ hl
  have key {w : (fiberProduct φ (pairsToBase L)).obj}
      (g : a ⟶ (fiberProductSnd φ (pairsToBase L)).obj w)
      [Algebra.Smooth k ((fiberProduct φ (pairsToBase L)).p.obj w)] :
      AgreeLocally (pullbackClass (deRhamMap (pointsTo w)) (toSkeleton M.obj))
        (alongMap (fromBase (fiberProductFst φ (pairsToBase L)) w)
          (pullbackClass (deRhamMap φ) l₀)) := by
    have h₁ := h hp hq (z := fun j => e.hom ≫ y ⟨j⟩) d hd (hy.hasZeros.comp he) g
    refine (congrArg₂ AgreeLocally (congrArg _ ((toSkeleton_eq_toSkeleton_iff.2 ⟨i₁⟩).trans
      (Tori.toSkeleton_colourPullback _ _)).symm) ?_).mp h₁
    rw [hl, map_prod]
    exact (Fintype.prod_equiv Equiv.ulift _ _ fun j => alongMap_weightValue P κ l _ _).symm
  obtain ⟨m, hm, h'⟩ := exists_pow_eq_of_isOrderedZeros (ha := hβ) M hφ hβ₁ hβt hξ hM hy e he hx hl₀
    key
  exact ⟨m, hm, (congrArg (· ^ m) (Tori.toSkeleton_colourPullback _ _)).trans h'⟩

end SatakeTheory.MainEquivalence

end
