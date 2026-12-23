import Canon.Lemmas.MainEquivalence.Commutators.Proofs.HeckeCommutators
import Canon.Lemmas.MainEquivalence.DegreeParts.Proofs.CollidedColours
import Canon.Lemmas.MainEquivalence.DegreeParts.Proofs.ConeCollisions
import Canon.Lemmas.MainEquivalence.DegreeParts.Proofs.ConeProducts
import Canon.Lemmas.MainEquivalence.Hecke.Proofs.SplitSheaves
import Canon.Lemmas.MainEquivalence.StandardChains.Proofs.CollidingUnits

/-!
# Values at glued modifications

A modification of bundles is glued at its labels by a cocharacter.  Two sheaves near tuples of
points with a map that splits where points coincide have Hecke colours with the same value there, if
the values of the second one are invertible at the loops of multiples of the cocharacter.  This
holds for the functions of a degree on the cone of highest weight vectors and the product of the
functions of weight one, when the cocharacter is the highest weight.

## Main results

* `MainEquivalence.pullbackClass_satake_eq_of_isGluedBy`: two sheaves with a map that splits.
* `MainEquivalence.pullbackClass_satake_nearPoint_eq`: **the functions of a degree on the cone.**
-/

noncomputable section

universe w u

open CategoryTheory MonoidalCategory Opposite Simplicial SSet AlgebraicGeometry HopfAlgebra
  DerivedGeometry InfinityCat LanglandsStatement LanglandsTheory LanglandsSpectral
open ClassicalLanglands hiding schemePrestack
open LanglandsTheory.CrystalPoint (smooth_of_fullSubcategory isSeparated_of_fullSubcategory
  schemePrestack)
open DerivedGeometry.ClassicalPrestack (deRhamMap)
open DerivedGeometry.Prestack hiding deRhamMap
open LanglandsTheory.RanTuples (Labels)
open LanglandsStatement.FactorisationOperation (identity)
open SatakeTheory SatakeTheory.CoarseFunctor SatakeTheory.DerivedFoundations SatakeTheory.HeckeKernel
open SatakeTheory.LocalHecke SatakeTheory.MainEquivalence SatakeTheory.OneLabel SatakeTheory.OpenWindow
open SatakeTheory.Parabolic SatakeTheory.Tori
open SSet.Truncated (HomotopyCategory)
open scoped TensorProduct

namespace MainEquivalence

attribute [local instance high] containsZero_isQuasicoherentDModule
attribute [local instance] smooth_of_fullSubcategory isSeparated_of_fullSubcategory

section Glued

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FinitePresentation k H] [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom] {W : Prestack k}
  (hL : leftFibrations (nerveMap (RootedChainPoint.toBase k H X))) (hH : IsReductive k H)
  [InnerFibration (sheafFamily.proj (automorphicPoints.toOperation k H X)
    (automorphicPoints.toAlgebras k H X))]
  [InnerFibration (automorphicFamily.proj k H X)]
  {L : StackLine (bunStack X (hopfGroup k H))} {χ : RatioFamily.{u, u + 1} L} {hχ : IsDetRatio χ}
  (hG : leftFibrations (nerveMap (HeckeChain.toBase χ hχ))) {n s : ℕ} {e : Fin (n + 1) → Fin s}
  {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ] {T : BorelTorus k H Λ}
  {κ : Λ →+ ℤ} {S : representationFamily X W ⟶ (automorphicFamily k H X : SSet.{u + 1})}
  (hS : PreservesValuesAndColimits (representationFamily.proj X W) (automorphicFamily.proj k H X) S)

include hS hH in
/-- **The values of two sheaves at a modification glued by a cocharacter** agree if there is a map
between the sheaves that splits where points coincide. -/
theorem pullbackClass_satake_eq_of_isGluedBy
    {N N' : (QCoh (spreadPrestack X W (Labels.{u} n)) : SSet.{u + 1}) _⦋0⦌} {μ : hoObj N ⟶ hoObj N'}
    (hμ : ∀ {r : ℕ} {q : Fin (n + 1) → Fin (r + 1)}, Function.Surjective q →
      IsSplitEpi ((sheafPullback (distinctSpreadInclusion X W _ ≫
        spreadDiagonal X W fun i : Labels.{u} n => (⟨q i.down⟩ : Labels.{u} r))).map μ))
    {x y : TwistedHo k H X}
    (hx' : x = HomotopyCategory.mk (S.app _ ((fromSpreadSheaves X W n).app _ N).1))
    (hy' : y = HomotopyCategory.mk (S.app _ ((fromSpreadSheaves X W n).app _ N').1))
    (hx : (twistedIndex k H X).obj x = FactorisationOperad.single (heckeColour.{u} n))
    (hy : (twistedIndex k H X).obj y = FactorisationOperad.single (heckeColour.{u} n))
    {c : ℕ → SheafClasses (localFibre hL (identity (heckeColour.{u} 0))).deRham}
    (hc : ∀ {r : ℕ} {q : Fin (n + 1) → Fin (r + 1)} (hq : Function.Surjective q),
      HasValuesAlong hL (S.app _ ((fromSpreadSheaves X W n).app _ N').1) hq
        fun j => c (Nat.card {i // q i = j}))
    (hu : ∀ (n) {V : X.left.Opens} {s : Γ(X.left, V)} (hV : IsAffineOpen V)
      (hs : IsCoordinate X.hom s) {b : (openGrassmannian H V).obj}
      [Algebra.Smooth k ((openGrassmannian H V).p.obj b)]
      (_ : (movingClass hV hs).cls b = loopTorsorClass k H _ (loopTranslation T (n • κ) _))
      (p : PrimeSpectrum ((openGrassmannian H V).p.obj b)),
      ∃ (v : (localFibre hL (identity (heckeColour.{u} 0))).obj) (m : openPointChain hL b ⟶ v),
        ((localFibre hL _).p.map m).hom.toRingHom.Smooth ∧
        p ∈ Set.range (PrimeSpectrum.comap ((localFibre hL _).p.map m).hom.toRingHom) ∧
        IsUnit (pullbackClass (deRhamMap (pointsTo v)) (c n)))
    {a : (labelsActionFibre L e).obj} (ha : IsGluedBy T κ ((labelsModification L e).obj a))
    [Algebra.FiniteType k ((localFibre hL (identity (heckeColour.{u} n))).p.obj
      ((labelsChainDisc hL hG e).obj a))]
    (h₁ : IsUnit (pullbackClass (deRhamMap (pointsTo ((labelsChainDisc hL hG e).obj a)))
      (pullbackClass (chainsIso hL (identity (heckeColour.{u} n))).hom
        (crystalClass hL hx (alone (heckeColour.{u} n)))))) :
    pullbackClass (deRhamMap (pointsTo ((labelsChainDisc hL hG e).obj a))) (pullbackClass
      (chainsIso hL (identity (heckeColour.{u} n))).hom
        (crystalClass hL hx (alone (heckeColour.{u} n)))) =
    pullbackClass (deRhamMap (pointsTo ((labelsChainDisc hL hG e).obj a))) (pullbackClass
      (chainsIso hL (identity (heckeColour.{u} n))).hom
        (crystalClass hL hy (alone (heckeColour.{u} n)))) :=
  pullbackClass_satake_eq_of_isSplitEpi hS hL hH hμ hx' hy' hx hy h₁ fun hq _ m _ _ _ hp hl =>
    exists_isUnit_of_isGluedBy hL hH hG hy' hy (hc hq) (fun _ => hu _) ha m hp hl

end Glued

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [Algebra.FinitePresentation k H] [ConnectedSpace (PrimeSpectrum H)]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  (hH : IsReductive k H) (𝒜 : HalfFormAtlas X) (F : AdjointForm k H)
  {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ] {T : BorelTorus k H Λ}
  {σ : MatrixRealisation k H} (hσ : IsSelfDual σ)
  (hL : leftFibrations (nerveMap (RootedChainPoint.toBase k H X)))
  [∀ Y : (smoothSeparatedFiniteType k).FullSubcategory, HasDerivedCategory.{w} (DModule Y.obj)]
  {E : ∀ Y : (smoothSeparatedFiniteType k).FullSubcategory, DerivedCategory (DModule Y.obj) ⥤
    HoCrystals (schemePrestack Y.obj)} (hE : ∀ Y, IsCrystalComparison Y (E Y))
  (hloc : ∀ Y : (smoothSeparatedFiniteType k).FullSubcategory,
    (SmoothCrystals.fromKFlat Y.obj ⋙ DerivedCategory.Q).IsLocalization
      ((SmoothCrystals.qcQuasiIso Y.obj).inverseImage (SmoothCrystals.fromKFlat Y.obj)))
  (hpull : ∀ {Y Z : (smoothSeparatedFiniteType k).FullSubcategory} (f : Z ⟶ Y),
    Nonempty (transferKFlat f.hom ⋙ (SmoothCrystals.fromKFlat Z.obj ⋙ DerivedCategory.Q) ⋙ E Z ≅
      ((SmoothCrystals.fromKFlat Y.obj ⋙ DerivedCategory.Q) ⋙ E Y) ⋙
        (SSet.hoFunctor.map (underlyingPullback ((Prestack.schemeDeRham k).map f.hom))).toFunctor))
  (hE₀ : ∀ Y : (smoothSeparatedFiniteType k).FullSubcategory,
    Nonempty ((E Y).obj ((DerivedCategory.singleFunctor _ 0).obj (DModule.structureSheaf Y.obj)) ≅
      hoObj (structureSheaf (schemePrestack Y.obj).deRham)))
  [InnerFibration (sheafFamily.proj (automorphicPoints.toOperation k H X)
    (automorphicPoints.toAlgebras k H X))]
  [InnerFibration (automorphicFamily.proj k H X)]
  {L : StackLine (bunStack X (hopfGroup k H))} {χ : RatioFamily.{u, u + 1} L} {hχ : IsDetRatio χ}
  (hG : leftFibrations (nerveMap (HeckeChain.toBase χ hχ)))
  -- the dual group and the cone
  {A Λd : Type u} [CommRing A] [HopfAlgebra k A] [Algebra.FiniteType k A]
  [ConnectedSpace (PrimeSpectrum A)] [AddCommGroup Λd] [Module.Free ℤ Λd] [Module.Finite ℤ Λd]
  {BG BL Z : Prestack k} {η : classifyingPoints k A ⟶ BG.obj}
  {ηL : classifyingPoints k (AddMonoidAlgebra k ℤ) ⟶ BL.obj} {Td : BorelTorus k A Λd} {l : Λd →+ ℤ}
  {g : GroupLike k (ParabolicFunctions Td.torus l)} {c : (SheafClasses BL)ˣ}
  {ζ' : (ClassicalPrestack.quotient (affineAction (invariantCoaction
    (graphHom (Bialgebra.Quotient.mkBialgHom (R := k)
      (attractorIdeal (innerAction Td.torus) l)) g)))).animatedPoints ⟶ Z.obj}
  {f : Z ⟶ prod BG BL} {S : representationFamily X BG ⟶ (automorphicFamily k H X : SSet.{u + 1})}

include hE hloc hpull hE₀ in
/-- **The values at a modification glued by the highest weight**: the functions of a degree on the
cone have the value of the product of the functions of weight one. -/
theorem pullbackClass_satake_nearPoint_eq (hA : IsReductive k A) (hη : IsClassifyingStack k A η)
    (hηL : IsClassifyingStack k _ ηL) (hl : Td.IsDominant l)
    (hf : IsAffineQuotient (productClassifyingMap η ηL) _ ζ' f)
    (hc : IsRepresentationClass ηL (degreeZero (characterComodule
      (AddMonoidAlgebra.single (-1 : ℤ) (1 : k)) (AddMonoidAlgebra.isGroupLikeElem_single_one _)))
        (c : SheafClasses BL))
    {V : ℕ → FDComod.{u, u} k A} [∀ n, Simple (V n)] {v : ∀ n, V n} (hv₀ : ∀ n, v n ≠ 0)
    (hv : ∀ n, (Ideal.Quotient.mkₐ k
      (attractorIdeal (innerAction Td.torus) l)).toLinearMap.lTensor (V n) ((V n).coact (v n)) =
        v n ⊗ₜ[k] ((g ^ n : GroupLike k _) : ParabolicFunctions Td.torus l))
    {𝒱 𝒱' : ℕ → sheafColours BG} [∀ n, ExactPairing (𝒱 n) (𝒱' n)]
    (h𝒱 : ∀ n, IsRepresentationClass η (degreeZero (V n)) (toSkeleton (𝒱 n)))
    {b : qcohHo.obj (op (ranSpread X (prod BG BL)))}
    {β : (sheafPullback (ranSpreadMap X f)).obj b ⟶ Tori.unitSheaf (ranSpread X Z)}
    (D : FunctionDegrees c β) (π : point k ⟶ BL) {m : ℕ}
    -- the Satake map and its kernels
    (hS : PreservesValuesAndColimits (representationFamily.proj X BG)
      (automorphicFamily.proj k H X) S)
    {U : ℕ → FDComod.{u, u} k A}
    (hU : ∀ n, IsRepresentationClass η (degreeZero (U n)) (toSkeleton (𝒱' n)))
    {J : ℕ → HoCrystals (localFibre hL (identity (heckeColour.{u} 0)))}
    (hJ : ∀ n, IsKernelUpToLine hL η S (U n) (J n)) {κ : Λ →+ ℤ} (hκ : T.IsDominant κ)
    (hJκ : ∀ n {V : X.left.Opens} {s : Γ(X.left, V)} (hV : IsAffineOpen V)
      (hs : IsCoordinate X.hom s), HasWeightWindows hV hs hH 𝒜 F hL T hσ E (J n) (n • κ))
    -- the two colours and the chain
    {N N' : (QCoh (spreadPrestack X BG (Labels.{u} m)) : SSet.{u + 1}) _⦋0⦌}
    (hN : Prestack.sheafClass N = spreadClass X fun _ => toSkeleton (𝒱' 1))
    (hN' : Prestack.sheafClass N' = toSkeleton (D.nearPoint π m).obj) {x y : TwistedHo k H X}
    (hx' : x = HomotopyCategory.mk (S.app _ ((fromSpreadSheaves X BG m).app _ N).1))
    (hy' : y = HomotopyCategory.mk (S.app _ ((fromSpreadSheaves X BG m).app _ N').1))
    (hx : (twistedIndex k H X).obj x = FactorisationOperad.single (heckeColour.{u} m))
    (hy : (twistedIndex k H X).obj y = FactorisationOperad.single (heckeColour.{u} m))
    {s : ℕ} {e : Fin (m + 1) → Fin s} {a : (labelsActionFibre L e).obj}
    (ha : IsGluedBy T κ ((labelsModification L e).obj a))
    [Algebra.FiniteType k ((localFibre hL (identity (heckeColour.{u} m))).p.obj
      ((labelsChainDisc hL hG e).obj a))]
    (h₁ : IsUnit (pullbackClass (deRhamMap (pointsTo ((labelsChainDisc hL hG e).obj a)))
      (pullbackClass (chainsIso hL (identity (heckeColour.{u} m))).hom
        (crystalClass hL hx (alone (heckeColour.{u} m)))))) :
    pullbackClass (deRhamMap (pointsTo ((labelsChainDisc hL hG e).obj a))) (pullbackClass
      (chainsIso hL (identity (heckeColour.{u} m))).hom
        (crystalClass hL hx (alone (heckeColour.{u} m)))) =
    pullbackClass (deRhamMap (pointsTo ((labelsChainDisc hL hG e).obj a))) (pullbackClass
      (chainsIso hL (identity (heckeColour.{u} m))).hom
        (crystalClass hL hy (alone (heckeColour.{u} m)))) := by
  obtain ⟨ν, hν⟩ := exists_hom_nearPoint_cone hA hη hηL hl hf hc hv₀ hv h𝒱 D π hN hN'
  choose t ht hJt using hJ
  refine pullbackClass_satake_eq_of_isGluedBy hL hH hG hS hν hx' hy' hx hy
    (c := fun n => pullbackClass (deRhamMap (stepPoint hL)) (Prestack.sheafClass (t n)) *
      Prestack.sheafClass (J n).as.as) (fun {r q} hq => hasValuesAlong_of_representations hL
      (isCoCartesianFibration_automorphicFamily X hH) hS hq
        (U := fun j => U (Nat.card {i // q i = j})) (fun j => hU _) ?_ fun j => hJt _)
    (fun n {V s} hV hs {b} _ hb p => ?_) ha h₁
  · let φ : Labels.{u} m → Labels.{u} r := fun i => ⟨q i.down⟩
    have key := D.pullbackClass_nearPoint_cone (q := φ)
      (fun j => ⟨⟨(hq j.down).choose⟩, congrArg ULift.up (hq j.down).choose_spec⟩) hA hη hηL hl hf
        hc π (fun j => hv₀ _) (fun j => hv _) (𝒱' := fun j => 𝒱' (Nat.card {i // φ i = j}))
          fun j => h𝒱 _
    rw [hN']
    refine key.trans (Fintype.prod_equiv Equiv.ulift _ _ fun j => ?_)
    have h : Nat.card {i // φ i = j} = Nat.card {i // q i = j.down} :=
      Nat.card_congr (Equiv.ulift.subtypeEquiv fun i => ULift.ext_iff)
    rw [h]
    rfl
  · obtain ⟨v, μ, hμ, hp, hv⟩ := exists_class_eq_shift_of_openClass hH 𝒜 F hσ hE hloc hpull hE₀
      (fun α hα => nsmul_nonneg (hκ α hα) n) (hJκ n hV hs) (w := openPointChain hL b)
      (isReduced_of_smooth k ((openGrassmannian H V).p.obj b)) (f := b.obj.obj.frame) hb p
    refine ⟨v, μ, hμ, hp, ?_⟩
    rw [map_mul, hv]
    exact (((RK1.isUnit_sheafClass (ht n)).map _).map _).mul
      (isUnit_toSkeleton_of_iso_shift ⟨.refl _⟩)

end MainEquivalence

end
