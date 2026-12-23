import Canon.Lemmas.MainEquivalence.Coefficients.Proofs.InverseCoefficients
import Canon.Lemmas.MainEquivalence.Kernels.Proofs.CentralKernels
import Canon.Lemmas.MainEquivalence.Kernels.Proofs.LoopPoints

/-!
# Values of convolutions with central coweights

Let `Θ` give the values of crystals at the bundles that loops make of a bundle, and let `T` become
the convolution with a central coweight `κ` under `Θ`.  Then the value of `T` at the bundle of a
loop `g` is the value at the bundle of `t ^ (-κ) g`.

## Main results

* `SatakeTheory.MainEquivalence.HasKernel.nonempty_loopPoint_iso`: values at loops.
* `SatakeTheory.MainEquivalence.RegluedRoot.HasValues.nonempty_iso_of_loops`: values at bundles.
-/

noncomputable section

universe w u

open CategoryTheory Opposite AlgebraicGeometry DerivedGeometry HopfAlgebra LanglandsTheory
  LanglandsSatake LanglandsSpectral LanglandsStatement SatakeTheory.OneLabel
open ClassicalLanglands (OffPoint bunStack pointCover pushforwardDModule)
open DerivedCategory (singleFunctor)
open DerivedGeometry.ClassicalPrestack (deRhamMap ofFunctor)
open DerivedGeometry.Prestack (QCoh isStableCategory_qcoh schemeDeRham structureSheaf
  underlyingPullback)
open DerivedGeometry.SmoothCrystals (fromKFlat qcQuasiIso)
open LanglandsTheory.CrystalPoint (isSeparated_of_fullSubcategory schemePrestack
  smooth_of_fullSubcategory)
open SatakeTheory.CoarseFunctor
open SatakeTheory.CoarseFunctor.Joint (chartComplex derivedPullback)
open SatakeTheory.PointFibre (ratPoint)

namespace CategoryTheory.Functor

variable {𝒟 A A' B B' C : Type*} [Category* 𝒟] [Category* A] [Category* A'] [Category* B]
  [Category* B'] [Category* C] {T : 𝒟 ⥤ 𝒟} {Θ : 𝒟 ⥤ A}

/-- Compare functors after an equivalence. -/
theorem nonempty_iso_of_squares {a : A ⥤ B} {a' : A' ⥤ B'} (ha : a'.IsEquivalence) {p p' : A ⥤ A'}
    {q q' : B ⥤ B'} {Φ : B ⥤ B} (i : p ⋙ a' ≅ a ⋙ q) (i' : p' ⋙ a' ≅ a ⋙ q')
    (hT : Nonempty (T ⋙ Θ ⋙ a ≅ Θ ⋙ a ⋙ Φ)) (h : Nonempty (Φ ⋙ q ≅ q')) {x : A' ⥤ C}
    {r r' : A ⥤ C} (c : p ⋙ x ≅ r) (c' : p' ⋙ x ≅ r') : Nonempty (T ⋙ Θ ⋙ r ≅ Θ ⋙ r') := by
  obtain ⟨j⟩ := hT
  obtain ⟨l⟩ := h
  have d : (T ⋙ Θ ⋙ p) ⋙ a' ≅ (Θ ⋙ p') ⋙ a' :=
    isoWhiskerLeft (T ⋙ Θ) i ≪≫ isoWhiskerRight j q ≪≫ isoWhiskerLeft (Θ ⋙ a) l ≪≫
      isoWhiskerLeft Θ i'.symm
  exact ⟨isoWhiskerLeft (T ⋙ Θ) c.symm ≪≫ isoWhiskerRight
    (((FullyFaithful.ofFullyFaithful a').whiskeringRight _).preimageIso d) x ≪≫ isoWhiskerLeft Θ c'⟩

end CategoryTheory.Functor

namespace SatakeTheory.MainEquivalence

attribute [local instance] smooth_of_fullSubcategory isSeparated_of_fullSubcategory
  zariskiTopologyPoints

/-- Compare functors with the values of others after changes of algebras. -/
theorem nonempty_iso_of_values {k : Type u} [Field k] [CharZero k]
    [∀ (R : Type u) [CommRing R] [Algebra k R],
      HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]
    {S A A' : CommAlgCat.{u} k} [Algebra.Smooth k S] [Algebra.Smooth k A] [Algebra.Smooth k A']
    {m : S ⟶ A} {m' : S ⟶ A'} {n : A' ⟶ A} (h : m' ≫ n = m) {𝒟 𝒜 ℬ : Type*} [Category* 𝒟]
    [Category* 𝒜] [Category* ℬ] {T : 𝒟 ⥤ 𝒟} {Θ : 𝒟 ⥤ 𝒜} {Ξ : 𝒟 ⥤ ℬ}
    {a a' : 𝒜 ⥤ DerivedCategory (ModuleCat.{u} (differentialOperators k S))} {q q' : ℬ ⥤ _}
    (i : T ⋙ Θ ⋙ a ≅ Θ ⋙ a') (j : Θ ⋙ a ⋙ derivedPullback m.hom ≅ Ξ ⋙ q)
    (j' : Θ ⋙ a' ⋙ derivedPullback m'.hom ≅ Ξ ⋙ q') :
    Nonempty (Ξ ⋙ q' ⋙ derivedPullback n.hom ≅ T ⋙ Ξ ⋙ q) := by
  subst h
  exact ⟨Functor.isoWhiskerRight j'.symm (derivedPullback n.hom) ≪≫
    Functor.isoWhiskerLeft (Θ ⋙ a') (Joint.derivedPullbackComp m'.hom n.hom) ≪≫
    Functor.isoWhiskerRight i.symm (derivedPullback (m' ≫ n).hom) ≪≫ Functor.isoWhiskerLeft T j⟩

/-- A functor that is an inverse image of crystals at a point has there the values at the image of
the point. -/
theorem nonempty_chartComplex_iso_of_pullback {k : Type u} [Field k] [CharZero k]
    [∀ (R : Type u) [CommRing R] [Algebra k R],
      HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))] {W : ClassicalPrestack k}
    {𝒟 : Type*} [Category* 𝒟] {T : 𝒟 ⥤ 𝒟} {Θ : 𝒟 ⥤ StableHomotopy (isStableCategory_qcoh W.deRham)}
    {Φ : sheafColours W.deRham ⥤ sheafColours W.deRham}
    (hT : Nonempty (T ⋙ Θ ⋙ toSheafColours _ ≅ Θ ⋙ toSheafColours _ ⋙ Φ)) {v v' : W.obj}
    [Algebra.Smooth k (W.p.obj v)] [Algebra.Smooth k (W.p.obj v')]
    {τ : W.toBasedCategory ⥤ᵇ W.toBasedCategory}
    (h : Nonempty (Φ ⋙ colourPullback (deRhamMap (pointsTo v)) ≅
      colourPullback (deRhamMap ((pointsTo v).comp τ)))) (g : v' ⟶ τ.obj v)
    {φ : W.p.obj v' ⟶ W.p.obj v} [hφ : W.p.IsHomLift φ g] :
    Nonempty (T ⋙ Θ ⋙ chartComplex v ≅ Θ ⋙ chartComplex v' ⋙ derivedPullback φ.hom) := by
  let e : (coyoneda.obj (op (W.p.obj v))).Elements := ⟨_, 𝟙 _⟩
  have h₁ : W.p.IsHomLift (𝟙 (W.p.obj v)) (pointLiftHom v e) :=
    (W.exists_lift v e.2).choose_spec.choose_spec
  have h₂ : W.p.IsHomLift (𝟙 (W.p.obj v)) (τ.map (pointLiftHom v e)) := (τ.isHomLift_iff _ _).2 h₁
  have h₃ : W.p.IsHomLift φ (g ≫ τ.map (pointLiftHom v e)) := by
    rw [← Category.comp_id φ]
    infer_instance
  have : Algebra.Smooth k ((ofFunctor (coyoneda.obj (op (W.p.obj v)))).p.obj e) :=
    inferInstanceAs (Algebra.Smooth k (W.p.obj v))
  obtain ⟨c⟩ := Joint.nonempty_hoPull_chartComplex_iso (pointsTo v) (x := e) (pointLiftHom v e)
    (hφ := h₁)
  obtain ⟨c'⟩ := Joint.nonempty_hoPull_chartComplex_iso ((pointsTo v).comp τ) (x := e)
    (g ≫ τ.map (pointLiftHom v e)) (hφ := h₃)
  obtain ⟨d⟩ := Joint.nonempty_chartComplex_iso (𝟙 v)
  rw [W.p.map_id] at d
  exact Functor.nonempty_iso_of_squares (InfinityCat.Operators.isEquivalence_underlyingToColours _)
    (toSheafColoursIso (deRhamMap (pointsTo v)))
      (toSheafColoursIso (deRhamMap ((pointsTo v).comp τ))) hT h (c ≪≫ d) c'

/-- **Values at the bundles that two loops make of a bundle**: a functor that takes the values at
one loop to those at the other one does so for crystals with these values. -/
theorem RegluedRoot.HasValues.nonempty_iso_of_loops {k H : Type u} [Field k] [IsAlgClosed k]
    [CharZero k] [CommRing H] [HopfAlgebra k H]
    [∀ (R : Type u) [CommRing R] [Algebra k R],
      HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]
    {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
    {L : StackLine (bunStack X (hopfGroup k H))} {x : testScheme (CommAlgCat.of k k) ⟶ X}
    {t : X.left.presheaf.stalk (ratPointImage (ratPoint x))} {ht : IsUniformizerAt (ratPoint x) t}
    {Q : OffPoint (hopfGroup k H) (pointCover ht)}
    {c₀ : RegluedRoot L Q (𝟙 Q.algebra) (loopSection k H Q.algebra 1)} {𝒟 : Type*} [Category* 𝒟]
    {T : 𝒟 ⥤ 𝒟} {Θ : 𝒟 ⥤ StableHomotopy
      (isStableCategory_qcoh ((framedChains k H 1).prod (sliceBase c₀.point)).deRham)}
    {Ξ : 𝒟 ⥤ StableHomotopy (isStableCategory_qcoh (squareRootGerbe L).deRham)}
    {S : CommAlgCat.{u} k} [hS : Algebra.Smooth k S] {f : Q.algebra ⟶ S} {g g' : LoopGroup k H S}
    (h :
      haveI : ∀ l, Algebra.Smooth k
        (((framedChains k H 1).prod (sliceBase c₀.point)).p.obj (c₀.loopPoint f l)) := fun _ => hS
      Nonempty (T ⋙ Θ ⋙ chartComplex (c₀.loopPoint f g) ≅ Θ ⋙ chartComplex (c₀.loopPoint f g')))
    {c : RegluedRoot L Q f (loopSection k H S g)}
    [Algebra.Smooth k ((squareRootGerbe L).p.obj c.point)] (hc : c₀.HasValues Θ Ξ c)
    {c' : RegluedRoot L Q f (loopSection k H S g')}
    [Algebra.Smooth k ((squareRootGerbe L).p.obj c'.point)] (hc' : c₀.HasValues Θ Ξ c') :
    Nonempty (Ξ ⋙ chartComplex c'.point ⋙ derivedPullback (c'.inv ≫ c.hom.map).hom ≅
      T ⋙ Ξ ⋙ chartComplex c.point) := by
  obtain ⟨i⟩ := h
  obtain ⟨j⟩ := hc
  obtain ⟨j'⟩ := hc'
  exact nonempty_iso_of_values (S := S) (A := (squareRootGerbe L).p.obj c.point)
    (A' := (squareRootGerbe L).p.obj c'.point) (m := c.hom.map) (m' := c'.hom.map)
    (@IsIso.hom_inv_id_assoc _ _ _ _ c'.hom.map c'.isIso _ c.hom.map) i j j'

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [ConnectedSpace (PrimeSpectrum H)] {ρ : MatrixRealisation k H} {Λ : Type u} [AddCommGroup Λ]
  [Module.Free ℤ Λ] [Module.Finite ℤ Λ] {P : BorelTorus k H Λ} {κ : Λ →+ ℤ}
  (hκ : ∀ α ∈ P.positiveRoots, κ α = 0) (hH : IsReductive k H)
  [∀ Y : (smoothSeparatedFiniteType k).FullSubcategory, HasDerivedCategory.{w} (DModule Y.obj)]
  {E : ∀ Y : (smoothSeparatedFiniteType k).FullSubcategory, DerivedCategory (DModule Y.obj) ⥤
    SSet.hoFunctor.obj (QCoh (schemePrestack Y.obj).deRham : SSet.{u + 1})}
  (hE : ∀ Y, IsCrystalComparison Y (E Y))
  {hP : ∀ N M, ρ.IsSatakeModule P N M →
      ρ.IsSatakeModule P (N + 1) ((pushforwardDModule (ρ.ambientInclusion N k)).obj M)}
  {K : LatticeCrystals ρ (P := ρ.IsSatakeModule P)
    (F := fun N => pushforwardDModule (ρ.ambientInclusion N k)) hP}
  (hKE : K.crystal = levelCrystal ρ P E) {V : ρ.SatakeCategory P}
  (hV : ρ.IsIntersectionCohomologySystem P κ V)
  (hloc : ∀ Y : (smoothSeparatedFiniteType k).FullSubcategory,
    (fromKFlat Y.obj ⋙ DerivedCategory.Q).IsLocalization
      ((qcQuasiIso Y.obj).inverseImage (fromKFlat Y.obj)))
  (hpull : ∀ {Y Z : (smoothSeparatedFiniteType k).FullSubcategory} (f : Z ⟶ Y),
    Nonempty (transferKFlat f.hom ⋙ (fromKFlat Z.obj ⋙ DerivedCategory.Q) ⋙ E Z ≅
      ((fromKFlat Y.obj ⋙ DerivedCategory.Q) ⋙ E Y) ⋙
        (SSet.hoFunctor.map (underlyingPullback ((schemeDeRham k).map f.hom))).toFunctor))
  (hE₀ : ∀ Y : (smoothSeparatedFiniteType k).FullSubcategory,
    Nonempty ((E Y).obj ((singleFunctor _ 0).obj (DModule.structureSheaf Y.obj)) ≅
      SSet.hoObj (structureSheaf (schemePrestack Y.obj).deRham)))
  (hρ : IsSelfDual ρ)
  [∀ (R : Type u) [CommRing R] [Algebra k R],
    HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]
  {𝒟 : Type*} [Category* 𝒟] {T : 𝒟 ⥤ 𝒟}

include hκ hH hE hKE hV hloc hpull hE₀ hρ

/-- **Convolution with a central coweight** translates loops. -/
theorem HasKernel.nonempty_loopPoint_iso {Z : ClassicalPrestack k} {b : Z.obj}
    {Θ : 𝒟 ⥤ StableHomotopy
      (isStableCategory_qcoh ((framedChains k H 1).prod (sliceBase b)).deRham)}
    {Φ : sheafColours ((framedChains k H 1).prod (sliceBase b)).deRham ⥤
      sheafColours ((framedChains k H 1).prod (sliceBase b)).deRham}
    (hΦ : HasKernel (deRhamMap (timesMap (framedRestrict k H ![(0 : Fin 2)]) (sliceBase b)))
      (deRhamMap (timesMap (framedRestrict k H ![(1 : Fin 2)]) (sliceBase b)))
      ((colourPullback (deRhamMap (prodFst _ (sliceBase b)))).obj (satakeKernel K V)) Φ)
    (hT : Nonempty (T ⋙ Θ ⋙ toSheafColours _ ≅ Θ ⋙ toSheafColours _ ⋙ Φ)) {S : CommAlgCat.{u} k}
    (f : Z.p.obj b ⟶ S) (g : LoopGroup k H S)
    [hg : Algebra.Smooth k (((framedChains k H 1).prod (sliceBase b)).p.obj (loopPoint b f g))]
    [hg' : Algebra.Smooth k (((framedChains k H 1).prod (sliceBase b)).p.obj
      (loopPoint b f (constantLoop k H S (P.loopPoint κ)⁻¹ * g)))] :
    Nonempty (T ⋙ Θ ⋙ chartComplex (loopPoint b f g) ≅
      Θ ⋙ chartComplex (loopPoint b f (constantLoop k H S (P.loopPoint κ)⁻¹ * g))) := by
  let v' := loopPoint b f (constantLoop k H S (P.loopPoint κ)⁻¹ * g)
  obtain ⟨i⟩ := nonempty_chartComplex_iso_of_pullback hT (v' := v')
    (hΦ.nonempty_iso_of_central hκ hH hE hKE hV hloc hpull hE₀ hρ (loopPoint b f g)) (𝟙 v')
    (φ := 𝟙 _) (hφ := IsHomLift.id rfl)
  obtain ⟨d⟩ := Joint.nonempty_chartComplex_iso (𝟙 v')
  rw [((framedChains k H 1).prod (sliceBase b)).p.map_id] at d
  exact ⟨i ≪≫ Functor.isoWhiskerLeft Θ d⟩

end SatakeTheory.MainEquivalence

end
