import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Convolution.Proofs.CompactProducts
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Convolution.Proofs.GraphExtensions
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Convolution.Proofs.GraphLinks
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Convolution.Proofs.ProductScalars
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Duality.LoopProducts
import Canon.Lemmas.TensorCat.Equivalence.Linear

/-!
# Products of the sheaves of the Satake category on chains of loops

The maps out of convolution products of the Satake category are classes on the graphs of loops.  So
the sheaves of the Satake category on pairs of bundles have products on chains of three bundles,
natural, and associative up to constants that depend on the levels alone.

## Main results

* `SatakeTheory.hasTransposedHoms_of_isEquivalence`: transposed maps of simple objects.
* `SatakeTheory.OneLabel.nonempty_loopMultiplication_satakeCrystal`: products from classes.
* `SatakeTheory.OneLabel.nonempty_satakeMultiplication`: the products.
-/

noncomputable section

universe w u

open CategoryTheory Limits AlgebraicGeometry DerivedGeometry LanglandsStatement LanglandsSatake
  LanglandsSatake.PairingWindows MonoidalCategory TensorCat
open CategoryTheory.Abelian (Ext)
open ClassicalLanglands (pushforwardDModule)
open DerivedGeometry.Prestack (schemeDeRham)
open DerivedGeometry.SmoothCrystals (fromKFlat qcQuasiIso)
open LanglandsTheory.CrystalPoint (schemePrestack smooth_of_fullSubcategory
  isSeparated_of_fullSubcategory)
open LanglandsSpectral (toSheafColours colourPullback)

namespace SatakeTheory

/-- Simple objects of a category that is equivalent to the representations of a connected reductive
group have transposed maps. -/
theorem hasTransposedHoms_of_isEquivalence {k A : Type u} [Field k] [CharZero k] [IsAlgClosed k]
    [CommRing A] [HopfAlgebra k A] [Algebra.FiniteType k A] [ConnectedSpace (PrimeSpectrum A)]
    (hA : HopfAlgebra.IsReductive k A) {C : Type*} [Category* C] [MonoidalCategory C]
    [Preadditive C] [Linear k C] (S : FDComod.{u, u} k A ⥤ C) [S.Monoidal] [S.IsEquivalence]
    [S.Additive] [S.Linear k] {I : Type*} {s : I → C} (hs : ∀ i, Simple (s i)) :
    HasTransposedHoms k s := by
  have : S.asEquivalence.functor.Additive := ‹S.Additive›
  have : S.asEquivalence.functor.Linear k := ‹S.Linear k›
  let _ : S.asEquivalence.functor.Monoidal := ‹S.Monoidal›
  let _ := S.asEquivalence.inverseMonoidal
  exact .of_map S.asEquivalence.inverse
    (hasTransposedHoms hA fun i => simple_obj S.asEquivalence.inverse (s i))

namespace OneLabel

attribute [local instance] smooth_of_fullSubcategory isSeparated_of_fullSubcategory additiveColours
  monoidalPreadditive_colours additive_colourPullback SheafOfModules.hasExt isIso_compMap_app
  isIso_idMap_app isIso_theta isIso_assocM additiveCrystals

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [ConnectedSpace (PrimeSpectrum H)] (hH : HopfAlgebra.IsReductive k H)
  {ρ : MatrixRealisation k H} (hρ : IsSelfDual ρ) {X : Type u} [AddCommGroup X] [Module.Free ℤ X]
  [Module.Finite ℤ X] {P : HopfAlgebra.BorelTorus k H X}
  (hdec : ρ.IsSumOfIntersectionCohomologyAtLevels P)
  [∀ Y : (smoothSeparatedFiniteType k).FullSubcategory, HasDerivedCategory.{w} (DModule Y.obj)]
  {E : ∀ Y : (smoothSeparatedFiniteType k).FullSubcategory, DerivedCategory (DModule Y.obj) ⥤
    SSet.hoFunctor.obj (Prestack.QCoh (schemePrestack Y.obj).deRham : SSet.{u + 1})}
  (hE : ∀ Y, IsCrystalComparison Y (E Y))
  (hloc : ∀ Y : (smoothSeparatedFiniteType k).FullSubcategory,
    (fromKFlat Y.obj ⋙ DerivedCategory.Q).IsLocalization
      ((qcQuasiIso Y.obj).inverseImage (fromKFlat Y.obj)))
  (hpull : ∀ {Y Z : (smoothSeparatedFiniteType k).FullSubcategory} (f : Z ⟶ Y),
    Nonempty (transferKFlat f.hom ⋙ (fromKFlat Z.obj ⋙ DerivedCategory.Q) ⋙ E Z ≅
      ((fromKFlat Y.obj ⋙ DerivedCategory.Q) ⋙ E Y) ⋙
        (SSet.hoFunctor.map (Prestack.underlyingPullback
          ((schemeDeRham k).map f.hom))).toFunctor))
  (hk : ∀ Y K (c : k), (E Y).map (c • 𝟙 K) = sectionScalar ((E Y).obj K) c)
  (hext : KeepsExternalProducts E)
  {hP : ∀ N M, ρ.IsSatakeModule P N M →
      ρ.IsSatakeModule P (N + 1) ((pushforwardDModule (ρ.ambientInclusion N k)).obj M)}
  {L : LatticeCrystals ρ (P := ρ.IsSatakeModule P)
    (F := fun N => pushforwardDModule (ρ.ambientInclusion N k)) hP}
  (hLE : L.crystal = levelCrystal ρ P E) [MonoidalCategory (ρ.SatakeCategory P)]
  [MonoidalPreadditive (ρ.SatakeCategory P)] [MonoidalLinear k (ρ.SatakeCategory P)]

include hH hdec hE hloc hpull hk hext hLE

/-- **Products of the sheaves of the Satake category on chains of loops** from classes on the graphs
of loops. -/
theorem nonempty_loopMultiplication_satakeCrystal [IsLocallyFinite k (ρ.SatakeCategory P)]
    [IsSemisimple (ρ.SatakeCategory P)]
    (Ψ : DualProductClasses k (smoothAssociatorSystem k) (loopMult_assoc hρ) (loopDegree ρ)
      (SimpleClass.out : SimpleClass (ρ.SatakeCategory P) → ρ.SatakeCategory P)
      fun i a b => (loopLift ρ a b).obj (StableSystem.obj i.out.obj b)) :
    Nonempty (LoopMultiplication (PullbackComp.sheaves k) (satakeCrystal L ⋙ toSheafColours _)) := by
  have := hH.1
  have : IsDomain H := HopfAlgebra.isDomain_of_connectedSpace k H
  have := quasicategory_dgAlgebra k
  have : (satakeCrystal L).Additive := L.additive_toCrystals
    (fun n => hLE ▸ additive_levelCrystal ρ P (fun Z => (hE Z).isEquivalence) n) _ _ _ _
  have : (toSheafColours (loopPrestack k H (Fin 2)).deRham).Additive :=
    LanglandsTheory.Hecke.additive_sheafToColours (isCoCartesianFamily_moduleFamilyProj k) _
  obtain ⟨G₀⟩ := hρ.nonempty_loopSchemeProducts P (fun Y => (hE Y).isEquivalence) hloc hpull hext Ψ
  obtain ⟨G₁⟩ := nonempty_graphProducts hE hρ G₀
  let n (i : SimpleClass (ρ.SatakeCategory P)) : ℕ :=
    satakeLevel ρ P i.out + LevelFunctors.start i.out
  have h₁ (i) : satakeLevel ρ P i.out ≤ n i := Nat.le_add_right _ _
  have h₂ (i) : LevelFunctors.start i.out ≤ n i := Nat.le_add_left _ _
  have h₃ (i) {a b : ℕ} (h : a + n i ≤ b) : a + satakeLevel ρ P i.out ≤ b :=
    (Nat.add_le_add_left (h₁ i) a).trans h
  choose Y hY using fun (i : SimpleClass (ρ.SatakeCategory P)) (a b : ℕ) (h : a + n i ≤ b) =>
    exists_graphLink hH hρ hE hloc hpull hk hLE i.out (h₃ i h)
      ((h₂ i).trans ((Nat.le_add_left _ _).trans h))
  refine nonempty_loopMultiplication (fun hg hab => range_graphPointOver_subset hH P hg hab)
    (G₁.weaken h₁) (X := fun i {a b} h => Y i a b h)
    (detectsPairs hH P _ L h₂ _ fun hi hj hm =>
      hasCompactMaps_pair hH hρ hdec hE hloc hpull hext (h₃ _ hi) (h₃ _ hj) (h₃ _ hm))
    (detectsTriples hH P _ L h₂ _ fun hi hj hg hf =>
      hasCompactMaps_triple hH hρ hdec hE hloc hpull hext (h₃ _ hi) (h₃ _ hj) (h₃ _ hg) (h₃ _ hf))
    (fun i {a b} h r => hY i a b h r) fun i j m r x => ?_
  have e (l : SimpleClass (ρ.SatakeCategory P)) :
      (satakeCrystal L ⋙ toSheafColours _).map (r • 𝟙 l.out) =
        (toSheafColours _).map ((crystalScalar _ r).app _) :=
    congrArg (toSheafColours _).map (satakeCrystal_map_smul hk hLE l.out r)
  rw [e, e, e]
  exact ⟨map_crystalScalar_whiskerRight_comp r x, map_crystalScalar_whiskerLeft_comp r x⟩

include hρ in
/-- **Products of the sheaves of the Satake category on chains of loops**, if the category is
equivalent to the representations of a connected reductive group. -/
theorem nonempty_satakeMultiplication {A : Type u} [CommRing A] [HopfAlgebra k A]
    [ConnectedSpace (PrimeSpectrum A)] (hA : HopfAlgebra.IsReductive k A)
    (S : FDComod.{u, u} k A ⥤ ρ.SatakeCategory P) [S.Monoidal] [S.IsEquivalence] [S.Additive]
    [S.Linear k] {ψ : ∀ (A B : ρ.SatakeCategory P) (a b c n : ℕ),
      Ext ((modulePullback (graphComp ρ a b c)).obj
        ((graphLift ρ a c).obj (StableSystem.obj (A ⊗ B).obj c))) (liftPair ρ P A B a b c) n}
    {psi : PsiFamily (systemMult ρ) (windowObj ρ P)} (hψ : IsUniversalPairing ρ P ψ)
    (he : IsEvenFamily psi) (hn : IsNaturalFamily (windowHom ρ P) psi)
    (ha : IsAssociativeFamily (windowHom ρ P) (isAssociativeMult_systemMult ρ) psi)
    (hpsi : ∀ A B : ρ.SatakeCategory P,
      ∃ n, ∀ a b c, a + n ≤ b → b + n ≤ c → HEq (psi A B a b c) (ψ A B a b c)) :
    Nonempty (LoopMultiplication (PullbackComp.sheaves k) (satakeCrystal L ⋙ toSheafColours _)) := by
  have := hA.1
  have : Algebra.FiniteType k A := inferInstance
  have : S.asEquivalence.functor.Additive := ‹S.Additive›
  have : S.asEquivalence.functor.Linear k := ‹S.Linear k›
  have : IsLocallyFinite k (FDComod.{u, u} k A) :=
    { abelian := ⟨inferInstance, rfl⟩
      finite_hom := fun M N => inferInstanceAs (Module.Finite k (FDComod.homSubmodule M N))
      hasFiniteLength := FDComod.hasFiniteLength }
  have : IsSemisimple (FDComod.{u, u} k A) :=
    ⟨fun N => (hA.isActSemisimple N).isSemisimpleObject⟩
  have := IsLocallyFinite.of_equivalence k S.asEquivalence
  have := IsSemisimple.of_isEquivalence S
  have (M N : ρ.SatakeCategory P) : Module.Finite k (M.obj ⟶ N.obj) :=
    have := IsLocallyFinite.finite_hom (k := k) M N
    .of_surjective ((ObjectProperty.ι _).mapLinearMap k) fun f => ⟨ObjectProperty.homMk f, rfl⟩
  obtain ⟨Ψ⟩ := hρ.nonempty_loopDualClasses hH hdec he hn ha hψ hpsi
    (hasTransposedHoms_of_isEquivalence hA S (s := SimpleClass.out) fun _ => inferInstance)
  exact nonempty_loopMultiplication_satakeCrystal hH hρ hdec hE hloc hpull hk hext hLE Ψ

end OneLabel

end SatakeTheory

end
