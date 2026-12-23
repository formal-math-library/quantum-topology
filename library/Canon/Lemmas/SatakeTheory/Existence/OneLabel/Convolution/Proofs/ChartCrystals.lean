import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Convolution.ChartCovers
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Convolution.Proofs.ClassCovers
import Canon.Lemmas.SatakeTheory.Existence.Values.Apart.Proofs.ExternalFactors
import Canon.Lemmas.SatakeTheory.Existence.Values.Apart.Proofs.ExternalProducts
import Canon.Lemmas.SatakeTheory.Existence.Values.Proofs.OpenPart
import Canon.Lemmas.SatakeTheory.Existence.Values.Proofs.SchemeWindow

/-!
# The crystal of a pair of lattices on a chart

Let a crystal on the pairs of lattices be supported in the closure of the pairs `(g Λ₀, g h Λ₀)`,
and let its pullback to the loops on a chart be the product of the crystals of two D-modules.  Then
the crystal is on the chart that of their external product.

## Main results

* `SatakeTheory.CoversLocus.nonempty_iso_single`: crystals seen on covers of their support.
* `SatakeTheory.PairChart.nonempty_crystal_iso`: the crystal on a chart.
-/

noncomputable section

universe w u

open CategoryTheory Limits Opposite AlgebraicGeometry DerivedGeometry LanglandsStatement
  LanglandsSatake HopfAlgebra
open ClassicalLanglands (IsZeroOn pushforwardDModule)
open DerivedGeometry.ClassicalPrestack (deRhamMap restrictPointsι)
open DerivedGeometry.ClosedSupport (pointRange)
open DerivedGeometry.Prestack (QCoh SheafClasses pullbackClass schemeDeRham sheafClass
  underlyingPullback)
open DerivedGeometry.SmoothCrystals (fromKFlat qcQuasiIso)
open LanglandsTheory.CrystalPoint (isSeparated_of_fullSubcategory schemePrestack
  smooth_of_fullSubcategory)

namespace SatakeTheory

open OneLabel

attribute [local instance] smooth_of_fullSubcategory isSeparated_of_fullSubcategory

/-- **A supported crystal with the class of a D-module on a cover of the support** is the crystal of
the D-module. -/
theorem CoversLocus.nonempty_iso_single {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
    [∀ Y : (smoothSeparatedFiniteType k).FullSubcategory, HasDerivedCategory.{w} (DModule Y.obj)]
    {E : ∀ Y : (smoothSeparatedFiniteType k).FullSubcategory, DerivedCategory (DModule Y.obj) ⥤
      SSet.hoFunctor.obj (QCoh (schemePrestack Y.obj).deRham : SSet.{u + 1})}
    {Z : (smoothSeparatedFiniteType k).FullSubcategory} (hE : IsCrystalComparison Z (E Z))
    {U : Z.obj.left.Opens} {S : ClassicalPrestack k}
    {Φ : S.toBasedCategory ⥤ᵇ (schemePrestack Z.obj).toBasedCategory}
    (hΦ : CoversLocus Φ {x | Set.range x.2.left ⊆ (U : Set Z.obj.left)ᶜ})
    (hff : ∀ a b, Function.Bijective (Φ.map : (a ⟶ b) → _)) {M : Crystals (schemePrestack Z.obj)}
    (hM : ZeroOver {x : (schemePrestack Z.obj).obj | Set.range x.2.left ⊆ U} M)
    {N : DModule Z.obj} (hN : IsZeroOn N.obj U)
    {m : ℤ} (h : pullbackClass (deRhamMap Φ) (sheafClass M.as.as) =
      pullbackClass (deRhamMap Φ) (dModuleClass E N m)) :
    Nonempty (M ≅ (E Z).obj ((DerivedCategory.singleFunctor _ m).obj N)) :=
  hΦ.nonempty_iso_of_class hff (cutOut_range Z U) hM
    (fun _ hy n => (hE.vanishesOn_single (Iso.refl _) hN).homologyVanishes hy n)
    (h.trans (congrArg _ (sheafClass_eq_dModuleClass_iff.2 ⟨Iso.refl _⟩).symm))

namespace PairChart

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  {ρ : MatrixRealisation k H} {a N : ℕ} (c : PairChart ρ a N)

/-- The base of a chart as a smooth separated scheme of finite type. -/
@[reducible] def baseSmooth : (smoothSeparatedFiniteType k).FullSubcategory :=
  ⟨c.base, c.property⟩

variable
  [∀ Y : (smoothSeparatedFiniteType k).FullSubcategory, HasDerivedCategory.{w} (DModule Y.obj)]
  {E : ∀ Y : (smoothSeparatedFiniteType k).FullSubcategory, DerivedCategory (DModule Y.obj) ⥤
    SSet.hoFunctor.obj (QCoh (schemePrestack Y.obj).deRham : SSet.{u + 1})}
  (hE : ∀ Y, IsCrystalComparison Y (E Y))
  (hloc : ∀ Y : (smoothSeparatedFiniteType k).FullSubcategory,
    (fromKFlat Y.obj ⋙ DerivedCategory.Q).IsLocalization
      ((qcQuasiIso Y.obj).inverseImage (fromKFlat Y.obj)))
  (hpull : ∀ {Y Z : (smoothSeparatedFiniteType k).FullSubcategory} (f : Z ⟶ Y),
    Nonempty (transferKFlat f.hom ⋙ (fromKFlat Z.obj ⋙ DerivedCategory.Q) ⋙ E Z ≅
      ((fromKFlat Y.obj ⋙ DerivedCategory.Q) ⋙ E Y) ⋙
        (SSet.hoFunctor.map (underlyingPullback ((schemeDeRham k).map f.hom))).toFunctor))
  (hET : TakesExternalProducts E)
  {𝒜 𝒩 : DModule (ambientSmooth ρ (a + N)).obj} {ℬ : DModule (ambientSmooth ρ a).obj} {m n : ℤ}

/-- The external product on a chart. -/
@[reducible] def chartModule (𝒜 𝒩 : DModule (ambientSmooth ρ (a + N)).obj) :
    DModule (smoothProd c.baseSmooth (ambientSmooth ρ (a + N))).obj :=
  externalDModule (X := c.baseSmooth) (Y := ambientSmooth ρ (a + N))
    ((transferDModule c.lattice).obj 𝒜) 𝒩

omit [IsAlgClosed k] in
include hloc hpull hET in
/-- The class of the external product at the points that come from loops. -/
theorem pullbackClass_loops_dModuleClass (h𝒩 : pullCrystalClass c.fibre
      (dModuleClass E (X := ambientSmooth ρ (a + N)) 𝒩 m) =
        dModuleClass E (X := ambientSmooth ρ a) ℬ n) :
    pullbackClass (deRhamMap c.loops) (dModuleClass E
        (X := smoothProd c.baseSmooth (ambientSmooth ρ (a + N))) (c.chartModule 𝒜 𝒩) (m + m)) =
      pullbackClass (deRhamMap (restrictPointsι _ _ _))
        (pullCrystalClass (prod.fst ≫ c.lattice)
            (dModuleClass E (X := ambientSmooth ρ (a + N)) 𝒜 m) *
          pullCrystalClass prod.snd (dModuleClass E (X := ambientSmooth ρ a) ℬ n)) := by
  have h₁ := hET.dModuleClass_externalDModule (X := c.baseSmooth) (Y := ambientSmooth ρ (a + N))
    (M := (transferDModule c.lattice).obj 𝒜) (N := 𝒩) m m
  have h₂ := dModuleClass_transferDModule hloc hpull (X := ambientSmooth ρ (a + N))
    (Y := c.baseSmooth) (M := 𝒜) c.lattice m
  rw [h₂] at h₁
  refine (congrArg (pullbackClass (deRhamMap c.loops)) h₁).trans
    ((pullbackClass_deRhamMap_comp _ _ _).trans (congrArg (pullbackClass (deRhamMap _)) ?_))
  refine (map_mul (pullCrystalClass (prod.map (𝟙 c.base) c.fibre)) _ _).trans
    (congrArg₂ (· * ·) ?_ ?_)
  · refine (congrArg (pullCrystalClass _) (pullCrystalClass_comp _ _ _).symm).trans
      ((pullCrystalClass_comp _ _ _).symm.trans ?_)
    have e : prod.map (𝟙 c.base) c.fibre ≫ prod.fst ≫ c.lattice = prod.fst ≫ c.lattice := by
      rw [prod.map_fst_assoc, Category.id_comp]
    exact congrArg (fun f => pullCrystalClass f _) e
  · refine (pullCrystalClass_comp _ _ _).symm.trans ?_
    refine (congrArg (fun f => pullCrystalClass f _) (prod.map_snd (𝟙 c.base) c.fibre)).trans
      ((pullCrystalClass_comp _ _ _).trans (congrArg (pullCrystalClass prod.snd) h𝒩))

variable [ConnectedSpace (PrimeSpectrum H)] {X : Type u} [AddCommGroup X] [Module.Free ℤ X]
  [Module.Finite ℤ X] (hH : IsReductive k H) (P : BorelTorus k H X)

include hH P hE hloc hpull hET in
/-- **The crystal on a chart** of which the points that come from loops see a product. -/
theorem nonempty_crystal_iso (h𝒜 : IsZeroOn 𝒜.obj (latticeLocus ρ N (a + N)).compl)
    (h𝒩₀ : ∀ W, c.fibre.left ⁻¹ᵁ W ≤ (latticeLocus ρ a a).compl → IsZeroOn 𝒩.obj W)
    (h𝒩 : pullCrystalClass c.fibre (dModuleClass E (X := ambientSmooth ρ (a + N)) 𝒩 m) =
      dModuleClass E (X := ambientSmooth ρ a) ℬ n)
    {M : Crystals (schemeFunctor (pairAmbient ρ (a + N)))}
    (hM : ZeroOver {x | pointRange x ⊆ (framedPairLocus ρ a N).compl} M)
    (hM' : pullbackClass (deRhamMap c.loops) (pullCrystalClass c.pairs (sheafClass M.as.as)) =
      pullbackClass (deRhamMap (restrictPointsι _ _ _))
        (pullCrystalClass (prod.fst ≫ c.lattice)
            (dModuleClass E (X := ambientSmooth ρ (a + N)) 𝒜 m) *
          pullCrystalClass prod.snd (dModuleClass E (X := ambientSmooth ρ a) ℬ n))) :
    Nonempty ((Prestack.sheafPullback ((schemeDeRham k).map c.pairs)).obj M ≅
      (E (smoothProd c.baseSmooth (ambientSmooth ρ (a + N)))).obj
        ((DerivedCategory.singleFunctor _ (m + m)).obj (c.chartModule 𝒜 𝒩))) := by
  let Z := smoothProd c.baseSmooth (ambientSmooth ρ (a + N))
  let U : Z.obj.left.Opens := c.pairs.left ⁻¹ᵁ (framedPairLocus ρ a N).compl
  have hcut := cutOut_range Z U
  have hcov : CoversLocus c.loops {x | Set.range x.2.left ⊆ (U : Set Z.obj.left)ᶜ} := by
    have e : (U : Set Z.obj.left)ᶜ = c.pairs.left ⁻¹' framedPairLocus ρ a N := compl_compl _
    rw [e]
    exact c.coversLocus_loops hH P
  have hU : IsZeroOn (c.chartModule 𝒜 𝒩).obj U := by
    let W : (ρ.latticeAmbient (a + N) k).left.Opens := ⟨(c.fibre.left '' latticeLocus ρ a a)ᶜ,
      (c.fibre.left.isClosedEmbedding.isClosedMap _ (latticeLocus ρ a a).isClosed).isOpen_compl⟩
    have h := dModulesOff_externalDModule (X := c.baseSmooth) (Y := ambientSmooth ρ (a + N))
      (dModulesOff_transferDModule (X := ambientSmooth ρ (a + N)) (Y := c.baseSmooth) c.lattice
        (dModulesOff_iff_isZeroOn.2 h𝒜)) (dModulesOff_iff_isZeroOn.2 (h𝒩₀ W fun x hx hxl =>
          hx ⟨x, hxl, rfl⟩))
    refine fun V hV => dModulesOff_iff_isZeroOn.1 h V (hV.trans fun x hx => ?_)
    by_contra hx'
    exact hx ((preimage_framedPairLocus hH P c).superset
      ⟨by_contra fun h => hx' (Or.inl h), by_contra fun h => hx' (Or.inr h)⟩)
  have hM₀ : ZeroOver {x : (schemePrestack Z.obj).obj | Set.range x.2.left ⊆ U}
      ((crystalPullback (ClassicalPrestack.ofFunctorMap (k := k)
        ((Scheme.schemePoints (.of k)).map c.pairs))).obj M) :=
    zeroOver_crystalPullback (fun x hx => by
      rintro _ ⟨t, rfl⟩
      exact hx ⟨t, rfl⟩) hM
  exact hcov.nonempty_iso_single (hE Z) c.bijective_map_loops hM₀ hU
    ((congrArg (pullbackClass (deRhamMap c.loops))
      (Prestack.pullbackClass_sheafClass _ _).symm).trans (hM'.trans
        (c.pullbackClass_loops_dModuleClass hloc hpull hET h𝒩).symm))

end PairChart

end SatakeTheory

end
