import Canon.Lemmas.MainEquivalence.FacedProducts.Proofs.OneLabelProducts
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Composition.Proofs.ColourTests
import Canon.MainEquivalence.LoopSpaces

/-!
# Products of the values of monoidal functors over one label on chains of loops

Let the values of a monoidal functor over one label come from crystals on pairs of bundles on a
disc.  Then its products are those of natural and associative products of these crystals on chains
of three bundles.

## Main results

* `SatakeTheory.hasAssociativeProducts_of_levels`: associative products from products at all levels.
* `SatakeTheory.exists_loopProduct`: natural and associative products.
-/

universe u v w

noncomputable section

open CategoryTheory MonoidalCategory AlgebraicGeometry ClassicalLanglands HopfAlgebra InfinityCat
  LanglandsStatement LanglandsSpectral DerivedGeometry LanglandsTheory LanglandsTheory.Hecke
  InfinityCat.Operators SSet MainEquivalence
open LanglandsTheory.UnitAssociative (steps spaceOperations spaceAlgebras)
open DerivedGeometry.ClassicalPrestack (deRhamMap)
open DerivedGeometry.Prestack (pullbackClass sheafClass sheafPullback)
open SatakeTheory.OneLabel

namespace SatakeTheory

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] (hH : IsReductive k H)
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom] (𝒜 : HalfFormAtlas X)
  (F : AdjointForm k H) {C : Type v} [Category.{w} C] [MonoidalCategory C]
  {U : C ⥤ Crystals (loopPrestack k H (Fin 2))}

/-- Pairs of bundles in test chains. -/
theorem testLoops_pair {i j : Fin 3} (h : i < j) :
    deRhamMap (testLoops hH 𝒜 F 1) ≫ (loopSpaces k H).pair i j =
      deRhamMap (testFace hH 𝒜 F (n := 1) (m := 0) (twoOf h)) ≫ deRhamMap (testLoops hH 𝒜 F 0) :=
  testLoops_bundlePair hH 𝒜 F h

/-- Triples of bundles in test chains. -/
theorem testLoops_triple {a b c : Fin 4} (h : a < b) (h' : b < c) :
    deRhamMap (testLoops hH 𝒜 F 2) ≫ (loopSpaces k H).triple a b c =
      deRhamMap (testFace hH 𝒜 F (n := 2) (m := 1) (threeOf h h')) ≫
        deRhamMap (testLoops hH 𝒜 F 1) :=
  deRhamMap_testLoops hH 𝒜 F (threeOf h h')

variable (U) in
/-- The values of a functor to crystals on pairs of bundles, as sheaves. -/
abbrev loopColours : C ⥤ Colours (isOperatorCategory_homotopyIndex
    (LanglandsSpectral.sheafTensor (loopSpaces k H).pairs)) :=
  U ⋙ toSheafColours (loopPrestack k H (Fin 2)).deRham

/-- **Universal products on chains of three bundles** stay universal on test chains. -/
theorem isUniversalProduct_of_isUniversalArrowTo {V W : C}
    {m : (loopSpaces k H).Mul (𝒞 := fun Y => sheafColours Y) (fun f => colourPullback f)
      ((loopColours U).obj V) ((loopColours U).obj W) ((loopColours U).obj (V ⊗ W))}
    (h : (colourPullback ((loopSpaces k H).pair 0 2)).IsUniversalArrowTo m) :
    PlacedValues.IsUniversalProduct (T := LanglandsSpectral.sheafTensor) (F := Prestack.pullback)
      (hF := isSymmetricMonoidalFunctor_pullback) (Q := fun n => (testChains hH 𝒜 F n).deRham)
      (face := fun e => deRhamMap (testFace hH 𝒜 F e)) (S := loopSpaces k H)
      (q := deRhamMap (testLoops hH 𝒜 F 0)) (q' := deRhamMap (testLoops hH 𝒜 F 1))
      (A := loopColours U) Prestack.pullback_comp (testLoops_pair hH 𝒜 F) V W m :=
  ⟨h, isUniversalArrowTo_pullMul _ _ _ (fun _ => isKeptUniversal_testLoops hH 𝒜 F) h⟩

attribute [local instance] additiveColours

section Levels

omit [IsAlgClosed k] [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]

variable [Preadditive C] [Linear k C]
  (M : LoopMultiplication (PullbackComp.sheaves k) (loopColours U))

/-- Products at all levels are associative up to constants. -/
theorem mulOn_assoc_smul (V W Z : C) : ∃ n, ∀ a b c e, a + n ≤ b ∧ b + n ≤ c ∧ c + n ≤ e →
    (loopSpaces k H).mulOn (PullbackComp.sheaves k) 0 1 2 (M.mul b c e V W) ▷ _ ≫
      (loopSpaces k H).mulOn (PullbackComp.sheaves k) 0 2 3 (M.mul a b e (V ⊗ W) Z) ≫
        (colourPullback ((loopSpaces k H).edge 0 3)).map
          ((loopColours U).map ((M.unit a b c e : k) • (α_ V W Z).hom)) =
    (α_ _ _ _).hom ≫ _ ◁ (loopSpaces k H).mulOn (PullbackComp.sheaves k) 1 2 3 (M.mul a b c W Z) ≫
      (loopSpaces k H).mulOn (PullbackComp.sheaves k) 0 1 3 (M.mul a c e V (W ⊗ Z)) :=
  M.assoc V W Z

variable [TensorCat.IsLocallyFinite k C] [(U ⋙ toSheafColours _).PreservesZeroMorphisms] [U.Full]

include M in
/-- Products at levels with large gaps are universal when one product is. -/
theorem exists_forall_isUniversalArrowTo {V W : C}
    {x : (loopSpaces k H).Mul (𝒞 := fun Y => sheafColours Y) (fun f => colourPullback f)
      ((loopColours U).obj V) ((loopColours U).obj W) ((loopColours U).obj (V ⊗ W))}
    (hx : (colourPullback ((loopSpaces k H).pair 0 2)).IsUniversalArrowTo x) :
    ∃ n, ∀ a b c, a + n ≤ b ∧ b + n ≤ c →
      (colourPullback ((loopSpaces k H).pair 0 2)).IsUniversalArrowTo (M.mul a b c V W) := by
  refine (M.eq_zero V W).imp fun n h a b c hl => ?_
  have : (colourPullback ((loopSpaces k H).pair 0 2)).Additive := additive_colourPullback _
  have : (toSheafColours (loopPrestack k H (Fin 2)).deRham).IsEquivalence :=
    isEquivalence_underlyingToColours _
  obtain ⟨g, hg⟩ := (hx _).2 (M.mul a b c V W)
  obtain ⟨f, rfl⟩ := (loopColours U).map_surjective g
  have := TensorCat.IsLocallyFinite.finite_hom (k := k) (V ⊗ W) (V ⊗ W)
  have : IsIso f := isIso_of_comp_ne_zero k fun g' hg' => h a b c hl g' (by
    simp only [← hg, Category.assoc, ← Functor.map_comp, hg', Functor.map_zero, Limits.comp_zero])
  exact hg ▸ (Functor.IsUniversalArrowTo.postcomp_iff _ x).2 hx

include M in
/-- **Products at all levels give associative products** when some products are universal. -/
theorem hasAssociativeProducts_of_levels {V W Z : C}
    {x : (loopSpaces k H).Mul (𝒞 := fun Y => sheafColours Y) (fun f => colourPullback f)
      ((loopColours U).obj W) ((loopColours U).obj Z) ((loopColours U).obj (W ⊗ Z))}
    (hx : (colourPullback ((loopSpaces k H).pair 0 2)).IsUniversalArrowTo x)
    {y : (loopSpaces k H).Mul (𝒞 := fun Y => sheafColours Y) (fun f => colourPullback f)
      ((loopColours U).obj V) ((loopColours U).obj (W ⊗ Z)) ((loopColours U).obj (V ⊗ W ⊗ Z))}
    (hy : (colourPullback ((loopSpaces k H).pair 0 2)).IsUniversalArrowTo y) :
    (loopSpaces k H).HasAssociativeProducts (PullbackComp.sheaves k) (loopColours U) V W Z := by
  obtain ⟨n, hn⟩ := exists_forall_isUniversalArrowTo M hx
  obtain ⟨n', hn'⟩ := exists_forall_isUniversalArrowTo M hy
  obtain ⟨l, hl⟩ := mulOn_assoc_smul M V W Z
  let N := n + n' + l
  exact ⟨M.mul N (N + N) (N + N + N) V W, M.mul 0 N (N + N + N) (V ⊗ W) Z ≫ (colourPullback _).map
      ((loopColours U).map ((M.unit 0 N (N + N) (N + N + N) : k) • (α_ V W Z).hom)),
    M.mul 0 N (N + N) W Z, M.mul 0 (N + N) (N + N + N) V (W ⊗ Z), hn _ _ _ (by omega),
    hn' _ _ _ (by omega), (congrArg (_ ≫ ·) (FacedSpaces.mulOn_comp_map _ 0 2 3 _ _)).trans
      (hl 0 N (N + N) (N + N + N) (by omega))⟩

end Levels

variable [SSet.Quasicategory (DGAlgebra k)] [SSet.Quasicategory (correspondenceFamily
    (spaceOperations k H X) (spaceAlgebras k H X) (moduleFamilyProj k))]
  {hq : IsCoCartesianFamily (moduleFamilyProj k)}
  (T : ∀ n, (testChainPoints hH 𝒜 F n).Evaluation hq)
  (R : OneLabelFunctor C (indexFunctor (sheafFamily.proj (automorphicPoints.toOperation k H X)
    (automorphicPoints.toAlgebras k H X))))
  (κ₀ : (testValues hH 𝒜 F T).colours (G := R.toFunctor) (fun f => R.isHomLift_map f)
    (OrderIso.refl (Fin 2)).toOrderEmbedding ≅
      loopColours U ⋙ colourPullback (deRhamMap (testLoops hH 𝒜 F 0)))

/-- **The products of a monoidal functor over one label** with values in crystals on pairs of
bundles are natural and associative products on chains of three bundles. -/
theorem exists_loopProduct [U.Full] (hR : ∀ V, halfTwisted k H X (R.toFunctor.obj V))
    (hR' : R.IsFullyFaithful)
    (h : ∀ V W, ∃ m : (loopSpaces k H).Mul (𝒞 := fun Y => sheafColours Y)
      (fun f => colourPullback f) ((loopColours U).obj V) ((loopColours U).obj W)
        ((loopColours U).obj (V ⊗ W)),
      (colourPullback ((loopSpaces k H).pair 0 2)).IsUniversalArrowTo m)
    (hassoc : ∀ V W Z, (loopSpaces k H).HasAssociativeProducts (PullbackComp.sheaves k)
      (loopColours U) V W Z) :
    ∃ μ : (loopSpaces k H).Product (PullbackComp.sheaves k) (loopColours U),
      (∀ V W, PlacedValues.IsValueProduct (E := testValues hH 𝒜 F T) Prestack.pullback_comp
        (testLoops_pair hH 𝒜 F) R κ₀ V W (μ.mul V W)) ∧ μ.IsUniversal ∧ μ.SeparatesTriples := by
  have : (toSheafColours (loopPrestack k H (Fin 2)).deRham).IsEquivalence :=
    isEquivalence_underlyingToColours _
  exact PlacedValues.exists_product Prestack.pullback_comp (deRhamMap_testFace_comp hH 𝒜 F)
    (testLoops_pair hH 𝒜 F) (testLoops_triple hH 𝒜 F) R κ₀ (detectsArrows_testValues hH 𝒜 F T)
    (isTupleClass_halfTwisted hH) (hasTuples_localHeckeSheaves hH) hR hR'
    (fun V W => (h V W).imp fun _ => isUniversalProduct_of_isUniversalArrowTo hH 𝒜 F) hassoc

end SatakeTheory

end
