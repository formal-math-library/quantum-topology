import Canon.Lemmas.LanglandsSatake.Fibre.PointCorepresentability
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Fibre.FamilyMovedClass
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Fibre.FamilyPuncture
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Fibre.PairLowest
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Fibre.PairPunctureMono

/-!
# The lowest part of the family of pairs moves the classes of the functions

The lowest part of the direct image of the family of pairs has constant direct image to the line
and restricts to a monomorphism where the two roots differ. So its adjunct, after the direct image
to the second lattices, is a family of classes along which the classes of the functions move
injectively.

## Main results

* `LanglandsSatake.exists_codimensionClasses_of_lowest_product`: for products with a curve.
* `LanglandsSatake.exists_codimensionClasses_torsorPairs`: for the family of pairs.
-/

noncomputable section

universe u

open CategoryTheory Limits Pretriangulated AlgebraicGeometry LanglandsStatement ClassicalLanglands
  DerivedGeometry HopfAlgebra ClassicalLanglands.ProperComparison
  SatakePackage.ClassicalLanglands.ProperComparison DerivedCategory CategoryTheory.Abelian

open scoped Polynomial

open Polynomial (X)

namespace SatakePackage.LanglandsSatake

open _root_.LanglandsSatake

open SatakePackage

attribute [local instance] SheafOfModules.hasExt HasFiniteBiproducts.of_hasFiniteProducts

section Product

attribute [local instance] smooth_prodVariety quasiCompact_prodVariety

/-- A shift of the direct image of a module in degree `-d`, written in degree `d`. -/
theorem nonempty_iso_push_single_shift {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
    [∀ X : Over (Spec (CommRingCat.of k)),
      HasDerivedCategory.{u + 1} (SheafOfModules.{u} (differentialOperatorSheaf X))]
    {P : HolonomicPreservation.{u + 1} k} (I : HolonomicInputs P) {Z Y T : SmoothVariety k}
    [Smooth Y.obj.hom] [Smooth Z.obj.hom] [Smooth T.obj.hom] (σ : Z ⟶ Y) (q : Y ⟶ T)
    {T₁ : SmoothVariety k} (hT : T = T₁) {q₁ : Y ⟶ T₁} (hq : HEq q q₁)
    {A : Hol.{u + 1} Y} {K : Hol.{u + 1} T} {K₁ : Hol.{u + 1} T₁} (hK : HEq K K₁) (d : ℕ)
    (eK : K ≅ ((P.holPush q).obj A)⟦-(2 * d : ℤ)⟧)
    {M : SheafOfModules.{u} (differentialOperatorSheaf Z.obj)} (hM : IsHolonomicDModule M)
    (eA : A ≅ ((P.holPush σ).obj
      ⟨(singleFunctor _ 0).obj M, holonomicComplexes_single _ hM⟩)⟦(d : ℤ)⟧) :
    Nonempty (K₁ ≅ ((P.holPush (σ ≫ q₁)).obj
      ⟨(singleFunctor _ 0).obj M, holonomicComplexes_single _ hM⟩)⟦-(d : ℤ)⟧) := by
  subst hT; cases hq; cases hK
  exact ⟨eK ≪≫ (shiftFunctor _ (-(2 * d : ℤ))).mapIso
      ((P.holPush q).mapIso eA ≪≫ ((P.holPush q).commShiftIso (d : ℤ)).app _ ≪≫
        (shiftFunctor _ (d : ℤ)).mapIso ((I.operations.pushComp σ q).some.app _)) ≪≫
      ((shiftFunctorAdd' _ (d : ℤ) (-(2 * d : ℤ)) (-(d : ℤ)) (by omega)).app _).symm⟩

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
  [∀ X : Over (Spec (CommRingCat.of k)),
    HasDerivedCategory.{u + 1} (SheafOfModules.{u} (differentialOperatorSheaf X))]
  {P : HolonomicPreservation.{u + 1} k} (I : HolonomicInputs P) {Y A B S : SmoothVariety k}
  [SmoothOfRelativeDimension 1 S.obj.hom] [(I.operations.pull (toPoint S)).Full]
  [(I.operations.pull (toPoint S)).Faithful] (g : A ⟶ B) (p : point ⟶ S)
  (q : Y ⟶ prodVariety A S) (f : Y ⟶ prodVariety B S) (hf : q ≫ prodVarietyMap g S = f)
  [Smooth Y.obj.hom] [Smooth (prodVariety B S).obj.hom] [CompactSpace Y.obj.left]
  [Smooth f.hom.left] [PreservesFiniteLimits (modulePullback f.hom)]
  [PreservesFiniteColimits (modulePullback f.hom)]

include hf in
/-- **The lowest part of a family over a curve moves the classes of the functions injectively**, if
it has constant direct image to the curve and restricts at one point to a monomorphism. -/
theorem exists_codimensionClasses_of_lowest_product {L K : Hol.{u + 1} (prodVariety A S)}
    (b : L ⟶ K) (hb : Mono ((P.holPull (pointSlice A p)).map b))
    (hL : constantObjects I.operations S ((P.holPush (prodVarietySnd A S)).obj L))
    {N : SheafOfModules.{u} (differentialOperatorSheaf (prodVariety B S).obj)}
    (eN : ((P.holPush (prodVarietyMap g S)).obj L).obj ≅ (singleFunctor _ 0).obj N)
    {K' : SheafOfModules.{u} (differentialOperatorSheaf Y.obj)} (δ : ℕ)
    (hK' : IsHolonomicDModule K')
    (eq : K ≅ ((P.holPush q).obj
      ⟨(singleFunctor _ 0).obj K', holonomicComplexes_single _ hK'⟩)⟦-(δ : ℤ)⟧) :
    ∃ Ψ ∈ codimensionClasses f.hom δ N K', ∀ O : SheafOfModules.{u}
      (differentialOperatorSheaf (prodVariety B S).obj),
      (O ≅ structureModule (prodVariety B S).obj) →
        Function.Injective fun x : ∀ m, Ext O N m =>
          gradedComp (LanglandsSatake.gradedMap (modulePullback f.hom) x) Ψ := by
  have : Mono ((I.operations.pull (pointSlice A p)).map b) := hb
  have : ∀ n : ProperComparison.PartIndex B, SmoothOfRelativeDimension (n : ℕ)
      (dimensionPartMap B S n ≫ prodVarietySnd B S).hom.left := fun n => by
    rw [dimensionPartMap_snd]
    exact smoothOfRelativeDimension_prodVarietySnd (dimensionPart B n) S n
  have e : prodVarietyMap g S ≫ prodVarietySnd B S = prodVarietySnd A S :=
    ObjectProperty.hom_ext _ ((prod.map_snd _ _).trans (Category.comp_id _))
  have hL' : constantObjects I.operations S ((I.operations.push (prodVarietySnd B S)).obj
      ((I.operations.push (prodVarietyMap g S)).obj L)) :=
    (constantObjects I.operations S).prop_of_iso
      (((I.operations.pushComp (prodVarietyMap g S) (prodVarietySnd B S)).some.app L ≪≫
        (eqToIso (congrArg I.operations.push e)).app L)).symm hL
  exact exists_codimensionClasses_of_composite I f (prodVarietySnd B S) (pointSlice B p)
    (toPoint B) p (isPullback_pointSlice B p) (fun n : ProperComparison.PartIndex B =>
      dimensionPartMap B S n)
    (pairwise_disjoint_dimensionPartMap B S) (iSup_opensRange_dimensionPartMap B S)
    (fun n : ProperComparison.PartIndex B => (n : ℕ)) (prodVarietyMap g S) (pointSlice A p) g
    (isPullback_slice_map (pointSlice_fst A p) (pointSlice_snd A p) (pointSlice_fst B p)
      (pointSlice_snd B p) g) b hL' eN δ q hf hK' eq

end Product

section Torsor

attribute [local instance] smooth_line smooth_coordinates smooth_familySources
  smooth_ambientPairParameter smooth_prodVariety quasiCompact_prodVariety

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [ConnectedSpace (PrimeSpectrum H)] (hG : HopfAlgebra.IsReductive k H)
  (ρ : MatrixRealisation k H) {N : ℕ} {Λ : Type u}
  [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ] {P : BorelTorus k H Λ}
  (F : ∀ j, FDComod.WeightFrame P.torus (ρ.coeff j)) (a : ℕ)
  [Algebra.Smooth k (JetAlgebra k H (2 * a))]
  (hf : (rootPolynomial (X : k[X]) a).Monic)
  (hfa : (rootPolynomial (X : k[X]) a).natDegree = a)
  [∀ X : Over (Spec (CommRingCat.of k)),
    HasDerivedCategory.{u + 1} (SheafOfModules.{u} (differentialOperatorSheaf X))]
  (Q : HolonomicPreservation.{u + 1} k) (I : HolonomicInputs Q)
  {M : Hol.{u + 1} (prodVariety (ambientVariety ρ N) (ambientVariety ρ a))}
  (hM : I.operations.vanishesOn (prodVariety (ambientVariety ρ N) (ambientVariety ρ a))
    (toSchemeHom (prodVarietyFst (ambientVariety ρ N) (ambientVariety ρ a)) ⁻¹ᵁ loopFreeOpen ρ N) M)
  (hjets : Nonempty ((Q.holPull (ObjectProperty.homMk
      (prod.map (𝟙 (ambientVariety ρ N).obj) (jetActMap ρ a).hom) :
        prodVariety (ambientVariety ρ N) (prodVariety (jetVariety k H a) (ambientVariety ρ a)) ⟶
          prodVariety (ambientVariety ρ N) (ambientVariety ρ a))).obj M ≅
    (Q.holPull (ObjectProperty.homMk (prod.map (𝟙 (ambientVariety ρ N).obj)
      (prodVarietySnd (jetVariety k H a) (ambientVariety ρ a)).hom) :
        prodVariety (ambientVariety ρ N) (prodVariety (jetVariety k H a) (ambientVariety ρ a)) ⟶
          prodVariety (ambientVariety ρ N) (ambientVariety ρ a))).obj M))
  {A : Hol.{u + 1} (familyGraphs (R := k[X]) ρ a (N + a))}
  (α : A ⟶ (Q.holPull (familyQMap ρ a (N + a) (rootPolynomial (X : k[X]) a) hf hfa)).obj
    ((Q.holPush (familyEMap ρ hf hfa (rfl : N + a = N + a) ((X : (k[X])[X]) ^ N)
      (Polynomial.monic_X_pow N) (Polynomial.natDegree_X_pow N))).obj
        ((Q.holPull (prodVarietyFst _ _)).obj M)))
  (hA : I.operations.vanishesOn (familyGraphs (R := k[X]) ρ a (N + a))
    (toSchemeHom (parameterFst (graphVariety ρ a (N + a)) (ambientVariety ρ a)
      (parameterVariety k k[X])) ⁻¹ᵁ torsorFreeOpen ρ N a) A)
  (hα : ∀ x : point (k := k) ⟶ familyGraphs (R := k[X]) ρ a (N + a),
    pointImage x ∉ toSchemeHom (parameterFst (graphVariety ρ a (N + a)) (ambientVariety ρ a)
      (parameterVariety k k[X])) ⁻¹ᵁ torsorFreeOpen ρ N a →
      IsIso ((Q.holPull x).map α))
  {B : SheafOfModules.{u}
    (differentialOperatorSheaf (prodVariety (ambientVariety ρ N) (ambientVariety ρ a)).obj)}
  (hB : isQuasicoherentDModule _ B) (eM : M.obj ≅ (singleFunctor _ (1 : ℤ)).obj B)
  {K : Hol.{u + 1} (familySources (R := k[X]) ρ (N + a) (N + a))}
  (eK : K ≅ ((Q.holPush (familyRootPairMap ρ (X : k[X]) (N + a) (rootPolynomial X a) hf
    hfa)).obj A)⟦-(2 * jetsDimension k H (2 * a) : ℤ)⟧)
  {L G : Hol.{u + 1} (familySources (R := k[X]) ρ (N + a) (N + a))} (b : L ⟶ K) (b' : K ⟶ G)
  (d : G ⟶ L⟦(1 : ℤ)⟧) (hd : Triangle.mk b b' d ∈ distTriang _)
  (c : k) (hc : c ≠ 0) (p : point ⟶ parameterVariety k k[X])
  (hp : p.hom = toBaseOver _ ≫ baseMap k (Polynomial.aeval c))
  (h₁ : ((Q.holPull (pointSlice (prodVariety (ambientVariety ρ (N + a)) (ambientVariety ρ (N + a)))
    p)).obj L).obj.IsLE 1)
  (h₃ : ((Q.holPull (pointSlice (prodVariety (ambientVariety ρ (N + a)) (ambientVariety ρ (N + a)))
    p)).obj G).obj.IsGE 2)

include hG F I hM hjets α hA hα hB eM eK hd hc hp h₁ h₃ in
/-- **The lowest part of the family of pairs restricts to a monomorphism** where the roots
differ. -/
theorem mono_pull_pointSlice_lowest_torsorPairs :
    Mono ((Q.holPull (pointSlice (prodVariety (ambientVariety ρ (N + a)) (ambientVariety ρ (N + a)))
      p)).map b) := by
  have hi : (pointSlice (prodVariety (ambientVariety ρ (N + a)) (ambientVariety ρ (N + a))) p).hom =
      rationalSlice (Polynomial.aeval c) _ := by
    refine congrArg (prod.lift (𝟙 _)) ?_
    rw [hp]
    exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) (comp_toBaseOver _))
  exact mono_pull_lowest_familyRootPair_apart hG ρ F a hf hfa Q I hM hjets α hA hα hB eM c hc _
    (Triangle.mk b b' d) hd eK _ hi
    (by rwa [show (1 : ℤ) - 2 * jetsDimension k H (2 * a) -
      -(2 * jetsDimension k H (2 * a) : ℤ) = 1 by omega])
    (by rwa [show (1 : ℤ) - 2 * jetsDimension k H (2 * a) -
      -(2 * jetsDimension k H (2 * a) : ℤ) + 1 = 2 by omega])

variable {Y : SmoothVariety k} [Smooth Y.obj.hom] [CompactSpace Y.obj.left]
  [Smooth (familyGraphs (R := k[X]) ρ a (N + a)).obj.hom]
  (σ : Y ⟶ familyGraphs (R := k[X]) ρ a (N + a))
  {K' : SheafOfModules.{u} (differentialOperatorSheaf Y.obj)} (hK' : IsHolonomicDModule K')
  (eA : A ≅ ((Q.holPush σ).obj ⟨(singleFunctor _ 0).obj K',
    holonomicComplexes_single _ hK'⟩)⟦(jetsDimension k H (2 * a) : ℤ)⟧)
  (hconst : constantObjects I.operations (parameterVariety k k[X])
    ((Q.holPush (prodVarietySnd _ _)).obj L))
  (f : Y ⟶ prodVariety (ambientVariety ρ (N + a)) (parameterVariety k k[X]))
  (hfg : (σ ≫ familyRootPairMap ρ (X : k[X]) (N + a) (rootPolynomial X a) hf hfa) ≫
    prodVarietyMap (prodVarietySnd (ambientVariety ρ (N + a)) (ambientVariety ρ (N + a))) _ = f)
  [Smooth f.hom.left] [PreservesFiniteLimits (modulePullback f.hom)]
  [PreservesFiniteColimits (modulePullback f.hom)]
  [Smooth (prodVariety (ambientVariety ρ (N + a)) (parameterVariety k k[X])).obj.hom]
  {N₁ : SheafOfModules.{u} (differentialOperatorSheaf
    (prodVariety (ambientVariety ρ (N + a)) (parameterVariety k k[X])).obj)}
  (eN : ((Q.holPush (prodVarietyMap (prodVarietySnd (ambientVariety ρ (N + a))
    (ambientVariety ρ (N + a))) _)).obj L).obj ≅ (singleFunctor _ 0).obj N₁)

include hG F I hM hjets α hA hα hB eM eK hd hc hp h₁ h₃ eA hconst hfg eN in
/-- **The lowest part of the family of pairs moves the classes of the functions injectively**, the
family being read on a source `Y` over the graphs. -/
theorem exists_codimensionClasses_torsorPairs :
    ∃ Ψ ∈ codimensionClasses f.hom (jetsDimension k H (2 * a)) N₁ K',
      ∀ O : SheafOfModules.{u} (differentialOperatorSheaf
        (prodVariety (ambientVariety ρ (N + a)) (parameterVariety k k[X])).obj),
        (O ≅ structureModule _) → Function.Injective fun x : ∀ m, Ext O N₁ m =>
          gradedComp (LanglandsSatake.gradedMap (modulePullback f.hom) x) Ψ := by
  have hmono := mono_pull_pointSlice_lowest_torsorPairs hG ρ F a hf hfa Q I hM hjets α hA hα hB eM
    eK b b' d hd c hc p hp h₁ h₃
  have : SmoothOfRelativeDimension 1 (parameterVariety k k[X]).obj.hom :=
    smoothOfRelativeDimension_line k
  obtain ⟨hF⟩ := nonempty_fullyFaithful_holPull_toPoint_line k Q
  have : (I.operations.pull (toPoint (parameterVariety k k[X]))).Full := hF.full
  have : (I.operations.pull (toPoint (parameterVariety k k[X]))).Faithful := hF.faithful
  obtain ⟨eq⟩ := nonempty_iso_push_single_shift (T₁ := prodVariety (prodVariety
      (ambientVariety ρ (N + a)) (ambientVariety ρ (N + a))) (parameterVariety k k[X])) I σ
    (familyRootPairMap ρ (X : k[X]) (N + a) (rootPolynomial X a) hf hfa) rfl
    (q₁ := familyRootPairMap ρ (X : k[X]) (N + a) (rootPolynomial X a) hf hfa) HEq.rfl
    (K₁ := K) HEq.rfl (jetsDimension k H (2 * a)) eK hK' eA
  exact @exists_codimensionClasses_of_lowest_product k _ _ _ _ Q I Y
    (prodVariety (ambientVariety ρ (N + a)) (ambientVariety ρ (N + a)))
    (ambientVariety ρ (N + a)) (parameterVariety k k[X]) _ _ _
    (prodVarietySnd (ambientVariety ρ (N + a)) (ambientVariety ρ (N + a))) p
    (σ ≫ familyRootPairMap ρ (X : k[X]) (N + a) (rootPolynomial X a) hf hfa) f hfg
    _ _ _ _ _ _ L K b hmono hconst N₁ eN K' (jetsDimension k H (2 * a)) hK' eq

end Torsor

end SatakePackage.LanglandsSatake

end
