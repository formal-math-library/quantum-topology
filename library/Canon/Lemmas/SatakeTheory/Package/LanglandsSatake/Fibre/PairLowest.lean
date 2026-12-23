import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Fibre.DimensionParts
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Fibre.FamilyChartLocal
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Fibre.FamilyLowestConstant
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Fibre.FamilyLowestProducts
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Fibre.PairChartDegree

/-!
# The lowest part of the family of pairs

Let `A` lift a module of pairs to the family of the torsor over the line and let `K` be its direct
image to the pairs, shifted by its lower bound `m - 1 - 2 d`.  Then `K` is in degrees at least
zero and its lowest truncation has constant direct image to the line and is in the degree `1` on
every fibre, the rest in higher degrees.

## Main results

* `LanglandsSatake.exists_lowest_of_familyCharts`
* `LanglandsSatake.exists_lowest_torsorPairs`
-/

noncomputable section

universe w u

open CategoryTheory Limits Pretriangulated AlgebraicGeometry LanglandsStatement ClassicalLanglands
  DerivedGeometry HopfAlgebra ClassicalLanglands.ProperComparison
  SatakePackage.ClassicalLanglands.ProperComparison DerivedCategory

open scoped Polynomial

open Polynomial (X)

open LanglandsStatement.MatrixRealisation (cellColumns cellOpen)

namespace SatakePackage.LanglandsSatake

open _root_.LanglandsSatake

open SatakePackage

/-- The sources of a family are smooth. -/
theorem smooth_familySources {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H]
    (ρ : MatrixRealisation k H) (R : Type u) [CommRing R] [Algebra k R] [Algebra.Smooth k R]
    (N a : ℕ) : Smooth (familySources (R := R) ρ N a).obj.hom :=
  (familySources (R := R) ρ N a).property.1

attribute [local instance] smooth_line smooth_coordinates smooth_familySources

section Charts

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
  [∀ X : Over (Spec (CommRingCat.of k)),
    HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf X))]
  (P : HolonomicPreservation.{w} k) (I : HolonomicInputs P)
  {X₀ X₁ Y O T S B B₀ V : SmoothVariety k}
  {pr : X₁ ⟶ X₀} {e : X₁ ⟶ Y} [IsClosedImmersion (toSchemeHom e)] {q : O ⟶ Y}
  {D : O.obj.left.Opens} {off : X₀.obj.left.Opens} {π : O ⟶ T} {base : T ⟶ S} {p : T ⟶ B}
  {c : B₀ ⟶ B} [IsClosedImmersion (toSchemeHom c)] {l : B₀ ⟶ V}
  {X : Hol.{w} X₀} (hX : I.operations.vanishesOn X₀ off X) {A : Hol.{w} O}
  (a : A ⟶ (P.holPull q).obj ((P.holPush e).obj ((P.holPull pr).obj X)))
  (hA : I.operations.vanishesOn O D A)
  (ha : ∀ x : point (k := k) ⟶ O, pointImage x ∉ D → IsIso ((P.holPull x).map a))
  (U₀ : V.obj.left.Opens) (hsupp : ∀ o, toSchemeHom π o ∈ familyOpen p c l U₀ → o ∈ D)
  {κ : Type*} [Finite κ] (U : κ → V.obj.left.Opens) (hcover : ∀ v, v ∈ U₀ ∨ ∃ i, v ∈ U i)
  (F : ∀ i, FamilyChart pr e q D off π base p c l (U i))
  (hτ : ∀ i, Nonempty ((P.holPull ((F i).τ.inv ≫ (F i).forget ≫ (F i).point₀)).obj X ≅
    (P.holPull ((F i).forget ≫ (F i).point₀)).obj X))
  [∀ i, IsClosedImmersion (toSchemeHom (F i).ι)]
  [SmoothOfRelativeDimension 1 (toSchemeHom (toPoint S))] [(I.operations.pull (toPoint S)).Full]
  (s₀ : point ⟶ S) {n : ℤ} {K : Hol.{w} T} (eK : K ≅ ((P.holPush π).obj A)⟦n⟧)
  (hK : K.obj.IsGE 0)

include I hX a hA ha hsupp hcover F hτ s₀ eK hK in
/-- **The lowest truncation of a family with charts over a curve**: constant direct image to the
curve, in degree `1` on the fibres and the rest higher. -/
theorem exists_lowest_of_familyCharts :
    ∃ (L G : Hol.{w} T) (b : L ⟶ K) (b' : K ⟶ G) (d : G ⟶ L⟦(1 : ℤ)⟧),
      Triangle.mk b b' d ∈ distTriang _ ∧ L.obj.IsLE 0 ∧ L.obj.IsGE 0 ∧ G.obj.IsGE 1 ∧
        constantObjects I.operations S ((P.holPush base).obj L) ∧
        ∀ {Z : SmoothVariety k} (i : Z ⟶ T) (z : Z ⟶ point) (s : point ⟶ S),
          IsPullback (toSchemeHom i) (toSchemeHom z) (toSchemeHom base) (toSchemeHom s) →
            ((P.holPull i).obj L).obj.IsLE 1 ∧ ((P.holPull i).obj L).obj.IsGE 1 ∧
              ((P.holPull i).obj G).obj.IsGE 2 := by
  have := T.property.1
  obtain ⟨hL, G, b', d, hd, hG⟩ := exists_lowestTruncation_triangle K 0 hK
  let L : Hol.{w} T := ⟨_, hL⟩
  have hle : L.obj.IsLE 0 :=
    inferInstanceAs (TStructure.t.IsLE ((TStructure.t.truncLE 0).obj K.obj) 0)
  have hge : L.obj.IsGE 0 :=
    haveI : TStructure.t.IsGE K.obj 0 := hK
    inferInstanceAs (TStructure.t.IsGE ((TStructure.t.truncLE 0).obj K.obj) 0)
  refine ⟨L, G, _, b', d, hd, hle, hge, hG,
    constant_push_lowest_of_familyCharts P I hX a hA ha U₀ hsupp U hcover F hτ 1 s₀ _ 0 eK hK hd
      hle hG, fun i z s hfib => bounds_pull_lowest_of_products P I base (c := 1) i z s hfib hK
      (fun x => exists_local_product_of_familyCharts P I hX a hA ha U₀ hsupp U hcover F hτ
        inferInstance _ K eK _) hd hle hG⟩

omit [SmoothOfRelativeDimension 1 (toSchemeHom (toPoint S))]
  [(I.operations.pull (toPoint S)).Full] in
/-- A constant direct image, the map and the module given on an equal space. -/
private theorem constantObjects_push_of_eq {T' : SmoothVariety k} (hT : T = T') {f : T ⟶ S}
    {f' : T' ⟶ S} (hf : HEq f f') {L : Hol.{w} T} {L' : Hol.{w} T'} (hL : HEq L L')
    (h : constantObjects I.operations S ((P.holPush f).obj L)) :
    constantObjects I.operations S ((P.holPush f').obj L') := by
  subst hT
  cases hf
  cases hL
  exact h

end Charts

section Torsor

attribute [local instance 10000] EuclideanDomain.toNontrivial Polynomial.nontrivial

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [ConnectedSpace (PrimeSpectrum H)] (hG : HopfAlgebra.IsReductive k H)
  (ρ : MatrixRealisation k H) {N : ℕ} {Λ : Type u}
  [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ] {P : BorelTorus k H Λ}
  (F : ∀ j, FDComod.WeightFrame P.torus (ρ.coeff j)) (a : ℕ)
  [Algebra.Smooth k (JetAlgebra k H (2 * a))]
  (hf : (rootPolynomial (X : k[X]) a).Monic)
  (hfa : (rootPolynomial (X : k[X]) a).natDegree = a)
  [∀ X : Over (Spec (CommRingCat.of k)),
    HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf X))]
  (Q : HolonomicPreservation.{w} k) (I : HolonomicInputs Q)
  {M : Hol.{w} (prodVariety (ambientVariety ρ N) (ambientVariety ρ a))}
  (hM : I.operations.vanishesOn (prodVariety (ambientVariety ρ N) (ambientVariety ρ a))
    (toSchemeHom (prodVarietyFst (ambientVariety ρ N) (ambientVariety ρ a)) ⁻¹ᵁ loopFreeOpen ρ N) M)
  (m : ℤ) (hMm : M.obj.IsGE m)
  (hjets : Nonempty ((Q.holPull (ObjectProperty.homMk
      (prod.map (𝟙 (ambientVariety ρ N).obj) (jetActMap ρ a).hom) :
        prodVariety (ambientVariety ρ N) (prodVariety (jetVariety k H a) (ambientVariety ρ a)) ⟶
          prodVariety (ambientVariety ρ N) (ambientVariety ρ a))).obj M ≅
    (Q.holPull (ObjectProperty.homMk (prod.map (𝟙 (ambientVariety ρ N).obj)
      (prodVarietySnd (jetVariety k H a) (ambientVariety ρ a)).hom) :
        prodVariety (ambientVariety ρ N) (prodVariety (jetVariety k H a) (ambientVariety ρ a)) ⟶
          prodVariety (ambientVariety ρ N) (ambientVariety ρ a))).obj M))
  {A : Hol.{w} (familyGraphs (R := k[X]) ρ a (N + a))}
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
  (n : ℤ) (hn : n = m - 1 - 2 * jetsDimension k H (2 * a))
  {K : Hol.{w} (familySources (R := k[X]) ρ (N + a) (N + a))}
  (eK : K ≅ ((Q.holPush (familyRootPairMap ρ (X : k[X]) (N + a) (rootPolynomial X a) hf
    hfa)).obj A)⟦n⟧)

include hG F hM hMm hjets α hA hα hn eK in
/-- **The shifted direct image of the family of pairs is in degrees at least zero.** -/
theorem isGE_push_torsorPairs : K.obj.IsGE 0 := by
  subst hn
  have h := isGE_of_torsorPairCharts hG ρ F a hf hfa Q I hM m hMm hjets α hA hα
  exact
    @Triangulated.TStructure.isGE_of_iso _ _ _ _ _ _ _ TStructure.t _ _
      (((holonomicComplexes _).ι.mapIso eK) ≪≫
        ((holonomicComplexes _).ι.commShiftIso _).app _).symm 0
      (@Triangulated.TStructure.isGE_shift _ _ _ _ _ _ _ TStructure.t _
        (m - 1 - 2 * jetsDimension k H (2 * a)) (m - 1 - 2 * jetsDimension k H (2 * a)) 0
        (by omega) h)

set_option maxHeartbeats 800000 in
include hG F hM hMm hjets α hA hα hn eK in
/-- **The lowest part of the family of pairs.** -/
theorem exists_lowest_torsorPairs :
    ∃ (L G : Hol.{w} (familySources (R := k[X]) ρ (N + a) (N + a))) (b : L ⟶ K) (b' : K ⟶ G)
      (d : G ⟶ L⟦(1 : ℤ)⟧), Triangle.mk b b' d ∈ distTriang _ ∧ K.obj.IsGE 0 ∧ L.obj.IsLE 0 ∧
        L.obj.IsGE 0 ∧ G.obj.IsGE 1 ∧
        constantObjects I.operations (parameterVariety k k[X])
          ((Q.holPush (prodVarietySnd _ _)).obj L) ∧
        ∀ p : point ⟶ parameterVariety k k[X],
          ((Q.holPull (pointSlice _ p)).obj L).obj.IsLE 1 ∧
            ((Q.holPull (pointSlice _ p)).obj L).obj.IsGE 1 ∧
              ((Q.holPull (pointSlice _ p)).obj G).obj.IsGE 2 := by
  have hK := isGE_push_torsorPairs hG ρ F a hf hfa Q I hM m hMm hjets α hA hα n hn eK
  have : SmoothOfRelativeDimension 1 (toSchemeHom (toPoint (parameterVariety k k[X]))) :=
    smoothOfRelativeDimension_line k
  have : (I.operations.pull (toPoint (parameterVariety k k[X]))).Full :=
    (nonempty_fullyFaithful_holPull_toPoint_line k Q).some.full
  obtain ⟨t, ht, hcover⟩ := exists_finite_cover_cellOpen hG ρ F N
  have : ∀ l : t, IsClosedImmersion
      (toSchemeHom (torsorPairChart hG ρ F a hf hfa (ht _ l.2)).ι) :=
    fun l => isClosedImmersion_chartPairChart_ι ρ F (ht _ l.2) hf hfa _ _
  obtain ⟨L, G, b, b', d, hd, hle, hge, hG', hconst, hfib⟩ := exists_lowest_of_familyCharts
    (π := familyRootPairMap ρ (X : k[X]) (N + a) (rootPolynomial X a) hf hfa)
    (base := prodVarietySnd _ _) (c := rootInclusionMap ρ a hf hfa) (l := prodVarietyFst _ _)
    (p := parameterFst (ambientVariety ρ (N + a)) (ambientVariety ρ (N + a))
      (parameterVariety k k[X]))
    Q I hM α hA hα (loopFreeOpen ρ N)
    (fun o => mem_parameterFst_torsorFreeOpen_of_mem_familyOpen hG ρ F a hf hfa)
    (fun l : t => cellOpen F l.1 N) (fun v => (hcover v).imp_right fun ⟨l, h, hv⟩ => ⟨⟨l, h⟩, hv⟩)
    (fun l => torsorPairChart hG ρ F a hf hfa (ht _ l.2))
    (fun l => nonempty_torsorPairChart_invariance hG ρ F a hf hfa Q I hjets (ht _ l.2))
    (ObjectProperty.homMk (toBaseOver _ ≫ baseMap k (Polynomial.aeval (0 : k)))) eK hK
  exact ⟨L, G, b, b', d, hd, hK, hle, hge, hG', constantObjects_push_of_eq Q I (by exact rfl)
    (by exact HEq.rfl) (by exact HEq.rfl) hconst,
    fun p => hfib (pointSlice _ p) (toPoint _) p (isPullback_pointSlice _ p)⟩

end Torsor

end SatakePackage.LanglandsSatake

end
