import Canon.Lemmas.LanglandsSatake.Convolution.ProductDimension
import Canon.Lemmas.LanglandsSatake.Exact.PairSupport
import Canon.Lemmas.LanglandsSatake.Exact.TwistedCharts
import Canon.Lemmas.LanglandsStatement.Satake.CellIntersectionCohomology
import Canon.Lemmas.LanglandsStatement.Satake.IntersectionCohomologyInvariant
import Canon.Lemmas.SatakeTheory.PinningPart2.FibreInstance.TwistedProduct
import Canon.Lemmas.SatakeTheory.PinningPart2.IntegrateSectionClosure

/-!
# The support and the dimension of a twisted product of intersection cohomology

A Schubert variety is connected, so it lies in the part of one dimension of the ambient. The
closure of the twisted pairs over the orbits of `θ` and `μ` lies over the Schubert variety of `θ`,
so in the part of the sum of the dimensions, and the twisted product of `IC_θ` and `IC_μ` vanishes
off it: its charts carry the pairs of lattices of loops over the two closures to such pairs.

## Main results

* `SatakeTheory.exists_schubertVariety_subset_dimensionLocus`
* `SatakeTheory.isZero_stalkAb_twistedProduct`
-/

noncomputable section

universe w u

open CategoryTheory Limits AlgebraicGeometry TopologicalSpace DerivedCategory DerivedGeometry
  HopfAlgebra ClassicalLanglands ClassicalLanglands.ProperComparison LanglandsStatement
  LanglandsSatake

open AlgebraicGeometry (LoopGroup ArcGroup JetAlgebra)

namespace SatakeTheory

attribute [local instance] zariskiTopologyPoints MatrixRealisation.smooth_latticeAmbient
  SheafOfModules.hasExt

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [ConnectedSpace (PrimeSpectrum H)] {X : Type u} [AddCommGroup X]
  [Module.Free ℤ X] [Module.Finite ℤ X] (hG : IsReductive k H) (P : BorelTorus k H X)
  (ρ : MatrixRealisation k H)

include hG

/-- A Schubert variety lies in the part of one dimension of the ambient. -/
theorem exists_schubertVariety_subset_dimensionLocus {N : ℕ} {θ : X →+ ℤ} (hθ : P.IsDominant θ)
    (hb : ρ.IsBounded N (P.loopPoint θ)) :
    ∃ e, ρ.schubertVariety P N θ ⊆ dimensionLocus (ρ.latticeAmbient N k) e := by
  have hirr := ρ.isIrreducible_schubertCell hG P hθ hb
  obtain ⟨x, hx⟩ := hirr.nonempty
  obtain ⟨e, he⟩ : ∃ e, x ∈ dimensionLocus (ρ.latticeAmbient N k) e :=
    Opens.mem_iSup.1 ((iSup_dimensionLocus (ρ.latticeAmbient N k)).ge trivial)
  refine ⟨e, ?_⟩
  rw [← ρ.closure_schubertCell hG P hθ]
  exact closure_minimal (hirr.isConnected.isPreconnected.subset_isClopen
    ⟨Semipurity.isClosed_dimensionLocus e, (dimensionLocus _ e).isOpen⟩ ⟨x, hx, he⟩)
    (Semipurity.isClosed_dimensionLocus e)

variable {θ μ : X →+ ℤ}

omit hG [CharZero k] [ConnectedSpace (PrimeSpectrum H)] in
/-- The first lattice of a twisted pair over the orbit of `θ` lies in its Schubert variety. -/
theorem fst_mem_schubertVariety_of_mem_closure_pairPoints {a b : ℕ}
    {x : (ambientPair ρ a b).obj.left} (hx : x ∈ closure (pairPoints ρ P a b θ μ)) :
    (prod.fst : ρ.latticeAmbient a k ⨯ ρ.latticeAmbient b k ⟶ _).left x ∈
      ρ.schubertVariety P a θ := by
  refine closure_minimal (t := (prod.fst : ρ.latticeAmbient a k ⨯ ρ.latticeAmbient b k ⟶ _).left ⁻¹'
    ρ.schubertVariety P a θ) ?_ (isClosed_closure.preimage (Scheme.Hom.continuous _)) hx
  rintro _ ⟨⟨g, h⟩, ⟨hg, -, hgθ, -⟩, rfl⟩
  exact subset_closure ⟨g, ⟨hg, hgθ⟩, (congrArg (fun f => f.left.base (IsLocalRing.closedPoint k))
    (prod.lift_fst (ρ.loopPoint a g) (ρ.loopPoint b (g * h)))).symm⟩

/-- A translation whose orbit meets a Schubert variety in the lattice of a loop lies in the closure
of its orbit. -/
theorem grassmannianPoint_mem_closure_of_mem_schubertVariety {N : ℕ} (hθ : P.IsDominant θ)
    (hb : ρ.IsBounded N (P.loopPoint θ)) {a : X →+ ℤ} {g : LoopGroup k H k}
    (hg : ρ.IsBounded N g) (hga : loopQuotientPoint k H (CommAlgCat.of k k) g ∈ P.arcOrbit a)
    (hmem : ρ.loopClosedPoint N g ∈ ρ.schubertVariety P N θ) :
    P.grassmannianPoint a ∈ closure (P.arcOrbit θ) := by
  have hne : (ρ.schubertPoints P N θ).Nonempty := ⟨_, P.loopPoint θ, ⟨hb, 1, by simp⟩, rfl⟩
  obtain ⟨g', ⟨hg', hg'θ⟩, he⟩ := (ρ.schubertVariety_inter_closedPoints hG P hne).subset
    ⟨hmem, closedPoint_mem_closedPoints (ρ.loopPoint N g)⟩
  have hgθ : loopQuotientPoint k H (CommAlgCat.of k k) g ∈ closure (P.arcOrbit θ) :=
    ((ρ.loopClosedPoint_eq_iff_class hG P hg hg').1 he.symm).symm ▸ hg'θ
  rw [P.closure_arcOrbit_eq hG hθ] at hgθ ⊢
  obtain ⟨ν, hν, hgν⟩ := Set.mem_iUnion₂.1 hgθ
  refine Set.mem_iUnion₂.2 ⟨ν, hν, ?_⟩
  obtain ⟨c, hc⟩ := hga
  rw [← hc] at hgν
  have h := P.arc_mul_mem_arcOrbit ν c⁻¹ hgν
  simpa [BorelTorus.grassmannianPoint] using h

omit hG in
/-- The lattices of loops in a set of pairs. -/
abbrev loopPairs (M N : ℕ) (l m : X →+ ℤ) :
    Set (ρ.latticeAmbient M k ⨯ ρ.latticeAmbient N k).left :=
  (fun q : LoopGroup k H k × LoopGroup k H k =>
      (prod.lift (ρ.loopPoint M q.1) (ρ.loopPoint N q.2)).left.base (IsLocalRing.closedPoint k)) ''
    {q | ρ.IsBounded M q.1 ∧ ρ.IsBounded N q.2 ∧
      loopQuotientPoint k H (CommAlgCat.of k k) q.1 ∈ P.arcOrbit l ∧
      loopQuotientPoint k H (CommAlgCat.of k k) q.2 ∈ P.arcOrbit m}

set_option maxHeartbeats 800000 in
-- each mention of the operations synthesises the instances of the family of holonomic complexes
/-- **The costalks along a constant factor of a module on the product of two Schubert varieties**,
and of its dual, lie at pairs of loops over orbits in the two closures. -/
theorem exists_costalk_productHomology
    [∀ X : Over (Spec (CommRingCat.of k)),
      HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf X))]
    {Q : HolonomicPreservation.{w} k} (hθ : P.IsDominant θ) (hμ : P.IsDominant μ) {M N : ℕ}
    (hbθ : ρ.IsBounded M (P.loopPoint θ)) (hbμ : ρ.IsBounded N (P.loopPoint μ))
    {E₀ : SheafOfModules.{u} (differentialOperatorSheaf
      (ρ.latticeAmbient M k ⨯ ρ.latticeAmbient N k))}
    (hE₀ : haveI := (ambientPair ρ M N).property.1; IsHolonomicDModule E₀)
    (hinv : IsInvariantAlong (prod.map (ρ.ambientAction M) (ρ.ambientAction N))
      (prod.map (ρ.ambientProjection M (JetAlgebra k H (2 * M)))
        (ρ.ambientProjection N (JetAlgebra k H (2 * N)))) E₀)
    (hsupp : ∀ V : (ρ.latticeAmbient M k ⨯ ρ.latticeAmbient N k).left.Opens,
      Disjoint (V : Set (ρ.latticeAmbient M k ⨯ ρ.latticeAmbient N k).left)
        ((prod.fst : ρ.latticeAmbient M k ⨯ ρ.latticeAmbient N k ⟶ _).left ⁻¹'
            ρ.schubertVariety P M θ ∩
          (prod.snd : ρ.latticeAmbient M k ⨯ ρ.latticeAmbient N k ⟶ _).left ⁻¹'
            ρ.schubertVariety P N μ) → IsZeroOn E₀ V)
    (J : SmoothVariety k) (m : ℤ) (z : point ⟶ ambientPair ρ M N) :
    let K₀ := productHomology (P := Q) J
      ⟨_, haveI := (ambientPair ρ M N).property.1
        holonomicComplexes_single (ambientPair ρ M N).obj hE₀⟩ m
    (IsZero ((Q.holPull z).obj K₀) ∨
      ∃ i : {p : (X →+ ℤ) × (X →+ ℤ) // P.grassmannianPoint p.1 ∈ closure (P.arcOrbit θ) ∧
          P.grassmannianPoint p.2 ∈ closure (P.arcOrbit μ)},
        pointImage z ∈ loopPairs P ρ M N i.1.1 i.1.2 ∧
          ((Q.holPull z).obj K₀).obj.IsGE (i.1.1 P.twoRho + i.1.2 P.twoRho)) ∧
    (IsZero ((Q.holPull z).obj ((Q.holDual _).obj (.op K₀))) ∨
      ∃ i : {p : (X →+ ℤ) × (X →+ ℤ) // P.grassmannianPoint p.1 ∈ closure (P.arcOrbit θ) ∧
          P.grassmannianPoint p.2 ∈ closure (P.arcOrbit μ)},
        pointImage z ∈ loopPairs P ρ M N i.1.1 i.1.2 ∧
          ((Q.holPull z).obj ((Q.holDual _).obj (.op K₀))).obj.IsGE
            (i.1.1 P.twoRho + i.1.2 P.twoRho)) := by
  obtain ⟨I⟩ := nonempty_holonomicInputs Q
  have := (ambientPair ρ M N).property.1
  intro K₀
  obtain ⟨S₀, -, hprof⟩ := exists_profile_productHomology ρ hG P (P := Q) hE₀ hinv {θ} {μ}
    (fun V hV => hsupp V (by simpa using hV)) J
  by_cases hz : pointImage z ∈
      ((prod.fst : ρ.latticeAmbient M k ⨯ ρ.latticeAmbient N k ⟶ _).left ⁻¹'
          ρ.schubertVariety P M θ ∩
        (prod.snd : ρ.latticeAmbient M k ⨯ ρ.latticeAmbient N k ⟶ _).left ⁻¹'
          ρ.schubertVariety P N μ)
  · have hpts : ∀ p : {p // p ∈ S₀}, pointImage z ∈ loopPairs P ρ M N p.1.1 p.1.2 →
        P.grassmannianPoint p.1.1 ∈ closure (P.arcOrbit θ) ∧
          P.grassmannianPoint p.1.2 ∈ closure (P.arcOrbit μ) := by
      rintro p ⟨⟨g, h⟩, ⟨hg, hh, hgl, hhm⟩, hq⟩
      rw [← hq] at hz
      have e₁ : (prod.fst : ρ.latticeAmbient M k ⨯ ρ.latticeAmbient N k ⟶ _).left
          ((prod.lift (ρ.loopPoint M g) (ρ.loopPoint N h)).left.base
            (IsLocalRing.closedPoint k)) = ρ.loopClosedPoint M g :=
        congrArg (fun f : baseOver k k ⟶ ρ.latticeAmbient M k =>
          f.left.base (IsLocalRing.closedPoint k)) (prod.lift_fst _ _)
      have e₂ : (prod.snd : ρ.latticeAmbient M k ⨯ ρ.latticeAmbient N k ⟶ _).left
          ((prod.lift (ρ.loopPoint M g) (ρ.loopPoint N h)).left.base
            (IsLocalRing.closedPoint k)) = ρ.loopClosedPoint N h :=
        congrArg (fun f : baseOver k k ⟶ ρ.latticeAmbient N k =>
          f.left.base (IsLocalRing.closedPoint k)) (prod.lift_snd _ _)
      exact ⟨grassmannianPoint_mem_closure_of_mem_schubertVariety hG P ρ hθ hbθ hg hgl
          (e₁ ▸ hz.1),
        grassmannianPoint_mem_closure_of_mem_schubertVariety hG P ρ hμ hbμ hh hhm (e₂ ▸ hz.2)⟩
    exact (hprof m z).imp
      (Or.imp id fun ⟨p, hp, h⟩ => ⟨⟨p.1, hpts p hp⟩, hp, h⟩)
      (Or.imp id fun ⟨p, hp, h⟩ => ⟨⟨p.1, hpts p hp⟩, hp, h⟩)
  · let U : (ambientPair ρ M N).obj.left.Opens :=
      ⟨((prod.fst : ρ.latticeAmbient M k ⨯ ρ.latticeAmbient N k ⟶ _).left ⁻¹'
            ρ.schubertVariety P M θ ∩
          (prod.snd : ρ.latticeAmbient M k ⨯ ρ.latticeAmbient N k ⟶ _).left ⁻¹'
            ρ.schubertVariety P N μ)ᶜ,
        ((isClosed_closure.preimage (Scheme.Hom.continuous _)).inter
        (isClosed_closure.preimage (Scheme.Hom.continuous _))).isOpen_compl⟩
    have hU : IsZeroOn E₀ U := hsupp U disjoint_compl_left
    have hF₀ := isZeroOn_productHomology I (J := J)
      (M := ⟨_, holonomicComplexes_single (ambientPair ρ M N).obj hE₀⟩) (Iso.refl _) hE₀ m hU
    have hF := ((Q.holPush (pullbackSnd (toPoint J) (toPoint (ambientPair ρ M N)))).obj
      ((Q.holPull (pullbackSnd (toPoint J) (toPoint (ambientPair ρ M N)))).obj
        ⟨_, holonomicComplexes_single (ambientPair ρ M N).obj hE₀⟩)).property.2 m
    obtain ⟨F', -, ⟨d⟩⟩ := exists_isHolonomicDModule_iso_duality hF
    exact ⟨Or.inl (isZero_holPull_of_isZeroOn Q K₀ (Iso.refl _) hF₀ z hz),
      Or.inl (isZero_holPull_of_isZeroOn Q ((Q.holDual _).obj (.op K₀)) d
        (isZeroOn_of_iso_duality hF d hF₀) z hz)⟩

omit hG [ConnectedSpace (PrimeSpectrum H)] [HopfAlgebra k H] in
/-- **A direct image with twisted charts vanishes off the points related to those of the
costalks** along the constant factor. -/
theorem isZeroOn_homology_of_hasTwistedCharts
    [∀ X : Over (Spec (CommRingCat.of k)),
      HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf X))]
    {Q : HolonomicPreservation.{w} k} (I : HolonomicInputs Q) {S T Z J : SmoothVariety k}
    {π : S ⟶ T} {d : ℕ} {E : SheafOfModules.{u} (differentialOperatorSheaf S.obj)}
    {E₀ : SheafOfModules.{u} (differentialOperatorSheaf Z.obj)}
    {R : (point ⟶ T) → (point ⟶ Z) → Prop} (hc : HasTwistedCharts π J d E E₀ R)
    (hE : IsHolonomicDModule E) (hE₀ : IsHolonomicDModule E₀) {κ : Type*}
    (S₀ : κ → Set Z.obj.left) (c : κ → ℤ) (U : T.obj.left.Opens)
    (hR : ∀ x z, R x z → ∀ i, pointImage z ∈ S₀ i → pointImage x ∉ U)
    (hK₀ : ∀ (m : ℤ) (z : point ⟶ Z),
      let K₀ := productHomology (P := Q) J
        ⟨_, haveI := Z.property.1; holonomicComplexes_single Z.obj hE₀⟩ m
      (IsZero ((Q.holPull z).obj K₀) ∨
        ∃ i, pointImage z ∈ S₀ i ∧ ((Q.holPull z).obj K₀).obj.IsGE (c i)) ∧
      (IsZero ((Q.holPull z).obj ((Q.holDual Z).obj (.op K₀))) ∨
        ∃ i, pointImage z ∈ S₀ i ∧
          ((Q.holPull z).obj ((Q.holDual Z).obj (.op K₀))).obj.IsGE (c i)))
    (n : ℤ) :
    IsZeroOn ((homologyFunctor _ n).obj ((Q.holPush π).obj
      ⟨_, haveI := S.property.1; holonomicComplexes_single S.obj hE⟩).obj) U := by
  have := T.property.1
  refine (vanishesOn_single_iff I U (pushHomology (P := Q) π _ n)
    (((Q.holPush π).obj _).property.2 n).1.1 (Iso.refl _)).1
      (vanishesOn_of_isZero_costalk I U _ fun x hx => ?_)
  exact (hc.costalkProfile I hE hE₀ S₀ c (fun _ => (U : Set T.obj.left)ᶜ) c id (fun _ => le_rfl) hR
    hK₀ n x).1.resolve_right fun ⟨_, h, _⟩ => h hx

variable {a N : ℕ} (hθ : P.IsDominant θ) (hμ : P.IsDominant μ)
  (hbθ : ρ.IsBounded N (P.loopPoint θ)) (hbμ : ρ.IsBounded a (P.loopPoint μ))
  {A : SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient (a + N) k))}
  (hA : ρ.IsIntersectionCohomology P (a + N) θ A)
  {B : SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient a k))}
  (hB : ρ.IsIntersectionCohomology P a μ B)

set_option maxHeartbeats 2000000 in
-- each mention of the operations synthesises the instances of the family of holonomic complexes
include hθ hμ hbθ hbμ hA hB in
/-- **The twisted product vanishes off the closure of the twisted pairs.** -/
theorem isZero_stalkAb_twistedProduct (x : (ambientPair ρ (a + N) (a + N)).obj.left)
    (hx : x ∉ closure (pairPoints ρ P (a + N) (a + N) θ μ)) :
    IsZero ((SheafOfModules.stalkAb _ x).obj (((twistedProduct ρ a (a + N)).obj A).obj B)) := by
  let : ∀ Y : Over (Spec (CommRingCat.of k)),
      HasDerivedCategory.{u + 1} (SheafOfModules.{u} (differentialOperatorSheaf Y)) :=
    fun _ => HasDerivedCategory.standard _
  have Q : HolonomicPreservation.{u + 1} k := holonomicPreservation
  obtain ⟨I⟩ := nonempty_holonomicInputs Q
  have := hG.1
  have : IsDomain H := HopfAlgebra.isDomain_of_connectedSpace k H
  have := JetAlgebra.smooth k H (2 * a)
  have hA' := MatrixRealisation.IsIntersectionCohomology.isSatakeModule hG P ρ hθ hA
  have hB' := MatrixRealisation.IsIntersectionCohomology.isSatakeModule hG P ρ hμ hB
  have := smooth_graphAmbient ρ a (a + N)
  have := (ambientPair ρ (a + N) a).property.1
  have := (graphPairs ρ a (a + N)).property.1
  have := (ambientPair ρ (a + N) (a + N)).property.1
  have hbN : ∀ {g : LoopGroup k H k}, ρ.IsBounded N g → ρ.IsBounded (a + N) g :=
    fun hg => isBounded_mono ρ (Nat.le_add_left N a) hg
  -- the support of the two modules
  have hsub : ∀ {L : ℕ} {l : X →+ ℤ}, closure (ρ.schubertCell P L l) ⊆ ρ.schubertVariety P L l :=
    fun {_ _} => closure_minimal Set.sdiff_subset isClosed_closure
  have hzero : ∀ {L : ℕ} {l : X →+ ℤ}
      {C : SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient L k))},
      ρ.IsIntersectionCohomology P L l C → ∀ V : (ρ.latticeAmbient L k).left.Opens,
      Disjoint (V : Set (ρ.latticeAmbient L k).left) (ρ.schubertVariety P L l) → IsZeroOn C V :=
    fun hC V hV W hW => hC.2.2.1 W fun z hz hcl => Set.disjoint_left.1 hV (hW hz) (hsub hcl)
  have hA₀ : IsZeroOn A ⟨(closure (ρ.loopClosedPoint (a + N) '' {g | ρ.IsBounded N g}))ᶜ,
      isClosed_closure.isOpen_compl⟩ := by
    suffices h : ρ.schubertPoints P (a + N) θ ⊆
        closure (ρ.loopClosedPoint (a + N) '' {g | ρ.IsBounded N g}) from
      hzero hA _ (Set.disjoint_left.2 fun z hz hzθ => hz (closure_minimal h isClosed_closure hzθ))
    rintro _ ⟨g, ⟨hg, hgθ⟩, rfl⟩
    obtain ⟨g₁, hg₁, hg₁e⟩ := ρ.exists_isBounded_of_mem_closure hG P (N := N)
      ⟨_, P.loopPoint θ, ⟨hbθ, 1, by simp⟩, rfl⟩ (subset_closure hgθ)
    exact subset_closure ⟨g, ρ.isBounded_of_class_eq hG P hg₁e hg₁, rfl⟩
  let Z : Set (ρ.latticeAmbient (a + N) k ⨯ ρ.latticeAmbient a k).left :=
    (prod.fst : ρ.latticeAmbient (a + N) k ⨯ ρ.latticeAmbient a k ⟶ _).left ⁻¹'
        ρ.schubertVariety P (a + N) θ ∩
      (prod.snd : ρ.latticeAmbient (a + N) k ⨯ ρ.latticeAmbient a k ⟶ _).left ⁻¹'
        ρ.schubertVariety P a μ
  have hsuppE : ∀ V : (ρ.latticeAmbient (a + N) k ⨯ ρ.latticeAmbient a k).left.Opens,
      Disjoint (V : Set (ρ.latticeAmbient (a + N) k ⨯ ρ.latticeAmbient a k).left) Z →
        IsZeroOn (((externalProduct _ _).obj A).obj B) V :=
    fun V hV => isZeroOn_externalProduct isClosed_closure isClosed_closure (hzero hA) (hzero hB) V hV
  have hE₀ : IsHolonomicDModule (((externalProduct _ _).obj A).obj B) :=
    isHolonomicDModule_externalProduct (ambientPair ρ (a + N) a).property.1 hA'.1 hB'.1
  have hE := isHolonomicDModule_pairModule_graphLift ρ P hA' hB'
  have hc : HasTwistedCharts (X := ambientPair ρ (a + N) a) (T := latticePairs ρ (a + N))
      (pairVarietyHom ρ a (a + N)) _ _ _ _ (IsTwistedPoint ρ) :=
    hasTwistedCharts_externalProduct ρ hG P (M := a) (N := N) I hA'.1 hA₀ hB'.1 hB'.2.2
  have hTP := isZeroOn_homology_of_hasTwistedCharts I hc hE hE₀
    (κ := {p : (X →+ ℤ) × (X →+ ℤ) // P.grassmannianPoint p.1 ∈ closure (P.arcOrbit θ) ∧
      P.grassmannianPoint p.2 ∈ closure (P.arcOrbit μ)})
    (fun i => loopPairs P ρ (a + N) a i.1.1 i.1.2) (fun i => i.1.1 P.twoRho + i.1.2 P.twoRho)
    ⟨(closure (pairPoints ρ P (a + N) (a + N) θ μ))ᶜ, isClosed_closure.isOpen_compl⟩
    (fun x z hxz i hi hx => hx (pairPoints_subset_closure hG P ρ hθ hμ hbθ hbμ i.2.1 i.2.2
      (mem_pairPoints_of_isTwistedPoint ρ hG P hxz (l := i.1.1) (m := i.1.2) hi)))
    (exists_costalk_productHomology hG P ρ hθ hμ (hbN hbθ) hbμ hE₀
      (isInvariantAlong_jets_externalProduct ρ P hA' hB') hsuppE _)
    (-(jetsDimension k H (2 * a) : ℤ))
  rw [twistedProduct_obj_obj_eq ρ A B]
  exact Semipurity.isZero_stalkAb_of_isZeroOn hTP hx

end SatakeTheory

end
