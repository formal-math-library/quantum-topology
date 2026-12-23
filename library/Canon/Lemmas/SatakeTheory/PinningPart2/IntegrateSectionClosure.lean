import Canon.Lemmas.LanglandsSatake.Exact.PairDegreeZero
import Canon.Lemmas.LanglandsSatake.Graph.LocusLocal
import Canon.Lemmas.LanglandsSatake.Convolution.LevelSchubert
import Canon.Lemmas.LanglandsSatake.Graph.LoopValues
import Canon.Lemmas.ClassicalLanglands.Convolution.Orbit.Image
import Canon.Lemmas.ClassicalLanglands.Schubert.Bridge.OrbitClauses
import Canon.Lemmas.LanglandsStatement.Satake.CellStrata
import Canon.Lemmas.SatakeTheory.PinningPart2.IntegrateSectionSplit

/-!
# Twisted pairs over orbits in closures of orbits

Let the orbits of `a` and `b` lie in the closures of those of `θ` and `μ`. Then the pairs
`(g, g h)` over the orbits of `a` and `b` lie in the closure of those over the orbits of `θ` and
`μ`: for a fixed graph of `g` the pair is a morphism in `h`, and the graphs over a closure of
orbits are in the closure of the graphs over the orbit, the graphs being smooth over the lattices.

## Main results

* `SatakeTheory.pairPoints_subset_closure`: the inclusion.
* `SatakeTheory.exists_pairPoints_subset_closure`: the translation that gives a section over a cell.
-/

noncomputable section

open CategoryTheory Limits AlgebraicGeometry TopologicalSpace Topology HopfAlgebra
open ClassicalLanglands ClassicalLanglands.ProperComparison
open LanglandsStatement LanglandsSatake
open AlgebraicGeometry (LoopGroup ArcGroup JetAlgebra)
open scoped TensorProduct

universe u

namespace SatakeTheory

attribute [local instance] zariskiTopologyPoints

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [ConnectedSpace (PrimeSpectrum H)] {X : Type u} [AddCommGroup X]
  [Module.Free ℤ X] [Module.Finite ℤ X] (hG : IsReductive k H) (P : BorelTorus k H X)
  (ρ : MatrixRealisation k H) {M N : ℕ}

include hG in
/-- The orbit of a translation in the closure of the orbit of a dominant cocharacter lies in that
closure. -/
theorem arcOrbit_subset_closure {θ a : X →+ ℤ} (hθ : P.IsDominant θ)
    (ha : P.grassmannianPoint a ∈ closure (P.arcOrbit θ)) :
    P.arcOrbit a ⊆ closure (P.arcOrbit θ) := by
  rw [P.closure_arcOrbit_eq hG hθ] at ha ⊢
  obtain ⟨ν, hν, haν⟩ := Set.mem_iUnion₂.1 ha
  rintro _ ⟨c, rfl⟩
  exact Set.mem_biUnion hν (P.arc_mul_mem_arcOrbit ν c haν)

include hG P in
/-- The graphs of the loops over the closure of an orbit lie in the closure of the graphs of the
loops over the orbit: a closed set with the latter has the former. -/
theorem graphPoint_mem_of_mem_closure {θ : X →+ ℤ} (hθ : ρ.IsBounded N (P.loopPoint θ))
    {Z : Set (graphAmbient ρ M (M + N)).left} (hZ : IsClosed Z)
    (hmem : ∀ (g : LoopGroup k H k) (hg : ρ.IsBounded N g),
      loopQuotientPoint k H (CommAlgCat.of k k) g ∈ P.arcOrbit θ →
      (graphPoint ρ M N g hg).left.base (IsLocalRing.closedPoint k) ∈ Z)
    {g : LoopGroup k H k} (hg : ρ.IsBounded N g)
    (hgθ : loopQuotientPoint k H (CommAlgCat.of k k) g ∈ closure (P.arcOrbit θ)) :
    (graphPoint ρ M N g hg).left.base (IsLocalRing.closedPoint k) ∈ Z := by
  have : Algebra.Smooth k H := hG.1
  have := smooth_graphAmbient ρ M (M + N)
  have := ρ.smooth_latticeAmbient (M + N) k
  obtain ⟨R, _, _, D, u, _, hgu, huhom, ⟨hpq, -⟩, hlocus⟩ :=
    exists_torsorChart_image ρ hG P (M := M) hg
  have hR : Smooth (Spec.map (CommRingCat.ofHom (algebraMap k R))) := huhom ▸ inferInstance
  have : Algebra.Smooth k R :=
    RingHom.smooth_algebraMap.1 ((HasRingHomProperty.Spec_iff (P := @Smooth.{u})).1 hR)
  have : Algebra.Smooth k (JetAlgebra k H (2 * M)) := JetAlgebra.smooth k H (2 * M)
  have : Algebra.Smooth k (R ⊗[k] JetAlgebra k H (2 * M)) :=
    Algebra.Smooth.comp k R (R ⊗[k] JetAlgebra k H (2 * M))
  let p := Spec.map (CommRingCat.ofHom (algebraMap R (R ⊗[k] JetAlgebra k H (2 * M))))
  have : Smooth p := (HasRingHomProperty.Spec_iff (P := @Smooth.{u})).2
    ((RingHom.smooth_algebraMap (R := R) (S := R ⊗[k] JetAlgebra k H (2 * M))).2 inferInstance)
  let q := p ≫ u
  have hq : D.jetPointMap ≫ (graphLattice ρ M (M + N)).left = q := hpq
  have hmono : ∀ {g : LoopGroup k H k}, ρ.IsBounded N g → ρ.IsBounded (M + N) g :=
    fun h => isBounded_mono ρ (Nat.le_add_left N M) h
  let S : Set (ρ.latticeAmbient (M + N) k).left :=
    ρ.loopClosedPoint (M + N) '' {g | ρ.IsBounded N g ∧
      loopQuotientPoint k H (CommAlgCat.of k k) g ∈ P.arcOrbit θ}
  -- the chart has the graph of `g` at a point over the closure of `S`
  have hgraph : (graphPoint ρ M N g hg).left.base (IsLocalRing.closedPoint k) ∈
      loopGraphLocus ρ M N ∩ (graphLattice ρ M (M + N)).left ⁻¹' Set.range u :=
    ⟨subset_closure ⟨⟨g, hg⟩, rfl⟩,
      (congrArg (· ∈ Set.range u) (graphLattice_graphPoint_closedPoint ρ hg)).mpr hgu⟩
  obtain ⟨s, -, hs⟩ := hlocus.subset hgraph
  have hqs : q s ∈ closure S := by
    rw [← hq]
    change (graphLattice ρ M (M + N)).left (D.jetPointMap s) ∈ closure S
    rw [hs]
    refine (congrArg (· ∈ closure S) (graphLattice_graphPoint_closedPoint ρ hg)).mpr ?_
    have hne : (ρ.schubertPoints P (M + N) θ).Nonempty :=
      ⟨_, P.loopPoint θ, ⟨hmono hθ, 1, by simp⟩, rfl⟩
    refine closure_mono ?_ ((ρ.schubertVariety_inter_closedPoints hG P hne).superset
      ⟨g, ⟨hmono hg, hgθ⟩, rfl⟩).1
    rintro _ ⟨γ, ⟨-, hγ⟩, rfl⟩
    exact ⟨γ, ⟨LanglandsSatake.isBounded_of_mem_arcOrbit hθ hγ, hγ⟩, rfl⟩
  -- the closed points of the chart over `S` are graphs over the orbit
  have : LocallyOfFiniteType (D.jetPointMap ≫ (graphLattice ρ M (M + N)).left) := by
    rw [hq]
    infer_instance
  have : LocallyOfFiniteType D.jetPointMap :=
    locallyOfFiniteType_of_comp D.jetPointMap (graphLattice ρ M (M + N)).left
  have : JacobsonSpace (graphAmbient ρ M (M + N)).left :=
    LocallyOfFiniteType.jacobsonSpace (graphAmbient ρ M (M + N)).hom
  have : LocallyOfFiniteType (q ≫ (ρ.latticeAmbient (M + N) k).hom) := inferInstance
  have : JacobsonSpace (Spec (CommRingCat.of (R ⊗[k] JetAlgebra k H (2 * M)))) :=
    LocallyOfFiniteType.jacobsonSpace (q ≫ (ρ.latticeAmbient (M + N) k).hom)
  have hsub : q ⁻¹' S ⊆ D.jetPointMap ⁻¹' Z := by
    intro x hx
    have hcl : IsClosed (q ⁻¹' {q x}) := by
      obtain ⟨γ, -, hγ⟩ := hx
      rw [← hγ]
      exact (ρ.isClosed_loopClosedPoint γ).preimage q.continuous
    have hxc : x ∈ closure (q ⁻¹' {q x} ∩ closedPoints _) := by
      rw [JacobsonSpace.closure_inter_closedPoints hcl]
      rfl
    refine closure_minimal ?_ (hZ.preimage D.jetPointMap.continuous) hxc
    rintro x' ⟨hx', hxc'⟩
    have hx'S : q x' ∈ S := (show q x' = q x from hx') ▸ hx
    obtain ⟨γ, ⟨hγ, hγθ⟩, hγx⟩ := hx'S
    have hgr : D.jetPointMap x' ∈ loopGraphLocus ρ M N :=
      (hlocus.superset ⟨x', (show q x' ∈ closure _ from hγx ▸ subset_closure ⟨γ, hγ, rfl⟩),
        rfl⟩).1
    obtain ⟨⟨γ', hγ'⟩, he⟩ := (loopGraphLocus_inter_closedPoints ρ hG P).subset
      ⟨hgr, D.jetPointMap.closePoints_subset_preimage_closedPoints hxc'⟩
    refine Set.mem_preimage.2 ((congrArg (· ∈ Z) he).mp (hmem γ' hγ' ?_))
    have hlat : ρ.loopClosedPoint (M + N) γ' = ρ.loopClosedPoint (M + N) γ := by
      rw [hγx, ← hq, ← graphLattice_graphPoint_closedPoint ρ hγ']
      exact congrArg (graphLattice ρ M (M + N)).left he
    rw [(ρ.loopClosedPoint_eq_iff_class hG P (hmono hγ') (hmono hγ)).1 hlat]
    exact hγθ
  have hopen : IsOpenMap q := q.isOpenMap
  exact hs ▸ closure_minimal hsub (hZ.preimage D.jetPointMap.continuous)
    (hopen.preimage_closure_subset_closure_preimage hqs)

include hG in
/-- **The twisted pairs over orbits in the closures of those of `θ` and `μ` lie in the closure of
the twisted pairs over the latter.** -/
theorem pairPoints_subset_closure {θ μ a b : X →+ ℤ} (hθ : P.IsDominant θ) (hμ : P.IsDominant μ)
    (hbθ : ρ.IsBounded N (P.loopPoint θ)) (hbμ : ρ.IsBounded M (P.loopPoint μ))
    (ha : P.grassmannianPoint a ∈ closure (P.arcOrbit θ))
    (hb : P.grassmannianPoint b ∈ closure (P.arcOrbit μ)) :
    pairPoints ρ P (M + N) (M + N) a b ⊆ closure (pairPoints ρ P (M + N) (M + N) θ μ) := by
  rintro _ ⟨⟨g, h⟩, ⟨-, -, hga, hhb⟩, rfl⟩
  have hgθ := arcOrbit_subset_closure hG P hθ ha hga
  have hhμ := arcOrbit_subset_closure hG P hμ hb hhb
  have hθne : (ρ.schubertPoints P N θ).Nonempty := ⟨_, P.loopPoint θ, ⟨hbθ, 1, by simp⟩, rfl⟩
  have hμne : (ρ.schubertPoints P M μ).Nonempty := ⟨_, P.loopPoint μ, ⟨hbμ, 1, by simp⟩, rfl⟩
  obtain ⟨g₁, hg₁, hg₁e⟩ := ρ.exists_isBounded_of_mem_closure hG P hθne hgθ
  obtain ⟨h₁, hh₁, hh₁e⟩ := ρ.exists_isBounded_of_mem_closure hG P hμne hhμ
  have hg : ρ.IsBounded N g := ρ.isBounded_of_class_eq hG P hg₁e hg₁
  have hh : ρ.IsBounded M h := ρ.isBounded_of_class_eq hG P hh₁e hh₁
  let f : graphAmbient ρ M (M + N) ⨯ ρ.latticeAmbient M k ⟶
      ρ.latticeAmbient (M + N) k ⨯ ρ.latticeAmbient (M + N) k := graphPair ρ M (M + N)
  let K := closure (pairPoints ρ P (M + N) (M + N) θ μ)
  let φ (G : rationalPointObj ⟶ graphAmbient ρ M (M + N)) :
      ρ.latticeAmbient M k ⟶ ρ.latticeAmbient (M + N) k ⨯ ρ.latticeAmbient (M + N) k :=
    prod.lift ((Over.homMk ((ρ.latticeAmbient M k).hom ≫ G.left) (by
      rw [Category.assoc, Over.w G, rationalPointObj_hom]
      exact Category.comp_id _) :
        ρ.latticeAmbient M k ⟶ graphAmbient ρ M (M + N))) (𝟙 _) ≫ f
  let ψ (p : rationalPointObj ⟶ ρ.latticeAmbient M k) :
      graphAmbient ρ M (M + N) ⟶ ρ.latticeAmbient (M + N) k ⨯ ρ.latticeAmbient (M + N) k :=
    prod.lift (𝟙 _) (Over.homMk ((graphAmbient ρ M (M + N)).hom ≫ p.left) (by
      rw [Category.assoc, Over.w p, rationalPointObj_hom]
      exact Category.comp_id _)) ≫ f
  have hconst : ∀ {A B : Over (Spec (CommRingCat.of k))} (p : rationalPointObj ⟶ B)
      (q : rationalPointObj ⟶ A) (e : (A.hom ≫ p.left) ≫ B.hom = A.hom),
      q ≫ (Over.homMk (A.hom ≫ p.left) e : A ⟶ B) = p := fun {A B} p q _ => by
    refine Over.OverMorphism.ext ((Category.assoc _ _ _).symm.trans ?_)
    rw [Over.w q, rationalPointObj_hom, Category.id_comp]
  have hval : ∀ {g h : LoopGroup k H k} (hg : ρ.IsBounded N g), ρ.IsBounded M h →
      (φ (graphPoint ρ M N g hg)).left (ρ.loopClosedPoint M h) =
        (prod.lift (ρ.loopPoint (M + N) g) (ρ.loopPoint (M + N) (g * h))).left.base
          (IsLocalRing.closedPoint k) ∧
      (ψ (ρ.loopPoint M h)).left ((graphPoint ρ M N g hg).left.base (IsLocalRing.closedPoint k)) =
        (prod.lift (ρ.loopPoint (M + N) g) (ρ.loopPoint (M + N) (g * h))).left.base
          (IsLocalRing.closedPoint k) := by
    intro g h hg hh
    rw [← graphPoint_graphPair ρ hg hh]
    constructor
    · change (ρ.loopPoint M h ≫ φ (graphPoint ρ M N g hg)).left.base _ = _
      simp only [φ, f, ← Category.assoc, prod.comp_lift, Category.comp_id, hconst]
    · change (graphPoint ρ M N g hg ≫ ψ (ρ.loopPoint M h)).left.base _ = _
      simp only [ψ, f, ← Category.assoc, prod.comp_lift, Category.comp_id, hconst]
  have horbit : ∀ (g : LoopGroup k H k) (hg : ρ.IsBounded N g),
      loopQuotientPoint k H (CommAlgCat.of k k) g ∈ P.arcOrbit θ →
      (graphPoint ρ M N g hg).left.base (IsLocalRing.closedPoint k) ∈
        (ψ (ρ.loopPoint M h)).left ⁻¹' K := by
    intro g hg hgθ
    rw [Set.mem_preimage, (hval hg hh).2, ← (hval hg hh).1]
    have hmem := ((ρ.schubertVariety_inter_closedPoints hG P hμne).superset
      ⟨h, ⟨hh, hhμ⟩, rfl⟩).1
    refine closure_minimal ?_ (isClosed_closure.preimage (φ _).left.continuous) hmem
    rintro _ ⟨h', ⟨hh', hh'μ⟩, rfl⟩
    rw [Set.mem_preimage, (hval hg hh').1]
    exact subset_closure ⟨(g, h'), ⟨isBounded_mono ρ (Nat.le_add_left N M) hg,
      isBounded_mono ρ (le_of_eq (Nat.add_comm N M)) (isBounded_mul ρ hg hh'), hgθ, hh'μ⟩, rfl⟩
  have := graphPoint_mem_of_mem_closure hG P ρ hbθ
    (isClosed_closure.preimage (ψ (ρ.loopPoint M h)).left.continuous) horbit hg hgθ
  rwa [Set.mem_preimage, (hval hg hh).2] at this

include hG in
/-- **For each translation `t^l` in the closure of the orbit of `θ + μ` some `a` of the level of
`θ` has its twisted pairs with `l - a` in the closure of those of `θ` and `μ`.** -/
theorem exists_pairPoints_subset_closure {θ μ l : X →+ ℤ} (hθ : P.IsDominant θ)
    (hμ : P.IsDominant μ) (hbθ : ρ.IsBounded N (P.loopPoint θ))
    (hbμ : ρ.IsBounded M (P.loopPoint μ))
    (hl : P.grassmannianPoint l ∈ closure (P.arcOrbit (θ + μ))) :
    ∃ a, ρ.IsBounded (M + N) (P.loopPoint a) ∧
      closure (pairPoints ρ P (M + N) (M + N) a (l - a)) ⊆
        closure (pairPoints ρ P (M + N) (M + N) θ μ) := by
  obtain ⟨a, ha, hb⟩ := P.exists_grassmannianPoint_sub_mem_closure_arcOrbit hG hθ hμ hl
  obtain ⟨g, hg, he⟩ := ρ.exists_isBounded_of_mem_closure hG P
    (N := N) ⟨_, P.loopPoint θ, ⟨hbθ, 1, by simp⟩, rfl⟩ ha
  exact ⟨a, isBounded_mono ρ (Nat.le_add_left N M) (ρ.isBounded_of_class_eq hG P he hg),
    closure_minimal (pairPoints_subset_closure hG P ρ hθ hμ hbθ hbμ ha hb) isClosed_closure⟩

end SatakeTheory
