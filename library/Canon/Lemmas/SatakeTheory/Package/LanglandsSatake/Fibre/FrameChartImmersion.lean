import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Fibre.ChartRows
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Fibre.SourceCharts

/-!
# The charts of the graphs of the family

The jets times the chart at `t ^ l` times the line of roots map to the graphs over the line by
grafting.  With the point of the chart this is a closed immersion, and the lattices lie in the
included chart: so it is a closed immersion in the open of the graphs over the chart.

## Main definitions

* `LanglandsSatake.chartGraph`: the map.
* `LanglandsSatake.chartGraphMap`, `LanglandsSatake.chartPointMap`: as maps of varieties.
* `LanglandsSatake.chartSourceChart`: the chart, given the points of the support.

## Main results

* `LanglandsSatake.isImmersion_of_isClosedImmersion_lift`,
  `LanglandsSatake.isClosedImmersion_lift_graph`: immersions by graphs.
* `LanglandsSatake.chartGraph_familyLattice`: the square.
* `LanglandsSatake.isClosedImmersion_openLift_chartGraphMap`.
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry LanglandsStatement ClassicalLanglands DerivedGeometry
  HopfAlgebra ClassicalLanglands.ProperComparison

open scoped Polynomial

open Polynomial (X)

open LanglandsStatement.MatrixRealisation (cellColumns cellFrame cellOpen cellColumns_injective)

namespace SatakePackage.LanglandsSatake

open _root_.LanglandsSatake

open SatakePackage

/-- The line is smooth. -/
theorem smooth_line (k : Type u) [Field k] : Algebra.Smooth k k[X] := ⟨inferInstance, inferInstance⟩

/-- A space of coordinates is smooth. -/
theorem smooth_coordinates (k : Type u) [Field k] (σ : Type u) [Finite σ] :
    Algebra.Smooth k (MvPolynomial σ k) := ⟨inferInstance, inferInstance⟩

attribute [local instance] smooth_line smooth_coordinates

section Graph

variable {S : Scheme.{u}} {Z O V X' Y : Over S} (f : Z ⟶ O) (ψ : Z ⟶ V) (i : V ⟶ X')
  (e : X' ⟶ Y) (q : O ⟶ Y) (w : f ≫ q = ψ ≫ i ≫ e)

include w in
/-- **A map over an immersed target with a closed graph is an immersion**, with closed range over
that target. -/
theorem isImmersion_of_isClosedImmersion_lift [IsOpenImmersion i.left] [IsClosedImmersion e.left]
    [IsSeparated O.hom] [IsClosedImmersion (prod.lift f ψ).left] :
    IsImmersion f.left ∧
      closure (Set.range f.left) ∩ q.left ⁻¹' (e.left '' Set.range i.left) ⊆ Set.range f.left := by
  have hw : f.left ≫ q.left = ψ.left ≫ (i ≫ e).left := congrArg Over.Hom.left w
  have : IsImmersion (i ≫ e).left := by
    rw [Over.comp_left]
    infer_instance
  let P := pullback q.left (i ≫ e).left
  let p : P ⟶ O.left := pullback.fst _ _
  let P' : Over S := Over.mk (p ≫ O.hom)
  let m : P' ⟶ O ⨯ V := prod.lift (Over.homMk p rfl) (Over.homMk (pullback.snd _ _) (by
    change pullback.snd q.left (i ≫ e).left ≫ V.hom = p ≫ O.hom
    rw [← Over.w (i ≫ e), ← Category.assoc, ← pullback.condition, Category.assoc, Over.w]))
  let l : Z ⟶ P' := Over.homMk (pullback.lift f.left ψ.left hw) (by
    simp only [P', Over.mk_hom, p, pullback.lift_fst_assoc, Over.w])
  have hl : l ≫ m = prod.lift f ψ := by
    refine Limits.prod.hom_ext ?_ ?_
    · simp only [m, Category.assoc, prod.lift_fst]
      exact Over.OverMorphism.ext (pullback.lift_fst _ _ _)
    · simp only [m, Category.assoc, prod.lift_snd]
      exact Over.OverMorphism.ext (pullback.lift_snd _ _ _)
  have : IsSeparated (m.left ≫ (O ⨯ V).hom) := by
    rw [Over.w]
    exact inferInstanceAs (IsSeparated (p ≫ O.hom))
  have : IsSeparated m.left := IsSeparated.of_comp m.left (O ⨯ V).hom
  have : IsClosedImmersion (l.left ≫ m.left) := by
    rw [← Over.comp_left, hl]
    infer_instance
  have hlc : IsClosedImmersion l.left := IsClosedImmersion.of_comp l.left m.left
  have hf : l.left ≫ p = f.left := pullback.lift_fst _ _ _
  refine ⟨hf ▸ IsImmersion.comp l.left p, fun o ⟨ho, hoi⟩ => ?_⟩
  obtain ⟨_, ⟨v, rfl⟩, hv⟩ := hoi
  obtain ⟨z, hz, -⟩ := Scheme.Pullback.exists_preimage_pullback (f := q.left)
    (g := (i ≫ e).left) o v hv.symm
  have hr : Set.range f.left = p '' Set.range l.left := by
    rw [← hf, Scheme.Hom.comp_base, TopCat.coe_comp, Set.range_comp]
  rw [hr] at ho ⊢
  refine ⟨z, (have := hlc; l.left.isClosedEmbedding).isClosed_range.closure_subset ?_, hz⟩
  rw [p.isEmbedding.isInducing.closure_eq_preimage_closure_image]
  exact (congrArg (· ∈ closure (p '' Set.range l.left)) hz).mpr ho

/-- The graph of a map followed by a change of the second factor of a closed immersion is a
closed immersion. -/
theorem isClosedImmersion_lift_graph {S : Scheme.{u}} {Z J A P R : Over S} {f : Z ⟶ J} [IsIso f]
    {c : Z ⟶ A ⨯ P} {g : J ⟶ A ⨯ P} {j : J ⟶ A ⨯ R} {v : R ⟶ P} {p : J ⟶ R} (hc : c = f ≫ g)
    (hg : g = thenSecond j v) (hp : j ≫ prod.snd = p) (hj : IsClosedImmersion j.left)
    [IsSeparated ((A ⨯ P) ⨯ R).hom] :
    IsClosedImmersion (prod.lift c (f ≫ p)).left := by
  subst hc hg hp
  rw [thenSecond]
  let Δ : A ⨯ R ⟶ (A ⨯ P) ⨯ R := prod.lift (prod.map (𝟙 _) v) prod.snd
  let ret : (A ⨯ P) ⨯ R ⟶ A ⨯ R := prod.map prod.fst (𝟙 _)
  have h : Δ ≫ ret = 𝟙 _ := by
    refine Limits.prod.hom_ext ?_ ?_
    · simp [Δ, ret, prod.map_fst]
    · simp [Δ, ret]
  have : IsSeparated (ret.left ≫ (A ⨯ R).hom) := by
    rw [Over.w]
    infer_instance
  have : IsSeparated ret.left := IsSeparated.of_comp ret.left (A ⨯ R).hom
  have : IsClosedImmersion (Δ.left ≫ ret.left) := by
    rw [← Over.comp_left, h, Over.id_left]
    infer_instance
  have : IsClosedImmersion Δ.left := IsClosedImmersion.of_comp Δ.left ret.left
  have e : prod.lift (f ≫ j ≫ prod.map (𝟙 A) v) (f ≫ j ≫ prod.snd) = f ≫ j ≫ Δ := by
    refine Limits.prod.hom_ext ?_ ?_
    · simp [Δ, prod.lift_fst]
    · simp [Δ, prod.lift_snd]
  have : IsIso f.left := inferInstanceAs (IsIso ((Over.forget _).map f))
  rw [e, Over.comp_left, Over.comp_left]
  infer_instance

end Graph

/-- A composite of two maps as a definition: it is compared by its two parts, without unfolding
the composition of schemes. -/
def compThen {C : Type*} [Category C] {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z) : X ⟶ Z :=
  f ≫ g

/-- It is the composite. -/
theorem compThen_eq {C : Type*} [Category C] {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z) :
    compThen f g = f ≫ g :=
  rfl

/-- A composite followed by a map, by a square of its second part. -/
theorem compThen_comp {C : Type*} [Category C] {X Y Z Q T W : C} {f : X ⟶ Y} {g : Y ⟶ Z}
    {q : Z ⟶ W} {s : Y ⟶ Q} {b : Q ⟶ T} {i : T ⟶ W} (h : g ≫ q = s ≫ b ≫ i) :
    compThen f g ≫ q = compThen f (compThen s b) ≫ i := by
  rw [compThen, Category.assoc, h, compThen, compThen, Category.assoc, Category.assoc]

/-- The same with the square read along the composite. -/
theorem compThen_comp_assoc {C : Type*} [Category C] {X Y Z Q T W : C} {f : X ⟶ Y} {g : Y ⟶ Z}
    {q : Z ⟶ W} {s : Y ⟶ Q} {b : Q ⟶ T} {i : T ⟶ W} (h : g ≫ q = s ≫ b ≫ i) :
    compThen f g ≫ q = (f ≫ s) ≫ b ≫ i := by
  rw [compThen, Category.assoc, h, Category.assoc]

/-- Products of separated schemes are separated. -/
theorem isSeparated_prod_hom {S : Scheme.{u}} {X Y : Over S} (hX : IsSeparated X.hom)
    (hY : IsSeparated Y.hom) : IsSeparated (X ⨯ Y).hom := by
  rw [← Over.w (prod.snd : X ⨯ Y ⟶ Y), ← Over.prodLeftIsoPullback_hom_snd]
  infer_instance

/-- Spectra of algebras are separated. -/
theorem isSeparated_baseOver (k : Type u) [CommRing k] (R : Type u) [CommRing R] [Algebra k R] :
    IsSeparated (baseOver k R).hom :=
  inferInstanceAs (IsSeparated (Spec.map _))

/-- A map of varieties over a closed inclusion is a closed immersion in the open over an open of
the included variety when it is an immersion that is closed there; the underlying maps may be given
in other words. -/
theorem isClosedImmersion_openLift_familyOpen {k : Type u} [Field k] {Z O Y B V : SmoothVariety k}
    {g : Z ⟶ O} {q : O ⟶ Y} {e : B ⟶ Y} [he : IsClosedImmersion (toSchemeHom e)] {l : B ⟶ V}
    {U : V.obj.left.Opens} (h : Set.range (toSchemeHom g) ⊆ (familyOpen q e l U : Set O.obj.left))
    {b : Z ⟶ B} (w : g ≫ q = b ≫ e) {Z' O' Y' B' : Over (Spec (CommRingCat.of k))}
    {g' : Z' ⟶ O'} {q' : O' ⟶ Y'} {e' : B' ⟶ Y'} {S : Set B'.left} (hZ : Z.obj = Z')
    (hO : O.obj = O') (hY : Y.obj = Y') (hB : B.obj = B') (hg : HEq g.hom g') (hq : HEq q.hom q')
    (he' : HEq e.hom e') (hS : HEq (toSchemeHom l ⁻¹' (U : Set V.obj.left)) S)
    (hi : IsImmersion g'.left ∧
      closure (Set.range g'.left) ∩ q'.left ⁻¹' (e'.left '' S) ⊆ Set.range g'.left) :
    IsClosedImmersion (toSchemeHom (openLift g (familyOpen q e l U) h)) := by
  subst hZ hO hY hB
  cases hg
  cases hq
  cases he'
  cases hS
  have := hi.1
  refine isClosedImmersion_openLift _ _ _ fun o ⟨ho, hoU⟩ => hi.2 ⟨ho, ?_⟩
  have hcl : closure (Set.range (toSchemeHom g)) ⊆
      toSchemeHom q ⁻¹' Set.range (toSchemeHom e) := by
    refine closure_minimal ?_ ((toSchemeHom e).isClosedEmbedding.isClosed_range.preimage
      (toSchemeHom q).continuous)
    rintro _ ⟨z, rfl⟩
    exact ⟨toSchemeHom b z, congr(toSchemeHom $w z).symm⟩
  obtain ⟨y, hy⟩ := hcl ho
  exact ⟨y, (mem_familyOpen _ _ _).1 hoU y hy, hy⟩

section Coordinates

variable {C : Type*} [Category C] [HasBinaryProducts C] {V L W B : C}

/-- A product with a product in coordinates of the latter. -/
def productChart (J : C) (ι : W ⟶ V ⨯ L) [IsIso ι] : (J ⨯ V) ⨯ L ≅ J ⨯ W :=
  Limits.prod.associator J V L ≪≫ Limits.prod.mapIso (Iso.refl J) (asIso ι).symm

/-- Its second factor followed by a map that is a product in the coordinates. -/
theorem productChart_snd_comp {J : C} {ι : W ⟶ V ⨯ L} [IsIso ι] {b : W ⟶ B ⨯ L} {c : V ⟶ B}
    (hb : b = ι ≫ prod.map c (𝟙 L)) :
    (productChart J ι).hom ≫ prod.snd ≫ b = prod.map (prod.snd ≫ c) (𝟙 L) := by
  subst hb
  rw [productChart, Iso.trans_hom, Category.assoc, Limits.prod.mapIso_hom, prod.map_snd_assoc,
    Iso.symm_hom, asIso_inv, IsIso.inv_hom_id_assoc]
  refine Limits.prod.hom_ext ?_ ?_
  · simp [Limits.prod.associator_hom, prod.map_fst, prod.lift_fst, prod.lift_snd_assoc]
  · simp [Limits.prod.associator_hom, prod.map_snd, prod.lift_snd, prod.lift_snd_assoc]

/-- The first coordinate of its second factor. -/
theorem productChart_snd_fst {J : C} {ι : W ⟶ V ⨯ L} [IsIso ι] :
    (productChart J ι).hom ≫ prod.snd ≫ ι ≫ prod.fst = prod.fst ≫ prod.snd := by
  rw [productChart, Iso.trans_hom, Category.assoc, Limits.prod.mapIso_hom, prod.map_snd_assoc,
    Iso.symm_hom, asIso_inv, IsIso.inv_hom_id_assoc]
  simp [Limits.prod.associator_hom, prod.lift_fst, prod.lift_snd_assoc]

end Coordinates

namespace FrameRows

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] {ρ : MatrixRealisation k H}
  {N a : ℕ} {R : Type u} [CommRing R] [Algebra k R] (F : FrameRows ρ N a R)
  {Z : Over (Spec (CommRingCat.of k))} (c : Z ≅ affineJetScheme k H (2 * a) ⨯ baseOver k R)

/-- The family in coordinates of its source. -/
def chartMap :=
  compThen c.hom F.graphMap

/-- It is the composite. -/
theorem chartMap_eq : F.chartMap c = compThen c.hom F.graphMap :=
  rfl

/-- The lattices of the rows in coordinates of the source. -/
def latticeMap :=
  compThen c.hom (compThen prod.snd F.baseLattice)

/-- It is the composite. -/
theorem latticeMap_eq : F.latticeMap c = compThen c.hom (compThen prod.snd F.baseLattice) :=
  rfl

/-- The lattices of the family are the included lattices of the rows. -/
theorem chartMap_familyLattice [Nontrivial R] (hf : (rootPolynomial (X : k[X]) a).Monic)
    (hfa : (rootPolynomial (X : k[X]) a).natDegree = a) :
    F.chartMap c ≫ familyLattice ρ (N + a) (rootPolynomial (X : k[X]) a) hf hfa =
      F.latticeMap c ≫ familyInclusion ρ rfl (X ^ N) (rootPolynomial (X : k[X]) a)
        (Polynomial.monic_X_pow N) (Polynomial.natDegree_X_pow N) hf hfa := by
  rw [chartMap_eq, latticeMap_eq]
  exact compThen_comp (F.graphMap_familyLattice hf hfa)

/-- The root of the family. -/
theorem chartMap_snd : F.chartMap c ≫ prod.snd = F.latticeMap c ≫ prod.snd := by
  rw [chartMap_eq, latticeMap_eq]
  exact compThen_comp (F.graphMap_snd.trans (congrArg (prod.snd ≫ ·) F.baseLattice_snd.symm))

/-- With the parameter of the rows the family is a closed immersion. -/
theorem isClosedImmersion_lift_chartMap :
    IsClosedImmersion (prod.lift (F.chartMap c) (c.hom ≫ prod.snd)).left := by
  have : IsSeparated ((graphAmbient ρ a (N + a) ⨯ baseOver k k[X]) ⨯ baseOver k R).hom :=
    isSeparated_prod_hom (isSeparated_prod_hom (isSeparated_graphAmbient ρ a (N + a))
      (isSeparated_baseOver k k[X])) (isSeparated_baseOver k R)
  rw [chartMap_eq]
  exact isClosedImmersion_lift_graph (P := baseOver k k[X]) (v := baseMap k F.rootHom)
    (compThen_eq c.hom F.graphMap) rfl F.jetFamily_snd F.isClosedImmersion_jetFamily

/-- The family is an immersion, closed over the included rows. -/
theorem isImmersion_chartMap [Nontrivial R] (hf : (rootPolynomial (X : k[X]) a).Monic)
    (hfa : (rootPolynomial (X : k[X]) a).natDegree = a) (hb : IsOpenImmersion F.baseLattice.left) :
    IsImmersion (F.chartMap c).left ∧
      closure (Set.range (F.chartMap c).left) ∩
          (familyLattice ρ (N + a) (rootPolynomial (X : k[X]) a) hf hfa :
              graphAmbient ρ a (N + a) ⨯ baseOver k k[X] ⟶
                ρ.latticeAmbient (N + a) k ⨯ baseOver k k[X]).left ⁻¹'
            ((familyInclusion ρ rfl (X ^ N) (rootPolynomial (X : k[X]) a)
              (Polynomial.monic_X_pow N) (Polynomial.natDegree_X_pow N) hf hfa :
                ρ.latticeAmbient N k ⨯ baseOver k k[X] ⟶
                  ρ.latticeAmbient (N + a) k ⨯ baseOver k k[X]).left ''
                Set.range F.baseLattice.left) ⊆ Set.range (F.chartMap c).left := by
  have := isClosedImmersion_familyInclusion ρ rfl (X ^ N) (rootPolynomial (X : k[X]) a)
    (Polynomial.monic_X_pow N) (Polynomial.natDegree_X_pow N) hf hfa
  have : IsSeparated (graphAmbient ρ a (N + a) ⨯ baseOver k k[X]).hom :=
    isSeparated_prod_hom (isSeparated_graphAmbient ρ a (N + a)) (isSeparated_baseOver k k[X])
  have := F.isClosedImmersion_lift_chartMap c
  rw [chartMap_eq] at this ⊢
  exact isImmersion_of_isClosedImmersion_lift _ (c.hom ≫ prod.snd) F.baseLattice _ _
    (compThen_comp_assoc (F.graphMap_familyLattice hf hfa))

end FrameRows

variable {k H : Type u} [Field k] [IsAlgClosed k] [CommRing H] [HopfAlgebra k H]
  (ρ : MatrixRealisation k H) {N : ℕ} {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] {P : BorelTorus k H Λ} (F : ∀ j, FDComod.WeightFrame P.torus (ρ.coeff j))
  {l : Λ →+ ℤ} (hl : ρ.IsBounded N (P.loopPoint l)) (a : ℕ)

/-- The rows of the chart over the line, as a product. -/
def chartProduct :
    (affineJetScheme k H (2 * a) ⨯ baseOver k (ChartRing ρ (cellColumns F l N))) ⨯ baseOver k k[X] ≅
      affineJetScheme k H (2 * a) ⨯ baseOver k (ChartRing ρ (cellColumns F l N))[X] :=
  have := isIso_lineProduct k (ChartRing ρ (cellColumns F l N))
  productChart (affineJetScheme k H (2 * a)) (lineProduct k (ChartRing ρ (cellColumns F l N)))

/-- **Jets at points of the chart and of the line as graphs.** -/
def chartGraph :
    (affineJetScheme k H (2 * a) ⨯ baseOver k (ChartRing ρ (cellColumns F l N))) ⨯ baseOver k k[X] ⟶
      graphAmbient ρ a (N + a) ⨯ baseOver k k[X] :=
  (chartRows ρ F hl a).chartMap (chartProduct ρ F a)

/-- It is the family of the rows. -/
theorem chartGraph_eq_chartMap :
    chartGraph ρ F hl a = (chartRows ρ F hl a).chartMap (chartProduct ρ F a) :=
  rfl

/-- The chart of graphs as a composite. -/
theorem chartGraph_eq_comp :
    chartGraph ρ F hl a = (chartProduct ρ F a).hom ≫ (chartRows ρ F hl a).graphMap := by
  have h := compThen_eq (chartProduct (N := N) ρ F (l := l) a).hom (chartRows ρ F hl a).graphMap
  exact h

/-- The point of the chart with the root. -/
def chartPoint' :
    (affineJetScheme k H (2 * a) ⨯ baseOver k (ChartRing ρ (cellColumns F l N))) ⨯ baseOver k k[X] ⟶
      ρ.latticeAmbient N k ⨯ baseOver k k[X] :=
  prod.map (prod.snd ≫ chartHom ρ (cellColumns_injective F l N) (cellFrame F N)) (𝟙 _)

/-- The point of the chart in the coordinates of the rows. -/
theorem chartProduct_baseLattice :
    (chartProduct (N := N) ρ F (l := l) a).hom ≫ prod.snd ≫ (chartRows ρ F hl a).baseLattice =
      chartPoint' ρ F a :=
  have := isIso_lineProduct k (ChartRing ρ (cellColumns F l N))
  productChart_snd_comp (chartRows_baseLattice ρ F hl a)

/-- The lattices of the rows of the chart are its points. -/
theorem chartRows_latticeMap :
    (chartRows ρ F hl a).latticeMap (chartProduct ρ F a) = chartPoint' ρ F a :=
  chartProduct_baseLattice ρ F hl a

/-- **The lattices of the chart of graphs are the included points of the chart.** -/
theorem chartGraph_familyLattice (hf : (rootPolynomial (X : k[X]) a).Monic)
    (hfa : (rootPolynomial (X : k[X]) a).natDegree = a) :
    chartGraph ρ F hl a ≫ familyLattice ρ (N + a) (rootPolynomial (X : k[X]) a) hf hfa =
      chartPoint' ρ F a ≫ familyInclusion ρ rfl (X ^ N) (rootPolynomial (X : k[X]) a)
        (Polynomial.monic_X_pow N) (Polynomial.natDegree_X_pow N) hf hfa := by
  exact square_of_maps_heq ((chartRows ρ F hl a).chartMap_familyLattice (chartProduct ρ F a) hf hfa)
    rfl rfl rfl rfl HEq.rfl HEq.rfl (heq_of_eq (chartRows_latticeMap ρ F hl a)).symm HEq.rfl

/-- The root of the chart of graphs. -/
theorem chartGraph_snd : chartGraph ρ F hl a ≫ prod.snd = prod.snd := by
  rw [chartGraph_eq_chartMap, (chartRows ρ F hl a).chartMap_snd, chartRows_latticeMap, chartPoint',
    prod.map_snd, Category.comp_id]

variable [Algebra.Smooth k (JetAlgebra k H (2 * a))]

/-- The source of the chart without the root. -/
abbrev chartSourceVariety : SmoothVariety k :=
  prodVariety (parameterVariety k (JetAlgebra k H (2 * a)))
    (parameterVariety k (ChartRing ρ (cellColumns F l N)))

/-- The chart of graphs as a map of varieties. -/
def chartGraphMap : prodVariety (chartSourceVariety (N := N) ρ F (l := l) a)
    (parameterVariety k k[X]) ⟶
    prodVariety (graphVariety ρ a (N + a)) (parameterVariety k k[X]) :=
  ObjectProperty.homMk (chartGraph ρ F hl a)

/-- The point of the chart under a point of the source. -/
def chartPointMap : chartSourceVariety (N := N) ρ F (l := l) a ⟶ ambientVariety ρ N :=
  ObjectProperty.homMk (prod.snd ≫ chartHom ρ (cellColumns_injective F l N) (cellFrame F N))

variable (hf : (rootPolynomial (X : k[X]) a).Monic)
  (hfa : (rootPolynomial (X : k[X]) a).natDegree = a)

/-- The projection of graphs of the family, as a map of varieties. -/
def rootLatticeMap : prodVariety (graphVariety ρ a (N + a)) (parameterVariety k k[X]) ⟶
    prodVariety (ambientVariety ρ (N + a)) (parameterVariety k k[X]) :=
  ObjectProperty.homMk (familyLattice ρ (N + a) (rootPolynomial (X : k[X]) a) hf hfa)

/-- The inclusion of windows of the family. -/
abbrev rootInclusionMap : prodVariety (ambientVariety ρ N) (parameterVariety k k[X]) ⟶
    prodVariety (ambientVariety ρ (N + a)) (parameterVariety k k[X]) :=
  familyInclusionMap ρ hf hfa rfl (X ^ N) (Polynomial.monic_X_pow N) (Polynomial.natDegree_X_pow N)

/-- The square of the chart of graphs. -/
theorem chartGraphMap_comp :
    chartGraphMap ρ F hl a ≫ rootLatticeMap ρ a hf hfa =
      prodVarietyMap (chartPointMap ρ F a) _ ≫ rootInclusionMap ρ a hf hfa :=
  square_of_hom_heq (chartGraph_familyLattice ρ F hl a hf hfa) rfl rfl rfl rfl HEq.rfl HEq.rfl
    HEq.rfl HEq.rfl

/-- The open of the graphs over the chart. -/
abbrev chartGraphOpen :
    (prodVariety (graphVariety ρ a (N + a)) (parameterVariety k k[X])).obj.left.Opens :=
  familyOpen (rootLatticeMap ρ a hf hfa) (rootInclusionMap ρ a hf hfa)
    (prodVarietyFst (ambientVariety ρ N) (parameterVariety k k[X])) (cellOpen F l N)

/-- The point of the chart lies in the chart. -/
theorem chartPointMap_mem
    (z : (prodVariety (chartSourceVariety (N := N) ρ F (l := l) a)
        (parameterVariety k k[X])).obj.left) :
    toSchemeHom (prodVarietyFst (ambientVariety ρ N) _)
      (toSchemeHom (prodVarietyMap (chartPointMap ρ F a) (parameterVariety k k[X])) z) ∈
        cellOpen F l N :=
  ⟨((prod.fst : _ ⟶ (chartSourceVariety (N := N) ρ F (l := l) a).obj) ≫ prod.snd).left z,
    (congr($(congrArg Over.Hom.left (prod.map_fst (chartPointMap (N := N) ρ F (l := l) a).hom
      (𝟙 (parameterVariety k k[X]).obj))) z)).symm⟩

/-- The chart of graphs lies in that open. -/
theorem range_chartGraphMap_subset :
    Set.range (toSchemeHom (chartGraphMap ρ F hl a)) ⊆
      (chartGraphOpen (N := N) ρ F (l := l) a hf hfa :
        Set (prodVariety (graphVariety ρ a (N + a)) (parameterVariety k k[X])).obj.left) := by
  rintro _ ⟨z, rfl⟩
  refine (mem_familyOpen _ _ _).2 fun b hb => ?_
  have h : toSchemeHom (rootInclusionMap ρ a hf hfa) b = toSchemeHom (rootInclusionMap ρ a hf hfa)
      (toSchemeHom (prodVarietyMap (chartPointMap ρ F a) (parameterVariety k k[X])) z) :=
    hb.trans congr(toSchemeHom $(chartGraphMap_comp ρ F hl a hf hfa) z)
  rw [(toSchemeHom (rootInclusionMap ρ a hf hfa)).injective h]
  exact chartPointMap_mem ρ F a z

/-- **The chart of graphs is a closed immersion in that open.** -/
theorem isClosedImmersion_openLift_chartGraphMap :
    IsClosedImmersion (toSchemeHom (openLift (chartGraphMap ρ F hl a)
      (chartGraphOpen (N := N) ρ F (l := l) a hf hfa)
      (range_chartGraphMap_subset ρ F hl a hf hfa))) := by
  have h := (chartRows ρ F hl a).isImmersion_chartMap (chartProduct ρ F a) hf hfa
    (isOpenImmersion_chartRows_baseLattice ρ F hl a)
  rw [← chartGraph_eq_chartMap, range_chartRows_baseLattice] at h
  exact isClosedImmersion_openLift_familyOpen _ (chartGraphMap_comp ρ F hl a hf hfa) rfl rfl rfl rfl
    HEq.rfl HEq.rfl HEq.rfl HEq.rfl h

variable (D : (prodVariety (graphVariety ρ a (N + a)) (parameterVariety k k[X])).obj.left.Opens)
  (off : (ambientVariety ρ N).obj.left.Opens)

/-- **The chart of the graphs of the family**, given the points of the support. -/
def chartSourceChart
    (hoff : ∀ x : point (k := k) ⟶
        prodVariety (chartSourceVariety (N := N) ρ F (l := l) a) (parameterVariety k k[X]),
      pointImage (x ≫ chartGraphMap ρ F hl a) ∈ D →
        pointImage (x ≫ prodVarietyFst _ _ ≫ chartPointMap ρ F a) ∈ off)
    (hcover : ∀ o, o ∈ chartGraphOpen (N := N) ρ F (l := l) a hf hfa →
      o ∈ D ∨ o ∈ Set.range (toSchemeHom (chartGraphMap ρ F hl a))) :
    SourceChart (rootLatticeMap ρ a hf hfa) (rootInclusionMap ρ a hf hfa) D off
      (cellOpen F l N) where
  source := chartSourceVariety (N := N) ρ F (l := l) a
  γ := openLift (chartGraphMap ρ F hl a) _ (range_chartGraphMap_subset ρ F hl a hf hfa)
  isClosedImmersion_γ := isClosedImmersion_openLift_chartGraphMap ρ F hl a hf hfa
  point₀ := chartPointMap ρ F a
  γ_comp := by rw [openLift_comp_assoc]; exact chartGraphMap_comp ρ F hl a hf hfa
  mem_off x hx := hoff x (by rwa [openLift_comp] at hx)
  cover o ho := by rw [openLift_comp]; exact hcover o ho

end SatakePackage.LanglandsSatake

end
