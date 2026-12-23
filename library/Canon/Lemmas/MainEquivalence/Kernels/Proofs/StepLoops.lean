import Canon.Lemmas.SatakeTheory.CoarseFunctor.Coconnective.Slice.DiscSections
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.ClassLoops
import Canon.Lemmas.SatakeTheory.Existence.PointCharts.Proofs.PointCoordinate

/-!
# Chains with a frame off the point

The bundles of a chain of modifications at a rational point agree off it.  A frame of theirs there
gives every bundle with a frame on the disc a loop, and so a class in the affine Grassmannian.

## Main definitions

* `SatakeTheory.MainEquivalence.OuterChain`: a chain with a frame off the point.
* `SatakeTheory.MainEquivalence.OuterChain.chart`: its chart, with a uniformiser as coordinate.
* `SatakeTheory.MainEquivalence.OuterChain.loopClass`: the class of the bundle at a node.

## Main results

* `SatakeTheory.MainEquivalence.OuterChain.map_loopClass`: the classes are natural.
* `SatakeTheory.MainEquivalence.OuterChain.loopClass_ofPoint`: the class of a point of the
  Grassmannian.
-/

noncomputable section

universe u v w

open CategoryTheory AlgebraicGeometry ClassicalLanglands LanglandsStatement LanglandsSpectral
  LanglandsTheory.ChainMoves LanglandsTheory.LoopFamilies
open LanglandsStatement.PuncturedDiscData (functionsFunctor)
open LanglandsStatement.FactorisationOperation (colour)
open LanglandsTheory.Hecke (topNode le_topNode)
open LanglandsTheory (aroundAll)
open SatakeTheory.CoarseFunctor (constPoint)
open SatakeTheory.OneLabel SatakeTheory.PointFibre
open scoped PowerSeries LaurentSeries

namespace SatakeTheory.MainEquivalence

section Coordinate

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {x : testScheme (CommAlgCat.of k k) ⟶ X} {D E : PuncturedDiscData X}

/-- The only point of a disc at a rational point. -/
@[reducible] def uniqueConstPoint (hD : D.points.Nonempty)
    (h : ∀ q ∈ D.points, q = constPoint x D.algebra) : Unique {q // q ∈ D.points} where
  default := ⟨constantPoint (ratPoint x) D.algebra, by
    obtain ⟨q, hq⟩ := hD
    have e := (h q hq).trans (testHom_ofId_comp _ x)
    exact e ▸ hq⟩
  uniq q := Subtype.ext ((h q q.2).trans (testHom_ofId_comp _ x))

variable [IsAlgClosed k] {t : X.left.presheaf.stalk (ratPointImage (ratPoint x))}
  (ht : IsUniformizerAt (ratPoint x) t) (hD : D.points.Nonempty) (hp : D.punctured = ∅)
  (h : ∀ q ∈ D.points, q = constPoint x D.algebra)

/-- **The uniformiser** on a disc at its point. -/
def constCoordinate : (functionsFunctor.obj D : Type u) :=
  letI := uniqueConstPoint hD h
  (functionsEquiv (D := D) ht rfl hp).symm PowerSeries.X

theorem span_constCoordinate :
    graphsFunctionsIdeal D = Ideal.span {constCoordinate ht hD hp h} :=
  letI := uniqueConstPoint hD h
  graphsFunctionsIdeal_eq_span_symm (D := D) ht rfl hp

/-- Maps of discs keep it. -/
theorem map_constCoordinate (hE : E.points.Nonempty) (hp' : E.punctured = ∅)
    (h' : ∀ q ∈ E.points, q = constPoint x E.algebra) (f : D ⟶ E) :
    (functionsFunctor.map f).hom (constCoordinate ht hD hp h) = constCoordinate ht hE hp' h' := by
  let := uniqueConstPoint hD h
  let := uniqueConstPoint hE h'
  have e := DFunLike.congr_fun (functionsEquiv_comp (D := D) (E := E) ht rfl hp rfl hp' f)
    (constCoordinate ht hD hp h)
  refine (AlgEquiv.eq_symm_apply _).2 (e.trans ?_)
  exact (congrArg _ (AlgEquiv.apply_symm_apply _ _)).trans (PowerSeries.map_X _)

end Coordinate

/-- Loops that differ by an arc after a map of algebras have one class. -/
theorem map_loopTorsorClass_of_mem {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H]
    [Algebra.FinitePresentation k H] {R S : CommAlgCat.{u} k} {φ : R ⟶ S} {g : LoopGroup k H R}
    {g' : LoopGroup k H S} (h : g'⁻¹ * 1 * (DiscChange.ofUnit φ 1).loops H g ∈
      (ArcGroup.toLoopGroup k H S).range) :
    (torsorGrassmannian (hopfGroup k H)).map φ (loopTorsorClass k H R g) =
      loopTorsorClass k H S g' := by
  obtain ⟨a, ha⟩ := h
  refine (OneLabel.map_loopTorsorClass _ _).trans (Eq.symm (loopTorsorClass_eq_iff.2 ⟨a, ?_⟩))
  rw [ha, mul_one, mul_inv_cancel_left, DiscChange.loops_ofUnit_one]

/-- **The loop of a frame** from series in the coordinate. -/
theorem loop_eq_pointMap {k : Type u} [Field k] [IsAlgClosed k] {X : Over (Spec (CommRingCat.of k))}
    [IsSmoothProjectiveCurve X.hom] {H : Type u} [CommRing H] [HopfAlgebra k H] {I : Type v}
    (Q : ChartedChain.{u, v, w} X H I) (i : I)
    {b : Disc Q.chain (topNode Q.isHecke) ⟶ hopfGroup k H}
    (hb : IsMove (le_refl (topNode Q.isHecke)) (le_topNode Q.isHecke (Q.cut i) ∅) Q.outer_proj
      (Q.frame_proj i) b)
    {φ : (functionsFunctor.obj (wholeDisc Q.chain) : Type u) →ₐ[k] (Q.chain.algebra : Type u)⟦X⟧}
    (hφ : φ Q.coordinate = PowerSeries.X)
    (hc : ∀ c, φ ((wholeDisc Q.chain).baseHom c) = PowerSeries.C c)
    {ψ : (functionsFunctor.obj ((topNode Q.isHecke).disc Q.chain.points) : Type u) →ₐ[k]
      (Q.chain.algebra : Type u)⸨X⸩}
    (hψ : ∀ r, ψ ((functionsFunctor.map (wholePuncture Q.chain)).hom r) =
      LaurentSeries.ofPowerSeriesAlgHom k _ (φ r)) :
    Q.loop i = LanglandsTheory.ChainMoves.pointMap ψ b := by
  have e : Q.laurent.toAlgHom = ψ := ChartedChain.laurent_ext fun r => by
    rw [hψ, ChartedChain.series_eq hφ hc]
    exact Q.laurent_puncture r
  rw [← e]
  exact congrArg (LanglandsTheory.ChainMoves.pointMap Q.laurent.toAlgHom)
    ((Q.exists_loop i).choose_spec.unique hb)

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  (H : Type u) [CommRing H] [HopfAlgebra k H] (x : testScheme (CommAlgCat.of k k) ⟶ X)

/-- A chain of modifications at a rational point with a frame of its bundles off the point. -/
structure OuterChain where
  /-- The chain. -/
  chain : ChainPoint.{u, u + 1} X (hopfGroup k H)
  isHecke : (colour chain.operation).isHecke = true
  points_eq (i) : chain.points i = constPoint x chain.algebra
  /-- The frame. -/
  outer : Disc chain (topNode isHecke) ⟶ (chain.torsor (topNode isHecke)).tot
  outer_proj : outer ≫ (chain.torsor (topNode isHecke)).proj = 𝟙 _

namespace OuterChain

variable {H x} (P : OuterChain H x) {Q : OuterChain H x}

theorem eq_constPoint {q : testScheme P.chain.algebra ⟶ X} (hq : q ∈ (wholeDisc P.chain).points) :
    q = constPoint x P.chain.algebra := by
  obtain ⟨i, -, rfl⟩ := (ChainNode.mem_pointsAt _).1 hq
  exact P.points_eq i

theorem nonempty_points : (wholeDisc P.chain).points.Nonempty :=
  ⟨P.chain.points 0, (ChainNode.mem_pointsAt _).2 ⟨0, trivial, rfl⟩⟩

theorem card_points : (wholeDisc P.chain).points.card = 1 := by
  refine Finset.card_eq_one.2 ⟨_, (Finset.Nonempty.subset_singleton_iff P.nonempty_points).1
    fun q hq => Finset.mem_singleton.2 (P.eq_constPoint hq)⟩

variable (Q) in
/-- A map of chains keeps the frames off the point. -/
structure IsOuterHom (f : P.chain ⟶ Q.chain) : Prop where
  top_le : topNode P.isHecke ≤ (topNode Q.isHecke).lift (ChainPoint.Hom.operation f)
  outer_eq : Q.outer = imageSection f top_le P.outer P.outer_proj

variable {P} in
theorem IsOuterHom.comp {R : OuterChain H x} {f : P.chain ⟶ Q.chain} {g : Q.chain ⟶ R.chain}
    (hf : IsOuterHom P Q f) (hg : IsOuterHom Q R g) : IsOuterHom P R (f ≫ g) := by
  have h := hf.top_le.trans ((ChainNode.lift_monotone _ hg.top_le).trans
    (ChainNode.lift_comp_le _ _ _).2)
  have key {o} (ho) (e : Q.outer = o) : R.outer = imageSection g hg.top_le o ho := by
    subst e
    exact hg.outer_eq
  exact ⟨h, (key (imageSection_proj f) hf.outer_eq).trans (imageSection_comp f g hg.top_le h)⟩

section Point

variable [Algebra.FiniteType k H] (A : RootedGrassmannianPoint k H X 0)
  (hA : ∀ i, A.point.chain.points i = constPoint x A.point.chain.algebra)

/-- A point of the Grassmannian at a rational point has a trivialised first bundle. -/
def ofPoint : OuterChain H x where
  chain := A.point.chain
  isHecke := A.isHecke
  points_eq := hA
  outer := sectionAt (le_topNode A.isHecke (ChainPoint.startNode A.isHecke) ∅) A.frame A.frame_proj
  outer_proj := sectionAt_proj _ _ _

variable {A} {hA} in
/-- Maps of points keep the frames. -/
theorem isOuterHom_ofPoint {B : RootedGrassmannianPoint k H X 0}
    {hB : ∀ i, B.point.chain.points i = constPoint x B.point.chain.algebra} (φ : A ⟶ B) :
    IsOuterHom (ofPoint A hA) (ofPoint B hB) φ.hom.chain := by
  have h₀ : firstNode A ≤ (firstNode B).lift φ.hom.chain.operation :=
    le_lift_of_eqToHom (fun _ h => aroundAll (ChainPoint.startNode h) ∅) _ _ φ.operation_eq
      A.isHecke B.isHecke
  have h := le_lift_of_eqToHom (fun _ h => topNode h) _ _ φ.operation_eq A.isHecke B.isHecke
  have key {F} (hF) (e : B.frame = F) : (ofPoint B hB).outer =
      sectionAt (le_topNode B.isHecke (ChainPoint.startNode B.isHecke) ∅) F hF := by
    subst e
    rfl
  exact ⟨h, (key _ (frame_eq_imageSection φ h₀)).trans
    (sectionAt_imageSection φ.hom.chain (h := h₀) (s := A.frame) (hs := A.frame_proj) h
      (le_topNode A.isHecke (ChainPoint.startNode A.isHecke) ∅)
      (le_topNode B.isHecke (ChainPoint.startNode B.isHecke) ∅))⟩

end Point

variable [IsAlgClosed k] {t : X.left.presheaf.stalk (ratPointImage (ratPoint x))}
  (ht : IsUniformizerAt (ratPoint x) t) {I : Type v}
  (n : I → ChainNode P.chain.operation)
  (hn : ∀ i, HasFrame P.chain (aroundAll (n i) ∅))

/-- The chart of the chain with the uniformiser as coordinate. -/
def chart : ChartedChain.{u, v, u + 1} X H I where
  chain := P.chain
  isHecke := P.isHecke
  card_points := P.card_points
  cut := n
  coordinate := constCoordinate ht P.nonempty_points (wholeDisc_punctured _)
    fun _ => P.eq_constPoint
  span_coordinate := span_constCoordinate ht P.nonempty_points (wholeDisc_punctured _)
    fun _ => P.eq_constPoint
  frame i := (hn i).choose
  frame_proj i := (hn i).choose_spec
  outer := P.outer
  outer_proj := P.outer_proj

variable {P} {n : I → ChainNode P.chain.operation}
  {hn : ∀ i, HasFrame P.chain (aroundAll (n i) ∅)} {m : I → ChainNode Q.chain.operation}
  {hm : ∀ i, HasFrame Q.chain (aroundAll (m i) ∅)} {f : P.chain ⟶ Q.chain}
  (hf : IsOuterHom P Q f)
  (h : ∀ i, aroundAll (n i) ∅ ≤ (aroundAll (m i) ∅).lift (ChainPoint.Hom.operation f))

/-- The map of charts. -/
def chartHom : P.chart ht n hn ⟶ Q.chart ht m hm :=
  ⟨f, h, hf.top_le⟩

/-- It does not change the coordinate. -/
theorem change_chartHom : ChartedChain.change (chartHom ht (hn := hn) (hm := hm) hf h) =
    DiscChange.ofUnit (ChainPoint.Hom.map f) 1 :=
  ChartedChain.change_eq_ofUnit _ (map_constCoordinate ht P.nonempty_points (wholeDisc_punctured _)
    (fun _ => P.eq_constPoint) Q.nonempty_points (wholeDisc_punctured _)
      (fun _ => Q.eq_constPoint) _)

/-- It does not change the frame off the point. -/
theorem shift_chartHom : ChartedChain.shift (chartHom ht (hn := hn) (hm := hm) hf h) = 1 :=
  ChartedChain.shift_eq_one _ hf.outer_eq

variable (P) in
/-- The functions on the disc as series in the uniformiser. -/
def onSeries : (functionsFunctor.obj (wholeDisc P.chain) : Type u) →ₐ[k]
    (P.chain.algebra : Type u)⟦X⟧ :=
  letI := uniqueConstPoint P.nonempty_points fun _ => P.eq_constPoint
  (functionsEquiv (D := wholeDisc P.chain) ht rfl (wholeDisc_punctured _)).toAlgHom

variable (P) in
/-- The functions on the disc off the point as series in the uniformiser. -/
def offSeries : (functionsFunctor.obj ((topNode P.isHecke).disc P.chain.points) : Type u) →ₐ[k]
    (P.chain.algebra : Type u)⸨X⸩ :=
  letI := uniqueConstPoint P.nonempty_points fun _ => P.eq_constPoint
  (puncturedFunctionsEquiv (D := wholeDisc P.chain) ht rfl (wholeDisc_punctured _)).toAlgHom

variable (P) in
theorem onSeries_constCoordinate : P.onSeries ht (constCoordinate ht P.nonempty_points
    (wholeDisc_punctured _) fun _ => P.eq_constPoint) = PowerSeries.X :=
  letI := uniqueConstPoint P.nonempty_points fun _ => P.eq_constPoint
  AlgEquiv.apply_symm_apply _ _

variable (P) in
theorem onSeries_baseHom (c : P.chain.algebra) :
    P.onSeries ht ((wholeDisc P.chain).baseHom c) = PowerSeries.C c :=
  letI := uniqueConstPoint P.nonempty_points fun _ => P.eq_constPoint
  functionsEquiv_baseHom (D := wholeDisc P.chain) ht rfl (wholeDisc_punctured _) c

variable (P) in
theorem offSeries_puncture (r : (functionsFunctor.obj (wholeDisc P.chain) : Type u)) :
    P.offSeries ht ((functionsFunctor.map (wholePuncture P.chain)).hom r) =
      LaurentSeries.ofPowerSeriesAlgHom k _ (P.onSeries ht r) :=
  letI := uniqueConstPoint P.nonempty_points fun _ => P.eq_constPoint
  DFunLike.congr_fun (puncturedFunctionsEquiv_comp_puncture (D := wholeDisc P.chain) ht rfl
    (wholeDisc_punctured _)) r

variable [Algebra.FinitePresentation k H]

variable (P) in
/-- **The class of the bundle at a node**, with its frame off the point. -/
def loopClass (n : ChainNode P.chain.operation) (hn : HasFrame P.chain (aroundAll n ∅)) :
    (torsorGrassmannian (hopfGroup k H)).obj P.chain.algebra :=
  loopTorsorClass k H P.chain.algebra (LanglandsTheory.ChainMoves.pointMap (P.offSeries ht)
    (existsUnique_isMove (le_refl (topNode P.isHecke)) (le_topNode P.isHecke n ∅) P.outer_proj
      hn.choose_spec).exists.choose)

theorem loopTorsorClass_chart (i : I) :
    loopTorsorClass k H P.chain.algebra ((P.chart ht n hn).loop i) =
      P.loopClass ht (n i) (hn i) :=
  congrArg (loopTorsorClass k H P.chain.algebra) (loop_eq_pointMap (P.chart ht n hn) i
    (existsUnique_isMove (le_refl (topNode P.isHecke)) (le_topNode P.isHecke (n i) ∅) P.outer_proj
      (hn i).choose_spec).exists.choose_spec (P.onSeries_constCoordinate ht)
        (P.onSeries_baseHom ht) (P.offSeries_puncture ht))

include hf in
/-- **The classes are natural.** -/
theorem map_loopClass {n : ChainNode P.chain.operation} {hn : HasFrame P.chain (aroundAll n ∅)}
    {m : ChainNode Q.chain.operation} {hm : HasFrame Q.chain (aroundAll m ∅)}
    (h : aroundAll n ∅ ≤ (aroundAll m ∅).lift (ChainPoint.Hom.operation f)) :
    (torsorGrassmannian (hopfGroup k H)).map (ChainPoint.Hom.map f) (P.loopClass ht n hn) =
      Q.loopClass ht m hm := by
  have key := ChartedChain.shift_mul_loops_mem_range
    (chartHom ht (hn := fun _ => hn) (hm := fun _ => hm) hf fun _ : Unit => h) ()
  rw [change_chartHom, shift_chartHom] at key
  exact (congrArg _ (loopTorsorClass_chart ht (n := fun _ : Unit => n) ()).symm).trans
    ((map_loopTorsorClass_of_mem key).trans (loopTorsorClass_chart ht (n := fun _ : Unit => m) ()))

section Point

variable [Algebra.FiniteType k H] {A : RootedGrassmannianPoint k H X 0}
  (hA : ∀ i, A.point.chain.points i = constPoint x A.point.chain.algebra)

/-- **The class of its second bundle** is that of the point. -/
theorem loopClass_ofPoint
    (hn : HasFrame A.point.chain (aroundAll (ChainPoint.endNode A.isHecke) ∅)) :
    (ofPoint A hA).loopClass ht (ChainPoint.endNode A.isHecke) hn = pointClass A ht hA := by
  let P := ofPoint A hA
  let Q := framedChart (span_pointCoordinate ht hA) hn.choose_spec
  have hb := (existsUnique_isMove (le_refl (topNode P.isHecke)) (le_topNode P.isHecke
    (ChainPoint.endNode A.isHecke) ∅) P.outer_proj hn.choose_spec).exists.choose_spec
  have h := loop_eq_pointMap Q 1 hb (φ := P.onSeries ht) (P.onSeries_constCoordinate ht)
    (P.onSeries_baseHom ht) (ψ := P.offSeries ht) (P.offSeries_puncture ht)
  exact (congrArg (loopTorsorClass k H A.point.chain.algebra) h).symm.trans
    (loopTorsorClass_framedChart ht hA hn.choose_spec)

end Point

end OuterChain

end SatakeTheory.MainEquivalence
