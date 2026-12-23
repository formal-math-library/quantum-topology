import Canon.Lemmas.LanglandsTheory.ChainMoves.Loops
import Canon.Lemmas.LanglandsTheory.LoopFamilies.SectionImages
import Canon.Lemmas.LanglandsTheory.LoopPosition.DiscSeries
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.LoopChain

/-!
# Chains of modifications at one point with a coordinate and frames

A chain of modifications at one moving point, with a function that generates the ideal of the point
on its disc and with frames of bundles of the chain, is a family of loops, functorially.

## Main definitions

* `SatakeTheory.OneLabel.ChartedChain`: the category of chains with coordinate and frames.
* `SatakeTheory.OneLabel.ChartedChain.toLoops`: the functor to loops.
-/

noncomputable section

universe u v w

open CategoryTheory AlgebraicGeometry ClassicalLanglands LanglandsStatement LanglandsSpectral
  LanglandsTheory LanglandsTheory.ChainMoves LanglandsTheory.LoopFamilies
open LanglandsStatement.PuncturedDiscData (functionsFunctor)
open LanglandsTheory.Hecke (topNode le_topNode)
open scoped MonObj PowerSeries LaurentSeries

namespace SatakeTheory.OneLabel

section Disc

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  {G : Over (Spec (CommRingCat.of k))} [GrpObj G]

/-- The disc around all points of a chain. -/
@[reducible] def wholeDisc (C : ChainPoint.{u, w} X G) : PuncturedDiscData X :=
  ⟨C.algebra, ChainNode.pointsAt C.points Set.univ, ChainNode.pointsAt C.points ∅,
    fun _ hq => ((ChainNode.mem_pointsAt _).1 hq).elim fun _ h => h.1.elim⟩

theorem wholeDisc_punctured (C : ChainPoint.{u, w} X G) : (wholeDisc C).punctured = ∅ :=
  Finset.eq_empty_of_forall_notMem fun _ hq =>
    ((ChainNode.mem_pointsAt _).1 hq).elim fun _ h => h.1

/-- The punctured disc in the disc. -/
def wholePuncture (C : ChainPoint.{u, w} X G) : wholeDisc C ⟶ punctureAll (wholeDisc C) where
  map := 𝟙 _
  exists_eq q hq := ⟨q, hq, by rw [PuncturedDiscData.testHom_id, Category.id_comp]⟩
  mem_punctured p hp := Or.inl (by
    rw [PuncturedDiscData.testHom_id, Category.id_comp]
    exact (wholeDisc C).punctured_subset hp)

/-- The map of the discs of a morphism of chains. -/
def wholeDiscHom {C D : ChainPoint.{u, w} X G} (f : C ⟶ D) : wholeDisc C ⟶ wholeDisc D where
  map := ChainPoint.Hom.map f
  exists_eq q hq := by
    obtain ⟨i, -, rfl⟩ := (ChainNode.mem_pointsAt _).1 hq
    exact ⟨_, (ChainNode.mem_pointsAt _).2 ⟨_, trivial, rfl⟩, (ChainPoint.Hom.points_eq f i).symm⟩
  mem_punctured p hp := by rw [wholeDisc_punctured] at hp; cases hp

omit [IsProper X.hom] in
/-- Functions on discs pull back along both sides of a square. -/
theorem functions_square [IsProper X.hom] {D D₁ D₂ D₃ : PuncturedDiscData X} (a : D ⟶ D₁)
    (b : D₁ ⟶ D₃) (c : D ⟶ D₂) (d : D₂ ⟶ D₃) (e : a.map ≫ b.map = c.map ≫ d.map)
    (r : (functionsFunctor.obj D : Type u)) :
    (functionsFunctor.map b).hom ((functionsFunctor.map a).hom r) =
      (functionsFunctor.map d).hom ((functionsFunctor.map c).hom r) := by
  have h : a ≫ b = c ≫ d := PuncturedDiscData.Hom.ext e
  have h' := congrArg (fun m => (functionsFunctor.map m).hom r) h
  rwa [functionsFunctor.map_comp, functionsFunctor.map_comp] at h'

end Disc

variable {k : Type u} [Field k] [IsAlgClosed k] (X : Over (Spec (CommRingCat.of k)))
  [IsSmoothProjectiveCurve X.hom] (H : Type u) [CommRing H] [HopfAlgebra k H]

/-- A chain of modifications at one point with a coordinate, frames of some of its bundles and a
frame off the point. -/
structure ChartedChain (I : Type v) where
  /-- The chain. -/
  chain : ChainPoint.{u, w} X (hopfGroup k H)
  isHecke : (FactorisationOperation.colour chain.operation).isHecke = true
  card_points : (wholeDisc chain).points.card = 1
  /-- The places of the bundles. -/
  cut : I → ChainNode chain.operation
  /-- The coordinate. -/
  coordinate : (functionsFunctor.obj (wholeDisc chain) : Type u)
  span_coordinate : graphsFunctionsIdeal (wholeDisc chain) = Ideal.span {coordinate}
  /-- The frames of the bundles. -/
  frame (i : I) : Disc chain (aroundAll (cut i) ∅) ⟶ (chain.torsor (aroundAll (cut i) ∅)).tot
  frame_proj (i : I) : frame i ≫ (chain.torsor (aroundAll (cut i) ∅)).proj = 𝟙 _
  /-- The frame off the point. -/
  outer : Disc chain (topNode isHecke) ⟶ (chain.torsor (topNode isHecke)).tot
  outer_proj : outer ≫ (chain.torsor (topNode isHecke)).proj = 𝟙 _

namespace ChartedChain

variable {X H} {I : Type v}

/-- A morphism of chains that takes the places of the bundles to each other. -/
@[ext]
structure Hom (P Q : ChartedChain.{u, v, w} X H I) where
  /-- The morphism of chains. -/
  chain : P.chain ⟶ Q.chain
  cut_le (i : I) : aroundAll (P.cut i) ∅ ≤ (aroundAll (Q.cut i) ∅).lift chain.operation
  top_le : topNode P.isHecke ≤ (topNode Q.isHecke).lift chain.operation

instance : Category (ChartedChain.{u, v, w} X H I) where
  Hom := Hom
  id P := ⟨𝟙 P.chain, fun _ => (ChainNode.lift_id _).ge, (ChainNode.lift_id _).ge⟩
  comp f g := ⟨f.chain ≫ g.chain, fun i => (f.cut_le i).trans
    ((ChainNode.lift_monotone _ (g.cut_le i)).trans (ChainNode.lift_comp_le _ _ _).2),
    f.top_le.trans
      ((ChainNode.lift_monotone _ g.top_le).trans (ChainNode.lift_comp_le _ _ _).2)⟩
  id_comp _ := Hom.ext (Category.id_comp _)
  comp_id _ := Hom.ext (Category.comp_id _)
  assoc _ _ _ := Hom.ext (Category.assoc _ _ _)

section Object

variable (P : ChartedChain.{u, v, w} X H I)

/-- The functions on the disc and on the punctured disc are series in the coordinate. -/
theorem exists_series :
    ∃ (φ : (functionsFunctor.obj (wholeDisc P.chain) : Type u) ≃ₐ[k]
        (P.chain.algebra : Type u)⟦X⟧)
      (ψ : (functionsFunctor.obj (punctureAll (wholeDisc P.chain)) : Type u) ≃ₐ[k]
        (P.chain.algebra : Type u)⸨X⸩),
      φ P.coordinate = PowerSeries.X ∧
        (∀ c, φ ((wholeDisc P.chain).baseHom c) = PowerSeries.C c) ∧
        ∀ r, ψ ((functionsFunctor.map (wholePuncture P.chain)).hom r) =
          LaurentSeries.ofPowerSeriesAlgHom k _ (φ r) :=
  exists_discSeries (wholeDisc_punctured _) P.card_points P.span_coordinate _ rfl

/-- The functions on the disc as power series. -/
def series : (functionsFunctor.obj (wholeDisc P.chain) : Type u) ≃ₐ[k]
    (P.chain.algebra : Type u)⟦X⟧ :=
  P.exists_series.choose

/-- The functions on the punctured disc as Laurent series. -/
def laurent : (functionsFunctor.obj ((topNode P.isHecke).disc P.chain.points) : Type u) ≃ₐ[k]
    (P.chain.algebra : Type u)⸨X⸩ :=
  P.exists_series.choose_spec.choose

theorem series_coordinate : P.series P.coordinate = PowerSeries.X :=
  P.exists_series.choose_spec.choose_spec.1

theorem series_baseHom (c : P.chain.algebra) :
    P.series ((wholeDisc P.chain).baseHom c) = PowerSeries.C c :=
  P.exists_series.choose_spec.choose_spec.2.1 c

theorem laurent_puncture (r : (functionsFunctor.obj (wholeDisc P.chain) : Type u)) :
    P.laurent ((functionsFunctor.map (wholePuncture P.chain)).hom r) =
      LaurentSeries.ofPowerSeriesAlgHom k _ (P.series r) :=
  P.exists_series.choose_spec.choose_spec.2.2 r

omit [IsAlgClosed k] in
theorem exists_loop (i : I) : ∃ b, IsMove (le_refl (topNode P.isHecke))
    (le_topNode P.isHecke (P.cut i) ∅) P.outer_proj (P.frame_proj i) b :=
  (existsUnique_isMove _ _ _ _).exists

/-- The loop of a frame: from the frame off the point to it. -/
def loop (i : I) : LoopGroup k H P.chain.algebra :=
  pointMap P.laurent.toAlgHom (P.exists_loop i).choose

end Object

variable {P Q R : ChartedChain.{u, v, w} X H I} (f : P ⟶ Q) (g : Q ⟶ R)

/-- The map of the discs of a morphism. -/
@[reducible] def discHom : wholeDisc P.chain ⟶ wholeDisc Q.chain :=
  wholeDiscHom f.chain

/-- The map of the punctured discs of a morphism. -/
@[reducible]
def offHom : (topNode P.isHecke).disc P.chain.points ⟶ (topNode Q.isHecke).disc Q.chain.points :=
  imageHom f.chain f.top_le

omit [IsAlgClosed k] in
theorem offHom_map : (offHom f).map = ChainPoint.Hom.map f.chain :=
  Category.id_comp _

omit [IsAlgClosed k] in
theorem puncture_offHom (r : (functionsFunctor.obj (wholeDisc P.chain) : Type u)) :
    (functionsFunctor.map (offHom f)).hom ((functionsFunctor.map (wholePuncture P.chain)).hom r) =
      (functionsFunctor.map (wholePuncture Q.chain)).hom
        ((functionsFunctor.map (discHom f)).hom r) :=
  functions_square (D₁ := punctureAll (wholeDisc P.chain)) (wholePuncture P.chain) (offHom f)
    (discHom f) (wholePuncture Q.chain) ((Category.id_comp _).trans
      ((offHom_map f).trans (Category.comp_id _).symm)) r

/-- The coordinate goes to one up to a unit. -/
theorem associated_coordinate :
    Associated (Q.series ((functionsFunctor.map (discHom f)).hom P.coordinate)) PowerSeries.X := by
  have h := map_graphsFunctionsIdeal (discHom f) P.card_points Q.card_points
  rw [P.span_coordinate, Q.span_coordinate, Ideal.map_span, Set.image_singleton] at h
  obtain ⟨a, ha⟩ := Ideal.mem_span_singleton.1 (h.le (Ideal.mem_span_singleton_self _))
  obtain ⟨b, hb⟩ := Ideal.mem_span_singleton.1 (h.ge (Ideal.mem_span_singleton_self _))
  have ha' := congrArg Q.series ha
  have hb' := congrArg Q.series hb
  rw [map_mul, series_coordinate] at ha' hb'
  have e : Q.series a * Q.series b = 1 := PowerSeries.X_mul_cancel (by
    rw [mul_one, ← mul_assoc, ← ha', ← hb'])
  exact ⟨⟨Q.series b, Q.series a, (mul_comm _ _).trans e, e⟩, hb'.symm⟩

/-- The change of the coordinate of a morphism. -/
def change : DiscChange P.chain.algebra Q.chain.algebra where
  base := ChainPoint.Hom.map f.chain
  disc := (Q.series.toAlgHom.comp (functionsFunctor.map (discHom f)).hom).comp
    P.series.symm.toAlgHom
  laurent := (Q.laurent.toAlgHom.comp (functionsFunctor.map (offHom f)).hom).comp
    P.laurent.symm.toAlgHom
  disc_C r := by
    change Q.series ((functionsFunctor.map (discHom f)).hom (P.series.symm (PowerSeries.C r))) = _
    rw [← P.series_baseHom, AlgEquiv.symm_apply_apply, PuncturedDiscData.functionsFunctor_baseHom,
      series_baseHom]
    rfl
  associated_X := by
    change Associated (Q.series ((functionsFunctor.map (discHom f)).hom
      (P.series.symm PowerSeries.X))) _
    rw [← P.series_coordinate, AlgEquiv.symm_apply_apply]
    exact associated_coordinate f
  laurent_comp := AlgHom.ext fun r => by
    obtain ⟨s, rfl⟩ := P.series.surjective r
    change Q.laurent ((functionsFunctor.map (offHom f)).hom
      (P.laurent.symm (LaurentSeries.ofPowerSeriesAlgHom k _ (P.series s)))) =
        LaurentSeries.ofPowerSeriesAlgHom k _ (Q.series
          ((functionsFunctor.map (discHom f)).hom (P.series.symm (P.series s))))
    rw [← P.laurent_puncture, AlgEquiv.symm_apply_apply, AlgEquiv.symm_apply_apply,
      puncture_offHom, laurent_puncture]

/-- Points over the punctured disc change with the coordinate. -/
theorem change_loops_pointMap (b : Disc P.chain (topNode P.isHecke) ⟶ hopfGroup k H) :
    (change f).loops H (pointMap P.laurent.toAlgHom b) =
      pointMap Q.laurent.toAlgHom (imageMap f.chain f.top_le ≫ b) := by
  rw [pointMap_comp_testHom]
  refine (pointMap_comp _ _ _).symm.trans
    (congrArg (fun ψ => pointMap ψ b) (AlgHom.ext fun r => ?_))
  exact congrArg (fun r => Q.laurent ((functionsFunctor.map (offHom f)).hom r))
    (P.laurent.symm_apply_apply r)

/-- Two frames of one bundle over the disc differ by an arc. -/
theorem pointMap_mem_range {c : ChainNode P.chain.operation}
    {s : Disc P.chain (aroundAll c ∅) ⟶ (P.chain.torsor (aroundAll c ∅)).tot}
    {hs : s ≫ (P.chain.torsor (aroundAll c ∅)).proj = 𝟙 _}
    {t : Disc P.chain (aroundAll c ∅) ⟶ (P.chain.torsor (aroundAll c ∅)).tot}
    {ht : t ≫ (P.chain.torsor (aroundAll c ∅)).proj = 𝟙 _}
    {b : Disc P.chain (topNode P.isHecke) ⟶ hopfGroup k H}
    (hb : IsMove (le_topNode P.isHecke c ∅) (le_topNode P.isHecke c ∅) hs ht b) :
    pointMap P.laurent.toAlgHom b ∈ (ArcGroup.toLoopGroup k H P.chain.algebra).range := by
  obtain ⟨a, ha, -⟩ := existsUnique_isMove (le_refl (aroundAll c ∅)) (le_refl _) hs ht
  obtain rfl := hb.unique (ha.restrict (le_topNode P.isHecke c ∅))
  refine ⟨pointMap P.series.toAlgHom a, ?_⟩
  rw [pointMap_comp_testHom]
  have h : P.laurent.toAlgHom.comp (functionsFunctor.map
      (ChainNode.discHom P.chain.disjoint (le_topNode P.isHecke c ∅))).hom =
      (LaurentSeries.ofPowerSeriesAlgHom k P.chain.algebra).comp P.series.toAlgHom :=
    AlgHom.ext P.laurent_puncture
  exact congrArg (fun ψ : _ →ₐ[k] (P.chain.algebra : Type u)⸨X⸩ => pointMap ψ a) h.symm

omit [IsAlgClosed k] in
theorem exists_shift : ∃ b, IsMove (le_refl (topNode Q.isHecke)) (le_refl (topNode Q.isHecke))
    Q.outer_proj (imageSection_proj f.chain (h := f.top_le) (hs := P.outer_proj)) b :=
  (existsUnique_isMove _ _ _ _).exists

/-- The change of the frame off the point of a morphism. -/
def shift : LoopGroup k H Q.chain.algebra :=
  pointMap Q.laurent.toAlgHom (exists_shift f).choose

/-- The move between two frames off the point as a loop. -/
theorem shift_eq {t : Disc Q.chain (topNode Q.isHecke) ⟶ (Q.chain.torsor (topNode Q.isHecke)).tot}
    {ht : t ≫ (Q.chain.torsor (topNode Q.isHecke)).proj = 𝟙 _}
    (e : t = imageSection f.chain f.top_le P.outer P.outer_proj)
    {b : Disc Q.chain (topNode Q.isHecke) ⟶ hopfGroup k H}
    (hb : IsMove (le_refl _) (le_refl _) Q.outer_proj ht b) :
    shift f = pointMap Q.laurent.toAlgHom b := by
  subst e
  exact congrArg (pointMap Q.laurent.toAlgHom) ((exists_shift f).choose_spec.unique hb)

theorem change_id : change (𝟙 P) = DiscChange.id P.chain.algebra := by
  refine DiscChange.ext rfl (AlgHom.ext fun r => ?_) (AlgHom.ext fun r => ?_)
  · have e : discHom (𝟙 P) = 𝟙 (wholeDisc P.chain) := rfl
    change P.series ((functionsFunctor.map (discHom (𝟙 P))).hom (P.series.symm r)) = r
    rw [e, functionsFunctor.map_id]
    exact P.series.apply_symm_apply r
  · have e : offHom (𝟙 P) = 𝟙 _ := PuncturedDiscData.Hom.ext (offHom_map _)
    change P.laurent ((functionsFunctor.map (offHom (𝟙 P))).hom (P.laurent.symm r)) = r
    rw [e, functionsFunctor.map_id]
    exact P.laurent.apply_symm_apply r

theorem change_comp : change (f ≫ g) = (change f).comp (change g) := by
  refine DiscChange.ext rfl (AlgHom.ext fun r => ?_) (AlgHom.ext fun r => ?_)
  · have e : discHom (f ≫ g) = discHom f ≫ discHom g := rfl
    change R.series ((functionsFunctor.map (discHom (f ≫ g))).hom (P.series.symm r)) =
      R.series ((functionsFunctor.map (discHom g)).hom (Q.series.symm
        (Q.series ((functionsFunctor.map (discHom f)).hom (P.series.symm r)))))
    rw [e, functionsFunctor.map_comp, AlgEquiv.symm_apply_apply]
    rfl
  · have e : offHom (f ≫ g) = offHom f ≫ offHom g := PuncturedDiscData.Hom.ext
      ((offHom_map _).trans (congrArg₂ (· ≫ ·) (offHom_map f) (offHom_map g)).symm)
    change R.laurent ((functionsFunctor.map (offHom (f ≫ g))).hom (P.laurent.symm r)) =
      R.laurent ((functionsFunctor.map (offHom g)).hom (Q.laurent.symm
        (Q.laurent ((functionsFunctor.map (offHom f)).hom (P.laurent.symm r)))))
    rw [e, functionsFunctor.map_comp, AlgEquiv.symm_apply_apply]
    rfl

theorem shift_mul_loops_mem_range (i : I) :
    (Q.loop i)⁻¹ * shift f * (change f).loops H (P.loop i) ∈
      (ArcGroup.toLoopGroup k H Q.chain.algebra).range := by
  have hP := isMove_image f.chain f.top_le (f.cut_le i) f.top_le
    (P.exists_loop i).choose_spec (hm₀ := le_refl _) (hm₁ := le_topNode Q.isHecke (Q.cut i) ∅)
  have h := pointMap_mem_range
    ((Q.exists_loop i).choose_spec.symm.trans ((exists_shift f).choose_spec.trans hP))
  rw [map_mul, map_inv, map_mul, ← change_loops_pointMap, ← mul_assoc] at h
  exact h

theorem shift_id : shift (𝟙 P) = 1 := by
  refine (shift_eq (𝟙 P) (t := P.outer) ?_ (isMove_one _ P.outer_proj)).trans (map_one _)
  refine eq_imageSection _ P.outer_proj ?_
  refine (congrArg (P.outer ≫ ·) (P.chain.restrict_trans _ _)).trans ?_
  refine (ChainPoint.comp_restrict_self _ _).trans ((Category.id_comp _).symm.trans ?_)
  refine congrArg (· ≫ P.outer) (Eq.symm ?_)
  exact (ChainPoint.functionsTestHom_congr (g := 𝟙 _) (offHom_map _)).trans (by
    rw [functionsTestHom, functionsFunctor.map_id, PuncturedDiscData.testHom_id])

theorem shift_comp : shift (f ≫ g) = shift g * (change g).loops H (shift f) := by
  have h := isMove_image g.chain g.top_le g.top_le g.top_le (exists_shift f).choose_spec
    (hm₀ := le_refl _) (hm₁ := le_refl _)
  refine (shift_eq (f ≫ g) (imageSection_comp f.chain g.chain g.top_le (f ≫ g).top_le)
    ((exists_shift g).choose_spec.trans h)).trans ?_
  rw [map_mul, ← change_loops_pointMap]
  rfl

/-- **A chain with a coordinate and frames as loops.** -/
def toLoops : ChartedChain.{u, v, w} X H I ⥤ LoopChain k H I where
  obj P := ⟨P.chain.algebra, P.loop⟩
  map f := ⟨change f, shift f, shift_mul_loops_mem_range f⟩
  map_id _ := LoopChain.Hom.ext change_id shift_id
  map_comp f g := LoopChain.Hom.ext (change_comp f g) (shift_comp f g)

end ChartedChain

end SatakeTheory.OneLabel
