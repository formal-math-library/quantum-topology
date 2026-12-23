/-
The space of all stable maps, with the topology of a family.
-/
import Canon.Geometry.SkeinCount.CurveSpace
import Canon.Lemmas.Manifold.Orientation.Sum
import Canon.Lemmas.SkeinCount.Invariance.Isomorphism

/-!
# The space of all stable maps

The isomorphism classes of all stable maps of a relative class form a space.  A family of such maps,
no two of them isomorphic, gives it a topology, in which the family is open and all other maps are
isolated.

## Main definitions and results

* `SkeinsOnBranes.StableMapSpace`: the space.
* `SkeinsOnBranes.StableMapSpace.topology`: its topology.
* `SkeinsOnBranes.StableMapSpace.hasCurveTopology`: curves near a given one are close to it off
  nodes.
* `SkeinsOnBranes.CurveFamily`: families of stable maps from which parameters select.
-/

open Set Filter Topology
open scoped Manifold ContDiff

noncomputable section

namespace SkeinsOnBranes

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {X : Type} [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X]
  {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {HM : Type} [TopologicalSpace HM] {IM : ModelWithCorners ℝ F HM}
  {M : Type} [TopologicalSpace M] [ChartedSpace HM M] [IsManifold IM ∞ M]
  {σ : ℝ → SymplecticForm 𝓘(ℝ, E) X}

omit [FiniteDimensional ℝ E] in
/-- A topology of curves asks nothing at an isolated point. -/
theorem HasCurveTopology.of_isOpenEmbedding {Q Ω : Type*} [TopologicalSpace Q] [TopologicalSpace Ω]
    {i : Q → Ω} (hi : IsOpenEmbedding i) {curve : Ω → NodalMap E X}
    (h : HasCurveTopology (curve ∘ i)) (hd : ∀ c ∉ range i, IsOpen {c}) :
    HasCurveTopology curve := by
  have hn : ∀ {p : Ω → Prop} (c : Ω), p c → (∀ q, i q = c → ∀ᶠ q' in 𝓝 q, p (i q')) →
      ∀ᶠ c' in 𝓝 c, p c' := fun {p} c hp hq => by
    by_cases hc : c ∈ range i
    · obtain ⟨q, rfl⟩ := hc
      rw [← hi.map_nhds_eq q]
      exact hq q rfl
    · rw [(hd c hc).mem_nhds (mem_singleton c) |> fun h => le_antisymm
        (le_pure_iff.2 h) (pure_le_nhds c)]
      exact hp
  refine ⟨IsLocallyConstant.iff_eventually_eq _ |>.2 fun c => hn c rfl ?_,
    fun c₀ U hU hn' k K O hK => hn c₀ ?_ ?_⟩
  · rintro q rfl
    exact (IsLocallyConstant.iff_eventually_eq _).1 h.1 q
  · refine ⟨univ, id, isOpen_univ, subset_univ _, contMDiffOn_id, injOn_id _, fun p _ => ⟨?_, .rfl⟩,
      fun i v hv _ => (hK i).2.2 ⟨v, hv, rfl⟩, by simp⟩
    refine ⟨LinearEquiv.refl ℝ (EuclideanSpace ℝ (Fin 2)), fun v => ?_,
      Manifold.Orientation.reindex_finCongr_map_refl (E := EuclideanSpace ℝ (Fin 2)) _ _⟩
    rw [mfderiv_id]
    rfl
  · rintro q rfl
    exact h.2 q U hU hn' k K O hK

omit [FiniteDimensional ℝ E] in
/-- On a discrete space of curves a topology of curves asks nothing. -/
theorem hasCurveTopology_of_discreteTopology {Ω : Type*} [TopologicalSpace Ω] [DiscreteTopology Ω]
    (curve : Ω → NodalMap E X) : HasCurveTopology curve := by
  have h : HasCurveTopology (curve ∘ Empty.elim) :=
    ⟨(IsLocallyConstant.iff_eventually_eq _).2 fun q => q.elim, fun q => q.elim⟩
  exact .of_isOpenEmbedding ⟨.of_subsingleton _, isOpen_discrete _⟩ h fun c _ => isOpen_discrete _

variable (B : RadialBraneFamily σ IM M) (A : B.RelativeClass)

/-- Isomorphism of the stable maps of class `A`. -/
instance stableMapSetoid : Setoid {u : NodalMap E X // ∃ s, u.IsCurveAt B.toBraneFamily A s} where
  r u v := u.1.Isomorphic v.1
  iseqv := ⟨fun u => .refl u.1, fun h => h.symm, fun h h' => h.trans h'⟩

/-- The space of the stable maps of class `A`, up to isomorphism. -/
def StableMapSpace : Type 1 :=
  Quotient (stableMapSetoid B A)

namespace StableMapSpace

variable {B A} {Q : Type} {curve : Q → NodalMap E X}
  (h : ∀ q, ∃ s, (curve q).IsCurveAt B.toBraneFamily A s)

/-- The point that names a map of the family. -/
def point (q : Q) : StableMapSpace B A :=
  ⟦⟨curve q, h q⟩⟧

/-- The topology of the space of all stable maps which is that of the family on its members and
discrete elsewhere. -/
@[reducible]
def topology [TopologicalSpace Q] : TopologicalSpace (StableMapSpace B A) :=
  .coinduced (point h) inferInstance

variable (hinj : ∀ q q', (curve q).Isomorphic (curve q') → q = q')

include hinj in
theorem point_injective : Function.Injective (point h) := fun q q' hq =>
  hinj q q' (Quotient.exact hq)

include hinj in
theorem isOpenEmbedding_point [TopologicalSpace Q] :
    @IsOpenEmbedding _ _ _ (topology h) (point h) := by
  let := topology h
  refine .of_continuous_injective_isOpenMap continuous_coinduced_rng (point_injective h hinj) ?_
  intro V hV
  refine isOpen_coinduced.2 ?_
  rwa [preimage_image_eq _ (point_injective h hinj)]

/-- A point off the family is isolated. -/
theorem isOpen_singleton [TopologicalSpace Q] {c : StableMapSpace B A} (hc : c ∉ range (point h)) :
    IsOpen[topology h] {c} := by
  refine isOpen_coinduced.2 ?_
  rw [preimage_singleton_eq_empty.2 hc]
  exact isOpen_empty

include hinj in
theorem t2Space [TopologicalSpace Q] [T2Space Q] : @T2Space _ (topology h) := by
  let := topology h
  have hi := isOpenEmbedding_point h hinj
  refine ⟨fun c d hcd => ?_⟩
  by_cases hc : c ∈ range (point h)
  · by_cases hd : d ∈ range (point h)
    · obtain ⟨p, rfl⟩ := hc
      obtain ⟨q, rfl⟩ := hd
      obtain ⟨u, v, hu, hv, hpu, hqv, huv⟩ := t2_separation (ne_of_apply_ne _ hcd)
      exact ⟨_, _, hi.isOpenMap _ hu, hi.isOpenMap _ hv, mem_image_of_mem _ hpu,
        mem_image_of_mem _ hqv, (disjoint_image_iff hi.injective).2 huv⟩
    · exact ⟨_, _, hi.isOpen_range, isOpen_singleton h hd, hc, rfl, disjoint_singleton_right.2 hd⟩
  · refine ⟨{c}, {c}ᶜ, isOpen_singleton h hc, isOpen_coinduced.2 ?_, rfl, hcd.symm,
      disjoint_compl_right⟩
    rw [preimage_compl, preimage_singleton_eq_empty.2 hc, compl_empty]
    exact isOpen_univ

open Classical in
/-- A map that the point names, on the family the one of the family. -/
def map (c : StableMapSpace B A) : NodalMap E X :=
  if hc : ∃ q, point h q = c then curve hc.choose else (Quotient.out c).1

theorem isCurveAt_map (c : StableMapSpace B A) : ∃ s, (map h c).IsCurveAt B.toBraneFamily A s := by
  unfold map
  split_ifs with hc
  exacts [h _, (Quotient.out c).2]

theorem mk_map (c : StableMapSpace B A) :
    (⟦⟨map h c, isCurveAt_map h c⟩⟧ : StableMapSpace B A) = c := by
  by_cases hc : ∃ q, point h q = c
  · refine Eq.trans ?_ hc.choose_spec
    refine Quotient.sound ?_
    show (map h c).Isomorphic _
    rw [map, dif_pos hc]
  · refine Eq.trans ?_ (Quotient.out_eq c)
    refine Quotient.sound ?_
    show (map h c).Isomorphic _
    rw [map, dif_neg hc]

include hinj in
theorem map_point (q : Q) : map h (point h q) = curve q := by
  have hc : ∃ q', point h q' = point h q := ⟨q, rfl⟩
  rw [map, dif_pos hc]
  exact congrArg curve (point_injective h hinj hc.choose_spec)

/-- Each stable map of class `A` is named by exactly one point. -/
theorem existsUnique (u : NodalMap E X) (s : ℝ) (hu : u.IsCurveAt B.toBraneFamily A s) :
    ∃! c, (map h c).Isomorphic u := by
  refine ⟨⟦⟨u, s, hu⟩⟧, ?_, fun c hc => ?_⟩
  · exact Quotient.exact (mk_map h _)
  · rw [← mk_map h c]
    exact Quotient.sound hc

include hinj in
theorem hasCurveTopology [TopologicalSpace Q] (htop : HasCurveTopology curve) :
    let := topology h
    HasCurveTopology (map h) := by
  let := topology h
  refine .of_isOpenEmbedding (isOpenEmbedding_point h hinj) ?_ fun c hc => isOpen_singleton h hc
  rwa [show map h ∘ point h = curve from funext (map_point h hinj)]

end StableMapSpace

/-- A family of stable maps, no two of them isomorphic, from which parameters select. -/
structure CurveFamily (B : RadialBraneFamily σ IM M) (A : B.RelativeClass) where
  /-- The labels of the maps. -/
  Label : Type
  [labelTopology : TopologicalSpace Label]
  [labelT2 : T2Space Label]
  /-- The maps. -/
  curve : Label → NodalMap E X
  eq_of_isomorphic : ∀ q q', (curve q).Isomorphic (curve q') → q = q'
  hasCurveTopology : HasCurveTopology curve
  /-- The parameters. -/
  Param : Type
  [paramTopology : TopologicalSpace Param]
  pathConnected : PathConnectedSpace Param
  /-- The time of a parameter. -/
  time : Param → ℝ
  continuous_time : Continuous time
  /-- The maps of a parameter. -/
  moduli : Param → Set Label
  isCurveAt : ∀ q, ∃ s, (curve q).IsCurveAt B.toBraneFamily A s
  isCurveAt_time : ∀ l, ∀ q ∈ moduli l, (curve q).IsCurveAt B.toBraneFamily A (time l)

namespace CurveFamily

variable {B A} (D : CurveFamily B A)

instance : TopologicalSpace D.Label := D.labelTopology

instance : T2Space D.Label := D.labelT2

instance : TopologicalSpace D.Param := D.paramTopology

/-- The space of all stable maps, with the topology of the family. -/
def Point (_ : CurveFamily B A) : Type 1 :=
  StableMapSpace B A

instance : TopologicalSpace D.Point :=
  StableMapSpace.topology D.isCurveAt

instance : T2Space D.Point :=
  StableMapSpace.t2Space D.isCurveAt D.eq_of_isomorphic

/-- The map that a point names. -/
def map : D.Point → NodalMap E X :=
  StableMapSpace.map D.isCurveAt

/-- The point that names a map of the family. -/
def point (q : D.Label) : D.Point :=
  StableMapSpace.point D.isCurveAt q

theorem isOpenEmbedding_point : IsOpenEmbedding D.point :=
  StableMapSpace.isOpenEmbedding_point D.isCurveAt D.eq_of_isomorphic

theorem point_injective : Function.Injective D.point :=
  D.isOpenEmbedding_point.injective

theorem map_point (q : D.Label) : D.map (D.point q) = D.curve q :=
  StableMapSpace.map_point D.isCurveAt D.eq_of_isomorphic q

theorem isCurveAt_map (c : D.Point) : ∃ s, (D.map c).IsCurveAt B.toBraneFamily A s :=
  StableMapSpace.isCurveAt_map D.isCurveAt c

theorem existsUnique_map (u : NodalMap E X) (s : ℝ) (hu : u.IsCurveAt B.toBraneFamily A s) :
    ∃! c, (D.map c).Isomorphic u :=
  StableMapSpace.existsUnique D.isCurveAt u s hu

theorem hasCurveTopology_map : HasCurveTopology D.map :=
  StableMapSpace.hasCurveTopology D.isCurveAt D.eq_of_isomorphic D.hasCurveTopology

theorem isCurveAt_time_map (l : D.Param) (c : D.Point) (hc : c ∈ D.point '' D.moduli l) :
    (D.map c).IsCurveAt B.toBraneFamily A (D.time l) := by
  obtain ⟨q, hq, rfl⟩ := hc
  rw [D.map_point]
  exact D.isCurveAt_time l q hq

open Classical in
/-- Weights of the maps of the family, as weights of the points. -/
def weight (W : D.Param → D.Label → ℤ) (l : D.Param) (c : D.Point) : ℤ :=
  if h : ∃ q, D.point q = c then W l h.choose else 0

theorem weight_point (W : D.Param → D.Label → ℤ) (l : D.Param) (q : D.Label) :
    D.weight W l (D.point q) = W l q := by
  have h : ∃ q', D.point q' = D.point q := ⟨q, rfl⟩
  exact (dif_pos h).trans (congrArg (W l) (D.point_injective h.choose_spec))

omit [FiniteDimensional ℝ E] in
/-- A stable map whose normalisation is injective and misses the Lagrangian in its interior has no
nodes. -/
theorem _root_.SkeinsOnBranes.Curve.nodes_eq_empty {σ : SymplecticForm 𝓘(ℝ, E) X} {L : Set X}
    {u : Curve σ L} {v : NodalMap E X}
    (h : v.Isomorphic u.toNodalMap.normalisation) (hv : Function.Injective v.toFun)
    (hL : ∀ p ∈ (𝓡∂ 2).interior v.carrier, v.toFun p ∉ L) : u.nodes = ∅ := by
  obtain ⟨e, he, hev, -⟩ := h
  refine Finset.eq_empty_of_forall_notMem fun q => q.ind fun p q hpq => ?_
  obtain ⟨h1, -, h2, -⟩ := u.isNodeSet p q hpq
  have hu : ∀ p, v.toFun (e.symm p) = u.toFun p := fun p =>
    (hev _).symm.trans (congrArg u.toFun (e.apply_symm_apply p))
  obtain rfl : p = q := e.symm.injective (hv ((hu p).trans (h1.trans (hu q).symm)))
  refine hL (e.symm p) ?_ (hu p ▸ u.mapsTo_elliptic p hpq)
  exact (BorderedRiemannSurface.apply_mem_interior_iff e.symm p).2 (h2 rfl)

/-- **Coherence** of embedded curves which meet the Lagrangian in their boundary alone: their points
cannot be identified to nodes. -/
theorem coherence (h : ∀ l, ∀ q ∈ D.moduli l, (D.curve q).nodes = ∅ ∧
      Function.Injective (D.curve q).toFun ∧
      ∀ p ∈ (𝓡∂ 2).interior (D.curve q).carrier, (D.curve q).toFun p ∉ range (B.map (D.time l)))
    (l : D.Param) (c : D.Point) (hc : (D.map c).IsCurveAt B.toBraneFamily A (D.time l)) :
    c ∈ D.point '' D.moduli l ↔
      ∃ c' ∈ D.point '' D.moduli l, (D.map c').Isomorphic (D.map c).normalisation := by
  have hnorm : ∀ u : NodalMap E X, u.nodes = ∅ → u.Isomorphic u.normalisation := fun u hu =>
    ⟨Diffeomorph.refl (𝓡∂ 2) u.carrier ∞, BorderedRiemannSurface.isBiholomorphism_refl,
      fun _ => rfl, by
        rw [hu]
        exact (congrArg _ Finset.coe_empty).trans ((image_empty _).trans Finset.coe_empty.symm)⟩
  constructor
  · rintro ⟨q, hq, rfl⟩
    refine ⟨D.point q, mem_image_of_mem _ hq, hnorm _ ?_⟩
    exact (congrArg (fun u : NodalMap E X => u.nodes = ∅) (D.map_point q)).mpr (h l q hq).1
  · rintro ⟨_, ⟨q, hq, rfl⟩, hq'⟩
    obtain ⟨⟨u, hu⟩, -⟩ := hc
    obtain ⟨-, h2, h3⟩ := h l q hq
    have hq'' : (D.curve q).Isomorphic (D.map c).normalisation := by
      rw [← D.map_point q]
      exact hq'
    have hn : (D.map c).nodes = ∅ := by
      rw [← hu] at hq'' ⊢
      exact Curve.nodes_eq_empty hq'' h2 h3
    obtain ⟨s, hs⟩ := D.isCurveAt_map c
    have := (D.existsUnique_map _ s hs).unique (hq'.trans (hnorm _ hn).symm) (.refl _)
    exact this ▸ mem_image_of_mem _ hq

end CurveFamily

end SkeinsOnBranes
