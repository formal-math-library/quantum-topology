/-
Disjoint unions of conically smooth stratified spaces.
-/
import Canon.Lemmas.Topology.Conical.OpenSubspace
import Mathlib.Data.Sigma.Order
import Mathlib.Order.RelSeries

/-!
# Disjoint unions of conically smooth stratified spaces

A finite family of conically smooth stratified spaces has a disjoint union: the sum of the
spaces over the sum of the posets, with an atlas through the charts of the summands.  The
inclusions of the summands are open embeddings which carry charts to charts.

## Main definitions and results

* `Topology.ConicallySmoothStratifiedSpace.disjointUnion X`: the disjoint union.
* `Topology.ConicallySmoothStratifiedSpace.push_mem_charts`: a chart of a summand, followed by
  its inclusion, is a chart of the union.
-/

open Set

noncomputable section

namespace Topology

namespace ConicallySmoothStratifiedSpace

open ConicalLevel

variable {ι : Type} (X : ι → ConicallySmoothStratifiedSpace)

/-- A sum of finitely many paracompact spaces is paracompact. -/
theorem paracompactSpace_sigma : ParacompactSpace (Σ i, (X i).carrier) := by
  classical
  refine ⟨fun α s hs hu => ?_⟩
  have href := fun i => precise_refinement (fun a => Sigma.mk i ⁻¹' s a)
    (fun a => (hs a).preimage continuous_sigmaMk) (by rw [← preimage_iUnion, hu, preimage_univ])
  choose v hvo hvc hvf hvs using href
  refine ⟨ι × α, fun p => Sigma.mk p.1 '' v p.1 p.2, fun p => isOpenMap_sigmaMk _ (hvo p.1 p.2),
    eq_univ_of_forall fun y => ?_, fun y => ?_, fun p => ⟨p.2, ?_⟩⟩
  · obtain ⟨i, x⟩ := y
    obtain ⟨a, ha⟩ := mem_iUnion.1 ((hvc i).symm ▸ mem_univ x)
    exact mem_iUnion.2 ⟨(i, a), x, ha, rfl⟩
  · obtain ⟨i, x⟩ := y
    obtain ⟨t, ht, hfin⟩ := hvf i x
    refine ⟨Sigma.mk i '' t, isOpenMap_sigmaMk.image_mem_nhds ht,
      (hfin.image (Prod.mk i)).subset ?_⟩
    rintro ⟨j, a⟩ ⟨_, ⟨w, hw, rfl⟩, z, hz, hzw⟩
    obtain ⟨rfl, h⟩ := Sigma.mk.inj hzw
    cases h
    exact ⟨a, ⟨_, hw, hz⟩, rfl⟩
  · rintro _ ⟨x, hx, rfl⟩
    exact hvs p.1 p.2 hx

/-- The sum of the posets. -/
abbrev SigmaPoset : Type :=
  Σ i, (X i).toStratifiedSpace.poset

/-- An element of a summand in the sum of the posets. -/
abbrev posetMk (i : ι) (p : (X i).toStratifiedSpace.poset) : SigmaPoset X :=
  Sigma.mk (β := fun j => (X j).toStratifiedSpace.poset) i p

/-- A point of a summand in the sum of the spaces. -/
abbrev pointMk (i : ι) (x : (X i).carrier) : Σ i, (X i).carrier :=
  Sigma.mk (β := fun j => (X j).carrier) i x

theorem posetMk_le_iff {i : ι} {p q : (X i).toStratifiedSpace.poset} :
    posetMk X i p ≤ posetMk X i q ↔ p ≤ q :=
  Sigma.mk_le_mk_iff (α := fun j => (X j).toStratifiedSpace.poset)

theorem posetMk_lt_iff {i : ι} {p q : (X i).toStratifiedSpace.poset} :
    posetMk X i p < posetMk X i q ↔ p < q :=
  Sigma.mk_lt_mk_iff (α := fun j => (X j).toStratifiedSpace.poset)

/-- The preimage of a principal lower set under the inclusion of a summand of posets is
closed. -/
theorem isClosed_preimage_Iic (i : ι) (w : SigmaPoset X) :
    IsClosed {p : WithUpper (X i).toStratifiedSpace.poset |
      posetMk X i (WithUpper.ofUpper p) ≤ w} := by
  obtain ⟨j, q⟩ := w
  rcases em (i = j) with rfl | hij
  · have h : {p : WithUpper (X i).toStratifiedSpace.poset |
        posetMk X i (WithUpper.ofUpper p) ≤ posetMk X i q} = Iic (WithUpper.toUpper q) :=
      Set.ext fun p => posetMk_le_iff X
    exact h ▸ isClosed_Iic
  · convert isClosed_empty
    exact Set.eq_empty_of_forall_notMem fun p h => hij (Sigma.le_def.1 h).1

/-- The map of posets under the inclusion of a summand. -/
def posetInclusion (i : ι) :
    C(WithUpper (X i).toStratifiedSpace.poset, WithUpper (SigmaPoset X)) :=
  ⟨fun p => WithUpper.toUpper (posetMk X i (WithUpper.ofUpper p)),
    IsUpper.continuous_iff_Iic.2 fun w => isClosed_preimage_Iic X i (WithUpper.ofUpper w)⟩

/-- The sum of stratified spaces over the sum of their posets. -/
abbrev sigmaStratified : StratifiedSpace.{0} where
  carrier := Σ i, (X i).carrier
  poset := SigmaPoset X
  paracompactSpace := paracompactSpace_sigma X
  strat := ⟨fun z => posetInclusion X z.1 ((X z.1).toStratifiedSpace.strat z.2),
    continuous_sigma fun i =>
      (posetInclusion X i).continuous.comp (X i).toStratifiedSpace.strat.continuous⟩
  continuous_toUpperSet := continuous_sigma fun i => WithUpperSet.continuous_toUpperSet_iff.2
    fun x => ((X i).toStratifiedSpace.eventually_strat_le x).mono fun _ => (posetMk_le_iff X).2

/-- The inclusion of a summand as a map of stratified spaces. -/
def inclusionHom (i : ι) :
    StratifiedHom (X i).toStratifiedSpace.strat (sigmaStratified X).strat :=
  ⟨⟨pointMk X i, continuous_sigmaMk (σ := fun j => (X j).carrier)⟩, posetInclusion X i,
    fun _ => rfl⟩

/-- The inclusion of a summand is an open embedding of stratified spaces. -/
theorem isStratifiedOpenEmbedding_sigmaMk (i : ι) :
    IsStratifiedOpenEmbedding (X i).toStratifiedSpace.strat (sigmaStratified X).strat
      (pointMk X i) := by
  refine ⟨IsOpenEmbedding.sigmaMk (σ := fun j => (X j).carrier), inclusionHom X i, rfl,
    fun p _ q _ h => ?_⟩
  exact WithUpper.ofUpper.injective
    (sigma_mk_injective (β := fun j => (X j).toStratifiedSpace.poset)
      (congrArg WithUpper.ofUpper h))

variable [Fintype ι]

/-- The rank of the sum: the largest of the ranks. -/
def sigmaRank : ℕ∞ :=
  Finset.univ.sup fun i => (X i).str.1

theorem hasRank_sigma : (sigmaStratified X).HasRank (sigmaRank X) := by
  intro n
  constructor
  · rintro ⟨c, rfl⟩
    have hfst : ∀ j, (c j).1 = (c 0).1 := fun j =>
      ((Sigma.le_def.1 (c.monotone (Fin.zero_le j))).1).symm
    have hp : ∀ j, ∃ p, c j = (⟨(c 0).1, p⟩ : Σ i, (X i).toStratifiedSpace.poset) := fun j => by
      have h := hfst j
      revert h
      generalize (c 0).1 = i₀
      generalize c j = z
      rintro rfl
      exact ⟨z.2, rfl⟩
    choose p hp using hp
    refine lt_of_lt_of_le (((X (c 0).1).str.2.hasRank _).1 ⟨LTSeries.mk c.length p ?_, rfl⟩)
      (Finset.le_sup (f := fun i => (X i).str.1) (Finset.mem_univ (c 0).1))
    intro a b hab
    have h := c.strictMono hab
    rw [hp a, hp b] at h
    exact (posetMk_lt_iff X).1 h
  · intro hn
    obtain ⟨i, -, hi⟩ := Finset.lt_sup_iff.1 hn
    obtain ⟨c, hc⟩ := ((X i).str.2.hasRank n).2 hi
    exact ⟨c.map (posetMk X i) fun _ _ h => (posetMk_lt_iff X).2 h, hc⟩

omit [Fintype ι] in
theorem isCZeroStratified_sigma : IsCZeroStratified (sigmaStratified X) :=
  .of_openCover (fun i => (X i).toStratifiedSpace) (inclusionHom X)
    (fun i => OrderEmbedding.ofMapLEIff (posetMk X i) fun _ _ => posetMk_le_iff X)
    (fun i => (X i).str.2.isCZeroStratified)
    (fun _ => IsOpenEmbedding.sigmaMk (σ := fun j => (X j).carrier)) (fun _ _ => rfl)
    fun z => ⟨z.1, z.2, rfl⟩

/-- A chart of a summand followed by its inclusion. -/
def pushChart {S : StratifiedSpace.{0} → Type 1} (i : ι)
    (φ : BasicChart S (X i).toStratifiedSpace) : BasicChart S (sigmaStratified X) :=
  ⟨φ.dim, φ.link, φ.str, fun z => pointMk X i (φ.map z)⟩

/-- The charts of the summands, read in the level of the rank of the sum. -/
def sigmaCharts : Set (BasicChart (upTo (sigmaRank X)).Str (sigmaStratified X)) :=
  {ψ | ∃ i, ∃ φ ∈ (X i).charts,
    BasicChart.mapStr (fun _ => toStructure (sigmaRank X)) ψ = pushChart X i φ}

/-- The data of a chart that a member of `sigmaCharts` comes from. -/
theorem exists_of_mem_sigmaCharts {n : ℕ} {L : StratifiedSpace.{0}}
    {b : (upTo (sigmaRank X)).Str L}
    {m : EuclideanSpace ℝ (Fin n) × OpenCone L.carrier → (sigmaStratified X).carrier}
    (h : (⟨n, L, b, m⟩ : BasicChart _ (sigmaStratified X)) ∈ sigmaCharts X) :
    ∃ (i : ι) (m' : EuclideanSpace ℝ (Fin n) × OpenCone L.carrier → (X i).carrier),
      (⟨n, L, toStructure _ b, m'⟩ :
        BasicChart ConicallySmoothStructure (X i).toStratifiedSpace) ∈ (X i).charts ∧
      m = fun z => pointMk X i (m' z) := by
  obtain ⟨i, ⟨n', L', a, m'⟩, hφ, e⟩ := h
  dsimp only [pushChart, BasicChart.dim, BasicChart.link, BasicChart.str, BasicChart.map,
    BasicChart.mapStr] at e
  obtain ⟨rfl, e'⟩ := Sigma.mk.inj e
  obtain ⟨rfl, e''⟩ := Sigma.mk.inj (eq_of_heq e')
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (eq_of_heq e'')
  exact ⟨i, m', hφ, rfl⟩

/-- Every chart of a summand gives one of `sigmaCharts`. -/
theorem exists_mem_sigmaCharts (i : ι) {φ : BasicChart ConicallySmoothStructure
    (X i).toStratifiedSpace} (hφ : φ ∈ (X i).charts) :
    ∃ b : (upTo (sigmaRank X)).Str φ.link, toStructure _ b = φ.str ∧
      (⟨φ.dim, φ.link, b, fun z => pointMk X i (φ.map z)⟩ : BasicChart _ (sigmaStratified X)) ∈
        sigmaCharts X := by
  obtain ⟨b, hb⟩ := exists_toStructure_eq (sigmaRank X) φ.str
    (lt_of_lt_of_le ((X i).str.rank_lt_of_mem hφ)
      (Finset.le_sup (f := fun i => (X i).str.1) (Finset.mem_univ i)))
  refine ⟨b, hb, i, φ, hφ, ?_⟩
  dsimp only [BasicChart.mapStr, pushChart, BasicChart.str, BasicChart.link, BasicChart.dim,
    BasicChart.map]
  rw [hb]

theorem isPreAtlas_sigmaCharts :
    (upTo (sigmaRank X)).IsPreAtlas (sigmaRank X) (sigmaStratified X) (sigmaCharts X) := by
  refine ⟨?_, fun φ _ => rank_lt_upTo _ _, ?_, ?_, ?_⟩
  · rintro ⟨n, L, b, m⟩ h
    obtain ⟨i, m', hφ, -⟩ := exists_of_mem_sigmaCharts X h
    exact (X i).str.compactSpace_link hφ
  · rintro ⟨n, L, b, m⟩ h
    obtain ⟨i, m', hφ, rfl⟩ := exists_of_mem_sigmaCharts X h
    exact (isStratifiedOpenEmbedding_sigmaMk X i).comp
      ((X i).str.isStratifiedOpenEmbedding_map hφ)
  · refine TopologicalSpace.isTopologicalBasis_of_isOpen_of_nhds ?_ ?_
    · rintro _ ⟨⟨n, L, b, m⟩, h, rfl⟩
      obtain ⟨i, m', hφ, rfl⟩ := exists_of_mem_sigmaCharts X h
      exact ((IsOpenEmbedding.sigmaMk (σ := fun j => (X j).carrier)).comp
        ((X i).str.isOpenEmbedding_map hφ)).isOpen_range
    · rintro ⟨i, x⟩ u hxu hu
      obtain ⟨_, ⟨φ, hφ, rfl⟩, hx, hsub⟩ :=
        (X i).isConicallySmoothAtlas_charts.2.1.2.1.exists_subset_of_mem_open
          (show x ∈ Sigma.mk i ⁻¹' u from hxu) (hu.preimage continuous_sigmaMk)
      obtain ⟨b, -, hb⟩ := exists_mem_sigmaCharts X i hφ
      refine ⟨_, ⟨_, hb, rfl⟩, ?_, ?_⟩
      · obtain ⟨z, hz⟩ := hx
        exact ⟨z, congrArg (Sigma.mk i) hz⟩
      · rintro _ ⟨z, rfl⟩
        exact hsub ⟨z, rfl⟩
  · rintro ⟨n, L, b, m⟩ h ⟨n', L', b', k⟩ h' g hg
    obtain ⟨i, m', hφ, rfl⟩ := exists_of_mem_sigmaCharts X h
    obtain ⟨j, k', hψ, rfl⟩ := exists_of_mem_sigmaCharts X h'
    obtain rfl : j = i := congrArg Sigma.fst (congrFun hg (0, OpenCone.apex))
    exact (isSmoothOpenEmbedding_toStructure _ _ _ _ _ g).1
      ((X j).str.transition hφ hψ g
        (funext fun z => sigma_mk_injective (β := fun j => (X j).carrier) (congrFun hg z)))

theorem exists_disjointUnion :
    ∃ A : (upTo (sigmaRank X)).Atlas (sigmaRank X) (sigmaStratified X),
      sigmaCharts X ⊆ A.charts :=
  exists_atlas_superset (hasRank_sigma X) (isCZeroStratified_sigma X) (isPreAtlas_sigmaCharts X)

/-- The disjoint union of finitely many conically smooth stratified spaces. -/
def disjointUnion : ConicallySmoothStratifiedSpace :=
  ⟨sigmaStratified X, sigmaRank X, (exists_disjointUnion X).choose⟩

/-- A chart of a summand, followed by the inclusion, is a chart of the union. -/
theorem push_mem_charts (i : ι)
    {φ : BasicChart ConicallySmoothStructure (X i).toStratifiedSpace} (hφ : φ ∈ (X i).charts) :
    pushChart X i φ ∈ (disjointUnion X).charts := by
  obtain ⟨b, hb, hmem⟩ := exists_mem_sigmaCharts X i hφ
  refine ⟨_, (exists_disjointUnion X).choose_spec hmem, ?_⟩
  dsimp only [BasicChart.mapStr, pushChart, BasicChart.str, BasicChart.link, BasicChart.dim,
    BasicChart.map]
  exact congrArg (fun a => (⟨φ.dim, φ.link, a, fun z => pointMk X i (φ.map z)⟩ :
    BasicChart ConicallySmoothStructure (sigmaStratified X))) hb

/-- The disjoint union is covered by the images of the charts of the summands. -/
theorem exists_pushChart_mem (z : (disjointUnion X).carrier) :
    ∃ (i : ι) (φ : BasicChart ConicallySmoothStructure (X i).toStratifiedSpace),
      φ ∈ (X i).charts ∧ pushChart X i φ ∈ (disjointUnion X).charts ∧
        z ∈ range (pushChart X i φ).map := by
  obtain ⟨i, x⟩ := z
  obtain ⟨φ, hφ, w, rfl⟩ := (X i).str.exists_mem_range_map x
  exact ⟨i, φ, hφ, push_mem_charts X i hφ, w, rfl⟩

end ConicallySmoothStratifiedSpace

end Topology
