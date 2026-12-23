/-
Open subspaces of conically smooth stratified spaces.
-/
import Canon.Lemmas.Topology.Conical.Atlas
import Canon.Lemmas.Topology.Conical.ConstantFamily
import Mathlib.Topology.Compactness.Paracompact

/-!
# Open subspaces of conically smooth stratified spaces

An open subspace with paracompact underlying space has a conically smooth structure through the
charts whose image it contains, and its inclusions are families of open embeddings.  The open
preimage of an open set of real numbers under a continuous function is paracompact.

## Main results

* `Topology.paracompactSpace_preimage`: cozero sets of paracompact Hausdorff spaces are
  paracompact.
* `Topology.ConicallySmoothStratifiedSpace.openSubspace`: an open subspace.
* `Topology.isOpenEmbeddingFamily_of_charts`: an open embedding that takes charts through every
  point to charts is a family of open embeddings.
-/

open Set Filter

noncomputable section

namespace Topology

/-- The preimage of an open set of real numbers under a continuous function on a paracompact
Hausdorff space is paracompact. -/
theorem paracompactSpace_preimage {X : Type} [TopologicalSpace X] [T2Space X] [ParacompactSpace X]
    (f : C(X, ℝ)) {O : Set ℝ} (hO : IsOpen O) : ParacompactSpace (f ⁻¹' O) := by
  classical
  rcases eq_empty_or_nonempty Oᶜ with hne | hne
  · have h : f ⁻¹' O = univ := by rw [compl_empty_iff.1 hne, preimage_univ]
    exact (h ▸ isClosed_univ : IsClosed (f ⁻¹' O)).isClosedEmbedding_subtypeVal.paracompactSpace
  let g : X → ℝ := fun x => Metric.infDist (f x) Oᶜ
  have hg : Continuous g := (Metric.continuous_infDist_pt _).comp f.continuous
  have hpos : ∀ {x}, x ∈ f ⁻¹' O ↔ 0 < g x := fun {x} =>
    (not_iff_comm.1 (Iff.rfl : f x ∈ Oᶜ ↔ f x ∉ O)).symm.trans
      (hO.isClosed_compl.notMem_iff_infDist_pos hne)
  refine ⟨fun α s hs hcov => ?_⟩
  have hs' : ∀ a, IsOpen (Subtype.val '' s a) := fun a =>
    (hO.preimage f.continuous).isOpenMap_subtype_val _ (hs a)
  -- for each `n` refine the cover on the closed part where `1 / (n + 1) ≤ g`
  have href : ∀ n : ℕ, ∃ v : α → Set X, (∀ a, IsOpen (v a)) ∧
      {x | 1 / ((n : ℝ) + 1) ≤ g x} ⊆ ⋃ a, v a ∧ LocallyFinite v ∧
      ∀ a, v a ⊆ Subtype.val '' s a := fun n => by
    refine precise_refinement_set (isClosed_le continuous_const hg) _ hs' fun x hx => ?_
    have hxU : x ∈ f ⁻¹' O :=
      hpos.2 (lt_of_lt_of_le (by positivity) (show 1 / ((n : ℝ) + 1) ≤ g x from hx))
    obtain ⟨a, ha⟩ := mem_iUnion.1 (hcov.symm ▸ mem_univ (⟨x, hxU⟩ : f ⁻¹' O))
    exact mem_iUnion.2 ⟨a, ⟨⟨x, hxU⟩, ha, rfl⟩⟩
  choose v hvo hvc hvf hvs using href
  refine ⟨ℕ × α, fun p => Subtype.val ⁻¹' (v p.1 p.2 ∩ {x | p.1 = 0 ∨ g x < 1 / (p.1 : ℝ)}),
    fun p => ((hvo p.1 p.2).inter ?_).preimage continuous_subtype_val,
    eq_univ_of_forall fun x => ?_, fun x => ?_, fun p => ⟨p.2, ?_⟩⟩
  · rcases Nat.eq_zero_or_pos p.1 with h | h
    · simp [h]
    · simpa [h.ne'] using isOpen_lt hg continuous_const
  · have hgx : 0 < g x.1 := hpos.1 x.2
    have hex : ∃ n : ℕ, 1 / ((n : ℝ) + 1) ≤ g x.1 :=
      (exists_nat_one_div_lt hgx).imp fun n hn => hn.le
    obtain ⟨a, ha⟩ := mem_iUnion.1 (hvc _ (Nat.find_spec hex))
    refine mem_iUnion.2 ⟨(Nat.find hex, a), ha, ?_⟩
    by_contra hc
    simp only [mem_ofPred_eq, not_or, not_lt] at hc
    obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hc.1
    refine Nat.find_min hex (m := m) (hm ▸ Nat.lt_succ_self m) ?_
    have h2 := hc.2
    rw [hm] at h2
    simpa using h2
  · have hgx : 0 < g x.1 := hpos.1 x.2
    obtain ⟨n₀, hn₀⟩ := exists_nat_one_div_lt hgx
    have hW : {y : X | 1 / ((n₀ : ℝ) + 1) < g y} ∈ 𝓝 x.1 :=
      (isOpen_lt continuous_const hg).mem_nhds hn₀
    choose t ht hfin using fun n => hvf n x.1
    refine ⟨Subtype.val ⁻¹' ({y : X | 1 / ((n₀ : ℝ) + 1) < g y} ∩
        ⋂ n ∈ Iic (n₀ + 1), t n), ?_, ?_⟩
    · exact continuous_subtype_val.continuousAt.preimage_mem_nhds (inter_mem hW
        ((biInter_mem (finite_Iic _)).2 fun n _ => ht n))
    · refine ((finite_Iic (n₀ + 1)).biUnion fun n _ => (hfin n).image (Prod.mk n)).subset ?_
      rintro ⟨n, a⟩ ⟨y, ⟨hyv, hyg⟩, hyW, hyt⟩
      have hn : n ≤ n₀ + 1 := by
        rcases hyg with h | h
        · exact (show n = 0 from h).le.trans (Nat.zero_le _)
        · by_contra hlt
          have h1 : (0 : ℝ) < n₀ + 1 := by positivity
          have h2 : (1 : ℝ) / n ≤ 1 / (n₀ + 1) :=
            one_div_le_one_div_of_le h1 (by exact_mod_cast (not_le.1 hlt).le)
          exact absurd (h.trans_le h2) (not_lt.2 (le_of_lt hyW))
      exact mem_iUnion₂.2 ⟨n, hn, a, ⟨y.1, hyv, mem_iInter₂.1 hyt n hn⟩, rfl⟩
  · rintro x ⟨hx, -⟩
    obtain ⟨y, hy, hyx⟩ := hvs p.1 p.2 hx
    exact Subtype.ext hyx ▸ hy

/-- The union of the images of disjoint open embeddings of paracompact spaces is paracompact. -/
theorem paracompactSpace_iUnion_range {ι : Type} {X : ι → Type} [∀ i, TopologicalSpace (X i)]
    [∀ i, ParacompactSpace (X i)] {Y : Type} [TopologicalSpace Y] {f : ∀ i, X i → Y}
    (hf : ∀ i, IsOpenEmbedding (f i))
    (hd : Pairwise (Function.onFun Disjoint fun i => range (f i))) :
    ParacompactSpace (⋃ i, range (f i) : Set Y) := by
  classical
  let e : ∀ i, X i → (⋃ i, range (f i) : Set Y) := fun i x => ⟨f i x, mem_iUnion.2 ⟨i, x, rfl⟩⟩
  have he : ∀ i, IsOpenEmbedding (e i) := fun i =>
    IsOpenEmbedding.of_comp _
      (isOpen_iUnion fun i => (hf i).isOpen_range).isOpenEmbedding_subtypeVal (hf i)
  have hcov : ∀ y, ∃ i x, e i x = y := fun ⟨y, hy⟩ => by
    obtain ⟨i, x, rfl⟩ := mem_iUnion.1 hy
    exact ⟨i, x, rfl⟩
  refine ⟨fun α s hs hu => ?_⟩
  have href := fun i => precise_refinement (fun a => e i ⁻¹' s a)
    (fun a => (hs a).preimage (he i).continuous) (by rw [← preimage_iUnion, hu, preimage_univ])
  choose v hvo hvc hvf hvs using href
  refine ⟨ι × α, fun p => e p.1 '' v p.1 p.2, fun p => (he p.1).isOpenMap _ (hvo p.1 p.2),
    eq_univ_of_forall fun y => ?_, fun y => ?_, fun p => ⟨p.2, ?_⟩⟩
  · obtain ⟨i, x, rfl⟩ := hcov y
    obtain ⟨a, ha⟩ := mem_iUnion.1 ((hvc i).symm ▸ mem_univ x)
    exact mem_iUnion.2 ⟨(i, a), x, ha, rfl⟩
  · obtain ⟨i, x, rfl⟩ := hcov y
    obtain ⟨t, ht, hfin⟩ := hvf i x
    refine ⟨e i '' t, (he i).isOpenMap.image_mem_nhds ht, (hfin.image (Prod.mk i)).subset ?_⟩
    rintro ⟨j, a⟩ ⟨_, ⟨w, hw, rfl⟩, z, hz, hzw⟩
    obtain rfl : j = i := by
      by_contra hne
      exact disjoint_left.1 (hd hne) ⟨w, rfl⟩ ⟨z, congrArg Subtype.val hzw⟩
    obtain rfl := (he j).injective hzw
    exact ⟨a, ⟨z, hw, hz⟩, rfl⟩
  · rintro _ ⟨x, hx, rfl⟩
    exact hvs p.1 p.2 hx

namespace ConicallySmoothStratifiedSpace

variable (X : ConicallySmoothStratifiedSpace) {U : Set X.carrier} (hU : IsOpen U)
  [ParacompactSpace U]

variable (U) in
/-- An open subspace, with the strata it inherits. -/
abbrev restrictStratified : StratifiedSpace.{0} where
  carrier := U
  poset := X.toStratifiedSpace.poset
  strat := X.toStratifiedSpace.strat.comp ⟨Subtype.val, continuous_subtype_val⟩
  continuous_toUpperSet := X.toStratifiedSpace.continuous_toUpperSet.comp continuous_subtype_val

variable (U) in
/-- The charts inside an open subspace. -/
def subspaceCharts :
    Set (BasicChart (ConicalLevel.upTo X.str.1).Str (X.restrictStratified U)) :=
  {φ | (⟨φ.dim, φ.link, φ.str, fun z => (φ.map z).1⟩ :
    BasicChart (ConicalLevel.upTo X.str.1).Str X.toStratifiedSpace) ∈ X.str.2.charts}

include hU in
theorem isPreAtlas_subspaceCharts :
    (ConicalLevel.upTo X.str.1).IsPreAtlas X.str.1 (X.restrictStratified U)
      (X.subspaceCharts U) := by
  have hX := X.str.2.maximal.1
  have he := hU.isOpenEmbedding_subtypeVal
  refine ⟨fun φ hφ => hX.compactSpace _ hφ, fun φ hφ => (hX.rank_lt _ hφ :),
    fun φ hφ => ?_, ?_, fun φ hφ ψ hψ g hg => hX.transition _ hφ _ hψ g
      (funext fun z => congrArg Subtype.val (congrFun hg z))⟩
  · obtain ⟨ho, G, hG, hinj⟩ := hX.isStratifiedOpenEmbedding _ hφ
    refine ⟨IsOpenEmbedding.of_comp φ.map he ho,
      ⟨⟨φ.map, (IsOpenEmbedding.of_comp φ.map he ho).continuous⟩, G.base, fun x => ?_⟩, rfl, hinj⟩
    exact (congrArg X.toStratifiedSpace.strat (congrFun hG x).symm).trans (G.comm x)
  · refine TopologicalSpace.isTopologicalBasis_of_isOpen_of_nhds ?_ fun x u hxu hu => ?_
    · rintro _ ⟨φ, hφ, rfl⟩
      exact (IsOpenEmbedding.of_comp φ.map he
        (hX.isStratifiedOpenEmbedding _ hφ).1).isOpen_range
    · obtain ⟨_, ⟨φ, hφ, rfl⟩, hx, hsub⟩ := hX.isTopologicalBasis.exists_subset_of_mem_open
        (mem_image_of_mem Subtype.val hxu) (he.isOpenMap _ hu)
      have hmem : ∀ z, φ.map z ∈ U := fun z => by
        obtain ⟨y, -, hy⟩ := hsub ⟨z, rfl⟩
        exact hy ▸ y.2
      refine ⟨_, ⟨⟨φ.dim, φ.link, φ.str, fun z => ⟨φ.map z, hmem z⟩⟩, hφ, rfl⟩, ?_, ?_⟩
      · obtain ⟨z, hz⟩ := hx
        exact ⟨z, Subtype.ext hz⟩
      · rintro _ ⟨z, rfl⟩
        obtain ⟨y, hy, hyz⟩ := hsub ⟨z, rfl⟩
        obtain rfl : y = ⟨φ.map z, hmem z⟩ := Subtype.ext hyz
        exact hy

include hU in
theorem exists_openSubspace :
    ∃ A : (ConicalLevel.upTo X.str.1).Atlas X.str.1 (X.restrictStratified U),
      X.subspaceCharts U ⊆ A.charts := by
  refine exists_atlas_superset (X := X.restrictStratified U) (fun n => X.str.2.hasRank n) ?_
    (X.isPreAtlas_subspaceCharts hU)
  exact .of_isOpenEmbedding
    ⟨⟨Subtype.val, continuous_subtype_val⟩, ContinuousMap.id _, fun _ => rfl⟩
    (RelEmbedding.refl _) X.str.2.isCZeroStratified hU.isOpenEmbedding_subtypeVal fun _ => rfl

/-- An open subspace with paracompact underlying space, with a maximal atlas through the charts
inside it. -/
def openSubspace : ConicallySmoothStratifiedSpace :=
  ⟨X.restrictStratified U, X.str.1, (X.exists_openSubspace hU).choose⟩

/-- A point has a chart of an open subspace which is a chart of the whole space, inside any open
set around the point. -/
theorem exists_chart_openSubspace (x : (X.openSubspace hU).carrier) {N : Set U} (hN : IsOpen N)
    (hxN : x ∈ N) :
    ∃ φ ∈ (X.openSubspace hU).charts, x ∈ range φ.map ∧ range φ.map ⊆ N ∧
      (⟨φ.dim, φ.link, φ.str, fun z => (φ.map z).1⟩ :
        BasicChart ConicallySmoothStructure X.toStratifiedSpace) ∈ X.charts := by
  obtain ⟨_, ⟨φ, hφ, rfl⟩, hx, hsub⟩ :=
    (X.isPreAtlas_subspaceCharts hU).isTopologicalBasis.exists_subset_of_mem_open hxN hN
  exact ⟨BasicChart.mapStr (fun _ => ConicalLevel.toStructure X.str.1) φ,
    mem_image_of_mem _ ((X.exists_openSubspace hU).choose_spec hφ), hx, hsub,
    ⟨⟨φ.dim, φ.link, φ.str, fun z => (φ.map z).1⟩, hφ, rfl⟩⟩

/-- A map of a basic into an open subspace which is a chart of the whole space is a chart of the
subspace. -/
theorem mem_charts_openSubspace
    {φ : BasicChart ConicallySmoothStructure (X.restrictStratified U)}
    (h : (⟨φ.dim, φ.link, φ.str, fun z => (φ.map z).1⟩ :
      BasicChart ConicallySmoothStructure X.toStratifiedSpace) ∈ X.charts) :
    φ ∈ (X.openSubspace hU).charts := by
  obtain ⟨n, L, b, m⟩ := φ
  obtain ⟨⟨n', L', a, m'⟩, hψ, e⟩ := h
  dsimp only [BasicChart.dim, BasicChart.link, BasicChart.str, BasicChart.map, BasicChart.mapStr]
    at e
  obtain ⟨rfl, e'⟩ := Sigma.mk.inj e
  obtain ⟨rfl, e''⟩ := Sigma.mk.inj (eq_of_heq e')
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (eq_of_heq e'')
  exact ⟨⟨n', L', a, m⟩, (X.exists_openSubspace hU).choose_spec hψ, rfl⟩

/-- A chart of an open subspace is, followed by the inclusion, a chart of the whole space. -/
theorem val_mem_charts {φ : BasicChart ConicallySmoothStructure (X.restrictStratified U)}
    (hφ : φ ∈ (X.openSubspace hU).charts) :
    (⟨φ.dim, φ.link, φ.str, fun z => (φ.map z).1⟩ :
      BasicChart ConicallySmoothStructure X.toStratifiedSpace) ∈ X.charts := by
  let Y := X.openSubspace hU
  have hφe := Y.str.isOpenEmbedding_map hφ
  refine X.str.mem_charts_of_local _ (Y.str.compactSpace_link hφ) (Y.str.rank_lt_of_mem hφ :) ?_
    fun z => ?_
  · obtain ⟨ho, G, hG, hinj⟩ := Y.str.isStratifiedOpenEmbedding_map hφ
    refine ⟨hU.isOpenEmbedding_subtypeVal.comp ho, ⟨⟨fun z => (φ.map z).1,
      continuous_subtype_val.comp ho.continuous⟩, G.base, fun x => ?_⟩, rfl, hinj⟩
    exact (congrArg (X.restrictStratified U).strat (congrFun hG x).symm).trans (G.comm x)
  · obtain ⟨β, hβ, hxβ, -, hβX⟩ :=
      X.exists_chart_openSubspace hU (φ.map z) isOpen_univ trivial
    have hβe := Y.str.isOpenEmbedding_map hβ
    have : Nonempty (EuclideanSpace ℝ (Fin β.dim) × OpenCone β.link.carrier) :=
      ⟨(0, OpenCone.apex)⟩
    have : Nonempty (EuclideanSpace ℝ (Fin φ.dim) × OpenCone φ.link.carrier) :=
      ⟨(0, OpenCone.apex)⟩
    let W := φ.map ⁻¹' range β.map
    have hw : ∀ y ∈ (fun w => (β.map w).1) ⁻¹' ((fun w => (φ.map w).1) '' W),
        β.map y ∈ range φ.map := fun y ⟨w, _, hwy⟩ => ⟨w, Subtype.ext hwy⟩
    refine ⟨_, hβX, W, Function.invFun β.map ∘ φ.map, Function.invFun φ.map ∘ β.map,
      hβe.isOpen_range.preimage hφe.continuous, hxβ,
      smoothOn_transition Y.str hφ hβ _ W fun w hw' => Function.invFun_eq hw',
      fun w hw' => congrArg Subtype.val (Function.invFun_eq hw'),
      smoothOn_transition Y.str hβ hφ _ _ fun y hy => Function.invFun_eq (hw y hy),
      fun y hy => congrArg Subtype.val (Function.invFun_eq (hw y hy))⟩

/-- A family of open embeddings with values in an open subspace, as one of the subspace. -/
theorem isOpenEmbeddingFamily_codRestrict {W : ConicallySmoothStratifiedSpace} {E : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {f : E × W.carrier → X.carrier}
    (hf : IsOpenEmbeddingFamily E f) (hm : ∀ z, f z ∈ U) :
    IsOpenEmbeddingFamily (Y := X.openSubspace hU) E fun z => (⟨f z, hm z⟩ : U) := by
  obtain ⟨ho, hl, hs, hk⟩ := Supplements.isOpenEmbeddingFamily_iff.1 hf
  refine Supplements.isOpenEmbeddingFamily_iff.2 ⟨IsOpenEmbedding.of_comp _
    (IsOpenEmbedding.id.prodMap hU.isOpenEmbedding_subtypeVal) ho, hl,
    fun φ hφ ψ hψ g hg => ?_, fun k hk' χ hχ φ hφ g hg => ?_⟩
  · have hS : φ.prodMap E ⁻¹' (univ ∩ (fun z => (⟨f z, hm z⟩ : U)) ⁻¹' range ψ.map) =
        φ.prodMap E ⁻¹' (univ ∩ f ⁻¹' range fun y => (ψ.map y).1) := by
      ext z
      exact and_congr_right' ⟨fun ⟨y, hy⟩ => ⟨y, congrArg Subtype.val hy⟩,
        fun ⟨y, hy⟩ => ⟨y, Subtype.ext hy⟩⟩
    refine (hs φ hφ _ (X.val_mem_charts hU hψ) g
      fun z hz => congrArg Subtype.val (hg ?_)).mono hS.le
    exact hS.ge hz
  · classical
    have : Nonempty W.carrier := ⟨φ.map (0, OpenCone.apex)⟩
    let k' : E × X.carrier → W.carrier :=
      fun z => if h : z.2 ∈ U then k (z.1, ⟨z.2, h⟩) else Classical.arbitrary _
    have hk'' : ∀ z, k' (z.1, f z) = z.2 := fun z => (dif_pos (hm z)).trans (hk' z)
    have he : ∀ z, k' ((BasicChart.prodMap (X := X.toStratifiedSpace) E
        ⟨χ.dim, χ.link, χ.str, fun y => (χ.map y).1⟩) z) = k (χ.prodMap E z) :=
      fun z => dif_pos (χ.map (z.1.2, z.2)).2
    have hS : χ.prodMap E ⁻¹' (range (fun z => (z.1, (⟨f z, hm z⟩ : U))) ∩ k ⁻¹' range φ.map) =
        (BasicChart.prodMap (X := X.toStratifiedSpace) E
          ⟨χ.dim, χ.link, χ.str, fun y => (χ.map y).1⟩) ⁻¹'
            (range (fun z => (z.1, f z)) ∩ k' ⁻¹' range φ.map) := by
      ext z
      refine and_congr ⟨fun ⟨w, hw⟩ => ⟨w, Prod.ext (congrArg Prod.fst hw :)
        (congrArg (fun q => (Prod.snd q).1) hw)⟩, fun ⟨w, hw⟩ => ⟨w, Prod.ext
          (congrArg Prod.fst hw :) (Subtype.ext (congrArg Prod.snd hw :))⟩⟩ ?_
      exact iff_of_eq (congrArg (· ∈ range φ.map) (he z).symm)
    refine (hk k' hk'' _ (X.val_mem_charts hU hχ) φ hφ g fun z hz => ?_).mono hS.le
    exact (hg (hS.ge hz)).trans (he z).symm

end ConicallySmoothStratifiedSpace

/-- An open embedding which keeps the strata and takes a chart through every point to a chart is,
as a constant family, a family of open embeddings. -/
theorem isOpenEmbeddingFamily_of_charts {X Y : ConicallySmoothStratifiedSpace} (E : Type)
    [NormedAddCommGroup E] [NormedSpace ℝ E] {f : X.carrier → Y.carrier}
    (F : StratifiedHom X.toStratifiedSpace.strat Y.toStratifiedSpace.strat)
    (hF : ⇑F.toContinuousMap = f) (hopen : IsOpenEmbedding f)
    (hle : ∀ x x', Y.toStratifiedSpace.strat (f x) ≤ Y.toStratifiedSpace.strat (f x') →
      X.toStratifiedSpace.strat x ≤ X.toStratifiedSpace.strat x')
    (h : ∀ x, ∃ φ ∈ X.charts, x ∈ range φ.map ∧
      (⟨φ.dim, φ.link, φ.str, f ∘ φ.map⟩ :
        BasicChart ConicallySmoothStructure Y.toStratifiedSpace) ∈ Y.charts) :
    IsOpenEmbeddingFamily E fun z : E × X.carrier => f z.2 := by
  refine isOpenEmbeddingFamily_const E (isConicallySmoothMap_of_cover F hF fun x => ?_) hopen hle
    fun χ hχ φ' hφ' l hl => ConicalLevel.SmoothOn.of_local fun y hy => ?_
  · obtain ⟨φ, hφ, hx, hψ⟩ := h x
    exact ⟨φ, hφ, _, hψ, hx, id, rfl, smoothOn_id φ.str _ univ⟩
  obtain ⟨w, hw, hwy⟩ := hy
  obtain ⟨φ, hφ, hwφ, hψ⟩ := h w
  have : Nonempty (EuclideanSpace ℝ (Fin φ.dim) × OpenCone φ.link.carrier) :=
    ⟨(0, OpenCone.apex)⟩
  have : Nonempty (EuclideanSpace ℝ (Fin φ'.dim) × OpenCone φ'.link.carrier) :=
    ⟨(0, OpenCone.apex)⟩
  have hχe := Y.str.isOpenEmbedding_map hχ
  refine ⟨χ.map ⁻¹' (f '' range φ.map),
    (hopen.isOpenMap _ (X.str.isOpenEmbedding_map hφ).isOpen_range).preimage hχe.continuous,
    ⟨w, hwφ, hwy⟩, ?_⟩
  have h₁ := smoothOn_transition Y.str hχ hψ (Function.invFun (f ∘ φ.map) ∘ χ.map)
    (χ.map ⁻¹' (f '' range φ'.map) ∩ χ.map ⁻¹' (f '' range φ.map)) fun z hz => by
      obtain ⟨v, ⟨u, rfl⟩, hv⟩ := hz.2
      exact Function.invFun_eq ⟨u, hv⟩
  have h₂ := smoothOn_transition X.str hφ hφ' (Function.invFun φ'.map ∘ φ.map)
    (φ.map ⁻¹' range φ'.map) fun z hz => Function.invFun_eq hz
  have hval : ∀ z ∈ χ.map ⁻¹' (f '' range φ'.map) ∩ χ.map ⁻¹' (f '' range φ.map),
      φ.map (Function.invFun (f ∘ φ.map) (χ.map z)) ∈ range φ'.map ∧
        f (φ.map (Function.invFun (f ∘ φ.map) (χ.map z))) = χ.map z := fun z hz => by
    obtain ⟨v, ⟨u, rfl⟩, hv⟩ := hz.2
    have he : f (φ.map (Function.invFun (f ∘ φ.map) (χ.map z))) = χ.map z :=
      Function.invFun_eq (f := f ∘ φ.map) ⟨u, hv⟩
    obtain ⟨v', hv', hv''⟩ := hz.1
    exact ⟨hopen.injective (he.trans hv''.symm) ▸ hv', he⟩
  refine (h₂.comp h₁ fun z hz => (hval z hz).1).congr fun z hz =>
    (X.str.isOpenEmbedding_map hφ').injective (hopen.injective ((hl hz.1).trans ?_))
  refine ((hval z hz).2.symm.trans (congrArg f ?_))
  exact (Function.invFun_eq (hval z hz).1).symm

end Topology
