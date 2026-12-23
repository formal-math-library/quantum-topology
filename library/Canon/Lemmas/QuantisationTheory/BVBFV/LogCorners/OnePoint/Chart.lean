/-
Charts of the compactified configurations of a closed manifold in tree coordinates.
-/
import Canon.Lemmas.Manifold.SmoothRetraction
import Canon.Lemmas.QuantisationTheory.BVBFV.LogCorners.OnePoint.Limit
import Canon.Lemmas.QuantisationTheory.BVBFV.LogCorners.TreeClusters

/-!
# Tree charts of compactified configurations

For a closed manifold in a Euclidean space a point of the closure of the blown-up configurations
has a tree, charts around its points and, on a neighbourhood, smooth coordinates which are the
tree coordinates of a configuration read in these charts.  Conversely the blow-up of the
configuration with given coordinates extends smoothly to vanishing relative scales.  The
logarithm of the scale of a cluster is a sum of logarithms of relative scales plus a smooth
function, and the logarithm of a relative scale is a difference of those of two clusters plus a
smooth function.

## Main definitions

* `QuantisationTheory.BVBFV.chartImmersion`: the inverse of a chart followed by the embedding.
* `QuantisationTheory.BVBFV.TreeChart`: such a chart.

* `QuantisationTheory.BVBFV.IsAxisAt`: transversality of an axis at a limit of configurations.

## Main results

* `QuantisationTheory.BVBFV.exists_tree`: every limit of configurations has a tree with such axes.
* `QuantisationTheory.BVBFV.exists_treeChart`: such a tree is the tree of a chart.
-/

open Set Function Filter
open scoped Manifold ContDiff Topology
open FieldTheoryResults.BVBFV

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

variable {n m D : ℕ} {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]

/-- The inverse of the chart at `c` followed by the map `ε`. -/
def chartImmersion (ε : N → EuclideanSpace ℝ (Fin D)) (c : N) :
    EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin D) :=
  ε ∘ (extChartAt (𝓡 n) c).symm

/-- A chart of the compactified configurations of `m` points of `N` in `ℝ^D` in tree coordinates. -/
structure TreeChart (ε : N → EuclideanSpace ℝ (Fin D)) (m : ℕ) where
  /-- The tree. -/
  tree : ClusterTree n m
  /-- The centre of the chart at each point. -/
  centre : Fin m → N
  /-- The points of a node share their chart. -/
  centre_eq : ∀ (S : tree.Node), ∀ i ∈ S.1, centre i = centre (tree.lead S)
  /-- The domain. -/
  domain : Set (BlowupSpace D m)
  /-- The domain is open. -/
  isOpen_domain : IsOpen domain
  /-- The coordinates. -/
  toCoords : BlowupSpace D m → Fin m → EuclideanSpace ℝ (Fin n)
  /-- The coordinates are smooth. -/
  contDiffOn_toCoords : ContDiffOn ℝ ∞ toCoords domain
  /-- The range of coordinates. -/
  coords : Set (Fin m → EuclideanSpace ℝ (Fin n))
  /-- It is open. -/
  isOpen_coords : IsOpen coords
  /-- The coordinates lie in it. -/
  mapsTo_toCoords : MapsTo toCoords domain coords
  /-- On configurations they are the tree coordinates in the charts. -/
  toCoords_blowupMap : ∀ y : Fin m → N, Injective y → blowupMap (ε ∘ y) ∈ domain →
    (∀ i, y i ∈ (extChartAt (𝓡 n) (centre i)).source) ∧
      toCoords (blowupMap (ε ∘ y)) =
        tree.coordinates (fun i => extChartAt (𝓡 n) (centre i) (y i)) ∧
      ∀ S, 0 < tree.axisScale (fun i => extChartAt (𝓡 n) (centre i) (y i)) S
  /-- The extended blow-up. -/
  blowup : (Fin m → EuclideanSpace ℝ (Fin n)) → BlowupSpace D m
  /-- It is smooth. -/
  contDiffOn_blowup : ContDiffOn ℝ ∞ blowup coords
  /-- Positions with such coordinates lie in the charts. -/
  position_mem : ∀ q ∈ coords, ∀ i, tree.position q i ∈ (extChartAt (𝓡 n) (centre i)).target
  /-- Positions with such coordinates are distinct for positive relative scales, and their blow-up
  is the extended one. -/
  blowup_eq : ∀ q ∈ coords, (∀ S, 0 < tree.relScale q S) →
    (Injective fun i => chartImmersion ε (centre i) (tree.position q i)) ∧
      blowup q = blowupMap fun i => chartImmersion ε (centre i) (tree.position q i)
  /-- The logarithm of the scale of a cluster. -/
  log_clusterScale : ∀ S : Finset (Fin m), 2 ≤ S.card →
    ∃ (A : Finset tree.Node) (f : (Fin m → EuclideanSpace ℝ (Fin n)) → ℝ),
      ContDiffOn ℝ ∞ f coords ∧ ∀ q ∈ coords, (∀ U, 0 < tree.relScale q U) →
        Real.log (clusterScale (fun i => chartImmersion ε (centre i) (tree.position q i)) S) =
          ∑ U ∈ A, Real.log (tree.relScale q U) + f q
  /-- The logarithm of a relative scale. -/
  log_relScale : ∀ S : tree.Node, ∃ f : BlowupSpace D m → ℝ, ContDiffOn ℝ ∞ f domain ∧
    ∀ y : Fin m → N, Injective y → blowupMap (ε ∘ y) ∈ domain →
      Real.log (tree.relScale (toCoords (blowupMap (ε ∘ y))) S) =
        Real.log (clusterScale (ε ∘ y) S.1) - (match tree.next S with
          | none => 0
          | some U => Real.log (clusterScale (ε ∘ y) U.1)) + f (blowupMap (ε ∘ y))

variable [IsManifold (𝓡 n) ∞ N] [CompactSpace N] [T2Space N]
  {ε : N → EuclideanSpace ℝ (Fin D)}

omit [CompactSpace N] [T2Space N] in
theorem contDiffOn_chartImmersion
    (h₁ : ContMDiff (𝓡 n) 𝓘(ℝ, EuclideanSpace ℝ (Fin D)) ∞ ε) (c : N) :
    ContDiffOn ℝ ∞ (chartImmersion (n := n) ε c) (extChartAt (𝓡 n) c).target :=
  contMDiffOn_iff_contDiffOn.1 (h₁.comp_contMDiffOn (contMDiffOn_extChartAt_symm c))

/-- Near an embedded point there are a smooth left inverse of the immersion and smooth relative
positions in the ambient space and in the chart. -/
theorem exists_localData (h₁ : ContMDiff (𝓡 n) 𝓘(ℝ, EuclideanSpace ℝ (Fin D)) ∞ ε)
    (h₂ : Topology.IsEmbedding ε)
    (h₃ : ∀ y, Injective (mfderiv (𝓡 n) 𝓘(ℝ, EuclideanSpace ℝ (Fin D)) ε y)) (c : N) :
    ∃ (P : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin n))
      (O : Set (EuclideanSpace ℝ (Fin D))) (W : Set (EuclideanSpace ℝ (Fin n)))
      (HP : EuclideanSpace ℝ (Fin D) × ℝ × EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin n))
      (Hg : EuclideanSpace ℝ (Fin n) × ℝ × EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin D)),
      IsOpen O ∧ ε c ∈ O ∧ ContDiffOn ℝ ∞ P O ∧ IsOpen W ∧
      W ⊆ (extChartAt (𝓡 n) c).target ∧ ContDiff ℝ ∞ HP ∧ ContDiff ℝ ∞ Hg ∧
      (∀ y, ε y ∈ O → y ∈ (extChartAt (𝓡 n) c).source ∧ P (ε y) = extChartAt (𝓡 n) c y) ∧
      MapsTo P O W ∧
      (∀ e t v, e ∈ O → e + t • v ∈ O → P (e + t • v) = P e + t • HP (e, t, v)) ∧
      (∀ u t v, u ∈ W → u + t • v ∈ W →
        chartImmersion ε c (u + t • v) = chartImmersion ε c u + t • Hg (u, t, v)) ∧
      (∀ e v, e ∈ O → HP (e, 0, v) = fderiv ℝ P e v) ∧
      ∀ u v, u ∈ W → Hg (u, 0, v) = fderiv ℝ (chartImmersion ε c) u v := by
  have : Nonempty N := ⟨c⟩
  obtain ⟨Ur, r, hUr, hr, hεU, hrε⟩ :=
    Manifold.exists_smooth_retraction_of_embedding h₁ h₂.injective h₃
  obtain ⟨O₁, hO₁, hO₁eq⟩ :=
    h₂.isInducing.isOpen_iff.1 (isOpen_extChartAt_source (I := 𝓡 n) c)
  set P : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin n) := extChartAt (𝓡 n) c ∘ r
  set O₂ := (Ur ∩ r ⁻¹' (extChartAt (𝓡 n) c).source) ∩ O₁
  have hO₂ : IsOpen O₂ :=
    (hr.continuousOn.isOpen_inter_preimage hUr (isOpen_extChartAt_source c)).inter hO₁
  have hcmem : c ∈ (extChartAt (𝓡 n) c).source := mem_extChartAt_source c
  have hcO₂ : ε c ∈ O₂ := ⟨⟨hεU c, by simp [hrε c]⟩, by
    have : c ∈ ε ⁻¹' O₁ := hO₁eq ▸ hcmem
    exact this⟩
  have hP : ContDiffOn ℝ ∞ P O₂ := contMDiffOn_iff_contDiffOn.1
    ((contMDiffOn_extChartAt (x := c)).comp (hr.mono fun _ h => h.1.1) fun e he => by
      simpa [extChartAt_source] using he.1.2)
  obtain ⟨HP, W₁, hHP, hW₁, hcW₁, hP1, hP2⟩ := exists_relativePosition (g := P) (a := ε c)
    (eventually_of_mem (hO₂.mem_nhds hcO₂) fun e he => hP.contDiffAt (hO₂.mem_nhds he))
  have hT : IsOpen (extChartAt (𝓡 n) c).target := isOpen_extChartAt_target c
  obtain ⟨Hg, W₂, hHg, hW₂, hcW₂, hg1, hg2⟩ :=
    exists_relativePosition (g := chartImmersion ε c) (a := extChartAt (𝓡 n) c c)
      (eventually_of_mem (hT.mem_nhds (mem_extChartAt_target c)) fun u hu =>
        (contDiffOn_chartImmersion h₁ c).contDiffAt (hT.mem_nhds hu))
  have hPc : P (ε c) = extChartAt (𝓡 n) c c := by simp [P, hrε c]
  refine ⟨P, (O₂ ∩ W₁) ∩ P ⁻¹' (W₂ ∩ (extChartAt (𝓡 n) c).target),
    W₂ ∩ (extChartAt (𝓡 n) c).target, HP, Hg,
    (hP.continuousOn.mono inter_subset_left).isOpen_inter_preimage (hO₂.inter hW₁)
      (hW₂.inter hT), ⟨⟨hcO₂, hcW₁⟩, ?_⟩, hP.mono fun _ h => h.1.1, hW₂.inter hT,
    inter_subset_right, hHP, hHg, fun y hy => ?_, fun e he => he.2,
    fun e t v he hev => hP1 e t v he.1.2 hev.1.2, fun u t v hu huv => hg1 u t v hu.1 huv.1,
    fun e v he => hP2 e v he.1.2, fun u v hu => hg2 u v hu.1⟩
  · rw [mem_preimage, hPc]
    exact ⟨hcW₂, mem_extChartAt_target c⟩
  · have h : y ∈ ε ⁻¹' O₁ := hy.1.1.2
    rw [hO₁eq] at h
    exact ⟨h, by simp [P, hrε y]⟩

/-- The factor between relative and normalised positions is smooth. -/
theorem contDiff_clusterPairing {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : E → Fin m → EuclideanSpace ℝ (Fin D)} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (S : Finset (Fin m)) : ContDiff ℝ ∞ fun z => clusterPairing (f z) (g z) S := by
  refine ContDiff.sum fun i _ => ContDiff.inner ℝ ?_ (contDiff_pi.1 hg i)
  unfold centredPositions
  split_ifs
  · exact (contDiff_pi.1 hf i).sub
      ((ContDiff.sum fun j _ => contDiff_pi.1 hf j).const_smul _)
  · exact contDiff_const

/-- Two maps which are continuous on an open set and agree on configurations in it agree at
their limits. -/
theorem eq_of_mem_closure_image {α β X : Type*} [TopologicalSpace α] [TopologicalSpace β]
    [T2Space β] {b : X → α} {s : Set X} {z₀ : α} (hz₀ : z₀ ∈ closure (b '' s)) {V : Set α}
    (hV : IsOpen V) (hzV : z₀ ∈ V) {F G : α → β} (hF : ContinuousOn F V) (hG : ContinuousOn G V)
    (h : ∀ y ∈ s, b y ∈ V → F (b y) = G (b y)) : F z₀ = G z₀ := by
  have := mem_closure_iff_nhdsWithin_neBot.1 hz₀
  refine tendsto_nhds_unique_of_eventuallyEq
    ((hF.continuousAt (hV.mem_nhds hzV)).mono_left (nhdsWithin_le_nhds (s := b '' s)))
    ((hG.continuousAt (hV.mem_nhds hzV)).mono_left nhdsWithin_le_nhds) ?_
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (hV.mem_nhds hzV)] with z hz hzV'
  obtain ⟨y, hy, rfl⟩ := hz
  exact h y hy hzV'

/-- If each point of a set of two or more shares with a given one a node in a family, the set lies
in one of these nodes. -/
theorem ClusterTree.exists_superset (T : ClusterTree n m) {S : Finset (Fin m)} (hS : 2 ≤ S.card)
    {p : T.Node → Prop} (h : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → ∃ U, p U ∧ i ∈ U.1 ∧ j ∈ U.1) :
    ∃ U, p U ∧ S ⊆ U.1 := by
  classical
  obtain ⟨i, hi, k, hk, hne⟩ := Finset.one_lt_card.1 hS
  obtain ⟨U₁, hU₁, hiU₁, -⟩ := h i hi k hk hne
  obtain ⟨V, hV, hmax⟩ := Finset.exists_max_image
    (Finset.univ.filter fun V : T.Node => i ∈ V.1 ∧ p V) (fun V => V.1.card)
    ⟨U₁, Finset.mem_filter.2 ⟨Finset.mem_univ _, hiU₁, hU₁⟩⟩
  obtain ⟨hiV, hpV⟩ := (Finset.mem_filter.1 hV).2
  refine ⟨V, hpV, fun j hj => ?_⟩
  by_cases hji : j = i
  · exact hji ▸ hiV
  · obtain ⟨U, hU, hiU, hjU⟩ := h i hi j hj (Ne.symm hji)
    rcases T.laminar U.1 U.2 V.1 V.2 with hs | hs | hs
    · exact hs hjU
    · rwa [Finset.eq_of_subset_of_card_le hs
        (hmax U (Finset.mem_filter.2 ⟨Finset.mem_univ _, hiU, hU⟩))]
    · exact absurd hiV (Finset.disjoint_left.1 hs hiU)

/-- The factor read from a configuration is the scale of the cluster. -/
theorem clusterPairing_blowupMap {x : Fin m → EuclideanSpace ℝ (Fin D)} (hx : Injective x)
    {S : Finset (Fin m)} (hS : 1 < S.card) :
    clusterPairing (blowupMap x).1 ((blowupMap x).2 S) S = clusterScale x S := by
  have hne := (clusterScale_pos hS hx).ne'
  have hsq : ∑ i, ‖centredPositions x S i‖ ^ 2 = clusterScale x S ^ 2 := by
    simp [clusterScale, Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg _)]
  simp only [clusterPairing, blowupMap, inner_smul_right, ← Finset.mul_sum,
    real_inner_self_eq_norm_sq, hsq]
  field_simp

/-- A point of a cluster is another one moved by the scale times the difference of their
normalised positions. -/
theorem add_smul_sub_blowupMap_snd {x : Fin m → EuclideanSpace ℝ (Fin D)} (hx : Injective x)
    {S : Finset (Fin m)} (hS : 1 < S.card) {l i : Fin m} (hl : l ∈ S) (hi : i ∈ S) :
    x l + clusterScale x S • ((blowupMap x).2 S i - (blowupMap x).2 S l) = x i := by
  simp only [blowupMap, ← smul_sub, smul_smul,
    mul_inv_cancel₀ (clusterScale_pos hS hx).ne', one_smul, centredPositions_sub _ hi hl]
  abel

omit [CompactSpace N] [T2Space N] in
/-- A left inverse of the immersion has as derivative a left inverse of the derivative. -/
theorem fderiv_apply_fderiv_chartImmersion
    (h₁ : ContMDiff (𝓡 n) 𝓘(ℝ, EuclideanSpace ℝ (Fin D)) ∞ ε) (c : N)
    {P : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin n)}
    {O : Set (EuclideanSpace ℝ (Fin D))} (hO : IsOpen O) (hcO : ε c ∈ O)
    (hP : ContDiffOn ℝ ∞ P O)
    (hPε : ∀ y, ε y ∈ O → y ∈ (extChartAt (𝓡 n) c).source ∧ P (ε y) = extChartAt (𝓡 n) c y)
    (w : EuclideanSpace ℝ (Fin n)) :
    fderiv ℝ P (ε c) (fderiv ℝ (chartImmersion ε c) (extChartAt (𝓡 n) c c) w) = w := by
  set u₀ := extChartAt (𝓡 n) c c
  have hT : IsOpen (extChartAt (𝓡 n) c).target := isOpen_extChartAt_target c
  have hg : ContDiffAt ℝ ∞ (chartImmersion (n := n) ε c) u₀ :=
    (contDiffOn_chartImmersion h₁ c).contDiffAt (hT.mem_nhds (mem_extChartAt_target c))
  have hgc : chartImmersion (n := n) ε c u₀ = ε c := by simp [chartImmersion, u₀]
  have hev : P ∘ chartImmersion ε c =ᶠ[𝓝 u₀] id := by
    filter_upwards [hT.mem_nhds (mem_extChartAt_target c),
      hg.continuousAt.preimage_mem_nhds (hgc.symm ▸ hO.mem_nhds hcO)] with u hu huO
    show P (ε ((extChartAt (𝓡 n) c).symm u)) = u
    rw [(hPε _ huO).2, (extChartAt (𝓡 n) c).right_inv hu]
  have h := fderiv_comp u₀ ((hgc.symm ▸ (hP.contDiffAt (hO.mem_nhds hcO)).differentiableAt
    (by simp) : DifferentiableAt ℝ P (chartImmersion ε c u₀))) (hg.differentiableAt (by simp))
  rw [hev.fderiv_eq, fderiv_id, hgc] at h
  exact (DFunLike.congr_fun h w).symm

/-- **Normalised positions in a node are tangent**: their differences are derivatives of the
immersion at the position of the node. -/
theorem exists_fderiv_chartImmersion_eq (h₁ : ContMDiff (𝓡 n) 𝓘(ℝ, EuclideanSpace ℝ (Fin D)) ∞ ε)
    (h₂ : Topology.IsEmbedding ε)
    (h₃ : ∀ y, Injective (mfderiv (𝓡 n) 𝓘(ℝ, EuclideanSpace ℝ (Fin D)) ε y))
    {z₀ : BlowupSpace D m}
    (hz₀ : z₀ ∈ closure ((fun y => blowupMap (ε ∘ y)) '' {y : Fin m → N | Injective y}))
    {S : Finset (Fin m)} (hS : IsNodeAt z₀ S) {c : N} {l i : Fin m} (hl : l ∈ S) (hi : i ∈ S)
    (hc : ε c = z₀.1 l) :
    ∃ w, fderiv ℝ (chartImmersion ε c) (extChartAt (𝓡 n) c c) w = z₀.2 S i - z₀.2 S l := by
  obtain ⟨P, O, W, HP, Hg, hO, hcO, hP, -, -, hHP, hHg, hPε, hPW, hP1, hg1, hP2, hg2⟩ :=
    exists_localData h₁ h₂ h₃ c
  refine ⟨fderiv ℝ P (ε c) (z₀.2 S i - z₀.2 S l), ?_⟩
  set rel : BlowupSpace D m → EuclideanSpace ℝ (Fin n) := fun z =>
    HP (z.1 l, clusterPairing z.1 (z.2 S) S, z.2 S i - z.2 S l)
  set V : Set (BlowupSpace D m) := {z | z.1 l ∈ O} ∩ {z | z.1 i ∈ O}
  have hV : IsOpen V := (hO.preimage ((continuous_apply l).comp continuous_fst)).inter
    (hO.preimage ((continuous_apply i).comp continuous_fst))
  have hzV : z₀ ∈ V := ⟨show z₀.1 l ∈ O from hc ▸ hcO,
    show z₀.1 i ∈ O by rw [hS.2.1 i hi l hl, ← hc]; exact hcO⟩
  have hr : Continuous fun z : BlowupSpace D m => clusterPairing z.1 (z.2 S) S :=
    continuous_clusterPairing continuous_fst (by fun_prop) S
  have hr0 : clusterPairing z₀.1 (z₀.2 S) S = 0 := by
    refine Finset.sum_eq_zero fun j _ => ?_
    by_cases hj : j ∈ S
    · rw [centredPositions, if_pos hj, Finset.sum_congr rfl fun k hk => hS.2.1 k hk j hj,
        Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul,
        inv_mul_cancel₀ (Nat.cast_ne_zero.2 (by have := hS.1; omega)), one_smul, sub_self,
        inner_zero_left]
    · simp [centredPositions, hj]
  have hPc : P (ε c) = extChartAt (𝓡 n) c c := (hPε c hcO).2
  have key := eq_of_mem_closure_image (b := fun y => blowupMap (ε ∘ y)) hz₀ hV hzV
    (F := fun z => z.2 S i - z.2 S l)
    (G := fun z => Hg (P (z.1 l), clusterPairing z.1 (z.2 S) S, rel z))
    (Continuous.continuousOn (by fun_prop))
    (hHg.continuous.comp_continuousOn
      ((hP.continuousOn.comp ((continuous_apply l).comp continuous_fst).continuousOn
        fun z hz => hz.1).prodMk (hr.continuousOn.prodMk (hHP.continuous.comp
          (((continuous_apply l).comp continuous_fst).prodMk
            (hr.prodMk (by fun_prop)))).continuousOn)))
    fun y hy hyV => ?_
  · rw [← hP2 _ _ hcO, ← hPc, ← hg2 _ _ (hPW hcO), hc]
    simpa only [rel, hr0] using key.symm
  · have hl' : ε (y l) ∈ O := hyV.1
    have hi' : ε (y i) ∈ O := hyV.2
    have hx : Injective (ε ∘ y) := h₂.injective.comp hy
    obtain ⟨hysl, hPl⟩ := hPε (y l) hl'
    obtain ⟨hysi, hPi⟩ := hPε (y i) hi'
    have hsplit : ε (y l) + clusterScale (ε ∘ y) S • _ = ε (y i) :=
      add_smul_sub_blowupMap_snd hx hS.1 hl hi
    have hd := hP1 (ε (y l)) (clusterScale (ε ∘ y) S) _ hl' (by rw [hsplit]; exact hi')
    rw [hsplit] at hd
    have hg := hg1 _ (clusterScale (ε ∘ y) S) (rel (blowupMap (ε ∘ y))) (hPW hl')
      (by simp only [rel, clusterPairing_blowupMap hx hS.1]; exact hd ▸ hPW hi')
    simp only [rel, clusterPairing_blowupMap hx hS.1] at hg ⊢
    show _ = Hg (P (ε (y l)), _, _)
    refine smul_right_injective _ (clusterScale_pos hS.1 hx).ne' ?_
    show clusterScale (ε ∘ y) S • _ = clusterScale (ε ∘ y) S • _
    rw [← add_right_inj (ε (y l)), hsplit]
    change chartImmersion ε c (P (ε (y l)) + clusterScale (ε ∘ y) S •
      HP (ε (y l), clusterScale (ε ∘ y) S, _)) = _ at hg
    erw [← hd, hPi, hPl] at hg
    simp only [chartImmersion, comp_apply, (extChartAt (𝓡 n) c).left_inv hysi,
      (extChartAt (𝓡 n) c).left_inv hysl] at hg
    rw [hPl]
    exact hg

/-- The axis of the node `S` of a tree is transversal at `z`: the difference of the normalised
positions of its point and the leader is the derivative of the immersion at `c` of a vector whose
component of the axis has the sign of the axis. -/
def IsAxisAt (ε : N → EuclideanSpace ℝ (Fin D)) (c : N) (z : BlowupSpace D m)
    (T : ClusterTree n m) (S : T.Node) : Prop :=
  ∃ w, fderiv ℝ (chartImmersion ε c) (extChartAt (𝓡 n) c c) w =
      z.2 S.1 (T.axisPoint S) - z.2 S.1 (T.lead S) ∧ 0 < T.axisSign S * w (T.axisComp S)

/-- **Trees at limits of configurations**: every point of the closure of the blown-up
configurations has a tree with transversal axes, whose points are least possible. -/
theorem exists_tree (h₁ : ContMDiff (𝓡 n) 𝓘(ℝ, EuclideanSpace ℝ (Fin D)) ∞ ε)
    (h₂ : Topology.IsEmbedding ε)
    (h₃ : ∀ y, Injective (mfderiv (𝓡 n) 𝓘(ℝ, EuclideanSpace ℝ (Fin D)) ε y))
    {z₀ : BlowupSpace D m}
    (hz₀ : z₀ ∈ closure ((fun y => blowupMap (ε ∘ y)) '' {y : Fin m → N | Injective y}))
    {c : Fin m → N} (hc : ∀ i, ε (c i) = z₀.1 i) :
    ∃ T : ClusterTree n m, (∀ S, S ∈ T.nodes ↔ IsNodeAt z₀ S) ∧
      (∀ S : T.Node, IsAxisAt ε (c (T.lead S)) z₀ T S) ∧
      ∀ S : T.Node, ∀ i ∈ S.1, i < T.axisPoint S → z₀.2 S.1 i = z₀.2 S.1 (T.lead S) := by
  choose P O W HP Hg hO hcO hP hW hWT hHP hHg hPε hPW hP1 hg1 hP2 hg2 using
    exists_localData h₁ h₂ h₃
  have hlim : IsBlowupLimit z₀ := isBlowupLimit_of_mem_closure (closure_mono (by
    rintro _ ⟨y, hy, rfl⟩
    exact ⟨ε ∘ y, h₂.injective.comp hy, rfl⟩) hz₀)
  set L : Fin m → EuclideanSpace ℝ (Fin D) →L[ℝ] EuclideanSpace ℝ (Fin n) := fun l =>
    fderiv ℝ (P (c l)) (ε (c l))
  have key : ∀ S, IsNodeAt z₀ S → ∀ l ∈ S, ∀ i ∈ S,
      fderiv ℝ (chartImmersion ε (c l)) (extChartAt (𝓡 n) (c l) (c l))
        (L l (z₀.2 S i - z₀.2 S l)) = z₀.2 S i - z₀.2 S l := by
    intro S hS l hl i hi
    obtain ⟨w, hw⟩ := exists_fderiv_chartImmersion_eq h₁ h₂ h₃ hz₀ hS hl hi (hc l)
    rw [← hw, fderiv_apply_fderiv_chartImmersion h₁ _ (hO _) (hcO _) (hP _) (hPε _)]
  obtain ⟨T, hnodes, -, -, -, haxis, hsign⟩ := hlim.exists_clusterTree L
    fun S hS l hl i hi hne h => hne (sub_eq_zero.1 (by rw [← key S hS l hl i hi, h, map_zero]))
  exact ⟨T, hnodes, fun S => ⟨_, key _ ((hnodes _).1 S.2) _ (T.lead_mem S) _ (T.axisPoint_mem S),
    hsign S⟩, haxis⟩

/-- **Charts at limits of configurations.** A tree of the nodes at a point of the closure of the
blown-up configurations of a closed manifold in a Euclidean space, with transversal axes, is the
tree of a chart around the point, in charts of the manifold centred at its positions. -/
theorem exists_treeChart (h₁ : ContMDiff (𝓡 n) 𝓘(ℝ, EuclideanSpace ℝ (Fin D)) ∞ ε)
    (h₂ : Topology.IsEmbedding ε)
    (h₃ : ∀ y, Injective (mfderiv (𝓡 n) 𝓘(ℝ, EuclideanSpace ℝ (Fin D)) ε y))
    {z₀ : BlowupSpace D m}
    (hz₀ : z₀ ∈ closure ((fun y => blowupMap (ε ∘ y)) '' {y : Fin m → N | Injective y}))
    {c : Fin m → N} (hcz : ∀ i, ε (c i) = z₀.1 i) (T : ClusterTree n m)
    (hnodes : ∀ S, S ∈ T.nodes ↔ IsNodeAt z₀ S)
    (haxes : ∀ S : T.Node, IsAxisAt ε (c (T.lead S)) z₀ T S) :
    ∃ C : TreeChart (n := n) ε m, z₀ ∈ C.domain ∧ C.tree = T ∧ C.centre = c := by
  classical
  choose P O W HP Hg hO hcO hP hW hWT hHP hHg hPε hPW hP1 hg1 hP2 hg2 using
    exists_localData h₁ h₂ h₃
  have hlim : IsBlowupLimit z₀ := isBlowupLimit_of_mem_closure (closure_mono (by
    rintro _ ⟨y, hy, rfl⟩
    exact ⟨ε ∘ y, h₂.injective.comp hy, rfl⟩) hz₀)
  -- factors, and relative positions in the charts as functions of the blown-up configuration
  set rS : Finset (Fin m) → BlowupSpace D m → ℝ := fun S z =>
    clusterPairing z.1 (z.2 S) S with hrS
  set rel : Finset (Fin m) → Fin m → Fin m → BlowupSpace D m → EuclideanSpace ℝ (Fin n) :=
    fun S l i z => HP (c l) (z.1 l, rS S z, z.2 S i - z.2 S l) with hrel
  set O' : Set (BlowupSpace D m) := ⋂ i, (fun z => z.1 i) ⁻¹' O (c i) with hO'def
  have hO' : IsOpen O' := isOpen_iInter_of_finite fun i =>
    (hO (c i)).preimage ((continuous_apply i).comp continuous_fst)
  have hz₀O' : z₀ ∈ O' := mem_iInter.2 fun i => by
    show z₀.1 i ∈ O (c i)
    exact hcz i ▸ hcO (c i)
  have hrS' : ∀ S, ContDiff ℝ ∞ (rS S) := fun S =>
    contDiff_clusterPairing contDiff_fst (by fun_prop) S
  have hrel' : ∀ S l i, ContDiff ℝ ∞ (rel S l i) := fun S l i =>
    (hHP (c l)).comp ((show ContDiff ℝ ∞ fun z : BlowupSpace D m => z.1 l by fun_prop).prodMk
      ((hrS' S).prodMk (by fun_prop)))
  -- identities on configurations
  have hpair : ∀ (y : Fin m → N) (S : Finset (Fin m)), Injective y → 1 < S.card →
      rS S (blowupMap (ε ∘ y)) = clusterScale (ε ∘ y) S := fun y S hy hS =>
    clusterPairing_blowupMap (h₂.injective.comp hy) hS
  have hsplit : ∀ (y : Fin m → N) (S : Finset (Fin m)) (l i : Fin m), Injective y → 1 < S.card →
      l ∈ S → i ∈ S → ε (y l) + clusterScale (ε ∘ y) S •
        ((blowupMap (ε ∘ y)).2 S i - (blowupMap (ε ∘ y)).2 S l) = ε (y i) :=
    fun y S l i hy hS hl hi => add_smul_sub_blowupMap_snd (h₂.injective.comp hy) hS hl hi
  have hrelblow : ∀ (y : Fin m → N) (S : Finset (Fin m)) (l i : Fin m), Injective y →
      blowupMap (ε ∘ y) ∈ O' → 1 < S.card → l ∈ S → i ∈ S → c i = c l →
      extChartAt (𝓡 n) (c i) (y i) - extChartAt (𝓡 n) (c l) (y l) =
        clusterScale (ε ∘ y) S • rel S l i (blowupMap (ε ∘ y)) := by
    intro y S l i hy hyO hS hl hi hcil
    have hl' : ε (y l) ∈ O (c l) := mem_iInter.1 hyO l
    have hi' : ε (y i) ∈ O (c l) := hcil ▸ mem_iInter.1 hyO i
    rw [hcil, ← (hPε (c l) (y i) hi').2, ← (hPε (c l) (y l) hl').2,
      ← hsplit y S l i hy hS hl hi,
      hP1 (c l) (ε (y l)) (clusterScale (ε ∘ y) S) _ hl'
        (by rw [hsplit y S l i hy hS hl hi]; exact hi'),
      add_sub_cancel_left, hrel]
    simp only [hpair y S hy hS]
    rfl
  have hnodec : ∀ S, IsNodeAt z₀ S → ∀ i ∈ S, ∀ l ∈ S, c i = c l := fun S hS i hi l hl =>
    h₂.injective (by rw [hcz, hcz, hS.2.1 i hi l hl])
  have hr0 : ∀ S, IsNodeAt z₀ S → rS S z₀ = 0 := by
    intro S hS
    simp only [hrS, clusterPairing]
    refine Finset.sum_eq_zero fun i _ => ?_
    by_cases hi : i ∈ S
    · rw [centredPositions, if_pos hi, Finset.sum_congr rfl fun j hj => hS.2.1 j hj i hi,
        Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul,
        inv_mul_cancel₀ (Nat.cast_ne_zero.2 (by have := hS.1; omega)), one_smul, sub_self,
        inner_zero_left]
    · simp [centredPositions, hi]
  set L : Fin m → EuclideanSpace ℝ (Fin D) →L[ℝ] EuclideanSpace ℝ (Fin n) := fun l =>
    fderiv ℝ (P (c l)) (ε (c l)) with hL
  have hleft : ∀ l w, L l (fderiv ℝ (chartImmersion ε (c l)) (extChartAt (𝓡 n) (c l) (c l)) w) = w :=
    fun l w => fderiv_apply_fderiv_chartImmersion h₁ _ (hO _) (hcO _) (hP _) (hPε _) w
  have htangent : ∀ S, IsNodeAt z₀ S → ∀ l ∈ S, ∀ i ∈ S, z₀.2 S i - z₀.2 S l =
      fderiv ℝ (chartImmersion ε (c l)) (P (c l) (ε (c l)))
        (fderiv ℝ (P (c l)) (ε (c l)) (z₀.2 S i - z₀.2 S l)) := by
    intro S hS l hl i hi
    obtain ⟨w, hw⟩ := exists_fderiv_chartImmersion_eq h₁ h₂ h₃ hz₀ hS hl hi (hcz l)
    rw [(hPε (c l) (c l) (hcO _)).2, ← hw]
    exact congrArg _ (hleft l w).symm
  have hsign : ∀ S : T.Node, 0 < T.axisSign S *
      L (T.lead S) (z₀.2 S.1 (T.axisPoint S) - z₀.2 S.1 (T.lead S)) (T.axisComp S) := fun S => by
    obtain ⟨w, hw, hpos⟩ := haxes S
    rwa [← hw, hleft]
  have hnode : ∀ S : T.Node, IsNodeAt z₀ S.1 := fun S => (hnodes S.1).1 S.2
  have hcnode : ∀ S : T.Node, ∀ i ∈ S.1, c i = c (T.lead S) := fun S i hi =>
    hnodec _ (hnode S) i hi _ (T.lead_mem S)
  have hrel0 : ∀ S : T.Node, ∀ i, rel S.1 (T.lead S) i z₀ =
      L (T.lead S) (z₀.2 S.1 i - z₀.2 S.1 (T.lead S)) := fun S i => by
    simp only [hrel, hL, hr0 _ (hnode S)]
    rw [← hcz (T.lead S)]
    exact hP2 _ _ _ (hcO _)
  -- the axis function and the coordinates
  set ax : T.Node → BlowupSpace D m → ℝ := fun S z =>
    T.axisSign S * rel S.1 (T.lead S) (T.axisPoint S) z (T.axisComp S) with hax
  have hax' : ∀ S, ContDiff ℝ ∞ (ax S) := fun S => contDiff_const.mul
    (contDiff_euclidean.1 (hrel' S.1 (T.lead S) (T.axisPoint S)) (T.axisComp S))
  set relT : T.Node → BlowupSpace D m → ℝ := fun S z => match T.next S with
    | none => ax S z * rS S.1 z
    | some U => ax S z / ax U z * clusterPairing (z.2 U.1) (z.2 S.1) S.1 with hrelT
  set φ : BlowupSpace D m → Fin m → EuclideanSpace ℝ (Fin n) := fun z i => match T.parent i with
    | none => P (c i) (z.1 i)
    | some S =>
      let u := (ax S z)⁻¹ • rel S.1 (T.lead S) i z
      if i = T.axisPoint S then
        u + (relT S z - u (T.axisComp S)) • EuclideanSpace.single (T.axisComp S) 1
      else u with hφ
  set U₀ : Set (BlowupSpace D m) := O' ∩ ⋂ S : T.Node, {z | 0 < ax S z} with hU₀
  have hU₀o : IsOpen U₀ :=
    hO'.inter (isOpen_iInter_of_finite fun S => isOpen_lt continuous_const (hax' S).continuous)
  have hz₀U : z₀ ∈ U₀ := ⟨hz₀O', mem_iInter.2 fun S => by
    show 0 < ax S z₀
    simp only [hax, hrel0]
    exact hsign S⟩
  have haxpos : ∀ z ∈ U₀, ∀ S, 0 < ax S z := fun z hz S => mem_iInter.1 hz.2 S
  have hpairing : ∀ S U : Finset (Fin m),
      ContDiff ℝ ∞ fun z : BlowupSpace D m => clusterPairing (z.2 U) (z.2 S) S := fun S U =>
    contDiff_clusterPairing (by fun_prop) (by fun_prop) S
  have hrelT' : ∀ S, ContDiffOn ℝ ∞ (relT S) U₀ := fun S => by
    simp only [hrelT]
    rcases T.next S with _ | U
    · exact ((hax' S).mul (hrS' S.1)).contDiffOn
    · exact ((hax' S).contDiffOn.div (hax' U).contDiffOn fun z hz => (haxpos z hz U).ne').mul
        (hpairing S.1 U.1).contDiffOn
  have hφ' : ContDiffOn ℝ ∞ φ U₀ := by
    refine contDiffOn_pi.2 fun i => ?_
    simp only [hφ]
    rcases T.parent i with _ | S
    · exact (hP (c i)).comp (show ContDiff ℝ ∞ fun z : BlowupSpace D m => z.1 i by fun_prop).contDiffOn
        fun z hz => mem_iInter.1 hz.1 i
    · have hu : ContDiffOn ℝ ∞ (fun z => (ax S z)⁻¹ • rel S.1 (T.lead S) i z) U₀ :=
        ((hax' S).contDiffOn.inv fun z hz => (haxpos z hz S).ne').smul (hrel' _ _ _).contDiffOn
      dsimp only
      split_ifs
      · exact hu.add (((hrelT' S).sub
          ((EuclideanSpace.proj (T.axisComp S)).contDiff.comp_contDiffOn hu)).smul contDiffOn_const)
      · exact hu
  have hblow : ∀ y : Fin m → N, Injective y → blowupMap (ε ∘ y) ∈ U₀ →
      (∀ i, y i ∈ (extChartAt (𝓡 n) (c i)).source) ∧
      φ (blowupMap (ε ∘ y)) = T.coordinates (fun i => extChartAt (𝓡 n) (c i) (y i)) ∧
      (∀ S, T.axisScale (fun i => extChartAt (𝓡 n) (c i) (y i)) S =
        clusterScale (ε ∘ y) S.1 * ax S (blowupMap (ε ∘ y))) ∧
      (∀ i, P (c i) (ε (y i)) = extChartAt (𝓡 n) (c i) (y i)) ∧
      ∀ S U, T.next S = some U → clusterPairing ((blowupMap (ε ∘ y)).2 U.1)
        ((blowupMap (ε ∘ y)).2 S.1) S.1 = clusterScale (ε ∘ y) S.1 / clusterScale (ε ∘ y) U.1 := by
    intro y hy hyU
    set x := fun i => extChartAt (𝓡 n) (c i) (y i)
    have hsub : ∀ S : T.Node, ∀ i ∈ S.1, x i - x (T.lead S) =
        clusterScale (ε ∘ y) S.1 • rel S.1 (T.lead S) i (blowupMap (ε ∘ y)) := fun S i hi =>
      hrelblow y S.1 _ i hy hyU.1 (T.one_lt_card _ S.2) (T.lead_mem S) hi (hcnode S i hi)
    have hscale : ∀ S, T.axisScale x S = clusterScale (ε ∘ y) S.1 * ax S (blowupMap (ε ∘ y)) := by
      intro S
      rw [ClusterTree.axisScale, ← PiLp.sub_apply, hsub S _ (T.axisPoint_mem S), PiLp.smul_apply,
        smul_eq_mul, hax]
      ring
    have hρ : ∀ S U, T.next S = some U → clusterPairing ((blowupMap (ε ∘ y)).2 U.1)
        ((blowupMap (ε ∘ y)).2 S.1) S.1 =
          clusterScale (ε ∘ y) S.1 / clusterScale (ε ∘ y) U.1 := by
      intro S U hn
      obtain ⟨hnone, -⟩ | ⟨U', hn', hSU, -⟩ := ClusterTree.next_spec S
      · simp [hn] at hnone
      obtain rfl : U' = U := Option.some.inj (hn'.symm.trans hn)
      have hne := (clusterScale_pos (T.one_lt_card _ S.2) (h₂.injective.comp hy)).ne'
      have hcent : ∀ i, centredPositions ((blowupMap (ε ∘ y)).2 U'.1) S.1 i =
          (clusterScale (ε ∘ y) U'.1)⁻¹ • centredPositions (ε ∘ y) S.1 i := fun i =>
        centredPositions_smul_of_subset _ _ ⟨_, T.lead_mem S⟩ hSU.subset i
      have hsq : ∑ i, ‖centredPositions (ε ∘ y) S.1 i‖ ^ 2 = clusterScale (ε ∘ y) S.1 ^ 2 := by
        simp [clusterScale, Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg _)]
      simp only [clusterPairing, hcent]
      simp only [blowupMap, inner_smul_right, inner_smul_left, RCLike.conj_to_real,
        ← Finset.mul_sum, real_inner_self_eq_norm_sq, hsq]
      field_simp
    refine ⟨fun i => (hPε _ _ (mem_iInter.1 hyU.1 i)).1, ?_, hscale,
      fun i => (hPε _ _ (mem_iInter.1 hyU.1 i)).2, hρ⟩
    funext i
    simp only [hφ, ClusterTree.coordinates]
    rcases hp : T.parent i with _ | S
    · exact (hPε _ _ (mem_iInter.1 hyU.1 i)).2
    · have hne : ∀ U : T.Node, clusterScale (ε ∘ y) U.1 ≠ 0 := fun U =>
        (clusterScale_pos (T.one_lt_card _ U.2) (h₂.injective.comp hy)).ne'
      have hu : (T.axisScale x S)⁻¹ • (x i - x (T.lead S)) =
          (ax S (blowupMap (ε ∘ y)))⁻¹ • rel S.1 (T.lead S) i (blowupMap (ε ∘ y)) := by
        rw [hsub S i (ClusterTree.parent_eq_some.1 hp).1, hscale, smul_smul, mul_inv_rev,
          mul_assoc, inv_mul_cancel₀ (hne S), mul_one]
      have ht : T.axisRelScale x S = relT S (blowupMap (ε ∘ y)) := by
        simp only [ClusterTree.axisRelScale, hrelT]
        rcases hn : T.next S with _ | U
        · simp only [hscale, hpair y S.1 hy (T.one_lt_card _ S.2)]
          ring
        · simp only [hscale, hρ S U hn]
          field_simp
      simp only [hu, ht]
  -- the least node containing a cluster
  have hlca : ∀ S : Finset (Fin m), ∃ o : Option T.Node, match o with
      | none => ∀ U : T.Node, ¬ S ⊆ U.1
      | some U => S ⊆ U.1 ∧ ∀ U' : T.Node, S ⊆ U'.1 → U.1.card ≤ U'.1.card := by
    intro S
    by_cases h : (Finset.univ.filter fun U : T.Node => S ⊆ U.1).Nonempty
    · obtain ⟨U, hU, hmin⟩ := Finset.exists_min_image _ (fun U => U.1.card) h
      exact ⟨some U, (Finset.mem_filter.1 hU).2,
        fun U' hU' => hmin U' (Finset.mem_filter.2 ⟨Finset.mem_univ _, hU'⟩)⟩
    · exact ⟨none, fun U hU => h ⟨U, Finset.mem_filter.2 ⟨Finset.mem_univ _, hU⟩⟩⟩
  choose lca hlca using hlca
  -- relative positions of a cluster as functions of the coordinates
  set x₁ : (Fin m → EuclideanSpace ℝ (Fin n)) → Fin m → EuclideanSpace ℝ (Fin D) :=
    fun q i => chartImmersion ε (c i) (T.position q i) with hx₁
  set cc : Finset (Fin m) → (Fin m → EuclideanSpace ℝ (Fin n)) → EuclideanSpace ℝ (Fin D) :=
    fun S q => match lca S with
      | none => 0
      | some U => x₁ q (T.lead U) with hcc
  set MM : Finset (Fin m) → (Fin m → EuclideanSpace ℝ (Fin n)) → ℝ := fun S q => match lca S with
    | none => 1
    | some U => T.scale q U with hMM
  set uu : Finset (Fin m) → (Fin m → EuclideanSpace ℝ (Fin n)) → Fin m →
      EuclideanSpace ℝ (Fin D) := fun S q i => match lca S with
    | none => x₁ q i
    | some U => Hg (c (T.lead U)) (T.position q (T.lead U), T.scale q U, T.offset q U i) with huu
  set Q₁ : Set (Fin m → EuclideanSpace ℝ (Fin n)) := T.position ⁻¹' univ.pi fun i => W (c i)
  have hQ₁ : IsOpen Q₁ :=
    (isOpen_set_pi finite_univ fun i _ => hW (c i)).preimage T.contDiff_position.continuous
  have hpos : ∀ i, ContDiff ℝ ∞ fun q => T.position q i := fun i =>
    contDiff_pi.1 T.contDiff_position i
  have hx₁' : ContDiffOn ℝ ∞ x₁ Q₁ := contDiffOn_pi.2 fun i =>
    (contDiffOn_chartImmersion h₁ (c i)).comp (hpos i).contDiffOn fun q hq => hWT _ (hq i trivial)
  have huu' : ∀ S, ContDiffOn ℝ ∞ (uu S) Q₁ := fun S => contDiffOn_pi.2 fun i => by
    simp only [huu]
    rcases lca S with _ | U
    · exact contDiffOn_pi.1 hx₁' i
    · exact ((hHg _).comp ((hpos _).prodMk
        ((T.contDiff_scale U).prodMk (T.contDiff_offset U i)))).contDiffOn
  have hMM' : ∀ S, ContDiff ℝ ∞ (MM S) := fun S => by
    simp only [hMM]
    rcases lca S with _ | U
    · exact contDiff_const
    · exact T.contDiff_scale U
  have heq : ∀ S : Finset (Fin m), 2 ≤ S.card → ∀ q ∈ Q₁, ∀ i ∈ S,
      x₁ q i = cc S q + MM S q • uu S q i := by
    intro S _ q hq i hi
    have hspec := hlca S
    simp only [hcc, hMM, huu]
    rcases hl : lca S with _ | U
    · simp
    · rw [hl] at hspec
      have hiU := hspec.1 hi
      simp only [hx₁]
      rw [hcnode U i hiU, T.position_eq_add_offset q U hiU]
      exact hg1 _ _ _ _ (hq _ trivial)
        (by rw [← T.position_eq_add_offset q U hiU, ← hcnode U i hiU]; exact hq _ trivial)
  set Q : Set (Fin m → EuclideanSpace ℝ (Fin n)) := Q₁ ∩ ⋂ S : Finset (Fin m),
    ⋂ _ : 2 ≤ S.card, ⋃ i ∈ S, ⋃ j ∈ S, {q | q ∈ Q₁ → uu S q i ≠ uu S q j} with hQdef
  have hmemQ : ∀ q, q ∈ Q ↔ q ∈ Q₁ ∧ ∀ S : Finset (Fin m), 2 ≤ S.card →
      ∃ i ∈ S, ∃ j ∈ S, uu S q i ≠ uu S q j := fun q => by
    simp only [hQdef, mem_inter_iff, mem_iInter, mem_iUnion, mem_ofPred_eq, exists_prop]
    refine and_congr_right fun hq => forall₂_congr fun S _ => ?_
    simp only [forall_prop_of_true hq]
  have hQ : IsOpen Q := by
    refine isOpen_iff_mem_nhds.2 fun q hq => ?_
    obtain ⟨hq₁, hne⟩ := (hmemQ q).1 hq
    have he : ∀ S : Finset (Fin m), ∀ᶠ q' in 𝓝 q, 2 ≤ S.card →
        ∃ i ∈ S, ∃ j ∈ S, uu S q' i ≠ uu S q' j := by
      intro S
      by_cases hS : 2 ≤ S.card
      · obtain ⟨i, hi, j, hj, hij⟩ := hne S hS
        have hc := fun l => (contDiffOn_pi.1 (huu' S) l).continuousOn.continuousAt
          (hQ₁.mem_nhds hq₁)
        filter_upwards [((hc i).sub (hc j)).eventually
          (isOpen_ne.mem_nhds (sub_ne_zero.2 hij))] with q' hq' _ using
            ⟨i, hi, j, hj, sub_ne_zero.1 hq'⟩
      · exact Eventually.of_forall fun _ h => absurd h hS
    filter_upwards [hQ₁.mem_nhds hq₁, eventually_all.2 he] with q' h h' using (hmemQ q').2 ⟨h, h'⟩
  -- the coordinates of the limit lie in the range
  have hlimitn : ∀ (F G : BlowupSpace D m → EuclideanSpace ℝ (Fin n)),
      ContinuousOn F U₀ → ContinuousOn G U₀ →
      (∀ y : Fin m → N, Injective y → blowupMap (ε ∘ y) ∈ U₀ →
        F (blowupMap (ε ∘ y)) = G (blowupMap (ε ∘ y))) → F z₀ = G z₀ := fun F G hF hG h =>
    eq_of_mem_closure_image (b := fun y => blowupMap (ε ∘ y)) hz₀ hU₀o hz₀U hF hG h
  have hpos₀ : ∀ i, T.position (φ z₀) i = P (c i) (z₀.1 i) := fun i =>
    hlimitn (fun z => T.position (φ z) i) (fun z => P (c i) (z.1 i))
      ((hpos i).continuous.comp_continuousOn hφ'.continuousOn)
      ((hP (c i)).continuousOn.comp ((continuous_apply i).comp continuous_fst).continuousOn
        fun z hz => mem_iInter.1 hz.1 i)
      fun y hy hyU => by
        obtain ⟨-, hφy, hsc, hPy, -⟩ := hblow y hy hyU
        simp only [hφy]
        rw [ClusterTree.position_coordinates fun S => (hsc S).trans_ne
          (mul_pos (clusterScale_pos (T.one_lt_card _ S.2) (h₂.injective.comp hy))
            (haxpos _ hyU S)).ne']
        exact (hPy i).symm
  have hoff₀ : ∀ S : T.Node, ∀ i ∈ S.1,
      T.offset (φ z₀) S i = (ax S z₀)⁻¹ • rel S.1 (T.lead S) i z₀ := fun S i hi =>
    hlimitn (fun z => T.offset (φ z) S i) (fun z => (ax S z)⁻¹ • rel S.1 (T.lead S) i z)
      ((T.contDiff_offset S i).continuous.comp_continuousOn hφ'.continuousOn)
      ((((hax' S).contDiffOn.inv fun z hz => (haxpos z hz S).ne').smul
        (hrel' _ _ _).contDiffOn).continuousOn)
      fun y hy hyU => by
        obtain ⟨-, hφy, hsc, -, -⟩ := hblow y hy hyU
        have hne : ∀ U, T.axisScale (fun i => extChartAt (𝓡 n) (c i) (y i)) U ≠ 0 := fun U =>
          (hsc U).trans_ne (mul_pos (clusterScale_pos (T.one_lt_card _ U.2)
            (h₂.injective.comp hy)) (haxpos _ hyU U)).ne'
        have h := T.position_eq_add_offset (φ (blowupMap (ε ∘ y))) S hi
        rw [hφy, ClusterTree.position_coordinates hne, ← sub_eq_iff_eq_add',
          hrelblow y S.1 _ i hy hyU.1 (T.one_lt_card _ S.2) (T.lead_mem S) hi (hcnode S i hi),
          ClusterTree.scale_coordinates hne, hsc, mul_smul] at h
        rw [hφy]
        rw [smul_right_injective _
          (clusterScale_pos (T.one_lt_card _ S.2) (h₂.injective.comp hy)).ne' h, smul_smul,
          inv_mul_cancel₀ (haxpos _ hyU S).ne', one_smul]
  have hscale₀ : ∀ S : T.Node, T.scale (φ z₀) S = 0 := by
    intro S
    refine Finset.prod_eq_zero (i := S) (by simp) ?_
    have hrel₀ : T.relScale (φ z₀) S = relT S z₀ := by
      simp [ClusterTree.relScale, hφ, T.parent_axisPoint S]
    rw [hrel₀]
    simp only [hrelT]
    rcases hn : T.next S with _ | U
    · simp [hr0 _ (hnode S)]
    · obtain ⟨hnone, -⟩ | ⟨U', hn', hSU, -⟩ := ClusterTree.next_spec S
      · simp [hn] at hnone
      obtain rfl : U' = U := Option.some.inj (hn'.symm.trans hn)
      refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun i _ => ?_)
      by_cases hi : i ∈ S.1
      · rw [centredPositions, if_pos hi,
          Finset.sum_congr rfl fun j hj => (hnode S).2.2 _ hSU j hj i hi,
          Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul,
          inv_mul_cancel₀ (Nat.cast_ne_zero.2 (by have := (hnode S).1; omega)), one_smul, sub_self,
          inner_zero_left]
      · simp [centredPositions, hi]
  have hq₀ : φ z₀ ∈ Q := by
    have hWmem : ∀ i, T.position (φ z₀) i ∈ W (c i) := fun i =>
      hpos₀ i ▸ hPW _ (mem_iInter.1 hz₀O' i)
    refine (hmemQ _).2 ⟨fun i _ => hWmem i, fun S hS => ?_⟩
    have hspec := hlca S
    simp only [huu]
    by_contra! hall
    rcases hl : lca S with _ | U
    · rw [hl] at hspec hall
      have hz1 : ∀ i, x₁ (φ z₀) i = z₀.1 i := fun i => by
        simp only [hx₁, hpos₀, ← hcz i, (hPε (c i) (c i) (hcO (c i))).2, chartImmersion,
          comp_apply, (extChartAt (𝓡 n) (c i)).left_inv (mem_extChartAt_source (c i))]
      obtain ⟨U, -, hU⟩ := T.exists_superset hS (p := fun _ => True) fun i hi j hj hij => by
        obtain ⟨U, hU, h1, h2⟩ := hlim.exists_isNodeAt_of_eq hij
          (by rw [← hz1, ← hz1]; exact hall i hi j hj)
        exact ⟨⟨U, (hnodes U).2 hU⟩, trivial, h1, h2⟩
      exact hspec U hU
    · rw [hl] at hspec hall
      have hv : ∀ i ∈ S, ∀ j ∈ S, z₀.2 U.1 i = z₀.2 U.1 j := by
        intro i hi j hj
        have h := hall i hi j hj
        dsimp only at h
        rw [hscale₀, hoff₀ U i (hspec.1 hi), hoff₀ U j (hspec.1 hj), hrel0, hrel0,
          hg2 _ _ _ (hWmem (T.lead U)), hg2 _ _ _ (hWmem (T.lead U)), hpos₀, ← hcz (T.lead U)]
          at h
        simp only [map_smul] at h
        have h' := smul_right_injective _ (inv_ne_zero (haxpos z₀ hz₀U U).ne') h
        simp only [hL] at h'
        rw [← htangent U.1 (hnode U) _ (T.lead_mem U) i (hspec.1 hi),
          ← htangent U.1 (hnode U) _ (T.lead_mem U) j (hspec.1 hj)] at h'
        exact sub_left_injective h'
      obtain ⟨V, hVU, hV⟩ := T.exists_superset hS (p := fun V => V.1 ⊂ U.1)
        fun i hi j hj hij => by
          obtain ⟨V, hV, hVU, h1, h2⟩ := hlim.exists_isNodeAt_ssubset (hnode U) (hspec.1 hi)
            (hspec.1 hj) hij (hv i hi j hj)
          exact ⟨⟨V, (hnodes V).2 hV⟩, hVU, h1, h2⟩
      exact (Finset.card_lt_card hVU).not_ge (hspec.2 V hV)
  obtain ⟨B, V, hV, hQV, hB, hBeq⟩ := exists_blowupLift hQ₁ (s := Q) (inter_subset_left)
    cc MM uu hx₁' huu' (fun S hS q hq => heq S hS q hq.1) fun S hS q hq => ((hmemQ q).1 hq).2 S hS
  have hMpos : ∀ S, ∀ q, (∀ U, 0 < T.relScale q U) → 0 < MM S q := fun S q hq => by
    simp only [hMM]
    rcases lca S with _ | U
    exacts [one_pos, ClusterTree.scale_pos hq U]
  refine ⟨
    { tree := T
      centre := c
      centre_eq := hcnode
      domain := U₀ ∩ φ ⁻¹' Q
      isOpen_domain := hφ'.continuousOn.isOpen_inter_preimage hU₀o hQ
      toCoords := φ
      contDiffOn_toCoords := hφ'.mono inter_subset_left
      coords := Q
      isOpen_coords := hQ
      mapsTo_toCoords := fun z hz => hz.2
      toCoords_blowupMap := fun y hy hyU => by
        obtain ⟨hys, hφy, hsc, -, -⟩ := hblow y hy hyU.1
        exact ⟨hys, hφy, fun S => (hsc S).symm ▸
          mul_pos (clusterScale_pos (T.one_lt_card _ S.2) (h₂.injective.comp hy))
            (haxpos _ hyU.1 S)⟩
      blowup := B
      contDiffOn_blowup := hB.mono hQV
      position_mem := fun q hq i => hWT _ (hq.1 i trivial)
      blowup_eq := fun q hq hpq => by
        refine ⟨fun a b hab => by_contra fun hne => ?_, hBeq q hq fun S _ => hMpos S q hpq⟩
        have h2 : 2 ≤ ({a, b} : Finset (Fin m)).card := (Finset.card_pair hne).ge
        obtain ⟨i, hi, j, hj, hij⟩ := ((hmemQ q).1 hq).2 _ h2
        refine hij (smul_right_injective _ (hMpos {a, b} q hpq).ne'
          (add_left_cancel (a := cc {a, b} q) ?_))
        simp only [← heq _ h2 q hq.1 i hi, ← heq _ h2 q hq.1 j hj]
        simp only [Finset.mem_insert, Finset.mem_singleton] at hi hj
        simp only [hx₁]
        rcases hi with rfl | rfl <;> rcases hj with rfl | rfl
        exacts [rfl, hab, hab.symm, rfl]
      log_clusterScale := fun S hS => ?_
      log_relScale := fun S => ?_ },
    ⟨hz₀U, hq₀⟩, rfl, rfl⟩
  · refine ⟨match lca S with
      | none => ∅
      | some U => Finset.univ.filter fun W : T.Node => U.1 ⊆ W.1,
      fun q => Real.log (clusterScale (uu S q) S), ?_, fun q hq hpq => ?_⟩
    · intro q hq
      obtain ⟨i, hi, j, hj, hij⟩ := ((hmemQ q).1 hq).2 S hS
      have hne : clusterCLM S (uu S q) ≠ 0 := fun h0 => (clusterScale_pos_of_ne hi hj hij).ne'
        (by rw [clusterScale_eq_norm, h0, norm_zero])
      simp only [clusterScale_eq_norm]
      exact ((((contDiffAt_norm ℝ hne).comp q
        ((clusterCLM S).contDiff.contDiffAt.comp q
          ((huu' S).contDiffAt (hQ₁.mem_nhds hq.1))))).log
            (norm_ne_zero_iff.2 hne)).contDiffWithinAt
    · obtain ⟨i, hi, j, hj, hij⟩ := ((hmemQ q).1 hq).2 S hS
      have h := log_clusterScale_affine (hMpos S q hpq) (fun l hl => heq S hS q hq.1 l hl) hi hj hij
      simp only [hx₁] at h
      rw [h]
      congr 1
      simp only [hMM]
      rcases lca S with _ | U
      · simp
      · exact Real.log_prod fun W _ => (hpq W).ne'
  · refine ⟨fun z => match T.next S with
      | none => Real.log (ax S z)
      | some U => Real.log (ax S z) - Real.log (ax U z), ?_, fun y hy hyU => ?_⟩
    · rcases T.next S with _ | U
      · exact ((hax' S).contDiffOn.log fun z hz => (haxpos z hz.1 S).ne')
      · exact ((hax' S).contDiffOn.log fun z hz => (haxpos z hz.1 S).ne').sub
          ((hax' U).contDiffOn.log fun z hz => (haxpos z hz.1 U).ne')
    · obtain ⟨-, hφy, hsc, -, -⟩ := hblow y hy hyU.1
      have hne : ∀ U : T.Node, clusterScale (ε ∘ y) U.1 ≠ 0 := fun U =>
        (clusterScale_pos (T.one_lt_card _ U.2) (h₂.injective.comp hy)).ne'
      have hane : ∀ U : T.Node, ax U (blowupMap (ε ∘ y)) ≠ 0 := fun U => (haxpos _ hyU.1 U).ne'
      simp only [hφy, ClusterTree.relScale_coordinates, ClusterTree.axisRelScale]
      rcases T.next S with _ | U
      · simp only [hsc, Real.log_mul (hne S) (hane S), sub_zero]
      · simp only [hsc]
        rw [Real.log_div (mul_ne_zero (hne S) (hane S)) (mul_ne_zero (hne U) (hane U)),
          Real.log_mul (hne S) (hane S), Real.log_mul (hne U) (hane U)]
        ring

end QuantisationTheory.BVBFV

end
