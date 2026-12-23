/-
Conically smooth structures are maximal atlases of basics.
-/
import Canon.Lemmas.Topology.Conical.EmbeddingAtlas
import Canon.Lemmas.Topology.Conical.LimitsOfMaps

/-!
# Conically smooth structures are maximal atlases of basics

Ayala, Francis and Tanaka define a conically smooth stratified space as a `C⁰` stratified space `X`
with a maximal collection of basics `ℝⁱ × C(Z)`, openly embedded in `X`, such that

1. the images form a basis of the topology;
2. the inclusions `f : ℝⁱ × C(Y) → ℝʲ × C(Z)` over `X` are conically smooth: away from the
  cone-locus `f` takes the charts of `Y` to members of the atlas of `ℝʲ × (0, ∞) × Z`, and along
  the cone-locus the limits that define its derivative `D f` exist, as maps, to all orders.

The library defines conical smoothness by a recursion in the charts of both links. The two give the
same structures.

## Main definitions

* `Topology.IsChartOffLocus W Z τ`: `τ` belongs to the atlas of `ℝʲ × (0, ∞) × Z`.
* `Topology.IsConicallySmoothTransition Y Z f`: the condition on `f` in the second item.
* `Topology.IsAtlasOfBasics X A`: the two conditions on a collection of basics.

## Main results

* `Topology.existsUnique_charts_eq_iff`: a conically smooth structure is a maximal such collection.
* `Topology.isConicallySmoothAtlas_iff`: the same for `IsConicallySmoothAtlas`.

## See more

* D. Ayala, J. Francis, H. L. Tanaka, *Factorization homology of stratified spaces*, section 1.1
-/

open Set Filter

noncomputable section

namespace Topology

open ConicallySmoothStratifiedSpace

/-- The space `T` is the complement `ℝʲ × (0, ∞) × Z` of the cone-locus of the basic `ℝʲ × C(Z)`:
the homeomorphism `e` keeps the strata, and the atlas of `T` contains the products of `ℝʲ × (0, ∞)`
with the charts of `Z`, the half-line being read as the line. These products cover `T`, so they
determine its atlas. -/
def IsLocusComplement (j : ℕ) (Z T : ConicallySmoothStratifiedSpace)
    (e : T.carrier ≃ₜ
      {z : EuclideanSpace ℝ (Fin j) × OpenCone Z.carrier // z.2 ≠ OpenCone.apex}) : Prop :=
  (∀ x x', T.toStratifiedSpace.strat x = T.toStratifiedSpace.strat x' ↔
    Z.toStratifiedSpace.openConeStrat (e x).1.2 = Z.toStratifiedSpace.openConeStrat (e x').1.2) ∧
  ∀ χ ∈ Z.charts, ∀ (k : ℕ) (l : EuclideanSpace ℝ (Fin k) ≃L[ℝ]
      EuclideanSpace ℝ (Fin j) × ℝ × EuclideanSpace ℝ (Fin χ.dim))
    (σ : EuclideanSpace ℝ (Fin k) × OpenCone χ.link.carrier → T.carrier),
    (∀ z, (e (σ z)).1 = χ.coneChart _ (l z.1, z.2)) →
      (⟨k, χ.link, χ.str, σ⟩ : BasicChart ConicallySmoothStructure T.toStratifiedSpace) ∈ T.charts

/-- The map `τ` of the basic `ℝᵐ × C(W)` into the basic `ℝʲ × C(Z)` belongs to the atlas of the
complement of the cone-locus. -/
def IsChartOffLocus {m j : ℕ} (W Z : ConicallySmoothStratifiedSpace)
    (τ : EuclideanSpace ℝ (Fin m) × OpenCone W.carrier →
      EuclideanSpace ℝ (Fin j) × OpenCone Z.carrier) : Prop :=
  ∃ T e, IsLocusComplement j Z T e ∧ ∃ τ', (∀ z, (e (τ' z)).1 = τ z) ∧
    (⟨m, W.toStratifiedSpace, W.str, τ'⟩ :
      BasicChart ConicallySmoothStructure T.toStratifiedSpace) ∈ T.charts

/-- An open embedding `f : ℝⁱ × C(Y) → ℝʲ × C(Z)` of basics is conically smooth in the words of
Ayala, Francis and Tanaka (p. 7).

* If it does not meet the cone-locus, it belongs to the atlas of the complement of the cone-locus.
* If it does, then away from the cone-locus the open embedding
  `ℝⁱ × (0, ∞) × ℝᵏ × C(W) → ℝⁱ × C(Y) → ℝʲ × C(Z)` belongs to that atlas for every chart
  `ψ : ℝᵏ × C(W) → Y`, and along the cone-locus the limits (1.1.1) that define `D f` exist, as maps,
  to all orders. An embedding is an isomorphism onto its image (p. 8), so this is true of its
  inverse as well. -/
def IsConicallySmoothTransition {i j : ℕ} (Y Z : ConicallySmoothStratifiedSpace)
    (f : EuclideanSpace ℝ (Fin i) × OpenCone Y.carrier →
      EuclideanSpace ℝ (Fin j) × OpenCone Z.carrier) : Prop :=
  ((∀ x, (f x).2 ≠ OpenCone.apex) → IsChartOffLocus Y Z f) ∧
  ((∃ x, (f x).2 = OpenCone.apex) →
    (∀ ψ ∈ Y.charts, ∀ (k : ℕ) (l : EuclideanSpace ℝ (Fin k) ≃L[ℝ]
        EuclideanSpace ℝ (Fin i) × ℝ × EuclideanSpace ℝ (Fin ψ.dim)),
      IsChartOffLocus ⟨ψ.link, ψ.str⟩ Z fun z => f (ψ.coneChart _ (l z.1, z.2))) ∧
    (∀ k, HasConicalDerivatives k (EuclideanSpace ℝ (Fin i)) (EuclideanSpace ℝ (Fin j)) univ f) ∧
    ∀ h, Function.LeftInverse h f → ∀ k, HasConicalDerivatives k (EuclideanSpace ℝ (Fin j))
      (EuclideanSpace ℝ (Fin i)) (range f) h)

/-- A collection of basics openly embedded in `X`, with compact links of smaller depth, satisfies
the conditions of Ayala, Francis and Tanaka other than maximality: the images form a basis of the
topology, and the inclusions over `X` are conically smooth. -/
def IsAtlasOfBasics (X : StratifiedSpace.{0})
    (A : Set (BasicChart ConicallySmoothStructure X)) : Prop :=
  (∀ φ ∈ A, CompactSpace φ.link.carrier ∧ (∃ c : LTSeries X.poset, c.length = φ.str.1) ∧
    IsStratifiedOpenEmbedding
      (StratifiedSpace.basicStrat (EuclideanSpace ℝ (Fin φ.dim)) φ.link) X.strat φ.map) ∧
  TopologicalSpace.IsTopologicalBasis ((fun φ => range φ.map) '' A) ∧
  ∀ φ ∈ A, ∀ ψ ∈ A, ∀ f, ψ.map ∘ f = φ.map →
    IsConicallySmoothTransition ⟨φ.link, φ.str⟩ ⟨ψ.link, ψ.str⟩ f

/-- A member of the atlas of the complement of the cone-locus is a conically smooth isomorphism onto
its image in the basic. -/
theorem IsChartOffLocus.isSmoothOpenEmbedding {m j : ℕ} {W Z : ConicallySmoothStratifiedSpace}
    {τ : EuclideanSpace ℝ (Fin m) × OpenCone W.carrier →
      EuclideanSpace ℝ (Fin j) × OpenCone Z.carrier} (h : IsChartOffLocus W Z τ) :
    conicallySmoothLevel.IsSmoothOpenEmbedding W.str Z.str (EuclideanSpace ℝ (Fin m))
      (EuclideanSpace ℝ (Fin j)) τ := by
  obtain ⟨T, e, ⟨-, he⟩, τ', hττ', hτ'⟩ := h
  obtain rfl : τ = fun z => (e (τ' z)).1 := funext fun z => (hττ' z).symm
  have hopen : IsOpen {z : EuclideanSpace ℝ (Fin j) × OpenCone Z.carrier | z.2 ≠ OpenCone.apex} :=
    isOpen_ne.preimage continuous_snd
  have hτe : IsOpenEmbedding fun z => (e (τ' z)).1 :=
    hopen.isOpenEmbedding_subtypeVal.comp
      (e.isOpenEmbedding.comp (T.str.isOpenEmbedding_map hτ'))
  have hσ : ∀ χ ∈ Z.charts, ∃ (k : ℕ) (l : EuclideanSpace ℝ (Fin k) ≃L[ℝ]
      EuclideanSpace ℝ (Fin j) × ℝ × EuclideanSpace ℝ (Fin χ.dim))
      (σ : EuclideanSpace ℝ (Fin k) × OpenCone χ.link.carrier → T.carrier),
      (∀ z, (e (σ z)).1 = χ.coneChart _ (l z.1, z.2)) ∧
      (⟨k, χ.link, χ.str, σ⟩ : BasicChart ConicallySmoothStructure T.toStratifiedSpace) ∈
        T.charts := fun χ hχ => by
    let l : EuclideanSpace ℝ (Fin (j + (1 + χ.dim))) ≃L[ℝ]
        EuclideanSpace ℝ (Fin j) × ℝ × EuclideanSpace ℝ (Fin χ.dim) :=
      ContinuousLinearEquiv.ofFinrankEq (by simp)
    have h : ∀ z : EuclideanSpace ℝ (Fin (j + (1 + χ.dim))) × OpenCone χ.link.carrier,
        (e (e.symm ⟨χ.coneChart _ (l z.1, z.2), χ.snd_coneChart_ne_apex _⟩)).1 =
          χ.coneChart _ (l z.1, z.2) := fun z => by rw [e.apply_symm_apply]
    exact ⟨_, l, _, h, he χ hχ _ l _ h⟩
  refine ⟨hτe, ConicalLevel.SmoothOn.of_target hτe.continuous.continuousOn
    (fun x _ => (e (τ' x)).2) fun χ hχ => ?_, fun h hh => ConicalLevel.SmoothOn.of_source ?_
      (fun p ⟨x, hx⟩ => (e (τ' x)).2 (congrArg Prod.snd hx)) fun χ hχ => ?_⟩
  · have := Z.str.compactSpace_link hχ
    obtain ⟨k, l, σ, hσe, hσm⟩ := hσ χ hχ
    refine ⟨coneCoordinates χ fun z => (e (τ' z)).1, fun x hx => eqOn_coneCoordinates χ _ hx.2, ?_⟩
    have h₁ := smoothOn_transition T.str hτ' hσm
      (fun x => (l.symm (coneCoordinates χ (fun z => (e (τ' z)).1) x).1,
        (coneCoordinates χ (fun z => (e (τ' z)).1) x).2))
      (univ ∩ (fun z => (e (τ' z)).1) ⁻¹' range (χ.coneChart (EuclideanSpace ℝ (Fin j))))
      fun x hx => e.injective (Subtype.ext ?_)
    · refine ((Conical.smoothOn_base χ.str isOpen_univ l.contDiff.contDiffOn
        (mapsTo_univ _ univ)).comp h₁ (mapsTo_univ _ _)).congr fun z _ => ?_
      exact Prod.ext (l.apply_symm_apply _).symm rfl
    · rw [Function.comp_apply, hσe, l.apply_symm_apply]
      exact eqOn_coneCoordinates χ _ hx.2
  · rintro _ ⟨w, rfl⟩
    refine ContinuousAt.continuousWithinAt ?_
    rw [← hτe.continuousAt_iff (g := h)]
    exact continuousAt_id.congr (Eventually.of_forall fun w => (hh w).symm)
  · have := Z.str.compactSpace_link hχ
    obtain ⟨k, l, σ, hσe, hσm⟩ := hσ χ hχ
    have h₁ := smoothOn_transition T.str hσm hτ' (fun z => h (χ.coneChart _ (l z.1, z.2)))
      {z | χ.coneChart _ (l z.1, z.2) ∈ range fun z => (e (τ' z)).1}
      fun z hz => e.injective (Subtype.ext ?_)
    · refine ((h₁.comp (Conical.smoothOn_base χ.str isOpen_univ l.symm.contDiff.contDiffOn
        (mapsTo_univ _ _)) fun y hy => ?_)).congr fun y _ => ?_
      · show χ.coneChart _ (l (l.symm y.1), y.2) ∈ range fun z => (e (τ' z)).1
        rw [l.apply_symm_apply]
        exact hy
      · show h (χ.coneChart _ y) = h (χ.coneChart _ (l (l.symm y.1), y.2))
        rw [l.apply_symm_apply]
    · obtain ⟨w, hw⟩ := hz
      rw [hσe, ← hw]
      exact congrArg (fun w => (e (τ' w)).1) ((congrArg h hw).symm.trans (hh w))

variable {X : StratifiedSpace.{0}} {r : ℕ∞} {A : Set (BasicChart ConicallySmoothStructure X)}

/-- Let `ψ` be a chart of `X`. A map `τ` into its basic which misses the cone-locus and is a chart
of `X` belongs to the atlas of the complement of the cone-locus. -/
theorem ConicallySmoothStructure.isChartOffLocus (a : ConicallySmoothStructure X)
    {ψ : BasicChart ConicallySmoothStructure X} (hψ : ψ ∈ a.charts) {m : ℕ}
    {W : ConicallySmoothStratifiedSpace} {τ : EuclideanSpace ℝ (Fin m) × OpenCone W.carrier →
      EuclideanSpace ℝ (Fin ψ.dim) × OpenCone ψ.link.carrier}
    (hτ : ∀ z, (τ z).2 ≠ OpenCone.apex)
    (h : (⟨m, W.toStratifiedSpace, W.str, ψ.map ∘ τ⟩ : BasicChart ConicallySmoothStructure X) ∈
      a.charts) :
    IsChartOffLocus W ⟨ψ.link, ψ.str⟩ τ := by
  have := a.compactSpace_link hψ
  have hψe := a.isOpenEmbedding_map hψ
  let S := {z : EuclideanSpace ℝ (Fin ψ.dim) × OpenCone ψ.link.carrier | z.2 ≠ OpenCone.apex}
  have hU : IsOpen (ψ.map '' S) := hψe.isOpenMap _ (isOpen_ne.preimage continuous_snd)
  let e := (hψe.isEmbedding.homeomorphImage S).symm
  have hS : ParacompactSpace S := by
    have := paracompactSpace_prod_openCone (L := ψ.link) (EuclideanSpace ℝ (Fin ψ.dim))
    let r : C(EuclideanSpace ℝ (Fin ψ.dim) × OpenCone ψ.link.carrier, ℝ) :=
      ⟨fun z => OpenCone.radius z.2,
        NNReal.continuous_coe.comp (OpenCone.continuous_radius.comp continuous_snd)⟩
    have h : S = r ⁻¹' Ioi 0 := Set.ext fun z =>
      (OpenCone.radius_eq_zero_iff.not.symm.trans pos_iff_ne_zero.symm).trans NNReal.coe_pos.symm
    rw [h]
    exact paracompactSpace_preimage r isOpen_Ioi
  have hUp : ParacompactSpace (ψ.map '' S) := e.isClosedEmbedding.paracompactSpace
  have hval : ∀ x : ψ.map '' S, ψ.map (e x).1 = x.1 := fun x =>
    congrArg Subtype.val (e.symm_apply_apply x)
  obtain ⟨-, F, hF, hFi⟩ := a.isStratifiedOpenEmbedding_map hψ
  have hst : ∀ z, X.strat (ψ.map z) = F.base (ψ.link.openConeStrat z.2) := fun z => hF ▸ F.comm z
  refine ⟨(⟨X, a⟩ : ConicallySmoothStratifiedSpace).openSubspace hU, e, ⟨fun x x' => ?_,
    fun χ hχ k l σ hσ => mem_charts_openSubspace _ hU ?_⟩, fun z => e.symm ⟨τ z, hτ z⟩,
    fun z => congrArg Subtype.val (e.apply_symm_apply _), mem_charts_openSubspace _ hU h⟩
  · show X.strat x.1 = X.strat x'.1 ↔ _
    rw [← hval x, ← hval x', hst, hst]
    exact ⟨fun h => hFi (mem_range_self (e x).1) (mem_range_self (e x').1) h, congrArg F.base⟩
  · obtain ⟨hσ', hσs⟩ := ψ.str.isSmoothOpenEmbedding_coneChart_comp hχ l
    have h := a.comp_mem_charts hψ k χ.str (ψ.str.compactSpace_link hχ)
      ((ψ.str.rank_lt_of_mem hχ).trans (a.rank_lt_of_mem hψ)) _
      ((a.isStratifiedOpenEmbedding_map hψ).comp hσs) hσ'
    have hmap : (fun z => (σ z).1) = ψ.map ∘ fun z => χ.coneChart _ (l z.1, z.2) :=
      funext fun z => (hval (σ z)).symm.trans (congrArg ψ.map (hσ z))
    rw [← hmap] at h
    exact h

/-- A structure is determined by its charts. -/
theorem ConicallySmoothStructure.charts_injective :
    Function.Injective (ConicallySmoothStructure.charts (X := X)) := by
  rintro ⟨r, A⟩ ⟨r', B⟩ h
  obtain rfl : r = r' := A.hasRank.unique B.hasRank
  obtain rfl : A = B := Subtype.ext (image_injective.2
    (BasicChart.mapStr_injective fun _ => ConicalLevel.toStructure_injective r) h)
  rfl

/-- A collection of basics which satisfies the conditions on an atlas of the library other than
maximality lies in the atlas of a structure. -/
theorem exists_subset_charts (hr : X.HasRank r) (hX : IsCZeroStratified X)
    (h₁ : ∀ φ ∈ A, CompactSpace φ.link.carrier ∧ (∃ c : LTSeries X.poset, c.length = φ.str.1) ∧
      IsStratifiedOpenEmbedding
        (StratifiedSpace.basicStrat (EuclideanSpace ℝ (Fin φ.dim)) φ.link) X.strat φ.map)
    (h₂ : TopologicalSpace.IsTopologicalBasis ((fun φ => range φ.map) '' A))
    (h₃ : ∀ φ ∈ A, ∀ ψ ∈ A, ∀ f, ψ.map ∘ f = φ.map →
      conicallySmoothLevel.IsSmoothOpenEmbedding φ.str ψ.str (EuclideanSpace ℝ (Fin φ.dim))
        (EuclideanSpace ℝ (Fin ψ.dim)) f) :
    ∃ a : ConicallySmoothStructure X, A ⊆ a.charts := by
  let u : BasicChart (ConicalLevel.upTo r).Str X → BasicChart ConicallySmoothStructure X :=
    BasicChart.mapStr fun _ => ConicalLevel.toStructure r
  have hu : u '' (u ⁻¹' A) = A := by
    refine image_preimage_eq_of_subset ?_
    rintro ⟨k, L, a, f⟩ hφ
    obtain ⟨b, rfl⟩ := ConicalLevel.exists_toStructure_eq r a (hr.lt_of_exists (h₁ _ hφ).2.1)
    exact ⟨⟨k, L, b, f⟩, rfl⟩
  obtain ⟨B, hB⟩ := exists_atlas_superset (A₀ := u ⁻¹' A) hr hX
    ⟨fun φ hφ => (h₁ _ hφ).1, fun φ _ => ConicalLevel.rank_lt_upTo r φ.str,
      fun φ hφ => (h₁ _ hφ).2.2, by rwa [← hu, image_image] at h₂, fun φ hφ ψ hψ g hg =>
        (ConicalLevel.isSmoothOpenEmbedding_toStructure r _ _ _ _ g).1 (h₃ _ hφ _ hψ g hg)⟩
  exact ⟨⟨r, B⟩, hu ▸ image_mono hB⟩

/-- On a `C⁰` stratified space the conditions of Ayala, Francis and Tanaka on a collection of basics
are those of the library. -/
theorem isAtlasOfBasics_iff (hX : IsCZeroStratified X) : IsAtlasOfBasics X A ↔
    (∀ φ ∈ A, CompactSpace φ.link.carrier ∧ (∃ c : LTSeries X.poset, c.length = φ.str.1) ∧
      IsStratifiedOpenEmbedding
        (StratifiedSpace.basicStrat (EuclideanSpace ℝ (Fin φ.dim)) φ.link) X.strat φ.map) ∧
    TopologicalSpace.IsTopologicalBasis ((fun φ => range φ.map) '' A) ∧
    ∀ φ ∈ A, ∀ ψ ∈ A, ∀ f, ψ.map ∘ f = φ.map →
      conicallySmoothLevel.IsSmoothOpenEmbedding φ.str ψ.str (EuclideanSpace ℝ (Fin φ.dim))
        (EuclideanSpace ℝ (Fin ψ.dim)) f := by
  obtain ⟨r, hr⟩ := X.exists_hasRank
  refine and_congr_right fun h₁ => and_congr_right fun h₂ => ⟨fun h φ hφ ψ hψ f hf => ?_,
    fun h φ hφ ψ hψ f hf => ?_⟩
  all_goals
    have := (h₁ φ hφ).1
    have := (h₁ ψ hψ).1
    have hfe := IsOpenEmbedding.of_comp f (h₁ ψ hψ).2.2.1 (hf ▸ (h₁ φ hφ).2.2.1)
  · obtain ⟨hoff, hon⟩ := h φ hφ ψ hψ f hf
    by_cases hl : ∃ x, (f x).2 = OpenCone.apex
    · obtain ⟨hχ, hk, hk'⟩ := hon hl
      refine isSmoothOpenEmbedding_of_along (Y := ⟨φ.link, φ.str⟩) (Z := ⟨ψ.link, ψ.str⟩) hfe
        ((h₁ φ hφ).2.2.snd_eq_apex_iff_of_comp (Y := ⟨φ.link, φ.str⟩) (Z := ⟨ψ.link, ψ.str⟩)
          (h₁ ψ hψ).2.2 hf hl) (fun χ hχ' => ?_)
        (fun k => (hasConicalDerivatives_iff isOpen_univ).1 (hk k))
        fun g hg k => (hasConicalDerivatives_iff hfe.isOpen_range).1 (hk' g hg k)
      let l : EuclideanSpace ℝ (Fin (φ.dim + (1 + χ.dim))) ≃L[ℝ]
          EuclideanSpace ℝ (Fin φ.dim) × ℝ × EuclideanSpace ℝ (Fin χ.dim) :=
        ContinuousLinearEquiv.ofFinrankEq (by simp)
      exact ⟨_, l, (hχ χ hχ' _ l).isSmoothOpenEmbedding⟩
    · exact (hoff fun x hx => hl ⟨x, hx⟩).isSmoothOpenEmbedding
  · obtain ⟨a, ha⟩ := exists_subset_charts hr hX h₁ h₂ h
    refine ⟨fun hl => a.isChartOffLocus (W := ⟨φ.link, φ.str⟩) (ha hψ) hl (hf.symm ▸ ha hφ),
      fun hl => ?_⟩
    have hapex := (h₁ φ hφ).2.2.snd_eq_apex_iff_of_comp (Y := ⟨φ.link, φ.str⟩)
      (Z := ⟨ψ.link, ψ.str⟩) (h₁ ψ hψ).2.2 hf hl
    obtain ⟨hk, hk'⟩ := contDiffAlong_of_isSmoothOpenEmbedding (Y := ⟨φ.link, φ.str⟩)
      (Z := ⟨ψ.link, ψ.str⟩) (h φ hφ ψ hψ f hf) hapex
    refine ⟨fun χ hχ k l => a.isChartOffLocus (W := ⟨χ.link, χ.str⟩) (ha hψ)
      (fun z hz => χ.snd_coneChart_ne_apex _ ((hapex _).1 hz)) ?_,
      fun k => (hasConicalDerivatives_iff isOpen_univ).2 (hk k),
      fun g hg k => (hasConicalDerivatives_iff hfe.isOpen_range).2 (hk' g hg k)⟩
    obtain ⟨hσ, hσs⟩ := φ.str.isSmoothOpenEmbedding_coneChart_comp hχ l
    have h := a.comp_mem_charts (ha hφ) k χ.str (φ.str.compactSpace_link hχ)
      ((φ.str.rank_lt_of_mem hχ).trans (a.rank_lt_of_mem (ha hφ))) _
      ((a.isStratifiedOpenEmbedding_map (ha hφ)).comp hσs) hσ
    rw [← hf] at h
    exact h

/-- A set of charts is a conically smooth atlas in the sense of the library exactly when the space
is `C⁰` stratified and the set is a maximal atlas of basics in the sense of Ayala, Francis and
Tanaka. -/
theorem isConicallySmoothAtlas_iff :
    IsConicallySmoothAtlas X A ↔ IsCZeroStratified X ∧ Maximal (IsAtlasOfBasics X) A := by
  refine and_congr_right fun hX => ?_
  rw [show IsAtlasOfBasics X = _ from funext fun B => propext (isAtlasOfBasics_iff hX)]

/-- **A conically smooth structure is the same as a maximal atlas of basics** in the sense of Ayala,
Francis and Tanaka: a set `A` of basics openly embedded in `X` is the set of charts of a conically
smooth structure, and then of exactly one, if and only if `X` is `C⁰` stratified and `A` is maximal
among the collections that form a basis of the topology and whose inclusions over `X` are conically
smooth. -/
theorem existsUnique_charts_eq_iff : (∃! a : ConicallySmoothStructure X, a.charts = A) ↔
    IsCZeroStratified X ∧ Maximal (IsAtlasOfBasics X) A := by
  constructor
  · rintro ⟨a, rfl, -⟩
    exact isConicallySmoothAtlas_iff.1 a.isConicallySmoothAtlas_charts
  · rintro ⟨hX, hA⟩
    obtain ⟨r, hr⟩ := X.exists_hasRank
    obtain ⟨h₁, h₂, h₃⟩ := (isAtlasOfBasics_iff hX).1 hA.1
    obtain ⟨a, ha⟩ := exists_subset_charts hr hX h₁ h₂ h₃
    have h := isConicallySmoothAtlas_iff.1 a.isConicallySmoothAtlas_charts
    have haA : a.charts = A := (hA.2 h.2.1 ha).antisymm ha
    exact ⟨a, haA, fun b hb => ConicallySmoothStructure.charts_injective (hb.trans haA.symm)⟩

end Topology
