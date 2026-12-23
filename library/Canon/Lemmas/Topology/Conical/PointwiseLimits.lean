/-
Conically smooth open embeddings with limits along each ray by itself.
-/
import Canon.Lemmas.Topology.Conical.AtlasOfBasics
import Canon.Topology.Stratified.Conical.BasicEmbedding

/-!
# Limits along each ray by itself

Along the cone-locus the derivative of a map of basics is the limit of its difference quotients as
the time tends to `0`. In the library this is a limit of maps
(`Topology.hasConicalDerivatives_iff`). The formula (1.1.1) of Ayala, Francis and Tanaka can also be
read as a limit along each ray by itself. This file shows on `ℝ² × C(Z)` that the second reading is
not the one they mean: the conically smooth maps would not compose, and the charts of a conically
smooth structure would not be a maximal atlas.

Both counterexamples are slides `(p, c) ↦ (p + ω(p, r) u, c)` along the cone-locus, where `r` is the
radius of `c` and `ω` is continuous, `0` for `r = 0` and smooth for `r > 0`.

## Main definitions

* `Topology.ConicallyContDiffAlongRays k E F U g`: the map `g`, defined on `U`, is `C^k` along the
  cone-locus, with limits along each ray by itself.
* `Topology.IsTransitionAlongRays Y Z f`, `Topology.IsAtlasAlongRays X A`: the conditions
  `IsConicallySmoothTransition` and `IsAtlasOfBasics` with these limits.

## Main results

* `Topology.exists_not_isTransitionAlongRays_comp`: they are not stable under composition.
* `Topology.not_maximal_isAtlasAlongRays`: the charts of `ℝ² × C(Z)` satisfy them, but are not a
  maximal collection with this property.

## See more

* D. Ayala, J. Francis, H. L. Tanaka, *Factorization homology of stratified spaces*, section 1.1
-/

open Set Filter Topology
open scoped NNReal

noncomputable section

namespace Topology

/-- The condition `ConicallyContDiffAt` for a map that is defined on `U`: it has derivatives along
the cone-locus up to the order `k`, the limit being taken along each ray by itself. -/
def ConicallyContDiffAlongRays {Y Z : Type} [TopologicalSpace Y] [TopologicalSpace Z] :
    ℕ → ∀ (E F : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
      [NormedSpace ℝ F], Set (E × OpenCone Y) → (E × OpenCone Y → F × OpenCone Z) → Prop
  | 0 => fun _ _ _ _ _ _ U g => ContinuousOn g U
  | k + 1 => fun E F _ _ _ _ U g =>
    (∀ p, (p, OpenCone.apex) ∈ U → (g (p, OpenCone.apex)).2 = OpenCone.apex) ∧
    ∃ Dg : (E × E) × OpenCone Y → (F × F) × OpenCone Z,
      ConicallyContDiffAlongRays k (E × E) (F × F) {x | (x.1.1, OpenCone.apex) ∈ U} Dg ∧
      ∀ x : (E × E) × OpenCone Y, (x.1.1, OpenCone.apex) ∈ U →
        (Dg x).1.1 = (g (x.1.1, OpenCone.apex)).1 ∧
        Tendsto (fun t : ℝ≥0 => coneQuotient g (t, x)) (𝓝[>] 0) (𝓝 ((Dg x).1.2, (Dg x).2))

/-- The condition `IsConicallySmoothTransition` on an open embedding `f` of basics with limits along
each ray by itself. -/
def IsTransitionAlongRays {i j : ℕ} (Y Z : ConicallySmoothStratifiedSpace)
    (f : EuclideanSpace ℝ (Fin i) × OpenCone Y.carrier →
      EuclideanSpace ℝ (Fin j) × OpenCone Z.carrier) : Prop :=
  ((∀ x, (f x).2 ≠ OpenCone.apex) → IsChartOffLocus Y Z f) ∧
  ((∃ x, (f x).2 = OpenCone.apex) →
    (∀ ψ ∈ Y.charts, ∀ (k : ℕ) (l : EuclideanSpace ℝ (Fin k) ≃L[ℝ]
        EuclideanSpace ℝ (Fin i) × ℝ × EuclideanSpace ℝ (Fin ψ.dim)),
      IsChartOffLocus ⟨ψ.link, ψ.str⟩ Z fun z => f (ψ.coneChart _ (l z.1, z.2))) ∧
    (∀ k, ConicallyContDiffAt k (EuclideanSpace ℝ (Fin i)) (EuclideanSpace ℝ (Fin j)) f) ∧
    ∀ h, Function.LeftInverse h f → ∀ k, ConicallyContDiffAlongRays k (EuclideanSpace ℝ (Fin j))
      (EuclideanSpace ℝ (Fin i)) (range f) h)

/-- The conditions `IsAtlasOfBasics` on a collection of basics with limits along each ray by
itself. -/
def IsAtlasAlongRays (X : StratifiedSpace.{0})
    (A : Set (BasicChart ConicallySmoothStructure X)) : Prop :=
  (∀ φ ∈ A, CompactSpace φ.link.carrier ∧ (∃ c : LTSeries X.poset, c.length = φ.str.1) ∧
    IsStratifiedOpenEmbedding
      (StratifiedSpace.basicStrat (EuclideanSpace ℝ (Fin φ.dim)) φ.link) X.strat φ.map) ∧
  TopologicalSpace.IsTopologicalBasis ((fun φ => range φ.map) '' A) ∧
  ∀ φ ∈ A, ∀ ψ ∈ A, ∀ f, ψ.map ∘ f = φ.map →
    IsTransitionAlongRays ⟨φ.link, φ.str⟩ ⟨ψ.link, ψ.str⟩ f

section Calculus

variable {Y Z Q : Type} [TopologicalSpace Y] [TopologicalSpace Z] [TopologicalSpace Q]

theorem conicallyContDiffAlongRays_univ {k : ℕ} : ∀ {E F : Type} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {g : E × OpenCone Y → F × OpenCone Z},
    ConicallyContDiffAlongRays k E F univ g ↔ ConicallyContDiffAt k E F g := by
  induction k with
  | zero => exact continuousOn_univ
  | succ k ih =>
    intro E F _ _ _ _ g
    simp only [ConicallyContDiffAlongRays, ConicallyContDiffAt, mem_univ, true_imp_iff, ofPred_true,
      ih]

theorem tendsto_prodMk_quotientDomain {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompactSpace Y] {U : Set (E × OpenCone Y)} (hU : IsOpen U) {x : (E × E) × OpenCone Y}
    (hx : (x.1.1, OpenCone.apex) ∈ U) :
    Tendsto (fun t : ℝ≥0 => (t, x)) (𝓝[>] 0) (𝓝[quotientDomain U] (0, x)) := by
  have h : Tendsto (fun t : ℝ≥0 => (t, x)) (𝓝[>] 0) (𝓝 ((0 : ℝ≥0), x)) :=
    ((continuous_id.prodMk continuous_const).tendsto' _ _ rfl).mono_left inf_le_left
  refine tendsto_nhdsWithin_iff.2 ⟨h, ?_⟩
  filter_upwards [self_mem_nhdsWithin,
    ((tendsto_coneRay x).comp h).eventually_mem (hU.mem_nhds hx)] with t ht ht'
  exact ⟨ht, hx, ht'⟩

theorem isOpen_tangentDomain {E : Type} [TopologicalSpace E] {U : Set (E × OpenCone Y)}
    (hU : IsOpen U) : IsOpen {x : (E × E) × OpenCone Y | (x.1.1, OpenCone.apex) ∈ U} :=
  hU.preimage (continuous_fst.fst.prodMk continuous_const)

/-- Joint limits are limits along each ray. -/
theorem ConicallyContDiffAlong.alongRays [CompactSpace Y] {k : ℕ} : ∀ {E F : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {U : Set (E × OpenCone Y)} {g : E × OpenCone Y → F × OpenCone Z}, IsOpen U →
    ConicallyContDiffAlong k E F U g → ConicallyContDiffAlongRays k E F U g := by
  induction k with
  | zero => exact fun _ h => h
  | succ k ih =>
    rintro E F _ _ _ _ U g hU ⟨-, hl, Dg, hD, hlim⟩
    exact ⟨hl, Dg, ih (isOpen_tangentDomain hU) hD, fun x hx => ⟨(hlim x hx).1,
      (hlim x hx).2.comp (tendsto_prodMk_quotientDomain hU hx)⟩⟩

/-- After a map with limits along each ray, one with joint limits has limits along each ray. -/
theorem ConicallyContDiffAlong.comp_alongRays [CompactSpace Y] {k : ℕ} : ∀ {E F G : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] {U : Set (E × OpenCone Y)}
    {V : Set (F × OpenCone Z)} {g : E × OpenCone Y → F × OpenCone Z}
    {h : F × OpenCone Z → G × OpenCone Q}, IsOpen U → ConicallyContDiffAlong k F G V h →
    ConicallyContDiffAlongRays k E F U g → MapsTo g U V →
      ConicallyContDiffAlongRays k E G U (h ∘ g) := by
  induction k with
  | zero => exact fun _ hh hg hUV => ContinuousOn.comp hh hg hUV
  | succ k ih =>
    rintro E F G _ _ _ _ _ _ U V g h hU ⟨-, hhl, Dh, hhD, hhlim⟩ ⟨hgl, Dg, hgD, hglim⟩ hUV
    have hbase : ∀ p, (p, OpenCone.apex) ∈ U →
        ((g (p, OpenCone.apex)).1, OpenCone.apex) = g (p, OpenCone.apex) := fun p hp =>
      Prod.ext rfl (hgl p hp).symm
    have hbV : ∀ p, (p, OpenCone.apex) ∈ U → ((g (p, OpenCone.apex)).1, OpenCone.apex) ∈ V :=
      fun p hp => by
        rw [hbase p hp]
        exact hUV hp
    have hmem : ∀ x : (E × E) × OpenCone Y, (x.1.1, OpenCone.apex) ∈ U →
        ((Dg x).1.1, OpenCone.apex) ∈ V := fun x hx => by
      rw [(hglim x hx).1]
      exact hbV _ hx
    refine ⟨fun p hp => ?_, Dh ∘ Dg, ih (isOpen_tangentDomain hU) hhD hgD hmem,
      fun x hx => ⟨?_, ?_⟩⟩
    · rw [Function.comp_apply, ← hbase p hp]
      exact hhl _ (hbV p hp)
    · rw [Function.comp_apply, (hhlim _ (hmem x hx)).1, (hglim x hx).1, hbase _ hx,
        Function.comp_apply]
    · let q : ℝ≥0 → ℝ≥0 × ((F × F) × OpenCone Z) := fun t =>
        (t, (((g (x.1.1, OpenCone.apex)).1, (coneQuotient g (t, x)).1), (coneQuotient g (t, x)).2))
      have hq : Tendsto q (𝓝[>] 0) (𝓝 (0, Dg x)) := by
        refine (tendsto_id.mono_left nhdsWithin_le_nhds).prodMk_nhds
          (Tendsto.prodMk_nhds (Tendsto.prodMk_nhds ?_ (hglim x hx).2.fst_nhds)
            (hglim x hx).2.snd_nhds)
        rw [(hglim x hx).1]
        exact tendsto_const_nhds
      have ht := (tendsto_nhdsWithin_iff.1 (tendsto_prodMk_quotientDomain hU hx)).2
      refine ((hhlim (Dg x) (hmem x hx)).2.comp (tendsto_nhdsWithin_iff.2 ⟨hq, ?_⟩)).congr' ?_
      · filter_upwards [ht] with t ht
        refine ⟨ht.1, hbV _ hx, ?_⟩
        rw [(ConicallyContDiffAlong.coneQuotient_comp g h (t, x) ht.1 (hgl _ hx)).1]
        exact hUV ht.2.2
      · filter_upwards [ht] with t ht
        exact (ConicallyContDiffAlong.coneQuotient_comp g h (t, x) ht.1 (hgl _ hx)).2.symm

end Calculus

theorem IsConicallySmoothTransition.alongRays {i j : ℕ} {Y Z : ConicallySmoothStratifiedSpace}
    [CompactSpace Y.carrier] [CompactSpace Z.carrier]
    {f : EuclideanSpace ℝ (Fin i) × OpenCone Y.carrier →
      EuclideanSpace ℝ (Fin j) × OpenCone Z.carrier} (hf : IsOpenEmbedding f)
    (h : IsConicallySmoothTransition Y Z f) : IsTransitionAlongRays Y Z f :=
  ⟨h.1, fun hl => ⟨(h.2 hl).1, fun k => conicallyContDiffAlongRays_univ.1
    (((hasConicalDerivatives_iff isOpen_univ).1 ((h.2 hl).2.1 k)).alongRays isOpen_univ),
      fun g hg k => ((hasConicalDerivatives_iff hf.isOpen_range).1 ((h.2 hl).2.2 g hg k)).alongRays
        hf.isOpen_range⟩⟩

namespace Conical

/-- The map of a basic that moves a point along the cone-locus by a multiple of `u`; the factor
depends on the value of the functional `l` and on the radius. -/
def slide {E X : Type} [AddCommGroup E] [Module ℝ E] (l : E →ₗ[ℝ] ℝ) (u : E) (ω : ℝ → ℝ → ℝ)
    (z : E × OpenCone X) : E × OpenCone X :=
  (z.1 + ω (l z.1) (OpenCone.radius z.2) • u, z.2)

/-- The factor `ω` of a slide is continuous, smooth off the cone-locus, and `0` on it. -/
structure IsSlideFactor (ω : ℝ → ℝ → ℝ) : Prop where
  continuous : Continuous fun y : ℝ × ℝ => ω y.1 y.2
  contDiffOn : ContDiffOn ℝ (⊤ : ℕ∞) (fun y : ℝ × ℝ => ω y.1 y.2) {y | 0 < y.2}
  zero (q : ℝ) : ω q 0 = 0

section Slide

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {l : E →ₗ[ℝ] ℝ} {u v : E}
  {ω : ℝ → ℝ → ℝ}

/-- Slides along the kernel of the functional add up. -/
theorem slide_slide (hu : l u = 0) (z : E × OpenCone X) :
    slide l v ω (slide l u ω z) = slide l (u + v) ω z :=
  Prod.ext (by simp [slide, hu, add_assoc]) rfl

theorem slide_zero : (slide l 0 ω : E × OpenCone X → E × OpenCone X) = id :=
  funext fun z => Prod.ext (by simp [slide]) rfl

theorem slide_neg_slide (hu : l u = 0) (z : E × OpenCone X) :
    slide l (-u) ω (slide l u ω z) = z := by
  rw [slide_slide hu, add_neg_cancel, slide_zero, id]

theorem slide_slide_neg (hu : l u = 0) (z : E × OpenCone X) :
    slide l u ω (slide l (-u) ω z) = z := by
  rw [slide_slide (by rw [map_neg, hu, neg_zero]), neg_add_cancel, slide_zero, id]

variable [FiniteDimensional ℝ E] [TopologicalSpace X]

theorem IsSlideFactor.continuous_slide (hω : IsSlideFactor ω) :
    Continuous (slide l u ω : E × OpenCone X → E × OpenCone X) :=
  (continuous_fst.add ((hω.continuous.comp ((l.continuous_of_finiteDimensional.comp
    continuous_fst).prodMk (NNReal.continuous_coe.comp (OpenCone.continuous_radius.comp
      continuous_snd)))).smul continuous_const)).prodMk continuous_snd

/-- A slide along the kernel of the functional as a homeomorphism. -/
def IsSlideFactor.homeomorph (hω : IsSlideFactor ω) (hu : l u = 0) :
    E × OpenCone X ≃ₜ E × OpenCone X where
  toFun := slide l u ω
  invFun := slide l (-u) ω
  left_inv := slide_neg_slide hu
  right_inv := slide_slide_neg hu
  continuous_toFun := hω.continuous_slide
  continuous_invFun := hω.continuous_slide

/-- Along every ray the factor of the slide at `g` is small against the time. -/
def IsSmallAlongRays {Y E' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E'] (l : E →ₗ[ℝ] ℝ)
    (ω : ℝ → ℝ → ℝ) (g : E' × OpenCone Y → E × OpenCone X) : Prop :=
  ∀ x : (E' × E') × OpenCone Y, Tendsto (fun t : ℝ≥0 => (t : ℝ)⁻¹ *
    ω (l (g (coneRay (t, x))).1) (OpenCone.radius (g (coneRay (t, x))).2)) (𝓝[>] 0) (𝓝 0)

/-- A slide after a map `g` has the derivatives of `g`, with limits along each ray, if its factor is
small along the rays. -/
theorem IsSlideFactor.contDiffAlongRays_comp (hω : IsSlideFactor ω) {Y : Type} [TopologicalSpace Y]
    {E' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {U : Set (E' × OpenCone Y)}
    {g : E' × OpenCone Y → E × OpenCone X} (hg' : IsSmallAlongRays l ω g) {k : ℕ}
    (hg : ConicallyContDiffAlongRays k E' E U g) :
    ConicallyContDiffAlongRays k E' E U (slide l u ω ∘ g) := by
  cases k with
  | zero => exact hω.continuous_slide.comp_continuousOn hg
  | succ k =>
    obtain ⟨hl, Dg, hD, hlim⟩ := hg
    refine ⟨hl, Dg, hD, fun x hx => ⟨?_, ?_⟩⟩
    · rw [(hlim x hx).1, Function.comp_apply, slide, hl _ hx]
      simp [hω.zero]
    · have h := ((hlim x hx).2.fst_nhds.add ((hg' x).smul_const u)).prodMk_nhds
        (hlim x hx).2.snd_nhds
      rw [zero_smul, add_zero] at h
      refine h.congr' (Eventually.of_forall fun t => Prod.ext ?_ ?_)
      · simp only [coneQuotient, Function.comp_apply, slide, hl _ hx, OpenCone.radius_apex,
          NNReal.coe_zero, hω.zero, zero_smul, add_zero]
        rw [mul_smul, ← smul_add, sub_add_eq_add_sub]
      · rfl

end Slide

section Basic

open ConicallySmoothStratifiedSpace

variable {Z : ConicallySmoothStratifiedSpace} [CompactSpace Z.carrier] {j : ℕ}
  {l : EuclideanSpace ℝ (Fin j) →ₗ[ℝ] ℝ} {u : EuclideanSpace ℝ (Fin j)} {ω : ℝ → ℝ → ℝ}

omit [CompactSpace Z.carrier] in
/-- A slide is conically smooth off the cone-locus. -/
theorem IsSlideFactor.smoothOn_slide (hω : IsSlideFactor ω) :
    conicallySmoothLevel.SmoothOn Z.str Z.str (EuclideanSpace ℝ (Fin j)) (EuclideanSpace ℝ (Fin j))
      {z | z.2 ≠ OpenCone.apex} (slide l u ω) := by
  refine .of_source hω.continuous_slide.continuousOn (fun p hp => hp rfl) fun ψ hψ => ?_
  have := Z.str.compactSpace_link hψ
  let V := EuclideanSpace ℝ (Fin j) × ℝ × EuclideanSpace ℝ (Fin ψ.dim)
  have h1 : ContDiff ℝ (⊤ : ℕ∞) fun p : V => (l p.1, Real.exp p.2.1) :=
    (l.toContinuousLinearMap.contDiff.comp contDiff_fst).prodMk
      (Real.contDiff_exp.comp contDiff_snd.fst)
  have h2 : ContDiff ℝ (⊤ : ℕ∞) fun p : V => ω (l p.1) (Real.exp p.2.1) :=
    contDiffOn_univ.1 (hω.contDiffOn.comp h1.contDiffOn fun p _ => Real.exp_pos _)
  have h3 : ContDiff ℝ (⊤ : ℕ∞) fun p : V => ((p.1 + ω (l p.1) (Real.exp p.2.1) • u, p.2) : V) :=
    (contDiff_fst.add (h2.smul contDiff_const)).prodMk contDiff_snd
  refine ((smoothOn_coneChart Z.str hψ _ univ).comp (Conical.smoothOn_base ψ.str isOpen_univ
    h3.contDiffOn (mapsTo_univ _ _)) (mapsTo_univ _ _)).congr fun z _ => ?_
  exact Prod.ext (by simp [slide, BasicChart.coneChart, (Real.exp_pos _).le]) rfl

omit [CompactSpace Z.carrier] in
/-- A slide keeps the strata. -/
theorem IsSlideFactor.isStratifiedOpenEmbedding_slide (hω : IsSlideFactor ω) (hu : l u = 0) :
    IsStratifiedOpenEmbedding
      (StratifiedSpace.basicStrat (EuclideanSpace ℝ (Fin j)) Z.toStratifiedSpace)
      (StratifiedSpace.basicStrat (EuclideanSpace ℝ (Fin j)) Z.toStratifiedSpace)
      (slide l u ω) :=
  ⟨(hω.homeomorph hu).isOpenEmbedding, ⟨⟨_, hω.continuous_slide⟩, ContinuousMap.id _, fun _ => rfl⟩,
    rfl, fun _ _ _ _ h => h⟩

/-- A slide takes a chart of the basic that misses the cone-locus to a chart. -/
theorem IsSlideFactor.slide_comp_mem_charts [Fact (Z.rank ≠ ⊤)] (hω : IsSlideFactor ω) (hu : l u = 0)
    {φ : BasicChart ConicallySmoothStructure (euclideanCone j Z).toStratifiedSpace}
    (hφ : φ ∈ (euclideanCone j Z).charts) (hl : ∀ z, (φ.map z).2 ≠ OpenCone.apex) :
    (⟨φ.dim, φ.link, φ.str, slide l u ω ∘ φ.map⟩ :
      BasicChart ConicallySmoothStructure (euclideanCone j Z).toStratifiedSpace) ∈
        (euclideanCone j Z).charts := by
  have hT := (euclideanCone j Z).str.transition hφ (identityChart_mem_euclideanCone j Z) φ.map rfl
  refine (euclideanCone j Z).str.comp_mem_charts (identityChart_mem_euclideanCone j Z) φ.dim φ.str
    ((euclideanCone j Z).str.compactSpace_link hφ) ((euclideanCone j Z).str.rank_lt_of_mem hφ)
    (slide l u ω ∘ φ.map) ((hω.isStratifiedOpenEmbedding_slide hu).comp
      ((euclideanCone j Z).str.isStratifiedOpenEmbedding_map hφ))
    ⟨(hω.homeomorph hu).isOpenEmbedding.comp hT.1, hω.smoothOn_slide.comp hT.2.1 fun z _ => hl z,
      fun h hh => ?_⟩
  have hs := (hω.smoothOn_slide (Z := Z) (l := l) (u := -u)).mono
    (V := range (slide l u ω ∘ φ.map)) (by rintro _ ⟨z, rfl⟩; exact hl z)
  refine ((hT.2.2 (h ∘ slide l u ω) hh).comp hs ?_).congr fun z _ => ?_
  · rintro _ ⟨z, rfl⟩
    exact ⟨z, (slide_neg_slide hu _).symm⟩
  · exact congrArg h (slide_slide_neg hu z).symm

/-- Two charts `φ` and `ψ` of a basic and a slide whose factor is small along the rays at both: a
map over the slide satisfies the conditions with limits along each ray. -/
theorem IsSlideFactor.isTransitionAlongRays [Fact (Z.rank ≠ ⊤)] (hω : IsSlideFactor ω) (hu : l u = 0)
    {φ ψ : BasicChart ConicallySmoothStructure (euclideanCone j Z).toStratifiedSpace}
    (hφ : φ ∈ (euclideanCone j Z).charts) (hψ : ψ ∈ (euclideanCone j Z).charts)
    (hφr : (∃ x, (φ.map x).2 = OpenCone.apex) → IsSmallAlongRays (X := Z.carrier) l ω φ.map)
    (hψr : (∃ x, (ψ.map x).2 = OpenCone.apex) → IsSmallAlongRays (X := Z.carrier) l ω ψ.map)
    {g : EuclideanSpace ℝ (Fin φ.dim) × OpenCone φ.link.carrier →
      EuclideanSpace ℝ (Fin ψ.dim) × OpenCone ψ.link.carrier}
    (hg : ψ.map ∘ g = slide l u ω ∘ φ.map) :
    IsTransitionAlongRays ⟨φ.link, φ.str⟩ ⟨ψ.link, ψ.str⟩ g := by
  have := (euclideanCone j Z).str.compactSpace_link hφ
  have := (euclideanCone j Z).str.compactSpace_link hψ
  have hφs := (euclideanCone j Z).str.isStratifiedOpenEmbedding_map hφ
  have hψs := (euclideanCone j Z).str.isStratifiedOpenEmbedding_map hψ
  have hge : IsOpenEmbedding g :=
    .of_comp g hψs.1 (hg ▸ (hω.homeomorph hu).isOpenEmbedding.comp hφs.1)
  have hg' : ∀ x, ψ.map (g x) = slide l u ω (φ.map x) := congrFun hg
  by_cases hl : ∃ x, (φ.map x).2 = OpenCone.apex
  · have hψl : ∃ x, (ψ.map x).2 = OpenCone.apex :=
      hl.imp' g fun x hx => (congrArg Prod.snd (hg' x)).trans hx
    have hφa := hφs.snd_eq_apex_iff (Y := ⟨φ.link, φ.str⟩) (Z := Z) hl
    have hψa := hψs.snd_eq_apex_iff (Y := ⟨ψ.link, ψ.str⟩) (Z := Z) hψl
    have hga : ∀ x, (g x).2 = OpenCone.apex ↔ x.2 = OpenCone.apex := fun x =>
      (hψa (g x)).symm.trans (by rw [hg']; exact hφa x)
    obtain ⟨hφk, hφk'⟩ := contDiffAlong_of_isSmoothOpenEmbedding (Y := ⟨φ.link, φ.str⟩) (Z := Z)
      ((euclideanCone j Z).str.transition hφ (identityChart_mem_euclideanCone j Z) φ.map rfl) hφa
    obtain ⟨hψk, hψk'⟩ := contDiffAlong_of_isSmoothOpenEmbedding (Y := ⟨ψ.link, ψ.str⟩) (Z := Z)
      ((euclideanCone j Z).str.transition hψ (identityChart_mem_euclideanCone j Z) ψ.map rfl) hψa
    have : Nonempty (EuclideanSpace ℝ (Fin ψ.dim) × OpenCone ψ.link.carrier) := ⟨(0, OpenCone.apex)⟩
    have hinv : Function.LeftInverse (Function.invFun ψ.map) ψ.map :=
      Function.leftInverse_invFun hψs.1.injective
    refine ⟨fun h => absurd ((hga (0, OpenCone.apex)).2 rfl) (h _), fun _ =>
      ⟨fun χ hχ k m => ?_, fun k => ?_, fun h hh k => ?_⟩⟩
    · obtain ⟨hσ, hσs⟩ := φ.str.isSmoothOpenEmbedding_coneChart_comp hχ m
      have h := hω.slide_comp_mem_charts hu ((euclideanCone j Z).str.comp_mem_charts hφ k χ.str
        (φ.str.compactSpace_link hχ) ((φ.str.rank_lt_of_mem hχ).trans
          ((euclideanCone j Z).str.rank_lt_of_mem hφ)) _ (hφs.comp hσs) hσ)
            fun z hz => χ.snd_coneChart_ne_apex _ ((hφa _).1 hz)
      refine (euclideanCone j Z).str.isChartOffLocus (W := ⟨χ.link, χ.str⟩) hψ
        (fun z hz => χ.snd_coneChart_ne_apex _ ((hga _).1 hz)) ?_
      have he := congrArg (· ∘ fun z : EuclideanSpace ℝ (Fin k) × OpenCone χ.link.carrier =>
        χ.coneChart (EuclideanSpace ℝ (Fin φ.dim)) (m z.1, z.2)) hg
      exact he ▸ h
    · have h := (hψk' _ hinv k).comp_alongRays isOpen_univ
        (hω.contDiffAlongRays_comp (hφr hl) ((hφk k).alongRays isOpen_univ))
          fun x _ => ⟨g x, hg' x⟩
      have he : Function.invFun ψ.map ∘ slide l u ω ∘ φ.map = g := funext fun x =>
        (congrArg _ (hg' x).symm).trans (hinv (g x))
      exact conicallyContDiffAlongRays_univ.1 (he ▸ h)
    · have hφi : Function.LeftInverse (h ∘ Function.invFun ψ.map ∘ slide l u ω) φ.map := fun x =>
        (congrArg (h ∘ Function.invFun ψ.map) (hg' x).symm).trans
          ((congrArg h (hinv (g x))).trans (hh x))
      have hmaps : MapsTo (slide l (-u) ω ∘ ψ.map) (range g) (range φ.map) := by
        rintro _ ⟨x, rfl⟩
        exact ⟨x, ((congrArg _ (hg' x)).trans (slide_neg_slide hu _)).symm⟩
      have h' := (hφk' _ hφi k).comp_alongRays hge.isOpen_range
        (hω.contDiffAlongRays_comp (hψr hψl)
          (((hψk k).mono (subset_univ _)).alongRays hge.isOpen_range)) hmaps
      have he : (h ∘ Function.invFun ψ.map ∘ slide l u ω) ∘ slide l (-u) ω ∘ ψ.map = h :=
        funext fun z => (congrArg (h ∘ Function.invFun ψ.map) (slide_slide_neg hu _)).trans
          (congrArg h (hinv z))
      exact he ▸ h'
  · have hmem := hω.slide_comp_mem_charts hu hφ fun z hz => hl ⟨z, hz⟩
    have h := isConicallySmoothAtlas_iff.1
      (euclideanCone j Z).str.isConicallySmoothAtlas_charts
    exact (h.2.1.2.2 _ hmem _ hψ g hg).alongRays hge

/-- The charts of a basic together with their slides satisfy the conditions on an atlas with limits
along each ray, if the factor is small along the rays at every chart. -/
theorem IsSlideFactor.exists_isAtlasAlongRays [Fact (Z.rank ≠ ⊤)] (hω : IsSlideFactor ω) (hu : l u = 0)
    (hr : ∀ φ ∈ (euclideanCone j Z).charts, (∃ x, (φ.map x).2 = OpenCone.apex) →
      IsSmallAlongRays (X := Z.carrier) l ω φ.map) :
    ∃ A, IsAtlasAlongRays (euclideanCone j Z).toStratifiedSpace A ∧ (euclideanCone j Z).charts ⊆ A ∧
      ⟨j, Z.toStratifiedSpace, Z.str, slide l u ω⟩ ∈ A := by
  have hc := (euclideanCone j Z).str.isConicallySmoothAtlas_charts.2.1
  have hl : ∀ c : ℝ, l (c • u) = 0 := fun c => by rw [map_smul, hu, smul_zero]
  have hA : (euclideanCone j Z).charts ⊆ {χ | ∃ φ ∈ (euclideanCone j Z).charts, ∃ c : ℝ,
      χ = ⟨φ.dim, φ.link, φ.str, slide l (c • u) ω ∘ φ.map⟩} := fun φ hφ =>
    ⟨φ, hφ, 0, by rw [zero_smul, slide_zero]; rfl⟩
  refine ⟨{χ | ∃ φ ∈ (euclideanCone j Z).charts, ∃ c : ℝ,
    χ = ⟨φ.dim, φ.link, φ.str, slide l (c • u) ω ∘ φ.map⟩}, ⟨?_, ?_, ?_⟩, hA,
      _, identityChart_mem_euclideanCone j Z, 1, by rw [one_smul]; rfl⟩
  · rintro _ ⟨φ, hφ, c, rfl⟩
    exact ⟨(hc.1 φ hφ).1, (hc.1 φ hφ).2.1,
      (hω.isStratifiedOpenEmbedding_slide (hl c)).comp (hc.1 φ hφ).2.2⟩
  · refine hc.2.1.of_isOpen_of_subset ?_ (image_mono hA)
    rintro _ ⟨_, ⟨φ, hφ, c, rfl⟩, rfl⟩
    exact ((hω.isStratifiedOpenEmbedding_slide (hl c)).comp (hc.1 φ hφ).2.2).1.isOpen_range
  · rintro _ ⟨φ, hφ, c, rfl⟩ _ ⟨ψ, hψ, d, rfl⟩ g hg
    refine hω.isTransitionAlongRays (u := c • u + (-(d • u))) ?_ hφ hψ (hr φ hφ) (hr ψ hψ)
      (funext fun x => ?_)
    · rw [map_add, map_neg, hl, hl, neg_zero, add_zero]
    · exact (slide_neg_slide (hl d) (ψ.map (g x))).symm.trans
        ((congrArg (slide l (-(d • u)) ω) (congrFun hg x)).trans (slide_slide (hl c) (φ.map x)))

end Basic

/-- The function `x y / (x² + y²)`, which depends on the direction of `(x, y)` only. -/
def angleFactor (x y : ℝ) : ℝ :=
  x * y / (x ^ 2 + y ^ 2)

theorem abs_angleFactor_le (x y : ℝ) : |angleFactor x y| ≤ 1 := by
  rw [angleFactor, abs_div]
  refine div_le_one_of_le₀ ?_ (abs_nonneg _)
  rw [abs_le, abs_of_nonneg (by positivity)]
  constructor <;> nlinarith [sq_nonneg (x - y), sq_nonneg (x + y)]

theorem angleFactor_mul {t : ℝ} (ht : t ≠ 0) (x y : ℝ) :
    angleFactor (t * x) (t * y) = angleFactor x y := by
  have ht2 : t ^ 2 ≠ 0 := pow_ne_zero 2 ht
  rw [angleFactor, angleFactor, ← mul_div_mul_left (x * y) (x ^ 2 + y ^ 2) ht2]
  congr 1 <;> ring

theorem contDiffAt_angleFactor {y : ℝ × ℝ} (hy : y ≠ 0) :
    ContDiffAt ℝ (⊤ : ℕ∞) (fun y : ℝ × ℝ => angleFactor y.1 y.2) y := by
  refine ContDiffAt.div (by fun_prop) (by fun_prop) fun h => hy ?_
  have h1 : y.1 = 0 := by nlinarith [sq_nonneg y.1, sq_nonneg y.2]
  have h2 : y.2 = 0 := by nlinarith [sq_nonneg y.1, sq_nonneg y.2]
  exact Prod.ext h1 h2

theorem tendsto_angleFactor {α : Type} {f : Filter α} {a b : α → ℝ} {x : ℝ} (hx : x ≠ 0)
    (ha : Tendsto a f (𝓝 x)) (hb : Tendsto b f (𝓝 0)) :
    Tendsto (fun t => angleFactor (a t) (b t)) f (𝓝 0) := by
  have h := (contDiffAt_angleFactor (y := (x, 0)) fun h =>
    hx (congrArg Prod.fst h)).continuousAt.tendsto.comp (ha.prodMk_nhds hb)
  simpa [Function.comp_def, angleFactor] using h

/-- The functions `s A(a(q, s), b(q, s))` are factors of slides, where `A` is the direction factor
and `a` and `b` are smooth without common zeros off `s = 0`. -/
theorem isSlideFactor_mul_angleFactor {a b : ℝ × ℝ → ℝ} (ha : ContDiff ℝ (⊤ : ℕ∞) a)
    (hb : ContDiff ℝ (⊤ : ℕ∞) b) (h : ∀ y : ℝ × ℝ, y.2 ≠ 0 → (a y, b y) ≠ 0) :
    IsSlideFactor fun q s => s * angleFactor (a (q, s)) (b (q, s)) where
  continuous := by
    refine continuous_iff_continuousAt.2 fun y => ?_
    by_cases hy : y.2 = 0
    · rw [ContinuousAt, hy, zero_mul]
      refine squeeze_zero_norm (a := fun y : ℝ × ℝ => |y.2|) (fun z => ?_)
        (continuous_snd.abs.tendsto' _ _ (by simp [hy]))
      rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
      exact mul_le_of_le_one_right (abs_nonneg _) (abs_angleFactor_le _ _)
    · exact continuousAt_snd.mul (ContinuousAt.comp (f := fun y => (a y, b y))
        (contDiffAt_angleFactor (h y hy)).continuousAt
          (ha.continuous.prodMk hb.continuous).continuousAt)
  contDiffOn := fun y hy => (contDiffAt_snd.mul (ContDiffAt.comp (f := fun y => (a y, b y)) y
    (contDiffAt_angleFactor (h y (ne_of_gt hy))) (ha.prodMk hb).contDiffAt)).contDiffWithinAt
  zero := fun q => zero_mul _

theorem tendsto_coe_nhdsGT_zero : Tendsto (fun t : ℝ≥0 => (t : ℝ)) (𝓝[>] 0) (𝓝 0) :=
  (NNReal.continuous_coe.tendsto' _ _ rfl).mono_left nhdsWithin_le_nhds

/-- The factor `s A(q², s)` is small along the rays at every map with a first derivative. -/
theorem isSmallAlongRays_of_contDiffAlongRays {E E' X Y : Type} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [NormedAddCommGroup E'] [NormedSpace ℝ E']
    [TopologicalSpace X] [TopologicalSpace Y] (l : E →ₗ[ℝ] ℝ)
    {g : E' × OpenCone Y → E × OpenCone X} (hg : ConicallyContDiffAlongRays 1 E' E univ g) :
    IsSmallAlongRays l (fun q s => s * angleFactor (q ^ 2) s) g := by
  obtain ⟨-, Dg, -, hlim⟩ := hg
  intro x
  have hA := (l.continuous_of_finiteDimensional.tendsto _).comp (hlim x trivial).2.fst_nhds
  have hR := ((NNReal.continuous_coe.comp OpenCone.continuous_radius).tendsto _).comp
    (hlim x trivial).2.snd_nhds
  have htA := tendsto_coe_nhdsGT_zero.mul hA
  have htR := tendsto_coe_nhdsGT_zero.mul hR
  rw [zero_mul] at htA htR
  have key : Tendsto (fun t : ℝ≥0 => (OpenCone.radius (coneQuotient g (t, x)).2 : ℝ) *
      angleFactor ((l (g (x.1.1, OpenCone.apex)).1 + t * l (coneQuotient g (t, x)).1) ^ 2)
        (t * OpenCone.radius (coneQuotient g (t, x)).2)) (𝓝[>] 0) (𝓝 0) := by
    by_cases hq : l (g (x.1.1, OpenCone.apex)).1 = 0
    · have hc := (isSlideFactor_mul_angleFactor contDiff_fst contDiff_snd
        fun y hy h => hy (congrArg Prod.snd h)).continuous.tendsto
          (0, (OpenCone.radius (Dg x).2 : ℝ))
      have h := tendsto_coe_nhdsGT_zero.mul (hA.pow 2)
      rw [zero_mul] at h
      have h' := hc.comp (h.prodMk_nhds hR)
      simp only [angleFactor, zero_mul, zero_div, mul_zero] at h'
      refine h'.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with t ht
      have ht' : (t : ℝ) ≠ 0 := (NNReal.coe_pos.2 ht).ne'
      rw [hq, zero_add, mul_pow, pow_two (t : ℝ), mul_assoc, angleFactor_mul ht']
      rfl
    · have h := hR.mul (tendsto_angleFactor (pow_ne_zero 2 hq)
        (by simpa using (tendsto_const_nhds.add htA).pow 2) htR)
      rw [mul_zero] at h
      exact h
  refine key.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht' : (t : ℝ) ≠ 0 := (NNReal.coe_pos.2 ht).ne'
  have h1 : l (g (x.1.1, OpenCone.apex)).1 + t * l (coneQuotient g (t, x)).1 =
      l (g (coneRay (t, x))).1 := by
    simp only [coneQuotient, map_smul, map_sub, smul_eq_mul, mul_inv_cancel_left₀ ht']
    ring
  have h2 : (t : ℝ) * OpenCone.radius (coneQuotient g (t, x)).2 =
      OpenCone.radius (g (coneRay (t, x))).2 := by
    simp only [coneQuotient, OpenCone.radius_scale, NNReal.coe_mul, NNReal.coe_inv,
      mul_inv_cancel_left₀ ht']
  rw [h1, ← h2, mul_assoc, inv_mul_cancel_left₀ ht']

section Counterexamples

open ConicallySmoothStratifiedSpace

variable {Z : ConicallySmoothStratifiedSpace} [CompactSpace Z.carrier] {j : ℕ}
  {l : EuclideanSpace ℝ (Fin j) →ₗ[ℝ] ℝ} {u e : EuclideanSpace ℝ (Fin j)}

/-- The slide with the factor `s A(q², s)` is no chart: it has no derivative by joint limits. -/
theorem slide_notMem_charts [Fact (Z.rank ≠ ⊤)] [Nonempty Z.carrier] (hu : u ≠ 0) (he : l e = 1) :
    (⟨j, Z.toStratifiedSpace, Z.str, slide l u fun q s => s * angleFactor (q ^ 2) s⟩ :
      BasicChart ConicallySmoothStructure (euclideanCone j Z).toStratifiedSpace) ∉
        (euclideanCone j Z).charts := by
  intro h
  obtain ⟨z⟩ := ‹Nonempty Z.carrier›
  have hl := ((euclideanCone j Z).str.isStratifiedOpenEmbedding_map h).snd_eq_apex_iff (Y := Z)
    (Z := Z) ⟨(0, OpenCone.apex), rfl⟩
  obtain ⟨-, -, D, -, hD⟩ := (contDiffAlong_of_isSmoothOpenEmbedding (Y := Z) (Z := Z)
    ((euclideanCone j Z).str.transition h (identityChart_mem_euclideanCone j Z) _ rfl) hl).1 1
  have key : ∀ b : ℝ, (D ((0, 0), OpenCone.mk 1 z)).1.2 = angleFactor (b ^ 2) 1 • u := fun b => by
    let γ : ℝ≥0 → ℝ≥0 × ((EuclideanSpace ℝ (Fin j) × EuclideanSpace ℝ (Fin j)) ×
        OpenCone Z.carrier) := fun s => (s ^ 2, (((s * b) • e, 0), OpenCone.mk 1 z))
    have hγ : Tendsto γ (𝓝[>] 0) (𝓝 (0, ((0, 0), OpenCone.mk 1 z))) := by
      have h : Continuous γ := by fun_prop
      exact (h.tendsto' _ _ (by simp [γ])).mono_left nhdsWithin_le_nhds
    refine tendsto_nhds_unique ((hD ((0, 0), OpenCone.mk 1 z) trivial).2.comp
      (tendsto_nhdsWithin_iff.2 ⟨hγ, ?_⟩)).fst_nhds (tendsto_const_nhds.congr' ?_)
    · filter_upwards [self_mem_nhdsWithin] with s hs
      exact ⟨pow_pos hs 2, trivial, trivial⟩
    · filter_upwards [self_mem_nhdsWithin] with s hs
      have hs' : (s : ℝ) ^ 2 ≠ 0 := pow_ne_zero 2 (NNReal.coe_pos.2 hs).ne'
      have h := angleFactor_mul hs' (b ^ 2) 1
      rw [mul_one, ← mul_pow] at h
      simp only [Function.comp_apply, coneQuotient, coneRay, γ]
      simp [he, h, mul_smul, inv_smul_smul₀ hs']
  have h0 := (key 1).symm.trans (key 0)
  norm_num [angleFactor, hu] at h0

/-- The factor `s A(q, s²)` is small along the rays at the identity. -/
theorem isSmallAlongRays_id {X : Type} [TopologicalSpace X] :
    IsSmallAlongRays (X := X) l (fun q s => s * angleFactor q (s ^ 2)) id := by
  intro x
  have key : Tendsto (fun t : ℝ≥0 => (OpenCone.radius x.2 : ℝ) * angleFactor
      (l x.1.1 + t * l x.1.2) ((t * OpenCone.radius x.2) ^ 2)) (𝓝[>] 0) (𝓝 0) := by
    rw [← mul_zero (OpenCone.radius x.2 : ℝ)]
    refine Tendsto.const_mul _ ?_
    by_cases hq : l x.1.1 = 0
    · by_cases hv : l x.1.2 = 0
      · simp [hq, hv, angleFactor]
      refine (tendsto_angleFactor hv tendsto_const_nhds (by
        simpa using tendsto_coe_nhdsGT_zero.mul_const ((OpenCone.radius x.2 : ℝ) ^ 2))).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with t ht
      rw [hq, zero_add, mul_pow, pow_two (t : ℝ), mul_assoc,
        angleFactor_mul (NNReal.coe_pos.2 ht).ne']
    · exact tendsto_angleFactor hq
        (by simpa using tendsto_const_nhds.add (tendsto_coe_nhdsGT_zero.mul_const (l x.1.2)))
        (by simpa using (tendsto_coe_nhdsGT_zero.mul_const (OpenCone.radius x.2 : ℝ)).pow 2)
  refine key.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht' : (t : ℝ) ≠ 0 := (NNReal.coe_pos.2 ht).ne'
  simp only [id, coneRay, map_add, map_smul, smul_eq_mul, OpenCone.radius_scale, NNReal.coe_mul]
  rw [mul_assoc, inv_mul_cancel_left₀ ht']

/-- The composite of the slides with the factors `s²` and `s A(q, s²)` has no continuous derivative:
the limits exist, but the one at the tangent `0` is no limit of the others. -/
theorem not_conicallyContDiffAt_slide_comp {X : Type} [TopologicalSpace X] [Nonempty X]
    (hu : u ≠ 0) (he : l e = 1) :
    ¬ ConicallyContDiffAt (Y := X) (Z := X) 1 (EuclideanSpace ℝ (Fin j)) (EuclideanSpace ℝ (Fin j))
      (slide l u (fun q s => s * angleFactor q (s ^ 2)) ∘ slide 0 e fun _ s => s ^ 2) := by
  rintro ⟨-, D, hD, hlim⟩
  obtain ⟨z⟩ := ‹Nonempty X›
  have key : ∀ (s : ℝ≥0) (v : ℝ), Tendsto (fun t : ℝ≥0 => angleFactor (s + t) t) (𝓝[>] 0) (𝓝 v) →
      (D ((0, (s : ℝ) • e), OpenCone.mk 1 z)).1.2 = (s : ℝ) • e + v • u := fun s v hv => by
    have h := (tendsto_const_nhds (x := (s : ℝ) • e)).add (tendsto_coe_nhdsGT_zero.smul_const e)
    rw [zero_smul, add_zero] at h
    refine tendsto_nhds_unique (hlim ((0, (s : ℝ) • e), OpenCone.mk 1 z)).2.fst_nhds
      ((h.add (hv.smul_const u)).congr' ?_)
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ht' : (t : ℝ) ≠ 0 := (NNReal.coe_pos.2 ht).ne'
    have h := angleFactor_mul ht' (s + t) t
    rw [mul_add] at h
    simp [coneQuotient, coneRay, slide, he, h, pow_two, mul_smul, inv_smul_smul₀ ht']
  have h0 := key 0 (1 / 2) (tendsto_const_nhds.congr' (by
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ht' : (t : ℝ) ≠ 0 := (NNReal.coe_pos.2 ht).ne'
    rw [angleFactor, NNReal.coe_zero, zero_add]
    field_simp
    norm_num))
  have hc : Continuous fun s : ℝ≥0 => (D ((0, (s : ℝ) • e), OpenCone.mk 1 z)).1.2 :=
    (Continuous.comp hD (by fun_prop)).fst.snd
  have h1 := tendsto_coe_nhdsGT_zero.smul_const e
  have h2 := tendsto_nhds_unique ((hc.tendsto 0).mono_left nhdsWithin_le_nhds) (h1.congr' (by
    filter_upwards [self_mem_nhdsWithin] with s hs
    rw [key s 0 (tendsto_angleFactor (NNReal.coe_pos.2 hs).ne'
      (by simpa using tendsto_const_nhds.add tendsto_coe_nhdsGT_zero) tendsto_coe_nhdsGT_zero),
      zero_smul, add_zero]))
  simpa [hu] using h0.symm.trans h2

end Counterexamples

end Conical

open Conical ConicallySmoothStratifiedSpace

/-- **With limits along each ray by itself the conically smooth open embeddings of basics do not
compose**, not even the homeomorphisms of `ℝ² × C(Z)` onto itself. -/
theorem exists_not_isTransitionAlongRays_comp (Z : ConicallySmoothStratifiedSpace)
    [CompactSpace Z.carrier] [Fact (Z.rank ≠ ⊤)] [Nonempty Z.carrier] :
    ∃ f g : EuclideanSpace ℝ (Fin 2) × OpenCone Z.carrier ≃ₜ
        EuclideanSpace ℝ (Fin 2) × OpenCone Z.carrier,
      IsTransitionAlongRays Z Z f ∧ IsTransitionAlongRays Z Z g ∧
        ¬ IsTransitionAlongRays Z Z (fun x => f (g x)) := by
  let l : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] ℝ := (EuclideanSpace.proj (1 : Fin 2)).toLinearMap
  have hu : l (EuclideanSpace.single 0 1) = 0 := by simp [l]
  have hf := isSlideFactor_mul_angleFactor contDiff_fst (contDiff_snd.pow 2)
    fun y hy h => hy (pow_eq_zero_iff two_ne_zero |>.1 (congrArg Prod.snd h))
  have hg : IsSlideFactor fun _ s => s ^ 2 :=
    ⟨by fun_prop, by fun_prop, fun _ => zero_pow two_ne_zero⟩
  have hid := identityChart_mem_euclideanCone 2 Z
  have hgr : IsSmallAlongRays (E := EuclideanSpace ℝ (Fin 2)) (X := Z.carrier) 0 (fun _ s => s ^ 2)
      id := fun x => by
    refine (show Tendsto (fun t : ℝ≥0 => (t : ℝ) * (OpenCone.radius x.2 : ℝ) ^ 2) (𝓝[>] 0) (𝓝 0) by
      simpa using tendsto_coe_nhdsGT_zero.mul_const ((OpenCone.radius x.2 : ℝ) ^ 2)).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ht' : (t : ℝ) ≠ 0 := (NNReal.coe_pos.2 ht).ne'
    simp only [id, coneRay, OpenCone.radius_scale, NNReal.coe_mul]
    field_simp
  have hfr := isSmallAlongRays_id (l := l) (X := Z.carrier)
  refine ⟨hf.homeomorph hu, hg.homeomorph (l := 0) (u := EuclideanSpace.single 1 1) rfl,
    hf.isTransitionAlongRays hu hid hid (fun _ => hfr) (fun _ => hfr) rfl,
    hg.isTransitionAlongRays (l := 0) rfl hid hid (fun _ => hgr) (fun _ => hgr) rfl, fun h => ?_⟩
  exact not_conicallyContDiffAt_slide_comp (l := l) (e := EuclideanSpace.single 1 1)
    (u := EuclideanSpace.single 0 1) (by simp) (by simp [l])
      ((h.2 ⟨(0, OpenCone.apex), rfl⟩).2.1 1)

/-- **With limits along each ray by itself the conically smooth structures are not the maximal
atlases of basics**: the charts of `ℝ² × C(Z)` satisfy the conditions on an atlas, but more charts
can be added. -/
theorem not_maximal_isAtlasAlongRays (Z : ConicallySmoothStratifiedSpace) [CompactSpace Z.carrier]
    [Fact (Z.rank ≠ ⊤)] [Nonempty Z.carrier] :
    IsAtlasAlongRays (euclideanCone 2 Z).toStratifiedSpace (euclideanCone 2 Z).charts ∧
      ¬ Maximal (IsAtlasAlongRays (euclideanCone 2 Z).toStratifiedSpace)
        (euclideanCone 2 Z).charts := by
  let l : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] ℝ := (EuclideanSpace.proj (1 : Fin 2)).toLinearMap
  have hc := (euclideanCone 2 Z).str.isConicallySmoothAtlas_charts.2.1
  obtain ⟨A, hA, hsub, hmem⟩ := (isSlideFactor_mul_angleFactor (contDiff_fst.pow 2) contDiff_snd
    fun y hy h => hy (congrArg Prod.snd h)).exists_isAtlasAlongRays (Z := Z) (l := l)
      (u := EuclideanSpace.single 0 1) (by simp [l]) fun φ hφ hl => by
        have := (hc.1 φ hφ).1
        exact isSmallAlongRays_of_contDiffAlongRays l
          (((contDiffAlong_of_isSmoothOpenEmbedding (Y := ⟨φ.link, φ.str⟩) (Z := Z)
            ((euclideanCone 2 Z).str.transition hφ (identityChart_mem_euclideanCone 2 Z) φ.map rfl)
              ((hc.1 φ hφ).2.2.snd_eq_apex_iff (Y := ⟨φ.link, φ.str⟩) (Z := Z) hl)).1 1).alongRays
                isOpen_univ)
  exact ⟨⟨hc.1, hc.2.1, fun φ hφ ψ hψ => hA.2.2 φ (hsub hφ) ψ (hsub hψ)⟩, fun h =>
    slide_notMem_charts (l := l) (u := EuclideanSpace.single 0 1) (e := EuclideanSpace.single 1 1)
      (by simp) (by simp [l]) (h.2 hA hsub hmem)⟩

end Topology
