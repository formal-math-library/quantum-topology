/-
The maximal atlas and the category of conically smooth maps.
-/
import Canon.Lemmas.Topology.Conical.BasicEmbeddings
import Canon.Topology.Stratified.Conical.Map
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Conically smooth maps compose

A maximal atlas contains the composites of its charts with conically smooth open embeddings of
basics, so every point lies on the cone-locus of a chart, and the charts at a point may be taken
as small as wished. A map is conically smooth exactly when it is so in every pair of charts; so
identities and composites are conically smooth, and open embeddings compose.

## Main results

* `Topology.ConicallySmoothStructure.comp_mem_charts`, `.exists_locus_chart`,
  `.exists_chart_subset`.
* `Topology.isConicallySmoothMap_iff_smoothOn`, `Topology.IsConicallySmoothMap.comp`,
  `Topology.isConicallySmoothMap_id`.
-/

open Set Filter
open scoped NNReal

noncomputable section

namespace Topology

open OpenPartialHomeomorph

/-- A chart reaches a point in the stratum of its cone-locus only from the cone-locus. -/
theorem IsStratifiedOpenEmbedding.snd_eq_apex {E : Type} [TopologicalSpace E]
    {L : StratifiedSpace.{0}} {X P : Type} [TopologicalSpace X] [PartialOrder P]
    {t : C(X, WithUpper P)} {f : E × OpenCone L.carrier → X}
    (hf : IsStratifiedOpenEmbedding (StratifiedSpace.basicStrat E L) t f)
    {z : E × OpenCone L.carrier} {p : E} (h : t (f z) = t (f (p, OpenCone.apex))) :
    z.2 = OpenCone.apex := by
  obtain ⟨-, F, rfl, hF⟩ := hf
  rw [F.comm, F.comm] at h
  have h' := hF (mem_range_self z) (mem_range_self (p, OpenCone.apex)) h
  rcases OpenCone.eq_apex_or_eq_mk z.2 with he | ⟨s, y, hs, he⟩
  · exact he
  · exfalso
    have h'' : L.openConeStrat z.2 = L.openConeStrat OpenCone.apex := h'
    rw [he] at h''
    have h3 : (if s = 0 then WithUpper.toUpper (⊥ : WithBot L.poset) else
        WithUpper.toUpper ((WithUpper.ofUpper (L.strat y) : L.poset) : WithBot L.poset)) =
        WithUpper.toUpper ⊥ := h''
    rw [if_neg hs.ne'] at h3
    exact WithBot.coe_ne_bot (congrArg WithUpper.ofUpper h3)

namespace ConicallySmoothStructure

variable {X : StratifiedSpace.{0}} (a : ConicallySmoothStructure X)

/-- The maximal atlas contains a chart compatible with all of its members. -/
theorem mem_charts_of_compatible (τ : BasicChart ConicallySmoothStructure X)
    (hc : CompactSpace τ.link.carrier) (hr : τ.str.1 < a.1)
    (he : IsStratifiedOpenEmbedding
      (StratifiedSpace.basicStrat (EuclideanSpace ℝ (Fin τ.dim)) τ.link) X.strat τ.map)
    (hout : ∀ φ ∈ a.charts, ∀ k U, EqOn (φ.map ∘ k) τ.map U →
      conicallySmoothLevel.SmoothOn τ.str φ.str (EuclideanSpace ℝ (Fin τ.dim))
        (EuclideanSpace ℝ (Fin φ.dim)) U k)
    (hin : ∀ φ ∈ a.charts, ∀ k U, EqOn (τ.map ∘ k) φ.map U →
      conicallySmoothLevel.SmoothOn φ.str τ.str (EuclideanSpace ℝ (Fin φ.dim))
        (EuclideanSpace ℝ (Fin τ.dim)) U k) :
    τ ∈ a.charts := by
  obtain ⟨-, ⟨h₁, h₂, h₃⟩, hmax⟩ := a.isConicallySmoothAtlas_charts
  refine hmax ⟨?_, ?_, ?_⟩ (subset_insert τ a.charts) (mem_insert τ _)
  · rintro φ (rfl | hφ)
    · exact ⟨hc, a.2.hasRank.exists_length_eq hr, he⟩
    · exact h₁ φ hφ
  · refine TopologicalSpace.isTopologicalBasis_of_isOpen_of_nhds ?_ fun x u hxu hu => ?_
    · rintro _ ⟨φ, rfl | hφ, rfl⟩
      · exact he.1.isOpen_range
      · exact h₂.isOpen (mem_image_of_mem _ hφ)
    · obtain ⟨_, ⟨φ, hφ, rfl⟩, hx, hsub⟩ := h₂.exists_subset_of_mem_open hxu hu
      exact ⟨_, mem_image_of_mem _ (mem_insert_of_mem τ hφ), hx, hsub⟩
  · rintro φ (rfl | hφ) ψ (rfl | hψ) g hg
    · have hid : g = id := funext fun x => he.1.injective (congrFun hg x)
      subst hid
      exact ⟨IsOpenEmbedding.id, smoothOn_id _ _ _,
        fun h hh => (smoothOn_id _ _ _).congr fun x _ => hh x⟩
    · refine ⟨IsOpenEmbedding.of_comp g (a.isOpenEmbedding_map hψ) (hg.symm ▸ he.1),
        hout ψ hψ g univ fun x _ => congrFun hg x, fun h hh => hin ψ hψ h (range g) ?_⟩
      rintro _ ⟨x, rfl⟩
      rw [Function.comp_apply, hh x]
      exact (congrFun hg x).symm
    · refine ⟨IsOpenEmbedding.of_comp g he.1 (hg.symm ▸ a.isOpenEmbedding_map hφ),
        hin φ hφ g univ fun x _ => congrFun hg x, fun h hh => hout φ hφ h (range g) ?_⟩
      rintro _ ⟨x, rfl⟩
      rw [Function.comp_apply, hh x]
      exact (congrFun hg x).symm
    · exact h₃ φ hφ ψ hψ g hg

/-- The composite of a chart with a conically smooth open embedding of a basic with compact link
of rank less than that of the space is a chart. -/
theorem comp_mem_charts {φ : BasicChart ConicallySmoothStructure X} (hφ : φ ∈ a.charts)
    (n : ℕ) {L : StratifiedSpace.{0}} (b : ConicallySmoothStructure L) (hc : CompactSpace L.carrier)
    (hr : b.1 < a.1)
    (σ : EuclideanSpace ℝ (Fin n) × OpenCone L.carrier →
      EuclideanSpace ℝ (Fin φ.dim) × OpenCone φ.link.carrier)
    (hσs : IsStratifiedOpenEmbedding (StratifiedSpace.basicStrat (EuclideanSpace ℝ (Fin n)) L)
      X.strat (φ.map ∘ σ))
    (hσ : conicallySmoothLevel.IsSmoothOpenEmbedding b φ.str (EuclideanSpace ℝ (Fin n))
      (EuclideanSpace ℝ (Fin φ.dim)) σ) :
    (⟨n, L, b, φ.map ∘ σ⟩ : BasicChart ConicallySmoothStructure X) ∈ a.charts := by
  have hφi := (a.isOpenEmbedding_map hφ).injective
  have : Nonempty (EuclideanSpace ℝ (Fin n) × OpenCone L.carrier) := ⟨(0, OpenCone.apex)⟩
  have hinv : Function.LeftInverse (Function.invFun σ) σ :=
    Function.leftInverse_invFun hσ.1.injective
  refine a.mem_charts_of_compatible _ hc hr hσs (fun ψ hψ k U hk => ?_) fun ψ hψ k U hk => ?_
  · have : Nonempty (EuclideanSpace ℝ (Fin ψ.dim) × OpenCone ψ.link.carrier) :=
      ⟨(0, OpenCone.apex)⟩
    have h1 := smoothOn_transition a hφ hψ (Function.invFun ψ.map ∘ φ.map)
      (φ.map ⁻¹' range ψ.map) fun y hy => Function.invFun_eq hy
    refine ((h1.comp (hσ.2.1.mono (subset_univ U))) fun x hx => ⟨k x, hk hx⟩).congr fun x hx => ?_
    refine (a.isOpenEmbedding_map hψ).injective ((hk hx).trans ?_)
    exact (Function.invFun_eq (⟨k x, hk hx⟩ : φ.map (σ x) ∈ range ψ.map)).symm
  · have h1 := smoothOn_transition a hψ hφ (σ ∘ k) U fun y hy => hk hy
    refine (((hσ.2.2 _ hinv).comp h1) fun x _ => mem_range_self _).congr fun x _ => ?_
    exact (hinv (k x)).symm

/-- A point off the cone-locus of a chart lies on the cone-locus of a chart whose link has the
rank of that of a chart of the link. -/
theorem exists_chart_off_locus {φ : BasicChart ConicallySmoothStructure X} (hφ : φ ∈ a.charts)
    (p : EuclideanSpace ℝ (Fin φ.dim)) {t : ℝ≥0} (ht : 0 < t)
    {η : BasicChart ConicallySmoothStructure φ.link} (hη : η ∈ φ.str.charts)
    (v : EuclideanSpace ℝ (Fin η.dim)) :
    ∃ τ ∈ a.charts, τ.str.1 = η.str.1 ∧
      ∃ q, τ.map (q, OpenCone.apex) = φ.map (p, OpenCone.mk t (η.map (v, OpenCone.apex))) := by
  have hlt := a.rank_lt_of_mem hφ
  have := φ.str.compactSpace_link hη
  let n := φ.dim + (1 + η.dim)
  let e : EuclideanSpace ℝ (Fin n) ≃L[ℝ]
      EuclideanSpace ℝ (Fin φ.dim) × ℝ × EuclideanSpace ℝ (Fin η.dim) :=
    ContinuousLinearEquiv.ofFinrankEq (by simp [n])
  let σ : EuclideanSpace ℝ (Fin n) × OpenCone η.link.carrier →
      EuclideanSpace ℝ (Fin φ.dim) × OpenCone φ.link.carrier :=
    fun z => η.coneChart (EuclideanSpace ℝ (Fin φ.dim)) (e z.1, z.2)
  obtain ⟨hσ, hσs⟩ := φ.str.isSmoothOpenEmbedding_coneChart_comp hη e
  refine ⟨_, a.comp_mem_charts hφ n η.str (φ.str.compactSpace_link hη)
    ((φ.str.rank_lt_of_mem hη).trans hlt) σ
    ((a.isStratifiedOpenEmbedding_map hφ).comp hσs) hσ, rfl, e.symm (p, Real.log t, v), ?_⟩
  show φ.map (σ (e.symm (p, Real.log t, v), OpenCone.apex)) = _
  simp only [σ, e.apply_symm_apply, BasicChart.coneChart, Real.exp_log (NNReal.coe_pos.2 ht),
    Real.toNNReal_coe]

/-- Every point lies on the cone-locus of a chart. -/
theorem exists_locus_chart (x : X.carrier) :
    ∃ τ ∈ a.charts, ∃ p, τ.map (p, OpenCone.apex) = x := by
  induction hm : a.1 using WellFoundedLT.induction generalizing X a with
  | _ m ih =>
  obtain ⟨φ, hφ, ⟨⟨p, c⟩, rfl⟩⟩ := a.exists_mem_range_map x
  rcases OpenCone.eq_apex_or_eq_mk c with rfl | ⟨t, y, ht, rfl⟩
  · exact ⟨φ, hφ, p, rfl⟩
  obtain ⟨η, hη, v, rfl⟩ := ih φ.str.1 (hm ▸ a.rank_lt_of_mem hφ) φ.str y rfl
  obtain ⟨τ, hτ, -, hq⟩ := a.exists_chart_off_locus hφ p ht hη v
  exact ⟨τ, hτ, hq⟩

/-- A ball about a point of the cone-locus and a bound on the radius give a chart with the same
link inside any neighbourhood of the point, the cone-locus going into the cone-locus. -/
theorem exists_chart_shrink {φ : BasicChart ConicallySmoothStructure X} (hφ : φ ∈ a.charts)
    (p : EuclideanSpace ℝ (Fin φ.dim)) {N : Set X.carrier} (hN : IsOpen N)
    (hp : φ.map (p, OpenCone.apex) ∈ N) :
    ∃ τ ∈ a.charts, τ.str.1 = φ.str.1 ∧ τ.map (0, OpenCone.apex) = φ.map (p, OpenCone.apex) ∧
      range τ.map ⊆ N ∩ range φ.map ∧
      ∀ q, ∃ q', τ.map (q, OpenCone.apex) = φ.map (q', OpenCone.apex) := by
  have := a.compactSpace_link hφ
  have hφe := a.isOpenEmbedding_map hφ
  obtain ⟨r, ε, hr, hε, hsub⟩ := Conical.exists_ball_shrink_subset p
    ((hN.preimage hφe.continuous).mem_nhds (x := (p, OpenCone.apex)) hp)
  let σ : EuclideanSpace ℝ (Fin φ.dim) × OpenCone φ.link.carrier →
      EuclideanSpace ℝ (Fin φ.dim) × OpenCone φ.link.carrier :=
    fun z => (univBall p r z.1, Conical.shrink ε z.2)
  obtain ⟨hσ, hσs⟩ := φ.str.isSmoothOpenEmbedding_ball_shrink p hr hε
  refine ⟨_, a.comp_mem_charts hφ φ.dim φ.str (a.compactSpace_link hφ) (a.rank_lt_of_mem hφ) σ
    ((a.isStratifiedOpenEmbedding_map hφ).comp hσs) hσ, rfl, ?_, ?_, fun q => ⟨univBall p r q, ?_⟩⟩
  · show φ.map (σ (0, OpenCone.apex)) = _
    simp only [σ, univBall_apply_zero, Conical.shrink_apex]
  · rintro _ ⟨z, rfl⟩
    exact ⟨hsub z, mem_range_self _⟩
  · show φ.map (σ (q, OpenCone.apex)) = _
    simp only [σ, Conical.shrink_apex]

/-- A chart at a point of the cone-locus can be taken inside any neighbourhood of the point. -/
theorem exists_chart_subset {φ : BasicChart ConicallySmoothStructure X} (hφ : φ ∈ a.charts)
    (p : EuclideanSpace ℝ (Fin φ.dim)) {N : Set X.carrier} (hN : IsOpen N)
    (hp : φ.map (p, OpenCone.apex) ∈ N) :
    ∃ τ ∈ a.charts, τ.map (0, OpenCone.apex) = φ.map (p, OpenCone.apex) ∧ range τ.map ⊆ N := by
  obtain ⟨τ, hτ, -, h₀, hsub, -⟩ := a.exists_chart_shrink hφ p hN hp
  exact ⟨τ, hτ, h₀, hsub.trans inter_subset_left⟩

end ConicallySmoothStructure

variable {X Y Z : ConicallySmoothStratifiedSpace}

/-- The condition of `Topology.IsConicallySmoothMap` in the charts, which does not look at the
posets of strata. -/
def IsConicallySmoothInCharts (f : X.carrier → Y.carrier) : Prop :=
  ∀ φ ∈ X.charts, ∀ ψ ∈ Y.charts,
    (∀ p, f (φ.map (p, OpenCone.apex)) ∈ range fun q => ψ.map (q, OpenCone.apex)) →
    ∀ g : EuclideanSpace ℝ (Fin φ.dim) × OpenCone φ.link.carrier →
        EuclideanSpace ℝ (Fin ψ.dim) × OpenCone ψ.link.carrier,
      EqOn (ψ.map ∘ g) (f ∘ φ.map) ((f ∘ φ.map) ⁻¹' range ψ.map) →
        (∀ p, (g (p, OpenCone.apex)).2 = OpenCone.apex) ∧
        (∀ k, ConicallyContDiffAlong k (EuclideanSpace ℝ (Fin φ.dim))
          (EuclideanSpace ℝ (Fin ψ.dim)) ((f ∘ φ.map) ⁻¹' range ψ.map) g) ∧
        ∀ η ∈ φ.str.charts, conicallySmoothLevel.SmoothOn η.str ψ.str
          (EuclideanSpace ℝ (Fin φ.dim) × ℝ × EuclideanSpace ℝ (Fin η.dim))
          (EuclideanSpace ℝ (Fin ψ.dim))
          (η.coneChart (EuclideanSpace ℝ (Fin φ.dim)) ⁻¹' ((f ∘ φ.map) ⁻¹' range ψ.map))
          (g ∘ η.coneChart (EuclideanSpace ℝ (Fin φ.dim)))

/-- A continuous map which takes each stratum into a stratum and is conically smooth in the charts
that it fits is conically smooth in every pair of charts. -/
theorem IsConicallySmoothInCharts.smoothOn {f : X.carrier → Y.carrier}
    (hcharts : IsConicallySmoothInCharts f) (hfc : Continuous f)
    (hs : ∀ x x', X.toStratifiedSpace.strat x = X.toStratifiedSpace.strat x' →
      Y.toStratifiedSpace.strat (f x) = Y.toStratifiedSpace.strat (f x'))
    {φ : BasicChart ConicallySmoothStructure X.toStratifiedSpace} (hφ : φ ∈ X.charts)
    {ψ : BasicChart ConicallySmoothStructure Y.toStratifiedSpace} (hψ : ψ ∈ Y.charts)
    {g : EuclideanSpace ℝ (Fin φ.dim) × OpenCone φ.link.carrier →
      EuclideanSpace ℝ (Fin ψ.dim) × OpenCone ψ.link.carrier}
    (hg : EqOn (ψ.map ∘ g) (f ∘ φ.map) ((f ∘ φ.map) ⁻¹' range ψ.map)) :
    conicallySmoothLevel.SmoothOn φ.str ψ.str (EuclideanSpace ℝ (Fin φ.dim))
      (EuclideanSpace ℝ (Fin ψ.dim)) ((f ∘ φ.map) ⁻¹' range ψ.map) g := by
  refine ConicalLevel.SmoothOn.of_local fun x hx => ?_
  have hφe := X.str.isOpenEmbedding_map hφ
  have hψe := Y.str.isOpenEmbedding_map hψ
  obtain ⟨ψ₀, hψ₀, q, hq⟩ := Y.str.exists_locus_chart (f (φ.map x))
  obtain ⟨ψ', hψ', hq', hψ'sub⟩ := Y.str.exists_chart_subset hψ₀ q hψe.isOpen_range (hq ▸ hx)
  have hψ'e := Y.str.isOpenEmbedding_map hψ'
  obtain ⟨τ₀, hτ₀, p, hp⟩ := X.str.exists_locus_chart (φ.map x)
  obtain ⟨τ, hτ, hpτ, hτsub⟩ := X.str.exists_chart_subset hτ₀ p
    (hφe.isOpen_range.inter ((hψ'e.isOpen_range).preimage hfc))
    ⟨hp ▸ mem_range_self x, hp ▸ ⟨(0, OpenCone.apex), hq'.trans hq⟩⟩
  have : Nonempty (EuclideanSpace ℝ (Fin ψ'.dim) × OpenCone ψ'.link.carrier) :=
    ⟨(0, OpenCone.apex)⟩
  have : Nonempty (EuclideanSpace ℝ (Fin τ.dim) × OpenCone τ.link.carrier) :=
    ⟨(0, OpenCone.apex)⟩
  let g' := Function.invFun ψ'.map ∘ f ∘ τ.map
  have hg' : ∀ z, ψ'.map (g' z) = f (τ.map z) := fun z =>
    Function.invFun_eq (hτsub (mem_range_self z) : τ.map z ∈ _).2
  have hU : (f ∘ τ.map) ⁻¹' range ψ'.map = univ :=
    eq_univ_of_forall fun z => ⟨g' z, hg' z⟩
  have hlocus : ∀ v, f (τ.map (v, OpenCone.apex)) ∈
      range fun w => ψ'.map (w, OpenCone.apex) := by
    intro v
    refine ⟨(g' (v, OpenCone.apex)).1, ?_⟩
    have hsame : Y.toStratifiedSpace.strat (ψ'.map (g' (v, OpenCone.apex))) =
        Y.toStratifiedSpace.strat (ψ'.map (0, OpenCone.apex)) := by
      obtain ⟨-, T, hT, -⟩ := X.str.isStratifiedOpenEmbedding_map hτ
      rw [hg', hq', hq, ← hp, ← hpτ]
      refine hs _ _ ?_
      rw [← hT, T.comm, T.comm]
      rfl
    have h2 := (Y.str.isStratifiedOpenEmbedding_map hψ').snd_eq_apex hsame
    show ψ'.map ((g' (v, OpenCone.apex)).1, OpenCone.apex) = _
    rw [← h2, Prod.mk.eta, hg']
  obtain ⟨hl, halong, haway⟩ := hcharts τ hτ ψ' hψ' hlocus g' fun z _ => hg' z
  rw [hU] at halong haway
  have hg's : conicallySmoothLevel.SmoothOn τ.str ψ'.str (EuclideanSpace ℝ (Fin τ.dim))
      (EuclideanSpace ℝ (Fin ψ'.dim)) univ g' := by
    rw [ConicalLevel.SmoothOn.eq_1]
    refine ⟨(halong 0).continuousOn, fun v _ _ => ⟨univ, isOpen_univ, mem_univ _,
      fun k => (halong k).mono inter_subset_left⟩, haway, fun χ hχ k hk => ?_⟩
    have hemb := isOpenEmbedding_coneChart χ (ψ'.str.isOpenEmbedding_map hχ)
      (EuclideanSpace ℝ (Fin ψ'.dim))
    refine ConicalLevel.SmoothOn.of_source (hemb.toIsEmbedding.continuousOn_iff.2
      (((halong 0).continuousOn.mono inter_subset_left).congr hk)) (fun v hv => ?_) fun η hη => ?_
    · refine χ.apex_notMem_range_coneChart (g' (v, OpenCone.apex)).1 ?_
      rw [← hl v, Prod.mk.eta]
      exact hv.2
    · have h := haway η hη
      rw [ConicalLevel.SmoothOn.eq_1] at h
      exact h.2.2.2 χ hχ (k ∘ η.coneChart _) fun y hy => hk hy
  let k₁ := Function.invFun τ.map ∘ φ.map
  have h₁ := smoothOn_transition X.str hφ hτ k₁ (φ.map ⁻¹' range τ.map)
    fun y hy => Function.invFun_eq hy
  have : Nonempty (EuclideanSpace ℝ (Fin ψ.dim) × OpenCone ψ.link.carrier) := ⟨(0, OpenCone.apex)⟩
  have h₂ := smoothOn_transition Y.str hψ' hψ (Function.invFun ψ.map ∘ ψ'.map) univ
    fun y _ => Function.invFun_eq (hψ'sub (mem_range_self y))
  refine ⟨φ.map ⁻¹' range τ.map, (X.str.isOpenEmbedding_map hτ).isOpen_range.preimage
    hφe.continuous, ⟨(0, OpenCone.apex), hpτ.trans hp⟩, ?_⟩
  refine ((h₂.comp (hg's.comp (h₁.mono inter_subset_right) (mapsTo_univ _ _))
    (mapsTo_univ _ _))).congr fun y hy => hψe.injective ((hg hy.1).trans ?_)
  show f (φ.map y) = ψ.map (Function.invFun ψ.map (ψ'.map (g' (k₁ y))))
  rw [Function.invFun_eq (hψ'sub (mem_range_self _)), hg']
  exact congrArg f (Function.invFun_eq hy.2).symm

/-- A continuous map which is conically smooth in every pair of charts is so in those that it
fits. -/
theorem isConicallySmoothInCharts_of_smoothOn {f : X.carrier → Y.carrier} (hfc : Continuous f)
    (h : ∀ φ ∈ X.charts, ∀ ψ ∈ Y.charts,
      ∀ g : EuclideanSpace ℝ (Fin φ.dim) × OpenCone φ.link.carrier →
          EuclideanSpace ℝ (Fin ψ.dim) × OpenCone ψ.link.carrier,
        EqOn (ψ.map ∘ g) (f ∘ φ.map) ((f ∘ φ.map) ⁻¹' range ψ.map) →
          conicallySmoothLevel.SmoothOn φ.str ψ.str (EuclideanSpace ℝ (Fin φ.dim))
            (EuclideanSpace ℝ (Fin ψ.dim)) ((f ∘ φ.map) ⁻¹' range ψ.map) g) :
    IsConicallySmoothInCharts f := by
  intro φ hφ ψ hψ hlocus g hg
  have hψe := Y.str.isOpenEmbedding_map hψ
  have hl : ∀ p, (g (p, OpenCone.apex)).2 = OpenCone.apex := fun p => by
    obtain ⟨w, hw⟩ := hlocus p
    have h' := hψe.injective (hw.trans (hg (show (p, OpenCone.apex) ∈ (f ∘ φ.map) ⁻¹' range ψ.map
      from ⟨_, hw⟩)).symm)
    rw [← h']
  have hs := h φ hφ ψ hψ g hg
  refine ⟨hl, fun k => ?_, fun η hη => ?_⟩
  · have := X.str.compactSpace_link hφ
    refine ConicallyContDiffAlong.of_local
      (hψe.isOpen_range.preimage (hfc.comp (X.str.isOpenEmbedding_map hφ).continuous))
      hs.continuousOn fun p hp => ?_
    rw [ConicalLevel.SmoothOn.eq_1] at hs
    obtain ⟨W, hW, hpW, hA⟩ := hs.2.1 p hp (hl p)
    exact ⟨W, hW, hpW, hA k⟩
  · rw [ConicalLevel.SmoothOn.eq_1] at hs
    exact hs.2.2.1 η hη

/-- A conically smooth map is conically smooth in every pair of charts. -/
theorem IsConicallySmoothMap.smoothOn {f : X.carrier → Y.carrier} (hf : IsConicallySmoothMap f)
    {φ : BasicChart ConicallySmoothStructure X.toStratifiedSpace} (hφ : φ ∈ X.charts)
    {ψ : BasicChart ConicallySmoothStructure Y.toStratifiedSpace} (hψ : ψ ∈ Y.charts)
    {g : EuclideanSpace ℝ (Fin φ.dim) × OpenCone φ.link.carrier →
      EuclideanSpace ℝ (Fin ψ.dim) × OpenCone ψ.link.carrier}
    (hg : EqOn (ψ.map ∘ g) (f ∘ φ.map) ((f ∘ φ.map) ⁻¹' range ψ.map)) :
    conicallySmoothLevel.SmoothOn φ.str ψ.str (EuclideanSpace ℝ (Fin φ.dim))
      (EuclideanSpace ℝ (Fin ψ.dim)) ((f ∘ φ.map) ⁻¹' range ψ.map) g := by
  obtain ⟨⟨F, rfl⟩, hcharts⟩ := hf
  refine IsConicallySmoothInCharts.smoothOn hcharts F.toContinuousMap.continuous
    (fun x x' h => ?_) hφ hψ hg
  rw [F.comm, F.comm, h]

/-- A map is conically smooth exactly when it is a stratified map which is conically smooth in
every pair of charts. -/
theorem isConicallySmoothMap_iff_smoothOn {f : X.carrier → Y.carrier} :
    IsConicallySmoothMap f ↔
      (∃ F : StratifiedHom X.toStratifiedSpace.strat Y.toStratifiedSpace.strat,
        ⇑F.toContinuousMap = f) ∧
      ∀ φ ∈ X.charts, ∀ ψ ∈ Y.charts,
        ∀ g : EuclideanSpace ℝ (Fin φ.dim) × OpenCone φ.link.carrier →
            EuclideanSpace ℝ (Fin ψ.dim) × OpenCone ψ.link.carrier,
          EqOn (ψ.map ∘ g) (f ∘ φ.map) ((f ∘ φ.map) ⁻¹' range ψ.map) →
            conicallySmoothLevel.SmoothOn φ.str ψ.str (EuclideanSpace ℝ (Fin φ.dim))
              (EuclideanSpace ℝ (Fin ψ.dim)) ((f ∘ φ.map) ⁻¹' range ψ.map) g :=
  ⟨fun hf => ⟨hf.1, fun _ hφ _ hψ _ hg => hf.smoothOn hφ hψ hg⟩, fun ⟨⟨F, hF⟩, h⟩ =>
    ⟨⟨F, hF⟩, isConicallySmoothInCharts_of_smoothOn (hF ▸ F.toContinuousMap.continuous) h⟩⟩

/-- The identity is conically smooth. -/
theorem isConicallySmoothMap_id : IsConicallySmoothMap (id : X.carrier → X.carrier) :=
  isConicallySmoothMap_iff_smoothOn.2
    ⟨⟨⟨ContinuousMap.id _, ContinuousMap.id _, fun _ => rfl⟩, rfl⟩,
      fun _ hφ _ hψ g hg => smoothOn_transition X.str hφ hψ g _ hg⟩

/-- Conically smooth maps compose. -/
theorem IsConicallySmoothMap.comp {h : Y.carrier → Z.carrier} {f : X.carrier → Y.carrier}
    (hh : IsConicallySmoothMap h) (hf : IsConicallySmoothMap f) : IsConicallySmoothMap (h ∘ f) := by
  obtain ⟨F, hF⟩ := hf.1
  obtain ⟨H, hH⟩ := hh.1
  refine isConicallySmoothMap_iff_smoothOn.2 ⟨⟨⟨H.toContinuousMap.comp F.toContinuousMap,
    H.base.comp F.base, fun x => ?_⟩, ?_⟩, fun φ hφ χ hχ g hg => ?_⟩
  · show Z.toStratifiedSpace.strat (H.toContinuousMap (F.toContinuousMap x)) = H.base (F.base _)
    rw [H.comm, F.comm]
  · rw [← hF, ← hH]
    rfl
  have hfc : Continuous f := hF ▸ F.toContinuousMap.continuous
  refine ConicalLevel.SmoothOn.of_local fun x hx => ?_
  obtain ⟨ψ, hψ, hxψ⟩ := Y.str.exists_mem_range_map (f (φ.map x))
  have : Nonempty (EuclideanSpace ℝ (Fin ψ.dim) × OpenCone ψ.link.carrier) := ⟨(0, OpenCone.apex)⟩
  have : Nonempty (EuclideanSpace ℝ (Fin χ.dim) × OpenCone χ.link.carrier) := ⟨(0, OpenCone.apex)⟩
  have h₁ := hf.smoothOn hφ hψ (g := Function.invFun ψ.map ∘ f ∘ φ.map)
    fun y hy => Function.invFun_eq hy
  have h₂ := hh.smoothOn hψ hχ (g := Function.invFun χ.map ∘ h ∘ ψ.map)
    fun y hy => Function.invFun_eq hy
  refine ⟨(f ∘ φ.map) ⁻¹' range ψ.map, (Y.str.isOpenEmbedding_map hψ).isOpen_range.preimage
    (hfc.comp (X.str.isOpenEmbedding_map hφ).continuous), hxψ, ?_⟩
  refine (h₂.comp (h₁.mono inter_subset_right) fun y hy => ?_).congr fun y hy => ?_
  · show h (ψ.map (Function.invFun ψ.map (f (φ.map y)))) ∈ range χ.map
    rw [show ψ.map (Function.invFun ψ.map (f (φ.map y))) = f (φ.map y) from
      Function.invFun_eq hy.2]
    exact hy.1
  · refine (Z.str.isOpenEmbedding_map hχ).injective ((hg hy.1).trans ?_)
    show h (f (φ.map y)) =
      χ.map (Function.invFun χ.map (h (ψ.map (Function.invFun ψ.map (f (φ.map y))))))
    rw [show ψ.map (Function.invFun ψ.map (f (φ.map y))) = f (φ.map y) from
      Function.invFun_eq hy.2]
    exact (Function.invFun_eq (hy.1 : h (f (φ.map y)) ∈ range χ.map)).symm

/-- The whole space is a stratified subspace. -/
theorem isStratifiedSubspace_univ (Y : ConicallySmoothStratifiedSpace) :
    IsStratifiedSubspace Y univ := by
  rw [IsStratifiedSubspace]
  intro y _
  obtain ⟨τ, hτ, p, hp⟩ := Y.str.exists_locus_chart y
  obtain ⟨ψ, hψ, hψp, -⟩ := Y.str.exists_chart_subset hτ p isOpen_univ (mem_univ _)
  refine ⟨ψ, hψ, ⊤, univ, hψp.trans hp, isClosed_univ, (eq_univ_of_forall fun z => ?_).symm,
    isStratifiedSubspace_univ _⟩
  refine mem_prod.2 ⟨trivial, ?_⟩
  rcases OpenCone.eq_apex_or_eq_mk z.2 with h | ⟨t, y, -, h⟩
  · exact Or.inl h
  · exact Or.inr ⟨t, trivial, y, trivial, h.symm⟩
termination_by Y.str.1
decreasing_by exact conicallySmoothLevel.rank_link_lt Y.str ψ hψ

/-- An open set is a stratified subspace. -/
theorem isStratifiedSubspace_of_isOpen {Y : ConicallySmoothStratifiedSpace} {A : Set Y.carrier}
    (hA : IsOpen A) : IsStratifiedSubspace Y A := by
  rw [IsStratifiedSubspace]
  intro y hy
  obtain ⟨τ, hτ, p, hp⟩ := Y.str.exists_locus_chart y
  obtain ⟨ψ, hψ, hψp, hψs⟩ := Y.str.exists_chart_subset hτ p hA (hp ▸ hy)
  refine ⟨ψ, hψ, ⊤, univ, hψp.trans hp, isClosed_univ, ?_, isStratifiedSubspace_univ _⟩
  rw [(eq_univ_of_forall fun z => hψs (mem_range_self z) : ψ.map ⁻¹' A = univ)]
  symm
  refine eq_univ_of_forall fun z => mem_prod.2 ⟨trivial, ?_⟩
  rcases OpenCone.eq_apex_or_eq_mk z.2 with h | ⟨t, y, -, h⟩
  · exact Or.inl h
  · exact Or.inr ⟨t, trivial, y, trivial, h.symm⟩

/-- The identity is an open embedding. -/
theorem isConicallySmoothOpenEmbedding_id :
    IsConicallySmoothOpenEmbedding (id : X.carrier → X.carrier) :=
  ⟨⟨isConicallySmoothMap_id, IsEmbedding.id, fun _ _ h => h,
    fun _ _ _ hg => hg, isStratifiedSubspace_of_isOpen (by simp)⟩, IsOpenMap.id⟩

/-- Open embeddings compose. -/
theorem IsConicallySmoothOpenEmbedding.comp {h : Y.carrier → Z.carrier} {f : X.carrier → Y.carrier}
    (hh : IsConicallySmoothOpenEmbedding h) (hf : IsConicallySmoothOpenEmbedding f) :
    IsConicallySmoothOpenEmbedding (h ∘ f) := by
  have hopen := hh.2.comp hf.2
  replace hh := hh.1
  replace hf := hf.1
  obtain ⟨F, hF⟩ := hf.1.1
  refine ⟨⟨hh.1.comp hf.1, hh.2.1.comp hf.2.1,
    fun x x' h => hf.2.2.1 x x' (hh.2.2.1 (f x) (f x') h),
    fun W g hG hg => hf.2.2.2.1 W g hG (hh.2.2.2.1 W (f ∘ g) ?_ hg),
    isStratifiedSubspace_of_isOpen hopen.isOpen_range⟩, hopen⟩
  obtain ⟨G, hG⟩ := hG
  refine ⟨⟨F.toContinuousMap.comp G.toContinuousMap, F.base.comp G.base, fun w => ?_⟩, ?_⟩
  · show Y.toStratifiedSpace.strat (F.toContinuousMap (G.toContinuousMap w)) = F.base (G.base _)
    rw [F.comm, G.comm]
  · rw [← hF, ← hG]
    rfl

/-- It suffices to test conical smoothness in charts around each point. -/
theorem isConicallySmoothMap_of_cover {f : X.carrier → Y.carrier}
    (F : StratifiedHom X.toStratifiedSpace.strat Y.toStratifiedSpace.strat)
    (hF : ⇑F.toContinuousMap = f)
    (h : ∀ x, ∃ φ ∈ X.charts, ∃ ψ ∈ Y.charts, x ∈ range φ.map ∧
      ∃ g : EuclideanSpace ℝ (Fin φ.dim) × OpenCone φ.link.carrier →
          EuclideanSpace ℝ (Fin ψ.dim) × OpenCone ψ.link.carrier,
        ψ.map ∘ g = f ∘ φ.map ∧ conicallySmoothLevel.SmoothOn φ.str ψ.str
          (EuclideanSpace ℝ (Fin φ.dim)) (EuclideanSpace ℝ (Fin ψ.dim)) univ g) :
    IsConicallySmoothMap f := by
  refine isConicallySmoothMap_iff_smoothOn.2 ⟨⟨F, hF⟩, fun φ' hφ' ψ' hψ' g' hg' => ?_⟩
  refine ConicalLevel.SmoothOn.of_local fun y hy => ?_
  obtain ⟨φ, hφ, ψ, hψ, hx, g, hg, hgs⟩ := h (φ'.map y)
  have : Nonempty (EuclideanSpace ℝ (Fin φ.dim) × OpenCone φ.link.carrier) := ⟨(0, OpenCone.apex)⟩
  have : Nonempty (EuclideanSpace ℝ (Fin ψ'.dim) × OpenCone ψ'.link.carrier) :=
    ⟨(0, OpenCone.apex)⟩
  have h₁ := smoothOn_transition X.str hφ' hφ (Function.invFun φ.map ∘ φ'.map)
    (φ'.map ⁻¹' range φ.map) fun z hz => Function.invFun_eq hz
  have h₂ := smoothOn_transition Y.str hψ hψ' (Function.invFun ψ'.map ∘ ψ.map)
    (ψ.map ⁻¹' range ψ'.map) fun z hz => Function.invFun_eq hz
  have heq : ∀ z ∈ φ'.map ⁻¹' range φ.map,
      ψ.map (g (Function.invFun φ.map (φ'.map z))) = f (φ'.map z) := fun z hz =>
    (congrFun hg _).trans (congrArg f (Function.invFun_eq hz))
  refine ⟨φ'.map ⁻¹' range φ.map, (X.str.isOpenEmbedding_map hφ).isOpen_range.preimage
    (X.str.isOpenEmbedding_map hφ').continuous, hx, ?_⟩
  refine ((h₂.comp ((hgs.comp h₁ (mapsTo_univ _ _)).mono inter_subset_right) fun z hz => ?_)).congr
    fun z hz => (Y.str.isOpenEmbedding_map hψ').injective ((hg' hz.1).trans ?_)
  · show ψ.map (g (Function.invFun φ.map (φ'.map z))) ∈ range ψ'.map
    rw [heq z hz.2]
    exact hz.1
  · show f (φ'.map z) =
      ψ'.map (Function.invFun ψ'.map (ψ.map (g (Function.invFun φ.map (φ'.map z)))))
    rw [heq z hz.2]
    exact (Function.invFun_eq hz.1).symm

/-- A smooth open embedding which reflects the order of the strata and has smooth local inverses
in charts is an open embedding of conically smooth stratified spaces. -/
theorem isConicallySmoothOpenEmbedding_of_localInverse {f : X.carrier → Y.carrier}
    (hf : IsConicallySmoothMap f)
    (hopen : IsOpenEmbedding f)
    (hle : ∀ x x', Y.toStratifiedSpace.strat (f x) ≤ Y.toStratifiedSpace.strat (f x') →
      X.toStratifiedSpace.strat x ≤ X.toStratifiedSpace.strat x')
    (h : ∀ x, ∃ φ ∈ X.charts, ∃ ψ ∈ Y.charts,
      ∃ U : Set (EuclideanSpace ℝ (Fin ψ.dim) × OpenCone ψ.link.carrier),
      ∃ k : EuclideanSpace ℝ (Fin ψ.dim) × OpenCone ψ.link.carrier →
          EuclideanSpace ℝ (Fin φ.dim) × OpenCone φ.link.carrier,
        IsOpen U ∧ f x ∈ ψ.map '' U ∧ EqOn (f ∘ φ.map ∘ k) ψ.map U ∧
          conicallySmoothLevel.SmoothOn ψ.str φ.str (EuclideanSpace ℝ (Fin ψ.dim))
            (EuclideanSpace ℝ (Fin φ.dim)) U k) :
    IsConicallySmoothOpenEmbedding f := by
  refine ⟨⟨hf, hopen.toIsEmbedding, hle, fun W g hG hg => ?_,
    isStratifiedSubspace_of_isOpen hopen.isOpen_range⟩, hopen.isOpenMap⟩
  obtain ⟨G, hG⟩ := hG
  have hgc : Continuous (f ∘ g) := hopen.continuous.comp (hG ▸ G.toContinuousMap.continuous)
  choose φ hφ ψ hψ U k hU hfx hk hks using fun w => h (g w)
  have hlocal : ∀ w, ∃ τ ∈ W.charts, w ∈ range τ.map ∧
      range τ.map ⊆ (f ∘ g) ⁻¹' ((ψ w).map '' U w) := by
    intro w
    obtain ⟨τ₀, hτ₀, p, rfl⟩ := W.str.exists_locus_chart w
    obtain ⟨τ, hτ, hτp, hτs⟩ := W.str.exists_chart_subset hτ₀ p
      (((Y.str.isOpenEmbedding_map (hψ _)).isOpenMap _ (hU _)).preimage hgc) (hfx _)
    exact ⟨τ, hτ, ⟨_, hτp⟩, hτs⟩
  refine isConicallySmoothMap_of_cover G hG fun w => ?_
  obtain ⟨τ, hτ, hwτ, hτs⟩ := hlocal w
  have : Nonempty (EuclideanSpace ℝ (Fin (ψ w).dim) × OpenCone (ψ w).link.carrier) :=
    ⟨(0, OpenCone.apex)⟩
  have hψe := Y.str.isOpenEmbedding_map (hψ w)
  let l := Function.invFun (ψ w).map ∘ (f ∘ g) ∘ τ.map
  have hl : ∀ z, (ψ w).map (l z) = f (g (τ.map z)) := fun z =>
    Function.invFun_eq (image_subset_range _ _ (hτs (mem_range_self z)))
  have hlU : ∀ z, l z ∈ U w := fun z => by
    obtain ⟨u, hu, hu'⟩ := hτs (mem_range_self z)
    rw [← hψe.injective (hu'.trans (hl z).symm)]
    exact hu
  refine ⟨τ, hτ, φ w, hφ w, hwτ, k w ∘ l, funext fun z => ?_, ?_⟩
  · exact hopen.injective ((hk w (hlU z)).trans (hl z))
  · have hls := hg.smoothOn hτ (hψ w) (g := l) fun z _ => hl z
    have huniv : ((f ∘ g) ∘ τ.map) ⁻¹' range (ψ w).map = univ :=
      eq_univ_of_forall fun z => ⟨l z, hl z⟩
    rw [huniv] at hls
    exact (hks w).comp hls fun z _ => hlU z

end Topology
