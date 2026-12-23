/-
Conically smooth open embeddings of basics into basics.
-/
import Canon.Lemmas.Topology.Conical.Radial
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Small basics inside a basic

A chart of the link gives an open embedding of a basic off the cone-locus of another; a ball and
a bound on the radius give one of a basic into itself.  So every point of a basic lies in the
image of such an embedding inside any neighbourhood.

## Main results

* `Topology.ConicallySmoothStructure.isSmoothOpenEmbedding_coneChart_comp`.
* `Topology.ConicallySmoothStructure.isSmoothOpenEmbedding_base_shrink`,
  `Topology.ConicallySmoothStructure.isSmoothOpenEmbedding_ball_shrink`.
* `Topology.Conical.exists_ball_shrink_subset`.
-/

open Set Filter
open scoped NNReal

noncomputable section

namespace Topology

open OpenPartialHomeomorph

theorem IsStratifiedOpenEmbedding.comp {X Y Z P Q R : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] [TopologicalSpace Z] [PartialOrder P] [PartialOrder Q] [PartialOrder R]
    {s : C(X, WithUpper P)} {t : C(Y, WithUpper Q)} {r : C(Z, WithUpper R)} {f : X → Y}
    {g : Y → Z} (hg : IsStratifiedOpenEmbedding t r g) (hf : IsStratifiedOpenEmbedding s t f) :
    IsStratifiedOpenEmbedding s r (g ∘ f) := by
  obtain ⟨hge, G, rfl, hG⟩ := hg
  obtain ⟨hfe, F, rfl, hF⟩ := hf
  refine ⟨hge.comp hfe, ⟨G.toContinuousMap.comp F.toContinuousMap, G.base.comp F.base, fun x => ?_⟩,
    rfl, hG.comp hF ?_⟩
  · show r (G.toContinuousMap (F.toContinuousMap x)) = G.base (F.base (s x))
    rw [G.comm, F.comm]
  · rintro _ ⟨x, rfl⟩
    exact ⟨_, F.comm x⟩

theorem StratifiedSpace.continuous_coe_withBot (P : Type*) [PartialOrder P] :
    Continuous fun p : WithUpper P =>
      WithUpper.toUpper ((WithUpper.ofUpper p : P) : WithBot P) := by
  refine IsUpper.continuous_iff_Iic.2 fun w => ?_
  rcases hw : WithUpper.ofUpper w with _ | q
  · convert isClosed_empty
    ext p
    refine iff_of_false (fun hp => ?_) id
    have hp' : ((WithUpper.ofUpper p : P) : WithBot P) ≤ WithUpper.ofUpper w := hp
    rw [hw] at hp'
    exact WithBot.coe_ne_bot (le_bot_iff.1 hp')
  · convert isClosed_Iic (a := WithUpper.toUpper q) using 1
    ext p
    refine Iff.intro (fun hp => ?_) fun hp => ?_
    · have hp' : ((WithUpper.ofUpper p : P) : WithBot P) ≤ WithUpper.ofUpper w := hp
      rw [hw] at hp'
      exact WithBot.coe_le_coe.1 hp'
    · show ((WithUpper.ofUpper p : P) : WithBot P) ≤ WithUpper.ofUpper w
      rw [hw]
      exact WithBot.coe_le_coe.2 hp

/-- Every neighbourhood of a point of the cone-locus contains the product of a small ball with a
small cone. -/
theorem Conical.exists_ball_shrink_subset {X : Type} [TopologicalSpace X] [CompactSpace X] {d : ℕ}
    (p : EuclideanSpace ℝ (Fin d)) {N : Set (EuclideanSpace ℝ (Fin d) × OpenCone X)}
    (hN : N ∈ 𝓝 (p, OpenCone.apex)) :
    ∃ r ε : ℝ, 0 < r ∧ 0 < ε ∧
      ∀ z : EuclideanSpace ℝ (Fin d) × OpenCone X, (univBall p r z.1, shrink ε z.2) ∈ N := by
  obtain ⟨V, hV, W, hW, hVW⟩ := mem_nhds_prod_iff.1 hN
  obtain ⟨r, hr, hrV⟩ := Metric.mem_nhds_iff.1 hV
  have hle : (𝓝 (0 : ℝ≥0)).comap OpenCone.radius ≤ 𝓝 (OpenCone.apex : OpenCone X) :=
    OpenCone.tendsto_nhds_apex (f := id) tendsto_comap
  obtain ⟨v, hv, hvW⟩ := hle hW
  obtain ⟨ε, hε, hεv⟩ := Metric.mem_nhds_iff.1 hv
  refine ⟨r, ε, hr, hε, fun z => hVW ⟨hrV ?_, hvW (hεv ?_)⟩⟩
  · exact univBall_target p hr ▸ (univBall p r).map_source (univBall_source p r ▸ mem_univ z.1)
  · have := radius_shrink_lt hε z.2
    simpa [Metric.mem_ball, NNReal.dist_eq] using this

namespace ConicallySmoothStructure

variable {X : StratifiedSpace.{0}} (a : ConicallySmoothStructure X)

theorem compactSpace_link {φ : BasicChart ConicallySmoothStructure X} (hφ : φ ∈ a.charts) :
    CompactSpace φ.link.carrier :=
  (a.isConicallySmoothAtlas_charts.2.1.1 φ hφ).1

theorem isStratifiedOpenEmbedding_map {φ : BasicChart ConicallySmoothStructure X}
    (hφ : φ ∈ a.charts) :
    IsStratifiedOpenEmbedding
      (StratifiedSpace.basicStrat (EuclideanSpace ℝ (Fin φ.dim)) φ.link) X.strat φ.map :=
  (a.isConicallySmoothAtlas_charts.2.1.1 φ hφ).2.2

/-- A chart of the link, with linear coordinates, as an open embedding of a basic off the
cone-locus of another. -/
theorem isSmoothOpenEmbedding_coneChart_comp {η : BasicChart ConicallySmoothStructure X}
    (hη : η ∈ a.charts) {n d : ℕ} (e : EuclideanSpace ℝ (Fin n) ≃L[ℝ]
      EuclideanSpace ℝ (Fin d) × ℝ × EuclideanSpace ℝ (Fin η.dim)) :
    conicallySmoothLevel.IsSmoothOpenEmbedding η.str a (EuclideanSpace ℝ (Fin n))
      (EuclideanSpace ℝ (Fin d))
      (fun z => η.coneChart (EuclideanSpace ℝ (Fin d)) (e z.1, z.2)) ∧
    IsStratifiedOpenEmbedding (StratifiedSpace.basicStrat (EuclideanSpace ℝ (Fin n)) η.link)
      (StratifiedSpace.basicStrat (EuclideanSpace ℝ (Fin d)) X)
      (fun z => η.coneChart (EuclideanSpace ℝ (Fin d)) (e z.1, z.2)) := by
  have := a.compactSpace_link hη
  let σ : EuclideanSpace ℝ (Fin n) × OpenCone η.link.carrier →
      EuclideanSpace ℝ (Fin d) × OpenCone X.carrier :=
    fun z => η.coneChart (EuclideanSpace ℝ (Fin d)) (e z.1, z.2)
  have hcone := isOpenEmbedding_coneChart η (a.isOpenEmbedding_map hη)
    (EuclideanSpace ℝ (Fin d))
  have hσe : IsOpenEmbedding σ :=
    hcone.comp (e.toHomeomorph.prodCongr (Homeomorph.refl _)).isOpenEmbedding
  have hσ : conicallySmoothLevel.IsSmoothOpenEmbedding η.str a (EuclideanSpace ℝ (Fin n))
      (EuclideanSpace ℝ (Fin d)) σ := by
    refine ⟨hσe, (smoothOn_coneChart a hη _ univ).comp
      (Conical.smoothOn_base η.str isOpen_univ e.contDiff.contDiffOn (mapsTo_univ _ _))
      (mapsTo_univ _ _), fun h hh => ?_⟩
    refine ConicalLevel.SmoothOn.of_source ?_ ?_ fun ψ hψ => ?_
    · intro z hz
      obtain ⟨w, rfl⟩ := hz
      refine (ContinuousAt.continuousWithinAt ?_)
      rw [← hσe.continuousAt_iff (g := h)]
      exact continuousAt_id.congr (Eventually.of_forall fun w => (hh w).symm)
    · rintro q ⟨w, hw⟩
      exact η.snd_coneChart_ne_apex _ (congrArg Prod.snd hw)
    · have := a.compactSpace_link hψ
      refine (((Conical.smoothOn_base η.str isOpen_univ e.symm.contDiff.contDiffOn
        (mapsTo_univ _ _)).comp (smoothOn_coneCoordinates a hψ hη _
          (coneCoordinates η (ψ.coneChart _))
          (ψ.coneChart (EuclideanSpace ℝ (Fin d)) ⁻¹' range σ) fun w hw => ?_)
        (mapsTo_univ _ _))).congr fun w hw => ?_
      · obtain ⟨u, hu⟩ := hw
        exact eqOn_coneCoordinates η _ ⟨_, hu⟩
      · obtain ⟨u, hu⟩ := hw
        show h (ψ.coneChart _ w) =
          (e.symm (coneCoordinates η (ψ.coneChart _) w).1, (coneCoordinates η (ψ.coneChart _) w).2)
        have hc : coneCoordinates η (ψ.coneChart _) w = (e u.1, u.2) :=
          hcone.injective ((eqOn_coneCoordinates η _ ⟨_, hu⟩).trans hu.symm)
        rw [hc, e.symm_apply_apply, ← hu]
        exact hh u
  have hσs : IsStratifiedOpenEmbedding
      (StratifiedSpace.basicStrat (EuclideanSpace ℝ (Fin n)) η.link)
      (StratifiedSpace.basicStrat (EuclideanSpace ℝ (Fin d)) X) σ := by
    obtain ⟨-, F, hF, hFi⟩ := a.isStratifiedOpenEmbedding_map hη
    refine ⟨hσe, ⟨⟨σ, hσe.continuous⟩,
      ⟨_, (StratifiedSpace.continuous_coe_withBot X.poset).comp F.base.continuous⟩,
      fun z => ?_⟩, rfl, ?_⟩
    · show X.openConeStrat (OpenCone.mk _ (η.map ((e z.1).2.2, z.2))) =
        WithUpper.toUpper (((WithUpper.ofUpper (F.base (η.link.openConeStrat z.2)) : X.poset) :
          WithBot X.poset))
      refine (if_neg (Real.toNNReal_pos.2 (Real.exp_pos _)).ne').trans ?_
      have h : X.strat (η.map ((e z.1).2.2, z.2)) = F.base (η.link.openConeStrat z.2) := by
        rw [← hF]
        exact F.comm ((e z.1).2.2, z.2)
      rw [h]
    · rintro q ⟨z, rfl⟩ q' ⟨z', rfl⟩ h
      exact hFi ⟨((0 : EuclideanSpace ℝ (Fin η.dim)), z.2), rfl⟩
        ⟨((0 : EuclideanSpace ℝ (Fin η.dim)), z'.2), rfl⟩
        (WithUpper.ofUpper.injective (WithBot.coe_injective (congrArg WithUpper.ofUpper h)))
  exact ⟨hσ, hσs⟩

/-- A diffeomorphism of `ℝ^m` onto an open part of `ℝ^d` and a bound on the radius give an open
embedding of a basic into another with the same link. -/
theorem isSmoothOpenEmbedding_base_shrink [CompactSpace X.carrier] {m d : ℕ}
    (ρ : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin m)) (EuclideanSpace ℝ (Fin d)))
    (hs : ρ.source = univ) (hρ : ContDiff ℝ (⊤ : ℕ∞) ρ)
    (hρ' : ContDiffOn ℝ (⊤ : ℕ∞) ρ.symm ρ.target) {ε : ℝ} (hε : 0 < ε) :
    conicallySmoothLevel.IsSmoothOpenEmbedding a a (EuclideanSpace ℝ (Fin m))
      (EuclideanSpace ℝ (Fin d)) (fun z => (ρ z.1, Conical.shrink ε z.2)) ∧
    IsStratifiedOpenEmbedding (StratifiedSpace.basicStrat (EuclideanSpace ℝ (Fin m)) X)
      (StratifiedSpace.basicStrat (EuclideanSpace ℝ (Fin d)) X)
      (fun z => (ρ z.1, Conical.shrink ε z.2)) := by
  let σ : EuclideanSpace ℝ (Fin m) × OpenCone X.carrier →
      EuclideanSpace ℝ (Fin d) × OpenCone X.carrier :=
    fun z => (ρ z.1, Conical.shrink ε z.2)
  have hσe : IsOpenEmbedding σ :=
    (ρ.isOpenEmbedding hs).prodMap (Conical.isOpenEmbedding_shrink hε)
  have hshrink : conicallySmoothLevel.SmoothOn a a (EuclideanSpace ℝ (Fin m))
      (EuclideanSpace ℝ (Fin m)) univ fun z => (z.1, Conical.shrink ε z.2) :=
    Conical.smoothOn_shrink a hε
  have hexpand := Conical.smoothOn_expand a (E := EuclideanSpace ℝ (Fin m)) ε
  have hσ : conicallySmoothLevel.IsSmoothOpenEmbedding a a (EuclideanSpace ℝ (Fin m))
      (EuclideanSpace ℝ (Fin d)) σ := by
    refine ⟨hσe, (Conical.smoothOn_base a isOpen_univ hρ.contDiffOn
      (mapsTo_univ _ _)).comp hshrink (mapsTo_univ _ _), fun h hh => ?_⟩
    refine ((hexpand.comp (Conical.smoothOn_base a (U := range σ) ρ.open_target hρ' ?_) ?_)).congr ?_
    · rintro _ ⟨z, rfl⟩
      exact ρ.map_source (hs ▸ mem_univ z.1)
    · rintro _ ⟨z, rfl⟩
      exact Conical.radius_shrink_lt hε z.2
    · rintro _ ⟨z, rfl⟩
      rw [hh z]
      exact Prod.ext (ρ.left_inv (hs ▸ mem_univ _)).symm (Conical.expand_shrink hε z.2).symm
  have hσs : IsStratifiedOpenEmbedding
      (StratifiedSpace.basicStrat (EuclideanSpace ℝ (Fin m)) X)
      (StratifiedSpace.basicStrat (EuclideanSpace ℝ (Fin d)) X) σ := by
    refine ⟨hσe, ⟨⟨σ, hσe.continuous⟩, ContinuousMap.id _, fun z => ?_⟩, rfl,
      Function.injective_id.injOn⟩
    show X.openConeStrat (Conical.shrink ε z.2) = X.openConeStrat z.2
    rcases OpenCone.eq_apex_or_eq_mk z.2 with h | ⟨t, y, ht, h⟩
    · rw [h, Conical.shrink_apex]
    · rw [h]
      show (if Real.toNNReal (ε / (1 + OpenCone.radius (OpenCone.mk t y))) * t = 0 then _ else _) =
        if t = 0 then _ else _
      rw [if_neg (mul_ne_zero (Real.toNNReal_pos.2 (by positivity)).ne' ht.ne'), if_neg ht.ne']
  exact ⟨hσ, hσs⟩

/-- A ball and a bound on the radius give an open embedding of a basic into itself. -/
theorem isSmoothOpenEmbedding_ball_shrink [CompactSpace X.carrier] {d : ℕ}
    (p : EuclideanSpace ℝ (Fin d)) {r ε : ℝ} (hr : 0 < r) (hε : 0 < ε) :
    conicallySmoothLevel.IsSmoothOpenEmbedding a a (EuclideanSpace ℝ (Fin d))
      (EuclideanSpace ℝ (Fin d)) (fun z => (univBall p r z.1, Conical.shrink ε z.2)) ∧
    IsStratifiedOpenEmbedding (StratifiedSpace.basicStrat (EuclideanSpace ℝ (Fin d)) X)
      (StratifiedSpace.basicStrat (EuclideanSpace ℝ (Fin d)) X)
      (fun z => (univBall p r z.1, Conical.shrink ε z.2)) :=
  a.isSmoothOpenEmbedding_base_shrink (univBall p r) (univBall_source p r) contDiff_univBall
    ((univBall_target p hr).symm ▸ contDiffOn_univBall_symm) hε

end ConicallySmoothStructure

end Topology
