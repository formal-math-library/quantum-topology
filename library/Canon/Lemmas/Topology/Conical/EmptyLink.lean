/-
Conical smoothness between basics with empty links.
-/
import Canon.Lemmas.Topology.Conical.Atlas
import Canon.Lemmas.Topology.Conical.ContDiff

/-!
# Basics with empty links

Between basics with empty links conical smoothness on an open set is smoothness, and every map
into a basic which is a single point is conically smooth.

## Main results

* `Topology.contDiffOn_of_smoothOn`, `Topology.smoothOn_subsingleton`
-/

open Set Filter
open scoped NNReal

noncomputable section

namespace Topology

/-- At a point of the cone-locus that goes to the cone-locus a conically smooth map is `C^k`
along the cone-locus for every `k`, on one neighbourhood. -/
theorem ConicalLevel.SmoothOn.exists_along {Y Z : StratifiedSpace.{0}}
    {a : ConicallySmoothStructure Y} {b : ConicallySmoothStructure Z} {E F : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {U : Set (E × OpenCone Y.carrier)} {g : E × OpenCone Y.carrier → F × OpenCone Z.carrier}
    (h : conicallySmoothLevel.SmoothOn a b E F U g) (p : E) (hp : (p, OpenCone.apex) ∈ U)
    (hgp : (g (p, OpenCone.apex)).2 = OpenCone.apex) :
    ∃ W, IsOpen W ∧ (p, OpenCone.apex) ∈ W ∧ ∀ k, ConicallyContDiffAlong k E F (U ∩ W) g := by
  rw [ConicalLevel.SmoothOn.eq_1] at h
  exact h.2.1 p hp hgp

/-- Between empty links a conically smooth map on an open set is a smooth map. -/
theorem contDiffOn_of_smoothOn {Y Z : StratifiedSpace.{0}} [IsEmpty Y.carrier]
    [IsEmpty Z.carrier] {a : ConicallySmoothStructure Y} {b : ConicallySmoothStructure Z}
    {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {U : Set (E × OpenCone Y.carrier)}
    {g : E × OpenCone Y.carrier → F × OpenCone Z.carrier} (hU : IsOpen U)
    (h : conicallySmoothLevel.SmoothOn a b E F U g) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun p => (g (p, OpenCone.apex)).1) {p | (p, OpenCone.apex) ∈ U} := by
  rw [ConicalLevel.SmoothOn.eq_1] at h
  refine contDiffOn_infty.2 fun k => contDiffOn_of_locally_contDiffOn fun p hp => ?_
  obtain ⟨W, hW, hpW, hk⟩ := h.2.1 p hp (Subsingleton.elim _ _)
  exact ⟨{q | (q, OpenCone.apex) ∈ W}, hW.preimage (continuous_id.prodMk continuous_const), hpW,
    (hk k).contDiffOn (hU.inter hW)⟩

/-- Every map is conically smooth into a basic which is a single point. -/
theorem smoothOn_subsingleton {Y Z : StratifiedSpace.{0}} [IsEmpty Z.carrier]
    (a : ConicallySmoothStructure Y) (b : ConicallySmoothStructure Z) {E F : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [Subsingleton F] (U : Set (E × OpenCone Y.carrier))
    (g : E × OpenCone Y.carrier → F × OpenCone Z.carrier) :
    conicallySmoothLevel.SmoothOn a b E F U g := by
  induction hm : a.1 using WellFoundedLT.induction generalizing Y a E with
  | _ m ih =>
  have hAlong : ∀ (k : ℕ) (E F : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
      [NormedAddCommGroup F] [NormedSpace ℝ F] [Subsingleton F] (U : Set (E × OpenCone Y.carrier))
      (g : E × OpenCone Y.carrier → F × OpenCone Z.carrier),
      ConicallyContDiffAlong k E F U g := by
    intro k
    induction k with
    | zero =>
      intro E F _ _ _ _ _ U g
      exact continuousOn_const.congr fun x _ => Subsingleton.elim (g x) (0, OpenCone.apex)
    | succ k ih =>
      intro E F _ _ _ _ _ U g
      exact ⟨continuousOn_const.congr fun x _ => Subsingleton.elim (g x) (0, OpenCone.apex),
        fun _ _ => Subsingleton.elim _ _, fun _ => ((0, 0), OpenCone.apex), ih _ _ _ _,
        fun _ _ => ⟨Subsingleton.elim _ _,
          tendsto_const_nhds.congr fun _ => Subsingleton.elim _ _⟩⟩
  rw [ConicalLevel.SmoothOn.eq_1]
  refine ⟨continuousOn_const.congr fun x _ => Subsingleton.elim (g x) (0, OpenCone.apex),
    fun p _ _ => ⟨univ, isOpen_univ, mem_univ _, fun k => hAlong k E F _ g⟩,
    fun ψ hψ => ih _ (hm ▸ a.rank_lt_of_mem hψ) ψ.str _ _ rfl, fun χ hχ => ?_⟩
  rw [show conicallySmoothLevel.charts b = ∅ from
    ConicallySmoothStructure.charts_eq_empty b] at hχ
  exact hχ.elim

/-- A basic with an injective continuous map to a discrete space is a point. -/
theorem subsingleton_basic_of_discreteTopology {K W E : Type} [TopologicalSpace K]
    [DiscreteTopology K] [TopologicalSpace W] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E × OpenCone W → K} (hf : Continuous f) (hi : Function.Injective f) :
    Subsingleton E ∧ IsEmpty W := by
  refine ⟨⟨fun p q => ?_⟩, ⟨fun w => ?_⟩⟩
  · exact congrArg Prod.fst (hi (PreconnectedSpace.constant inferInstance
      (hf.comp (continuous_id.prodMk continuous_const : Continuous fun p : E =>
        (p, (OpenCone.apex : OpenCone W)))) (x := p) (y := q)))
  · have h := hi (PreconnectedSpace.constant inferInstance
      (hf.comp (continuous_const.prodMk (OpenCone.continuous_mk.comp
        (continuous_id.prodMk continuous_const)) : Continuous fun t : ℝ≥0 =>
          ((0 : E), OpenCone.mk t w))) (x := 0) (y := 1))
    rcases OpenCone.mk_eq_mk_iff.1 (congrArg Prod.snd h) with ⟨h, -⟩ | ⟨-, h⟩
    · exact zero_ne_one h
    · exact one_ne_zero h

end Topology
