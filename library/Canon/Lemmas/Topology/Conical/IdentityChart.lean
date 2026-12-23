/-
Identity charts of Euclidean spaces.
-/
import Canon.Lemmas.Topology.Conical.Maps
import Canon.Lemmas.Topology.Conical.Examples
import Canon.Lemmas.Topology.Conical.EmptyLink

/-!
# Identity charts of Euclidean spaces

A chart which locally is a composite of charts with conically smooth changes of coordinates is in
the maximal atlas. So the identity of `ℝⁿ` is a chart.

## Main results

* `Topology.ConicallySmoothStructure.mem_charts_of_local`.
* `Topology.Conical.identityChart_mem_euclidean`, `Topology.Conical.exists_chart_euclidean`.
-/

open Set Filter OpenPartialHomeomorph
open scoped NNReal

noncomputable section

namespace Topology

/-- A chart is in the atlas if near each point it is a chart of the atlas after a change of
coordinates which is conically smooth both ways. -/
theorem ConicallySmoothStructure.mem_charts_of_local {X : StratifiedSpace.{0}}
    (a : ConicallySmoothStructure X) (τ : BasicChart ConicallySmoothStructure X)
    (hc : CompactSpace τ.link.carrier) (hr : τ.str.1 < a.1)
    (he : IsStratifiedOpenEmbedding
      (StratifiedSpace.basicStrat (EuclideanSpace ℝ (Fin τ.dim)) τ.link) X.strat τ.map)
    (hloc : ∀ z, ∃ β ∈ a.charts, ∃ W,
      ∃ e : EuclideanSpace ℝ (Fin τ.dim) × OpenCone τ.link.carrier →
          EuclideanSpace ℝ (Fin β.dim) × OpenCone β.link.carrier,
      ∃ e' : EuclideanSpace ℝ (Fin β.dim) × OpenCone β.link.carrier →
          EuclideanSpace ℝ (Fin τ.dim) × OpenCone τ.link.carrier,
        IsOpen W ∧ z ∈ W ∧
        conicallySmoothLevel.SmoothOn τ.str β.str (EuclideanSpace ℝ (Fin τ.dim))
          (EuclideanSpace ℝ (Fin β.dim)) W e ∧
        EqOn (β.map ∘ e) τ.map W ∧
        conicallySmoothLevel.SmoothOn β.str τ.str (EuclideanSpace ℝ (Fin β.dim))
          (EuclideanSpace ℝ (Fin τ.dim)) (β.map ⁻¹' (τ.map '' W)) e' ∧
        EqOn (τ.map ∘ e') β.map (β.map ⁻¹' (τ.map '' W))) :
    τ ∈ a.charts := by
  refine a.mem_charts_of_compatible τ hc hr he (fun φ hφ k U hk => ?_) fun φ hφ k U hk => ?_
  · refine ConicalLevel.SmoothOn.of_local fun x hx => ?_
    obtain ⟨β, hβ, W, e, -, hW, hxW, hes, hee, -, -⟩ := hloc x
    have : Nonempty (EuclideanSpace ℝ (Fin φ.dim) × OpenCone φ.link.carrier) :=
      ⟨(0, OpenCone.apex)⟩
    have ht := smoothOn_transition a hβ hφ (Function.invFun φ.map ∘ β.map)
      (β.map ⁻¹' range φ.map) fun y hy => Function.invFun_eq hy
    have hm : ∀ y ∈ U ∩ W, β.map (e y) = φ.map (k y) := fun y hy =>
      (hee hy.2).trans (hk hy.1).symm
    refine ⟨W, hW, hxW, (ht.comp (hes.mono inter_subset_right) fun y hy => ?_).congr fun y hy =>
      (a.isOpenEmbedding_map hφ).injective ?_⟩
    · exact ⟨k y, (hm y hy).symm⟩
    · exact ((Function.invFun_eq (⟨k y, (hm y hy).symm⟩ :
        β.map (e y) ∈ range φ.map)).trans (hm y hy)).symm
  · refine ConicalLevel.SmoothOn.of_local fun x hx => ?_
    obtain ⟨β, hβ, W, e, e', hW, hxW, -, hee, hes', hee'⟩ := hloc (k x)
    have : Nonempty (EuclideanSpace ℝ (Fin β.dim) × OpenCone β.link.carrier) :=
      ⟨(0, OpenCone.apex)⟩
    have hsub : ∀ y ∈ φ.map ⁻¹' (τ.map '' W), φ.map y ∈ range β.map := fun y hy => by
      obtain ⟨w, hw, hwy⟩ := hy
      exact ⟨e w, (hee hw).trans hwy⟩
    have ht := (smoothOn_transition a hφ hβ (Function.invFun β.map ∘ φ.map)
      (φ.map ⁻¹' range β.map) fun y hy => Function.invFun_eq hy).mono
        (fun y (hy : y ∈ U ∩ φ.map ⁻¹' (τ.map '' W)) => hsub y hy.2)
    have hmem : ∀ y ∈ φ.map ⁻¹' (τ.map '' W),
        β.map (Function.invFun β.map (φ.map y)) = φ.map y := fun y hy =>
      Function.invFun_eq (hsub y hy)
    refine ⟨φ.map ⁻¹' (τ.map '' W),
      (he.1.isOpenMap W hW).preimage (a.isOpenEmbedding_map hφ).continuous,
      ⟨k x, hxW, hk hx⟩, (hes'.comp ht fun y hy => ?_).congr fun y hy => he.1.injective ?_⟩
    · show β.map (Function.invFun β.map (φ.map y)) ∈ τ.map '' W
      rw [hmem y hy.2]
      exact hy.2
    · refine (hk hy.1).trans ((hee' (?_ : β.map (Function.invFun β.map (φ.map y)) ∈ τ.map '' W)).trans
        (hmem y hy.2)).symm
      rw [hmem y hy.2]
      exact hy.2

namespace Conical

open ConicalLevel

/-- The identity of `ℝⁿ` is a chart. -/
theorem identityChart_mem_euclidean (n : ℕ) :
    (⟨n, StratifiedSpace.empty, toStructure 1 emptyLink₁, fun z => z.1⟩ :
      BasicChart ConicallySmoothStructure (euclidean n).toStratifiedSpace) ∈
        (euclidean n).charts := by
  let τ : BasicChart ConicallySmoothStructure (euclidean n).toStratifiedSpace :=
    ⟨n, StratifiedSpace.empty, toStructure 1 emptyLink₁, fun z => z.1⟩
  have hemb : IsOpenEmbedding τ.map := (Homeomorph.prodUnique _ _).isOpenEmbedding
  refine (euclidean n).str.mem_charts_of_local τ (inferInstanceAs (CompactSpace PEmpty))
    zero_lt_one (isStratifiedOpenEmbedding_of_emptyLink hemb
      (WithUpper.toUpper PUnit.unit) fun _ => rfl) fun z => ?_
  let β : BasicChart ConicallySmoothStructure (euclidean n).toStratifiedSpace :=
    BasicChart.mapStr (fun _ => toStructure 1) (ballChart n z.1 1)
  have : IsEmpty τ.link.carrier := inferInstanceAs (IsEmpty PEmpty)
  have : IsEmpty β.link.carrier := inferInstanceAs (IsEmpty PEmpty)
  refine ⟨β, mem_image_of_mem _ ((exists_euclidean n).choose_spec ⟨z.1, 1, one_pos, rfl⟩),
    {y | y.1 ∈ Metric.ball z.1 1}, fun y => ((univBall z.1 1).symm y.1, OpenCone.apex),
    fun y => (univBall z.1 1 y.1, OpenCone.apex), Metric.isOpen_ball.preimage continuous_fst,
    Metric.mem_ball_self one_pos, ?_, fun y hy => ?_, ?_, fun y _ => rfl⟩
  · exact smoothOn_of_contDiffOn _ _ (Metric.isOpen_ball.preimage continuous_fst)
      (contDiffOn_univBall_symm.congr fun p _ => rfl)
  · exact (univBall z.1 1).right_inv (univBall_target z.1 one_pos ▸ hy)
  · refine (smoothOn_of_contDiffOn _ _ isOpen_univ ?_).mono (subset_univ _)
    exact contDiff_univBall.contDiffOn.congr fun p _ => rfl

/-- `ℝⁿ` has a chart onto the whole space. -/
theorem exists_chart_euclidean (n : ℕ) :
    ∃ φ ∈ (euclidean n).charts, φ.dim = n ∧ IsEmpty φ.link.carrier ∧ range φ.map = univ :=
  ⟨_, identityChart_mem_euclidean n, rfl, inferInstanceAs (IsEmpty PEmpty),
    eq_univ_of_forall fun x => ⟨(x, OpenCone.apex), rfl⟩⟩

end Conical

end Topology
