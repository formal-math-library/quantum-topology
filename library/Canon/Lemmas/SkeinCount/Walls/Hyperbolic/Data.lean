/-
Lemmas only: the data of a hyperbolic crossing.
-/
import Canon.Lemmas.SkeinCount.Walls.Degeneration
import Canon.Lemmas.SkeinCount.Walls.FramingChange.Data
import Canon.Lemmas.SkeinCount.Walls.ModelPiece

/-!
# The data of a hyperbolic crossing

The data asserted by `SkeinsOnBranes.IsHyperbolicCrossing`, with the curve near
the crossing one at each time and the smoothed one on one side of the crossing
(`SkeinsOnBranes.HyperbolicData`).  The two branches of the crossing curve at the origin are its
double point.

This file contains lemmas and auxiliary definitions only.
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
  {σ : ℝ → SymplecticForm 𝓘(ℝ, E) X} {B : BraneFamily σ IM M}

/-- The data of a hyperbolic crossing along the path `γ` at the time `t₀` at the curve `c`. -/
structure HyperbolicData (S : WeightedScheme B) (γ : ℝ → S.Param) (t₀ : ℝ)
    (c : S.Point) where
  /-- The nodal curve. -/
  nodal : S.Point
  /-- The two branches of `c` in the chart of the time `t₀`. -/
  branch : Bool → ℂ → (S.curve c).carrier
  /-- The times. -/
  times : Set ℝ
  /-- The weight of the nearby curves. -/
  weight : ℤ
  /-- The parameter `g` of the model at each time. -/
  param : ℝ → ℝ
  /-- The weight of the smoothed curves. -/
  smoothWeight : ℤ
  /-- The parameter of the smoothing at each time: it is positive where there is one. -/
  smoothParam : ℝ → ℝ
  /-- The radius of the smoothing at each time. -/
  smoothingRadius : ℝ → ℝ
  /-- The domains of the charts. -/
  dom : ℝ → Set X
  /-- The charts. -/
  coord : ℝ → X → Fin 3 → ℂ
  /-- The domains as one open set. -/
  region : Set (ℝ × X)
  /-- The open set of the curves near `c`. -/
  near : Set S.Point
  /-- The open set of the curves near the nodal curve. -/
  nearNodal : Set S.Point
  /-- The curve near `c` at each time. -/
  curveAt : ℝ → S.Point
  /-- The smoothed curve where its parameter is positive. -/
  smoothAt : ℝ → S.Point
  smoothSide : smoothParam = param ∧ smoothWeight = weight ∨
    smoothParam = -param ∧ smoothWeight = -weight
  nodes_eq : (S.curve c).nodes = ∅
  immersive : ∀ x, Function.Injective (mfderiv (𝓡∂ 2) 𝓘(ℝ, E) (S.curve c).toFun x)
  isTransverse : (S.curve c).IsTransverse B (S.time (γ t₀))
  isModelParam : (S.curve c).IsModelParam (dom t₀) (coord t₀) upperPlane (hyperbolicBranches 0)
    branch
  eq_iff : ∀ x y, (S.curve c).toFun x = (S.curve c).toFun y ↔
    x = y ∨ s(x, y) = s(branch false 0, branch true 0)
  isomorphic : (S.curve nodal).IsomorphicWithNodes (S.curve c) {s(branch false 0, branch true 0)}
  times_mem : times ∈ 𝓝[Icc 0 1] t₀
  mem_times : t₀ ∈ times
  times_subset : times ⊆ Icc 0 1
  continuousOn_param : ContinuousOn param times
  param_mono : StrictMonoOn param times ∨ StrictAntiOn param times
  param_zero : param t₀ = 0
  isOpen_region : IsOpen region
  mem_dom_iff : ∀ t ∈ times, ∀ x, x ∈ dom t ↔ (t, x) ∈ region
  continuousOn_coord : ContinuousOn (fun q : ℝ × TangentBundle 𝓘(ℝ, E) X => (coord q.1 q.2.proj,
      (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, Fin 3 → ℂ) (coord q.1) q.2.proj q.2.2 : Fin 3 → ℂ)))
    {q | q.1 ∈ times ∧ (q.1, q.2.proj) ∈ region}
  isAdaptedChart : ∀ t ∈ times, B.IsAdaptedChart (S.time (γ t)) (dom t) (coord t)
  isOpen_near : IsOpen near
  mem_near : c ∈ near
  isOpen_nearNodal : IsOpen nearNodal
  mem_nearNodal : nodal ∈ nearNodal
  inter_moduli : ∀ t ∈ times, near ∩ S.moduli (γ t) = {curveAt t}
  weight_eq : ∀ t ∈ times, t ≠ t₀ → S.weight (γ t) (curveAt t) = weight
  isModelPiece : ∀ t ∈ times, (S.curve (curveAt t)).IsModelPiece (dom t) (coord t) upperPlane
    (hyperbolicBranches (param t))
  inter_nodal_of_neg : ∀ t ∈ times, smoothParam t < 0 → nearNodal ∩ S.moduli (γ t) = ∅
  inter_nodal_zero : nearNodal ∩ S.moduli (γ t₀) = {nodal}
  inter_nodal_of_pos : ∀ t ∈ times, 0 < smoothParam t →
    nearNodal ∩ S.moduli (γ t) = {smoothAt t}
  weight_smooth : ∀ t ∈ times, 0 < smoothParam t → S.weight (γ t) (smoothAt t) = smoothWeight
  smoothingRadius_pos : ∀ t, 0 < smoothingRadius t
  tendsto_radius : Tendsto smoothingRadius (𝓝[{t ∈ times | 0 < smoothParam t}] t₀) (𝓝 0)
  isModelPiece_smooth : ∀ t ∈ times, 0 < smoothParam t → (S.curve (smoothAt t)).IsModelPiece (dom t)
    (coord t) hyperbolicDomain fun _ : Unit => hyperbolicSmoothing (smoothingRadius t)
  eventually_near : ∀ V ∈ 𝓝 c, ∀ᶠ t in 𝓝[times] t₀, near ∩ S.moduli (γ t) ⊆ V
  eventually_nearNodal : ∀ V ∈ 𝓝 nodal,
    ∀ᶠ t in 𝓝[times] t₀, nearNodal ∩ S.moduli (γ t) ⊆ V
  curveAt_zero : curveAt t₀ = c

variable {S : WeightedScheme B} {γ : ℝ → S.Param} {t₀ : ℝ} {c : S.Point}

/-- The origin is on the two branches. -/
theorem hyperbolicBranches_zero (t : Bool) : hyperbolicBranches 0 t 0 = 0 := by
  funext i
  cases t <;> fin_cases i <;> simp [hyperbolicBranches]

/-- A hyperbolic crossing has its data. -/
theorem IsHyperbolicCrossing.nonempty_data
    (h : IsHyperbolicCrossing B S.time S.curve S.moduli S.weight γ t₀ c)
    (ht₀ : t₀ ∈ Icc (0 : ℝ) 1) : Nonempty (HyperbolicData S γ t₀ c) := by
  obtain ⟨hn, himm, htr, p, q, hpq, -, -, heq, -, hdeg⟩ := h
  obtain ⟨cv, T, w, w', g, k, ρ, U, Φ, W, Ωu, Ωv, a, b, hside, hiso, -, hT, ht₀T, hT1, hg, hmono,
    hg0, hW, hUW, hΦ, hch, hΩu, hcu, hΩv, hcv, ha, hwa, hpa, hneg, hzero, hb, hwb, hρ, hρ0, hpb,
    hlimu, hlimv, ha0⟩ := WeightedScheme.exists_data_of_isStandardDegeneration hdeg ht₀
  have hpiece := hpa t₀ ht₀T
  rw [hg0, ha0] at hpiece
  obtain ⟨ψ, hψ⟩ := NodalMap.isModelPiece_iff.1 hpiece
  have h0D : (0 : ℂ) ∈ upperPlane := le_of_eq Complex.zero_im.symm
  have hnode : s(ψ false 0, ψ true 0) = s(p, q) := by
    refine ((heq _ _).1 ((hch t₀ ht₀T).2.1.injOn (hψ.toFun_mem h0D) (hψ.toFun_mem h0D) ?_)
      ).resolve_left fun he => ?_
    · rw [hψ.eq_model _ _ h0D, hψ.eq_model _ _ h0D, hyperbolicBranches_zero,
        hyperbolicBranches_zero]
    · exact Bool.false_ne_true
        (congrArg Prod.fst (hψ.injOn (x₁ := (false, 0)) h0D (x₂ := (true, 0)) h0D he))
  exact ⟨⟨cv, ψ, T, w, g, w', k, ρ, U, Φ, W, Ωu, Ωv, a, b, hside, hn, himm, htr, hψ, hnode ▸ heq,
    hnode ▸ hiso, hT, ht₀T, hT1, hg, hmono, hg0, hW, hUW, hΦ, hch, hΩu, hcu, hΩv, hcv, ha, hwa, hpa,
    hneg, hzero, hb, hwb, hρ, hρ0, hpb, hlimu, hlimv, ha0⟩⟩

namespace HyperbolicData

variable (d : HyperbolicData S γ t₀ c)

/-- The curve near `c` is a curve of its time. -/
theorem curveAt_mem {t : ℝ} (ht : t ∈ d.times) : d.curveAt t ∈ d.near ∩ S.moduli (γ t) :=
  (d.inter_moduli t ht).ge rfl

/-- The smoothed curve is a curve of its time. -/
theorem smoothAt_mem {t : ℝ} (ht : t ∈ d.times) (hg : 0 < d.smoothParam t) :
    d.smoothAt t ∈ d.nearNodal ∩ S.moduli (γ t) :=
  (d.inter_nodal_of_pos t ht hg).ge rfl

/-- The curves near `c` tend to it. -/
theorem tendsto_curveAt : Tendsto d.curveAt (𝓝[d.times] t₀) (𝓝 c) := fun V hV => by
  refine Filter.mem_map.2 ?_
  filter_upwards [d.eventually_near V hV, self_mem_nhdsWithin] with t ht htT
  exact ht (d.curveAt_mem htT)

/-- The smoothed curves tend to the nodal curve. -/
theorem tendsto_smoothAt :
    Tendsto d.smoothAt (𝓝[{t ∈ d.times | 0 < d.smoothParam t}] t₀) (𝓝 d.nodal) := fun V hV => by
  refine Filter.mem_map.2 ?_
  filter_upwards [(d.eventually_nearNodal V hV).filter_mono (nhdsWithin_mono _ fun t ht => ht.1),
    self_mem_nhdsWithin] with t ht htT
  exact ht (d.smoothAt_mem htT.1 htT.2)

/-- The parameter of the smoothing tends to zero. -/
theorem tendsto_smoothParam : Tendsto d.smoothParam (𝓝[d.times] t₀) (𝓝 0) := by
  have h : Tendsto d.param (𝓝[d.times] t₀) (𝓝 0) :=
    d.param_zero ▸ (d.continuousOn_param t₀ d.mem_times).tendsto
  rcases d.smoothSide with ⟨hk, -⟩ | ⟨hk, -⟩ <;> rw [hk]
  · exact h
  · exact neg_zero (G := ℝ) ▸ h.neg

/-- The parameter of the smoothing is monotone. -/
theorem smoothParam_mono :
    StrictMonoOn d.smoothParam d.times ∨ StrictAntiOn d.smoothParam d.times := by
  rcases d.smoothSide with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h]
  · exact d.param_mono
  · exact d.param_mono.symm.imp StrictAntiOn.neg StrictMonoOn.neg

/-- The parameter of the smoothing vanishes at the time of the crossing. -/
theorem smoothParam_zero : d.smoothParam t₀ = 0 := by
  rcases d.smoothSide with ⟨h, -⟩ | ⟨h, -⟩ <;> simp [h, d.param_zero]

/-- The two branches at the origin are distinct. -/
theorem branch_zero_ne : d.branch false 0 ≠ d.branch true 0 := fun he =>
  Bool.false_ne_true (congrArg Prod.fst (d.isModelParam.injOn
    (x₁ := (false, 0)) (le_of_eq Complex.zero_im.symm)
    (x₂ := (true, 0)) (le_of_eq Complex.zero_im.symm) he))

end HyperbolicData

end SkeinsOnBranes

end
