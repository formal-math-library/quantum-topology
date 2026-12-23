/-
The linearised equations of surfaces, deformed at the ends of one side.
-/
import Canon.Lemmas.FloerApplications.Taubes.Systems.SwitchedSystems
import Canon.Lemmas.SeibergWitten.VortexSurface.EndParts
import Canon.Lemmas.SeibergWitten.VortexSurface.NearFunctions

/-!
# Deformations at the ends of one side

The linearised equations of the surfaces of a current are deformed by a function of the height. If
this function changes at a large height, then the equations there are near equations on the cylinder
that are attached to the ends of the surfaces. So the new equations are uniquely solvable, and their
sign is the product of the signs of the parts and of a sign from the order of the equations.

## Main results

* `SeibergWitten.VortexSurface.OrbitEnds.hasEndLoops_one`: the limits of the complex linear part.
* `SeibergWitten.VortexSurface.OrbitEnds.exists_isRegular_turn`: the new equations and their sign.
-/

universe u

open Complex EmbeddedContact FarFloer.Taubes Filter Function Manifold3 Set SeibergWitten.VortexLine
open FurtherProofs.InstantonKnot (BorderFunction)
open FurtherProofs.MonopoleKnot (DataPath)
open scoped ComplexConjugate ContDiff Manifold Topology

noncomputable section

namespace SeibergWitten.VortexSurface

attribute [local instance] circleBorel borelSpace_circle

/-- The change of the function of the height, if a system that turns on the side `τ'` is attached to
ends of the side `τ`. -/
private def endSwitch (τ τ' : ℤˣ) (y : ℝ) : ℝ :=
  Real.smoothTransition (1 - (τ' : ℤ) * y) - if -τ = τ' then 0 else 1

private theorem endSwitch_eq_zero {τ τ' : ℤˣ} {y : ℝ} (h : (τ : ℤ) * y ≤ -1) :
    endSwitch τ τ' y = 0 := by
  by_cases hτ : -τ = τ'
  · rw [endSwitch, if_pos hτ, ← hτ, sub_zero]
    refine Real.smoothTransition.zero_of_nonpos ?_
    push_cast
    linarith
  · rw [endSwitch, if_neg hτ, ← neg_injective (Int.units_ne_iff_eq_neg.1 hτ),
      Real.smoothTransition.one_of_one_le (by linarith), sub_self]

private theorem endSwitch_eq_sub {τ τ' : ℤˣ} {y : ℝ} (h : 1 ≤ (τ : ℤ) * y) :
    endSwitch τ τ' y = (if τ = τ' then 0 else 1) - if -τ = τ' then 0 else 1 := by
  rw [endSwitch]
  by_cases hτ : τ = τ'
  · rw [if_pos hτ, ← hτ, Real.smoothTransition.zero_of_nonpos (by linarith)]
  · rw [if_neg hτ, Int.units_ne_iff_eq_neg.1 (Ne.symm hτ), Real.smoothTransition.one_of_one_le (by
      push_cast
      linarith)]

private theorem abs_endSwitch_le (τ τ' : ℤˣ) (y : ℝ) : |endSwitch τ τ' y| ≤ 1 := by
  have h1 := Real.smoothTransition.nonneg (1 - (τ' : ℤ) * y)
  have h2 := Real.smoothTransition.le_one (1 - (τ' : ℤ) * y)
  rw [endSwitch]
  split_ifs <;> rw [abs_le] <;> constructor <;> linarith

private theorem exists_abs_endSwitch_sub_le {ε : ℝ} (hε : 0 < ε) : ∃ η > 0, ∀ (τ τ' : ℤˣ) (x y : ℝ),
    |x - y| ≤ η → |endSwitch τ τ' x - endSwitch τ τ' y| ≤ ε := by
  have h1 := (CompactSpace.uniformContinuous_of_continuous (f := fun t : Icc (0 : ℝ) 1 =>
    Real.smoothTransition t) (Real.smoothTransition.continuous.comp continuous_subtype_val)).comp
      (LipschitzWith.projIcc (zero_le_one' ℝ)).uniformContinuous
  obtain ⟨η, hη, h2⟩ := Metric.uniformContinuous_iff_le.1 h1 ε hε
  simp only [comp_apply, Real.smoothTransition.projIcc] at h2
  refine ⟨η, hη, fun τ τ' x y hxy => ?_⟩
  rw [endSwitch, endSwitch, sub_sub_sub_cancel_right]
  refine h2 ?_
  rw [Real.dist_eq, sub_sub_sub_cancel_left, ← mul_sub, abs_mul, abs_sub_comm]
  obtain rfl | rfl := Int.units_eq_one_or τ' <;> simpa using hxy

private theorem limit_sub_term (c δ : ℝ) (τ τ' : ℤˣ) (A : ℝ → ℂ →L[ℝ] ℂ) (b : ValueBorder (ℝ × ℝ))
    (s t : ℝ) : (turningSystem c δ τ' A b).limit (-τ) t - (turningSystem c δ τ' A b).term (s, t) =
      endSwitch τ τ' (c * s) • (A t - complexPart (A t) + (δ * c) • .id ℝ ℂ) := by
  simp only [turningSystem, endSwitch]
  split_ifs <;> module

private theorem cast_mul_self (τ : ℤˣ) : ((τ : ℤ) : ℝ) * (τ : ℤ) = 1 := by
  rw [← Int.cast_mul, Int.units_coe_mul_self, Int.cast_one]

private theorem mul_le_abs (τ : ℤˣ) (x : ℝ) : (τ : ℤ) * x ≤ |x| := by
  rcases Int.units_eq_one_or τ with rfl | rfl
  · simpa using le_abs_self x
  · simpa using neg_le_abs x

private theorem sub_le_mul_of_abs_sub_le (τ : ℤˣ) {x y c a : ℝ} (h : |x - (c * y + a)| ≤ 1) :
    c * ((τ : ℤ) * y) - |a| - 1 ≤ (τ : ℤ) * x := by
  have h1 := mul_le_abs (-τ) (x - (c * y + a))
  have h2 := mul_le_abs (-τ) a
  push_cast at h1 h2
  linarith

private theorem norm_change_le (S : ℂ × ℂ × ℂ →L[ℝ] ℂ) (P D : ℂ →L[ℝ] ℂ) {u : ℂ} (hu : ‖u‖ = 1)
    (t e e' : ℝ) : ‖S + (t + e) • P.comp (.fst ℝ ℂ (ℂ × ℂ)) - (S + t • P.comp (.fst ℝ ℂ (ℂ × ℂ)) +
      (conj u • e' • D).comp (.fst ℝ ℂ (ℂ × ℂ)))‖ ≤ |e - e'| * ‖P‖ + |e'| * ‖u • P - D‖ := by
  have h0 : conj u * u = 1 := by rw [mul_comm, mul_conj', hu, ofReal_one, one_pow]
  have h1 : S + (t + e) • P.comp (.fst ℝ ℂ (ℂ × ℂ)) - (S + t • P.comp (.fst ℝ ℂ (ℂ × ℂ)) +
      (conj u • e' • D).comp (.fst ℝ ℂ (ℂ × ℂ))) =
        ((e - e') • P + e' • conj u • (u • P - D)).comp (.fst ℝ ℂ (ℂ × ℂ)) := by
    refine ContinuousLinearMap.ext fun w => ?_
    simp
    linear_combination -e' * P w.1 * h0
  rw [h1]
  refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ((mul_le_of_le_one_right (norm_nonneg _)
    (ContinuousLinearMap.norm_fst_le ℝ ℂ (ℂ × ℂ))).trans ((norm_add_le _ _).trans ?_))
  rw [norm_smul, norm_smul, norm_smul, RCLike.norm_conj, hu, one_mul, Real.norm_eq_abs,
    Real.norm_eq_abs]

open Classical in
private theorem limit_attachAll_map {M : Type u} {v : Parametrisation M} {σ : v.Domain → ℤˣ}
    {l : v.Domain → ℤ} {x : v.Domain → ℝ} {ps : List v.Domain} (hps : ps.Nodup)
    (ℓ : v.Domain → CylinderSystem) (S : SurfaceSystem v) (p : v.Domain) :
    (S.attachAll σ l x (ps.map fun p => (p, ℓ p))).limit p =
      if p ∈ ps then (ℓ p).limit (σ p) else S.limit p := by
  have h1 : (ps.map fun p => (p, ℓ p)).map Prod.fst = ps := List.map_map.trans (List.map_id ps)
  split_ifs with h
  · exact SurfaceSystem.limit_attachAll (by rwa [h1]) (List.mem_map_of_mem h) S
  · exact SurfaceSystem.limit_attachAll_of_notMem (by rwa [h1]) S

section Parts

variable {Y : Type u} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {α : (y : Y) → TangentSpace (𝓡 3) y [⋀^Fin 1]→L[ℝ] ℝ}
  {J : (y : Y) → TangentSpace (𝓡 3) y →L[ℝ] TangentSpace (𝓡 3) y}
  {X : Y → ℝ × Space →L[ℝ] ℝ × Space} {E : TangentBundle (𝓡 3) Y → Y} {n : ℕ}
  (G : Fin n → NormalGraph α J X E)

/-- The heights of the points of the surfaces. -/
private def graphsHeight : (graphsCurve G).Domain → ℝ := onSum (.refl _) fun k z => ((G k).map z).1

/-- The part of the linearised equations that is not complex linear. -/
private def graphsPart (δ : ℝ) : (graphsCurve G).Domain → ℂ →L[ℝ] ℂ := onSum (.refl _) fun k =>
  graphPart α J X E (G k).curve (G k).frame (G k).field (G k).function δ

private theorem graphsTerm_eq (δ : ℝ) (θ : ℝ → ℝ) (z : (graphsCurve G).Domain) :
    graphsTerm G δ θ z = graphsTerm G δ 0 z +
      θ (graphsHeight G z) • (graphsPart G δ z).comp (.fst ℝ ℂ (ℂ × ℂ)) := by
  have h1 (a : ℝ) (A : ℂ × ℂ × ℂ →L[ℝ] ℂ) (L : ℂ →L[ℝ] ℂ) : A + a • L.comp (.fst ℝ ℂ (ℂ × ℂ)) =
      A + (0 : ℝ) • L.comp (.fst ℝ ℂ (ℂ × ℂ)) + a • L.comp (.fst ℝ ℂ (ℂ × ℂ)) :=
    ContinuousLinearMap.ext fun q => by simp
  obtain ⟨k, z⟩ := z
  exact h1 _ _ _

private theorem continuousOn_graphsHeight :
    ContinuousOn (graphsHeight G) (graphsCurve G).interior :=
  have (k : Fin n) := (G k).t2Space
  continuousOn_onSum fun k => (G k).contMDiffOn_map.continuousOn.fst

private theorem graphsPart_mk (δ : ℝ) (k : Fin n) (z : (G k).curve.Domain) :
    graphsPart G δ ⟨k, z⟩ =
      graphPart α J X E (G k).curve (G k).frame (G k).field (G k).function δ z := by
  simp only [graphsPart, onSum, Equiv.refl_apply]

private theorem graphsTerm_mk (δ : ℝ) (k : Fin n) (z : (G k).curve.Domain) :
    graphsTerm G δ 0 ⟨k, z⟩ = fderiv ℝ (graphTerm α J X E (G k).curve (G k).frame (G k).field z)
      (fieldJet (G k).field (G k).function z) :=
  ContinuousLinearMap.ext fun _ => (congrArg (_ + ·) (zero_smul ℝ _)).trans (add_zero _)

end Parts

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y] {P : DataPath Y}
  {o : Manifold.Orientation (𝓡 3) Y} {α α' : (y : Y) → TangentSpace (𝓡 3) y [⋀^Fin 1]→L[ℝ] ℝ}
  {J : (y : Y) → TangentSpace (𝓡 3) y →L[ℝ] TangentSpace (𝓡 3) y} {v : Y → Fin 3 → ℝ} {L L₁ : ℝ}
  {Γ : ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
    (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of Y)} {ι : Type*}
  {T : ι → LinearTube (P.frame 0)} {d : FarFloer.Taubes.OrientationData α J}
  (hP : IsFlatPath P o α α' v L₁ T) (hα : IsContactForm o α) (hn : IsNondegenerateReeb α)
  {R : RigidCurrents d Γ L α' (leftMul (P.isLocalFrameOn 0) v) T}
  (hJ : IsCompatibleStructure α J) {n : ℕ}
  {G : Fin n → NormalGraph α J (leftMul (P.isLocalFrameOn 0) v) R.addition} (N : OrbitEnds G T)
  {p : (graphsCurve G).Domain}

/-- The punctured neighbourhoods of a point of a surface. -/
private theorem eventually_nhdsNE {k : Fin n} {p : (G k).curve.Domain}
    {Q : (graphsCurve G).Domain → Prop} : (∀ᶠ z in 𝓝[≠] p, Q ⟨k, z⟩) ↔
      ∀ᶠ z in 𝓝[≠] (⟨k, p⟩ : (graphsCurve G).Domain), Q z := by
  have h1 := nhdsNE_toSum (e := .refl (Fin n)) (u := fun k => (G k).curve) (k := k) p
  exact h1.symm ▸ eventually_map.symm

include hP hα hn hJ

/-- The linearised equations at the end `p`. -/
private theorem OrbitEnds.eventually_near (hp : p ∈ (graphsCurve G).punctures) (δ : ℝ) {ε : ℝ}
    (hε : 0 < ε) :
    let σ : (graphsCurve G).Domain → ℤˣ := onSum (.refl _) fun k => (G k).side
    let l : (graphsCurve G).Domain → ℤ := onSum (.refl _) fun k => (G k).turn
    let A := N.limit p fun i t => R.flow i (1, t)
    ∀ᶠ z in 𝓝[≠] p, let ζ := endCoordinate (graphsCurve G) p (σ p) z
      |graphsHeight G z - (N.period p * ζ.re + N.height p)| ≤ ε ∧
        (∀ q, ‖endTurn (graphsCurve G) p (σ p) (l p) z * graphsTerm G δ 0 z q +
          A ζ.im q.1‖ ≤ ε * ‖q‖) ∧
        ‖endTurn (graphsCurve G) p (σ p) (l p) z • graphsPart G δ z -
          (A ζ.im - complexPart (A ζ.im) + (δ * N.period p) • .id ℝ ℂ)‖ ≤ ε := by
  intro σ l A
  obtain ⟨k, (p : (G k).curve.Domain)⟩ := p
  have h := N.hasTubeEnd k p (toSum_mem_punctures.1 hp)
  refine eventually_nhdsNE.1 ?_
  filter_upwards [h.eventually_norm_add_le hP hα hn hJ hε,
    h.eventually_norm_graphPart_sub_le hP hα hn hJ δ hε,
    h.tendsto_height.eventually (Metric.closedBall_mem_nhds _ hε)] with z h1 h2 h3 ζ
  have h4 := endCoordinate_sumCurve (e := .refl (Fin n)) (u := fun k => (G k).curve) k p z
    ((G k).side p)
  have h5 := endTurn_sumCurve (e := .refl (Fin n)) (u := fun k => (G k).curve) k p z ((G k).side p)
    ((G k).turn p)
  rw [show ζ = _ from h4,
    show endTurn (graphsCurve G) ⟨k, p⟩ (σ ⟨k, p⟩) (l ⟨k, p⟩) ⟨k, z⟩ = _ from h5]
  have h6 (u : ℂ) (S A : ℂ →L[ℝ] ℂ) (δ : ℝ) (m : ℕ) (τ : ℝ) (w : ℂ) :
      (u • S - (A - complexPart A + (δ * (m * τ)) • .id ℝ ℂ)) w =
        u * S w - (1 / 2 * (A w + I * A (I * w)) + δ * (m * τ) * w) := by
    simp only [sub_apply, smul_apply, add_apply, ContinuousLinearMap.id_apply, complexPart,
      ContinuousLinearMap.comp_apply, real_smul, smul_eq_mul]
    push_cast
    simp [mulI]
    ring
  rw [graphsTerm_mk G δ k z, graphsPart_mk G δ k z]
  refine ⟨?_, h1, ContinuousLinearMap.opNorm_le_bound _ hε.le fun w => ?_⟩
  · rw [← sub_sub]
    exact h3
  · rw [show N.period ⟨k, p⟩ = N.cover ⟨k, p⟩ * (T (N.orbit ⟨k, p⟩)).period from rfl, h6]
    exact h2 w

/-- The periods are positive. -/
theorem OrbitEnds.period_pos (hp : p ∈ (graphsCurve G).punctures) : 0 < N.period p :=
  mul_pos (Nat.cast_pos.2 ((N.hasTubeEnd p.1 p.2 (toSum_mem_punctures.1 hp)).contDiff_frame
    hP hα hn hJ).1) (T (N.orbit p)).period_pos

include N in
/-- At large heights the surfaces are near their ends. -/
private theorem OrbitEnds.exists_forall_of_le {τ : ℤˣ} {Q : (graphsCurve G).Domain → Prop}
    (hQ : ∀ p ∈ (graphsCurve G).punctures, onSum (.refl _) (fun k => (G k).side) p = τ →
      ∀ᶠ z in 𝓝[≠] p, Q z) :
    ∃ H : ℝ, ∀ z ∈ (graphsCurve G).interior, H ≤ (τ : ℤ) * graphsHeight G z → Q z := by
  obtain ⟨H, hH⟩ := isCompact_univ.induction_on (p := fun U : Set (graphsCurve G).Domain =>
    ∃ H : ℝ, ∀ z ∈ U, z ∈ (graphsCurve G).interior → H ≤ (τ : ℤ) * graphsHeight G z → Q z)
    ⟨0, fun z hz => hz.elim⟩ (fun U V hUV ⟨H, h⟩ => ⟨H, fun z hz => h z (hUV hz)⟩)
    (fun U V ⟨H, h⟩ ⟨H', h'⟩ => ⟨max H H', fun z hz hz' hzH => hz.elim
      (fun hz => h z hz hz' ((le_max_left _ _).trans hzH))
      fun hz => h' z hz hz' ((le_max_right _ _).trans hzH)⟩) fun p _ => by
    by_cases hp : p ∈ (graphsCurve G).punctures
    · by_cases hpτ : onSum (.refl _) (fun k => (G k).side) p = τ
      · exact ⟨_, mem_nhdsWithin_of_mem_nhds (eventually_nhdsWithin_iff.1 (hQ p hp hpτ)), 0,
          fun z hz hz' _ => hz fun h => hz' (h ▸ hp)⟩
      · have h1 : ∀ᶠ z in 𝓝[≠] p, (τ : ℤ) * graphsHeight G z < 0 := by
          have hc := N.period_pos hP hα hn hJ hp
          filter_upwards [N.eventually_near hP hα hn hJ hp 0 one_pos,
            (tendsto_re_endCoordinate p
              (onSum (.refl _) (fun k => (G k).side) p)).eventually_gt_atTop
                ((|N.height p| + 1) / N.period p)] with z h1 h2
          have h3 := sub_le_mul_of_abs_sub_le (onSum (.refl _) (fun k => (G k).side) p) h1.1
          rw [div_lt_iff₀' hc] at h2
          rw [Int.units_ne_iff_eq_neg.1 hpτ] at h2 h3
          push_cast at h2 h3
          linarith
        exact ⟨_, mem_nhdsWithin_of_mem_nhds (eventually_nhdsWithin_iff.1 h1), 0,
          fun z hz hz' hz0 => ((hz fun h => hz' (h ▸ hp)).not_ge hz0).elim⟩
    · exact ⟨_, mem_nhdsWithin_of_mem_nhds ((((continuousOn_graphsHeight G).continuousAt
        (isOpen_punctured.mem_nhds hp)).const_mul ((τ : ℤ) : ℝ)).eventually_lt_const
          (lt_add_one _)), _, fun z hz _ hz' => (hz.not_ge hz').elim⟩
  exact ⟨H, fun z hz => hH z (mem_univ z) hz⟩

/-- **The part of the linearised equations that is not complex linear** is bounded. -/
theorem OrbitEnds.exists_norm_graphPart_le (hA : ∀ p ∈ (graphsCurve G).punctures,
    Ends.IsSymmetricLoop (N.limit p fun i t => R.flow i (1, t))) (δ : ℝ) (k : Fin n) :
    ∃ K, ∀ z ∈ (G k).curve.interior, ‖graphPart α J (leftMul (P.isLocalFrameOn 0) v) R.addition
      (G k).curve (G k).frame (G k).field (G k).function δ z‖ ≤ K := by
  refine VortexSurface.exists_norm_graphPart_le hP.isReebFrame.contMDiff (G k) δ fun p hp => ?_
  have hp' : (⟨k, p⟩ : (graphsCurve G).Domain) ∈ (graphsCurve G).punctures :=
    toSum_mem_punctures.2 hp
  have h1 := (hA _ hp').contDiff.continuous
  obtain ⟨C, hC⟩ := Ends.exists_norm_le_of_periodic (A := fun t =>
    let A := N.limit ⟨k, p⟩ (fun i t => R.flow i (1, t)) t
    A - complexPart A + (δ * N.period ⟨k, p⟩) • .id ℝ ℂ) (by
      unfold complexPart
      fun_prop) fun t => by simp only [(hA _ hp').periodic t]
  refine ⟨C + 1, (eventually_nhdsNE.2 (N.eventually_near hP hα hn hJ hp' δ one_pos)).mono
    fun z hz => ?_⟩
  have h2 {w : ℂ} (hw : ‖w‖ = 1) (A : ℂ →L[ℝ] ℂ) : ‖A‖ = ‖w • A‖ := by rw [norm_smul, hw, one_mul]
  exact ((congrArg norm (graphsPart_mk G δ k z).symm).trans (h2 (norm_endTurn _ _) _)).trans_le
    ((norm_le_insert' _ _).trans (add_le_add (hC _) hz.2.2))

/-- The deformed equations at the end `p`. -/
private theorem OrbitEnds.eventually_norm_add_le (hp : p ∈ (graphsCurve G).punctures) (δ : ℝ)
    {ε : ℝ} (hε : 0 < ε) :
    let σ : (graphsCurve G).Domain → ℤˣ := onSum (.refl _) fun k => (G k).side
    let l : (graphsCurve G).Domain → ℤ := onSum (.refl _) fun k => (G k).turn
    let A := N.limit p fun i t => R.flow i (1, t)
    ∀ᶠ z in 𝓝[≠] p, ∀ θ : ℝ → ℝ, |θ (graphsHeight G z)| ≤ 1 → ∀ q,
      let t := (endCoordinate (graphsCurve G) p (σ p) z).im
      ‖endTurn (graphsCurve G) p (σ p) (l p) z * graphsTerm G δ θ z q +
        (A t - θ (graphsHeight G z) • (A t - complexPart (A t) + (δ * N.period p) • .id ℝ ℂ)) q.1‖ ≤
          ε * ‖q‖ := by
  intro σ l A
  filter_upwards [N.eventually_near hP hα hn hJ hp δ (half_pos hε)] with z hz θ hθ q t
  obtain ⟨-, h1, h2⟩ := hz
  set D := A t - complexPart (A t) + (δ * N.period p) • .id ℝ ℂ
  set U := endTurn (graphsCurve G) p (σ p) (l p) z
  set x := θ (graphsHeight G z)
  have h3 : U * graphsTerm G δ θ z q + (A t - x • D) q.1 =
      U * graphsTerm G δ 0 z q + A t q.1 + x • (U • graphsPart G δ z - D) q.1 := by
    rw [graphsTerm_eq]
    simp [x]
    ring
  rw [h3, ← add_halves ε, add_mul]
  refine (norm_add_le _ _).trans (add_le_add (h1 q) ?_)
  rw [norm_smul]
  exact (mul_le_of_le_one_left (norm_nonneg _) hθ).trans (((ContinuousLinearMap.le_opNorm _ _).trans
    (mul_le_mul_of_nonneg_right h2 (norm_nonneg _))).trans
      (mul_le_mul_of_nonneg_left (norm_fst_le q) (half_pos hε).le))

/-- **The limits at the ends** of the complex linear part of the linearised equations. -/
theorem OrbitEnds.hasEndLoops_one (δ : ℝ) :
    HasEndLoops (v := graphsCurve G) (onSum (.refl _) fun k => (G k).side)
      (onSum (.refl _) fun k => (G k).turn) (fun p t =>
        complexPart (N.limit p (fun i t => R.flow i (1, t)) t) - (δ * N.period p) • .id ℝ ℂ)
          (graphsTerm G δ 1) := by
  intro p hp ε hε
  filter_upwards [N.eventually_norm_add_le hP hα hn hJ hp δ hε] with z hz q
  refine Eq.trans_le ?_ (hz 1 (by simp) q)
  rw [Pi.one_apply, one_smul, ← sub_sub, sub_sub_cancel]

variable {δ : ℝ} {τ τ' : ℤˣ} {ps : List (graphsCurve G).Domain} (hps : ps.Nodup ∧
  ∀ p, p ∈ ps ↔ p ∈ (graphsCurve G).punctures ∧ onSum (.refl _) (fun k => (G k).side) p = τ)

include hps

/-- **Systems attached to the ends of one side** are near a change of the function of the height. -/
private theorem OrbitEnds.eventually_norm_sub_attachAll_le
    (hK : ∃ K, ∀ z ∈ (graphsCurve G).interior, ‖graphsPart G δ z‖ ≤ K)
    (b : (graphsCurve G).Domain → ValueBorder (ℝ × ℝ)) {ε : ℝ} (hε : 0 < ε) :
    let σ : (graphsCurve G).Domain → ℤˣ := onSum (.refl _) fun k => (G k).side
    let l : (graphsCurve G).Domain → ℤ := onSum (.refl _) fun k => (G k).turn
    ∀ᶠ s : ℝ in atTop, ∀ (S : SurfaceSystem (graphsCurve G)) (θ θ' : ℝ → ℝ),
      S.term = graphsTerm G δ θ → (∀ h, θ' h = θ h + endSwitch τ τ' (h - (τ : ℤ) * s)) →
        ∀ z ∈ (graphsCurve G).interior, ‖graphsTerm G δ θ' z - (S.attachAll σ l
          (fun p => (s - (τ : ℤ) * N.height p) / N.period p) (ps.map fun p => (p, turningSystem
            (N.period p) δ τ' (N.limit p fun i t => R.flow i (1, t)) (b p)))).term z‖ ≤ ε := by
  classical
  intro σ l
  obtain ⟨K, hK⟩ := hK
  obtain ⟨η, hη, h1⟩ := exists_abs_endSwitch_sub_le (show 0 < ε / (2 * (|K| + 1)) by positivity)
  let ζ (p z) := endCoordinate (graphsCurve G) p (σ p) z
  let A (p) := N.limit p fun i t => R.flow i (1, t)
  have h2 : ∀ᶠ M : ℝ in atTop, ∀ p ∈ ps, ∀ z ∈ (chartAt ℂ p).source, M < (σ p : ℤ) * (ζ p z).re →
      (|graphsHeight G z - (N.period p * (ζ p z).re + N.height p)| ≤ η ∧
        ‖endTurn (graphsCurve G) p (σ p) (l p) z • graphsPart G δ z -
          (A p (ζ p z).im - complexPart (A p (ζ p z).im) + (δ * N.period p) • .id ℝ ℂ)‖ ≤ ε / 2) ∧
      ∀ q ∈ ps, q ≠ p → z ∈ (chartAt ℂ q).source → (σ q : ℤ) * (ζ q z).re ≤ M := by
    refine (eventually_all_finite ps.finite_toSet).2 fun p hp => ?_
    obtain ⟨M, hM⟩ := exists_forall_mem_source (σ p) (N.eventually_near hP hα hn hJ
      ((hps.2 p).1 hp).1 δ (lt_min hη (half_pos hε)))
    have h2 : ∀ᶠ M : ℝ in atTop, ∀ q ∈ ps, q ≠ p → ∀ z ∈ (chartAt ℂ p).source,
        M < (σ p : ℤ) * (ζ p z).re → z ∈ (chartAt ℂ q).source → (σ q : ℤ) * (ζ q z).re ≤ M :=
      (eventually_all_finite ps.finite_toSet).2 fun q _ => by
        by_cases hqp : q = p
        · exact .of_forall fun _ h => (h hqp).elim
        obtain ⟨a, ha⟩ := exists_re_endCoordinate_le (Ne.symm hqp) (σ p) (σ q)
        filter_upwards [eventually_ge_atTop a] with M hM _ z hz hz' hzq using
          (ha z hz (hM.trans hz'.le) hzq).trans hM
    filter_upwards [eventually_ge_atTop M, h2] with M' hM' h2 z hz hz'
    obtain ⟨h3, -, h4⟩ := hM z hz (hM'.trans_lt hz')
    exact ⟨⟨h3.trans (min_le_left _ _), h4.trans (min_le_right _ _)⟩,
      fun q hq hqp hzq => h2 q hq hqp z hz hz' hzq⟩
  obtain ⟨M, h2⟩ := h2.exists
  obtain ⟨H, h3⟩ := N.exists_forall_of_le hP hα hn hJ (τ := τ) (Q := fun z =>
    ∃ p ∈ ps, z ∈ (chartAt ℂ p).source ∧ M < (σ p : ℤ) * (ζ p z).re) fun p hp hpτ => by
      filter_upwards [nhdsWithin_le_nhds ((chartAt ℂ p).open_source.mem_nhds
        (mem_chart_source ℂ p)), (tendsto_re_endCoordinate p (σ p)).eventually_gt_atTop M]
        with z h3 h4 using ⟨p, (hps.2 p).2 ⟨hp, hpτ⟩, h3, h4⟩
  filter_upwards [eventually_ge_atTop (H + 1), (eventually_all_finite ps.finite_toSet).2 fun p _ =>
    eventually_ge_atTop (N.period p * M + |N.height p| + 1)] with s h4 h5 S θ θ' hS hθ z hz
  have hτ := cast_mul_self τ
  -- a system that is far away
  have h6 (q) (hq : q ∈ ps) (hzq : z ∈ (chartAt ℂ q).source → (σ q : ℤ) * (ζ q z).re ≤ M) :
      SurfaceSystem.endTerm σ l q ((s - (τ : ℤ) * N.height q) / N.period q)
        (turningSystem (N.period q) δ τ' (A q) (b q)) z = 0 := by
    obtain ⟨hq', hqτ⟩ : q ∈ (graphsCurve G).punctures ∧ σ q = τ := (hps.2 q).1 hq
    refine indicator_apply_eq_zero.2 fun h => ?_
    have h7 := hzq h
    rw [hqτ] at h7 ⊢
    rw [limit_sub_term, endSwitch_eq_zero]
    · exact ContinuousLinearMap.ext fun w => by simp
    · have hc := N.period_pos hP hα hn hJ hq'
      have h8 : (τ : ℤ) * (N.period q * ((ζ q z).re - (τ : ℤ) * ((s - (τ : ℤ) * N.height q) /
          N.period q))) = N.period q * ((τ : ℤ) * (ζ q z).re) - s + (τ : ℤ) * N.height q := by
        field_simp
        linear_combination ((τ : ℤ) * N.height q - s) * hτ
      rw [show endCoordinate (graphsCurve G) q τ z = ζ q z by rw [← hqτ], h8]
      linarith [h5 q hq, mul_le_mul_of_nonneg_left h7 hc.le, mul_le_abs τ (N.height q)]
  have h7 : (S.attachAll σ l (fun p => (s - (τ : ℤ) * N.height p) / N.period p)
      (ps.map fun p => (p, turningSystem (N.period p) δ τ' (A p) (b p)))).term z =
        graphsTerm G δ θ z + ∑ p ∈ ps.toFinset, SurfaceSystem.endTerm σ l p
          ((s - (τ : ℤ) * N.height p) / N.period p)
            (turningSystem (N.period p) δ τ' (A p) (b p)) z := by
    rw [SurfaceSystem.term_attachAll, List.map_map, hS, List.sum_toFinset _ hps.1]
    rfl
  rw [h7, graphsTerm_eq G δ θ', graphsTerm_eq G δ θ, hθ]
  by_cases h8 : ∃ p ∈ ps, z ∈ (chartAt ℂ p).source ∧ M < (σ p : ℤ) * (ζ p z).re
  · obtain ⟨p, hp, hzp, hzM⟩ := h8
    obtain ⟨⟨h8, h9⟩, h10⟩ := h2 p hp z hzp hzM
    have hpτ : σ p = τ := ((hps.2 p).1 hp).2
    have hc := N.period_pos hP hα hn hJ ((hps.2 p).1 hp).1
    have h11 : SurfaceSystem.endTerm σ l p ((s - (τ : ℤ) * N.height p) / N.period p)
        (turningSystem (N.period p) δ τ' (A p) (b p)) z = _ := indicator_of_mem hzp _
    rw [Finset.sum_eq_single p (fun q hq hqp => h6 q (List.mem_toFinset.1 hq)
      (h10 q (List.mem_toFinset.1 hq) hqp)) fun h => (h (List.mem_toFinset.2 hp)).elim, h11, hpτ,
      limit_sub_term, ← hpτ]
    rw [← hpτ] at hτ
    have h12 : N.period p * ((ζ p z).re - (σ p : ℤ) * ((s - (σ p : ℤ) * N.height p) / N.period p)) =
        N.period p * (ζ p z).re + N.height p - (σ p : ℤ) * s := by
      field_simp
      linear_combination N.height p * hτ
    refine (norm_change_le _ _ _ (norm_endTurn _ _) _ _ _).trans ((add_le_add (mul_le_mul
      (h1 _ _ _ _ ?_) ((hK z hz).trans ((le_abs_self K).trans (lt_add_one |K|).le))
        (norm_nonneg _) (by positivity)) (mul_le_mul (abs_endSwitch_le _ _ _) h9 (norm_nonneg _)
          zero_le_one)).trans_eq ?_)
    · rw [h12, sub_sub_sub_cancel_right]
      exact h8
    · field_simp
      ring
  · rw [Finset.sum_eq_zero fun q hq => h6 q (List.mem_toFinset.1 hq) fun hzq =>
      le_of_not_gt fun h => h8 ⟨q, List.mem_toFinset.1 hq, hzq, h⟩, endSwitch_eq_zero, add_zero,
        add_zero, sub_self, norm_zero]
    · exact hε.le
    · have h9 := not_le.1 fun h => h8 (h3 z hz h)
      rw [mul_sub, ← mul_assoc, hτ]
      linarith

include N in
omit hps in
/-- The heights tend to infinity at the ends. -/
private theorem OrbitEnds.eventually_le_height (hp : p ∈ (graphsCurve G).punctures) (u : ℝ) :
    let σ : (graphsCurve G).Domain → ℤˣ := onSum (.refl _) fun k => (G k).side
    ∀ᶠ z in 𝓝[≠] p, u ≤ (σ p : ℤ) * graphsHeight G z := by
  intro σ
  have hc0 := N.period_pos hP hα hn hJ hp
  filter_upwards [N.eventually_near hP hα hn hJ hp 0 one_pos,
    (tendsto_re_endCoordinate p (σ p)).eventually_ge_atTop ((u + 1 + |N.height p|) / N.period p)]
    with z h1 h2
  linarith [(div_le_iff₀' hc0).1 h2, sub_le_mul_of_abs_sub_le (σ p) h1.1]

omit hps in
/-- Far out in the end at `p` the deformed equations are close to their limits if `θ` is constant
there. -/
private theorem OrbitEnds.exists_isClose (hp : p ∈ (graphsCurve G).punctures) (δ : ℝ) (τ' : ℤˣ)
    (b : ValueBorder (ℝ × ℝ)) {ε : ℝ} (hε : 0 < ε) :
    let σ : (graphsCurve G).Domain → ℤˣ := onSum (.refl _) fun k => (G k).side
    ∃ M : ℝ, ∀ (u ρ : ℝ) (θ : ℝ → ℝ) (B : (graphsCurve G).Domain → ℝ → ℂ →L[ℝ] ℂ)
      (c : FunctionBorder Y), (∀ h, u ≤ (σ p : ℤ) * h → θ h = if -σ p = τ' then 0 else 1) →
      B p =
        (turningSystem (N.period p) δ τ' (N.limit p fun i t => R.flow i (1, t)) b).limit (-σ p) →
      (∀ H ∈ range c.unknown ∪ range c.equation, ∀ t y, u ≤ (σ p : ℤ) * t → H t y = 0) →
      M ≤ ρ → u + M ≤ N.period p * ρ → (graphsSystem G δ θ B c).IsClose σ
        (onSum (.refl _) fun k => (G k).turn) p ρ ε := by
  intro σ
  obtain ⟨M, hM⟩ := exists_forall_mem_source (σ p) ((N.eventually_near hP hα hn hJ hp δ one_pos).and
    ((N.eventually_norm_add_le hP hα hn hJ hp δ hε).and (eventually_mem_interior p)))
  refine ⟨max (M + 1) (|N.height p| + 1), fun u ρ θ B c hθ hB hc hρ huρ z hz _ hzρ => ?_⟩
  obtain ⟨⟨h1, -⟩, h2, h3⟩ := hM z hz ((lt_add_one M).trans_le ((le_max_left _ _).trans
    (hρ.trans hzρ)))
  have hc0 := N.period_pos hP hα hn hJ hp
  have h4 : u ≤ (σ p : ℤ) * graphsHeight G z := by
    linarith [mul_le_mul_of_nonneg_left hzρ hc0.le, le_max_right (M + 1) (|N.height p| + 1),
      sub_le_mul_of_abs_sub_le (σ p) h1]
  have h5 := hθ _ h4
  refine ⟨fun q => ?_, fun i => ?_, fun i => ?_⟩
  · refine Eq.trans_le ?_ (h2 θ (by rw [h5]; split_ifs <;> simp) q)
    rw [h5]
    refine congrArg (fun L : ℂ →L[ℝ] ℂ => ‖_ + L q.1‖) ((congrFun hB _).trans ?_)
    simp only [turningSystem]
    split_ifs <;> module
  · obtain ⟨L, -, hL⟩ := exists_graphUnknown_eq (G z.1)
    exact ((hL z.2 (toSum_mem_interior.1 h3)).1 _).trans
      ((congrArg _ (hc _ (.inl ⟨i, rfl⟩) _ _ h4)).trans (map_zero _))
  · obtain ⟨L, -, hL⟩ := exists_graphEquation_eq (G z.1) hP.isReebFrame.contMDiff
      hP.isReebFrame.dotProduct_self
    exact ((hL z.2 (toSum_mem_interior.1 h3)).1 _).trans
      ((congrArg _ (hc _ (.inr ⟨i, rfl⟩) _ _ h4)).trans (map_zero _))

omit hps in
/-- The limits of the equations that turn at the ends of one side. -/
private theorem OrbitEnds.hasEndLoops_turn {s u : ℝ} {θ θ' : ℝ → ℝ}
    {B B' : (graphsCurve G).Domain → ℝ → ℂ →L[ℝ] ℂ}
    (b : (graphsCurve G).Domain → ValueBorder (ℝ × ℝ))
    (hB : HasEndLoops (v := graphsCurve G) (onSum (.refl _) fun k => (G k).side)
      (onSum (.refl _) fun k => (G k).turn) B (graphsTerm G δ θ))
    (hB' : ∀ p ∈ (graphsCurve G).punctures, B' p =
      if onSum (.refl _) (fun k => (G k).side) p = τ then (turningSystem (N.period p) δ τ'
        (N.limit p fun i t => R.flow i (1, t)) (b p)).limit τ else B p)
    (hθ : ∀ h, θ' h = θ h + endSwitch τ τ' (h - (τ : ℤ) * s))
    (hu : ∀ h, u ≤ (τ : ℤ) * h → θ h = if -τ = τ' then 0 else 1) :
    HasEndLoops (v := graphsCurve G) (onSum (.refl _) fun k => (G k).side)
      (onSum (.refl _) fun k => (G k).turn) B' (graphsTerm G δ θ') := by
  intro p hp ε hε
  have hp' := hB' p hp
  by_cases hpτ : onSum (.refl _) (fun k => (G k).side) p = τ
  · rw [if_pos hpτ] at hp'
    filter_upwards [N.eventually_norm_add_le hP hα hn hJ hp δ hε,
      N.eventually_le_height hP hα hn hJ hp (max u (s + 1))] with z h1 h2 q
    rw [hpτ] at h2
    have h3 : θ' (graphsHeight G z) = if τ = τ' then 0 else 1 := by
      rw [hθ, hu _ ((le_max_left _ _).trans h2), endSwitch_eq_sub, add_sub_cancel]
      rw [mul_sub, ← mul_assoc, cast_mul_self]
      linarith [le_max_right u (s + 1)]
    refine Eq.trans_le ?_ (h1 θ' (by rw [h3]; split_ifs <;> simp) q)
    rw [h3]
    refine congrArg (fun L : ℂ →L[ℝ] ℂ => ‖_ + L q.1‖) ((congrFun hp' _).trans ?_)
    simp only [turningSystem]
    split_ifs <;> module
  · rw [if_neg hpτ] at hp'
    filter_upwards [hB p hp ε hε, N.eventually_le_height hP hα hn hJ hp (1 - s)] with z h1 h2 q
    rw [Int.units_ne_iff_eq_neg.1 hpτ] at h2
    push_cast at h2
    have h3 : θ' (graphsHeight G z) = θ (graphsHeight G z) := by
      rw [hθ, endSwitch_eq_zero, add_zero]
      rw [mul_sub, ← mul_assoc, cast_mul_self]
      linarith
    rw [hp', graphsTerm_eq, h3, ← graphsTerm_eq]
    exact h1 q

variable {σ₀ : (ℝ → ℂ →L[ℝ] ℂ) → (ℝ → ℂ →L[ℝ] ℂ) → BorderFunction CylinderSobolev CylinderSquare}
  {dg : (ℝ → ℂ →L[ℝ] ℂ) → ZMod 2} {O : Type*} [LinearOrder O] {r : (graphsCurve G).Domain → O}
  {ν : SurfaceSystem (graphsCurve G) → ℤ}

/-- **The equations turn at the ends of one side.** -/
theorem OrbitEnds.exists_isRegular_turn (hν : AreSurfaceSigns σ₀ dg (isSurfaceField_graphs G) r ν)
    (hA : ∀ p ∈ (graphsCurve G).punctures,
      Ends.IsSymmetricLoop (N.limit p fun i t => R.flow i (1, t)))
    {b : (graphsCurve G).Domain → ValueBorder (ℝ × ℝ)} (hb : ∀ p ∈ ps, (turningSystem (N.period p) δ
      τ' (N.limit p fun i t => R.flow i (1, t)) (b p)).IsRegular) {c : FunctionBorder Y}
    (hc : ∀ ε > 0, ∀ᶠ s : ℝ in atTop, ∀ c' : FunctionBorder Y, ∀ A,
      (ps.foldl (fun b' p => b'.append ((b p).carry (onSum (.refl _) fun k => (G k).side)
        (onSum (.refl _) fun k => (G k).turn) p ((s - (τ : ℤ) * N.height p) / N.period p)))
          (graphsSystem G 0 0 A c').border).IsNear (isSurfaceField_graphs G) ε
            (graphsSystem G 0 0 A (c'.append (c.move ((τ : ℤ) * s)))).border) (m n : ℕ) {κ : ℝ}
    (hκ : 0 < κ) :
    let σ : (graphsCurve G).Domain → ℤˣ := onSum (.refl _) fun k => (G k).side
    let ℓ p := turningSystem (N.period p) δ τ' (N.limit p fun i t => R.flow i (1, t)) (b p)
    ∃ s₀ κ' : ℝ, 0 < κ' ∧ ∀ (s u : ℝ) (θ θ' : ℝ → ℝ)
      (B B' : (graphsCurve G).Domain → ℝ → ℂ →L[ℝ] ℂ) (c' : FunctionBorder Y), c'.m = m → c'.n = n →
        (graphsSystem G δ θ B c').IsRegular (isSurfaceField_graphs G) κ →
        (∀ p ∈ ps, B p = (ℓ p).limit (-τ)) →
        (∀ p ∈ (graphsCurve G).punctures, B' p = if σ p = τ then (ℓ p).limit τ else B p) →
        Continuous θ' → (∀ h, θ' h ∈ Icc 0 1) →
        (∀ h, θ' h = θ h + Real.smoothTransition (1 - (τ' : ℤ) * (h - (τ : ℤ) * s)) -
          if -τ = τ' then 0 else 1) →
        (∀ h, u ≤ (τ : ℤ) * h → θ h = if -τ = τ' then 0 else 1) →
        (∀ H ∈ range c'.unknown ∪ range c'.equation, ∀ t y, u ≤ (τ : ℤ) * t → H t y = 0) →
        s₀ ≤ s → u + s₀ ≤ s →
        let S := graphsSystem G δ θ B c'
        let S' := graphsSystem G δ θ' B' (c'.append (c.move ((τ : ℤ) * s)))
        S'.IsRegular (isSurfaceField_graphs G) κ' ∧
          ν S' = attachSign σ r dg B n (ps.map fun p => (p, ℓ p)) *
            (ν S * (ps.map fun p => (ℓ p).signBy σ₀).prod) := by
  intro σ ℓ
  set L := ps.map fun p => (p, ℓ p)
  obtain ⟨ε, hε, κ', hκ', a, h1⟩ := hν.exists_attachAll (L := L) (by
    rw [List.map_map]
    exact (List.map_id ps).symm ▸ hps.1) (fun q hq => by
      obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hq
      exact ⟨((hps.2 p).1 hp).1, hb p hp⟩) m n hκ
  have hK := N.exists_norm_graphPart_le hP hα hn hJ hA δ
  have hK' : ∃ K, ∀ z ∈ (graphsCurve G).interior, ‖graphsPart G δ z‖ ≤ K := by
    choose K hK using hK
    obtain ⟨B, hB⟩ := (finite_range K).bddAbove
    exact ⟨B, fun ⟨k, z⟩ hz => ((congrArg norm (graphsPart_mk G δ k z)).trans_le
      (hK k z (toSum_mem_interior.1 hz))).trans (hB ⟨k, rfl⟩)⟩
  have h2 : ∀ᶠ M : ℝ in atTop, ∀ p ∈ ps, ∀ (u ρ : ℝ) (θ : ℝ → ℝ)
      (B : (graphsCurve G).Domain → ℝ → ℂ →L[ℝ] ℂ) (c : FunctionBorder Y),
      (∀ h, u ≤ (σ p : ℤ) * h → θ h = if -σ p = τ' then 0 else 1) → B p = (ℓ p).limit (-σ p) →
      (∀ H ∈ range c.unknown ∪ range c.equation, ∀ t y, u ≤ (σ p : ℤ) * t → H t y = 0) →
      M ≤ ρ → u + M ≤ N.period p * ρ → (graphsSystem G δ θ B c).IsClose σ
        (onSum (.refl _) fun k => (G k).turn) p ρ ε := by
    refine (eventually_all_finite ps.finite_toSet).2 fun p hp => ?_
    obtain ⟨M, hM⟩ := N.exists_isClose hP hα hn hJ ((hps.2 p).1 hp).1 δ τ' (b p) hε
    filter_upwards [eventually_ge_atTop M] with M' hM' u ρ θ B c h3 h4 h5 h6 h7 using
      hM u ρ θ B c h3 h4 h5 (hM'.trans h6) (by linarith)
  obtain ⟨M, h2, hMa⟩ := (h2.and (eventually_ge_atTop a)).exists
  obtain ⟨s₀, hs₀⟩ := eventually_atTop.1 ((N.eventually_norm_sub_attachAll_le hP hα hn hJ hps hK' b
    hε (τ' := τ')).and ((hc ε hε).and ((eventually_all_finite ps.finite_toSet).2 fun p _ =>
      (eventually_ge_atTop (N.period p * (M + a) + |N.height p|)).and
        (eventually_ge_atTop (M + N.period p * a + |N.height p|)))))
  refine ⟨s₀, κ', hκ', fun s u θ θ' B B' c' hm' hn' hS hB hB' hθc hθI hθ hθu hc' hs hus => ?_⟩
  replace hθ (h : ℝ) : θ' h = θ h + endSwitch τ τ' (h - (τ : ℤ) * s) :=
    (hθ h).trans (add_sub_assoc _ _ _)
  obtain ⟨h3, h4, h5⟩ := hs₀ s hs
  set S := graphsSystem G δ θ B c'
  refine ((h1 S (graphsSystem G δ θ' B' (c'.append (c.move ((τ : ℤ) * s))))
    (fun p => max M ((u + M) / N.period p)) (fun p => (s - (τ : ℤ) * N.height p) / N.period p)
      hS hm' hn' (fun q hq => ?_) ?_).imp_right fun h => h.trans ?_)
  · obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hq
    obtain ⟨hp', hpτ⟩ : p ∈ (graphsCurve G).punctures ∧ σ p = τ := (hps.2 p).1 hp
    have hc0 := N.period_pos hP hα hn hJ hp'
    obtain ⟨h6, -⟩ := h5 p hp
    obtain ⟨-, h7⟩ := (hs₀ s₀ le_rfl).2.2 p hp
    have h8 := mul_le_abs τ (N.height p)
    refine ⟨?_, h2 p hp u _ θ B c' ?_ ?_ ?_ (le_max_left _ _) ?_, hMa.trans (le_max_left _ _), ?_⟩
    · exact (hB p hp).trans (congrArg (fun τ => (ℓ p).limit (-τ)) hpτ.symm)
    · rwa [hpτ]
    · rw [hpτ]
      exact hB p hp
    · rwa [hpτ]
    · exact (div_le_iff₀' hc0).1 (le_max_right _ _)
    · have h9 : (u + M) / N.period p * N.period p = u + M := div_mul_cancel₀ _ hc0.ne'
      rw [le_div_iff₀ hc0, add_mul, max_mul_of_nonneg _ _ hc0.le, h9, ← le_sub_iff_add_le]
      exact max_le (by linarith) (by linarith)
  · refine ⟨isBoundedTerm_graphsTerm G hK hP.isReebFrame.contMDiff hθc ⟨1, fun t => ?_⟩,
      fun z Q hz => ?_, N.hasEndLoops_turn hP hα hn hJ b hS.hasEndLoops hB' hθ hθu, fun p hp => ?_,
      h3 S θ θ' rfl hθ, ?_⟩
    · rw [abs_of_nonneg (hθI t).1]
      exact (hθI t).2
    · refine (congrArg norm ?_).trans_le (hS.norm_le z Q hz)
      have h6 : graphsTerm G δ θ' z (0, Q) = graphsTerm G δ θ z (0, Q) := by
        rw [graphsTerm_eq G δ θ', graphsTerm_eq G δ θ]
        simp
      exact h6
    · refine (hB' p hp).trans (Eq.trans ?_ (limit_attachAll_map hps.1 ℓ S p).symm)
      by_cases hpτ : σ p = τ
      · rw [if_pos hpτ, if_pos ((hps.2 p).2 ⟨hp, hpτ⟩)]
        exact congrArg (ℓ p).limit hpτ.symm
      · rw [if_neg hpτ, if_neg fun h => hpτ ((hps.2 p).1 h).2]
        rfl
    · exact ((SurfaceSystem.border_attachAll S).trans (List.foldl_map ..)).symm ▸ h4 c' B
  · rw [List.map_map]
    rfl

end SeibergWitten.VortexSurface
