/-
The weights of the rigid curves near a curve that passes a node.
-/
import Canon.Lemmas.BareCurves.CrossingSum
import Canon.Lemmas.BareCurves.Node.Branching
import Canon.Lemmas.BareCurves.NodeSigns
import Canon.Lemmas.FurtherProofs.SkeinCount.SignComp
import Canon.Lemmas.SkeinCount.NodeSigns.Closed

/-!
# The weights of rigid curves near a node

While the almost complex structure moves, a rigid holomorphic curve passes a node: two points of its
boundary meet, or an interior point passes the Lagrangian.  Let `k` be the sign of the frame of the
node.  The holomorphic curves nearby are the motion of the curve, with its weight, and on one side
`ε` of this time the curves with a band or a hole, with the weight times `-k ε`.

## Main definition

* `SkeinsOnBranes.NodeSigns.HasWeight`: the weight of a rigid holomorphic curve.

## Main results

* `SkeinsOnBranes.NodeSigns.eventually_hasWeight_band`
* `SkeinsOnBranes.NodeSigns.eventually_hasWeight_hole`
-/

open AlgebraicTopology BareCurves Filter Manifold FurtherProofs.OoguriVafa Set SkeinCount Topology
open scoped ContDiff

noncomputable section

namespace SkeinsOnBranes.NodeSigns

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {X : Type}
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X] {M : Type} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] [ConnectedSpace M] {i : M → X}
  {o : Manifold.Orientation (𝓡 3) M} {p₀ : OrientedFrameBundle o}

/-- **The weight of a rigid holomorphic curve** is its sign, times `(-1) ^ (g - 1)` for each closed
component of genus `g`. -/
def HasWeight (J : EndoField E X) (i : M → X) (s : SpinStructureB o p₀) (u : BareMap (range i))
    (σ : ℤˣ) : Prop :=
  HasSign J u.toFun i s (IsTotalCount.closedSign u * σ)

variable {s : SpinStructureB o p₀} {u v : BareMap (range i)} {σ k : ℤˣ}

/-- Isomorphic curves have the same weight. -/
theorem HasWeight.of_isIsomorphic {J : EndoField E X} (h : HasWeight J i s u σ)
    (hv : v.IsIsomorphic u) : HasWeight J i s v σ := by
  rw [HasWeight, closedSign_eq_of_isIsomorphic hv]
  obtain ⟨e, he, h1⟩ := hv
  exact h1 ▸ HasSign.comp h he

variable {J : ℝ → EndoField E X} {t₀ : ℝ} {w : ℝ → u.carrier → X}

/-- The curves near a node, if the curves `b r` branch off at the times `τ r`. -/
private theorem eventually_hasWeight_of_branch {τ : ℝ → ℝ} {b : ℝ → BareMap (range i)} {R : ℝ}
    {ε₀ : ℤˣ} (hτ : DifferentiableAt ℝ τ 0) (h0 : τ 0 = t₀) (hε₀ : 0 < (ε₀ : ℝ) * deriv τ 0)
    (hb : ∀ᶠ r in 𝓝[>] 0, eulerCharacteristic (b r).carrier = eulerCharacteristic u.carrier - 1 ∧
      HasWeight (J (τ r)) i s (b r) (-(k * ε₀) * σ))
    (h : ∀ δ > 0, ∀ᶠ q in around t₀ u, q.2.IsHolomorphic (fun _ => J q.1) →
      (∃ e : u.carrier ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ q.2.carrier, q.2.toFun ∘ e = w q.1) ∨
        ∃ r ∈ Ioo 0 δ, r < R ∧ τ r = q.1 ∧ q.2.IsIsomorphic (b r)) :
    ∀ᶠ q in around t₀ u, q.2.IsHolomorphic (fun _ => J q.1) →
      (∃ e : u.carrier ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ q.2.carrier, q.2.toFun ∘ e = w q.1) ∨
        eulerCharacteristic q.2.carrier = eulerCharacteristic u.carrier - 1 ∧
          ∀ ε : ℤˣ, 0 < (ε : ℝ) * (q.1 - t₀) → HasWeight (J q.1) i s q.2 (-(k * ε) * σ) := by
  have h1 : ∀ᶠ r in 𝓝[>] 0, 0 < (ε₀ : ℝ) * (τ r - t₀) := by
    filter_upwards [(hτ.hasDerivAt.tendsto_slope_zero_right.const_mul (ε₀ : ℝ)).eventually_const_lt
      hε₀, self_mem_nhdsWithin] with r hr hr0
    rw [zero_add, h0, smul_eq_mul, mul_left_comm] at hr
    exact pos_of_mul_pos_right hr (inv_pos.2 hr0).le
  obtain ⟨δ, hδ, h2⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 (hb.and h1)
  filter_upwards [h δ hδ] with q hq hqJ
  refine (hq hqJ).imp_right ?_
  rintro ⟨r, hr, -, hrq, hiso⟩
  obtain ⟨⟨h5, h3⟩, h4⟩ := h2 hr
  rw [hrq] at h3 h4
  refine ⟨?_, fun ε hε => ?_⟩
  · obtain ⟨e, -⟩ := hiso
    rw [← h5, eulerCharacteristic_eq_of_homeomorph e.toHomeomorph]
  · have h6 : ε = ε₀ := by
      obtain rfl | rfl := Int.units_eq_one_or ε <;> obtain rfl | rfl := Int.units_eq_one_or ε₀ <;>
        first | rfl | (exfalso; push_cast at hε h4; linarith)
    exact h6 ▸ h3.of_isIsomorphic hiso

/-- A number other than zero has a sign. -/
theorem exists_units_mul_pos {d : ℝ} (hd : d ≠ 0) : ∃ ε : ℤˣ, 0 < (ε : ℝ) * d := by
  obtain h | h := hd.lt_or_gt
  exacts [⟨-1, by simpa using h⟩, ⟨1, by simpa using h⟩]

variable [T2Space X] (hJ : IsSmoothFamily J t₀)
  (hη : ∀ᶠ t in 𝓝 t₀, ∃ η : SymplecticForm 𝓘(ℝ, E) X, η.IsTamed (J t) ∧
    η.IsLagrangianEmbedding (𝓡 3) i)
  (hΩ : ∀ᶠ t in 𝓝 t₀, ∃ Ω, IsRealVolumeForm (J t) i Ω)
  (hu : ∀ p, Function.Injective (mfderiv (𝓡∂ 2) 𝓘(ℝ, E) u.toFun p))
  (hσ : HasWeight (J t₀) i s u σ) (hw : IsMotion J t₀ u w)
include hJ hη hΩ hu hσ hw

/-- **The motion of a rigid curve** has its weight. -/
theorem eventually_hasWeight_of_comp_eq : ∀ᶠ t in 𝓝 t₀, ∀ (v : BareMap (range i))
    (e : u.carrier ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ v.carrier), v.IsHolomorphic (fun _ => J t) →
      v.toFun ∘ e = w t → HasWeight (J t) i s v σ := by
  obtain ⟨η, hη₀, hi⟩ := hη.self_of_nhds
  obtain ⟨Ω, hΩ⟩ := hΩ.self_of_nhds
  obtain ⟨hJ₀, -, -, hs⟩ := (hasSign_iff_hasSignFor _ i u.toFun s _).1 hσ
  have hJO : ∀ᶠ t in 𝓝 t₀, IsAlmostComplexStructure (J t) := by
    obtain ⟨O, hO, hO', -⟩ := hJ
    exact mem_of_superset hO hO'
  have h1 := eventually_hasSignFor (isSpinTest_spinStructure s) hJ (y := w)
    (hw.2.1.symm ▸ isBorderedCurve_of_isHolomorphic hi hJ₀ hη₀ (hw.isHolomorphic hs) hu)
    (hΩ.isRealVolume (hw.2.1.symm ▸ hw.contMDiff)) (fun p => .of_forall fun r => hw.1 r) hw.2.2
    (hw.2.1.symm ▸ hs)
  filter_upwards [h1, hJO, hη] with t h1 h2 h3 v e hv he
  exact (hasSign_iff_hasSignFor _ i v.toFun s _).2
    ⟨h2, h3, inferInstance, closedSign_congr e ▸ h1 v hv e he⟩

variable [SecondCountableTopology X] (hi : IsClosed (range i))
  (hflat : IsFlat J i (range u.toFun) t₀)
include hi hflat

/-- **The curves near a hyperbolic node** of the sign `k` are the motion of the curve and the curves
with a band.  The latter have its weight times `-k ε` at times on the side `ε`. -/
theorem eventually_hasWeight_band (hn : IsHyperbolic E t₀ u w) (hk : HasBandSign E i o t₀ u w k)
    (hB : ∀ B : Band J i t₀ u,
      (∀ᶠ r in 𝓝[>] 0, (B.curve r).IsHolomorphic fun _ => J (B.time r)) → deriv B.time 0 ≠ 0) :
    ∀ᶠ q in around t₀ u, q.2.IsHolomorphic (fun _ => J q.1) →
      (∃ e : u.carrier ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ q.2.carrier, q.2.toFun ∘ e = w q.1) ∨
        eulerCharacteristic q.2.carrier = eulerCharacteristic u.carrier - 1 ∧
          ∀ ε : ℤˣ, 0 < (ε : ℝ) * (q.1 - t₀) → HasWeight (J q.1) i s q.2 (-(k * ε) * σ) := by
  obtain ⟨η, hη₀, hi'⟩ := hη.self_of_nhds
  obtain ⟨-, -, -, hs⟩ := (hasSign_iff_hasSignFor _ i u.toFun s _).1 hσ
  obtain ⟨-, B, -, hB₂, hB₃⟩ := exists_band hi' hi hJ hη₀ hflat hu hs hw hn
  have hR : ∀ᶠ r in 𝓝[>] 0, r ∈ Ioo 0 (B.radius ^ 2) := Ioo_mem_nhdsGT (pow_pos B.radius_pos 2)
  have hB₄ := hR.mono fun r hr => (hB₂ r hr).1
  obtain ⟨ε₀, hε₀⟩ := exists_units_mul_pos (hB B hB₄)
  refine eventually_hasWeight_of_branch ((B.contDiffOn_time.contDiffAt
    (Metric.ball_mem_nhds 0 (pow_pos B.radius_pos 2))).differentiableAt (by simp)) B.time_zero hε₀
    ?_ hB₃
  filter_upwards [hR, Supplements.eventually_hasSign_band hJ hη hΩ (hw.isHolomorphic hs) hu hσ hw
    hn hk B hB₄ hε₀] with r hr h
  refine ⟨(hB₂ r hr).2, ?_⟩
  rw [HasWeight, closedSign_eq_finprod, finprod_closedSign_band B hr, ← closedSign_eq_finprod]
  convert h using 1
  rw [neg_mul, mul_neg]
  ac_rfl

/-- **The curves near an elliptic node** of the sign `k` are the motion of the curve and the curves
with a hole.  The latter have its weight times `-k ε` at times on the side `ε`. -/
theorem eventually_hasWeight_hole (hn : IsElliptic E t₀ u w) {p : u.carrier}
    (hp : p ∈ (𝓡∂ 2).interior u.carrier) (hpL : u.toFun p ∈ range i)
    (hk : HasHoleSign (J t₀) i o t₀ u w (BareCurves.closedSign p * k))
    (hB : ∀ B : Hole J i t₀ u,
      (∀ᶠ r in 𝓝[>] 0, (B.curve r).IsHolomorphic fun _ => J (B.time r)) → deriv B.time 0 ≠ 0) :
    ∀ᶠ q in around t₀ u, q.2.IsHolomorphic (fun _ => J q.1) →
      (∃ e : u.carrier ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ q.2.carrier, q.2.toFun ∘ e = w q.1) ∨
        eulerCharacteristic q.2.carrier = eulerCharacteristic u.carrier - 1 ∧
          ∀ ε : ℤˣ, 0 < (ε : ℝ) * (q.1 - t₀) → HasWeight (J q.1) i s q.2 (-(k * ε) * σ) := by
  obtain ⟨η, hη₀, hi'⟩ := hη.self_of_nhds
  obtain ⟨-, -, -, hs⟩ := (hasSign_iff_hasSignFor _ i u.toFun s _).1 hσ
  obtain ⟨-, B, -, hB₂, hB₃⟩ := exists_hole hi' hi hJ hη₀ hflat hu hs hw hn
  have hR : ∀ᶠ r in 𝓝[>] 0, r ∈ Ioo 0 (B.radius ^ 2) := Ioo_mem_nhdsGT (pow_pos B.radius_pos 2)
  have hB₄ := hR.mono fun r hr => (hB₂ r hr).1
  obtain ⟨ε₀, hε₀⟩ := exists_units_mul_pos (hB B hB₄)
  refine eventually_hasWeight_of_branch ((B.contDiffOn_time.contDiffAt
    (Metric.ball_mem_nhds 0 (pow_pos B.radius_pos 2))).differentiableAt (by simp)) B.time_zero hε₀
    ?_ hB₃
  filter_upwards [hR, Supplements.eventually_hasSign_hole hJ hη hΩ (hw.isHolomorphic hs) hu hσ hw
    hn hk B hB₄ hε₀] with r hr h
  refine ⟨(hB₂ r hr).2, ?_⟩
  rw [HasWeight]
  convert h using 1
  rw [closedSign_eq_finprod u, ← finprod_closedSign_hole B hr, ← closedSign_eq_finprod,
    disc_zero_eq hn B hp hpL]
  exact (by decide : ∀ a b c d e : ℤˣ, b * (-(d * e) * c) = -(a * b * c * (a * d) * e)) _ _ _ _ _

end SkeinsOnBranes.NodeSigns
