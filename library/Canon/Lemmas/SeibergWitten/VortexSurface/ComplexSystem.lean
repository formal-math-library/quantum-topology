/-
Complex linear systems of linearised equations of surfaces.
-/
import Canon.Lemmas.EmbeddedContact.Nearby.TermFredholm
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.PairedBorders
import Canon.Lemmas.SeibergWitten.VortexSurface.EndParts
import Canon.Lemmas.SeibergWitten.VortexSurface.FunctionVectors
import Canon.Lemmas.SeibergWitten.VortexSurface.GraphSystem
import Canon.Lemmas.SeibergWitten.VortexSurface.GraphsJet
import Canon.Lemmas.SeibergWitten.VortexSurface.TurnLinearSigns

/-!
# Complex linear systems of surfaces

Without the part that is not complex linear, the linearised equations of the surfaces of a current
are complex linear for the complex structures of the normal planes. They become uniquely solvable
with finitely many further unknowns and equations, which are given by pairs of functions that these
structures exchange. Coherent signs of such a system are one.

## Main definition

* `SeibergWitten.VortexSurface.graphsTurn G`: the complex structures of the normal planes.

## Main results

* `SeibergWitten.VortexSurface.isTurnLinear_graphsTerm`: the equations are complex linear.
* `SeibergWitten.VortexSurface.exists_complexBorder`: the unknowns and equations, and the sign.
-/

universe u

open Complex EmbeddedContact FarFloer.Taubes Filter Manifold3 MeasureTheory Set
open FurtherProofs.InstantonKnot SeibergWitten.VortexLine
open FurtherProofs.MonopoleKnot (DataPath)
open scoped ContDiff Manifold Quaternion RealInnerProductSpace Topology

noncomputable section

namespace SeibergWitten.VortexSurface

attribute [local instance] circleBorel borelSpace_circle

/-- Invertible operators are bounded from below. -/
theorem exists_mul_norm_le_of_isInvertible {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] {T : E →L[ℝ] F}
    (hT : T.IsInvertible) : ∃ κ > 0, ∀ x, κ * ‖x‖ ≤ ‖T x‖ := by
  obtain ⟨e, rfl⟩ := hT
  refine ⟨(‖(e.symm : F →L[ℝ] E)‖ + 1)⁻¹, by positivity, fun x => ?_⟩
  rw [inv_mul_le_iff₀ (by positivity)]
  have h1 := (e.symm : F →L[ℝ] E).le_opNorm (e x)
  rw [ContinuousLinearEquiv.coe_coe, e.symm_apply_apply] at h1
  exact h1.trans (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _))

section Linear

variable {Y : Type u} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ} {v : Y → Fin 3 → ℝ}
  {α : (y : Y) → TangentSpace (𝓡 3) y [⋀^Fin 1]→L[ℝ] ℝ}
  {J : (y : Y) → TangentSpace (𝓡 3) y →L[ℝ] TangentSpace (𝓡 3) y} {E : TangentBundle (𝓡 3) Y → Y}
  {n : ℕ} (G : Fin n → NormalGraph α J (leftMul he v) E)

/-- The complex structures of the normal planes of the surfaces. -/
def graphsTurn : (graphsCurve G).Domain → ℂ →L[ℝ] ℂ :=
  onSum (.refl _) fun k => graphTurn α J (leftMul he v) E (G k).curve (G k).frame (G k).field
    (G k).function

/-- The complex linear part of the linearised equations of surfaces. -/
theorem isTurnLinear_graphsTerm (hv : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ v)
    (hv1 : ∀ y, v y ⬝ᵥ v y = 1) (δ : ℝ)
    (h : ∀ k, ∀ p ∈ (G k).curve.punctures, Tendsto (graphTurn α J (leftMul he v) E (G k).curve
      (G k).frame (G k).field (G k).function) (𝓝[≠] p) (𝓝 (I • .id ℝ ℂ))) :
    IsTurnLinear (onSum (.refl _) fun k => (G k).field) (graphsTurn G) (graphsTerm G δ 1) := by
  have h0 (p : (graphsCurve G).Domain) : ∃ k, ∃ z : (G k).curve.Domain,
      toSum (.refl _) (fun k => (G k).curve) k z = p := ⟨p.1, p.2, rfl⟩
  refine ⟨contMDiffOn_sumCurve.2 fun k z hz =>
    (contMDiffAt_graphTurn (G k) hz hv).contMDiffWithinAt, ?_, ?_, ?_, ?_⟩
  · intro p hp w
    obtain ⟨k, z, rfl⟩ := h0 p
    exact graphTurn_graphTurn (G k) (toSum_mem_interior.1 hp) (hv1 _) w
  · intro p hp s hs
    obtain ⟨k, z, rfl⟩ := h0 p
    have h1 : graphsTurn G ⁻¹' s ∈ map (toSum (.refl _) (fun k => (G k).curve) k) (𝓝[≠] z) :=
      h k z (toSum_mem_punctures.1 hp) hs
    exact (nhdsNE_toSum (e := .refl (Fin n)) (u := fun k => (G k).curve) (k := k) z).le h1
  · intro p hp
    obtain ⟨k, z, rfl⟩ := h0 p
    obtain ⟨r, s, h1⟩ := sub_deformedTerm (G k) (toSum_mem_interior.1 hp) hv δ
    have h2 : graphsTerm G δ 1 (toSum (.refl _) (fun k => (G k).curve) k z) =
        deformedTerm α J (leftMul he v) E (G k).curve (G k).frame (G k).field (G k).function δ 1
          z := by
      rw [graphsTerm]
      exact onSum_toSum (C := fun k => (G k).curve) z fun k => deformedTerm α J (leftMul he v) E
        (G k).curve (G k).frame (G k).field (G k).function δ 1
    refine ⟨r, s, fun P => Eq.trans ?_ (h1 P)⟩
    exact congrArg (fun A : ℂ × ℂ × ℂ →L[ℝ] ℂ => P.1 + I * P.2 - A (0, P)) h2
  · intro f p hp hf L
    obtain ⟨k, z, rfl⟩ := h0 p
    have hz : z ∈ (G k).curve.interior := toSum_mem_interior.1 hp
    have h2 : L f = _ := surfaceOperator_graphs G f hz δ 1
    have h3 : L (fun z => graphsTurn G z (f z)) = _ := surfaceOperator_graphs G _ hz δ 1
    rw [h2]
    exact h3.trans
      (surfaceOperator_sub_deformedTerm (G k) hz hv hv1 (mdifferentiableAt_toSum.1 hf) δ)

/-- The complex structures of the unknowns and of the equations. -/
private theorem onSum_graphUnknown_turn (hv1 : ∀ y, v y ⬝ᵥ v y = 1) (H : ℝ → Y → ℍ[ℝ])
    {z : (graphsCurve G).Domain} (hz : z ∈ (graphsCurve G).interior) :
    let H' (t : ℝ) (y : Y) : ℍ[ℝ] := H t y * imQ ((-v) y)
    onSum (.refl _) (fun k => graphUnknown (G k) H') z =
      -I * graphsTurn G z (I * onSum (.refl _) (fun k => graphUnknown (G k) H) z) ∧
    ∀ w, ⟪onSum (.refl _) (fun k => graphEquation (G k) H') z, w⟫ =
      -⟪onSum (.refl _) (fun k => graphEquation (G k) H) z, graphsTurn G z w⟫ := by
  obtain ⟨k, z⟩ := z
  have h1 : (fun (t : ℝ) (y : Y) => H t y * imQ ((-v) y)) = fun t y => -(H t y * imQ (v y)) := by
    funext t y
    have h1 : imQ ((-v) y) = -imQ (v y) := map_neg imQCLM (v y)
    rw [h1, mul_neg]
  rw [h1]
  exact graphUnknown_turn (G k) (toSum_mem_interior.1 hz) (hv1 _) H

end Linear

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y] {P : DataPath Y}
  {o : Manifold.Orientation (𝓡 3) Y} {α α' : (y : Y) → TangentSpace (𝓡 3) y [⋀^Fin 1]→L[ℝ] ℝ}
  {J : (y : Y) → TangentSpace (𝓡 3) y →L[ℝ] TangentSpace (𝓡 3) y} {v : Y → Fin 3 → ℝ} {L L₁ : ℝ}
  {Γ : ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
    (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of Y)} {ι : Type*}
  {T : ι → LinearTube (P.frame 0)} {d : FarFloer.Taubes.OrientationData α J}
  (hP : IsFlatPath P o α α' v L₁ T) (hα : IsContactForm o α) (hn : IsNondegenerateReeb α)
  (hJ : IsCompatibleStructure α J) (R : RigidCurrents d Γ L α' (leftMul (P.isLocalFrameOn 0) v) T)

include hP hα hn hJ

variable {R} in
/-- The equations are complex linear. -/
private theorem isTurnLinear_of_hasTubeEnd {n : ℕ}
    {G : Fin n → NormalGraph α J (leftMul (P.isLocalFrameOn 0) v) R.addition}
    (hp : ∀ k, ∀ p ∈ (G k).curve.punctures, ∃ (i : ι) (m : ℕ) (θ a : ℝ) (u : ℝ → ℂ),
      HasTubeEnd (G k) (T i) (m * (T i).period) θ a u p) (δ : ℝ) :
    IsTurnLinear (onSum (.refl _) fun k => (G k).field) (graphsTurn G) (graphsTerm G δ 1) :=
  isTurnLinear_graphsTerm G hP.isReebFrame.contMDiff hP.isReebFrame.dotProduct_self δ
    fun k p hp' => by
      obtain ⟨i, m, θ, a, u, hu⟩ := hp k p hp'
      exact hu.tendsto_graphTurn hP hα hn hJ

omit hα hn hJ in
/-- Functions in pairs. -/
private theorem isTestField_double {m : ℕ} {Ω : Set (ℝ × Y)} {a : Fin m → ℝ → Y → ℍ[ℝ]}
    (ha : ∀ i, IsTestField Ω (a i)) (i : Fin (m * 2)) :
    IsTestField Ω fun t y => if i.modNat = 0 then a i.divNat t y else
      a i.divNat t y * imQ ((-v) y) := by
  split_ifs
  exacts [ha _, (ha _).bilin (ContinuousLinearMap.mul ℝ ℍ[ℝ])
    (imQCLM.contMDiff.comp (hP.isReebFrame.contMDiff.neg.comp contMDiff_snd))]

omit hα hn hJ in
variable {R} in
/-- Test fields give square integrable functions. -/
private theorem memLp_graphUnknown {n : ℕ}
    (G : Fin n → NormalGraph α J (leftMul (P.isLocalFrameOn 0) v) R.addition)
    {H : ℝ → Y → ℍ[ℝ]} (hH : IsTestField univ H) :
    MemLp (fun z : surface (graphsCurve G) =>
      onSum (.refl _) (fun k => graphUnknown (G k) H) z.1) 2
        (surfaceMetric (isSurfaceField_graphs G)).volume ∧
    MemLp (fun z : surface (graphsCurve G) =>
      onSum (.refl _) (fun k => graphEquation (G k) H) z.1) 2
        (surfaceMetric (isSurfaceField_graphs G)).volume := by
  obtain ⟨⟨Q, hQ, hQc, hQ0⟩, -, h4, h5, -⟩ := exists_memLp_graphUnknown hP.isReebFrame.contMDiff
    hP.isReebFrame.dotProduct_self G hH
  refine ⟨(memLp_congr_ae h5).1 (Lp.memLp _), ?_⟩
  have h6 := h4.comp_continuous continuous_subtype_val fun z : surface (graphsCurve G) => z.2
  refine h6.memLp_of_hasCompactSupport (.intro (K := Subtype.val ⁻¹' Q)
    (Subtype.isCompact_iff.2 ?_) fun z hz => (hQ0 z z.2 hz).2)
  rwa [image_preimage_eq_of_subset fun z hz => ⟨⟨z, hQ hz⟩, rfl⟩]

variable {R} in
/-- **Coherent signs** of the complex linear part of the linearised equations are one, if the
further unknowns and equations are complex. -/
theorem eq_one_of_isRegular_double {n : ℕ}
    {G : Fin n → NormalGraph α J (leftMul (P.isLocalFrameOn 0) v) R.addition}
    (hp : ∀ k, ∀ p ∈ (G k).curve.punctures, ∃ (i : ι) (m : ℕ) (θ a : ℝ) (u : ℝ → ℂ),
      HasTubeEnd (G k) (T i) (m * (T i).period) θ a u p) {δ : ℝ}
    {A : (graphsCurve G).Domain → ℝ → ℂ →L[ℝ] ℂ}
    (hA : ∀ p ∈ (graphsCurve G).punctures, ∀ t z, A p t (I * z) = I * A p t z)
    {c : FunctionBorder Y}
    (hc : (∀ i, IsTestField univ (c.unknown i)) ∧ ∀ i, IsTestField univ (c.equation i)) {κ : ℝ}
    (hκ : (graphsSystem G δ 1 A (c.double (-v))).IsRegular (isSurfaceField_graphs G) κ)
    {σ₀ : (ℝ → ℂ →L[ℝ] ℂ) → (ℝ → ℂ →L[ℝ] ℂ) → BorderFunction CylinderSobolev CylinderSquare}
    {d : (ℝ → ℂ →L[ℝ] ℂ) → ZMod 2} {O : Type} [LinearOrder O] {r : (graphsCurve G).Domain → O}
    {ν : SurfaceSystem (graphsCurve G) → ℤ}
    (hν : AreSurfaceSigns σ₀ d (isSurfaceField_graphs G) r ν) :
    ν (graphsSystem G δ 1 A (c.double (-v))) = 1 := by
  have hv1 := hP.isReebFrame.dotProduct_self
  refine hν.eq_one_of_isTurnLinear (isTurnLinear_of_hasTubeEnd hP hα hn hJ hp δ) hA
    (b := ⟨c.m, c.n, fun i => onSum (.refl _) fun k => graphUnknown (G k) (c.unknown i),
      fun i => onSum (.refl _) fun k => graphEquation (G k) (c.equation i)⟩) hκ
    (fun i => (memLp_graphUnknown hP G (isTestField_double hP hc.1 i)).1)
    (fun i => (memLp_graphUnknown hP G (isTestField_double hP hc.2 i)).2)
    (fun i z hz => ?_) (fun i z hz w => ?_)
  · change onSum (.refl _) (fun k => graphUnknown (G k) fun t y => if i.modNat = 0 then
      c.unknown i.divNat t y else c.unknown i.divNat t y * imQ ((-v) y)) z = _
    split_ifs with hi
    · rfl
    · exact (onSum_graphUnknown_turn G hv1 _ hz).1
  · change ⟪onSum (.refl _) (fun k => graphEquation (G k) fun t y => if i.modNat = 0 then
      c.equation i.divNat t y else c.equation i.divNat t y * imQ ((-v) y)) z, w⟫ = _
    split_ifs with hi
    · rfl
    · exact (onSum_graphUnknown_turn G hv1 _ hz).2 w

/-- **Complex unknowns and equations** make the complex linear part of the linearised equations of
the surfaces of a current uniquely solvable, and coherent signs of this system are one. -/
theorem exists_complexBorder {n : ℕ}
    {G : Fin n → NormalGraph α J (leftMul (P.isLocalFrameOn 0) v) R.addition}
    (hG : Pairwise fun i j => Disjoint ((G i).map '' (G i).curve.interior)
      ((G j).map '' (G j).curve.interior))
    (hp : ∀ k, ∀ p ∈ (G k).curve.punctures, ∃ (i : ι) (m : ℕ) (θ a : ℝ) (u : ℝ → ℂ),
      HasTubeEnd (G k) (T i) (m * (T i).period) θ a u p) {Ω : Set (ℝ × Y)} (hΩ : IsOpen Ω)
    (hGΩ : ∀ k, (G k).map '' (G k).curve.interior ⊆ Ω) {δ : ℝ}
    (hB : IsBoundedTerm (graphsCurve G) (graphsTerm G δ 1))
    (hB1 : ∀ z ∈ (graphsCurve G).interior, ∀ P, ‖graphsTerm G δ 1 z (0, P)‖ ≤ 1 / 4 * ‖P‖)
    {A : (graphsCurve G).Domain → ℝ → ℂ →L[ℝ] ℂ} (hA : ∀ p ∈ (graphsCurve G).punctures,
      Ends.IsSymmetricLoop (A p) ∧ IsNondegeneratePotential (A p) ∧ ∀ t z, A p t (I * z) =
        I * A p t z) (hBA : HasEndLoops (onSum (.refl _) fun k => (G k).side)
          (onSum (.refl _) fun k => (G k).turn) A (graphsTerm G δ 1)) :
    ∃ (c : FunctionBorder Y) (κ : ℝ),
      ((∀ i, IsTestField Ω (c.unknown i)) ∧ ∀ i, IsTestField Ω (c.equation i)) ∧
      (graphsSystem G δ 1 A (c.double (-v))).IsRegular (isSurfaceField_graphs G) κ ∧
      ∀ {σ₀ d} {O : Type} [LinearOrder O] {r : (graphsCurve G).Domain → O} {ν},
        AreSurfaceSigns σ₀ d (isSurfaceField_graphs G) r ν →
          ν (graphsSystem G δ 1 A (c.double (-v))) = 1 := by
  have hv := hP.isReebFrame.contMDiff
  have hv1 := hP.isReebFrame.dotProduct_self
  have h := isTurnLinear_of_hasTubeEnd hP hα hn hJ hp δ
  obtain ⟨K, K', hK, hK'⟩ := h.exists_turn (hY := isSurfaceField_graphs G) hB hB1
  have hF : (termOperator (isSurfaceField_graphs G) hB).IsFredholm :=
    isFredholm_termOperator _ hB (fun z hz P => (hB1 z hz P).trans (by linarith [norm_nonneg P]))
      fun p hp => ⟨(hA p hp).1, (hA p hp).2.1, hBA p hp⟩
  -- the unknowns and equations that are given by test fields
  have h0 {H : ℝ → Y → ℍ[ℝ]} (hH : IsTestField Ω H) :=
    exists_memLp_graphUnknown hv hv1 G (H := H) ⟨hH.1, hH.2.1, subset_univ _⟩
  have h1 {H : ℝ → Y → ℍ[ℝ]} (hH : IsTestField Ω H) :
      IsTestField Ω fun t y => H t y * imQ ((-v) y) :=
    hH.bilin (ContinuousLinearMap.mul ℝ ℍ[ℝ]) (imQCLM.contMDiff.comp (hv.neg.comp contMDiff_snd))
  have h2 {H : ℝ → Y → ℍ[ℝ]} (hH : IsTestField Ω H) :
      functionVector G (fun t y => H t y * imQ ((-v) y)) = K' (functionVector G H) := by
    refine Lp.ext ?_
    filter_upwards [(h0 (h1 hH)).2.2.2.1, (hK' (functionVector G H)).2, (h0 hH).2.2.2.1]
      with z k1 k2 k3
    rw [k1, k2, k3]
    exact (onSum_graphUnknown_turn G hv1 H z.2).1
  have h3 {H : ℝ → Y → ℍ[ℝ]} (hH : IsTestField Ω H) :
      functionForm G (fun t y => H t y * imQ ((-v) y)) = -(functionForm G H).comp K := by
    refine ContinuousLinearMap.ext fun x => ((h0 (h1 hH)).2.2.2.2 x).trans (Eq.trans ?_
      (congrArg Neg.neg ((h0 hH).2.2.2.2 (K x)).symm))
    rw [← integral_neg]
    refine integral_congr_ae ?_
    filter_upwards [(hK x).2.2] with z k1
    refine ((onSum_graphUnknown_turn G hv1 H z.2).2 _).trans ?_
    exact congrArg (fun w => -⟪_, w⟫) k1.symm
  obtain ⟨hd1, hd2⟩ := exists_norm_functionVector_sub_le hv hv1 G hG hΩ
    fun k z hz => hGΩ k ⟨z, hz, rfl⟩
  obtain ⟨m, n', u, w, hu, hw, hinv⟩ := exists_isInvertible_borderedBy_pairs hF (fun x => (hK x).1)
    (fun f => (hK' f).1) (fun x => (hK x).2.1)
    (U := {x | ∃ H, IsTestField Ω H ∧ functionVector G H = x})
    (Metric.dense_iff.2 fun x ε hε => by
      obtain ⟨H, hH, hx⟩ := hd1 x (ε / 2) (half_pos hε)
      exact ⟨_, mem_ball_iff_norm.2 (hx.trans_lt (half_lt_self hε)), H, hH, rfl⟩)
    (W := {w | ∃ H, IsTestField Ω H ∧ functionForm G H = w})
    fun x hx => hd2 x fun H hH => hx _ ⟨H, hH, rfl⟩
  choose a ha hau using hu
  choose b hb hbw using hw
  let c : FunctionBorder Y := ⟨m, n', a, b⟩
  have h4 : (graphsSystem G δ 1 A (c.double (-v))).operator (isSurfaceField_graphs G) hB =
      borderedBy (termOperator (isSurfaceField_graphs G) hB)
        (fun i : Fin (m * 2) => if i.modNat = 0 then u i.divNat else K' (u i.divNat))
        (fun i : Fin (n' * 2) => if i.modNat = 0 then w i.divNat else -(w i.divNat).comp K) 0 := by
    refine congrArg₂ (fun f g => borderedBy (termOperator (isSurfaceField_graphs G) hB) f g 0)
      (funext fun i => ?_) (funext fun i => ?_)
    · change functionVector G (fun t y => if i.modNat = 0 then a i.divNat t y else
        a i.divNat t y * imQ ((-v) y)) = _
      split_ifs with hi
      · exact hau _
      · exact (h2 (ha _)).trans (congrArg K' (hau _))
    · change functionForm G (fun t y => if i.modNat = 0 then b i.divNat t y else
        b i.divNat t y * imQ ((-v) y)) = _
      split_ifs with hi
      · exact hbw _
      · exact (h3 (hb _)).trans (congrArg (fun w => -w.comp K) (hbw _))
  have h5 : ∃ κ, (graphsSystem G δ 1 A (c.double (-v))).IsRegular (isSurfaceField_graphs G) κ := by
    obtain ⟨κ, hκ, hx⟩ := exists_mul_norm_le_of_isInvertible hinv
    exact ⟨κ, hB, fun z P hz => hB1 z hz P, fun p hp => (hA p hp).1, fun p hp => (hA p hp).2.1, hBA,
      ⟨m, mul_two m⟩, h4 ▸ hinv, hκ, fun x => h4 ▸ hx x⟩
  obtain ⟨κ, hκ⟩ := h5
  have h6 {H : ℝ → Y → ℍ[ℝ]} (hH : IsTestField Ω H) : IsTestField univ H :=
    ⟨hH.1, hH.2.1, subset_univ _⟩
  exact ⟨c, κ, ⟨ha, hb⟩, hκ, eq_one_of_isRegular_double hP hα hn hJ hp (fun p hp => (hA p hp).2.2)
    ⟨fun i => h6 (ha i), fun i => h6 (hb i)⟩ hκ⟩

end SeibergWitten.VortexSurface
