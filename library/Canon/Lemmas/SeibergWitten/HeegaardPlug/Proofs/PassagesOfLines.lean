/-
Rigid solutions that pass a page outside a plug, as passage lines.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.ComponentZeros
import Canon.Lemmas.SeibergWitten.HeegaardPlug.PageClockPoints
import Canon.Lemmas.SeibergWitten.HeegaardPlug.PageRigid
import Canon.Lemmas.SeibergWitten.HeegaardPlug.PageUnique
import Canon.Lemmas.SeibergWitten.HeegaardPlug.Proofs.PageLabels
import Canon.Lemmas.SeibergWitten.VortexSurface.LimitEnds

/-!
# The lines of a generator and a page

The rigid solutions of a generator of a Heegaard diagram that pass a page outside the plug are
passage lines, if they are read backwards. They lead from the monopole of the generator with one
more point of the short orbit to the one without this point. A component of the spinor turns once
around the point of the page, and the solutions between labels whose component vanishes there have
the same ends. The means of the curvature tell when these solutions pass the page.

## Main results

* `SeibergWitten.HeegaardPlug.PlugField.PageDisc.image_planeMap_mem_nhds`: pages near a disc.
* `SeibergWitten.HeegaardPlug.exists_holds_exists_passageLine`: the lines are passage lines.
-/

open Complex EmbeddedContact EmbeddedContact.Ends Filter FloerAnalysis FloerAnalysis.GenericCurves
open HeegaardFloer Manifold MeasureTheory Metric MonopoleFloer FurtherProofs.MonopoleKnot Set
open SeibergWitten.LargeField SeibergWitten.MovingPath SeibergWitten.VortexSurface
open SymmetricProductSpace Topology
open scoped ContDiff ENNReal Manifold Matrix Quaternion Real

noncomputable section

namespace SeibergWitten.HeegaardPlug

section Disc

variable {M : Type} {S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [TopologicalSpace S] [ChartedSpace ℂ S] {g : ℕ}
  {o : Manifold.Orientation (𝓡 3) M} {ι : S → M} {a b : Fin g → Circle → S}
  {c : OpenPartialHomeomorph S ℂ} {thin : Set (S × ℝ)} {T L : ℝ} {F : PlugField o ι a b c thin T L}

/-- The points of a disc, as points of the pages. -/
private theorem PlugField.PageDisc.point_eq (X : F.PageDisc) {z : ℂ} (hz : ‖z‖ ≤ X.radius) :
    F.backHeight (X.place z.re) = X.time.re + z.re ∧
      X.point z = F.back (X.place z.re, 3 + z.im) := by
  have h1 := X.planeMap_eq hz
  rw [F.planeMap_eq, add_im, X.im_time] at h1
  exact ⟨(sub_eq_zero.1 (congrArg Prod.fst h1)).symm, (congrArg Prod.snd h1).symm⟩

/-- **The pages near the middle of a disc** fill a neighbourhood. -/
theorem PlugField.PageDisc.image_planeMap_mem_nhds (hT : 6 < T) (X : F.PageDisc) :
    F.planeMap X.time '' (univ ×ˢ ball 0 (1 / 4)) ∈ 𝓝 ((0 : ℝ), X.point 0) := by
  have hX : X.time.im ∈ Ioo (5 / 2) (T + 1 / 2) := by
    rw [X.im_time]
    constructor <;> linarith
  have h1 := F.isBox_planeMap.map_nhds F.isComplexChart_planeMap.isOpen (p := (X.place 0, 0))
    (show (X.place 0, (X.time + 0).im) ∈ _ by
      rw [add_zero]
      exact F.mem_back_source_of_mem hX hT _)
  have h2 : F.planeMap X.time (X.place 0, 0) = (0, X.point 0) := by
    simpa using X.planeMap_eq (z := 0) (by simpa using X.radius_pos.le)
  rw [← h2, ← h1]
  exact image_mem_map (prod_mem_nhds univ_mem (ball_mem_nhds _ (by norm_num)))

end Disc

/-- A small change of a vector does not change the sign of its product with a near one. -/
private theorem mul_add_mul_pos {c Δ : ℂ} {k δ : ℝ} (h : ‖Δ - k * c‖ ≤ δ) (hδ : δ < k * ‖c‖) :
    0 < c.re * Δ.re + c.im * Δ.im := by
  have h1 : 0 < ‖c‖ := (norm_nonneg c).lt_of_ne fun h0 => by
    rw [← h0, mul_zero] at hδ
    exact hδ.not_ge ((norm_nonneg _).trans h)
  have h2 : (c * (starRingEnd ℂ (Δ - k * c))).re = c.re * Δ.re + c.im * Δ.im - k * ‖c‖ ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, normSq_apply]
    simp
    ring
  have h3 := (abs_le.1 ((abs_re_le_norm _).trans_eq (norm_mul c (starRingEnd ℂ (Δ - k * c))))).1
  rw [h2, Complex.norm_conj] at h3
  nlinarith

/-- The first two clocks of a solution with its zero at the time `σ` tell on which side of the time
`t` it passes the point `t + c`. -/
private theorem clock_pos {c t σ Δ : ℂ} {e : ℝ} (h1 : ‖t + c - σ‖ < e)
    (h2 : ‖Δ - 4 * π * (σ - t)‖ < e) (he : 2 * e ≤ ‖c‖) : 0 < c.re * Δ.re + c.im * Δ.im := by
  refine mul_add_mul_pos (k := 4 * π) (δ := (4 * π + 1) * e) ?_ (by
    linarith [mul_le_mul_of_nonneg_left he Real.pi_pos.le, mul_pos
      (sub_pos.2 (show 1 < 4 * π by linarith [Real.pi_gt_three])) ((norm_nonneg _).trans_lt h1)])
  have h3 := norm_add_le (Δ - 4 * π * (σ - t)) (4 * π * -(t + c - σ))
  rw [norm_mul, norm_neg, show ‖(4 * π : ℂ)‖ = 4 * π by simp [abs_of_pos Real.pi_pos]] at h3
  refine Eq.trans_le (congrArg norm ?_) (h3.trans ((add_le_add h2.le
    (mul_le_mul_of_nonneg_left h1.le (by positivity))).trans_eq (by ring)))
  push_cast
  ring

private theorem reverseField_reverseField {Y : Type*} (z : ℝ → MonopoleFloer.Field Y) :
    reverseField (reverseField z) = z := funext fun t => by
  rw [reverseField, reverseField, neg_neg, oppositeField_oppositeField]

private theorem snd_reverseField_zero {Y : Type*} (z : ℝ → MonopoleFloer.Field Y) :
    (reverseField z 0).2 = (z 0).2 :=
  congrArg (fun t => (z t).2) neg_zero

section Official

variable {D : SliceDatum} {e : Fin 3 → (y : D.Slice) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u v : (y : D.Slice) → TangentSpace (𝓡 3) y} (ho : AreOpposite e D.frame u D.field 0 0)
  (huv : direction he u = direction he v)
include ho huv

/-- Means of the curvature, read backwards. -/
private theorem curvatureMean_reverse (b : ℝ → ℝ) (η : D.Slice → Fin 3 → ℝ)
    (z : ℝ → MonopoleFloer.Field D.Slice) :
    curvatureMean D.isLocalFrameOn D.field (fun t => b (-t)) η z =
      curvatureMean he v b η (reverseField z) := by
  have h1 := curvatureMean_reverseField (he := he) (he' := D.isLocalFrameOn) ho b η
    (z := reverseField z)
  rw [reverseField_reverseField] at h1
  rw [h1, curvatureMean, curvatureMean, MonopoleFloer.starCurvature_eq_of_direction_eq huv]

omit ho huv in
/-- Gauge transforms of one pair are gauge transforms of each other. -/
private theorem exists_gaugeField_eq {p q q' : MonopoleFloer.Field D.Slice}
    (h : ∃ γ ∈ gaugeGroup D.Slice, gaugeField D.isLocalFrameOn D.field γ p = q)
    (h' : ∃ γ ∈ gaugeGroup D.Slice, gaugeField D.isLocalFrameOn D.field γ p = q') :
    ∃ γ ∈ gaugeGroup D.Slice, gaugeField D.isLocalFrameOn D.field γ q = q' := by
  obtain ⟨γ, hγ, rfl⟩ := h
  obtain ⟨γ', hγ', rfl⟩ := h'
  refine ⟨_, mul_mem_gaugeGroup (inv_mem_gaugeGroup hγ) hγ', ?_⟩
  rw [← gaugeField_gaugeField D.field_ne_zero hγ' (inv_mem_gaugeGroup hγ),
    gaugeField_inv_gaugeField D.field_ne_zero hγ]

omit ho huv in
/-- Trajectories that have the labels of a rigid one have the same ends, up to gauge
transformations. -/
private theorem exists_isMovingLine {Λ : Type*} {A : Λ → ℝ}
    {lab : GradedLabel A → Set (MonopoleFloer.Field D.Slice)} {w : ℝ → D.Slice → Fin 3 → ℝ}
    {κ a η C S : ℝ} {b : ℝ → ℝ} (h : D.IsClusterLabelling lab w κ b a η C) {t : ℝ}
    (ht : t ∈ Icc 0 1) {ξ w₀ : D.Slice → Fin 3 → ℝ} (hw : w t = w₀)
    (hξ : exactPerturbation D.isLocalFrameOn ξ = fun _ => (w₀, 0)) {n : ℕ} {ρ : Fin n → ℝ → ℝ}
    {θ : Fin n → D.Slice → Fin 3 → ℝ} {x y : MonopoleFloer.Field D.Slice}
    {z v : ℝ → MonopoleFloer.Field D.Slice} (hz : D.IsRigidLine (fun _ => w₀) S ρ θ x y z)
    {l l' m m' : GradedLabel A} (hx : D.IsOnlyPair lab l ξ x) (hy : D.IsOnlyPair lab m ξ y)
    (hl : l'.label = l.label) (hm : m'.label = m.label)
    (hv : D.IsLabelledFlow lab (fun _ => (w₀, 0)) C l' m' v) :
    ∃ x' y', IsMovingLine D.isLocalFrameOn D.field (fun _ => w₀) x' y' v ∧
      (∃ γ ∈ gaugeGroup D.Slice, gaugeField D.isLocalFrameOn D.field γ x' = x) ∧
        ∃ γ ∈ gaugeGroup D.Slice, gaugeField D.isLocalFrameOn D.field γ y' = y := by
  subst hw
  have h1 {p : MonopoleFloer.Field D.Slice} (h : ∃ γ ∈ gaugeGroup D.Slice,
      (D.perturb (hz.isTame 0)).IsNondegenerate (gaugeField D.isLocalFrameOn D.field γ p)) :
      (D.perturb (hz.isTame 0)).IsNondegenerate p := by
    obtain ⟨γ, hγ, h⟩ := h
    have h2 := SliceDatum.IsNondegenerate.gaugeField (D := D.perturb (hz.isTame 0)) h
      (inv_mem_gaugeGroup hγ)
    have h3 := gaugeField_inv_gaugeField (he := D.isLocalFrameOn) D.field_ne_zero hγ p
    exact h3 ▸ h2
  obtain ⟨x', hx', y', hy', h2, h3, h4, -⟩ := hz.exists_isMovingLine_of_label (lab := lab)
    hv.isFlowOn h.isLabelling (fun g hg m p hp hps => by
      obtain ⟨i, hi⟩ := SliceDatum.exists_hasFlow (SliceDatum.zeroPart_mem_symmOps (D := D) hps)
      obtain ⟨j, hj⟩ := SliceDatum.exists_hasFlow (SliceDatum.zeroPart_mem_symmOps (D := D)
        (isSmoothField_gaugeField (contMDiff_direction D.isLocalFrameOn D.field D.contMDiff_field
          D.field_ne_zero) hg hps))
      exact ⟨⟨m.label, m.degree + j - i⟩, rfl, h.gaugeField_mem hg hp hps hi hj⟩)
    (fun _ _ => h.keepsLabels ht (fun _ => 1) 0) ⟨_, hv.integral_le⟩
    (fun k p hp => ⟨fun hk hps => by
      obtain ⟨γ, hγ, h2⟩ := hx.exists_eq (hξ ▸ hps) hp (hk.trans hl)
      exact h1 ⟨γ, hγ, by rw [h2]; exact hz.isNondegenerate_left⟩, fun hk hps => by
      obtain ⟨γ, hγ, h2⟩ := hy.exists_eq (hξ ▸ hps) hp (hk.trans hm)
      exact h1 ⟨γ, hγ, by rw [h2]; exact hz.isNondegenerate_right⟩⟩)
    hv.eventually_atBot hv.eventually_atTop
  exact ⟨x', y', h4, hx.exists_eq (hξ ▸ h2.1.toIsStationary) hx' hl,
    hy.exists_eq (hξ ▸ h3.1.toIsStationary) hy' hm⟩

end Official

/-- Near a point outside the plug one spinor has an `α`-part for all late fields. -/
private theorem IsThinning.exists_alphaPart_ne_zero {M S : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] [TopologicalSpace S]
    [ChartedSpace ℂ S] {g : ℕ} {o : Manifold.Orientation (𝓡 3) M} {ι : S → M}
    {a b : Fin g → Circle → S} {c : OpenPartialHomeomorph S ℂ} {thin : ℕ → Set (S × ℝ)} {T L : ℝ}
    {F : ∀ n, PlugField o ι a b c (thin n) T L} (hF : IsThinning F) {m : M → Fin 3 → ℝ}
    (hm : Continuous m) {p : M} (hp : p ∈ (F 0).back.target) :
    ∃ (ψ : ℍ[ℝ]) (N : ℕ), ∀ᶠ y in 𝓝 p, ∀ n ≥ N, alphaPart ((F n).field y) (m y) ψ ≠ 0 := by
  obtain ⟨N, hN⟩ := hF.exists_frame_eq p (.inl (.inr hp))
  obtain ⟨ψ, hψ⟩ := LargeField.exists_alphaPart_ne_zero ((F N).field p) (m p)
  refine ⟨ψ, N, ?_⟩
  filter_upwards [hN, ((continuous_alphaPart (F N).contMDiff.continuous hm
    continuous_const).continuousAt).eventually_ne hψ] with y hy h1 n hn
  rwa [ExactField.field_eq ((hF.form_eq n).trans (hF.form_eq N).symm) (hy n hn)]

section Diagram

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y] [ConnectedSpace Y]
  {o : Manifold.Orientation (𝓡 3) Y} {s : Manifold.VectorFieldClass (𝓡 3) Y}
  {E : HeegaardFloer.AnalyticDiagram o} {c : OpenPartialHomeomorph E.Surface ℂ} {T L : ℝ}
  (hE : IsGenericDiagram E) (hD : IsPlugDiagram E.upper E.lower c T)
  (hz : c.symm 0 = E.basepoint) {thin : ℕ → Set (E.Surface × ℝ)}
  {F : ∀ n, PlugField (-o) E.inclusion E.upper E.lower c (thin n) T L} (hF : IsThinning F)
  (ht : (F 0).HasTime) (hcl : ∀ n, (F n).HasClasses E.upperBody E.lowerBody)
  (hshort : ∀ t, (F 0).density ((F 0).short (t, 0)) = 1)
  (hpos : ∀ y, (F 0).field y ≠ 0 → 0 < (F 0).density y)
  (hwind : ∀ y ∈ (F 0).short.image (F 0).short.radius, ‖(F 0).winding y‖ < 1 / 2)
  (hv : ∀ᶠ n in atTop, (F n).IsVariant (F n).handles (F n).toExactField L 0) {w : ℝ} (hw : 0 < w)
  {A : ℕ → Set Y} {P : Fin (E.genus + 1 - 1) ⊕ Fin (E.genus + 1 - 1) → ℂ → E.Surface}
  {ν : Fin (E.genus + 1 - 1) ⊕ Fin (E.genus + 1 - 1) → ℂ × ℝ → ℂ} {ε δ : ℕ → ℝ} {δ₀ : ℝ}
  (hA : IsAligning F w A P ν ε δ δ₀) {a : ℝ} (haL : a < L) (hLT : L ≤ T)
  (hx : ∀ x : E.spinGenerators s, (F 0).action x.1.1 ≤ a)
  {x' : E.spinGenerators s → Fin (E.genus + 1 - 1) ⊕ Fin (E.genus + 1 - 1) → ℝ}
  (hx' : ∀ x j, P j (x' x j) ∈ SymmetricProductSpace.points x.1.1)
  {m : Y → Fin 3 → ℝ} (hm : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ m) (hm1 : ∀ y, m y ⬝ᵥ m y = 1)

omit [ConnectedSpace Y] in
include hE hD hz hshort in
/-- **Constant discs** are regular, and they are the only holomorphic discs from a generator to
itself which do not meet the basepoint. -/
private theorem regularDisc_const (x : E.spinGenerators s) :
    haveI : Fact ((1 : ℝ≥0∞) ≤ 3) := ⟨by norm_num⟩
    Nonempty (RegularDisc 3 E.upper E.lower (c.symm 0) x.1.1 x.1.1 (.const _ x.1.1) 0) ∧
      ∀ (u : C(closedBall (0 : ℂ) 1, E.SymProduct)) (hu : IsWhitneyDisk
        (torus fun j => range (E.upper j)) (torus fun j => range (E.lower j)) x.1.1 x.1.1 u),
        IsHolomorphicDisk 𝓘(ℝ, Fin (E.genus + 1 - 1) → ℂ) (complexStructurePath _) u →
          HasClassMultiplicity SymmetricProductSpace.mk (fun j => range (E.upper j))
            (fun j => range (E.lower j)) (c.symm 0) (Quot.mk _ ⟨u, hu⟩) 0 → ∀ w, u w = x.1.1 := by
  have hp : Fact ((1 : ℝ≥0∞) ≤ 3) := ⟨by norm_num⟩
  refine ⟨?_, fun u hu h h0 =>
    ((F 0).action_lt_of_isHolomorphicDisk hD hz hshort hu h (n := 0) h0).resolve_right (by simp)⟩
  obtain ⟨D⟩ := hE.nonempty_regularDisc_const (p := 3) (by norm_num) (by norm_num) x.1.2
  obtain ⟨D⟩ := D.nonempty_halfTurn
  rw [show Duality.halfTurn (.const (closedBall (0 : ℂ) 1) x.1.1) = .const _ x.1.1 from rfl,
    ← hz] at D
  exact ⟨D⟩

include hD hF ht hwind hv hw hA hx' hm hm1 in
/-- **Zeros of a component** of official solutions at points of the pages are places where the
spinor is small, for all fine fields and all large multiples of them. -/
theorem holds_norm_alphaPart_lt {K : Set Y} (hK : IsCompact K)
    (hKF : K ⊆ (F 0).back '' {q | q.2 ∈ Ioo (5 / 2) (T + 1 / 2)}) {ψ : ℍ[ℝ]} {n₁ : ℕ}
    (hψ : ∀ y ∈ K, ∀ n ≥ n₁, alphaPart ((F n).field y) (m y) ψ ≠ 0) (C : ℝ)
    (x : E.spinGenerators s) : HoldsForFineFields F w A P ν ε δ fun {n _ _ _ _} η N =>
      letI : MeasurableSpace Y := borel Y
      haveI : BorelSpace Y := ⟨rfl⟩
      ∀ G G₀ Q, N.IsStar η x' G G₀ Q → Q.direction = m → ∀ᶠ r in atTop, let B := Q.opposite.datum r
        ∀ z, IsFlowOn B.isLocalFrameOn B.field (fun _ _ => (r • (G x).field, 0)) univ z →
          (∀ s t, s ≤ t →
            ∫ t in s..t, fieldNorm B.frame 0 (MonopoleFloer.timeDeriv 1 z t) ^ 2 ≤ C * r) →
          ∀ y ∈ K, B.component ψ (z 0) y = 0 →
            ‖alphaPart ((F n).field y) (m y) ((√r)⁻¹ • (z 0).2 y)‖ ^ 2 < 3 / 4 := by
  borelize Y
  have : CompactSpace E.Surface := INV.compactSpace_surface E.isDiagram
  have hT := hD.lt
  refine (((hA.holds_sizes hF hD hwind one_pos).and (hA.holds_exists_isMotion hF hD ht hv hw
    (x := x.1.1) ⟨x.1.2.2, x.1.2.1⟩ (hx' x))).and (HoldsForFineFields.of_eventually (F := F)
      (w := w) (A := A) (P := P) (ν := ν) (ε := ε) (δ := δ) (Q := fun {n _ _ _ _} _ _ => n₁ ≤ n)
        ((eventually_ge_atTop n₁).mono fun n hn _ => hn))).mono
          fun {n d H μ B} η N _ h G G₀ Q hG hQm => ?_
  obtain ⟨⟨⟨-, -, -, -, -, -, hAt, -⟩, hmove⟩, hn⟩ := h
  obtain ⟨κ, hκ⟩ := hmove (G x) G₀ (hG.isStill x) hG.frame_eq hG.form_eq
  have hf (r : ℝ) : (Q.opposite.datum r).frame = fun k (y : Y) => -N.frame k y := by
    refine funext fun k => funext fun (y : Y) => ?_
    show -Q.frame r k y = -N.frame k y
    rw [hG.isFieldPath.frame_eq, hG.frame_eq]
  have h1 := (F n).eventually_norm_alphaPart_lt (hA.isClosed n)
    ((hA.handles_subset n).trans interior_subset) hm hm1
    (hf 0 ▸ (Q.opposite.datum 0).isLocalFrameOn) κ C hK (disjoint_left.2 (by
      rintro _ hy
      obtain ⟨q, hq, rfl⟩ := hKF hy
      have h1 := ((F 0).mem_back_source_of_mem (σ₀ := ⟨0, q.2⟩) hq hT q.1).1
      have h2 := (F n).mem_slab (s := q.2) (t := q.2) ⟨le_rfl, le_rfl⟩
        ((F n).winding_back q (hF.back_eq n ▸ h1))
      obtain ⟨t', ht', h2⟩ := mem_iUnion₂.1 h2
      obtain rfl := le_antisymm ht'.2 ht'.1
      exact hF.back_eq n ▸ (F n).notMem_of_mem_slice (by linarith) hAt hq h2))
    fun y hy => hψ y hy n hn
  filter_upwards [h1] with r h1
  have key {f : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
      (hf : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ f univ)
      {u : (y : Y) → TangentSpace (𝓡 3) y} (h2 : f = fun k y => -N.frame k y)
      (h3 : u = fun y => ∑ k, m y k • f k y) {z : ℝ → MonopoleFloer.Field Y}
      (h4 : IsFlowOn hf u (fun _ _ => (r • (G x).field, 0)) univ z)
      (h5 : ∀ s t, s ≤ t → ∫ t in s..t, fieldNorm f 0 (MonopoleFloer.timeDeriv 1 z t) ^ 2 ≤ C * r)
      {y : Y} (hy : y ∈ K) (h6 : spinorInner (direction hf u y) ((z 0).2 y) ψ = 0) :
      ‖alphaPart ((F n).field y) (m y) ((√r)⁻¹ • (z 0).2 y)‖ ^ 2 < 3 / 4 := by
    subst h3 h2
    rw [direction_sum_smul hf ((Finset.sum_congr rfl fun j _ => sq _).trans (hm1 y))] at h6
    exact h1 _ hκ z h4 h5 y hy h6
  exact fun z hz hE y hy h0 => key _ (hf r) (by rw [← hQm]; rfl) hz hE hy h0

include hE hD hz hF ht hcl hshort hpos hwind hv hw hA haL hLT hx hx' hm hm1

/-- **The lines of a generator and a page are passage lines** for all fine fields and all large
multiples of them, if they are read backwards. Solutions between labels with a zero at the same
point change their labels by one point of the short orbit. -/
theorem exists_holds_exists_passageLine (X : (F 0).PageDisc) :
    ∃ ψ : ℍ[ℝ], ∃ U ∈ 𝓝 ((0 : ℝ), X.point 0), ∀ {O : Set (ℝ × Y)} (Z : X.Clocks O), IsOpen O →
      (0, X.point 0) ∈ O → O ⊆ U → ∀ (x : E.spinGenerators s) {κ ℓ : ℝ}, 0 < κ → 0 < ℓ →
    ∀ (C₁ : ℕ → ℝ) (K₁ : ℝ → (ℝ → ℝ) → (ℝ → ℝ) → ℝ), ∃ ε₀ > 0, ∀ ε₁ < ε₀, (F 0).IsFine ε₁ →
    ∀ K : Set E.Surface, IsClosed K → Disjoint K (c.symm '' closedBall 0 1) →
    (∀ p ∈ Manifold3.circleSet E.upper ∩ Manifold3.circleSet E.lower, Disjoint K (chartDisc p ε₁)) →
    (∀ f : E.Surface → ℂ, Continuous f → (∀ p, f p ≠ 0) → ContinuousLog.HasLogOn f K →
      ContinuousLog.HasLogOn f univ) → ∀ C : ℝ, 4 * (a + 2) * π < C →
    HoldsForFineFields F w A P ν ε δ fun {n h H _ _} η N =>
      letI : MeasurableSpace Y := borel Y
      haveI : BorelSpace Y := ⟨rfl⟩
      ∀ G G₀ Q, N.IsStar η x' G G₀ Q → Q.direction = m → G₀.HasMildZeros →
        (Q.opposite.datum 0).IsOver o s (.refl (𝓡 3) Y ∞) →
      (∀ᶠ r in atTop, ∀ D, (F n).HasLabelDegrees Q (fun x : E.spinGenerators s => x.1.1)
        (fun x => (G x).field) ε₁ r K D →
        let lab := (F n).gradedSet m ε₁ r a D fun x : E.spinGenerators s => x.1.1
        let B := Q.opposite.datum r
        ∀ {l l' v}, B.IsLabelledFlow lab (fun _ => (r • (G x).field, 0)) (C * r) l l' v →
          l.degree ≤ l'.degree + 2 → B.component ψ (v 0) (X.point 0) = 0 →
            l.label = (l'.label.1, l'.label.2 + 1) ∧ l.degree = l'.degree + 2) ∧
      ∀ (v : (y : Y) → TangentSpace (𝓡 3) y) (k : ℕ) (δ₁ η₁ : ℝ)
        (R : N.RigidSurface (K₁ h H.stretch H.radius) κ ℓ C₁ η (fun _ => x.1.1) v (G x) (G x) x.1.1
          k (k + 1) 2 δ₁ η₁ (some X.time)), (k + 1 : ℕ) < T → δ₁ ≤ 1 / 10 → η₁ ≤ 1 / 4 →
        direction N.isFrame v = m →
        ContMDiff (𝓡 3) (𝓡 3).tangent ∞ (fun y => (⟨y, v y⟩ : TangentBundle (𝓡 3) Y)) →
        R.IsPage (x' x) Z → R.HasEnds x.1.1 → ∀ x₁ x₂ z, R.AreLines x.1.1 ε₁ x₁ x₂ z →
      ∀ᶠ r in atTop, ∀ D, (F n).HasLabelDegrees Q (fun x : E.spinGenerators s => x.1.1)
        (fun x => (G x).field) ε₁ r K D →
        let lab := (F n).gradedSet m ε₁ r a D fun x : E.spinGenerators s => x.1.1
        let B := Q.opposite.datum r
        ∀ w₁ b η₂, B.IsClusterLabelling lab w₁ (π * r)⁻¹ b a η₂ (C * r) → 2 * η₂ ≤ 1 →
          (∃ t ∈ Icc (0 : ℝ) 1, w₁ t = r • (G x).field) → ∀ ξ : Y → Fin 3 → ℝ,
          exactForm B.isLocalFrameOn ξ = r • (G x).field → (F n).action x.1.1 + (k + 1) ≤ a →
          ∃ S : B.PassageLine (A := fun x : E.spinGenerators s => (F n).action x.1.1) lab (C * r)
            (X.point 0) ψ ξ x k, S.path = reverseField (z r) ∧
              (∀ i : Fin 2, (S.weight i.castSucc).1 = fun t => R.weight i (-t)) ∧
                ∀ i : Fin 2, S.test i.castSucc = R.test i := by
  borelize Y
  have : CompactSpace E.Surface := INV.compactSpace_surface E.isDiagram
  have : ConnectedSpace E.Surface := connectedSpace_iff_univ.2
    ((dense_compl_iUnion_range hD.isCurveFamily_lower).closure_eq ▸ hD.isConnected_lower.closure)
  have : Finite E.Generator := AnalyticBridge.finite_generator E
  have hp : Fact ((1 : ℝ≥0∞) ≤ 3) := ⟨by norm_num⟩
  have hT := hD.lt
  have : Finite {k : ℕ // ((k + 1 : ℕ) : ℝ) < T} :=
    ((finite_lt_nat ⌈T⌉₊).subset fun k hk => Nat.lt_ceil.2
      ((Nat.cast_lt.2 k.lt_succ_self).trans hk)).to_subtype
  -- the spinors at two points
  have hback {w : ℂ} {t : ℝ} (ht : t ∈ Ioo (5 / 2) (T + 1 / 2)) : (w, t) ∈ (F 0).back.source :=
    ((F 0).mem_back_source_of_mem (σ₀ := ⟨0, t⟩) ht hT w).1
  have hX0 := (X.point_eq (z := 0) (by simpa using X.radius_pos.le)).2
  have h0 : X.point 0 ∈ (F 0).back.target := by
    rw [hX0]
    exact (F 0).back.map_source (hback ⟨by norm_num, by simp; linarith⟩)
  obtain ⟨ψ, n₁, hψ⟩ := hF.exists_alphaPart_ne_zero hm.continuous h0
  have h0' : (F 0).back (0, 4) ∈ (F 0).back.target :=
    (F 0).back.map_source (hback ⟨by norm_num, by linarith⟩)
  obtain ⟨ψ', n₂, hψ'⟩ := hF.exists_alphaPart_ne_zero hm.continuous h0'
  obtain ⟨c₀, hc₀, hwc⟩ : ∃ c₀ > 0, c₀ < ‖(F 0).winding (X.point 0)‖ := by
    refine exists_between (norm_pos_iff.2 fun h => ?_)
    rw [hX0, (F 0).winding_back _ (hback ⟨by norm_num, by simp; linarith⟩)] at h
    exact exp_ne_zero _ h
  have hwc' : {y | c₀ < ‖(F 0).winding y‖} ∈ 𝓝 (X.point 0) :=
    (isOpen_lt continuous_const (F 0).contMDiff_winding.continuous.norm).mem_nhds hwc
  refine ⟨ψ, (F 0).planeMap X.time '' (univ ×ˢ ball 0 (1 / 4)) ∩
    {q | |q.1| < 1 ∧ c₀ < ‖(F 0).winding q.2‖}, inter_mem (X.image_planeMap_mem_nhds hT)
      (((continuous_fst.abs.continuousAt (x := ((0 : ℝ), X.point 0))).eventually_lt_const
        (by simp)).and ((continuous_snd.continuousAt (x := ((0 : ℝ), X.point 0))).eventually hwc')),
    ?_⟩
  intro O Z hO hO0 hOU x κ ℓ hκ hℓ C₁ K₁
  have hO1 := hOU.trans inter_subset_left
  obtain ⟨ρ₀, hρ₀, hρX, hρ1, hρZ, hρψ⟩ : ∃ ρ₀ > 0, ρ₀ ≤ X.radius ∧ ρ₀ ≤ 1 / 8 ∧
      ρ₀ ≤ Z.size / 16 ∧ ∀ c, ‖c‖ ≤ ρ₀ → c₀ < ‖(F 0).winding (X.point c)‖ ∧
        ∀ n ≥ n₁, alphaPart ((F n).field (X.point c)) (m (X.point c)) ψ ≠ 0 := by
    obtain ⟨ρ, hρ, h⟩ := Metric.nhds_basis_closedBall.mem_iff.1
      (X.continuous_point.continuousAt.preimage_mem_nhds (inter_mem hwc' hψ))
    refine ⟨min (min ρ X.radius) (min (1 / 8) (Z.size / 16)), ?_, ?_, ?_, ?_, fun c hc => ?_⟩
    · exact lt_min (lt_min hρ X.radius_pos) (lt_min (by norm_num) (by linarith [Z.size_mem.1]))
    · exact (min_le_left _ _).trans (min_le_right _ _)
    · exact (min_le_right _ _).trans (min_le_left _ _)
    · exact (min_le_right _ _).trans (min_le_right _ _)
    · exact h (mem_closedBall_zero_iff.2 (hc.trans ((min_le_left _ _).trans (min_le_left _ _))))
  obtain ⟨hreg, hcst⟩ := regularDisc_const hE hD hz hshort x
  choose e₂ he₂ htime using fun k : {k : ℕ // ((k + 1 : ℕ) : ℝ) < T} => exists_forall_exists_time hD
    hF hw hA hm hm1 ht hpos hwind (hx' x) k.2 hreg.some hcst (κ := κ) (ℓ := ℓ) C₁ K₁ Z hO1
  choose e₆ he₆ huniq using fun k : {k : ℕ // ((k + 1 : ℕ) : ℝ) < T} =>
    exists_forall_exists_gaugeField_page hD hF hw hA hm hm1 ht hpos hwind (hx' x) k.2 hreg.some hcst
      hκ hℓ C₁ K₁ Z hO1
  obtain ⟨e₃, he₃, hlab⟩ := exists_holds_isPageLine (s := s) hE hD hz hF ht hcl hshort hwind hv hw
    hA hx' hLT (fun x => (hx x).trans_lt haL) haL hm hm1
  obtain ⟨e₅, he₅, hmono⟩ :=
    exists_holds_exists_monopole (s := s) hE hD hz hF hcl ht hv hwind hm hm1 hw hA
  obtain ⟨ε₀, ⟨hεc, hεl, hεm, hεi⟩, hε₀⟩ : ∃ ε₀ : ℝ, (ε₀ ≤ c₀ ∧ ε₀ ≤ e₃ ∧ ε₀ ≤ e₅ ∧
      ∀ k, ε₀ ≤ e₂ k ∧ ε₀ ≤ e₆ k) ∧ 0 < ε₀ := by
    have h {e : ℝ} (he : 0 < e) : ∀ᶠ x in 𝓝[>] (0 : ℝ), x ≤ e :=
      (eventually_le_nhds he).filter_mono nhdsWithin_le_nhds
    exact (((h hc₀).and ((h he₃).and ((h he₅).and (eventually_all.2 fun k =>
      (h (he₂ k)).and (h (he₆ k)))))).and self_mem_nhdsWithin).exists
  refine ⟨ε₀, hε₀, fun ε₁ hε₁ hfine K hK hK1 hK2 hK3 C hC => ?_⟩
  obtain ⟨R₀, hlab⟩ := hlab ε₁ (hε₁.trans_le hεl) hfine K hK hK1 hK2 hK3 C
  -- all properties of fine fields
  have H1 := (holds_norm_alphaPart_lt hD hF ht hwind hv hw hA hx' hm hm1
    ((isCompact_closedBall (0 : ℂ) ρ₀).image X.continuous_point) (by
      rintro _ ⟨c, hc, rfl⟩
      have hc := mem_closedBall_zero_iff.1 hc
      have h1 := abs_le.1 ((abs_im_le_norm c).trans (hc.trans hρ1))
      exact ⟨_, ⟨by linarith, by linarith⟩, (X.point_eq (hc.trans hρX)).2.symm⟩) (by
      rintro _ ⟨c, hc, rfl⟩
      exact (hρψ c (mem_closedBall_zero_iff.1 hc)).2) C x).and
    (holds_norm_alphaPart_lt hD hF ht hwind hv hw hA hx' hm hm1 (isCompact_singleton
      (x := (F 0).back (0, 4))) (singleton_subset_iff.2 ⟨_, ⟨by norm_num, by linarith⟩, rfl⟩)
      (by
        rintro _ rfl
        exact hψ'.self_of_nhds) C x)
  have H2 := (HoldsForFineFields.finite_forall fun k : {k : ℕ // ((k + 1 : ℕ) : ℝ) < T} =>
    hA.holds_exists_mem hF hD hwind (x := x.1.1) ⟨x.1.2.2, x.1.2.1⟩ k.2 hκ hℓ hm hm1 hfine C R₀ Z hO
      hO1).and ((HoldsForFineFields.finite_forall fun k =>
        htime k ε₁ (hε₁.trans_le (hεi k).1) hfine C R₀).and
      (HoldsForFineFields.finite_forall fun k =>
        huniq k ε₁ (hε₁.trans_le (hεi k).2) hfine C R₀))
  have H3 := hlab.and (hA.holds_exists_isRigidLine hF hD hw hwind
    (gen := fun x : E.spinGenerators s => x.1.1) (fun x => ⟨x.1.2.2, x.1.2.1⟩) hx' hfine hK1 hK2 hC
      x Z (hO.mem_nhds hO0) hκ hℓ C₁ K₁)
  have H4 := (HoldsForFineFields.finite_forall fun k : {k : ℕ // ((k + 1 : ℕ) : ℝ) < T} =>
    hA.holds_hasWinding hF hD hwind (x := x.1.1) ⟨x.1.2.2, x.1.2.1⟩ k.2 hκ hℓ hm hm1 hfine C R₀
      Z).and (HoldsForFineFields.of_eventually (F := F) (w := w) (A := A) (P := P) (ν := ν) (ε := ε)
      (δ := δ) (Q := fun {n _ _ _ _} _ _ => n₁ ≤ n)
      ((eventually_ge_atTop n₁).mono fun n hn _ => hn))
  refine ((H1.and H2).and ((H3.and (hmono ε₁ (hε₁.trans_le hεm) hfine x' hx')).and H4)).mono
    fun {n d H μ B} η N _ h G G₀ Q hG hQm hG₀ hs => ?_
  obtain ⟨⟨⟨hα, hα'⟩, hclock, htime, huniq⟩, ⟨⟨hlab, hrigid⟩, hmono⟩, hturn, hn₁⟩ := h
  -- the official frame
  let u₀ (y : Y) : TangentSpace (𝓡 3) y := ∑ k, m y k • N.frame k y
  have hu₀ : direction N.isFrame u₀ = m := funext fun y =>
    direction_sum_smul N.isFrame ((Finset.sum_congr rfl fun j _ => sq _).trans (hm1 y))
  have hf (r : ℝ) : (Q.opposite.datum r).frame = fun k (y : Y) => -N.frame k y := by
    refine funext fun k => funext fun (y : Y) => ?_
    show -Q.frame r k y = -N.frame k y
    rw [hG.isFieldPath.frame_eq, hG.frame_eq]
  have ho (r : ℝ) : AreOpposite (Y := Y) N.frame (Q.opposite.datum r).frame u₀
      (Q.opposite.datum r).field 0 0 := by
    refine ⟨hf r, funext fun (y : Y) => ?_, fun _ => Prod.ext (neg_neg 0).symm neg_zero.symm⟩
    show ∑ j, Q.direction y j • -Q.frame r j y = -∑ j, m y j • N.frame j y
    simp only [hG.isFieldPath.frame_eq, hG.frame_eq, hQm, smul_neg, Finset.sum_neg_distrib]
  -- the radius
  have hfr : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ (fun k (y : Y) => -N.frame k y)
      univ := hf 0 ▸ (Q.opposite.datum 0).isLocalFrameOn
  obtain ⟨Ph⟩ := nonempty_phaseAtlas hfr
  obtain ⟨j₀, hj₀⟩ := Ph.exists_weight_ne_zero (X.point 0)
  obtain ⟨ρ, hρ, hρρ, hweight⟩ : ∃ ρ > 0, ρ ≤ ρ₀ ∧ ∀ c, ‖c‖ ≤ ρ → Ph.weight j₀ (X.point c) ≠ 0 := by
    obtain ⟨ρ, hρ, h⟩ := Metric.nhds_basis_closedBall.mem_iff.1
      (((Ph.contMDiff_weight j₀).continuous.comp X.continuous_point).continuousAt.eventually_ne hj₀)
    exact ⟨min ρ ρ₀, lt_min hρ hρ₀, min_le_right _ _, fun c hc =>
      h (mem_closedBall_zero_iff.2 (hc.trans (min_le_left _ _)))⟩
  obtain ⟨e, he, heρ, heZ⟩ : ∃ e > 0, e ≤ ρ / 4 ∧ e ≤ 1 - Z.size :=
    ⟨_, lt_min (by positivity) (sub_pos.2 Z.size_mem.2), min_le_left _ _, min_le_right _ _⟩
  obtain ⟨B₁, hB₁⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc (-1 : ℝ) 1)
    X.contDiff_place.continuous.continuousOn
  -- large multiples
  have hcomp {ψ : ℍ[ℝ]} {r : ℝ} {q : MonopoleFloer.Field Y} {y : Y} :
      (Q.opposite.datum r).component ψ q y = spinorInner (m y) (q.2 y) ψ :=
    congrArg (fun n : Y → Fin 3 → ℝ => spinorInner (n y) (q.2 y) ψ)
      (((ho r).direction N.isFrame (Q.opposite.datum r).isLocalFrameOn).trans hu₀)
  have hslab {w : ℂ} {t : ℝ} (ht : t ∈ Icc (11 / 4 : ℝ) (13 / 4)) :
      (F 0).back (w, t) ∈ (F 0).slab (11 / 4) (13 / 4) :=
    (F 0).mem_slab ht ((F 0).winding_back _ (hback ⟨by linarith [ht.1], by linarith [ht.2]⟩))
  have hOs {q : ℝ × Y} (hq : q ∈ O) : q.2 ∈ (F 0).slab (11 / 4) (13 / 4) := by
    obtain ⟨⟨w, σ⟩, ⟨-, hσ⟩, h4⟩ := hO1 hq
    rw [(F 0).planeMap_eq, add_im, X.im_time] at h4
    have h5 := abs_le.1 ((abs_im_le_norm σ).trans (mem_ball_zero_iff.1 hσ).le)
    exact (congrArg Prod.snd h4) ▸ hslab ⟨by linarith, by linarith⟩
  have hlab := hlab G G₀ Q hG hQm hG₀ hs
  -- zeros near the middle of the disc
  have hzero : ∀ᶠ r in atTop, ∀ D, (F n).HasLabelDegrees Q (fun x : E.spinGenerators s => x.1.1)
      (fun x => (G x).field) ε₁ r K D →
      let lab := (F n).gradedSet m ε₁ r a D fun x : E.spinGenerators s => x.1.1
      let B := Q.opposite.datum r
      ∀ l l' v, B.IsLabelledFlow lab (fun _ => (r • (G x).field, 0)) (C * r) l l' v → ∀ c,
        ‖c‖ ≤ ρ₀ → B.component ψ (v 0) (X.point c) = 0 →
          ‖alphaPart ((F n).field (X.point c)) (m (X.point c)) ((√r)⁻¹ • (v 0).2 (X.point c))‖ ^ 2 <
            3 / 4 ∧ (l.degree ≤ l'.degree + 2 → l.label = (l'.label.1, l'.label.2 + 1) ∧
              l.degree = l'.degree + 2 ∧ ∀ u, direction N.isFrame u = m → (F n).IsPageLine
                N.isFrame u (G x).field ε₁ C R₀ r l'.label.1.1.1 l'.label.2 (reverseField v)) := by
    filter_upwards [hα G G₀ Q hG hQm, hlab] with r hα hlab D hdeg lab B l l' v hv c hc h0
    have h3 := hα v hv.isFlowOn hv.integral_le _ ⟨c, mem_closedBall_zero_iff.2 hc, rfl⟩ h0
    refine ⟨h3, fun hle => hlab D hdeg x l l' v hv hle 0 (by simp) (X.point c) ?_
      ((hε₁.trans_le hεc).trans (hρψ c hc).1).le h3⟩
    have h4 := abs_le.1 ((abs_im_le_norm c).trans (hc.trans hρ1))
    exact (X.point_eq (hc.trans hρX)).2 ▸ hslab ⟨by linarith, by linarith⟩
  refine ⟨hzero.mono fun r h D hdeg => ?_, ?_⟩
  · intro lab B l l' v hv hle h0
    obtain ⟨h1, h2, -⟩ := (h D hdeg l l' v hv 0 (by simpa using hρ₀.le) h0).2 hle
    exact ⟨h1, h2⟩
  intro v k δ₁ η₁ R hkT hδ₁ hη₁ hvm hvs hpage hends x₁ x₂ z hzl
  have hclock := hclock ⟨k, hkT⟩ hvs hvm hδ₁ hpage hends (hG.isStill x) hzl
  have htime := htime ⟨k, hkT⟩ v (G x) δ₁ η₁ R hpage hvm (hG.isStill x) x₁ x₂ z hzl e he B₁
  have huniq := huniq ⟨k, hkT⟩ v (G x) δ₁ η₁ R hδ₁ hη₁ hpage hends hvm hvs (hG.isStill x) x₁ x₂ z
    hzl _ hfr fun _ _ => rfl
  have hturn := hturn ⟨k, hkT⟩ hvs hvm hδ₁ hpage hends (hG.isStill x) hzl (ρ := ρ) ⟨hρ, by linarith⟩
    (hρρ.trans hρX) (ψ := ψ) fun c hc => (hρψ c (hc.trans hρρ)).2 n hn₁
  have hrigid := eventually_imp_distrib_left.2 fun hk => hrigid G G₀ Q hG v k δ₁ η₁ R hδ₁
    (hvm.trans hQm.symm) hvs hpage hends hkT hk x₁ x₂ z hzl
  simp only [hQm] at hrigid
  filter_upwards [hzero, hα' G G₀ Q hG hQm, hclock, htime, huniq, hturn, hrigid, hlab,
    hmono G G₀ Q hG hQm hs] with r hzero hα' hclock htime huniq hturn hrigid hlab hmono D hdeg
  intro lab B w₁ b η₂ hcl hη₂ hw₁ ξ hξ hk
  obtain ⟨⟨p, hpO, hp⟩, hrigid⟩ := hrigid hk
  obtain ⟨j, left, right, hleft, hright, hflow, hrig⟩ :=
    hrigid D hdeg w₁ b η₂ hcl (by linarith) hw₁
  obtain ⟨t₁, ht₁, hw₁⟩ := hw₁
  have hz₀ : (F n).IsPageLine N.isFrame v (G x).field ε₁ C R₀ r x.1.1 k (z r) := by
    refine (congrArg _ (reverseField_reverseField (z r))).mp ((hlab D hdeg x _ _ _ hflow le_rfl
      (-p.1) (by
        rw [abs_neg]
        exact (hOU hpO).2.1.le) p.2 (hOs hpO) ((hε₁.trans_le hεc).trans (hOU hpO).2.2).le ?_).2.2 _
        hvm)
    refine (congrArg (fun φ => ‖φ‖ ^ 2) ?_).trans_lt
      (show ‖(0 : ℍ[ℝ])‖ ^ 2 < 3 / 4 by norm_num)
    refine (congrArg (fun t => alphaPart _ _ ((√r)⁻¹ • (z r t).2 p.2)) (neg_neg p.1)).trans ?_
    rw [alphaPart] at hp ⊢
    rw [mul_smul_comm, smul_mul_assoc, ← smul_sub, smul_comm, hp, smul_zero]
  have hξ' : exactPerturbation B.isLocalFrameOn ξ = fun _ => (r • (G x).field, 0) := by
    rw [← hξ]
    rfl
  -- the monopoles
  have honly {k' : ℕ} (hk' : k' < T) {d : ℤ} {q : MonopoleFloer.Field Y} (hq : q ∈ lab ⟨(x, k'), d⟩)
      (hqs : IsStationary B.isLocalFrameOn B.field (fun _ => (r • (G x).field, 0)) q) :
      B.IsOnlyPair lab ⟨(x, k'), d⟩ ξ q := by
    refine ⟨hq, fun {q' l} hqs' hq' hl => ?_⟩
    obtain ⟨p, -, -, h1⟩ := hmono x k' hk'
    have h2 := hq'.2.1
    rw [show l.label = (x, k') from hl] at h2
    exact exists_gaugeField_eq (h1 q' h2 (hξ' ▸ hqs')) (h1 q hq.2.1 hqs)
  have hleft' := honly hkT hleft hrig.isNondegenerate_left.1.toIsStationary
  have hright' := honly ((Nat.cast_lt.2 k.lt_succ_self).trans hkT) hright
    hrig.isNondegenerate_right.1.toIsStationary
  -- the clocks
  let W (j : Fin 3) : Weight := ⟨fun t => (Z.weight j).1 (-t), (Z.weight j).2.1.comp contDiff_neg,
    (Z.weight j).2.2.comp_homeomorph (Homeomorph.neg ℝ)⟩
  let η' (j : Fin 3) : Y → Fin 3 → ℝ := gradientForm N.frame (Z.factor j) Z.primitive
  let τ (j : Fin 3) (z' : ℝ → MonopoleFloer.Field Y) : ℝ :=
    curvatureMean N.isFrame v (Z.weight j).1 (η' j) z'
  have hmean (z' : ℝ → MonopoleFloer.Field Y) (j : Fin 3) :
      B.curvatureMeans W η' z' j = τ j (reverseField z') :=
    curvatureMean_reverse (ho r) (hu₀.trans hvm.symm) _ _ _
  have hmean₀ (j : Fin 3) : B.curvatureMeans W η' (reverseField (z r)) j = τ j (z r) :=
    (hmean _ j).trans (congrArg _ (reverseField_reverseField _))
  have hlate {l l' : GradedLabel fun l : E.spinGenerators s × ℕ => (F n).action l.1.1.1 + l.2}
      {v' : ℝ → MonopoleFloer.Field Y}
      (hv' : B.IsLabelledFlow lab (fun _ => (r • (G x).field, 0)) (C * r) l l' v')
      (hle : l.degree ≤ l'.degree + 2)
      (h : B.curvatureMeans W η' (reverseField (z r)) 2 - 2 * π ≤ B.curvatureMeans W η' v' 2) :
      l.label = (l'.label.1, l'.label.2 + 1) ∧ l.degree = l'.degree + 2 ∧
        ∀ u, direction N.isFrame u = m → (F n).IsPageLine N.isFrame u (G x).field ε₁ C R₀ r
          l'.label.1.1.1 l'.label.2 (reverseField v') := by
    obtain ⟨h1, h2⟩ :=
      isFlowOn_reverseField_of_isLabelledFlow (ho r) (hu₀.trans hvm.symm) hv'
    obtain ⟨⟨t, y⟩, hq, h3⟩ := hclock (reverseField v') hz₀ h1 h2
      ((sub_le_sub_right (hmean₀ 2).ge _).trans (h.trans_eq (hmean v' 2)))
    exact hlab D hdeg x l l' v' hv' hle (-t) (by
      rw [abs_neg]
      exact (hOU hq).2.1.le) _ (hOs hq) ((hε₁.trans_le hεc).trans (hOU hq).2.2).le h3
  -- the lines that pass a page
  have hpage' {l' : GradedLabel fun l : E.spinGenerators s × ℕ => (F n).action l.1.1.1 + l.2}
      {v' : ℝ → MonopoleFloer.Field Y} (hl' : l'.label = (x, k))
      (h : ∀ u, direction N.isFrame u = m → (F n).IsPageLine N.isFrame u (G x).field ε₁ C R₀ r
        l'.label.1.1.1 l'.label.2 (reverseField v')) :
      (F n).IsPageLine N.isFrame v (G x).field ε₁ C R₀ r x.1.1 k (reverseField v') := by
    have h1 := h _ hvm
    rwa [hl'] at h1
  have hsame {f : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
      (hf : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ f univ)
      {u : (y : Y) → TangentSpace (𝓡 3) y} (h1 : f = fun k y => -N.frame k y)
      (h2 : u = fun y => ∑ k, m y k • f k y) {v' : ℝ → MonopoleFloer.Field Y}
      {x₁ y₁ x₂ y₂ : MonopoleFloer.Field Y}
      (h3 : (F n).IsPageLine N.isFrame v (G x).field ε₁ C R₀ r x.1.1 k (reverseField v'))
      (h4 : IsMovingLine hf u (fun _ => r • (G x).field) x₁ y₁ v')
      (h5 : IsMovingLine hf u (fun _ => r • (G x).field) x₂ y₂ (reverseField (z r)))
      (h6 : ∃ γ ∈ gaugeGroup Y, gaugeField hf u γ x₁ = x₂)
      (h7 : ∃ γ ∈ gaugeGroup Y, gaugeField hf u γ y₁ = y₂) :
      let τ (j : Fin 3) := curvatureMean hf u (W j).1 (η' j)
      τ 2 (reverseField (z r)) - 2 * π ≤ τ 2 v' → τ 0 v' = τ 0 (reverseField (z r)) →
        τ 1 v' = τ 1 (reverseField (z r)) →
          ∃ γ ∈ gaugeGroup Y, ∀ t, gaugeField hf u γ (v' t) = reverseField (z r) t := by
    subst h2 h1
    exact huniq ![v', reverseField (z r)] ![x₁, x₂] ![y₁, y₂] hz₀ h3
      (Fin.forall_fin_two.2 ⟨h4, h5⟩) h6 h7
      ⟨_, const_mem_gaugeGroup norm_one, fun t => (gaugeField_one _).symm⟩
  refine ⟨{
    degree := j
    left := left
    right := right
    path := reverseField (z r)
    isOnlyPair_left := hleft'
    isOnlyPair_right := hright'
    isLabelledFlow := hξ' ▸ hflow
    weight := W
    test := η'
    contMDiff_test := fun j => contMDiff_gradientForm (Z.contMDiff_factor j) Z.contMDiff_primitive
      N.isFrame
    isRigidLine := by
      rw [hpage.weight_eq, hpage.test_eq] at hrig
      rw [hξ]
      exact hrig
    level := B.curvatureMeans W η' (reverseField (z r)) 2 - 2 * π
    level_lt := sub_lt_self _ Real.two_pi_pos
    point := X.point
    continuous_point := X.continuous_point
    point_zero := rfl
    inner := ρ / 2
    outer := ρ
    inner_pos := half_pos hρ
    inner_lt := half_lt_self hρ
    exists_weight_ne_zero := by
      rw [hf r]
      exact ⟨Ph, j₀, hweight⟩
    hasWinding := by
      refine (congrArg (HasWinding · 1 1) (funext fun t => ?_)).mpr (hturn hz₀)
      exact hcomp.trans (congrArg (fun φ : Y → ℍ[ℝ] => spinorInner (m _) (φ _) ψ)
        (snd_reverseField_zero _))
    label_eq := fun {l l' v'} hv' hle h => by
      rw [hξ'] at hv'
      rcases h with ⟨c, hc, h⟩ | h
      · obtain ⟨h1, h2, -⟩ := (hzero D hdeg _ _ _ hv' c (hc.trans hρρ) h).2 hle
        exact ⟨h1, h2⟩
      · obtain ⟨h1, h2, -⟩ := hlate hv' hle h
        exact ⟨h1, h2⟩
    lt_of_eq_zero := fun {l l' v'} hv' hl hl' hd c hc h => by
      rw [hξ'] at hv'
      obtain ⟨h4, h1⟩ := hzero D hdeg _ _ _ hv' c (hc.trans hρρ) h
      obtain ⟨-, -, h1⟩ := h1 hd.le
      obtain ⟨σ, -, hσ1, hσ2, hσ3⟩ := htime _ hz₀ (hpage' hl' h1)
      obtain ⟨h2, h3⟩ := X.point_eq (hc.trans (hρρ.trans hρX))
      have h5 := abs_le.1 ((abs_im_le_norm c).trans (hc.trans (hρρ.trans hρ1)))
      have h6 := hσ3 (X.place c.re) (3 + c.im) (hB₁ _ (abs_le.1 ((abs_re_le_norm c).trans
        (hc.trans (hρρ.trans (hρ1.trans (by norm_num))))))) ⟨by linarith, by linarith⟩ (by
          rw [← h3]
          exact (congrArg (fun φ : Y → ℍ[ℝ] => ‖alphaPart _ _ ((√r)⁻¹ • φ _)‖ ^ 2)
            (snd_reverseField_zero v')).trans_lt h4)
      have h7 : (⟨(F 0).backHeight (X.place c.re), 3 + c.im⟩ : ℂ) = X.time + c :=
        Complex.ext (by simp [h2]) (by simp [X.im_time])
      rw [h7] at h6
      have h8 : ‖σ - X.time‖ ≤ ‖c‖ + e := by
        have h9 := norm_sub_le c (X.time + c - σ)
        rw [show c - (X.time + c - σ) = σ - X.time by ring] at h9
        linarith
      have h9 := hσ2 (by linarith [Z.size_mem.1])
      refine ⟨((sub_le_sub_right (hmean₀ 2).le _).trans_lt (hσ1 (by linarith))).trans_eq
        (hmean v' 2).symm, fun h10 => ?_⟩
      have h11 (j : Fin 3) := congrArg₂ (· - ·) (hmean v' j) (hmean₀ j)
      exact (clock_pos (t := X.time) (Δ := ⟨τ 0 (reverseField v') - τ 0 (z r),
        τ 1 (reverseField v') - τ 1 (z r)⟩) h6 h9 (by linarith)).trans_eq
          (congrArg₂ (fun a b => c.re * a + c.im * b) (h11 0) (h11 1)).symm
    other := (F 0).back (0, 4)
    unit := ψ'
    exists_eq := fun {l l' v'} hv' hl hl' hd h => by
      rw [hξ'] at hv'
      obtain ⟨-, -, h1⟩ := hlate hv' hd.le h
      obtain ⟨σ, hσ0, -, hσ2, hσ3⟩ := htime _ hz₀ (hpage' hl' h1)
      have h2 := hσ0 ((sub_le_sub_right (hmean₀ 2).ge _).trans (h.trans_eq (hmean v' 2)))
      refine ⟨fun h3 => ?_, fun h3 h4 => ?_⟩
      · have h6 := hσ3 0 4 (norm_zero.trans_le ((norm_nonneg _).trans (hB₁ 0 (by simp))))
          ⟨by norm_num, by norm_num⟩
          ((congrArg (fun φ : Y → ℍ[ℝ] => ‖alphaPart _ _ ((√r)⁻¹ • φ _)‖ ^ 2)
            (snd_reverseField_zero v')).trans_lt (hα' v' hv'.isFlowOn hv'.integral_le _ rfl h3))
        have h7 := (abs_im_le_norm _).trans h6.le
        have h8 := (abs_im_le_norm _).trans_lt h2
        rw [sub_im, X.im_time] at h8
        rw [sub_im] at h7
        linarith [abs_le.1 h7, abs_lt.1 h8]
      · obtain ⟨q, q', h5, h6, h7⟩ :=
          exists_isMovingLine hcl ht₁ hw₁ hξ' hrig hleft' hright' hl hl' hv'
        exact hsame B.isLocalFrameOn (hf r) (by rw [← hQm]; rfl) (hpage' hl' h1) h5
          hrig.isMovingLine h6 h7 h h3 h4 }, rfl,
    fun i => congrArg (fun (w : ℝ → ℝ) t => w (-t)) (congrFun hpage.weight_eq i).symm,
    fun i => (congrFun hpage.test_eq i).symm⟩

end Diagram

end SeibergWitten.HeegaardPlug
