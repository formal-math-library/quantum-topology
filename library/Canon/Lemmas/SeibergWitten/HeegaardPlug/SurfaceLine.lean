/-
The solutions near rigid surfaces, read backwards, and their degrees.
-/
import Canon.Lemmas.MonopoleFloer.Lines.GradedMonopoles
import Canon.Lemmas.SeibergWitten.HeegaardPlug.FallingDegrees
import Canon.Lemmas.SeibergWitten.HeegaardPlug.LabelDegreesExist
import Canon.Lemmas.SeibergWitten.HeegaardPlug.Labelling
import Canon.Lemmas.SeibergWitten.HeegaardPlug.OfficialLine
import Canon.Lemmas.SeibergWitten.HeegaardPlug.SolvableLines
import Canon.Lemmas.SeibergWitten.VortexSurface.RigidGauge
import Canon.Lemmas.SeibergWitten.VortexSurface.SameDirection

/-!
# Official lines near rigid surfaces

The solutions of the Seiberg-Witten equations near a rigid surface, read backwards in the opposite
frame, are solutions of the equations of monopole Floer theory. They lead from the generator at the
late end of the surface to the one at its early end. The degree falls by the number of clocks, and
they are isolated for given values of the clocks.

## Main results

* `SeibergWitten.HeegaardPlug.PlugField.HasLabelDegrees.isGraded`,
  `SeibergWitten.HeegaardPlug.PlugField.HasLabelDegrees.isGraded_of_isReference`: the degrees of
  monopoles.
* `SeibergWitten.HeegaardPlug.PlugField.HasLabelDegrees.exists_gaugeField_mem`: gauge
  transformations lead from each degree of a label to each other one.
* `SeibergWitten.HeegaardPlug.AlignedField.SolvableSurface.AreLines.eventually_isRigidLine`,
  `SeibergWitten.HeegaardPlug.AlignedField.RigidSurface.AreLines.eventually_isRigidLine`: the
  solutions near a rigid surface.
* `SeibergWitten.HeegaardPlug.AlignedField.RigidSurface.AreLines.eventually_exists_label`:
  their labels and degrees.
-/

open ContinuousLog Filter HeegaardFloer Manifold Metric MonopoleFloer Set SymmetricProductSpace
open FurtherProofs.MonopoleKnot SeibergWitten.VortexSurface
open scoped ContDiff Manifold Matrix

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {M : Type} {S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M] [ConnectedSpace M] [TopologicalSpace S]
  [ChartedSpace ℂ S] {g : ℕ} {o : Manifold.Orientation (𝓡 3) M} {ι : S → M}
  {a b : Fin g → Circle → S} {c : OpenPartialHomeomorph S ℂ} {thin : Set (S × ℝ)} {T L : ℝ}
  {F : PlugField o ι a b c thin T L} {ε₀ : ℝ} {J : Type*} {gen : J → SymmetricProductSpace S g}
  {Q : DataPath M} (hQ1 : ∀ p, Q.direction p ⬝ᵥ Q.direction p = 1)
include hQ1

section Degrees

variable {K : Set S} (hF : F.IsThin) (hε : F.IsFine ε₀)
  (hK1 : Disjoint K (c.symm '' closedBall 0 1))
  (hK2 : ∀ p ∈ Manifold3.circleSet a ∩ Manifold3.circleSet b, Disjoint K (chartDisc p ε₀))
  (hgen : ∀ j, gen j ∈ (torus fun j => range (a j)) ∩ torus fun j => range (b j))
  {v : J → M → Fin 3 → ℝ} {r : ℝ}
  {E : SymmetricProductSpace S g × ℕ → MonopoleFloer.Field M → ℤ}
  (hE : F.HasLabelDegrees Q gen v ε₀ r K E)
include hε hK1 hK2 hgen hE

/-- **Monopoles near the generators** have the degrees of their labels, if there are references with
the same degrees and phases. -/
theorem PlugField.HasLabelDegrees.isGraded_of_isReference {v' : J → M → Fin 3 → ℝ} {x : J} {k : ℕ}
    (hk : k < T) (h : ∀ z i, F.IsReference Q gen v' ε₀ r (gen x, k) z i →
      ∃ z', F.IsReference Q gen v ε₀ r (gen x, k) z' i ∧ F.phaseClass Q.direction K z z' = 1)
    (a' : ℝ) :
    (Q.opposite.datum r).IsGraded (F.gradedSet Q.direction ε₀ r a' E gen) (r • v' x) (x, k) := by
  rintro ⟨_, n⟩ rfl p ⟨-, hp, hEp⟩ hpN
  obtain ⟨i, hi⟩ := SliceDatum.exists_hasFlow
    (SliceDatum.zeroPart_mem_symmOps (D := Q.opposite.datum r) hpN.choose_spec.1.smooth)
  have hw : F.IsReference Q gen v' ε₀ r (gen x, k) (p.1, (√r)⁻¹ • p.2) (-i) :=
    ⟨hk, x, rfl, p, hp, hpN, (neg_neg i).symm ▸ hi, rfl⟩
  obtain ⟨z', hz', h1⟩ := h _ _ hw
  obtain ⟨_, e, he, -, -, h2⟩ := hE
  have h3 := (h2 _ _ _ (hw.isClear hQ1 hε hK1 hK2 hgen) (hz'.isClear hQ1 hε hK1 hK2 hgen)).1 _ hz'
  rw [h1, he, add_zero] at h3
  exact neg_injective (hEp.symm.trans h3) ▸ hi

include hF in
/-- The monopoles near the generators that are references have the degrees of their labels. -/
theorem PlugField.HasLabelDegrees.isGraded (x : J) {k : ℕ} (hk : k < T) (a' : ℝ) :
    (Q.opposite.datum r).IsGraded (F.gradedSet Q.direction ε₀ r a' E gen) (r • v x) (x, k) :=
  hE.isGraded_of_isReference hQ1 hε hK1 hK2 hgen hk (fun z i h => ⟨z, h,
    PlugField.phaseClass_self hF (fun h => disjoint_left.1 hK1 h ⟨0, by simp, rfl⟩) hQ1
      Q.contMDiff_direction.continuous (h.isClear hQ1 hε hK1 hK2 hgen)⟩) a'

include hF in
/-- **Gauge transformations lead from each degree of a label to each other one**, and they change
all degrees by the same number, if there is a monopole with this label. -/
theorem PlugField.HasLabelDegrees.exists_gaugeField_mem {a' : ℝ}
    {l l' : GradedLabel fun l : J × ℕ => F.action (gen l.1) + l.2} (hl : l'.label = l.label)
    {w : MonopoleFloer.Field M} {δ : ℤ}
    (hw : F.IsReference Q gen v ε₀ r (gen l.label.1, l.label.2) w δ)
    {p p' : MonopoleFloer.Field M} (hps : IsSmoothField p) (hps' : IsSmoothField p')
    (hp : p ∈ F.gradedSet Q.direction ε₀ r a' E gen l)
    (hp' : p' ∈ F.gradedSet Q.direction ε₀ r a' E gen l') :
    ∃ γ ∈ gaugeGroup M, ∀ m, ∀ x ∈ F.gradedSet Q.direction ε₀ r a' E gen m, IsSmoothField x →
      gaugeField (Q.opposite.datum r).isLocalFrameOn (Q.opposite.datum r).field γ x ∈
        F.gradedSet Q.direction ε₀ r a' E gen ⟨m.label, m.degree + l'.degree - l.degree⟩ := by
  obtain ⟨k, e, -, -, he, hE⟩ := hE
  have hwc := hw.isClear hQ1 hε hK1 hK2 hgen
  let f (γ : M → ℂ) (p : S) : ℂ := γ (F.page (p, 3 / 2))
  have hf {γ : M → ℂ} (hγ : γ ∈ gaugeGroup M) (p : S) : f γ p ≠ 0 :=
    norm_ne_zero_iff.1 ((hγ.2 _).trans_ne one_ne_zero)
  have key {q : MonopoleFloer.Field M} {m : GradedLabel fun l : J × ℕ => F.action (gen l.1) + l.2}
      (hm : m.label = l.label) (hqs : IsSmoothField q)
      (hq : q ∈ F.gradedSet Q.direction ε₀ r a' E gen m) :
      ∃ γ ∈ gaugeGroup M, -m.degree = δ + k γ := by
    obtain ⟨-, ⟨q', -, hL, hqq⟩, hqm⟩ := hq
    have hc : F.IsClear Q.direction K (q.1, (√r)⁻¹ • q.2) :=
      hL.isClear Q.contMDiff_direction hQ1 hε hK1 hK2 (hgen _)
        ⟨hqs.1, ((√r)⁻¹ • ContinuousLinearMap.id ℝ (Quaternion ℝ)).contMDiff.comp hqs.2⟩
        fun z => (hqq z).le.trans (by norm_num)
    obtain ⟨γ, hγ, h1⟩ := (he (F.phaseClass Q.direction K (q.1, (√r)⁻¹ • q.2) w)).1
    exact ⟨γ, hγ, hqm ▸ h1 ▸ (hE _ _ _ hc hwc).1 _ (hm ▸ hw)⟩
  obtain ⟨γ, hγ, h1⟩ := key rfl hps hp
  obtain ⟨γ', hγ', h2⟩ := key hl hps' hp'
  have hi := mul_mem_gaugeGroup (inv_mem_gaugeGroup hγ) hγ'
  have h3 : k (fun y => (γ y)⁻¹ * γ' y) = k γ' - k γ := by
    have h4 := (he (logClass K (f γ))).2 _ hi
    have h5 : e (logClass K (f γ) * 1) = k γ + e 1 := (he 1).2 _ hγ
    have h6 : e (logClass K (f γ') * 1) = k γ' + e 1 := (he 1).2 _ hγ'
    rw [mul_one] at h5 h6
    rw [← logClass_mul (fun p _ => hf hi p) fun p _ => hf hγ p] at h4
    have h7 : (fun p => f (fun y => (γ y)⁻¹ * γ' y) p * f γ p) = f γ' := funext fun p => by
      have h8 := hf hγ p
      simp only [f] at h8 ⊢
      field_simp
    rw [h7] at h4
    omega
  refine ⟨_, hi, fun m x hx hxs => ?_⟩
  have h4 := hF.gaugeField_mem_gradedSet hQ1 Q.contMDiff_direction hK1 hK2
    (fun q z w hz hw => (hE q z w hz hw).2) (Q.opposite.datum r).isLocalFrameOn hgen hε hi hxs hx
  rwa [h3, show m.degree - (k γ' - k γ) = m.degree + l'.degree - l.degree by omega] at h4

end Degrees

variable {A : Set M} {w d : ℝ} {H : Handle w d} {P : Fin g ⊕ Fin g → ℂ → S}
  {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ} {ε δ μ B : ℝ} {N : AlignedField F A H P ν ε δ μ B}
  {K κ ℓ η δ₁ η₁ : ℝ} {C : ℕ → ℝ} {u : (y : M) → TangentSpace (𝓡 3) y}
  {q : ℂ → SymmetricProductSpace S g} {G₁ G₂ : ExactField o} {k m i : ℕ} {σ₀ : Option ℂ}
  [MeasurableSpace M] [BorelSpace M]

section Solvable

variable {e : Fin 3 → (y : M) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}

omit [T2Space M] [CompactSpace M] [ConnectedSpace M] hQ1 in
/-- At early and late times the perturbation is a multiple of a limit of the moving field. -/
theorem AlignedField.SolvableSurface.perturbation_of_le
    (R : N.SolvableSurface he u G₁ G₂ k m i δ₁ η₁) {r t : ℝ} (ht : Real.log r ^ 2 + 1 ≤ t) :
    R.perturbation r (-t) = r • G₁.field ∧ R.perturbation r t = r • G₂.field := by
  obtain ⟨h1, h2⟩ := stoppedField_of_le (F := R.field) (G := G₁) (G' := G₂)
    (sq_nonneg (Real.log r)) ht
  exact ⟨congrArg (r • ·) h1, congrArg (r • ·) h2⟩

/-- **The solutions near a surface**, read backwards, are rigid official solutions, in any frame. -/
theorem AlignedField.SolvableSurface.AreLines.eventually_isRigidLine
    {x y : SymmetricProductSpace S g} {R : N.SolvableSurface he u G₁ G₂ k m i δ₁ η₁}
    {x₁ x₂ : ℝ → MonopoleFloer.Field M} {z : ℝ → ℝ → MonopoleFloer.Field M}
    (h : R.AreLines x y ε₀ x₁ x₂ z) (hQ : ∀ r, Q.frame r = e)
    (hQu : direction he u = Q.direction) :
    ∀ᶠ r in atTop, let B := Q.opposite.datum r
      ∃ γ ∈ gaugeGroup M, B.IsRigidLine (fun t => R.perturbation r (-t)) (Real.log r ^ 2 + 23)
        (fun i t => R.weight i (-t)) R.test
          (gaugeField B.isLocalFrameOn B.field γ (oppositeField (x₂ r))) (oppositeField (x₁ r))
            (reverseField (z r)) := by
  borelize M
  have hQ2 (y : M) : ∑ j, Q.direction y j ^ 2 = 1 :=
    (Finset.sum_congr rfl fun j _ => sq _).trans (hQ1 y)
  let u' (y : M) : TangentSpace (𝓡 3) y := ∑ j, Q.direction y j • e j y
  have hu : direction he u = direction he u' :=
    hQu.trans (funext fun y => (direction_sum_smul he (hQ2 y)).symm)
  filter_upwards [h.eventually_isMovingLine, h.eventually_isRigidWith, h.eventually_hasColumns]
    with r ⟨hxy, hz⟩ hW hC B
  have hBe : B.frame = fun j (y : M) => -e j y :=
    funext fun j => funext fun (y : M) => congrArg (fun f => -f j y) (hQ r)
  have ho : AreOpposite e B.frame u' B.field 0 0 := by
    refine ⟨hBe, funext fun (y : M) => ?_, fun _ => Prod.ext (neg_neg 0).symm neg_zero.symm⟩
    show ∑ j, Q.direction y j • -Q.frame r j y = -∑ j, Q.direction y j • e j y
    simp only [hQ, smul_neg, Finset.sum_neg_distrib]
  have ht (t : ℝ) : IsTame B.isLocalFrameOn B.field fun _ => (R.perturbation r (-t), 0) := by
    obtain ⟨P, -, h3, h4, h5, -⟩ := R.isMovingField.exists_dataPath_reverse
      Q.contMDiff_direction Q.direction_ne_zero r (sq_nonneg (Real.log r))
    have h6 {f : Fin 3 → (y : M) → TangentSpace (𝓡 3) y}
        (hf : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ f univ) (hf0 : f = B.frame)
        {q : MonopoleFloer.Field M → MonopoleFloer.Field M}
        (hq : IsTame hf (fun y => ∑ j, Q.direction y j • f j y) q) :
        IsTame B.isLocalFrameOn B.field q := by
      subst hf0
      exact hq
    have h7 := P.isTame t
    rw [h4, h5] at h7
    exact h6 _ ((h3 t).trans (by rw [R.frame_first, hBe])) h7
  have hS : Real.log r ^ 2 + 1 ≤ Real.log r ^ 2 + 23 := by linarith
  obtain ⟨γ, hγ, h5⟩ := exists_isRigidLine (D := B) ho (hxy.of_direction_eq hu)
    (hz.of_direction_eq hu) R.contDiff_weight R.hasCompactSupport_weight R.contMDiff_test
    (hW.of_direction_eq hu) (hC.of_direction_eq hu) ht (by linarith [sq_nonneg (Real.log r)])
    fun t ht => ⟨(R.perturbation_of_le (hS.trans ht)).1.trans (R.perturbation_of_le hS).1.symm,
      (R.perturbation_of_le (hS.trans ht)).2.trans (R.perturbation_of_le hS).2.symm⟩
  exact ⟨γ, hγ, ho.gaugeField he B.isLocalFrameOn γ (x₂ r) ▸ h5⟩

end Solvable

omit [T2Space M] [CompactSpace M] [ConnectedSpace M] hQ1 in
/-- At early and late times the perturbation is a multiple of a limit of the moving field. -/
theorem AlignedField.RigidSurface.perturbation_of_le {x : SymmetricProductSpace S g}
    (R : N.RigidSurface K κ ℓ C η q u G₁ G₂ x k m i δ₁ η₁ σ₀) {r t : ℝ}
    (ht : Real.log r ^ 2 + 1 ≤ t) :
    R.perturbation r (-t) = r • G₁.field ∧ R.perturbation r t = r • G₂.field :=
  R.toSolvable.perturbation_of_le ht

/-- The solutions near a rigid surface, read backwards, are rigid official solutions. -/
theorem AlignedField.RigidSurface.AreLines.eventually_isRigidLine_opposite
    {x y : SymmetricProductSpace S g} {R : N.RigidSurface K κ ℓ C η q u G₁ G₂ x k m i δ₁ η₁ σ₀}
    {x₁ x₂ : ℝ → MonopoleFloer.Field M} {z : ℝ → ℝ → MonopoleFloer.Field M}
    (h : R.AreLines y ε₀ x₁ x₂ z) (hQ : ∀ r, Q.frame r = N.frame)
    (hQu : direction N.isFrame u = Q.direction) :
    ∀ᶠ r in atTop, let B := Q.opposite.datum r
      ∃ γ ∈ gaugeGroup M, B.IsRigidLine (fun t => R.perturbation r (-t)) (Real.log r ^ 2 + 23)
        (fun i t => R.weight i (-t)) R.test
          (gaugeField B.isLocalFrameOn B.field γ (oppositeField (x₂ r))) (oppositeField (x₁ r))
            (reverseField (z r)) :=
  h.toSolvable.eventually_isRigidLine hQ1 hQ hQu

/-- **The solutions near a rigid surface**, read backwards, are rigid official solutions. They lead
from a monopole near the generator of the late end to one near that of the early end, and the flow
is the number of clocks. -/
theorem AlignedField.RigidSurface.AreLines.eventually_isRigidLine
    {x y : SymmetricProductSpace S g} {R : N.RigidSurface K κ ℓ C η q u G₁ G₂ x k m i δ₁ η₁ σ₀}
    {x₁ x₂ : ℝ → MonopoleFloer.Field M} {z : ℝ → ℝ → MonopoleFloer.Field M}
    (h : R.AreLines y ε₀ x₁ x₂ z) {G₀ : ExactField o} (hQ : IsFieldPath Q G₀)
    (hG₀ : G₀.frame = N.frame) (hQu : direction N.isFrame u = Q.direction) :
    ∀ᶠ r in atTop, let B := Q.opposite.datum r
      ∃ left ∈ F.labelSet Q.direction ε₀ r y m, ∃ right ∈ F.labelSet Q.direction ε₀ r x k,
        (∃ h, (B.perturb (q := fun _ => (r • G₂.field, 0)) h).IsNondegenerate left) ∧
          (∃ h, (B.perturb (q := fun _ => (r • G₁.field, 0)) h).IsNondegenerate right) ∧
            B.flow left right = i ∧ B.IsRigidLine (fun t => R.perturbation r (-t))
              (Real.log r ^ 2 + 23) (fun i t => R.weight i (-t)) R.test left right
                (reverseField (z r)) := by
  filter_upwards [h.eventually_isRigidLine_opposite hQ1 (fun r => (hQ.frame_eq r).trans hG₀) hQu,
    h.eventually_hasLabel] with r ⟨γ, hγ, h5⟩ ⟨hL₁, hL₂⟩ B
  rw [hQu] at hL₁ hL₂
  have h3 := h5.isNondegenerate_left
  have h4 := h5.isNondegenerate_right
  have hex {v : M → Fin 3 → ℝ} {t : ℝ} (hv : R.perturbation r (-t) = v) {x : MonopoleFloer.Field M}
      (hx : (B.perturb (h5.isTame t)).IsNondegenerate x) :
      ∃ h, (B.perturb (q := fun _ => (v, 0)) h).IsNondegenerate x := by
    subst hv
    exact ⟨_, hx⟩
  -- the labels
  have hs {x : MonopoleFloer.Field M} (hx : IsSmoothField x) :
      IsSmoothField (x.1, (√r)⁻¹ • x.2) :=
    ⟨hx.1, ((√r)⁻¹ • ContinuousLinearMap.id ℝ (Quaternion ℝ)).contMDiff.comp hx.2⟩
  have hx₁ : IsSmoothField (x₁ r) := ⟨neg_neg (x₁ r).1 ▸ h4.1.smooth.1.neg, h4.1.smooth.2⟩
  obtain ⟨hw₁, hw₂⟩ := R.perturbation_of_le (r := r) (t := Real.log r ^ 2 + 23) (by linarith)
  refine ⟨_, ⟨_, hs h3.1.smooth, hL₂.of_eq_spinorSMul hQ1 Q.contMDiff_direction hγ fun z => ?_,
    fun z => (congrArg norm (sub_self _)).trans_lt (by norm_num)⟩, _, ⟨_, hs hx₁, hL₁, fun z => by
      simp [oppositeField]⟩, hex (by simp only [neg_neg, hw₂]) h3, hex hw₁ h4, ?_, h5⟩
  · exact (congrArg ((√r)⁻¹ • ·) (gaugeField_opposite_snd hQ1 _ (oppositeField (x₂ r)) z)).trans
      (spinorSMul_smul _ _ _ _).symm
  · exact (SliceDatum.flow_eq_of_const (D := B) rfl (h5.isTame 0) h3.1.smooth
      h4.1.smooth).symm.trans h5.flow_eq

/-- **The solutions near a rigid surface**, read backwards, lead from the label of the late end to
that of the early end, and the degree falls by the number of clocks. -/
theorem AlignedField.RigidSurface.AreLines.eventually_exists_label {x y : J}
    {R : N.RigidSurface K κ ℓ C η q u G₁ G₂ (gen x) k m i δ₁ η₁ σ₀}
    {x₁ x₂ : ℝ → MonopoleFloer.Field M} {z : ℝ → ℝ → MonopoleFloer.Field M}
    (h : R.AreLines (gen y) ε₀ x₁ x₂ z) {a' : ℝ} (hk : F.action (gen x) + k ≤ a')
    (hm : F.action (gen y) + m ≤ a') {G₀ : ExactField o} (hQ : IsFieldPath Q G₀)
    (hG₀ : G₀.frame = N.frame) (hQu : direction N.isFrame u = Q.direction) :
    ∀ᶠ r in atTop, ∀ E : SymmetricProductSpace S g × ℕ → MonopoleFloer.Field M → ℤ,
      let lab := F.gradedSet Q.direction ε₀ r a' E gen
      let B := Q.opposite.datum r
      B.IsGraded lab (r • G₁.field) (x, k) → B.IsGraded lab (r • G₂.field) (y, m) →
      ∃ (left right : MonopoleFloer.Field M)
        (l : Fin 2 → GradedLabel fun l : J × ℕ => F.action (gen l.1) + l.2),
        (l 0).label = (y, m) ∧ (l 1).label = (x, k) ∧ left ∈ lab (l 0) ∧ right ∈ lab (l 1) ∧
        (l 0).degree = (l 1).degree + i ∧ B.IsRigidLine (fun t => R.perturbation r (-t))
          (Real.log r ^ 2 + 23) (fun i t => R.weight i (-t)) R.test left right
            (reverseField (z r)) := by
  filter_upwards [h.eventually_isRigidLine hQ1 hQ hG₀ hQu]
    with r ⟨left, hl, right, hr, h3, h4, h5, h6⟩ E lab B h₁ h₂
  let l : Fin 2 → GradedLabel fun l : J × ℕ => F.action (gen l.1) + l.2 :=
    ![⟨(y, m), -E (gen y, m) (left.1, (√r)⁻¹ • left.2)⟩,
      ⟨(x, k), -E (gen x, k) (right.1, (√r)⁻¹ • right.2)⟩]
  have hl' : left ∈ lab (l 0) := ⟨hm, hl, (neg_neg _).symm⟩
  have hr' : right ∈ lab (l 1) := ⟨hk, hr, (neg_neg _).symm⟩
  have h7 := ((h₂ (l 0) rfl left hl' h3).sub_eq_flow (h₁ (l 1) rfl right hr' h4)
    h3.choose_spec.1.smooth h4.choose_spec.1.smooth).trans h5
  exact ⟨left, right, l, rfl, rfl, hl', hr', by omega, h6⟩

end SeibergWitten.HeegaardPlug
