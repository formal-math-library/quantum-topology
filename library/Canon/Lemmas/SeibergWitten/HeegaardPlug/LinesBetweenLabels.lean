/-
The official lines of rigid surfaces, between all labels of their ends.
-/
import Canon.Lemmas.MonopoleFloer.Lines.LabelLimits
import Canon.Lemmas.SeibergWitten.HeegaardPlug.GaugeMeans
import Canon.Lemmas.SeibergWitten.HeegaardPlug.SegmentClusters
import Canon.Lemmas.SeibergWitten.HeegaardPlug.SurfaceLine
import Canon.Lemmas.SeibergWitten.VortexSurface.ReversedFlux

/-!
# Lines between labels

The solutions of the Seiberg-Witten equations near a rigid surface are official solutions, read
backwards. Gauge transformations lead them to all pairs of labels of the ends whose degrees differ
by the number of clocks. They do not change the energy.

## Main result

* `AlignedField.RigidSurface.AreLines.eventually_forall_exists_isRigidLine`
-/

open ContinuousLog Filter HeegaardFloer Manifold MeasureTheory Metric MonopoleFloer Set
open FurtherProofs.MonopoleKnot SeibergWitten.VortexSurface SymmetricProductSpace
open scoped ContDiff Manifold Matrix

noncomputable section

namespace SeibergWitten.HeegaardPlug

/-- The energy of a path read backwards, in each gauge. -/
private theorem integral_gaugeField_reverseField {D : SliceDatum}
    {e : Fin 3 → (y : D.Slice) → TangentSpace (𝓡 3) y}
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    (hDe : D.frame = fun k y => -e k y) {γ : D.Slice → ℂ} (hγ : γ ∈ gaugeGroup D.Slice)
    {z : ℝ → MonopoleFloer.Field D.Slice} (hz : IsSmoothFamily z) (a b : ℝ) :
    ∫ t in a..b, fieldNorm D.frame 0 (timeDeriv 1 (fun t =>
        gaugeField D.isLocalFrameOn D.field γ (reverseField z t)) t) ^ 2 =
      ∫ t in -b..-a, fieldNorm e 0 (timeDeriv 1 z t) ^ 2 := by
  have ho : AreOpposite e D.frame (fun y => -D.field y) D.field 0 0 :=
    ⟨hDe, funext fun y => (neg_neg _).symm, fun _ => Prod.ext (neg_neg 0).symm neg_zero.symm⟩
  have h0 : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞
      fun p : ℝ × D.Slice => (-p.1, p.2) :=
    (contDiff_neg.contMDiff.comp contMDiff_fst).prodMk contMDiff_snd
  have hs : IsSmoothFamily (reverseField z) := ⟨(hz.1.comp h0).neg, hz.2.comp h0⟩
  rw [integral_gaugeField_eq hγ hs, integral_timeDeriv_reverseField (he := he) ho]

variable {M : Type} {S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M] [ConnectedSpace M] [TopologicalSpace S]
  [ChartedSpace ℂ S] {g : ℕ} {o : Manifold.Orientation (𝓡 3) M} {ι : S → M}
  {a b : Fin g → Circle → S} {c : OpenPartialHomeomorph S ℂ} {thin : Set (S × ℝ)} {T L : ℝ}
  {F : PlugField o ι a b c thin T L} {ε₀ : ℝ} {J : Type*} {gen : J → SymmetricProductSpace S g}
  {Q : DataPath M} (hQ1 : ∀ p, Q.direction p ⬝ᵥ Q.direction p = 1)
include hQ1

variable {A : Set M} {w d : ℝ} {H : Handle w d} {P : Fin g ⊕ Fin g → ℂ → S}
  {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ} {ε δ μ B : ℝ} {N : AlignedField F A H P ν ε δ μ B}
  {K κ ℓ η δ₁ η₁ : ℝ} {C : ℕ → ℝ} {u : (y : M) → TangentSpace (𝓡 3) y}
  {q : ℂ → SymmetricProductSpace S g} {G₁ G₂ : ExactField o} {x y : J} {k m i : ℕ} {σ₀ : Option ℂ}
  [MeasurableSpace M] [BorelSpace M]

/-- **The lines of a rigid surface between labels**: for all labels of its ends whose degrees differ
by the number of clocks there is an official line, a gauge transform of the solutions near the
surface. -/
theorem AlignedField.RigidSurface.AreLines.eventually_forall_exists_isRigidLine [CompactSpace S]
    {R : N.RigidSurface K κ ℓ C η q u G₁ G₂ (gen x) k m i δ₁ η₁ σ₀}
    {x₁ x₂ : ℝ → MonopoleFloer.Field M} {z : ℝ → ℝ → MonopoleFloer.Field M}
    (h : R.AreLines (gen y) ε₀ x₁ x₂ z) (hD : IsPlugDiagram a b c T) (hF : F.IsThin)
    (hε : F.IsFine ε₀) {Z : Set S} (hZ : IsClosed Z) (hZ1 : Disjoint Z (c.symm '' closedBall 0 1))
    (hZ2 : ∀ p ∈ Manifold3.circleSet a ∩ Manifold3.circleSet b, Disjoint Z (chartDisc p ε₀))
    (hgen : ∀ j, gen j ∈ (torus fun j => range (a j)) ∩ torus fun j => range (b j))
    (hinj : Function.Injective gen) {a' : ℝ} (hk : F.action (gen x) + k ≤ a')
    (hm : F.action (gen y) + m ≤ a') (hkT : k < T) (hmT : m < T) {G₀ : ExactField o}
    (hQ : IsFieldPath Q G₀) (hG₀ : G₀.frame = N.frame) (hQu : direction N.isFrame u = Q.direction)
    {v v' : J → M → Fin 3 → ℝ} (hv : v x = G₁.field) (hv' : v' y = G₂.field)
    (href : ∀ᶠ r in atTop, ∀ z i, F.IsReference Q gen v' ε₀ r (gen y, m) z i →
      ∃ z', F.IsReference Q gen v ε₀ r (gen y, m) z' i ∧ F.phaseClass Q.direction Z z z' = 1)
    {D₁ : ℝ} (hD₁ : ∀ᶠ r in atTop, ∀ t₀ t₁, t₀ ≤ t₁ →
      ∫ t in t₀..t₁, fieldNorm N.frame 0 (timeDeriv 1 (z r) t) ^ 2 ≤ D₁ * r) :
    ∀ᶠ r in atTop, ∀ E, F.HasLabelDegrees Q gen v ε₀ r Z E →
      let lab := F.gradedSet Q.direction ε₀ r a' E gen
      let B := Q.opposite.datum r
      let Suits (l : Fin 2 → GradedLabel fun l : J × ℕ => F.action (gen l.1) + l.2) :=
        (l 0).label = (y, m) ∧ (l 1).label = (x, k) ∧ (l 0).degree = (l 1).degree + i ∧
          ∀ i, ∃ x ∈ lab (l i), IsSmoothField x
      (∃ l, Suits l) ∧ ∀ l, Suits l → ∃ (left right : MonopoleFloer.Field M)
        (path : ℝ → MonopoleFloer.Field M), (∃ γ ∈ gaugeGroup M, ∀ t, path t =
          gaugeField B.isLocalFrameOn B.field γ (reverseField (z r) t)) ∧
        B.IsRigidLine (fun t => R.perturbation r (-t)) (Real.log r ^ 2 + 23)
          (fun i t => R.weight i (-t)) R.test left right path ∧
        left ∈ lab (l 0) ∧ right ∈ lab (l 1) ∧
        (∀ᶠ t in atBot, path t ∈ lab (l 0)) ∧ (∀ᶠ t in atTop, path t ∈ lab (l 1)) ∧
        ∀ a b, a ≤ b → ∫ t in a..b, fieldNorm B.frame 0 (timeDeriv 1 path t) ^ 2 ≤ D₁ * r := by
  borelize M
  filter_upwards [h.eventually_exists_label hQ1 hk hm hQ hG₀ hQu,
    h.eventually_isMovingLine, href, hD₁, eventually_gt_atTop 0] with r h1 hz h2 h3 hr E hE lab B'
    Suits
  obtain ⟨left, right, l, hl0, hl1, hleft, hright, hdeg, hline⟩ :=
    h1 E (hv ▸ hE.isGraded hQ1 hF hε hZ1 hZ2 hgen x hkT a')
      (hv' ▸ hE.isGraded_of_isReference hQ1 hε hZ1 hZ2 hgen hmT h2 a')
  have hlab := (hE.isLabelling hD hF hε hQ1 hZ hZ1 hZ2 hinj hgen hr a').1
  have hls := hline.isNondegenerate_left.1.smooth
  have hrs := hline.isNondegenerate_right.1.smooth
  refine ⟨⟨l, hl0, hl1, hdeg, Fin.forall_fin_two.2 ⟨⟨left, hleft, hls⟩, right, hright, hrs⟩⟩,
    fun l' ⟨h4, h5, h6, h7⟩ => ?_⟩
  -- the gauge transformation
  obtain ⟨p, hp, hps⟩ := h7 1
  obtain ⟨n, hn⟩ := SliceDatum.exists_hasFlow
    (SliceDatum.zeroPart_mem_symmOps (D := Q.opposite.datum r) hrs)
  have hw : R.perturbation r (-(Real.log r ^ 2 + 23)) = r • v x := by
    rw [hv]
    exact congrArg (r • ·) (stoppedField_of_le (sq_nonneg _) (by linarith)).1
  have href' : F.IsReference Q gen v ε₀ r (gen (l 1).label.1, (l 1).label.2)
      (right.1, (√r)⁻¹ • right.2) (-n) := by
    rw [hl1]
    have h9 : ∃ h, ((Q.opposite.datum r).perturb (q := fun _ =>
        (R.perturbation r (-(Real.log r ^ 2 + 23)), 0)) h).IsNondegenerate right :=
      ⟨_, hline.isNondegenerate_right⟩
    exact ⟨hkT, x, rfl, right, by simpa only [hl1] using hright.2.1, hw ▸ h9,
      (neg_neg n).symm ▸ hn, rfl⟩
  obtain ⟨γ, hγ, h8⟩ := hE.exists_gaugeField_mem hQ1 hF hε hZ1 hZ2 hgen (h5.trans hl1.symm) href'
    hrs hps hright hp
  have hline' := hline.gaugeField hγ
  have hleft' : gaugeField B'.isLocalFrameOn B'.field γ left ∈ lab (l' 0) := by
    convert h8 _ left hleft hls using 2
    exact GradedLabel.ext (h4.trans hl0.symm) (by dsimp only; omega)
  have hright' : gaugeField B'.isLocalFrameOn B'.field γ right ∈ lab (l' 1) := by
    convert h8 _ right hright hrs using 2
    exact GradedLabel.ext (h5.trans hl1.symm) (by dsimp only; omega)
  refine ⟨_, _, _, ⟨γ, hγ, fun _ => rfl⟩, hline', hleft', hright',
    hlab.eventually_mem hline'.isMovingLine.smooth hline'.isNondegenerate_left.1.smooth
      hline'.isMovingLine.tendsto_atBot hleft',
    hlab.eventually_mem hline'.isMovingLine.smooth hline'.isNondegenerate_right.1.smooth
      hline'.tendsto_atTop hright', fun t₀ t₁ ht => ?_⟩
  have hBe : B'.frame = fun j (y : M) => -N.frame j y := by
    refine funext fun j => funext fun (y : M) => ?_
    show -Q.frame r j y = -N.frame j y
    rw [hQ.frame_eq, hG₀]
  exact (integral_gaugeField_reverseField (D := B') N.isFrame hBe hγ hz.2.smooth _ _).trans_le
    (h3 _ _ (neg_le_neg ht))

end SeibergWitten.HeegaardPlug
