/-
Lines near a rigid surface, read backwards in the opposite frame, are unique.
-/
import Canon.Lemmas.MonopoleFloer.SameDirection
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Breaks.HalfLines
import Canon.Lemmas.SeibergWitten.HeegaardPlug.LineUnique
import Canon.Lemmas.SeibergWitten.HeegaardPlug.MildMass
import Canon.Lemmas.SeibergWitten.HeegaardPlug.SurfaceEnd
import Canon.Lemmas.SeibergWitten.VortexSurface.ReversedFlux
import Canon.Lemmas.SeibergWitten.VortexSurface.SmallNear

/-!
# Lines near a rigid surface that are read backwards

For large perturbations there are solutions near the surface of a holomorphic disc of a Heegaard
diagram, or near such a surface and a page outside the plug. We read them backwards, in the opposite
frame. All solutions with the same ends and clocks, whose zeros tend to this surface, are gauge
transforms of them.

## Main results

* `SeibergWitten.VortexSurface.isMovingLine_reverseField`: solutions read backwards.
* `SeibergWitten.VortexSurface.reverseField_eq_gaugeField`: their gauge transforms.
* `SeibergWitten.VortexSurface.curvatureMean_reverseField_eq`: their clocks.
* `AlignedField.RigidSurface.AreLines.eventually_exists_gaugeField_reverse`, in
  `SeibergWitten.HeegaardPlug`.
* `AlignedField.SolvableSurface.AreLines.eventually_forall_exists_gaugeField_reverse`, in
  `SeibergWitten.HeegaardPlug`: all solutions between two generators, if there are no clocks.
-/

open Filter HeegaardFloer Manifold MeasureTheory Metric MonopoleFloer Set SymmetricProductSpace
open FurtherProofs.MonopoleKnot SeibergWitten.VortexSurface Topology
open scoped ContDiff Manifold Matrix Quaternion

noncomputable section

section Lines

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e e' : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {he' : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e' univ}
  {u u' v : (y : Y) → TangentSpace (𝓡 3) y} {w : ℝ → Y → Fin 3 → ℝ}
  {x y x' y' : MonopoleFloer.Field Y} {z z' : ℝ → MonopoleFloer.Field Y}

/-- A solution read backwards. Its ends are taken in the gauge in which it tends to them. -/
theorem SeibergWitten.VortexSurface.isMovingLine_reverseField (h : AreOpposite e e' u u' 0 0)
    (hv : direction he' u' = direction he' v) (hz : IsMovingLine he u w x y z) :
    ∃ γ ∈ gaugeGroup Y, IsMovingLine he' v (fun t => w (-t))
      (gaugeField he' v γ (oppositeField y)) (oppositeField x) (reverseField z) := by
  obtain ⟨γ, hγ, h1⟩ := hz.exists_tendsto_atTop
  have h2 := isFlowOn_reverseField (he' := he') h ⟨hz.smooth, fun t _ => hz.flow t⟩
  rw [← gaugeField_eq_of_direction_eq hv]
  refine ⟨γ, hγ, h2.1, fun t => gradient_eq_of_direction_eq hv ▸ h2.2 t trivial, ?_, fun _ => 1,
    const_mem_gaugeGroup norm_one, ?_⟩
  · rw [h.gaugeField he he']
    exact tendsToField_reverseField h tendsto_neg_atBot_atTop h1
  · rw [gaugeField_one]
    exact tendsToField_reverseField h tendsto_neg_atTop_atBot hz.tendsto_atBot

/-- Gauge transforms of solutions read backwards. -/
theorem SeibergWitten.VortexSurface.reverseField_eq_gaugeField (h : AreOpposite e e' u u' 0 0)
    (hv : direction he' u' = direction he' v) {γ : Y → ℂ}
    (hz : ∀ t, z' t = gaugeField he u γ (reverseField z t)) :
    reverseField z' = fun t => gaugeField he' v γ (z t) := funext fun t => by
  rw [reverseField, hz, ← h.gaugeField he he', reverseField, neg_neg, oppositeField_oppositeField,
    gaugeField_eq_of_direction_eq hv]

/-- The clocks of solutions read backwards. -/
theorem SeibergWitten.VortexSurface.curvatureMean_reverseField_eq [MeasurableSpace Y] [BorelSpace Y]
    (h : AreOpposite e e' u u' 0 0) (hv : direction he' u' = direction he' v) (b : ℝ → ℝ)
    (η : Y → Fin 3 → ℝ) (z : ℝ → MonopoleFloer.Field Y) :
    curvatureMean he' v b η (reverseField z) = curvatureMean he u (fun t => b (-t)) η z := by
  have h1 := curvatureMean_reverseField (he := he) (he' := he') (z := z) h (fun t => b (-t)) η
  simp only [neg_neg, curvatureMean, starCurvature_eq_of_direction_eq hv] at h1 ⊢
  exact h1

namespace SeibergWitten.HeegaardPlug

/-- The frame of a field and the opposite frame, with the same components of a direction. -/
theorem ExactField.areOpposite {o : Manifold.Orientation (𝓡 3) Y} {G : ExactField o}
    (he : ∀ k y, e k y = -G.frame k y) (d : Y → Fin 3 → ℝ) :
    AreOpposite e G.frame (fun y => ∑ k, d y k • e k y) (fun y => G.vector (d y) y) 0 0 :=
  ⟨funext fun k => funext fun y => by rw [he, neg_neg], funext fun y => by
    simp [ExactField.vector, he], fun _ => Prod.ext (neg_neg 0).symm neg_zero.symm⟩

/-- Gauge transforms in the other direction. -/
private theorem exists_gaugeField_symm (hu0 : ∀ y, u y ≠ 0)
    (h : ∃ γ ∈ gaugeGroup Y, gaugeField he u γ x = y) :
    ∃ γ ∈ gaugeGroup Y, gaugeField he u γ y = x := by
  obtain ⟨γ, hγ, rfl⟩ := h
  exact ⟨_, inv_mem_gaugeGroup hγ, gaugeField_inv_gaugeField hu0 hγ x⟩

/-- Gauge transforms of gauge transforms. -/
private theorem exists_gaugeField_trans (hu0 : ∀ y, u y ≠ 0)
    (h : ∃ γ ∈ gaugeGroup Y, gaugeField he u γ x = y)
    (h' : ∃ γ ∈ gaugeGroup Y, gaugeField he u γ y = x') :
    ∃ γ ∈ gaugeGroup Y, gaugeField he u γ x = x' := by
  obtain ⟨γ, hγ, rfl⟩ := h
  obtain ⟨γ', hγ', rfl⟩ := h'
  exact ⟨_, mul_mem_gaugeGroup hγ hγ', (gaugeField_gaugeField hu0 hγ' hγ x).symm⟩

/-- The ends of gauge transforms of a solution are gauge transforms of its ends. -/
private theorem exists_gaugeField_ends_eq [CompactSpace Y]
    (hu : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u)) (hu0 : ∀ y, u y ≠ 0)
    (hx : IsSmoothField x) (hy : IsSmoothField y) (hz : IsMovingLine he u w x y z)
    (hz' : IsMovingLine he u w x' y' z') {γ : Y → ℂ} (hγ : γ ∈ gaugeGroup Y)
    (h : ∀ t, z' t = gaugeField he u γ (z t)) :
    (∃ γ ∈ gaugeGroup Y, gaugeField he u γ x = x') ∧
      ∃ γ ∈ gaugeGroup Y, gaugeField he u γ y = y' := by
  have hs := isSmoothField_slice hz.smooth
  obtain rfl : z' = fun t => gaugeField he u γ (z t) := funext h
  obtain ⟨γ₁, hγ₁, h1⟩ := hz.exists_tendsto_atTop
  obtain ⟨γ₂, hγ₂, h2⟩ := hz'.exists_tendsto_atTop
  refine ⟨⟨γ, hγ, (hz.tendsto_atBot.gaugeField hu hγ hs hx).eq hz'.tendsto_atBot⟩, ?_⟩
  exact exists_gaugeField_trans hu0 (exists_gaugeField_trans hu0 ⟨γ₁, hγ₁, rfl⟩ ⟨γ, hγ,
    (h1.gaugeField hu hγ hs (isSmoothField_gaugeField hu hγ₁ hy)).eq h2⟩)
      (exists_gaugeField_symm hu0 ⟨γ₂, hγ₂, rfl⟩)

/-- The ends of a solution that is read backwards, if they are known up to gauge transformations. -/
private theorem exists_gaugeField_oppositeField_eq [CompactSpace Y] (h : AreOpposite e e' u u' 0 0)
    (hd : direction he' u' = direction he' v)
    (hv : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he' v)) (hv0 : ∀ y, v y ≠ 0)
    {x₁ x₂ : MonopoleFloer.Field Y} (hx₁ : IsSmoothField x₁) (hx₂ : IsSmoothField x₂)
    (hz : IsMovingLine he' v w x₁ x₂ z) (hz' : IsMovingLine he u (fun t => w (-t)) x' y' z')
    (hzz' : ∃ γ ∈ gaugeGroup Y, ∀ t, z' t = gaugeField he u γ (reverseField z t))
    (hx : ∃ γ ∈ gaugeGroup Y, gaugeField he u γ x = x')
    (hy : ∃ γ ∈ gaugeGroup Y, gaugeField he u γ y = y') :
    (∃ γ ∈ gaugeGroup Y, gaugeField he' v γ x₁ = oppositeField y) ∧
      ∃ γ ∈ gaugeGroup Y, gaugeField he' v γ x₂ = oppositeField x := by
  obtain ⟨γ, hγ, hzγ⟩ := hzz'
  obtain ⟨γ₁, hγ₁, h1⟩ := isMovingLine_reverseField (he' := he') h hd hz'
  simp only [neg_neg] at h1
  obtain ⟨h2, h3⟩ := exists_gaugeField_ends_eq hv hv0 hx₁ hx₂ hz h1 hγ
    (congrFun (reverseField_eq_gaugeField (he := he) h hd hzγ))
  have h4 {x y : MonopoleFloer.Field Y} (hxy : ∃ γ ∈ gaugeGroup Y, gaugeField he u γ x = y) :
      ∃ γ ∈ gaugeGroup Y, gaugeField he' v γ (oppositeField y) = oppositeField x := by
    obtain ⟨γ, hγ, rfl⟩ := hxy
    refine exists_gaugeField_symm hv0 ⟨γ, hγ, ?_⟩
    rw [← gaugeField_eq_of_direction_eq hd, h.gaugeField he he']
  exact ⟨exists_gaugeField_trans hv0 (exists_gaugeField_trans hv0 h2
    (exists_gaugeField_symm hv0 ⟨_, hγ₁, rfl⟩)) (h4 hy), exists_gaugeField_trans hv0 h3 (h4 hx)⟩

end SeibergWitten.HeegaardPlug

end Lines

namespace SeibergWitten.HeegaardPlug

variable {M S : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M]
  [BorelSpace M] [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] {g : ℕ}
  {o : Manifold.Orientation (𝓡 3) M} {ι : S → M} {a b : Fin g → Circle → S}
  {c : OpenPartialHomeomorph S ℂ} {thin : Set (S × ℝ)} {T L w d : ℝ}
  {F : PlugField o ι a b c thin T L} {A : Set M} {H : Handle w d} {P : Fin g ⊕ Fin g → ℂ → S}
  {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ} {ε δ μ B : ℝ} {N : AlignedField F A H P ν ε δ μ B}
  {K κ ℓ η δ₁ η₁ : ℝ} {C : ℕ → ℝ} {v : (y : M) → TangentSpace (𝓡 3) y} {G₁ G₂ : ExactField o}
  {q : ℂ → SymmetricProductSpace S g} {x y : SymmetricProductSpace S g} {k m n : ℕ}
  {σ₀ : Option ℂ}

/-- **Lines near a rigid surface, read backwards**: all solutions with the same ends and clocks,
whose zeros tend to the surface, are gauge transforms of them. -/
theorem AlignedField.RigidSurface.AreLines.eventually_exists_gaugeField_reverse
    {R : N.RigidSurface K κ ℓ C η q v G₁ G₂ x k m n δ₁ η₁ σ₀} (hδ₁ : δ₁ ≤ 1 / 10) (hη₁ : η₁ ≤ 1 / 4)
    (hR : R.still.IsRigidSurface R.cutoff R.unit (fun _ : Unit => R.tube) (fun _ => k) (fun _ => k)
      (fun _ => m) (fun _ => F.short.rotation 0) R.ends (N.surfaceWith q R.curve σ₀) R.σ R.weight
        R.test) (hends : R.HasEnds y)
    (hv : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
      (fun y => (⟨y, v y⟩ : TangentBundle (𝓡 3) M))) (hv0 : ∀ y, v y ≠ 0)
    (hD : IsPlugDiagram a b c T) (hA : IsClosed A)
    (hF : ∀ q ∈ F.page.source, q.2 ∈ Ioo (1 + ε) (2 - ε) →
      F.page q ∉ A ∧ F.toExactField.IsProductAt F.height F.page q) (hκ : 0 < κ) (hℓ : 0 < ℓ)
    (hμ : 0 < μ) (hd : 0 ≤ d) (hε : ε ∈ Ioo 0 (1 / 2)) (hB : H.radius (d + 1) + 1 ≤ B)
    (hH : ∀ j, ∀ x ∈ (N.handle j).target, 1 / 2 < ‖F.winding x‖)
    (hs : ∀ y ∈ F.short.image F.short.radius, ‖F.winding y‖ < 1 / 2)
    (hq : ∃ R : ℝ, ∀ ζ : ℂ, ζ.re ∈ Icc ε (1 - ε) → ∀ p ∈ points (narrowDisc ε μ q ζ),
      p ∈ c.symm '' closedBall 0 1 → |ζ.im| ≤ R)
    (hxy : ∀ z ∈ ({x, y} : Set (SymmetricProductSpace S g)),
      z ∈ (torus fun j => range (a j)) ∩ torus fun j => range (b j)) {ε₀ : ℝ} (hε₀ : F.IsFine ε₀)
    {x₁ x₂ : ℝ → MonopoleFloer.Field M} {z : ℝ → ℝ → MonopoleFloer.Field M}
    (hz : R.AreLines y ε₀ x₁ x₂ z)
    -- the lines read backwards
    {f : Fin 3 → (y : M) → TangentSpace (𝓡 3) y}
    {hf : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ f univ}
    (hfN : ∀ k y, f k y = -N.frame k y) {e : M → Fin 3 → ℝ} (he : direction N.isFrame v = e)
    {v' : (y : M) → TangentSpace (𝓡 3) y} (hv' : v' = fun y => ∑ k, e y k • f k y) {r : ℕ → ℝ}
    (hr : Tendsto r atTop atTop) {z' : Fin 2 → ℕ → ℝ → MonopoleFloer.Field M}
    {left right : Fin 2 → ℕ → MonopoleFloer.Field M}
    (hz' : ∀ j i, IsMovingLine hf v' (fun t => R.perturbation (r i) (-t)) (left j i) (right j i)
      (z' j i))
    (hleft : ∀ i, ∃ γ ∈ gaugeGroup M, gaugeField hf v' γ (left 0 i) = left 1 i)
    (hright : ∀ i, ∃ γ ∈ gaugeGroup M, gaugeField hf v' γ (right 0 i) = right 1 i)
    (hzz' : ∀ i, ∃ γ ∈ gaugeGroup M, ∀ t, z' 1 i t = gaugeField hf v' γ (reverseField (z (r i)) t))
    (hmean : ∀ i j, curvatureMean hf v' (fun t => R.weight j (-t)) (R.test j) (z' 0 i) =
      curvatureMean hf v' (fun t => R.weight j (-t)) (R.test j) (z' 1 i)) {E : ℝ}
    (hE : ∀ σ : ℝ → M → ℍ[ℝ], HasBoundedDerivs N.frame σ → (∀ p ∈ R.zeros, σ p.1 p.2 = 0) →
      HasZeroLimit N.isFrame v E r (fun i => R.perturbation (r i)) σ fun i =>
        reverseField (z' 0 i)) :
    ∀ᶠ i in atTop, ∃ γ ∈ gaugeGroup M, ∀ t, gaugeField hf v' γ (z' 0 i t) = z' 1 i t := by
  have hn := contMDiff_direction N.isFrame v hv hv0
  have hn1 (y : M) := dotProduct_direction_self N.isFrame v (hv0 y)
  have he1 (y : M) : e y ⬝ᵥ e y = 1 := he ▸ hn1 y
  have hd' := ExactField.direction_eq (G := N.toExactField) he1
  have hdir := hd'.trans he.symm
  subst hv'
  have hopp := ExactField.areOpposite (G := N.toExactField) hfN e
  choose γ hγ hzγ using hzz'
  choose γ' hγ' hline using fun j i => isMovingLine_reverseField hopp hdir (hz' j i)
  simp only [neg_neg] at hline
  have hwz (i : ℕ) := reverseField_eq_gaugeField (he := hf) hopp hdir (hzγ i)
  have hclock (b : ℝ → ℝ) (η : M → Fin 3 → ℝ) (z : ℝ → MonopoleFloer.Field M) :=
    curvatureMean_reverseField_eq (he := hf) (he' := N.isFrame) hopp hdir b η z
  -- their ends
  have hsmooth : ∀ᶠ i in atTop, IsSmoothField (x₁ (r i)) ∧ IsSmoothField (x₂ (r i)) := by
    filter_upwards [hr.eventually hz.eventually_isMovingLine] with i hi
    obtain ⟨⟨-, S, w₀, w₁, -, -, h⟩, -⟩ := hi
    exact ⟨(h _ (.inl rfl)).2.1.smooth, (h _ (.inr rfl)).2.1.smooth⟩
  have hgauge : ∀ᶠ i in atTop,
      (∃ γ ∈ gaugeGroup M, gaugeField N.isFrame v γ (x₁ (r i)) =
        gaugeField N.isFrame v (γ' 0 i) (oppositeField (right 0 i))) ∧
      ∃ γ ∈ gaugeGroup M, gaugeField N.isFrame v γ (x₂ (r i)) = oppositeField (left 0 i) := by
    filter_upwards [hsmooth, hr.eventually hz.eventually_isMovingLine] with i hi hi'
    obtain ⟨h2, h3⟩ := exists_gaugeField_oppositeField_eq hopp hdir hn hv0 hi.1 hi.2 hi'.2 (hz' 1 i)
      ⟨_, hγ i, hzγ i⟩ (hleft i) (hright i)
    exact ⟨exists_gaugeField_trans hv0 h2 ⟨_, hγ' 0 i, rfl⟩, h3⟩
  have hlab {r : ℝ} {x y : MonopoleFloer.Field M} {p : SymmetricProductSpace S g} {m : ℕ}
      (hxy : ∃ γ ∈ gaugeGroup M, gaugeField N.isFrame v γ x = y)
      (hx : F.HasLabel (direction N.isFrame v) ε₀ p m (x.1, (√r)⁻¹ • x.2)) :
      F.HasLabel (direction N.isFrame v) ε₀ p m (y.1, (√r)⁻¹ • y.2) := by
    obtain ⟨γ, hγ, rfl⟩ := hxy
    exact PlugField.HasLabel.of_eq_spinorSMul hn1 hn hx hγ fun w => (spinorSMul_smul _ _ _ _).symm
  obtain ⟨D₁, hD₁⟩ := hz.exists_integral_le
  obtain ⟨G₁, -, -, ⟨E₁, μ₁, hG₁⟩, h1⟩ := hends 0
  obtain ⟨G₂, -, -, ⟨E₂, μ₂, hG₂⟩, h2⟩ := hends 1
  obtain ⟨_, τ, hτ, hτc, hτd⟩ := exists_embedding_euclidean_of_compact (I := 𝓡 3) (M := M)
  obtain ⟨σ, hσ, hσ0, hσ'⟩ := exists_isNearOver_of_norm_lt N.isFrame hτ.continuous R.zeros
  have hex := hz.eventually_exists_gaugeField hδ₁ hη₁ hR hv hv0 hD hA hF hκ hℓ hμ hd hε hB hH hs hq
    hxy hG₁ hG₂ h1 h2 hε₀ hr (.of_forall fun i => hline 0 i) ?_ (D := D₁) ?_
    ⟨hτ, hτc.injective, hτd⟩ hσ hσ0 hσ' (hE σ hσ hσ0) ?_
  · rw [hopp.direction hf N.isFrame] at hd'
    have hv' (y : M) : ∑ k, e y k • f k y ≠ 0 := fun h => by
      have h3 := he1 y
      rw [← congrFun hd' y] at h3
      simp [direction, h] at h3
    filter_upwards [hex] with i ⟨g, hg, hi⟩
    refine ⟨_, mul_mem_gaugeGroup hg (hγ i), fun t => ?_⟩
    rw [hzγ, reverseField, ← hi, reverseField, neg_neg, ← gaugeField_eq_of_direction_eq hdir,
      hopp.gaugeField hf N.isFrame, oppositeField_oppositeField,
      gaugeField_gaugeField hv' (hγ i) hg]
  · filter_upwards [hsmooth, hgauge, hr.eventually hz.eventually_hasLabel] with i hi h3 h4
    refine ⟨?_, hlab h3.1 h4.1, hlab h3.2 h4.2⟩
    obtain ⟨γ, hγ, h5⟩ := h3.1
    exact h5 ▸ isSmoothField_gaugeField hn hγ hi.1
  · filter_upwards [hsmooth, hgauge, hr.eventually hD₁] with i hi h3 h4
    obtain ⟨γ, hγ, h5⟩ := h3.1
    rw [← h5, LargeField.starCurvature_gaugeField hn hn1 hγ hi.1]
    exact h4 _ (.inl rfl)
  · filter_upwards [hr.eventually hz.eventually_isMovingLine] with i hi j
    rw [hclock, hmean, ← hclock, hwz, curvatureMean_gaugeField hv hv0 (hγ i) _ _ hi.2.smooth]

/-- **The only solution of a surface without clocks**, read backwards, in any frame: each solution
of bounded energy with the same ends is a gauge transform of it, if the zeros of sequences of such
solutions tend to the surface. -/
theorem AlignedField.SolvableSurface.AreLines.eventually_forall_exists_gaugeField_reverse
    {e : Fin 3 → (y : M) → TangentSpace (𝓡 3) y}
    {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
    {R : N.SolvableSurface he v G₁ G₂ k m 0 δ₁ η₁} (hT : R.HasTimes) (hδ₁ : δ₁ ≤ 1 / 10)
    (hη₁ : η₁ ≤ 1 / 4)
    (hR : R.still.IsRigidSurface R.cutoff R.unit (fun _ : Unit => R.tube) (fun _ => k) (fun _ => k)
      (fun _ => m) (fun _ => F.short.rotation 0) R.ends R.surface R.σ R.weight R.test)
    (hv : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
      (fun y => (⟨y, v y⟩ : TangentBundle (𝓡 3) M))) (hv0 : ∀ y, v y ≠ 0)
    (hD : IsPlugDiagram a b c T) (hB : H.core < B)
    (hH : ∀ j, ∀ x ∈ (N.handle j).target, 1 / 2 < ‖F.winding x‖)
    (hs : ∀ y ∈ F.short.image F.short.radius, ‖F.winding y‖ < 1 / 2)
    (hxy : ∀ z ∈ ({x, y} : Set (SymmetricProductSpace S g)),
      z ∈ (torus fun j => range (a j)) ∩ torus fun j => range (b j)) {G₁' G₂' : ExactField o}
    {E₁ E₂ μ₁ μ₂ : ℝ} (hG₁ : F.IsVariant A G₁' E₁ μ₁) (hG₂ : F.IsVariant A G₂' E₂ μ₂)
    (h₁ : ∃ s, F.IsLabelSection G₁' (direction he v) x k s ∧
      R.still.IsEndSection R.unit R.length R.σ (-1) G₁'.field s)
    (h₂ : ∃ s, F.IsLabelSection G₂' (direction he v) y m s ∧
      R.still.IsEndSection R.unit R.length R.σ 1 G₂'.field s) {ε₀ : ℝ} (hε₀ : F.IsFine ε₀)
    {x₁ x₂ : ℝ → MonopoleFloer.Field M} {z : ℝ → ℝ → MonopoleFloer.Field M}
    (hz : R.AreLines x y ε₀ x₁ x₂ z) {E : ℝ}
    (hlim : ∀ σ : ℝ → M → ℍ[ℝ], HasBoundedDerivs e σ → (∀ p ∈ R.zeros, σ p.1 p.2 = 0) →
      ∀ (r : ℕ → ℝ) (y₁ y₂ : ℕ → MonopoleFloer.Field M) (z' : ℕ → ℝ → MonopoleFloer.Field M),
      Tendsto r atTop atTop → (∀ i, IsMovingLine he v (R.perturbation (r i)) (y₁ i) (y₂ i) (z' i) ∧
        F.HasLabel (direction he v) ε₀ x k ((y₁ i).1, (√(r i))⁻¹ • (y₁ i).2) ∧
        F.HasLabel (direction he v) ε₀ y m ((y₂ i).1, (√(r i))⁻¹ • (y₂ i).2) ∧
        ∀ a b, a ≤ b → ∫ t in a..b, fieldNorm e 0 (timeDeriv 1 (z' i) t) ^ 2 ≤ E * r i) →
        ∃ (φ : ℕ → ℕ) (E : ℝ), StrictMono φ ∧
          HasZeroLimit he v E (r ∘ φ) (fun i => R.perturbation (r (φ i))) σ (z' ∘ φ))
    -- the solutions read backwards
    {f : Fin 3 → (y : M) → TangentSpace (𝓡 3) y}
    {hf : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ f univ} (hfe : ∀ k y, f k y = -e k y)
    {n : M → Fin 3 → ℝ} (hn : direction he v = n) {v' : (y : M) → TangentSpace (𝓡 3) y}
    (hv' : v' = fun y => ∑ k, n y k • f k y) :
    ∀ᶠ r in atTop, ∀ z' left right left' right',
      IsMovingLine hf v' (fun t => R.perturbation r (-t)) left right (reverseField (z r)) →
      IsMovingLine hf v' (fun t => R.perturbation r (-t)) left' right' z' →
      (∃ γ ∈ gaugeGroup M, gaugeField hf v' γ left' = left) →
      (∃ γ ∈ gaugeGroup M, gaugeField hf v' γ right' = right) →
      (∀ a b, a ≤ b → ∫ t in a..b, fieldNorm f 0 (timeDeriv 1 z' t) ^ 2 ≤ E * r) →
        ∃ γ ∈ gaugeGroup M, ∀ t, gaugeField hf v' γ (z' t) = reverseField (z r) t := by
  have hG := R.frame_first
  subst hG hv' hn
  have hn := contMDiff_direction he v hv hv0
  have hn1 (y : M) := dotProduct_direction_self he v (hv0 y)
  have hdir := ExactField.direction_eq (G := G₁) hn1
  have hopp := ExactField.areOpposite hfe (direction he v)
  obtain ⟨D₁, hD₁⟩ := hz.exists_integral_le
  have h1 := hz.eventually_forall_exists_gaugeField hT hδ₁ hη₁ hR hv hv0 hD hB hH hs hxy hG₁ hG₂ h₁
    h₂ hε₀ (D := D₁) (V := fun r y₁ y₂ z' => IsMovingLine he v (R.perturbation r) y₁ y₂ z' ∧
      (IsSmoothField y₁ ∧ F.HasLabel (direction he v) ε₀ x k (y₁.1, (√r)⁻¹ • y₁.2) ∧
      F.HasLabel (direction he v) ε₀ y m (y₂.1, (√r)⁻¹ • y₂.2) ∧
      ∫ q, ‖starCurvature he v y₁.1 q‖ ∂frameVolume G₁.frame ≤ D₁) ∧
      ∀ a b, a ≤ b → ∫ t in a..b, fieldNorm G₁.frame 0 (timeDeriv 1 z' t) ^ 2 ≤ E * r)
    (fun r y₁ y₂ z' h => ⟨h.1, h.2.1⟩) fun σ hσ hσ0 r y₁ y₂ z' hr h => hlim σ hσ hσ0 r y₁ y₂ z' hr
      fun i => ⟨(h i).1, (h i).2.1.2.1, (h i).2.1.2.2.1, (h i).2.2⟩
  filter_upwards [h1, hz.eventually_hasLabel, hD₁, hz.eventually_isMovingLine]
    with r h1 ⟨hL₁, hL₂⟩ hD₁ ⟨hends, hzr⟩ z' left right left' right' hz₀ hz' hleft hright hE
  have hx : IsSmoothField (x₁ r) ∧ IsSmoothField (x₂ r) := by
    obtain ⟨-, S, w₀, w₁, -, -, h⟩ := hends
    exact ⟨(h _ (.inl rfl)).2.1.smooth, (h _ (.inr rfl)).2.1.smooth⟩
  obtain ⟨γ₁, hγ₁, hline⟩ := isMovingLine_reverseField (he' := he) hopp hdir hz'
  simp only [neg_neg] at hline
  obtain ⟨h2, ⟨γ₂, hγ₂, h3⟩⟩ := exists_gaugeField_oppositeField_eq hopp hdir hn hv0 hx.1 hx.2 hzr
    hz₀ ⟨_, const_mem_gaugeGroup norm_one, fun t => (gaugeField_one _).symm⟩ hleft hright
  obtain ⟨γ₃, hγ₃, h4⟩ := exists_gaugeField_trans hv0 h2 ⟨_, hγ₁, rfl⟩
  have hlab {x y : MonopoleFloer.Field M} {p : SymmetricProductSpace S g} {m : ℕ} {γ : M → ℂ}
      (hγ : γ ∈ gaugeGroup M) (hxy : gaugeField he v γ x = y)
      (hx : F.HasLabel (direction he v) ε₀ p m (x.1, (√r)⁻¹ • x.2)) :
      F.HasLabel (direction he v) ε₀ p m (y.1, (√r)⁻¹ • y.2) :=
    hxy ▸ PlugField.HasLabel.of_eq_spinorSMul hn1 hn hx hγ fun w => (spinorSMul_smul _ _ _ _).symm
  obtain ⟨γ₀, hγ₀, h5⟩ := h1 _ _ _ ⟨hline, ⟨h4 ▸ isSmoothField_gaugeField hn hγ₃ hx.1,
    hlab hγ₃ h4 hL₁, hlab hγ₂ h3 hL₂, by
      rw [← h4, LargeField.starCurvature_gaugeField hn hn1 hγ₃ hx.1]
      exact hD₁ _ (.inl rfl)⟩, fun a b hab =>
        (integral_timeDeriv_reverseField (he := hf) hopp _ _).trans_le (hE _ _ (neg_le_neg hab))⟩
  refine ⟨γ₀, hγ₀, fun t => ?_⟩
  rw [reverseField, ← h5 (-t), reverseField, neg_neg, ← gaugeField_eq_of_direction_eq hdir,
    hopp.gaugeField hf he, oppositeField_oppositeField]

end SeibergWitten.HeegaardPlug
