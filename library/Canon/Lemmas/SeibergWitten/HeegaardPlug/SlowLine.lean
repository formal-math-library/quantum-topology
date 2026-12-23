/-
The official solution of a surface without clocks, for fields that move for a bounded time.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.MovingCurveLine
import Canon.Lemmas.SeibergWitten.HeegaardPlug.OnlyLine
import Canon.Lemmas.SeibergWitten.HeegaardPlug.SurfaceLine

/-!
# The official line of a slow change

A field of a plug moves for a bounded time, and a solvable surface without clocks leads from a
generator to itself. If the field at each end has only one monopole near the generator, there is an
official solution between them for each large multiple of the field. It is rigid, and it is the only
one of bounded energy.

## Main results

* `FurtherProofs.MonopoleKnot.SliceDatum.IsRigidLine.of_time`: rigid solutions for another time.
* `SeibergWitten.HeegaardPlug.stoppedField_eq`: fields that rest are not stopped.
* `SeibergWitten.HeegaardPlug.AlignedField.SolvableSurface.AreLines.eventually_isOnlyLine`: the
  official line of a slow change.
-/

open Filter HeegaardFloer Manifold Metric MonopoleFloer Set SymmetricProductSpace
open FurtherProofs.MonopoleKnot SeibergWitten.VortexSurface
open scoped ContDiff Manifold Matrix Quaternion

noncomputable section

/-- **Another time** for a rigid solution, if the one-form rests outside it. -/
theorem FurtherProofs.MonopoleKnot.SliceDatum.IsRigidLine.of_time {D : SliceDatum}
    {w : ℝ → D.Slice → Fin 3 → ℝ} {S S' : ℝ} {m : ℕ} {b : Fin m → ℝ → ℝ}
    {η : Fin m → D.Slice → Fin 3 → ℝ} {x y : MonopoleFloer.Field D.Slice}
    {z : ℝ → MonopoleFloer.Field D.Slice} (h : D.IsRigidLine w S b η x y z) (hS : -(1 / 2) ≤ S')
    (h₁ : ∀ t ≤ -S', w t = w (-S')) (h₂ : ∀ t ≥ S', w t = w S') : D.IsRigidLine w S' b η x y z := by
  have key {v v' : D.Slice → Fin 3 → ℝ} (hv : v = v') {p : MonopoleFloer.Field D.Slice}
      {h : IsTame D.isLocalFrameOn D.field fun _ => (v, 0)}
      (h' : IsTame D.isLocalFrameOn D.field fun _ => (v', 0)) :
      (D.perturb h).IsNondegenerate p → (D.perturb h').IsNondegenerate p := by
    subst hv
    exact id
  exact { h with
    neg_half_le := hS
    eq_left := fun ht => h₁ _ ht
    eq_right := fun ht => h₂ _ ht
    isNondegenerate_left := key ((h.eq_left (min_le_left _ (-S'))).symm.trans
      (h₁ _ (min_le_right _ _))) _ h.isNondegenerate_left
    isNondegenerate_right := key ((h.eq_right (le_max_left _ S')).symm.trans
      (h₂ _ (le_max_right _ _))) _ h.isNondegenerate_right }

namespace SeibergWitten.HeegaardPlug

/-- Fields that rest after the time `R` and before `-R` are not stopped. -/
theorem stoppedField_eq {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    {o : Manifold.Orientation (𝓡 3) M} {F : ℝ → ExactField o} {G G' : ExactField o} {R t : ℝ}
    (hR : 0 ≤ R) (h₁ : t ≤ -R → F t = G) (h₂ : R ≤ t → F t = G') :
    stoppedField F G G' R t = (F t).field := by
  funext x
  rw [stoppedField]
  rcases le_total t (-R) with ht | ht
  · rw [Real.smoothTransition.zero_of_nonpos (show t - R ≤ 0 by linarith), h₁ ht]
    simp
  rw [Real.smoothTransition.zero_of_nonpos (show -t - R ≤ 0 by linarith)]
  rcases le_total R t with ht' | ht'
  · rw [h₂ ht']
    simp
  · rw [Real.smoothTransition.zero_of_nonpos (show t - R ≤ 0 by linarith)]
    simp

variable {M S : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M]
  [BorelSpace M] [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] {g : ℕ}
  {o : Manifold.Orientation (𝓡 3) M} {ι : S → M} {a b : Fin g → Circle → S}
  {c : OpenPartialHomeomorph S ℂ} {thin : Set (S × ℝ)} {T L w d : ℝ}
  {F : PlugField o ι a b c thin T L} {A : Set M} {H : Handle w d} {P : Fin g ⊕ Fin g → ℂ → S}
  {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ} {ε δ μ B : ℝ} {N : AlignedField F A H P ν ε δ μ B}
  {δ₁ η₁ : ℝ} {u : (y : M) → TangentSpace (𝓡 3) y} {G₁ G₂ : ExactField o} {J : Type*}
  {gen : J → SymmetricProductSpace S g} {x : J} {k : ℕ}
  {e : Fin 3 → (y : M) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}

/-- **The official line of a surface without clocks**, for a field that moves for a bounded time. It
leads from the only monopole near the generator at the late end to that at the early end, it is
rigid, and it is the only official solution of bounded energy. -/
theorem AlignedField.SolvableSurface.AreLines.eventually_isOnlyLine
    {R : N.SolvableSurface he u G₁ G₂ k k 0 δ₁ η₁} (hT : R.HasTimes) (hδ₁ : δ₁ ≤ 1 / 10)
    (hη₁ : η₁ ≤ 1 / 4)
    (hR : R.still.IsRigidSurface R.cutoff R.unit (fun _ : Unit => R.tube) (fun _ => k) (fun _ => k)
      (fun _ => k) (fun _ => F.short.rotation 0) R.ends R.surface R.σ R.weight R.test)
    (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
      (fun y => (⟨y, u y⟩ : TangentBundle (𝓡 3) M))) (hu0 : ∀ y, u y ≠ 0)
    (hD : IsPlugDiagram a b c T) (hB : H.core < B)
    (hH : ∀ j, ∀ x ∈ (N.handle j).target, 1 / 2 < ‖F.winding x‖)
    (hs : ∀ y ∈ F.short.image F.short.radius, ‖F.winding y‖ < 1 / 2)
    (hx : gen x ∈ (torus fun j => range (a j)) ∩ torus fun j => range (b j))
    {G₁' G₂' : ExactField o} {E₁ E₂ μ₁ μ₂ : ℝ} (hG₁ : F.IsVariant A G₁' E₁ μ₁)
    (hG₂ : F.IsVariant A G₂' E₂ μ₂)
    (h₁ : ∃ s, F.IsLabelSection G₁' (direction he u) (gen x) k s ∧
      R.still.IsEndSection R.unit R.length R.σ (-1) G₁'.field s)
    (h₂ : ∃ s, F.IsLabelSection G₂' (direction he u) (gen x) k s ∧
      R.still.IsEndSection R.unit R.length R.σ 1 G₂'.field s) {ε₀ : ℝ} (hε₀ : F.IsFine ε₀)
    {x₁ x₂ : ℝ → MonopoleFloer.Field M} {z : ℝ → ℝ → MonopoleFloer.Field M}
    (hz : R.AreLines (gen x) (gen x) ε₀ x₁ x₂ z) {E : ℝ}
    (hlim : ∀ σ : ℝ → M → ℍ[ℝ], HasBoundedDerivs e σ → (∀ p ∈ R.zeros, σ p.1 p.2 = 0) →
      ∀ (r : ℕ → ℝ) (y₁ y₂ : ℕ → MonopoleFloer.Field M) (z' : ℕ → ℝ → MonopoleFloer.Field M),
      Tendsto r atTop atTop → (∀ i, IsMovingLine he u (R.perturbation (r i)) (y₁ i) (y₂ i) (z' i) ∧
        F.HasLabel (direction he u) ε₀ (gen x) k ((y₁ i).1, (√(r i))⁻¹ • (y₁ i).2) ∧
        F.HasLabel (direction he u) ε₀ (gen x) k ((y₂ i).1, (√(r i))⁻¹ • (y₂ i).2) ∧
        ∀ a b, a ≤ b → ∫ t in a..b, fieldNorm e 0 (timeDeriv 1 (z' i) t) ^ 2 ≤ E * r i) →
        ∃ (φ : ℕ → ℕ) (E : ℝ), StrictMono φ ∧
          HasZeroLimit he u E (r ∘ φ) (fun i => R.perturbation (r (φ i))) σ (z' ∘ φ))
    -- the data
    {Q : DataPath M} (hQ1 : ∀ p, Q.direction p ⬝ᵥ Q.direction p = 1) {G₀ : ExactField o}
    (hQ : IsFieldPath Q G₀) (hG₀ : G₀.frame = e) (hQu : direction he u = Q.direction)
    -- the ends
    {τ : ℝ} (hτ : 0 ≤ τ) (hend : ∀ t ≥ τ, R.field (-t) = G₁ ∧ R.field t = G₂)
    (hone : ∀ G ∈ ({G₁, G₂} : Set (ExactField o)), ∀ᶠ r in atTop, ∃ z₀,
      ∀ z' ∈ F.labelSet Q.direction ε₀ r (gen x) k,
        IsStationary (Q.opposite.datum r).isLocalFrameOn (Q.opposite.datum r).field
          (fun _ => (r • G.field, 0)) z' → ∃ γ ∈ gaugeGroup M,
            gaugeField (Q.opposite.datum r).isLocalFrameOn (Q.opposite.datum r).field γ z₀ = z')
    {a' : ℝ} (hk : F.action (gen x) + k ≤ a') :
    ∀ᶠ r in atTop, ∀ D : SymmetricProductSpace S g × ℕ → MonopoleFloer.Field M → ℤ,
      let lab := F.gradedSet Q.direction ε₀ r a' D gen
      let B := Q.opposite.datum r
      let ξ t := r • formField B.frame (R.field (-t)).form
      let w t := exactForm B.isLocalFrameOn (ξ t)
      ∃ (left right : MonopoleFloer.Field M)
        (l l' : GradedLabel fun l : J × ℕ => F.action (gen l.1) + l.2),
        l.label = (x, k) ∧ l'.label = (x, k) ∧
        B.IsRigidLine w (τ + 22) (fun i t => R.weight i (-t)) R.test left right
          (reverseField (z r)) ∧
        B.IsOnlyPair lab l (ξ (-τ)) left ∧ B.IsOnlyPair lab l' (ξ τ) right ∧
        ∀ left' right' z', IsMovingLine B.isLocalFrameOn B.field w left' right' z' →
          (∀ a b, a ≤ b → ∫ t in a..b, fieldNorm B.frame 0 (timeDeriv 1 z' t) ^ 2 ≤ E * r) →
          (∃ γ ∈ gaugeGroup M, gaugeField B.isLocalFrameOn B.field γ left' = left) →
          (∃ γ ∈ gaugeGroup M, gaugeField B.isLocalFrameOn B.field γ right' = right) →
            ∃ γ ∈ gaugeGroup M, ∀ t,
              gaugeField B.isLocalFrameOn B.field γ (z' t) = reverseField (z r) t := by
  filter_upwards [hz.eventually_isRigidLine hQ1 (fun r => (hQ.frame_eq r).trans hG₀) hQu,
    hz.eventually_hasLabel,
    hz.eventually_forall_exists_gaugeField_datum hT hδ₁ hη₁ hR hu hu0 hD hB hH hs
      (by simpa using hx) hG₁ hG₂ h₁ h₂ hε₀ hlim hQ hG₀ hQu, hone G₁ (.inl rfl), hone G₂ (.inr rfl),
    (tendsto_pow_atTop two_ne_zero).comp Real.tendsto_log_atTop |>.eventually_ge_atTop τ]
    with r ⟨γ, hγ, h3⟩ ⟨hL₁, hL₂⟩ honly ⟨z₁, hz₁⟩ ⟨z₂, hz₂⟩ hr D lab B ξ w
  have hf (k) (y : M) : Q.opposite.frame r k y = -G₁.frame k y := by
    show -Q.frame r k y = _
    rw [hQ.frame_eq, hG₀, R.frame_first]
  have hft (t : ℝ) (k) (y : M) : Q.opposite.frame r k y = -(R.field t).frame k y := by
    rw [hf, R.isMovingField.frame_eq]
  have hw (t : ℝ) : R.perturbation r (-t) = w t := by
    refine Eq.trans ?_ ((R.field (-t)).exactForm_smul B.isLocalFrameOn (hft (-t)) r).symm
    refine congrArg (r • ·) (stoppedField_eq (sq_nonneg _) (fun h => ?_) fun h => ?_)
    · exact (hend t (by simp at hr; linarith)).1
    · exact (hend (-t) (by simp at hr; linarith)).2
  have hw' : (fun t => R.perturbation r (-t)) = w := funext hw
  rw [hw'] at h3 honly
  have hξ {t : ℝ} (ht : t ≥ τ) : ξ (-t) = r • formField B.frame G₂.form ∧
      ξ t = r • formField B.frame G₁.form := by
    simp only [ξ, neg_neg, hend t ht, and_self]
  have hline := h3.of_time (S' := τ + 22) (by linarith)
    (fun t ht => by
      have h1 := (hξ (t := -t) (by linarith)).1
      have h2 := (hξ (t := τ + 22) (by linarith)).1
      rw [neg_neg] at h1
      simp only [w, h1, h2])
    fun t ht => by simp only [w, (hξ (t := t) (by linarith)).2, (hξ (t := τ + 22) (by linarith)).2]
  -- the monopoles at the ends
  rw [hQu] at hL₁ hL₂
  have hs {p : MonopoleFloer.Field M} (hp : IsSmoothField p) :
      IsSmoothField (p.1, (√r)⁻¹ • p.2) :=
    ⟨hp.1, ((√r)⁻¹ • ContinuousLinearMap.id ℝ (Quaternion ℝ)).contMDiff.comp hp.2⟩
  let left : MonopoleFloer.Field M :=
    gaugeField (Y := M) B.isLocalFrameOn B.field γ (oppositeField (x₂ r))
  let right : MonopoleFloer.Field M := oppositeField (x₁ r)
  let l (p : MonopoleFloer.Field M) : GradedLabel fun l : J × ℕ => F.action (gen l.1) + l.2 :=
    ⟨(x, k), -D (gen x, k) (p.1, (√r)⁻¹ • p.2)⟩
  have hleft : left ∈ lab (l left) := by
    refine ⟨hk, ⟨(left.1, (√r)⁻¹ • left.2), hs hline.isNondegenerate_left.1.smooth, ?_, fun z =>
      (congrArg norm (sub_self ((√r)⁻¹ • left.2 z))).trans_lt (by norm_num)⟩, (neg_neg _).symm⟩
    exact hL₂.of_eq_spinorSMul hQ1 Q.contMDiff_direction hγ fun z =>
      (congrArg ((√r)⁻¹ • ·) (gaugeField_opposite_snd hQ1 _ (oppositeField (x₂ r)) z)).trans
        (spinorSMul_smul _ _ _ _).symm
  have hright : right ∈ lab (l right) :=
    ⟨hk, ⟨(right.1, (√r)⁻¹ • right.2), hs hline.isNondegenerate_right.1.smooth, hL₁, fun z =>
      (congrArg norm (sub_self ((√r)⁻¹ • right.2 z))).trans_lt (by norm_num)⟩, (neg_neg _).symm⟩
  have honly' {p z₀ : MonopoleFloer.Field M} {G : ExactField o} (hG : G.frame = G₁.frame)
      (hp : p ∈ lab (l p)) (hps : IsStationary B.isLocalFrameOn B.field
        (exactPerturbation B.isLocalFrameOn (r • formField B.frame G.form)) p)
      (h : ∀ z' ∈ F.labelSet Q.direction ε₀ r (gen x) k,
        IsStationary B.isLocalFrameOn B.field (fun _ => (r • G.field, 0)) z' →
          ∃ γ ∈ gaugeGroup M, gaugeField B.isLocalFrameOn B.field γ z₀ = z') :
      B.IsOnlyPair lab (l p) (r • formField B.frame G.form) p := by
    have hGf (k) (y : M) : Q.opposite.frame r k y = -G.frame k y := by rw [hf, hG]
    have h1 : exactPerturbation B.isLocalFrameOn (r • formField B.frame G.form) =
        fun _ => (r • G.field, 0) :=
      funext fun _ => Prod.ext (G.exactForm_smul B.isLocalFrameOn hGf r) rfl
    refine G.isOnlyPair (P := Q.opposite) hGf hp (h1 ▸ hps) fun {y m} hy hm hml => h y ?_ hy
    have h2 := hm.2.1
    rwa [hml] at h2
  have hfG : G₂.frame = G₁.frame := by
    rw [← (hend τ le_rfl).2, R.isMovingField.frame_eq]
  refine ⟨left, right, l left, l right, rfl, rfl, hline, ?_, ?_, fun left' right' z' hz' hE hl hr =>
    honly z' left right left' right' hline.isMovingLine hz' hl hr hE⟩
  · rw [(hξ le_rfl).1]
    refine honly' hfG hleft ?_ hz₂
    have h1 := hline.isNondegenerate_left.1.toIsStationary
    rw [← (hξ (t := τ + 22) (by linarith)).1]
    exact h1
  · rw [(hξ le_rfl).2]
    refine honly' rfl hright ?_ hz₁
    have h1 := hline.isNondegenerate_right.1.toIsStationary
    rw [← (hξ (t := τ + 22) (by linarith)).2]
    exact h1

end SeibergWitten.HeegaardPlug
