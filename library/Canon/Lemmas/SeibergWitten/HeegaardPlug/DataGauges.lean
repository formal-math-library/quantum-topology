/-
Paths of monopoles near a generator, for a path of data.
-/
import Canon.Lemmas.MonopoleFloer.Levels.GaugePaths
import Canon.Lemmas.MonopoleFloer.Opposite.Tame
import Canon.Lemmas.MonopoleFloer.Stable.LinesBetween
import Canon.Lemmas.SeibergWitten.HeegaardPlug.FieldData
import Canon.Lemmas.SeibergWitten.HeegaardPlug.PathGauges

/-!
# Gauges for a path of data

We look at a path of metrics and exact fields that does not move near the lines of a generator of a
Heegaard diagram. A path of monopoles near this generator is given, for the perturbations by large
multiples of these fields. Up to gauge transformations that change continuously, its members are
sums of a fixed approximate solution and slowly small variations near the lines.

## Main results

* `SeibergWitten.HeegaardPlug.PlugField.gaugeField_mem_labelSet`: gauge transforms of pairs near a
  generator.
* `AlignedField.SolvableSurface.AreLines.eventually_exists_isMonopolePath`, in
  `SeibergWitten.HeegaardPlug`: paths of monopoles near an approximate solution.
-/

open Complex Filter HeegaardFloer Manifold MonopoleFloer Set
open FurtherProofs.MonopoleKnot (DataPath IsStationary SpinorPair)
open SeibergWitten.LargeField SeibergWitten.VortexSurface SymmetricProductSpace Topology
open scoped ContDiff Quaternion

noncomputable section

namespace SeibergWitten.HeegaardPlug

/-- **Gauge transforms** of a pair near a generator are near this generator. -/
theorem PlugField.gaugeField_mem_labelSet {M S : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] [TopologicalSpace S]
    [ChartedSpace ℂ S] {g : ℕ} {o : Manifold.Orientation (𝓡 3) M} {ι : S → M}
    {a b : Fin g → Circle → S} {c : OpenPartialHomeomorph S ℂ} {thin : Set (S × ℝ)} {T L : ℝ}
    {F : PlugField o ι a b c thin T L} {n : M → Fin 3 → ℝ}
    (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ n) (hn1 : ∀ y, n y ⬝ᵥ n y = 1)
    {e : Fin 3 → (y : M) → TangentSpace (𝓡 3) y}
    {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
    {u : (y : M) → TangentSpace (𝓡 3) y} (hu : direction he u = n) {ε r : ℝ}
    {x : SymmetricProductSpace S g} {k : ℕ} {z : MonopoleFloer.Field M}
    (hz : z ∈ F.labelSet n ε r x k) {γ : M → ℂ} (hγ : γ ∈ gaugeGroup M) :
    gaugeField he u γ z ∈ F.labelSet n ε r x k := by
  subst hu
  obtain ⟨x', hx', hl, h⟩ := hz
  have hn2 (y : M) :
      direction he u y 0 ^ 2 + direction he u y 1 ^ 2 + direction he u y 2 ^ 2 = 1 := by
    simpa [dotProduct, Fin.sum_univ_three, sq] using hn1 y
  refine ⟨gaugeField he u γ x', FurtherProofs.MonopoleKnot.isSmoothField_gaugeField hn hγ hx',
    hl.of_eq_spinorSMul hn1 hn hγ fun _ => rfl, fun y => ?_⟩
  have h1 : (√r)⁻¹ • (gaugeField he u γ z).2 y - (gaugeField he u γ x').2 y =
      spinorSMul (direction he u y) (γ y) ((√r)⁻¹ • z.2 y - x'.2 y) := by
    simp only [gaugeField, spinorSMul, sub_mul, smul_mul_assoc]
  rw [h1, norm_spinorSMul (hn2 y) (hγ.2 y)]
  exact h y

variable {M S : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M]
  [BorelSpace M] [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [CompactSpace S] {g : ℕ}
  {o : Manifold.Orientation (𝓡 3) M} {ι : S → M} {a b : Fin g → Circle → S}
  {c : OpenPartialHomeomorph S ℂ} {thin : Set (S × ℝ)} {T L w d : ℝ}
  {F : PlugField o ι a b c thin T L} {A : Set M} {H : Handle w d} {P : Fin g ⊕ Fin g → ℂ → S}
  {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ} {ε δ μ B : ℝ} {N : AlignedField F A H P ν ε δ μ B}
  {δ₁ η₁ : ℝ} {e : Fin 3 → (y : M) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : M) → TangentSpace (𝓡 3) y} {G : ExactField o} {x : SymmetricProductSpace S g} {k : ℕ}

/-- **Paths of monopoles near a generator** for a path of data whose frames are opposite to those of
the fields. Up to gauge transformations the monopoles are sums of an approximate solution and slowly
small variations near the lines of the generator, and they still form a path. -/
theorem AlignedField.SolvableSurface.AreLines.eventually_exists_isMonopolePath [ConnectedSpace M]
    {R : N.SolvableSurface he u G G k k 0 δ₁ η₁} (hT : R.HasTimes) (hRG : R.field = fun _ => G)
    {s₀ : M → ℍ[ℝ]} (hs₀ : F.IsLabelSection G (direction he u) x k s₀)
    (hRz : R.zeros = {p | G.field p.2 = 0 ∨ s₀ p.2 = 0})
    (hRs : R.still.surface R.ends R.surface ⊆ R.surface) (hδ₁ : δ₁ ≤ 1 / 10) (hη₁ : η₁ ≤ 1 / 4)
    (hR : R.still.IsRigidSurface R.cutoff R.unit (fun _ : Unit => R.tube) (fun _ => k) (fun _ => k)
      (fun _ => k) (fun _ => F.short.rotation 0) R.ends R.surface R.σ R.weight R.test)
    (hD : IsPlugDiagram a b c T) (hBc : H.core < B)
    (hH : ∀ j, ∀ x ∈ (N.handle j).target, 1 / 2 < ‖F.winding x‖)
    (hs' : ∀ y ∈ F.short.image F.short.radius, ‖F.winding y‖ < 1 / 2)
    (hx : x ∈ (torus fun j => range (a j)) ∩ torus fun j => range (b j))
    -- the path of metrics
    {E : ℝ → ExactField o} (hE : IsMildPath E) {l μ' : ℝ}
    (hv : ∀ s ∈ Icc (0 : ℝ) 1, F.IsVariant A (E s) l μ') (hEf : (E 0).frame = G.frame)
    (hEG : (E 0).field = G.field) {n : M → Fin 3 → ℝ}
    (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ n) (hn1 : ∀ y, n y ⬝ᵥ n y = 1)
    (hu : u = fun y => (E 0).vector (n y) y)
    (h₁ : ∀ ς ∈ ({-1, 1} : Set ℝ), ∃ s, F.IsLabelSection (E 0) n x k s ∧
      R.still.IsEndSection R.unit R.length R.σ ς (E 0).field s)
    -- the lines
    {ε₀ : ℝ} (hε₀ : F.IsFine ε₀) {x₁ x₂ : ℝ → MonopoleFloer.Field M}
    {z : ℝ → ℝ → MonopoleFloer.Field M} (hz : R.AreLines x x ε₀ x₁ x₂ z) (K₀ : ℝ) {τ : ℝ}
    (hτ : 0 < τ) (hτ1 : 4 * τ ≤ 1)
    -- the part of the manifold
    {O : Set M} (hO : IsOpen O) (hEO : ∀ s ∈ Icc (0 : ℝ) 1, ∀ y ∈ O,
      (∀ k, (E s).frame k y = (E 0).frame k y) ∧ (E s).field y = (E 0).field y)
    (hZO : ∀ y, (0, y) ∈ R.zeros → y ∈ O)
    (hRO : ∀ j, (R.still.chart j).toFun '' (R.still.chart j).region ⊆ O)
    (hFO : F.short.image F.short.radius ⊆ O) {Q : Set M} (hQ : IsCompact Q)
    (hZQ : {y | (0, y) ∈ R.zeros} ⊆ interior Q) (hQO : Q ⊆ O) {τ₂ τ₁ : ℝ} (hτ₂ : 7 * τ ≤ τ₂)
    (hτ₁ : 2 * τ₂ < τ₁) (hτ₁' : τ₁ ≤ 1 / 4)
    -- the energy
    (hC : ∀ (W : ℝ → M → Fin 3 → ℝ) (τ : ℝ → M → Fin 3 → Fin 3 → ℝ),
      (∀ s, IsVacuumData (E s).isFrame (fun y => (E s).vector (n y) y) (E s).field (W s) (τ s)) →
      ∃ C₀ : ℝ, ∀ᶠ r in atTop, ∀ s ∈ Icc (0 : ℝ) 1, ∀ z,
        IsPath (E s).isFrame (fun y => (E s).vector (n y) y) (E s).field 0 r (fun _ => z) → ∀ z',
          MonopoleFloer.IsSmoothField z' → F.HasLabel n ε₀ x k z' →
          (∀ y, ‖z.2 y - z'.2 y‖ ≤ 1 / 16) → F.HasLabel n ε₀ x k z ∧
            VortexLine.energy (E s).isFrame (fun y => (E s).vector (n y) y)
              (fun y k => (E s).form y fun _ => (E s).frame k y) (W s) z ≤ C₀) :
    ∀ᶠ r in atTop, ∀ (v m : M → Fin 3 → ℝ) (A' φ : M → ℍ[ℝ]) (U : M → SpinorPair),
      IsMovingStart he u (fun _ => r • G.field) (fun _ => v) (fun _ => m) K₀ τ √r (fun _ _ => 1)
        ![] (fun _ => A') (fun _ => φ) →
      ∀ γ ∈ gaugeGroup M, IsNearbyEnd e (1 / 16) √r A' φ U (gaugeField he u γ (x₁ r)) →
      ∀ {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] (X : DataPath M V) (p : ℝ → V),
      X.direction = n → ContinuousOn p (Icc 0 1) →
      (∀ s ∈ Icc (0 : ℝ) 1, (X.frame (p s) = fun k y => -(E s).frame k y) ∧
        X.form (p s) = r • (E s).field) →
      ∀ ξ, X.IsMonopolePath p (F.labelSet n ε₀ r x k) ξ →
      (∃ U₀, IsNearbyOver he u v m τ₂ √r A' φ univ U₀ (oppositeField (ξ 0))) →
      ∃ (ξ' : ℝ → MonopoleFloer.Field M) (U' : ℝ → M → SpinorPair), ξ' 0 = ξ 0 ∧
        X.IsMonopolePath p (F.labelSet n ε₀ r x k) ξ' ∧
        ContinuousOn (fun q : ℝ × M => U' q.1 q.2) (Icc 0 1 ×ˢ univ) ∧
        ∀ s ∈ Icc (0 : ℝ) 1, IsNearbyOver he u v m τ₁ √r A' φ Q (U' s) (oppositeField (ξ' s)) := by
  borelize M
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  obtain ⟨W, τ', hW, -⟩ := exists_isVacuumData (he := fun s => (E s).isFrame)
    (u := fun s z => (E s).vector (n z) z) hE.isFrameFamily
    (by simpa only [ExactField.direction_eq hn1] using isSmoothFunctionFamily_const hn)
    (fun s z => by rw [ExactField.direction_eq hn1, hn1]) hE.isSmoothFunctionFamily_field
    fun s => (E s).codifferential_eq_zero
  obtain ⟨C₀, hC₀⟩ := hC W τ' hW
  filter_upwards [hz.eventually_exists_continuous_isNearbyOver hT hRG hs₀ hRz hRs hδ₁ hη₁ hR hD hBc
    hH hs' hx hE hv hEf hEG hn hn1 hu h₁ hW hε₀ K₀ C₀ hτ hτ1 hO hEO hZO hRO hFO hQ hZQ hQO hτ₂
    hτ₁ hτ₁', hC₀, eventually_gt_atTop 0] with r h1 h3 hr v m A' φ U hst γ hγ hU V _ _ X p hXn hp
    hXE ξ hξ hξ₀
  subst hXn hu
  -- the frame
  obtain rfl := hEf.trans R.frame_first
  have hop (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) : AreOpposite (X.frame (p s)) (E s).frame
      (X.datum (p s)).field (fun y => (E s).vector (X.direction y) y) (X.datum (p s)).perturbation
        fun _ => (r • (E s).field, 0) := by
    change AreOpposite _ _ _ _ (fun _ => (X.form (p s), 0)) _
    rw [(hXE s hs).2]
    exact ExactField.areOpposite_smul (hXE s hs).1 X.direction r
  have hdir (s : ℝ) : direction (X.isLocalFrameOn (p s)) (X.datum (p s)).field = X.direction :=
    funext fun y => direction_sum_smul _ (by simpa only [dotProduct, ← sq] using hn1 y)
  have hset (s : ℝ) (_ : s ∈ Icc (0 : ℝ) 1) (z : MonopoleFloer.Field M)
      (hz : z ∈ F.labelSet X.direction ε₀ r x k) (_ : IsSmoothField z) (γ : M → ℂ)
      (hγ : γ ∈ gaugeGroup M) : gaugeField (X.isLocalFrameOn (p s)) (X.datum (p s)).field γ z ∈
        F.labelSet X.direction ε₀ r x k := F.gaugeField_mem_labelSet hn hn1 (hdir s) hz hγ
  -- monopoles in the frames of the fields
  have key (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) (z : MonopoleFloer.Field M)
      (hz : z ∈ F.labelSet X.direction ε₀ r x k) (hz' : (X.datum (p s)).IsNondegenerate z) :
      IsStationary (E s).isFrame (fun y => (E s).vector (X.direction y) y)
        (fun _ => (r • (E s).field, 0)) (oppositeField z) ∧
      F.HasLabel X.direction ε₀ x k ((oppositeField z).1, (√r)⁻¹ • (oppositeField z).2) ∧
      VortexLine.energy (E s).isFrame (fun y => (E s).vector (X.direction y) y)
        (fun y k => (E s).form y fun _ => (E s).frame k y) (W s)
          ((oppositeField z).1, (√r)⁻¹ • (oppositeField z).2) ≤ C₀ := by
    obtain ⟨z'', hz'', hl, hzz'⟩ := hz
    have h4 : IsStationary (E s).isFrame (fun y => (E s).vector (X.direction y) y)
        (fun _ => (r • (E s).field, 0)) (oppositeField z) := by
      have h4 : MonopoleFloer.gradient (X.isLocalFrameOn (p s)) (X.datum (p s)).field
          (X.datum (p s)).perturbation z = 0 := hz'.1.gradient_eq_zero
      refine ⟨⟨hz'.1.smooth.1.neg, hz'.1.smooth.2⟩, ?_⟩
      rw [(hop s hs).gradient (X.isLocalFrameOn (p s)) (E s).isFrame, h4]
      exact Prod.ext (neg_neg _) neg_zero
    exact ⟨h4, h3 s hs _ ((E s).isPath_const_of_isStationary hr h4) z'' hz'' hl fun y =>
      (hzz' y).le.trans (by norm_num)⟩
  obtain ⟨j, f, κ, U', hf, hU'c, hU'⟩ := h1 v m A' φ U hst γ hγ hU (fun s => oppositeField (ξ s))
    (fun s hs => by
      obtain ⟨h4, h5, h6⟩ := key s hs _ (hξ.1 s hs).1 (hξ.1 s hs).2.1
      refine ⟨h4, h5, h6, fun k => (hξ.2 s hs k).congr fun t => ?_⟩
      rw [← oppositeField_sub, (hop 0 h0).fieldNorm (X.isLocalFrameOn (p 0))]
      rfl) hξ₀
  have h7 : ContMDiff (𝓘(ℝ, Fin j → ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞
      fun q : (Fin j → ℝ) × M => ∑ i, q.1 i * f i q.2 :=
    contMDiff_finsetSum fun i _ => ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin j => ℝ)
      i).contMDiff.comp contMDiff_fst).mul ((hf i).1.comp contMDiff_snd)
  refine ⟨_, U', ?_, hξ.gaugeField_family hp hset
    (g := fun q y => exp ((∑ i, q i * f i y : ℝ) * I))
      ((ofRealCLM.contDiff.mul contDiff_const).cexp.comp_contMDiff h7)
        (fun _ _ => norm_exp_ofReal_mul_I _) (c := fun s i => κ i s)
          (continuous_pi fun i => (hf i).2.1).continuousOn, hU'c, fun s hs => ?_⟩
  · simpa [(hf _).2.2] using FurtherProofs.MonopoleKnot.gaugeField_one (ξ 0)
  have h8 := hU' s hs
  rw [← (hop s hs).gaugeField (X.isLocalFrameOn (p s)) (E s).isFrame]
  refine ⟨h8.contMDiff, h8.isSlowlySmall, fun y hy => (h8.form_eq y hy).trans ?_,
    fun y hy => (h8.spinor_eq y hy).trans ?_⟩
  · refine congrArg imQ (funext fun i => ?_)
    simp only [gaugeField, frameDeriv, (hEO s hs y (hQO hy)).1 i]
  · simp only [gaugeField, ExactField.direction_eq hn1]

end SeibergWitten.HeegaardPlug
