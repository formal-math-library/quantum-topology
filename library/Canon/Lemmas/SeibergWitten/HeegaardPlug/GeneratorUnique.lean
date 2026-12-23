/-
The solutions of the Seiberg-Witten equations near a generator are unique.
-/
import Canon.Lemmas.MonopoleFloer.Levels.StationaryValue
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Breaks.HalfLines
import Canon.Lemmas.SeibergWitten.HeegaardPlug.LineUnique
import Canon.Lemmas.SeibergWitten.HeegaardPlug.StationaryVacuum
import Canon.Lemmas.SeibergWitten.HeegaardPlug.VacuumIntegrable
import Canon.Lemmas.SeibergWitten.VortexSurface.StaticLine

/-!
# The solution near a generator is unique

The lines of a generator of a Heegaard diagram, with some turns about the short orbit, are a rigid
surface of a field that does not move. We show that all stationary pairs near the generator are
gauge transforms of one, if the perturbation is large. Their zeros tend to the lines of the
generator, because their energy is bounded. So there is one monopole near the generator, and it is
nondegenerate. This holds in any frame.

## Main results

* `AlignedField.SolvableSurface.AreLines.eventually_forall_exists_gaugeField_const` and
  `AlignedField.RigidSurface.AreLines.eventually_forall_exists_gaugeField`, in
  `SeibergWitten.HeegaardPlug`: all solutions near the generator.
* `AlignedField.SolvableSurface.AreLines.eventually_exists_monopole`, in
  `SeibergWitten.HeegaardPlug`: the monopole.
-/

open Filter HeegaardFloer Manifold MeasureTheory Metric MonopoleFloer Set SymmetricProductSpace
open FurtherProofs.MonopoleKnot SeibergWitten.LargeField SeibergWitten.VortexSurface
open SeibergWitten.MovingPath (IsNearOver)
open scoped ContDiff Manifold Matrix Quaternion

noncomputable section

namespace SeibergWitten.VortexSurface

/-- **Functions that are small only near a surface** that does not move, and vanish on it. -/
theorem exists_static_isNearOver_of_norm_lt {Y : Type*} [TopologicalSpace Y] [T2Space Y]
    [CompactSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
    {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ) {n : ℕ}
    {κ : Y → EuclideanSpace ℝ (Fin n)} (hκ : Continuous κ) {Z : Set (ℝ × Y)}
    (hZ : ∀ s, ∀ p ∈ Z, (s, p.2) ∈ Z) : ∃ σ : Y → ℍ[ℝ], ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ σ ∧
      (∀ p ∈ Z, σ p.2 = 0) ∧ ∀ η > 0, ∃ δ > 0, IsNearOver κ univ η {p | ‖σ p.2‖ < δ} Z := by
  obtain ⟨σ, hσ, hσ0, h⟩ := exists_isNearOver_of_norm_lt he hκ Z
  refine ⟨σ 0, hσ.contMDiff.comp (contMDiff_const.prodMk contMDiff_id),
    fun p hp => hσ0 _ (hZ 0 p hp), fun η hη => ?_⟩
  obtain ⟨δ, hδ, h1⟩ := h η hη
  refine ⟨δ, hδ, fun p hp _ => ?_⟩
  obtain ⟨q, hq, h2⟩ := h1 (0, p.2) hp trivial
  refine ⟨(p.1, q.2), hZ p.1 q hq, ?_⟩
  rw [Prod.dist_eq, max_le_iff] at h2 ⊢
  exact ⟨by simpa using hη.le, h2.2⟩

end SeibergWitten.VortexSurface

namespace SeibergWitten.HeegaardPlug

section Vector

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {n : M → Fin 3 → ℝ}

/-- The field with the components `n` is smooth. -/
theorem ExactField.contMDiff_vector_comp (G : ExactField o)
    (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ n) : ContMDiff (𝓡 3) (𝓡 3).tangent ∞
      fun y => (⟨y, G.vector (n y) y⟩ : TangentBundle (𝓡 3) M) :=
  .sum_section fun k _ => (contMDiff_pi_space.1 hn k).smul_section
    (contMDiff_totalSpace_of_isLocalFrameOn G.isFrame k)

/-- Vectors with components of length one are not zero. -/
theorem ExactField.vector_ne_zero (G : ExactField o) (hn1 : ∀ y, n y ⬝ᵥ n y = 1) (y : M) :
    G.vector (n y) y ≠ 0 := fun h => by
  have h1 := G.coord_vector y (n y)
  rw [h, map_zero] at h1
  simpa [← h1] using hn1 y

/-- The components of a unit field in an equal frame. -/
theorem ExactField.direction_eq_of_frame_eq {G : ExactField o}
    {e : Fin 3 → (y : M) → TangentSpace (𝓡 3) y}
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ) (h : G.frame = e)
    (hn1 : ∀ y, n y ⬝ᵥ n y = 1) : direction he (fun y => G.vector (n y) y) = n := by
  subst h
  exact ExactField.direction_eq hn1

end Vector

section

variable {M : Type} {S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [TopologicalSpace S] [ChartedSpace ℂ S] {g : ℕ}
  {o : Manifold.Orientation (𝓡 3) M} {ι : S → M} {a b : Fin g → Circle → S}
  {c : OpenPartialHomeomorph S ℂ} {thin : Set (S × ℝ)} {T L : ℝ} {F : PlugField o ι a b c thin T L}

/-- Sections for a generator belong to the components of the field in its frame. -/
theorem PlugField.IsLabelSection.congr {G G' : ExactField o}
    {n : M → Fin 3 → ℝ} {x : SymmetricProductSpace S g} {k : ℕ} {σ : M → ℍ[ℝ]}
    (h : F.IsLabelSection G n x k σ) (hf : G'.frame = G.frame) (hG : G'.field = G.field) :
    F.IsLabelSection G' n x k σ := { h with
  continuousAt := hG ▸ h.continuousAt
  imQ_mul := hG ▸ h.imQ_mul
  eq_zero := fun γ hγ => h.eq_zero γ (by
    simpa only [ExactField.IsTrajectory, ExactField.vector, hf, hG] using hγ) }

end

variable {M S : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M]
  [BorelSpace M] [TopologicalSpace S] [ChartedSpace ℂ S] {g : ℕ}
  {o : Manifold.Orientation (𝓡 3) M} {ι : S → M} {a b : Fin g → Circle → S}
  {c : OpenPartialHomeomorph S ℂ} {thin : Set (S × ℝ)} {T L w d : ℝ}
  {F : PlugField o ι a b c thin T L} {A : Set M} {H : Handle w d} {P : Fin g ⊕ Fin g → ℂ → S}
  {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ} {ε δ μ B : ℝ} {N : AlignedField F A H P ν ε δ μ B}
  {K κ ℓ η δ₁ η₁ : ℝ} {C : ℕ → ℝ} {u : (y : M) → TangentSpace (𝓡 3) y} {G G' : ExactField o}
  {q : ℂ → SymmetricProductSpace S g} {x : SymmetricProductSpace S g} {k : ℕ}
  {e : Fin 3 → (y : M) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}

/-- The perturbation for a field that does not move. -/
theorem AlignedField.SolvableSurface.perturbation_eq {m n : ℕ}
    {R : N.SolvableSurface he u G G k m n δ₁ η₁} (hR : R.field = fun _ => G) (r t : ℝ) :
    R.perturbation r t = r • G.field := funext fun y =>
  congrArg (r • ·) (R.isMovingField.stoppedField_mem (K := {G.field y}) (convex_singleton _)
    isClosed_singleton (fun t => by rw [hR]; rfl) (sq_nonneg (Real.log r)) t)

/-- The perturbation for a field that does not move, along a rigid surface. -/
theorem AlignedField.RigidSurface.perturbation_eq {m n : ℕ} {σ₀ : Option ℂ}
    {R : N.RigidSurface K κ ℓ C η q u G G x k m n δ₁ η₁ σ₀} (hR : R.field = fun _ => G) (r t : ℝ) :
    R.perturbation r t = r • G.field :=
  AlignedField.SolvableSurface.perturbation_eq (R := R.toSolvable) hR r t

omit [CompactSpace M] [T2Space M] [MeasurableSpace M] [BorelSpace M] in
/-- Stationary pairs solve the equations without the factor `r`. -/
private theorem isPath_of_isStationary {r : ℝ} (hr : 0 < r) {n : M → Fin 3 → ℝ}
    (hGe : G'.frame = e) (hGG : G'.field = G.field) (hu : u = fun y => G'.vector (n y) y)
    {x' : MonopoleFloer.Field M} (hx' : IsStationary he u (fun _ => (r • G.field, 0)) x') :
    IsPath G'.isFrame (fun y => G'.vector (n y) y) G'.field 0 r
      fun _ => (x'.1, (√r)⁻¹ • x'.2) := by
  subst hGe hu
  refine LargeField.isPath_of_isStationary hr ?_
  have h1 : LargeField.perturbation G'.field 0 r = fun _ => (r • G.field, 0) :=
    funext fun _ => Prod.ext (funext₂ fun y k => by simp [LargeField.perturbation, hGG]) rfl
  rwa [h1]

/-- The end of the solution along the surface of a generator is a monopole. -/
private theorem AlignedField.SolvableSurface.AreLines.eventually_exists_isNondegenerate
    [ConnectedSpace M]
    {R : N.SolvableSurface he u G G k k 0 δ₁ η₁} (hRG : R.field = fun _ => G) {ε₀ : ℝ}
    {x₁ x₂ : ℝ → MonopoleFloer.Field M} {z : ℝ → ℝ → MonopoleFloer.Field M}
    (hz : R.AreLines x x ε₀ x₁ x₂ z) {n : M → Fin 3 → ℝ} (hn1 : ∀ y, n y ⬝ᵥ n y = 1)
    (hu : u = fun y => ∑ i, n y i • e i y)
    (huniq : ∀ᶠ r in atTop, ∀ x', IsStationary he u (fun _ => (r • G.field, 0)) x' →
      oppositeField x' ∈ F.labelSet n ε₀ r x k → ∃ γ ∈ gaugeGroup M, gaugeField he u γ x' = x₁ r) :
    ∀ᶠ r in atTop, ∀ {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] (P : DataPath M V) (t : V),
      (∀ i y, P.frame t i y = -e i y) → P.direction = n →
      ∃ z ∈ F.labelSet n ε₀ r x k,
        (∃ h, ((P.datum t).perturb (q := fun _ => (r • G.field, 0)) h).IsNondegenerate z) ∧
          ∀ z' ∈ F.labelSet n ε₀ r x k, IsStationary (P.isLocalFrameOn t) (P.datum t).field
            (fun _ => (r • G.field, 0)) z' → ∃ γ ∈ gaugeGroup M,
              gaugeField (P.isLocalFrameOn t) (P.datum t).field γ z = z' := by
  borelize M
  subst hu
  have hdir : direction he (fun y => ∑ i, n y i • e i y) = n := funext fun y =>
    direction_sum_smul he ((Finset.sum_congr rfl fun j _ => sq _).trans (hn1 y))
  have hu0 (y : M) : ∑ i, n y i • e i y ≠ 0 := fun h => by
    have h1 := hn1 y
    rw [← congrFun hdir y] at h1
    simp [SeibergWitten.direction, h] at h1
  filter_upwards [huniq, hz.eventually_isMovingLine, hz.eventually_hasLabel,
    eventually_gt_atTop 0] with r h1 h2 h3 hr V _ _ P t hP hPn
  subst hPn
  have ho : AreOpposite (Y := M) e (P.frame t) (fun y => ∑ i, P.direction y i • e i y)
      (P.datum t).field 0 0 := by
    refine ⟨funext₂ hP, funext fun (y : M) => ?_, fun _ => Prod.ext (neg_neg 0).symm neg_zero.symm⟩
    change ∑ k, P.direction y k • P.frame t k y = -∑ k, P.direction y k • e k y
    simp [hP]
  let he' := P.isLocalFrameOn t
  obtain ⟨-, S, w₀, w₁, -, h5, h6⟩ := h2.1.reverse (he' := he') ho
  obtain rfl : w₁ = r • G.field := (h5 S le_rfl).symm.trans (perturbation_eq hRG r _)
  have h7 : IsSmoothField (x₁ r) := by
    obtain ⟨-, S, w₀, w₁, -, -, h7⟩ := h2.1
    exact (h7 _ (.inl rfl)).2.1.smooth
  obtain ⟨h8, h9⟩ := h6 (r • G.field, oppositeField (x₁ r)) (.inr rfl)
  refine ⟨oppositeField (x₁ r), ⟨((x₁ r).1, (√r)⁻¹ • (x₁ r).2), ?_, hdir ▸ h3.1, fun y => ?_⟩,
    ⟨h8, h9⟩, fun z' hz' hzs => ?_⟩
  · exact ⟨h7.1, ((√r)⁻¹ • ContinuousLinearMap.id ℝ ℍ[ℝ]).contMDiff.comp h7.2⟩
  · simp [oppositeField]
  · have h12 := VortexSurface.areOpposite_form ho (r • G.field)
    obtain ⟨γ, hγ, h13⟩ := h1 (oppositeField z') ⟨⟨hzs.smooth.1.neg, hzs.smooth.2⟩, by
      rw [h12.symm.gradient he' he]
      exact (congrArg (fun x => -oppositeField x) hzs.gradient_eq_zero).trans
        (Prod.ext (neg_neg _) neg_zero)⟩ (by rwa [oppositeField_oppositeField])
    refine ⟨_, inv_mem_gaugeGroup hγ, ?_⟩
    rw [← h13]
    refine (h12.gaugeField he he' _ _).trans ?_
    rw [gaugeField_inv_gaugeField hu0 hγ, oppositeField_oppositeField]

variable [RiemannSurface S]

/-- Sequences of solutions near a generator, whose zeros tend to its lines. -/
private theorem AlignedField.SolvableSurface.AreLines.eventually_exists_gaugeField_of_isStationary
    {R : N.SolvableSurface he u G G k k 0 δ₁ η₁} (hT : R.HasTimes) (hRG : R.field = fun _ => G)
    {s : M → ℍ[ℝ]} (hs₀ : F.IsLabelSection G (direction he u) x k s)
    (hRz : R.zeros = {p | G.field p.2 = 0 ∨ s p.2 = 0}) (hδ₁ : δ₁ ≤ 1 / 10) (hη₁ : η₁ ≤ 1 / 4)
    (hR : R.still.IsRigidSurface R.cutoff R.unit (fun _ : Unit => R.tube) (fun _ => k) (fun _ => k)
      (fun _ => k) (fun _ => F.short.rotation 0) R.ends R.surface R.σ R.weight R.test)
    (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
      (fun y => (⟨y, u y⟩ : TangentBundle (𝓡 3) M))) (hu0 : ∀ y, u y ≠ 0)
    (hD : IsPlugDiagram a b c T) (hB : H.core < B)
    (hH : ∀ j, ∀ x ∈ (N.handle j).target, 1 / 2 < ‖F.winding x‖)
    (hs : ∀ y ∈ F.short.image F.short.radius, ‖F.winding y‖ < 1 / 2)
    (hx : x ∈ (torus fun j => range (a j)) ∩ torus fun j => range (b j)) {G' : ExactField o}
    {E μ' : ℝ} (hG : F.IsVariant A G' E μ')
    (h₁ : ∀ ς ∈ ({-1, 1} : Set ℝ), ∃ s, F.IsLabelSection G' (direction he u) x k s ∧
      R.still.IsEndSection R.unit R.length R.σ ς G'.field s)
    {ε₀ : ℝ} {x₁ x₂ : ℝ → MonopoleFloer.Field M} {z : ℝ → ℝ → MonopoleFloer.Field M}
    (hε₀ : F.IsFine ε₀) (hz : R.AreLines x x ε₀ x₁ x₂ z) {r : ℕ → ℝ} (hr : Tendsto r atTop atTop)
    {x' : ℕ → MonopoleFloer.Field M}
    (hx' : ∀ᶠ i in atTop, IsStationary he u (fun _ => (r i • G.field, 0)) (x' i))
    (hl : ∀ᶠ i in atTop, F.HasLabel (direction he u) ε₀ x k
      ((x' i).1, (√(r i))⁻¹ • (x' i).2)) {D : ℝ}
    (hc : ∀ᶠ i in atTop, ∫ q, ‖starCurvature he u (x' i).1 q‖ ∂frameVolume e ≤ D)
    (hv : ∀ δ > 0, ∀ᶠ i in atTop, ∀ y, δ ≤ ‖s y‖ →
      √(G.field y ⬝ᵥ G.field y) ≤ ‖(√(r i))⁻¹ • (x' i).2 y‖ ^ 2 + δ) :
    ∀ᶠ i in atTop, ∃ γ ∈ gaugeGroup M, gaugeField he u γ (x' i) = x₁ (r i) ∧
      ∀ t, z (r i) t = x₁ (r i) := by
  obtain ⟨p, τ, hτ, hτc, hτd⟩ := exists_embedding_euclidean_of_compact (I := 𝓡 3) (M := M)
  -- the perturbation does not move
  have hW (i : ℕ) (t : ℝ) : R.perturbation (r i) t = r i • G.field :=
    AlignedField.SolvableSurface.perturbation_eq hRG (r i) t
  have hZ (s : ℝ) (q : ℝ × M) (hq : q ∈ R.zeros) : (s, q.2) ∈ R.zeros := by
    rw [hRz] at hq ⊢
    exact hq
  -- a section with the zeros of the generator
  obtain ⟨σ₀, hσs, hσ₀0, hσn⟩ := exists_static_isNearOver_of_norm_lt he hτ.continuous hZ
  have hσ : HasBoundedDerivs e fun _ => σ₀ := hasBoundedDerivs_const he hσs
  -- the solutions as lines
  have hx₀ : ∀ᶠ i in atTop,
      IsMovingLine he u (R.perturbation (r i)) (x' i) (x' i) fun _ => x' i :=
    hx'.mono fun i hi => by
      rw [show R.perturbation (r i) = fun _ => r i • G.field from funext (hW i)]
      exact isMovingLine_const hi
  have hz₀ : HasZeroLimit he u 0 r (fun i => R.perturbation (r i)) (fun _ => σ₀)
      fun i _ => x' i := by
    refine ⟨hx₀.mono fun i hi => ⟨hi.smooth, hi.flow⟩, .of_forall fun i S => ?_, fun δ hδ => ?_⟩
    · have h3 (t : ℝ) : timeDeriv 1 (fun _ : ℝ => x' i) t = 0 :=
        Prod.ext (funext fun y => by simp [timeDeriv]) (funext fun y => by simp [timeDeriv])
      have h4 : extendedSection ((0, 0) : Extended M) = 0 := map_zero extendedSection
      simp [h3, h4]
    · have hGc : Continuous fun y => √(G.field y ⬝ᵥ G.field y) := by
        have := G.contMDiff.continuous
        fun_prop
      have hK : IsCompact {y | δ ≤ ‖σ₀ y‖ ∧ δ ≤ √(G.field y ⬝ᵥ G.field y)} :=
        ((isClosed_le continuous_const hσs.continuous.norm).inter
          (isClosed_le continuous_const hGc)).isCompact
      have h3 {y : M} (hy : δ ≤ √(G.field y ⬝ᵥ G.field y)) : G.field y ≠ 0 := fun h => by
        simp [h] at hy
        linarith
      obtain ⟨c, hc, h4⟩ := hK.exists_forall_le' (f := fun y => ‖s y‖) (a := 0)
        (fun y hy => (hs₀.continuousAt y (h3 hy.2)).norm.continuousWithinAt)
        fun y hy => norm_pos_iff.2 fun h => by
          have h5 := hσ₀0 (0, y) (by rw [hRz]; exact .inr h)
          have h6 := hy.1
          rw [h5, norm_zero] at h6
          linarith
      filter_upwards [hv _ (lt_min hδ hc), hr.eventually_gt_atTop 0] with i hi hi0 t y hy
      rw [hW, Pi.smul_apply, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul,
        ← mul_assoc, Real.sqrt_mul (mul_self_nonneg _), Real.sqrt_mul_self hi0.le]
      rcases le_total δ √(G.field y ⬝ᵥ G.field y) with h5 | h5
      · have h6 := hi y ((min_le_right _ _).trans (h4 y ⟨hy, h5⟩))
        rw [norm_smul, mul_pow, norm_inv, Real.norm_of_nonneg (Real.sqrt_nonneg _), inv_pow,
          Real.sq_sqrt hi0.le] at h6
        have h7 := mul_le_mul_of_nonneg_left h6 hi0.le
        rw [mul_add, mul_inv_cancel_left₀ hi0.ne'] at h7
        nlinarith [min_le_left δ c]
      · nlinarith [sq_nonneg ‖(x' i).2 y‖]
  filter_upwards [hz.eventually_exists_gaugeField hT hδ₁ hη₁ hR hu hu0 hD hB hH hs
    (by simpa using hx) hG hG (h₁ (-1) (.inl rfl)) (h₁ 1 (.inr rfl)) hε₀ hr hx₀
    ((hx'.and hl).mono fun i hi => ⟨hi.1.smooth, hi.2, hi.2⟩) hc ⟨hτ, hτc.injective, hτd⟩ hσ
    hσ₀0 hσn hz₀ (.of_forall fun i j => j.elim0),
    hr.eventually hz.eventually_isMovingLine] with i h1 h2
  obtain ⟨γ, hγ, h3⟩ := h1
  have h4 := h2.2.tendsto_atBot
  rw [← show _ = z (r i) from funext h3] at h4
  have h5 : gaugeField he u γ (x' i) = x₁ (r i) := TendsToField.eq (l := atBot)
    ⟨fun w ε hε => .of_forall fun t y => by simpa using hε,
      fun w ε hε => .of_forall fun t y => by simpa using hε⟩ h4
  exact ⟨γ, hγ, h5, fun t => (h3 t).symm.trans h5⟩

variable [CompactSpace S]

/-- **All solutions near a generator are gauge transforms of one**, for large perturbations, and the
line along the surface of the generator is constant. This holds in any frame. -/
theorem AlignedField.SolvableSurface.AreLines.eventually_forall_exists_gaugeField_const
    {R : N.SolvableSurface he u G G k k 0 δ₁ η₁} (hT : R.HasTimes) (hRG : R.field = fun _ => G)
    {s : M → ℍ[ℝ]} (hs₀ : F.IsLabelSection G (direction he u) x k s)
    (hRz : R.zeros = {p | G.field p.2 = 0 ∨ s p.2 = 0}) (hδ₁ : δ₁ ≤ 1 / 10) (hη₁ : η₁ ≤ 1 / 4)
    (hR : R.still.IsRigidSurface R.cutoff R.unit (fun _ : Unit => R.tube) (fun _ => k) (fun _ => k)
      (fun _ => k) (fun _ => F.short.rotation 0) R.ends R.surface R.σ R.weight R.test)
    (hD : IsPlugDiagram a b c T) (hB : H.core < B)
    (hH : ∀ j, ∀ x ∈ (N.handle j).target, 1 / 2 < ‖F.winding x‖)
    (hs : ∀ y ∈ F.short.image F.short.radius, ‖F.winding y‖ < 1 / 2)
    (hx : x ∈ (torus fun j => range (a j)) ∩ torus fun j => range (b j))
    {E μ' : ℝ} (hG : F.IsVariant A G' E μ') (hGf : G'.frame = G.frame) (hGG : G'.field = G.field)
    (hGm : G'.HasMildZeros) {n : M → Fin 3 → ℝ} (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ n)
    (hn1 : ∀ y, n y ⬝ᵥ n y = 1) (hu : u = fun y => G'.vector (n y) y)
    (h₁ : ∀ ς ∈ ({-1, 1} : Set ℝ), ∃ s, F.IsLabelSection G' n x k s ∧
      R.still.IsEndSection R.unit R.length R.σ ς G'.field s)
    {W : M → Fin 3 → ℝ} {τ : M → Fin 3 → Fin 3 → ℝ}
    (hW : IsVacuumData G'.isFrame (fun y => G'.vector (n y) y) G'.field W τ)
    {ε₀ : ℝ} {x₁ x₂ : ℝ → MonopoleFloer.Field M} {z : ℝ → ℝ → MonopoleFloer.Field M}
    (hε₀ : F.IsFine ε₀) (hz : R.AreLines x x ε₀ x₁ x₂ z) (C₀ : ℝ) :
    ∀ᶠ r in atTop, ∀ x', IsStationary he u (fun _ => (r • G.field, 0)) x' →
      F.HasLabel n ε₀ x k (x'.1, (√r)⁻¹ • x'.2) →
      VortexLine.energy G'.isFrame (fun y => G'.vector (n y) y)
        (fun y k => G'.form y fun _ => G'.frame k y) W (x'.1, (√r)⁻¹ • x'.2) ≤ C₀ →
        ∃ γ ∈ gaugeGroup M, gaugeField he u γ x' = x₁ r ∧ ∀ t, z r t = x₁ r := by
  have hGN : G'.frame = e := hGf.trans R.frame_first
  have hdir : direction he u = n := hu ▸ ExactField.direction_eq_of_frame_eq _ hGN hn1
  have hWi := hGm.integrable hn hn1 hW
  obtain ⟨D, hD₀⟩ := hGm.exists_integral_le hn hn1 hWi C₀
  by_contra h
  choose r hr x' hx' hl hE hγ using fun i : ℕ => by
    simpa only [not_forall, exists_prop] using frequently_atTop.1 (not_eventually.1 h) (i + 1)
  have hr1 (i : ℕ) : 1 ≤ r i := (le_add_of_nonneg_left i.cast_nonneg).trans (hr i)
  have hr' : Tendsto r atTop atTop := tendsto_atTop_mono (fun i => (le_add_of_nonneg_right
    zero_le_one).trans (hr i)) tendsto_natCast_atTop_atTop
  have hP (i : ℕ) := isPath_of_isStationary (zero_lt_one.trans_le (hr1 i)) hGN hGG hu (hx' i)
  refine (hz.eventually_exists_gaugeField_of_isStationary hT hRG hs₀ hRz hδ₁ hη₁ hR
    (hu ▸ G'.contMDiff_vector_comp hn) (hu ▸ G'.vector_ne_zero hn1) hD hB hH hs hx hG (hdir ▸ h₁)
    hε₀ hr' (.of_forall hx') (.of_forall fun i => hdir ▸ hl i) (D := D)
    (.of_forall fun i => ?_) fun δ hδ => ?_).exists.elim hγ
  · have h {e : Fin 3 → (y : M) → TangentSpace (𝓡 3) y}
        {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ} (h : G'.frame = e) :
        ∫ y, ‖starCurvature he u (x' i).1 y‖ ∂frameVolume e ≤ D := by
      subst h
      refine (integral_congr_ae (ae_of_all _ fun y => ?_)).trans_le
        (hD₀ (r i) (hr1 i) _ (hP i) (hE i))
      have h1 : starCurvature he u (x' i).1 y =
          r i • (spinorVector (n y) ((√(r i))⁻¹ • (x' i).2 y) - G'.field y) := funext fun k => by
        have h2 := (isPath_const_iff.1 (hP i)).2.1 y k
        rw [ExactField.direction_eq hn1] at h2
        rw [hu]
        simpa using h2
      simp only [h1, norm_smul, Real.norm_of_nonneg (zero_le_one.trans (hr1 i))]
      rfl
    exact h hGN
  · obtain ⟨r₀, hr₀⟩ := PlugField.IsVariant.exists_le_norm_sq_add (C := C₀) hD hG hn hn1 hW hWi hε₀
      hx ((hdir ▸ hs₀).congr hGf hGG) hδ
    filter_upwards [hr'.eventually_ge_atTop r₀] with i hi
    rw [← hGG]
    exact hr₀ (r i) hi ((x' i).1, (√(r i))⁻¹ • (x' i).2) (hP i) (hE i) (hl i)

/-- **One monopole near a generator**, for each large perturbation by a field that does not move, in
any frame. It is nondegenerate, and all others near the generator are gauge transforms of it. -/
theorem AlignedField.SolvableSurface.AreLines.eventually_exists_monopole [ConnectedSpace M]
    {R : N.SolvableSurface he u G G k k 0 δ₁ η₁} (hT : R.HasTimes) (hRG : R.field = fun _ => G)
    {s : M → ℍ[ℝ]} (hs₀ : F.IsLabelSection G (direction he u) x k s)
    (hRz : R.zeros = {p | G.field p.2 = 0 ∨ s p.2 = 0}) (hδ₁ : δ₁ ≤ 1 / 10) (hη₁ : η₁ ≤ 1 / 4)
    (hR : R.still.IsRigidSurface R.cutoff R.unit (fun _ : Unit => R.tube) (fun _ => k) (fun _ => k)
      (fun _ => k) (fun _ => F.short.rotation 0) R.ends R.surface R.σ R.weight R.test)
    (hD : IsPlugDiagram a b c T) (hB : H.core < B)
    (hH : ∀ j, ∀ x ∈ (N.handle j).target, 1 / 2 < ‖F.winding x‖)
    (hs : ∀ y ∈ F.short.image F.short.radius, ‖F.winding y‖ < 1 / 2)
    (hx : x ∈ (torus fun j => range (a j)) ∩ torus fun j => range (b j))
    {E μ' : ℝ} (hG : F.IsVariant A G' E μ') (hGf : G'.frame = G.frame) (hGG : G'.field = G.field)
    (hGm : G'.HasMildZeros) {n : M → Fin 3 → ℝ} (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ n)
    (hn1 : ∀ y, n y ⬝ᵥ n y = 1) (hu : u = fun y => G'.vector (n y) y)
    (h₁ : ∀ ς ∈ ({-1, 1} : Set ℝ), ∃ s, F.IsLabelSection G' n x k s ∧
      R.still.IsEndSection R.unit R.length R.σ ς G'.field s)
    {W : M → Fin 3 → ℝ} {τ : M → Fin 3 → Fin 3 → ℝ}
    (hW : IsVacuumData G'.isFrame (fun y => G'.vector (n y) y) G'.field W τ)
    {ε₀ : ℝ} {x₁ x₂ : ℝ → MonopoleFloer.Field M} {z : ℝ → ℝ → MonopoleFloer.Field M}
    (hε₀ : F.IsFine ε₀) (hz : R.AreLines x x ε₀ x₁ x₂ z)
    (hE : ∃ C₀ : ℝ, ∀ᶠ r in atTop, ∀ x',
      IsPath G'.isFrame (fun y => G'.vector (n y) y) G'.field 0 r (fun _ => x') → ∀ x'',
      IsSmoothField x'' → F.HasLabel n ε₀ x k x'' → (∀ z, ‖x'.2 z - x''.2 z‖ ≤ 1 / 16) →
        F.HasLabel n ε₀ x k x' ∧ VortexLine.energy G'.isFrame (fun y => G'.vector (n y) y)
          (fun y k => G'.form y fun _ => G'.frame k y) W x' ≤ C₀) :
    ∀ᶠ r in atTop, ∀ {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] (P : DataPath M V) (t : V),
      (∀ i y, P.frame t i y = -e i y) → P.direction = n →
      ∃ z ∈ F.labelSet n ε₀ r x k,
        (∃ h, ((P.datum t).perturb (q := fun _ => (r • G.field, 0)) h).IsNondegenerate z) ∧
          ∀ z' ∈ F.labelSet n ε₀ r x k, IsStationary (P.isLocalFrameOn t) (P.datum t).field
            (fun _ => (r • G.field, 0)) z' → ∃ γ ∈ gaugeGroup M,
              gaugeField (P.isLocalFrameOn t) (P.datum t).field γ z = z' := by
  obtain ⟨C₀, hE⟩ := hE
  have hGe : G'.frame = e := hGf.trans R.frame_first
  refine hz.eventually_exists_isNondegenerate hRG hn1 (by simp only [hu, ExactField.vector, hGe]) ?_
  filter_upwards [hE, eventually_gt_atTop 0, hz.eventually_forall_exists_gaugeField_const hT hRG hs₀
    hRz hδ₁ hη₁ hR hD hB hH hs hx hG hGf hGG hGm hn hn1 hu h₁ hW hε₀ C₀] with r h1 hr h2 x' hx' hl
  obtain ⟨x'', h3, h4, h5⟩ := hl
  obtain ⟨h6, h7⟩ := h1 _ (isPath_of_isStationary hr hGe hGG hu hx') x'' h3 h4 fun z =>
    (h5 z).le.trans (by norm_num)
  obtain ⟨γ, hγ, h8, -⟩ := h2 x' hx' h6 h7
  exact ⟨γ, hγ, h8⟩

/-- **All solutions near a generator are gauge transforms of one**, for large perturbations, and the
line along the surface of the generator is constant. -/
theorem AlignedField.RigidSurface.AreLines.eventually_forall_exists_gaugeField
    {R : N.RigidSurface K κ ℓ C η q u G G x k k 0 δ₁ η₁} (hRG : R.field = fun _ => G)
    (hRz : R.zeros = {p | G.field p.2 = 0 ∨ R.static p.2 = 0})
    (hδ₁ : δ₁ ≤ 1 / 10) (hη₁ : η₁ ≤ 1 / 4)
    (hR : R.still.IsRigidSurface R.cutoff R.unit (fun _ : Unit => R.tube) (fun _ => k) (fun _ => k)
      (fun _ => k) (fun _ => F.short.rotation 0) R.ends
      (N.surface q R.curve) R.σ R.weight R.test)
    (hD : IsPlugDiagram a b c T) (hA : IsClosed A)
    (hF : ∀ q ∈ F.page.source, q.2 ∈ Ioo (1 + ε) (2 - ε) →
      F.page q ∉ A ∧ F.toExactField.IsProductAt F.height F.page q) (hκ : 0 < κ) (hℓ : 0 < ℓ)
    (hμ : 0 < μ) (hd : 0 ≤ d) (hε : ε ∈ Ioo 0 (1 / 2)) (hB : H.radius (d + 1) + 1 ≤ B)
    (hH : ∀ j, ∀ x ∈ (N.handle j).target, 1 / 2 < ‖F.winding x‖)
    (hs : ∀ y ∈ F.short.image F.short.radius, ‖F.winding y‖ < 1 / 2)
    (hq : ∃ R : ℝ, ∀ ζ : ℂ, ζ.re ∈ Icc ε (1 - ε) → ∀ p ∈ points (narrowDisc ε μ q ζ),
      p ∈ c.symm '' closedBall 0 1 → |ζ.im| ≤ R)
    (hx : x ∈ (torus fun j => range (a j)) ∩ torus fun j => range (b j))
    {E μ' : ℝ} (hG : F.IsVariant A G' E μ') (hGf : G'.frame = G.frame) (hGG : G'.field = G.field)
    (hGm : G'.HasMildZeros) {n : M → Fin 3 → ℝ} (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ n)
    (hn1 : ∀ y, n y ⬝ᵥ n y = 1) (hu : u = fun y => G'.vector (n y) y)
    (h₁ : ∀ ς ∈ ({-1, 1} : Set ℝ), ∃ s, F.IsLabelSection G' n x k s ∧
      R.still.IsEndSection R.unit R.length R.σ ς G'.field s)
    {W : M → Fin 3 → ℝ} {τ : M → Fin 3 → Fin 3 → ℝ}
    (hW : IsVacuumData G'.isFrame (fun y => G'.vector (n y) y) G'.field W τ)
    {ε₀ : ℝ} {x₁ x₂ : ℝ → MonopoleFloer.Field M} {z : ℝ → ℝ → MonopoleFloer.Field M}
    (hε₀ : F.IsFine ε₀) (hz : R.AreLines x ε₀ x₁ x₂ z) (C₀ : ℝ) :
    ∀ᶠ r in atTop, ∀ x', IsStationary N.isFrame u (fun _ => (r • G.field, 0)) x' →
      F.HasLabel n ε₀ x k (x'.1, (√r)⁻¹ • x'.2) →
      VortexLine.energy G'.isFrame (fun y => G'.vector (n y) y)
        (fun y k => G'.form y fun _ => G'.frame k y) W (x'.1, (√r)⁻¹ • x'.2) ≤ C₀ →
        ∃ γ ∈ gaugeGroup M, gaugeField N.isFrame u γ x' = x₁ r ∧ ∀ t, z r t = x₁ r :=
  hz.toSolvable.eventually_forall_exists_gaugeField_const
    (R.hasTimes hD hA hG.disjoint hF hκ hℓ hμ hd hε hB hH hq) hRG R.isLabelSection hRz hδ₁ hη₁ hR hD
    (by
      linarith [H.le_radius 0 le_rfl, H.strictMono_radius.monotone
        (show (0 : ℝ) ≤ d + 1 by linarith)]) hH hs hx hG hGf hGG hGm hn hn1 hu h₁ hW hε₀ C₀

end SeibergWitten.HeegaardPlug
