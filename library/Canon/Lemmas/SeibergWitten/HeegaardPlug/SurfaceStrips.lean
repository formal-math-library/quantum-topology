/-
The wide strips of exact solutions near solvable surfaces in the plug.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.EndFunctions
import Canon.Lemmas.SeibergWitten.HeegaardPlug.LineBound
import Canon.Lemmas.SeibergWitten.HeegaardPlug.LineStart
import Canon.Lemmas.SeibergWitten.VortexEnd.NarrowLineStarts
import Canon.Lemmas.SeibergWitten.VortexEnd.StripLines

/-!
# The wide strips of solvable surfaces

The solutions of the Seiberg-Witten equations near a solvable surface are found near explicit pairs.
The pages of the surface, and its sheets along the rays of the handles, are a wide strip. We show
that these solutions have all that the estimates on wide strips read. The surface of a holomorphic
disc is an example, and so are those of fields whose lines move from one place to another one.

## Main results

* `SeibergWitten.HeegaardPlug.AlignedField.SolvableSurface.HasRoom.tsupport_cutoff_subset`: the
  functions that cut off the zeros vanish before the barriers.
* `SeibergWitten.HeegaardPlug.AlignedField.SolvableSurface.exists_hasLine`: **the wide strips of
  the lines** near a solvable surface.
-/

open Filter FloerAnalysis Manifold Metric FurtherProofs.InstantonKnot Set Topology
open SeibergWitten.LargeField SeibergWitten.VortexEnd SeibergWitten.VortexLine
open SeibergWitten.VortexSurface
open scoped BoundedContinuousFunction ContDiff Manifold Quaternion

noncomputable section

namespace SeibergWitten.HeegaardPlug

section Room

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M] [TopologicalSpace S]
  [ChartedSpace ℂ S] {g : ℕ} {o : Manifold.Orientation (𝓡 3) M} {ι : S → M}
  {a b : Fin g → Circle → S} {c : OpenPartialHomeomorph S ℂ} {thin : Set (S × ℝ)} {T L w d : ℝ}
  {F : PlugField o ι a b c thin T L} {A : Set M} {H : Handle w d} {P : Fin g ⊕ Fin g → ℂ → S}
  {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ} {ε δ μ B : ℝ} {N : AlignedField F A H P ν ε δ μ B}
  {e : Fin 3 → (y : M) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : M) → TangentSpace (𝓡 3) y} {G₁ G₂ : ExactField o} {k m n : ℕ} {δ₁ η₁ : ℝ}
  (R : N.SolvableSurface he u G₁ G₂ k m n δ₁ η₁)

/-- In the tube no sheet tends to the short orbit at early times. -/
private theorem irrational_and_isNonresonant (hT : Irrational T) :
    Irrational (F.short.rotation 0 * R.tube.period / (2 * Real.pi)) ∧ ∃ S,
      (1 < k → IsNonresonant R.tube.period (-F.short.rotation 0 * R.tube.period) S
        fun _ : Fin k => 0) ∧
      (1 < m → IsNonresonant R.tube.period (F.short.rotation 0 * R.tube.period) S R.sheet) := by
  have h1 : Irrational (F.short.rotation 0 * R.tube.period / (2 * Real.pi)) := by
    obtain ⟨j, hj⟩ := F.short_rotation
    have h1 : F.short.rotation 0 * R.tube.period / (2 * Real.pi) = T⁻¹ + j := by
      change F.short.rotation 0 * F.short.period / (2 * Real.pi) = T⁻¹ + j
      rw [hj, F.short_period]
      field_simp
    rw [h1]
    exact hT.inv.add_intCast j
  obtain ⟨S, hS⟩ := R.exists_isNonresonant
  refine ⟨h1, S, fun _ => ⟨1, 0, one_pos, ⟨∅, 0, rfl, fun _ _ _ _ => rfl, by simp⟩,
    fun i _ x _ j hj => h1.ne_rational j (i + 1) ?_⟩, fun _ => hS⟩
  simp only [Nat.min_zero, Nat.cast_zero, zero_mul, mul_zero] at hj
  push_cast
  rw [div_eq_div_iff (by positivity) (by positivity)]
  linear_combination hj

variable {R}

/-- **The functions that cut off the zeros** vanish before the barriers. -/
theorem AlignedField.SolvableSurface.HasRoom.tsupport_cutoff_subset {s : FineScale w d}
    (h : R.HasRoom s) (hμ : 0 < μ) (j : Fin g ⊕ Fin g) :
    tsupport (R.cutoff j) ⊆ N.handle j '' closedBall 0 (s.start + s.room + 2) := by
  intro y hy
  obtain ⟨p, hp, rfl⟩ := R.areCutoffs.tsupport_subset j hy
  rw [(h.isRayChart j).region_eq] at hp
  have hσ : (zeroSign j * zeroSign j : ℝ) = 1 := by
    rcases zeroSign_eq j with h | h <;> rw [h] <;> norm_num
  have h1 : zeroSign j * p.1 / μ ∈ Ioo (-1 / 4) (s.start + s.room + 3 / 2) :=
    ⟨(lt_div_iff₀' hμ).2 hp.1.1, (div_lt_iff₀' hμ).2 hp.1.2⟩
  have h2 : ‖p.2‖ / μ < 1 / 8 := (div_lt_iff₀' hμ).2 hp.2
  refine ⟨_, ?_, ((h.isRayChart j).toFun_eq p).symm⟩
  have h3 : ‖((zeroSign j * p.1 + p.2.re * Complex.I) / μ : ℂ)‖ ^ 2 +
      (zeroSign j * p.2.im / μ) ^ 2 = (zeroSign j * p.1 / μ) ^ 2 + (‖p.2‖ / μ) ^ 2 := by
    rw [← Complex.ofReal_mul, Complex.sq_norm, Complex.normSq_div, Complex.normSq_add_mul_I,
      Complex.normSq_ofReal, div_pow ‖p.2‖, Complex.sq_norm, Complex.normSq_apply]
    field_simp
    linear_combination p.2.im ^ 2 * hσ
  have h4 := s.hasLongRay.one_le
  have h5 := s.hasLongRay.nine_le
  rw [mem_closedBall_zero_iff, ← sq_le_sq₀ (norm_nonneg _) (by linarith), norm_spacePoint_sq, h3]
  have h6 : 0 ≤ ‖p.2‖ / μ := by positivity
  nlinarith [h1.1, h1.2]

end Room

variable {M S : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M]
  [BorelSpace M] [TopologicalSpace S] [ChartedSpace ℂ S] {g : ℕ}
  {o : Manifold.Orientation (𝓡 3) M} {ι : S → M} {a b : Fin g → Circle → S}
  {c : OpenPartialHomeomorph S ℂ} {T L : ℝ}

/-- **The lines near a solvable surface have wide strips**, if the pages and sheets of the surface
are an atlas of the strip. The functions `ψ` and `θ'` are chosen before the lines: the strip ends
where `ψ` is not zero, and the curve can be exchanged with others where `θ'` is not zero. -/
theorem AlignedField.SolvableSurface.exists_hasLine (hT : Irrational T) {f : ℂ → ℝ}
    (hf : IsProfile (1 / 2) f) :
    ∃ ε₂ η₀ : ℝ, lineBound M g ≤ ε₂ ∧ 0 < η₀ ∧ ∀ K > 0, ∃ C₀ : ℝ, 0 ≤ C₀ ∧
    ∀ {thin : Set (S × ℝ)} {w d : ℝ} {F : PlugField o ι a b c thin T L} {A : Set M} {H : Handle w d}
      {P : Fin g ⊕ Fin g → ℂ → S} {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ} {ε δ μ B : ℝ}
      {N : AlignedField F A H P ν ε δ μ B} {e : Fin 3 → (y : M) → TangentSpace (𝓡 3) y}
      {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
      {u : (y : M) → TangentSpace (𝓡 3) y} {G₁ G₂ : ExactField o} {k m n : ℕ} {δ₁ η₁ : ℝ}
      (R : N.SolvableSurface he u G₁ G₂ k m n δ₁ η₁), η₁ ≤ η₀ → 0 < μ → H.radius 0 < B →
      (∀ y ∈ F.short.image F.short.radius, ‖F.winding y‖ < 1 / 2) →
      (∀ j, ∀ y ∈ (N.handle j).target, 1 / 2 < ‖F.winding y‖) → (∀ y, u y ≠ 0) →
      ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
        (fun y => (⟨y, u y⟩ : TangentBundle (𝓡 3) M)) →
      -- the room on the rays
      ∀ {s : FineScale w d} {a' b' : ℝ}, s.handle.IsRaised H a' b' → 156 ≤ s.room → R.HasRoom s →
      ∀ {K₂ : ℝ}, R.still.IsInvertibleWith R.cutoff R.unit (fun _ : Unit => R.tube) (fun _ => k)
        (fun _ => k) (fun _ => m) R.σ R.weight R.test K₂ →
      -- where the curve can be exchanged with others
      ∀ {θ : M → ℝ} {x₀ r₀ : ℝ}, N.IsEdgeFunction x₀ (s.right + s.room / 4) r₀ θ →
      -- the columns
      ∀ {n' : ℕ} (i : Fin n' ↪ Fin n),
        (∀ l j, Disjoint (tsupport (R.test (i l))) (N.handle j).target) →
    ∃ (W O₁ : Set M) (ψ θ' : M → ℝ), IsOpen W ∧ R.still.carrier ⊆ W ∧
      (∀ p ∈ R.surface, p.2 ∈ W → ∃ j, ∃ r ∈ Icc 0 (s.start + s.room / 2 + 3 / 2),
        N.handle j (spacePoint (r, 0)) = p.2) ∧
      IsOpen O₁ ∧ closure (Prod.snd '' R.surface) ⊆ O₁ ∧ EqOn θ' θ O₁ ∧
      (∀ y, θ' y ≠ 0 → θ y ≠ 0) ∧ ContMDiff (𝓡 3) 𝓘(ℝ) ∞ θ' ∧
      (∀ y ∈ R.tube.image R.radius, θ' y = 0) ∧ (∀ y ∈ W, ψ y = 0 ∧ θ' y = 0) ∧
      (∀ y, ψ y ≠ 0 → ∃ j, ∃ p ∈ closedBall 0 (H.radius 0),
        p 0 ∈ Icc (s.start + 5 * s.room / 8 + 4) (s.right + 3 * s.room / 4 - 4) ∧
          N.handle j p = y) ∧
      -- the lines
      ∃ N₀ > 0, ∀ᶠ l in atTop, ∀ᶠ ε' in 𝓝[>] 0, ∀ᶠ S in atTop, ∀ᶠ r in 𝓝[>] 0,
      ∀ {ε₀ : ℝ} {x₁ x₂ z} (Λ : R.LineStart f ε₀ x₁ x₂ z), ε₀ ≤ ε₂ → Λ.l = l → Λ.ε' = ε' →
        Λ.S = S → Λ.r = r → N₀ * Λ.τ' ≤ 1 → ∃ d₀ ∈ Ioc 0 Λ.d, ∀ d₁ ∈ Ioc 0 d₀,
        (∀ t y, ‖Λ.σ t y‖ < d₁ → (Λ.foot (t, y)).2 ∉ W → y ∉ R.still.carrier) ∧
      -- the pages and sheets
      ∀ {O : Set M} {Z : StripSize g} {Z₁ : Set ℂ} {X₁ : EdgeSheets M g} {π₀ : ℝ × M → ℂ}
        {L₀ L₀' : ℝ × M → EuclideanSpace ℂ (Fin g) →L[ℝ] ℍ[ℝ]}
        {S₁ : ℝ × ℝ →ᵇ EuclideanSpace ℂ (Fin g) →L[ℝ] EuclideanSpace ℂ (Fin g)}
        {w₁ c₁ : Fin g → ℝ × ℝ →ᵇ ℝ} {k₀ : ℝ} {p' : Fin g → Bool → ℝ}, Z.K = K → Z.inner = K →
        Z.ends = C₀ → Z.r = 4 * μ → Z.ℓ ≤ 1 / 8 → 3 * (2 * K₂ + 1) ≤ Z.K₁ → IsClosed Z₁ →
      (∀ z ∈ Z₁, z.re ∈ Ioo (0 : ℝ) 1) →
      let Ω := simpleRegion (fun _ : Unit => R.tube) (fun _ => k) (fun _ => k) (fun _ => m) (S + l)
        r (1 / 2) \ {p | p.2 ∈ interior R.still.carrier}
      X₁.IsAtlas he u R.unit Ω Λ.σ Λ.P Λ.B d₁ Λ.foot K Z.r (4 * Z.ℓ) Z₁ Z.p Z.q' π₀ L₀ L₀' S₁ w₁
        c₁ →
      R.still.HasStripParts R.cutoff (fun _ : Unit => R.tube) (fun _ => k) (fun _ => k) (fun _ => m)
        O W S r Λ.σ Z.r (4 * Z.ℓ) Z₁ Z.q Z.q' π₀ X₁ →
      (∃ (D : Fin g → Set ℝ) (w' c' : Fin g → ℝ × ℝ →ᵇ ℝ), ∀ j,
        IsSlowWall K Z.κ Z.r Z.α Z.β (D j) (w₁ j) (w' j) (c₁ j) (c' j) ∧
          IsHighWall Z.r Z.α Z.β (D j) (w₁ j) (Z.q j) (Z.q' j)) →
      HasBarriers Z.r Z.α Z.β Z.h w₁ c₁ Z.p Z.q Z.q' → ‖S₁‖ ≤ Z.A →
      (∃ k ≤ 1, ∃ w : SquarePaths (IntervalFunctions g 0 1) →L[ℝ] Fin k → ℝ, ‖w‖ ≤ Z.A ∧
        let T := clockOperator (timeGreen (intervalInverse 0 1)) (pageStripTerm 0 1 S₁) w
        T.IsInvertible ∧ ∀ x, ‖x‖ ≤ Z.A * ‖T x‖) →
      -- the ends of the strip
      0 < k₀ → X₁.HasRays he u R.unit Λ.σ Λ.P Λ.B d₁ Λ.foot 4 Z.r (4 * Z.ℓ) k₀ Z.p₁ p' Z.q'
        {y | ∃ j, ∃ r : ℝ, |r - (s.start + 5 * s.room / 8)| ≤ 4 ∧
          N.handle j (spacePoint (r, 0)) = y} ψ θ' →
      (∀ i x t, (x ∈ Icc (Z.q' i false) (p' i false) →
          w₁ i (x, t) = w₁ i (x, 0) ∧ Z.r⁻¹ ≤ w₁ i (x, t) ∧ c₁ i (x, t) = 0) ∧
        (x ∈ Icc (p' i true) (Z.q' i true) →
          w₁ i (x, t) = w₁ i (x, 0) ∧ Z.r⁻¹ ≤ -w₁ i (x, t) ∧ c₁ i (x, t) = 0)) →
      (∀ i, Z.q' i false ≤ Z.p₁ i false ∧ Z.p₁ i false + Z.r ≤ p' i false ∧
        p' i false ≤ Z.p i false ∧ Z.p i true ≤ p' i true ∧ p' i true + Z.r ≤ Z.p₁ i true ∧
        Z.p₁ i true ≤ Z.q' i true) →
      (∀ l, tsupport (R.test (i l)) ⊆ O) →
        ∃ X : WideCurve M g, X.v = R.unit ∧ X.Ω = Ω ∧ X.σ = Λ.σ ∧ X.P = Λ.P ∧ X.B = Λ.B ∧
          X.d = d₁ ∧ X.foot = Λ.foot ∧ X.μ = R.length ∧ X.Z = Z₁ ∧ X.S = S₁ ∧ X.m = w₁ ∧
          X.c = c₁ ∧ X₁.IsJoined Z.r (4 * Z.ℓ) Z.q' π₀ L₀ L₀' X.π X.L X.L' ∧
          let G l ρ := unitMode he u R.unit (1 / 2) f Λ.σ d₁ Λ.foot
            (clockNormal he u R.unit Λ.σ (R.weight (i l)) (R.test (i l))) ρ
          Λ.HasClass Z θ' G X ∧ X.HasLine he u Z f (fun _ => θ') G
            (fun _ l => clockField he (R.weight l) (R.test l)) Λ.A Λ.φ fun ρ => z (ρ ^ 2) := by
  obtain ⟨η₀, -, hη₀, H⟩ := (StillSet.HasSurface.eventually_exists_hasLine (Y := M)
    (Fin g ⊕ Fin g) g (Λ := 4) (by norm_num)).choose_spec
  refine ⟨lineBound M g, η₀ / 2, le_rfl, half_pos hη₀, fun K hK => ?_⟩
  obtain ⟨C₀, hC₀, H⟩ := H K hK
  refine ⟨C₀, hC₀, ?_⟩
  intro thin w d F A Hd P ν ε δ μ B N e he u G₁ G₂ k m n δ₁ η₁ R hη₁ hμ hB hF hN hu0 hu s a' b' hs
    hroom hR K₂ hI θ x₀ r₀ hθ n' i hi
  obtain ⟨W, O₁, ψ, θ', hW, hStW, hWs, hO₁, hsO, hψ, hψs, hθ1, hθ2, hθ3, hθ4, hWψ⟩ :=
    hR.exists_functions hs hroom hμ hB (η₀ := η₀) (by linarith) hθ
  have hwind (y : M) (hy : y ∈ R.tube.image R.radius) : ‖F.winding y‖ < 1 / 2 :=
    hF y (image_mono (fun p hp => lt_of_lt_of_le hp R.radius_le) hy)
  have hθt (y : M) (hy : y ∈ R.tube.image R.radius) : θ' y = 0 :=
    by_contra fun h => hθ3 y h (hθ.short_eq (hwind y hy).le)
  refine ⟨W, O₁, fun y => ∑ j, ψ j y, θ', hW, hStW, hWs, hO₁, hsO, hθ4, hθ3, hθ1, hθt, hWψ, hψs, ?_⟩
  have hχ : R.still.AreCutoffs η₀ R.cutoff := { R.areCutoffs with
    exists_slow := fun j => by
      obtain ⟨Λ, hΛ, c, hc, h1⟩ := R.areCutoffs.exists_slow j
      exact ⟨Λ, hΛ, c, hc, fun p hp hpj => ⟨(h1 p hp hpj).1, fun h2 h3 i =>
        ((h1 p hp hpj).2 h2 h3 i).trans (by gcongr; linarith)⟩⟩ }
  have hl := s.hasLongRay
  have hl₁ := hl.one_le
  have hl₂ := hl.add_le
  have hl₃ := hl.lt
  have hsource (j : Fin g ⊕ Fin g) : (N.handle j).source = ball 0 B := (N.isScaled j).source_eq
  have hrad : s.right + s.room + 1 ≤ Hd.radius 0 := by
    have h1 := Hd.tubeLength_le_core.trans (Hd.le_radius 0 le_rfl)
    have h2 := hl.add_le_tubeLength
    rw [← hs.tubeLength_eq] at h2
    linarith
  have hχN (j : Fin g ⊕ Fin g) : tsupport (R.cutoff j) ⊆ (N.handle j).target := by
    rintro y hy
    obtain ⟨p, hp, rfl⟩ := hR.tsupport_cutoff_subset hμ j hy
    exact (N.handle j).map_source (hsource j ▸ closedBall_subset_ball (by linarith) hp)
  have hcut (y : M) (hy : θ' y ≠ 0) (j : Fin g ⊕ Fin g) : R.cutoff j y = 0 := by
    by_contra h1
    obtain ⟨p, hp, rfl⟩ := hR.tsupport_cutoff_subset hμ j (subset_tsupport _ h1)
    exact hθ3 _ hy (hθ.ball_eq (closedBall_subset_closedBall (by linarith) hp))
  have htube (y : M) (hy : y ∈ R.tube.image R.radius) : ∑ j, ψ j y = 0 ∧ θ' y = 0 := by
    refine ⟨by_contra fun h2 => ?_, hθt y hy⟩
    obtain ⟨j, p, hp, -, rfl⟩ := hψs y h2
    exact (hN j _ ((N.handle j).map_source (hsource j ▸ closedBall_subset_ball hB hp))).not_gt
      (hwind _ hy)
  obtain ⟨hirr, S₃, hS₃⟩ := irrational_and_isNonresonant R hT
  obtain ⟨N₀, hN₀, H⟩ := H hu0 hu hχ R.hasSurface hf (fun _ _ => hirr) ⟨S₃, fun _ => hS₃⟩ hI
    (fun i => ⟨R.contDiff_weight i, R.hasCompactSupport_weight i, R.contMDiff_test i⟩) hψ hθ1 hθ2
    (fun _ => htube) hcut
  refine ⟨N₀, hN₀, ?_⟩
  filter_upwards [H] with l H
  filter_upwards [H] with ε' H
  filter_upwards [H] with S H
  filter_upwards [H] with r H
  intro ε₀ x₁ x₂ z Λ hε h1 h2 h3 h4 hτ
  let S₂ : Set M := {y | ∃ j, ∃ r : ℝ, |r - (s.start + 5 * s.room / 8)| ≤ 4 ∧
    N.handle j (spacePoint (r, 0)) = y}
  have hr {r : ℝ} (hr : |r - (s.start + 5 * s.room / 8)| ≤ 4) :
      r ∈ Icc 0 (s.start + 3 * s.room / 4 + 5 / 4) := by
    obtain ⟨h5, h6⟩ := abs_le.1 hr
    exact ⟨by linarith, by linarith⟩
  have hrB {r : ℝ} (hr : r ∈ Icc 0 (s.start + 3 * s.room / 4 + 5 / 4)) : |r| < B := by
    rw [abs_of_nonneg hr.1]
    linarith [hr.2]
  have hS₂ : IsClosed S₂ := by
    have h5 : S₂ = ⋃ j, (fun r : ℝ => N.handle j (spacePoint (r, 0))) ''
        closedBall (s.start + 5 * s.room / 8) 4 := by
      ext y
      simp [S₂, Real.dist_eq]
    rw [h5]
    exact isClosed_iUnion_of_finite fun j =>
      ((isCompact_closedBall _ _).image_of_continuousOn fun r h6 =>
        (N.continuousAt_axis j (hrB (hr (mem_closedBall.1 h6)))).continuousWithinAt).isClosed
  have hS₂χ : ∀ y ∈ S₂, ∀ᶠ z in 𝓝 y, ∑ j, R.cutoff j z = 1 := by
    rintro _ ⟨j, r, h5, rfl⟩
    filter_upwards [hR.cutoff_eq_one j r (hr h5), (N.handle j).open_target.mem_nhds
      ((N.handle j).map_source (N.axis_mem_source j (hrB (hr h5))))] with z h6 h7
    rw [Finset.sum_eq_single j (fun i _ hij => ?_) (by simp), h6]
    by_contra h8
    exact (disjoint_left.1 (N.disjoint hij) (.inl (hχN i (subset_tsupport _ h8))) (.inl h7)).elim
  obtain ⟨d₀, hd₀, h5⟩ := Λ.exists_forall_narrow (i := i) hS₂ hS₂χ
    fun l j => (hi l j).mono_right (hχN j)
  obtain ⟨d₂, hd₂, h6⟩ := Λ.isCurveSetting.exists_forall_mem Λ.isTransverseSection
    hW.isClosed_compl R.still.isClosed_carrier.isOpen_compl (compl_subset_compl.2 hStW)
  refine ⟨min d₀ d₂, ⟨lt_min hd₀.1 hd₂.1, (min_le_left _ _).trans hd₀.2⟩, fun d₁ hd₁ =>
    ⟨fun t y hy => h6 t y (hy.trans_le (hd₁.2.trans (min_le_right _ _))), ?_⟩⟩
  have hd₃ : d₁ ∈ Ioc 0 Λ.d := ⟨hd₁.1, (hd₁.2.trans (min_le_right _ _)).trans hd₂.2⟩
  obtain ⟨h5, h6⟩ := h5 d₁ ⟨hd₁.1, hd₁.2.trans (min_le_left _ _)⟩
  intro O Z Z₁ X₁ π₀ L₀ L₀' S₁ w₁ c₁ k₀ p' hZK hZi hZe hZr hZℓ hK₁ hZ₁ hZ₁' Ω hX₁ hp hw hb hA hclock
    hk₀ hrays hwall hnum hO
  subst hZK
  exact H (Λ.narrow hd₃) hε h1 h2 h3 h4 hτ hZr rfl hZi hZe hZℓ hK₁ hZ₁ hZ₁' hX₁ hp hw hb hA hclock
    hk₀ hrays h5 (fun y hy => hWψ y hy) hwall hnum i hO (fun l ρ t y hy => h6 l _ ρ t y hy)

end SeibergWitten.HeegaardPlug
