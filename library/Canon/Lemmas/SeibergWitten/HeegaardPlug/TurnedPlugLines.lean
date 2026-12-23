/-
Lines at rest in a plug, with the functions on the wide strip in other frames.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.ExchangeScale
import Canon.Lemmas.SeibergWitten.HeegaardPlug.PlugLines
import Canon.Lemmas.SeibergWitten.VortexSurface.EndClocks

/-!
# Turned lines in a plug

The functions on the wide strip of a line at rest in a plug may be written in other frames, which
are the identity behind the edges. Then the line has the same explicit pairs and the same exact
solutions, and near the rays of the handles nothing changes.

## Main results

* `SeibergWitten.HeegaardPlug.AlignedField.IsRayCurve.turned`: the curve near the rays.
* `SeibergWitten.HeegaardPlug.AlignedField.PlugLine.IsStill.exists_turned`: **turned lines** at
  rest.
-/

open Complex FloerAnalysis FloerAnalysis.Orientation Manifold Metric FurtherProofs.InstantonKnot
open FurtherProofs.MonopoleKnot SeibergWitten.VortexEnd SeibergWitten.VortexSurface Set
open scoped BoundedContinuousFunction ContDiff Manifold Matrix Quaternion

noncomputable section

set_option maxSynthPendingDepth 3

namespace SeibergWitten.VortexSurface

variable {Y : Type*} {g : ℕ} {l : ℝ → (Fin g → ℂ) →L[ℝ] (Fin g → ℂ)} {X : WideCurve Y g}
  {Z : StripSize g}

/-- Complex linear frames. -/
private theorem onHermitian_smul_I {A : (Fin g → ℂ) →L[ℝ] (Fin g → ℂ)}
    (h : Commute A (Gauge.mulI g)) (b : EuclideanSpace ℂ (Fin g)) :
    onHermitian A (I • b) = I • onHermitian A b :=
  congrArg (hermitian g) (DFunLike.congr_fun h ((hermitian g).symm b))

private theorem commute_deriv (hl : IsUnitaryFrame l) (s : ℝ) :
    Commute (deriv l s) (Gauge.mulI g) := by
  have h1 := (hl.contDiff.differentiable (by simp) s).hasDerivAt
  refine (h1.mul_const (Gauge.mulI g)).unique ?_
  rw [show (fun s => l s * Gauge.mulI g) = fun s => Gauge.mulI g * l s from
    funext fun s => hl.commute s]
  exact h1.const_mul (Gauge.mulI g)

/-- Potentials in other frames are complex linear where the first ones are so. -/
private theorem potential_smul_I (hl : IsUnitaryFrame l) {x t : ℝ}
    (h : ∀ b : EuclideanSpace ℂ (Fin g), X.S (x, t) (I • b) = I • X.S (x, t) b)
    (b : EuclideanSpace ℂ (Fin g)) :
    (X.turned l).S (x, t) (I • b) = I • (X.turned l).S (x, t) b := by
  have h1 (b : EuclideanSpace ℂ (Fin g)) : onHermitian (l x) ((X.turned l).S (x, t) b) =
      X.S (x, t) (onHermitian (l x) b) - I • onHermitian (deriv l x) b :=
    DFunLike.congr_fun (WideCurve.isFramePotential_turned hl X x t) b
  have h2 : Function.Injective (onHermitian (l x)) := fun a b h => by
    have h3 := congrArg (onHermitian (Ring.inverse (l x))) h
    rwa [← ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.comp_apply, ← onHermitian_mul,
      Ring.inverse_mul_cancel _ (hl.isUnit x), onHermitian_one] at h3
  refine h2 ?_
  rw [onHermitian_smul_I (hl.commute x), h1, h1, onHermitian_smul_I (hl.commute x), h,
    onHermitian_smul_I (commute_deriv hl x), smul_sub]

/-- If the values of a function on the strip are not zero at a point, then neither are those of one
of its components. -/
private theorem exists_single_ne_zero {p : ℝ × Y} {b : EuclideanSpace ℂ (Fin g)}
    (h : X.L p b ≠ 0 ∨ X.L' p b ≠ 0) : ∃ j, X.L p (.single j (b j)) ≠ 0 ∨
      X.L' p (.single j (b j)) ≠ 0 := by
  by_contra! H
  have h1 : b = ∑ j, EuclideanSpace.single j (b j) := by
    ext j
    simp
  rw [h1, map_sum, map_sum, Finset.sum_eq_zero fun j _ => (H j).1,
    Finset.sum_eq_zero fun j _ => (H j).2] at h
  simp at h

/-- Turned curves are over the strip at the same points. -/
theorem WideCurve.IsOverStrip.of_turned (hl : IsUnitaryFrame l)
    (hq : ∀ i, Z.q' i false - Z.r < 0 ∧ 1 < Z.q' i true + Z.r) {p : ℝ × Y}
    (h : (X.turned l).IsOverStrip Z p) : X.IsOverStrip Z p := by
  obtain ⟨i, b, hp, h⟩ := h
  by_cases hx : (X.π p).re ∈ Icc (0 : ℝ) 1
  · obtain ⟨j, h1⟩ := exists_single_ne_zero (X := X) (p := p)
      (b := onHermitian (l (X.π p).re) (.single i b)) h
    exact ⟨j, _, ⟨notMem_empty _, by linarith [hx.1, hq j], by linarith [hx.2, hq j]⟩, h1⟩
  · refine ⟨i, b, hp, ?_⟩
    change X.L p (onHermitian (l (X.π p).re) _) ≠ 0 ∨ X.L' p (onHermitian (l (X.π p).re) _) ≠ 0 at h
    rwa [hl.eq_one hx, onHermitian_one] at h

end SeibergWitten.VortexSurface

namespace SeibergWitten.HeegaardPlug

variable {M : Type} {S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [TopologicalSpace S] [ChartedSpace ℂ S] {g : ℕ} {w d : ℝ}
  {o : Manifold.Orientation (𝓡 3) M} {ι : S → M} {a b : Fin g → Circle → S}
  {c : OpenPartialHomeomorph S ℂ} {T L : ℝ} {thin : Set (S × ℝ)} {F : PlugField o ι a b c thin T L}
  {A : Set M} {H : Handle w d} {P : Fin g ⊕ Fin g → ℂ → S} {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ}
  {ε δ μ B : ℝ} {N : AlignedField F A H P ν ε δ μ B} {s : FineScale w d} {Z : StripSize g}
  {e : Fin 3 → (y : M) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : M) → TangentSpace (𝓡 3) y} {l : ℝ → (Fin g → ℂ) →L[ℝ] (Fin g → ℂ)} {X : WideCurve M g}

/-- The points of the exchange are behind the edges. -/
theorem AlignedField.IsExchangeScale.rayPlace_neg (h : N.IsExchangeScale s Z) {r : ℝ}
    (hr : r < s.right + s.room) (j : Fin g ⊕ Fin g) : N.rayPlace s r j < 0 := by
  have h0 : 0 < (1 - 2 * ε) / μ := div_pos (by linarith [h.ε_mem.2]) h.μ_pos
  rw [h.rayPlace_eq j hr.le, ← lt_neg_iff_add_neg', div_lt_iff₀ h0]
  linarith [h.room_le]

/-- The strip contains the pages. -/
private theorem AlignedField.IsExchangeScale.edges (h : N.IsExchangeScale s Z) :
    Z.α < 0 ∧ 1 < Z.β := by
  have h1 : 0 ≤ ∑ j, |N.rayPlace s s.strip j| := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have h2 := h.isStripSize.α_eq
  have h3 := h.μ_pos
  exact ⟨by linarith, by linarith [h.isStripSize.β_eq]⟩

/-- **Over the rays of the handles a turned curve is explicit**, too. -/
theorem AlignedField.IsRayCurve.turned (h : N.IsRayCurve s Z he u X) (hZ : N.IsExchangeScale s Z)
    (hl : IsUnitaryFrame l) (hq : ∀ i, Z.q' i false - Z.r < 0 ∧ 1 < Z.q' i true + Z.r) :
    N.IsRayCurve s Z he u (X.turned l) where
  potential_smul hx t b := potential_smul_I hl (h.potential_smul hx t) b
  lift_smul {t y} h0 {i} hi b := by
    have h1 : onHermitian (l (X.π (t, y)).re) (I • b) = I • onHermitian (l (X.π (t, y)).re) b :=
      onHermitian_smul_I (hl.commute _) b
    obtain ⟨h2, h3⟩ := h.lift_smul h0 hi (onHermitian (l (X.π (t, y)).re) b)
    exact ⟨(congrArg (X.L (t, y)) h1).trans h2, (congrArg (X.L' (t, y)) h1).trans h3⟩
  wall_le := h.wall_le
  wall_eq := h.wall_eq
  cases {t y} h0 {i} hi hb := by
    by_cases hx : (X.π (t, y)).re ∈ Icc (0 : ℝ) 1
    · obtain ⟨b, hb⟩ := hb
      obtain ⟨j, h1⟩ := exists_single_ne_zero (X := X) (p := (t, y))
        (b := onHermitian (l (X.π (t, y)).re) (.single i b)) hb
      have hij (j) : X.π (t, y) ∈ stripPart Z.r ∅ Z.q' j :=
        ⟨notMem_empty _, by linarith [hx.1, hq j], by linarith [hx.2, hq j]⟩
      have h2 {r : ℝ} (hr : r < s.right + s.room) (i : Fin g) :
          edgePlaces (N.rayPlace s r) i false < 0 ∧ 1 < edgePlaces (N.rayPlace s r) i true := by
        simp only [edgePlaces, if_true, Bool.false_eq_true, if_false]
        exact ⟨hZ.rayPlace_neg hr _, by linarith [hZ.rayPlace_neg hr (.inl i)]⟩
      obtain ⟨e, r, hr, rfl⟩ | ⟨h3, -⟩ := h.cases h0 (hij j) ⟨_, h1⟩
      · have h4 := (h.ray j e hr t).2.1
        rw [h4] at hx
        cases e
        · exact absurd hx.1 (h2 hr.2 j).1.not_ge
        · exact absurd hx.2 (h2 hr.2 j).2.not_ge
      · have h4 := h2 (r := s.right + 3 / 4 * s.room) (by linarith [s.nine_le_room]) i
        exact .inr ⟨h3, h4.1.le.trans hx.1, hx.2.trans h4.2.le⟩
    · refine h.cases h0 hi (hb.imp fun b hb => ?_)
      change X.L (t, y) (onHermitian (l (X.π (t, y)).re) _) ≠ 0 ∨
        X.L' (t, y) (onHermitian (l (X.π (t, y)).re) _) ≠ 0 at hb
      rwa [hl.eq_one hx, onHermitian_one] at hb
  ray i e {r} hr t := by
    obtain ⟨h1, h2, h3⟩ := h.ray i e hr t
    refine ⟨h1, h2, fun b => ?_⟩
    have h4 : (X.π (t, N.handle (edgeHandle i e) (spacePoint (r, 0)))).re ∉ Icc (0 : ℝ) 1 := by
      rw [h2]
      cases e
      · exact fun h => (hZ.rayPlace_neg hr.2 (.inr i)).not_ge h.1
      · exact fun h => by
          linarith [hZ.rayPlace_neg hr.2 (.inl i), show 1 - N.rayPlace s r (.inl i) ≤ 1 from h.2]
    have h5 := h3 b
    change N.IsRayLift (edgeHandle i e) r X.σ X.v t (b i) (X.L _ (onHermitian (l (X.π _).re) b))
      (X.L' _ (onHermitian (l (X.π _).re) b))
    rwa [hl.eq_one h4, onHermitian_one]


variable [T2Space M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M] {f : ℂ → ℝ}

/-- The places of the barriers. -/
private theorem AlignedField.PlugLine.barrier_mem (Λ : N.PlugLine s Z f he u) (i : Fin g) :
    Z.q' i false ≤ Z.q i false ∧ Z.q i false < 0 ∧ 1 < Z.q i true ∧ Z.q i true ≤ Z.q' i true := by
  obtain ⟨-, h1, h2, h3⟩ := Λ.hasLine.isWide.hasBarriers.left i
  obtain ⟨h4, h5, h6, -⟩ := Λ.hasLine.isWide.hasBarriers.right i
  exact ⟨h1, h2.trans_le h3, h4.trans_lt h5, h6⟩

/-- The equations on the strip do not move in other frames. -/
private theorem AlignedField.PlugLine.IsStill.stripTerm_turned_eq {Λ : N.PlugLine s Z f he u}
    (h : Λ.IsStill) (hZ : N.IsExchangeScale s Z) (hl : IsUnitaryFrame l) (t : ℝ) :
    (Λ.curve.turned l).stripTerm Z t = (Λ.curve.turned l).stripTerm Z 0 := by
  obtain ⟨hα, hβ⟩ := hZ.edges
  have h0 := hl.isInnerFrame hα.le hβ.le
  obtain ⟨k, c, hk⟩ := h0.exists_isFrameTurn (hα.trans (one_pos.trans hβ))
  obtain ⟨e, he⟩ := (h0.isTurn (by linarith) hk one_pos).isInvertible
  have h1 (t : ℝ) := WideCurve.comp_stripTerm_turned (X := Λ.curve) hl (fun j s hs t => by
    obtain ⟨_, _, _, h2⟩ := Λ.hasLine.isWide.exists_isSlowWall
    exact ((h2 j).1.isThinWall t).page hs) (by linarith) hk t
  have h2 := (h1 t).trans (h.stripTerm_eq t ▸ (h1 0).symm)
  rw [← he] at h2
  exact ContinuousLinearMap.ext fun f => e.injective (DFunLike.congr_fun h2 f)

variable {e' : Fin 3 → (y : M) → TangentSpace (𝓡 3) y}
  {he' : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e' univ}
  {u' : (y : M) → TangentSpace (𝓡 3) y} {m n : ℕ} {f' : ℂ → ℝ} {θ : ℝ → M → ℝ}
  {G : Fin m → ℝ → ℝ → M → SpinorPair} {W : ℝ → Fin n → ℝ → M → SpinorPair}
  {A' φ : ℝ → ℝ → M → ℍ[ℝ]} {z : ℝ → ℝ → MonopoleFloer.Field M} {ς : ℝ} {X X₀ : WideCurve M g}

/-- The potential of a line at rest in other frames, if another line `X` has this end. -/
private theorem AlignedField.PlugLine.IsStill.exists_clock_turned {Λ : N.PlugLine s Z f he u}
    (h : Λ.IsStill) (hZ : N.IsExchangeScale s Z) (hl : IsUnitaryFrame l)
    (hX : X.HasLine he' u' Z f' θ G W A' φ z) (hς : ς = -1 ∨ ς = 1) (hX₀ : X.IsEnd he' u' Z ς X₀)
    (hR : X₀.HasSameEnd he' u' Z (Λ.curve.turned l)) : ‖(Λ.curve.turned l).S‖ ≤ Z.A ∧
      ∃ k ≤ 1, ∃ w : SquarePaths (IntervalFunctions g 0 1) →L[ℝ] Fin k → ℝ, ‖w‖ ≤ Z.A ∧
        let S := pageStripTerm 0 1 (Λ.curve.turned l).S
        let T := clockOperator (timeGreen (intervalInverse 0 1)) S w
        T.IsInvertible ∧ ∀ x, ‖x‖ ≤ Z.A * ‖T x‖ := by
  obtain ⟨hα, hβ⟩ := hZ.edges
  refine hX.exists_clock_end hς hX₀ hR (Icc_subset_Icc hα.le hβ.le) (h.stripTerm_turned_eq hZ hl)
    (fun x hx t => ?_) fun y => ?_
  · have h1 := WideCurve.isFramePotential_turned hl Λ.curve x t
    have h2 : deriv l x = 0 := by
      refine (Filter.EventuallyEq.deriv_eq (f := fun _ => 1) ?_).trans (deriv_const x _)
      filter_upwards [isClosed_Icc.isOpen_compl.mem_nhds hx] with x hx
      exact hl.eq_one hx
    have h3 : (Λ.curve.turned l).S (x, t) = Λ.curve.S (x, t) := by
      rw [h2, hl.eq_one hx, onHermitian_one] at h1
      simpa using h1
    rw [h3]
    exact (Λ.curve.S.norm_coe_le_norm _).trans Λ.hasLine.isWide.norm_le
  · obtain ⟨C, -, hC⟩ := WideCurve.exists_clock_turned hl
    obtain ⟨k, -, w, -, ⟨T, hT⟩, -⟩ := hC Λ.curve Z.A _ le_rfl Λ.hasLine.exists_clock
    exact ⟨T.symm (y, 0), congrArg Prod.fst ((DFunLike.congr_fun hT _).symm.trans
      (T.apply_symm_apply (y, 0)))⟩

/-- **A line at rest with the functions on its strip in the frames `l`**, if the end of some other
line `X` has these functions. -/
theorem AlignedField.PlugLine.IsStill.exists_turned {Λ : N.PlugLine s Z f he u} (h : Λ.IsStill)
    (hZ : N.IsExchangeScale s Z) (hl : IsUnitaryFrame l) (hX : X.HasLine he' u' Z f' θ G W A' φ z)
    (hς : ς = -1 ∨ ς = 1) (hX₀ : X.IsEnd he' u' Z ς X₀)
    (hR : X₀.HasSameEnd he' u' Z (Λ.curve.turned l)) : ∃ Λ' : N.PlugLine s Z f he u, Λ'.IsStill ∧
      Λ'.curve = Λ.curve.turned l ∧ Λ'.start.A = Λ.start.A ∧ Λ'.start.φ = Λ.start.φ ∧
        Λ'.monopole = Λ.monopole ∧ Λ'.turn = Λ.turn ∧ Λ'.base = Λ.base := by
  obtain ⟨hS, hT⟩ := h.exists_clock_turned hZ hl hX hς hX₀ hR
  have hq (i) : Z.q' i false - Z.r < 0 ∧ 1 < Z.q' i true + Z.r := by
    obtain ⟨h1, h2, h3, h4⟩ := Λ.barrier_mem i
    exact ⟨by linarith [Z.r_pos], by linarith [Z.r_pos]⟩
  let Λ' : N.PlugLine s Z f he u := { Λ with
    curve := Λ.curve.turned l
    notMem_carrier := fun hσ h => Λ.notMem_carrier hσ (h.of_turned hl hq)
    isRayCurve := Λ.isRayCurve.turned hZ hl hq
    mem_tube := fun j _ hp _ hσ h hc => Λ.mem_tube j hp hσ (h.of_turned hl hq) hc
    hasClass := by
      obtain ⟨ε₁, Z₀, c, h1, h2, h3, h4⟩ := Λ.hasClass
      refine ⟨ε₁, Z₀, c, h1.turned hl fun j x hx => ?_, h2.turned hl fun j x hx => ?_, h3, h4⟩
      all_goals obtain ⟨h5, h6, h7, h8⟩ := Λ.barrier_mem j
      · exact ⟨h6.trans_le hx.1, hx.2.trans_lt h7⟩
      · exact ⟨(h5.trans h6.le).trans hx.1, hx.2.trans (h7.le.trans h8)⟩
    hasLine := Λ.hasLine.turned hl hS hT }
  exact ⟨Λ', { h with isStatic := h.isStatic.turned, stripTerm_eq := h.stripTerm_turned_eq hZ hl },
    rfl, rfl, rfl, rfl, rfl, rfl⟩

end SeibergWitten.HeegaardPlug
