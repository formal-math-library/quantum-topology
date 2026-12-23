/-
Barriers change little across an aligned field.
-/
import Canon.Lemmas.Manifold.LocalDiffeomorphMapNhds
import Canon.Lemmas.SeibergWitten.HeegaardPlug.BarrierGrowth
import Canon.Lemmas.SeibergWitten.HeegaardPlug.BarrierOuter
import Canon.Lemmas.SeibergWitten.HeegaardPlug.FlatBarriers

/-!
# Barriers and the aligned field

A function that is given by barriers in the flat balls about the zeros grows along the aligned
field. We show that it changes little across the field on the lines near the curves, in the handles,
and off the set where the metric can be changed.

## Main definition

* `SeibergWitten.HeegaardPlug.AlignedField.HasFlatBarrier`: barriers that fit to the field.

## Main results

* `SeibergWitten.HeegaardPlug.AlignedField.HasFlatBarrier.isPositiveAt_line`
* `SeibergWitten.HeegaardPlug.AlignedField.HasFlatBarrier.isPositiveAt_handle`
* `SeibergWitten.HeegaardPlug.AlignedField.HasFlatBarrier.dotProduct_pos`
* `SeibergWitten.HeegaardPlug.AlignedField.HasFlatBarrier.lt_of_notMem_interior`
-/

open Complex Filter Manifold Metric Set Topology
open SeibergWitten.MovingPath
open scoped ContDiff Manifold Matrix Real

noncomputable section

namespace SeibergWitten.HeegaardPlug

/-- Smaller sets of coordinates. -/
theorem lineDomain_mono {δ δ' μ s s' t t' : ℝ} (hδ : δ ≤ δ') (hs : t ≤ s) (hs' : s' ≤ t') :
    lineDomain δ μ s s' ⊆ lineDomain δ' μ t t' := fun _ hp =>
  ⟨⟨hs.trans_lt hp.1.1, hp.1.2.trans_le hs'⟩,
    hp.2.trans_le (mul_le_mul_of_nonneg_right hδ (Real.exp_pos _).le)⟩

namespace AlignedField

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [TopologicalSpace S] [ChartedSpace ℂ S] {g : ℕ}
  {o : Manifold.Orientation (𝓡 3) M} {ι : S → M} {a b : Fin g → Circle → S}
  {c : OpenPartialHomeomorph S ℂ} {thin : Set (S × ℝ)} {T L w d : ℝ}
  {F : PlugField o ι a b c thin T L} {A : Set M} {H : Handle w d}
  {P : Fin g ⊕ Fin g → ℂ → S} {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ} {ε δ μ B : ℝ}
  {N : AlignedField F A H P ν ε δ μ B} {ρ r r₀ s B' k : ℝ}
  {φ : Fin g ⊕ Fin g → OpenPartialHomeomorph (ℂ × ℝ) M} {t : Fin g ⊕ Fin g → ℂ × ℝ → ℝ}
  {e : ℝ → ℝ} {m : Fin g ⊕ Fin g → ℝ → ℝ} {G : EuclideanSpace ℝ (Fin 3) → ℝ}
  {u : Fin g ⊕ Fin g → ℂ × ℝ → ℝ} {f : M → ℝ} {j : Fin g ⊕ Fin g}

/-- The lines behind the pages run through smaller balls. -/
theorem HasFlatLines.exists_norm_sq_le (hN : N.HasFlatLines ρ r φ) (hρ : 0 < ρ) (hw : 0 < w)
    (hr : r ^ 2 + (w * r / (π * ρ ^ 2)) ^ 2 ≤ r₀ ^ 2) {p : ℂ × ℝ}
    (hp : p ∈ lineDomain δ μ (-δ) (N.delay j)) :
    ∃ q : ℂ × ℝ, ‖q.1‖ ^ 2 + q.2 ^ 2 ≤ r₀ ^ 2 ∧ φ j q = N.line j p := by
  have hσ : zeroSign j * zeroSign j = 1 := by cases j <;> simp [zeroSign]
  obtain ⟨R, hR, hpR, h1, -⟩ := hN j p hp
  refine ⟨_, le_trans ?_ hr, h1.symm⟩
  have hr0 : 0 < r := hR.1.trans_le hR.2
  have h2 : ‖(flatPoint (zeroSign j) ρ w R p.1).1‖ = R := norm_flatPoint_fst ρ hR.1.le p.1
  have h3 : (flatPoint (zeroSign j) ρ w R p.1).2 ^ 2 =
      (w * (|p.1.im| / R ^ 2) / (π * ρ ^ 2)) ^ 2 := by
    change (zeroSign j * w * p.1.im / (π * ρ ^ 2 * R ^ 2)) ^ 2 = _
    rw [div_pow, div_pow, mul_pow, mul_pow, mul_pow w, div_pow, sq_abs, sq (zeroSign j), hσ]
    field_simp
  have h4 : |p.1.im| / R ^ 2 ≤ r := (div_le_iff₀ (pow_pos hR.1 2)).2 hpR.le
  rw [h2, h3]
  refine add_le_add (pow_le_pow_left₀ hR.1.le hR.2 2) ?_
  gcongr

/-- The lines behind the pages fill open sets. -/
theorem isOpen_image_line (N : AlignedField F A H P ν ε δ μ B) (j : Fin g ⊕ Fin g)
    {D : Set (ℂ × ℝ)} (hD : IsOpen D) (h : D ⊆ lineDomain δ μ (-δ) (N.delay j)) :
    IsOpen (N.line j '' D) := by
  rw [isOpen_iff_mem_nhds]
  rintro _ ⟨p, hp, rfl⟩
  have hσ : -(zeroSign j : ℝ) ≠ 0 := by cases j <;> simp [zeroSign]
  rw [← ((N.isLineStrip j).isLocalDiffeomorphAt hσ (h hp)).map_nhds_eq']
  exact image_mem_map (hD.mem_nhds hp)

/-- The barriers `u j` in the flat balls `φ j` of the exact field `F₀` fit to the aligned field `N`:
the lines behind the pages and the handles lie in smaller balls, `t j` is the time behind the edges
of the pages, and the factors `m j` grow fast enough. Behind the edges the points near the planes
lie in the set `A`. -/
structure HasFlatBarrier (N : AlignedField F A H P ν ε δ μ B) (F₀ : ExactField o)
    (ρ r r₀ s B' k K C : ℝ) (φ : Fin g ⊕ Fin g → OpenPartialHomeomorph (ℂ × ℝ) M)
    (t : Fin g ⊕ Fin g → ℂ × ℝ → ℝ) (e : ℝ → ℝ) (m : Fin g ⊕ Fin g → ℝ → ℝ)
    (G : EuclideanSpace ℝ (Fin 3) → ℝ) (u : Fin g ⊕ Fin g → ℂ × ℝ → ℝ) : Prop where
  isFlatBarrier : N.IsFlatBarrier ρ r₀ s B' k φ t e m G u
  isBarrierFactor (j : Fin g ⊕ Fin g) : N.IsBarrierFactor K C j (m j)
  form_eq : F₀.form = F.form
  isFlatZero (j : Fin g ⊕ Fin g) : F₀.IsFlatZero (zeroSign j) ρ (φ j)
  disjoint : Pairwise fun i j => Disjoint (φ i).target (φ j).target
  isFlat : N.IsFlat ρ φ
  hasFlatLines : N.HasFlatLines ρ r φ
  sq_add_sq_le : r ^ 2 + (w * r / (π * ρ ^ 2)) ^ 2 ≤ r₀ ^ 2
  sq_lt_one : r₀ ^ 2 < 1
  exists_eq_handle (j : Fin g ⊕ Fin g) (p : EuclideanSpace ℝ (Fin 3)) (hp : p ∈ ball 0 B') :
    ∃ q : ℂ × ℝ, ‖q.1‖ ^ 2 + q.2 ^ 2 ≤ r₀ ^ 2 ∧ φ j q = N.handle j p ∧ μ / 64 < t j q
  contDiffOn_time (j : Fin g ⊕ Fin g) : ContDiffOn ℝ ∞ (t j) (φ j).source
  fderiv_time_neg (j : Fin g ⊕ Fin g) (q : ℂ × ℝ) (hq : q ∈ (φ j).source) (h0 : q ≠ 0) :
    fderiv ℝ (t j) q (q.1, -2 * q.2) < 0
  winding_eq (j : Fin g ⊕ Fin g) (q : ℂ × ℝ) (hq : q ∈ (φ j).source) : F.winding (φ j q) =
    exp (2 * π / T * ((3 / 2 - zeroSign j * (1 / 2 - ε + t j q) : ℝ) * I))
  time_line (j : Fin g ⊕ Fin g) (p : ℂ × ℝ) (hp : p ∈ lineDomain δ μ (-δ) (μ / 16)) :
    t j ((φ j).symm (N.line j p)) = p.2
  mem_interior (j : Fin g ⊕ Fin g) (q : ℂ × ℝ) (hq : ‖q.1‖ ^ 2 + q.2 ^ 2 ≤ r₀ ^ 2)
    (hs : |q.2| < s) (ht : 0 < t j q) : φ j q ∈ interior A

namespace HasFlatBarrier

variable {F₀ : ExactField o} {K C : ℝ}
  (h : N.HasFlatBarrier F₀ ρ r r₀ s B' k K C φ t e m G u)

include h in
/-- Points of smaller balls. -/
theorem mem_source {q : ℂ × ℝ} (hq : ‖q.1‖ ^ 2 + q.2 ^ 2 ≤ r₀ ^ 2) : q ∈ (φ j).source :=
  (h.isFlatZero j).source_eq.ge (hq.trans_lt h.sq_lt_one)

variable (hw : 0 < w) (hμ : 0 < μ) (hδ : 0 < δ) (hρ : 0 < ρ) (hK : 0 < K)
  (hf : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f)
  (hfφ : ∀ j, ∀ q : ℂ × ℝ, ‖q.1‖ ^ 2 + q.2 ^ 2 ≤ r₀ ^ 2 → f (φ j q) = -zeroSign j * u j q)

include h hw hμ hδ hρ hfφ in
/-- A barrier on the lines behind the pages. -/
theorem apply_line {p : ℂ × ℝ} (hp : p ∈ lineDomain (δ / 2) μ (-(δ / 2)) (N.delay j - μ / 2)) :
    f (N.line j p) = -zeroSign j * (m j p.2 * p.1.im ^ 2) := by
  have hp' : p ∈ lineDomain δ μ (-δ) (N.delay j) := lineDomain_mono (by linarith) (by linarith)
    (by linarith) hp
  obtain ⟨q, hq, h1⟩ := h.hasFlatLines.exists_norm_sq_le hρ hw h.sq_add_sq_le hp'
  rw [← h.isFlatBarrier.eq_line j p hp, ← h1, (φ j).left_inv (h.mem_source hq), hfφ j q hq]

include h hw hμ hδ hρ hK hf hfφ in
/-- **On the lines behind the pages** a barrier changes little across the field. -/
theorem isPositiveAt_line (hneck : ∀ t ∈ Ioc 0 (d + 1), ∀ z : ℂ, |z.im| < H.stretch t ^ 2 →
      neckPoint w H.radius (z, t) ∈ ball 0 B) {p : ℂ × ℝ}
    (hp : p ∈ lineDomain (δ / 2) μ (-(δ / 2)) (N.delay j - μ / 2)) :
    let x := N.line j p
    IsPositiveAt (N.field x) (N.gradient f x) (K • N.field x) := by
  have hp' : p ∈ lineDomain δ μ (-δ) (N.delay j) := lineDomain_mono (by linarith) (by linarith)
    (by linarith) hp
  have h1 := N.isLineMap_turn hμ hδ hneck hp'
  have h2 : |p.1.im| ≤ δ := (hp'.2.trans_le (mul_exp_max_le hδ.le hμ _)).le
  have h3 := (h.isBarrierFactor j).turn_mul_le p h2 hp'.1.2
  have h4 := mul_nonneg h1.im_pos.le (sq_nonneg (m j p.2))
  exact (N.isPositiveAt_line hf h1 ((h.isBarrierFactor j).contDiff.differentiable (by simp) _)
    (eventually_of_mem ((isOpen_lineDomain _ _ _ _).mem_nhds hp) fun q hq =>
      h.apply_line hw hμ hδ hρ hfφ hq) hK (by linarith)).2.2

include h hfφ in
/-- A barrier in the handles. -/
theorem apply_handle {p : EuclideanSpace ℝ (Fin 3)} (hp : p ∈ ball 0 B') :
    f (N.handle j p) = -zeroSign j * (k * G p) := by
  obtain ⟨q, hq, h1, -⟩ := h.exists_eq_handle j p hp
  rw [← h.isFlatBarrier.eq_handle j p hp, ← h1, (φ j).left_inv (h.mem_source hq), hfφ j q hq]

include h hμ hK hf hfφ in
/-- **In the handles** a barrier changes little across the field. -/
theorem isPositiveAt_handle (hB : B' ≤ B) (hk : 0 < k) (hG : ContDiff ℝ ∞ G) {C' : ℝ} (hC : 0 < C')
    (hGC : ∀ p ∈ ball (0 : EuclideanSpace ℝ (Fin 3)) B',
      H.gradient G p ⬝ᵥ H.gradient G p ≤ C' * -fderiv ℝ G p (H.vector (H.field p) p))
    (hCK : C' * k ≤ 4 * K * μ) {p : EuclideanSpace ℝ (Fin 3)} (hp : p ∈ ball 0 B') :
    let x := N.handle j p
    IsPositiveAt (N.field x) (N.gradient f x) (K • N.field x) :=
  N.isPositiveAt_handle hμ hf hG hk (ball_subset_ball hB hp)
    (eventually_of_mem (isOpen_ball.mem_nhds hp) fun _ hq => h.apply_handle hfφ hq) hC
    (hGC p hp) hK hCK

include h hρ hf hfφ in
/-- **In the flat balls** a barrier grows along the field. -/
theorem dotProduct_pos [T2Space M] (hB : H.core < B) {q : ℂ × ℝ}
    (hq : ‖q.1‖ ^ 2 + q.2 ^ 2 < r₀ ^ 2) (hq0 : q.2 ≠ 0)
    (hqN : ∀ i, φ j q ∉ N.handle i '' closedBall 0 H.core) :
    0 < N.gradient f (φ j q) ⬝ᵥ N.field (φ j q) := by
  have h1 := h.mem_source (j := j) hq.le
  have h2 : ∀ᶠ p : ℂ × ℝ in 𝓝 q, ‖p.1‖ ^ 2 + p.2 ^ 2 < r₀ ^ 2 := by
    have h2 : Continuous fun p : ℂ × ℝ => ‖p.1‖ ^ 2 + p.2 ^ 2 := by fun_prop
    exact h2.continuousAt.eventually_lt_const hq
  exact N.gradient_dotProduct_pos hB h.form_eq (h.isFlatZero j) hρ h1 hqN hf
    (((h.isFlatBarrier.contDiffOn j).contDiffAt
      ((φ j).open_source.mem_nhds h1)).differentiableAt (by simp))
    (h2.mono fun p hp => hfφ j p hp.le) (h.isFlatBarrier.fderiv_neg j q hq.le hq0 (hqN j))

include h hμ hρ hf hfφ in
/-- **Off the set where the metric can be changed** a barrier changes little across the field,
unless it is large. -/
theorem lt_of_notMem_interior [T2Space M] (hA : IsClosed A) (hFA : F.handles ⊆ interior A)
    (hB : H.radius 0 < B) (hT : 0 < T) (hd : 0 ≤ d) (he : ContDiff ℝ ∞ e) {E Y : ℝ} (hE : 0 ≤ E)
    (heE : ∀ y, deriv e y ^ 2 ≤ E * e y) (hEY : 9 * μ * E * Y < 4 * K) {y : M → ℝ}
    (hy : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ y)
    (hyφ : ∀ q : ℂ × ℝ, ‖q.1‖ ^ 2 + q.2 ^ 2 ≤ r₀ ^ 2 → y (φ j q) = flatArea (zeroSign j) ρ w q)
    {q : ℂ × ℝ} (hY : F.gradient y (φ j q) ⬝ᵥ F.gradient y (φ j q) ≤ Y)
    (hq : ‖q.1‖ ^ 2 + q.2 ^ 2 < r₀ ^ 2) (hq0 : q.2 ≠ 0) (hqA : φ j q ∉ interior A)
    (hf1 : |f (φ j q)| < 1) :
    let η := N.gradient f (φ j q)
    let v := N.field (φ j q)
    (η ⬝ᵥ η) * (v ⬝ᵥ v) - (η ⬝ᵥ v) ^ 2 < 4 * K * (η ⬝ᵥ v) * (v ⬝ᵥ v) := by
  have hσ : (zeroSign j : ℝ) = 1 ∨ (zeroSign j : ℝ) = -1 := by cases j <;> simp [zeroSign]
  have hσσ : zeroSign j * zeroSign j = 1 := by rcases hσ with h | h <;> simp [h]
  have hqs := h.mem_source (j := j) hq.le
  have hm := h.isBarrierFactor j
  have hN := h.isFlatBarrier
  have hD := N.lt_delay j
  have hC : H.core < B := (H.le_radius 0 le_rfl).trans_lt hB
  have hnear : ∀ᶠ p : ℂ × ℝ in 𝓝 q, ‖p.1‖ ^ 2 + p.2 ^ 2 < r₀ ^ 2 := by
    have h2 : Continuous fun p : ℂ × ℝ => ‖p.1‖ ^ 2 + p.2 ^ 2 := by fun_prop
    exact h2.continuousAt.eventually_lt_const hq
  have htd : HasFDerivAt (t j) (fderiv ℝ (t j) q) q :=
    (((h.contDiffOn_time j).contDiffAt
      ((φ j).open_source.mem_nhds hqs)).differentiableAt (by simp)).hasFDerivAt
  have hQ := (contDiff_flatArea (zeroSign j) ρ w).differentiable (by simp) q
  have h1 : 0 < N.gradient f (φ j q) ⬝ᵥ N.field (φ j q) :=
    h.dotProduct_pos hρ hf hfφ hC hq hq0 fun i ⟨p, hp, h⟩ => hqA <| h ▸
      interior_maximal (N.handle_subset i) (N.handle i).open_target ((N.handle i).map_source
        ((N.isScaled i).source_eq ▸ closedBall_subset_ball hC hp))
  -- the derivative
  obtain ⟨h2, l, hl, h3⟩ : t j q ≤ μ / 32 ∧ ∃ l, 0 ≤ l ∧ ∀ v, fderiv ℝ (u j) q v =
      (deriv (m j) (t j q) * e (flatArea (zeroSign j) ρ w q) + l) * fderiv ℝ (t j) q v +
        m j (t j q) * deriv e (flatArea (zeroSign j) ρ w q) *
          fderiv ℝ (flatArea (zeroSign j) ρ w) q v := by
    obtain h2 | h2 := le_or_gt (t j q) 0
    · refine ⟨by linarith, 0, le_rfl, fun v => ?_⟩
      have h3 : u j =ᶠ[𝓝 q] fun p => m j (t j p) * e (flatArea (zeroSign j) ρ w p) := by
        filter_upwards [(φ j).open_source.mem_nhds hqs,
          htd.continuousAt.eventually_lt_const (h2.trans_lt (by positivity : 0 < μ / 64))]
          with p hp hpt using hN.eq_page j p hp hpt.le
      have h4 := (((hm.contDiff.differentiable (by simp) (t j q)).hasDerivAt.comp_hasFDerivAt q
        htd).mul ((he.differentiable (by simp) (flatArea (zeroSign j) ρ w q)).hasDerivAt
          |>.comp_hasFDerivAt q hQ.hasFDerivAt)).congr_of_eventuallyEq h3
      rw [h4.fderiv]
      simp
      ring
    · have h3 : s ≤ |q.2| := by
        by_contra! h3
        exact hqA (h.mem_interior j q hq.le h3 h2)
      have h4 : ∀ p ∈ lineDomain δ μ (-δ) (N.delay j), N.line j p ≠ φ j q := fun p hp h' => by
        obtain h4 | h4 := le_or_gt p.2 0
        · have h5 := h.time_line j p ⟨⟨hp.1.1, h4.trans_lt (by positivity)⟩, hp.2⟩
          rw [h', (φ j).left_inv hqs] at h5
          linarith
        · have h5 := N.isOpen_image_line j (D := lineDomain δ μ (-δ) (N.delay j) ∩ {p | 0 < p.2})
            ((isOpen_lineDomain _ _ _ _).inter (isOpen_lt continuous_const continuous_snd))
            inter_subset_left
          exact hqA (h' ▸ interior_maximal (by
            rintro _ ⟨p, hp, rfl⟩
            exact N.line_mem j p hp.1 hp.2) h5 ⟨p, ⟨hp, h4⟩, rfl⟩)
      obtain h5 | h5 := le_or_gt (t j q) (μ / 32)
      · exact ⟨h5, hN.exists_fderiv_eq j q hq.le h3 h4 h5⟩
      · have h6 := hN.one_le j q hq.le h3 h4 h5.le
        rw [hfφ j q hq.le, abs_mul, abs_of_pos (by linarith : 0 < u j q)] at hf1
        rcases hσ with h | h <;> simp [h] at hf1 <;> linarith
  have h4 : HasFDerivAt (fun p => 3 / 2 - zeroSign j * (1 / 2 - ε + t j p))
      (-(zeroSign j • fderiv ℝ (t j) q)) q := by
    simpa using ((htd.const_add (1 / 2 - ε)).const_mul (zeroSign j)).const_sub (3 / 2)
  obtain ⟨h5, h6, h7⟩ := N.gradient_eq_of_notMem_interior hA hFA hB hT h.form_eq (h.isFlatZero j) hρ
    hqs hqA
    h4.differentiableAt (eventually_of_mem ((φ j).open_source.mem_nhds hqs) (h.winding_eq j)) hy
    (hnear.mono fun p hp => hyφ p hp.le) hf
    (((hN.contDiffOn j).contDiffAt ((φ j).open_source.mem_nhds hqs)).differentiableAt (by simp))
    (hnear.mono fun p hp => hfφ j p hp.le)
    (α := deriv (m j) (t j q) * e (flatArea (zeroSign j) ρ w q) + l)
    (β := m j (t j q) * deriv e (flatArea (zeroSign j) ρ w q)) fun v => by
      rw [h3, h4.fderiv]
      simp only [neg_apply, smul_apply, smul_eq_mul]
      linear_combination -(deriv (m j) (t j q) * e (flatArea (zeroSign j) ρ w q) + l) *
        fderiv ℝ (t j) q v * hσσ
  -- the estimate
  set x := φ j q
  set m' := deriv (m j) (t j q)
  set Q := flatArea (zeroSign j) ρ w q
  intro η v
  change v ⬝ᵥ v = 1 at h5
  change η ⬝ᵥ v = _ at h6
  change η ⬝ᵥ η = _ at h7
  change 0 < η ⬝ᵥ v at h1
  have hY0 : 0 ≤ F.gradient y x ⬝ᵥ F.gradient y x := Finset.sum_nonneg fun i _ => mul_self_nonneg _
  have hmt : t j q < N.delay j := by nlinarith
  have hm' : 0 < m' := (hm.pos _ hmt).2
  have h8 : m j (t j q) ^ 2 ≤ 9 * μ * m' := by
    have h8 := hm.sq_le _ hmt
    have h9 : max (t j q) 0 / μ ≤ 1 / 32 := by
      rw [div_le_iff₀ hμ]
      exact max_le (by linarith) (by positivity)
    have h10 : 15 / 16 ≤ Real.exp (-2 * max (t j q) 0 / μ) :=
      le_trans (by rw [mul_div_assoc]; linarith) (Real.add_one_le_exp _)
    nlinarith [mul_le_mul_of_nonneg_right h10 (sq_nonneg (m j (t j q))), mul_pos hμ hm']
  have h9 : (m j (t j q) * deriv e Q) ^ 2 ≤ 9 * μ * E * (η ⬝ᵥ v) := by
    have h9 : 0 ≤ E * e Q := (sq_nonneg _).trans (heE Q)
    calc (m j (t j q) * deriv e Q) ^ 2 = m j (t j q) ^ 2 * deriv e Q ^ 2 := mul_pow _ _ _
      _ ≤ 9 * μ * m' * (E * e Q) := mul_le_mul h8 (heE Q) (sq_nonneg _) (by positivity)
      _ = 9 * μ * E * (m' * e Q) := by ring
      _ ≤ 9 * μ * E * (η ⬝ᵥ v) := by
        rw [h6]
        exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hl) (by positivity)
  rw [h5, h7, mul_one, mul_one, h6, add_sub_cancel_left, ← h6]
  calc (m j (t j q) * deriv e Q) ^ 2 * (F.gradient y x ⬝ᵥ F.gradient y x)
      ≤ 9 * μ * E * (η ⬝ᵥ v) * Y := mul_le_mul h9 hY hY0 (by positivity)
    _ = 9 * μ * E * Y * (η ⬝ᵥ v) := by ring
    _ < 4 * K * (η ⬝ᵥ v) := mul_lt_mul_of_pos_right hEY h1

end HasFlatBarrier

end AlignedField

end SeibergWitten.HeegaardPlug
