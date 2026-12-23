/-
A function on the neck of a handle that separates two lines.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.AlignedForm
import Canon.Lemmas.SeibergWitten.HeegaardPlug.CalmPoints
import Canon.Lemmas.SeibergWitten.HeegaardPlug.ClosedWindings
import Canon.Lemmas.SeibergWitten.HeegaardPlug.HandleFactor

/-!
# The factor of the metrics of the closed way

The first slide of the closed way leads the line of a still field to the other side of the axis of a
handle. We define a function on the manifold that is zero near the lines of the still field, and one
near the moved lines, in the part of the neck in which the handle will be turned.

## Main result

* `SeibergWitten.HeegaardPlug.AlignedField.exists_sideFactor`
-/

open Complex Filter Function HeegaardFloer Manifold Metric Set SymmetricProductSpace Topology
open scoped ContDiff Manifold Real

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [TopologicalSpace S] [ChartedSpace ℂ S] {g : ℕ}
  {o : Manifold.Orientation (𝓡 3) M} {ι : S → M} {a b : Fin g → Circle → S}
  {c : OpenPartialHomeomorph S ℂ} {thin : Set (S × ℝ)} {T L w d : ℝ}
  {F : PlugField o ι a b c thin T L} {A : Set M} {H : Handle w d}
  {P : Fin g ⊕ Fin g → ℂ → S} {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ} {ε δ μ B : ℝ}

/-- The distance from the axis, and that from the plane. -/
private theorem norm_sq_eq (p : EuclideanSpace ℝ (Fin 3)) :
    ‖p‖ ^ 2 = √(p 0 ^ 2 + p 1 ^ 2) ^ 2 + |p 2| ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three, Real.sq_sqrt (by positivity), sq_abs]

/-- The points near which a full turn of the handle is not the identity. -/
private def Handle.turned (H : Handle w d) (l : ℝ) : Set (EuclideanSpace ℝ (Fin 3)) :=
  {p | √(p 0 ^ 2 + p 1 ^ 2) ≤ H.radius (3 * d / 5) ∧ |p 2| ≤ 4 * l ∧
    (H.radius (2 * d / 5) ≤ √(p 0 ^ 2 + p 1 ^ 2) ∨ 2 * l ≤ |p 2|)}

private theorem Handle.mem_ball_of_le (H : Handle w d) {l : ℝ} (hB : H.radius d + 4 * l < B)
    {p : EuclideanSpace ℝ (Fin 3)} (hp : √(p 0 ^ 2 + p 1 ^ 2) ≤ H.radius d) (hp2 : |p 2| ≤ 4 * l) :
    p ∈ ball 0 B := by
  have h1 := norm_sq_eq p
  refine mem_ball_zero_iff.2 ((abs_lt_of_sq_lt_sq' ?_ ?_).2)
  · nlinarith [Real.sqrt_nonneg (p 0 ^ 2 + p 1 ^ 2), abs_nonneg (p 2)]
  · linarith [Real.sqrt_nonneg (p 0 ^ 2 + p 1 ^ 2), abs_nonneg (p 2)]

private theorem Handle.turned_subset (H : Handle w d) (hd : 0 < d) {l : ℝ}
    (hB : H.radius d + 4 * l < B) : H.turned l ⊆ ball 0 B := fun p hp =>
  H.mem_ball_of_le hB (hp.1.trans (H.strictMono_radius.monotone (by linarith))) hp.2.1

/-- The inner ball of the handle is not turned. -/
private theorem Handle.notMem_closedBall (H : Handle w d) (hd : 0 < d) {l : ℝ}
    (hl : H.radius 0 < 2 * l) {p : EuclideanSpace ℝ (Fin 3)} (hp : p ∈ H.turned l) :
    p ∉ closedBall 0 (H.radius 0) := fun h => by
  have h1 := mem_closedBall_zero_iff.1 h
  have h2 := norm_sq_eq p
  have h3 := norm_nonneg p
  have h4 := H.radius_pos le_rfl
  obtain h5 | h5 := hp.2.2
  · have h6 := H.strictMono_radius (show 0 < 2 * d / 5 by linarith)
    nlinarith [sq_nonneg |p 2|]
  · nlinarith [sq_nonneg √(p 0 ^ 2 + p 1 ^ 2)]

/-- Off this set the full turn is the identity nearby. -/
private theorem AlignedField.eventually_eq_of_notMem [T2Space M]
    (N : AlignedField F A H P ν ε δ μ B) {j : Fin g ⊕ Fin g} (hd : 0 < d) {l : ℝ}
    (hB : H.radius d + 4 * l < B)
    {φ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hφ0 : ∀ p, √(p 0 ^ 2 + p 1 ^ 2) ≤ H.radius (2 * d / 5) → |p 2| ≤ 2 * l → φ p = p)
    (hφd : ∀ p, H.radius (3 * d / 5) ≤ √(p 0 ^ 2 + p 1 ^ 2) ∨ 4 * l ≤ |p 2| → φ p = p)
    {W : M → M} (hW : ∀ p ∈ ball 0 B, W (N.handle j p) = N.handle j (φ p))
    (hW' : ∀ x ∉ (N.handle j).target, W x = x) {z : M} (hz : z ∉ N.handle j '' H.turned l) :
    ∀ᶠ z' in 𝓝 z, ∀ᶠ q in 𝓝 z', W q = q := by
  have hcont : Continuous fun p : EuclideanSpace ℝ (Fin 3) => √(p 0 ^ 2 + p 1 ^ 2) := by fun_prop
  have hcont' : Continuous fun p : EuclideanSpace ℝ (Fin 3) => |p 2| := by fun_prop
  have hDB := H.turned_subset hd hB
  have hDc : IsCompact (N.handle j '' H.turned l) := (isCompact_of_isClosed_isBounded
    ((isClosed_le hcont continuous_const).inter ((isClosed_le hcont' continuous_const).inter
      ((isClosed_le continuous_const hcont).union (isClosed_le continuous_const hcont'))))
    (isBounded_ball.subset hDB)).image_of_continuousOn
      ((N.handle j).continuousOn.mono fun p hp => (N.isScaled j).source_eq ▸ hDB hp)
  refine Eventually.eventually_nhds ?_
  filter_upwards [hDc.isClosed.isOpen_compl.eventually_mem hz] with q hq
  by_cases hqt : q ∈ (N.handle j).target
  · rw [← (N.handle j).image_source_eq_target, (N.isScaled j).source_eq] at hqt
    obtain ⟨p, hp, rfl⟩ := hqt
    rw [hW p hp]
    by_cases h1 : √(p 0 ^ 2 + p 1 ^ 2) ≤ H.radius (3 * d / 5) ∧ |p 2| ≤ 4 * l
    · have h2 : ¬(H.radius (2 * d / 5) ≤ √(p 0 ^ 2 + p 1 ^ 2) ∨ 2 * l ≤ |p 2|) := fun h2 =>
        hq ⟨p, ⟨h1.1, h1.2, h2⟩, rfl⟩
      rw [not_or, not_le, not_le] at h2
      rw [hφ0 p h2.1.le h2.2.le]
    · rw [hφd p (by by_contra! h2; exact h1 ⟨h2.1.le, h2.2.le⟩)]
  · exact hW' q hqt

private theorem sqrt_neckPoint (H : Handle w d) (x : ℂ) {t : ℝ} (ht : 0 < t) :
    √(neckPoint w H.radius (x, t) 0 ^ 2 + neckPoint w H.radius (x, t) 1 ^ 2) = H.radius t := by
  rw [neckPoint_sq_add_sq, Real.sqrt_sq (H.radius_pos ht.le).le]

/-- **The lines in the turned part** are those in the middle of the neck, before and after the
slide. -/
private theorem AlignedField.exists_eq_of_mem_calm {N : AlignedField F A H P ν ε δ μ B}
    (hμ : 0 < μ) (hδ : 0 < δ) (hε : ε ∈ Ioo 0 (1 / 2))
    (hF : ∀ x ∈ F.page.source, x.2 ∈ Ioo (1 + ε) (2 - ε) → F.page x ∉ A) {j : Fin g ⊕ Fin g}
    (hline : ∀ p ∈ ball 0 B, ∀ r : ℝ, ∀ t ∈ Ico 0 (N.delay j),
      N.line j (r, t) = N.handle j p → p 2 = 0) {l : ℝ} (hl : H.radius 0 < 2 * l) (hd : 0 < d)
    (hB : H.radius 0 < B) {x : Fin g ⊕ Fin g → ℝ} {y : SymmetricProductSpace S g}
    {p q : EuclideanSpace ℝ (Fin 3)} (hp : p ∈ ball 0 B) (hp0 : p ∉ closedBall 0 (H.radius 0))
    (hq : q ∈ H.turned l) (hpq : p 0 ^ 2 + p 1 ^ 2 = q 0 ^ 2 + q 1 ^ 2) (hpq' : p 2 = 0 → q 2 = 0)
    (hz : N.handle j p ∈ N.calm y x j) :
    ∃ t ∈ Icc (2 * d / 5) (3 * d / 5), p = neckPoint w H.radius (neckCurve d (x j) t, t) := by
  have hsource {p : EuclideanSpace ℝ (Fin 3)} (hp : p ∈ ball 0 B) : p ∈ (N.handle j).source :=
    (N.isScaled j).source_eq ▸ hp
  obtain (hz | ⟨q', hq', hqp⟩) | hz := hz
  · have h1 : √(p 0 ^ 2 + p 1 ^ 2) ≤ H.radius (3 * d / 5) := by
      rw [hpq]
      exact hq.1
    obtain ⟨r, hr, rfl⟩ | ⟨t, ht, h2⟩ := AlignedField.eq_of_mem_stillLines hμ hδ hB hε hF hline hp
      (by linarith) h1 hz
    · refine (hp0 (mem_closedBall_zero_iff.2 (le_of_sq_le_sq ?_ (H.radius_pos le_rfl).le))).elim
      rw [norm_spacePoint_sq, norm_real, Real.norm_of_nonneg hr.1]
      nlinarith [hr.1, hr.2]
    · refine ⟨t, ⟨H.strictMono_radius.le_iff_le.1 ((hq.2.2.resolve_right ?_).trans_eq ?_), ht.2⟩,
        h2⟩
      · rw [hpq' (by rw [h2]; simp [neckPoint_eq]), abs_zero, not_le]
        exact (H.radius_pos le_rfl).trans hl
      · rw [← hpq, h2, sqrt_neckPoint H _ ht.1]
  · exact (hp0 ((N.handle j).injOn (hsource (closedBall_subset_ball hB hq')) (hsource hp)
      hqp ▸ hq')).elim
  · exact (hz ((N.handle j).map_source (hsource hp))).elim

/-- **A function on the neck of the handle `j`.** It is zero near the lines that lead the points
`x i` to the handles, and one near the lines at the end of the first slide, except where the turn
ends with the identity nearby. -/
theorem AlignedField.exists_sideFactor [T2Space M] (N : AlignedField F A H P ν ε δ μ B)
    (hw : 0 < w) (hμ : 0 < μ) (hδ : 0 < δ) (hε : ε ∈ Ioo 0 (1 / 2))
    (hF : ∀ x ∈ F.page.source, x.2 ∈ Ioo (1 + ε) (2 - ε) → F.page x ∉ A) {j : Fin g ⊕ Fin g}
    (hline : ∀ p ∈ ball 0 B, ∀ r : ℝ, ∀ t ∈ Ico 0 (N.delay j),
      N.line j (r, t) = N.handle j p → p 2 = 0) {l : ℝ} (hl : H.radius 0 < 2 * l)
    (hl1 : 1 ≤ 2 * l) (hB : H.radius d + 4 * l < B) {x : Fin g ⊕ Fin g → ℝ}
    (hE : (outSlide w d (x j)).IsFlat w d) {κ : ℝ} (hκ : 0 ≤ κ) {m : ℝ × ℝ → ℝ}
    {k : ℝ → ℝ × ℝ → ℝ}
    {ψ : Fin 3 → ℝ → EuclideanSpace ℝ (Fin 3) ≃ₘ⟮𝓡 3, 𝓡 3⟯ EuclideanSpace ℝ (Fin 3)}
    (hψ : (outSlide w d (x j)).IsWinding H (x j) κ m k (ψ 0))
    (hψ0 : ∀ s p, √(p 0 ^ 2 + p 1 ^ 2) ≤ H.radius (2 * d / 5) → |p 2| ≤ 2 * l → ψ 1 s p = !₂[
      Real.cos (2 * π * s) * p 0 - Real.sin (2 * π * s) * p 1,
      Real.sin (2 * π * s) * p 0 + Real.cos (2 * π * s) * p 1, p 2])
    (hψd : ∀ s p, H.radius (3 * d / 5) ≤ √(p 0 ^ 2 + p 1 ^ 2) ∨ 4 * l ≤ |p 2| → ψ 1 s p = p)
    {Φ : Fin 3 → ℝ → M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M}
    (hΦ : ∀ i s, ∀ p ∈ ball 0 B, Φ i s (N.handle j p) = N.handle j (ψ i s p))
    (hΦ' : ∀ i s, ∀ x ∉ (N.handle j).target, Φ i s x = x) (y : SymmetricProductSpace S g) :
    ∃ θ : M → ℝ, ContMDiff (𝓡 3) 𝓘(ℝ) ∞ θ ∧ (∀ z, θ z ∈ Icc (0 : ℝ) 1) ∧
      (∀ z ∉ N.handle j '' {p ∈ ball 0 B | |p 2| ≤ 1}, θ z = 0) ∧
      (∃ κ' > 0, ∀ (z : ℂ), ∀ t ∈ Icc 1 (d - 1), |z.im| ≤ κ' →
        θ (N.neck j (z, t)) = sideFactor w d (x j) (z.re, t)) ∧
      ∀ z ∈ N.calm y x j, (∀ᶠ z' in 𝓝 z, θ z' = 0 ∨ ∀ᶠ q in 𝓝 z', Φ 1 1 q = q) ∧
        ∀ᶠ z' in 𝓝 (Φ 0 1 z), θ z' = 1 ∨ ∀ᶠ q in 𝓝 z', Φ 1 1 q = q := by
  have hd : 5 ≤ d := by
    have h1 : 1 ≤ d / 5 := hE.one_le
    linarith
  have hR := H.strictMono_radius
  have hR0 : H.radius 0 < B := by linarith [hR (by linarith : 0 < d), H.radius_pos le_rfl]
  have hφ0 (p : EuclideanSpace ℝ (Fin 3)) (hp : √(p 0 ^ 2 + p 1 ^ 2) ≤ H.radius (2 * d / 5))
      (hp2 : |p 2| ≤ 2 * l) : ψ 1 1 p = p := by
    rw [hψ0 1 p hp hp2, mul_one, Real.cos_two_pi, Real.sin_two_pi]
    ext i
    fin_cases i <;> simp
  have hsource {p : EuclideanSpace ℝ (Fin 3)} (hp : p ∈ ball 0 B) : p ∈ (N.handle j).source :=
    (N.isScaled j).source_eq ▸ hp
  have hDB := H.turned_subset (by linarith : 0 < d) hB
  have hU {z : M} (hz : z ∉ N.handle j '' H.turned l) := N.eventually_eq_of_notMem (by linarith) hB
    hφ0 (hψd 1) (hΦ 1 1) (hΦ' 1 1) hz
  obtain ⟨f, hf, hf1, hf0, hfℓ⟩ := H.exists_factor hw (by linarith) (h := 1 / 2) (by norm_num)
    (contDiff_neckCurve d (x j))
  let θ : M → ℝ := (N.handle j).target.indicator (f ∘ (N.handle j).symm)
  have hθ {p : EuclideanSpace ℝ (Fin 3)} (hp : p ∈ ball 0 B) : θ (N.handle j p) = f p :=
    (indicator_of_mem ((N.handle j).map_source (hsource hp)) _).trans
      (congrArg f ((N.handle j).left_inv (hsource hp)))
  have hnear {p : EuclideanSpace ℝ (Fin 3)} (hp : p ∈ ball 0 B) {r : ℝ}
      (h : ∀ᶠ q in 𝓝 p, f q = r) : ∀ᶠ z in 𝓝 (N.handle j p), θ z = r := by
    rw [(N.handle j).eventually_nhds _ (hsource hp)]
    filter_upwards [h, isOpen_ball.mem_nhds hp] with q hq hqB
    rw [hθ hqB, hq]
  have hmem {p : EuclideanSpace ℝ (Fin 3)} (hp : √(p 0 ^ 2 + p 1 ^ 2) ≤ H.radius d)
      (hp2 : |p 2| ≤ 4 * l) := H.mem_ball_of_le hB hp hp2
  refine ⟨θ, ?_, fun z => ?_, fun z hz => ?_,
    ⟨π * H.radius 0 ^ 2 / (2 * w), by have := H.radius_pos le_rfl; positivity, fun z t ht hz => ?_⟩,
    fun z hz => ⟨?_, ?_⟩⟩
  · refine (N.isScaled j).isSmoothChart.contMDiff_indicator hf.contDiffOn
      (K := {p | √(p 0 ^ 2 + p 1 ^ 2) ≤ H.radius d ∧ |p 2| ≤ 4 * l}) ?_
      (fun p hp => hsource (hmem hp.1 hp.2)) fun p _ hp => hf0 p ?_
    · have hcont : Continuous fun p : EuclideanSpace ℝ (Fin 3) => √(p 0 ^ 2 + p 1 ^ 2) := by
        fun_prop
      have hcont' : Continuous fun p : EuclideanSpace ℝ (Fin 3) => |p 2| := by fun_prop
      exact isCompact_of_isClosed_isBounded ((isClosed_le hcont continuous_const).inter
        (isClosed_le hcont' continuous_const)) (isBounded_ball.subset fun p hp => hmem hp.1 hp.2)
    · by_contra! h
      exact hp ⟨h.1.le, by linarith [h.2]⟩
  · exact indicator_rel_indicator (r := fun r _ => r ∈ Icc (0 : ℝ) 1) (g := fun _ => (0 : ℝ))
      ⟨le_rfl, zero_le_one⟩ fun _ => hf1 _
  · refine indicator_apply_eq_zero.2 fun hzt => ?_
    rw [← (N.handle j).image_source_eq_target, (N.isScaled j).source_eq] at hzt
    obtain ⟨p, hp, rfl⟩ := hzt
    rw [comp_apply, (N.handle j).left_inv (hsource hp)]
    refine hf0 p (.inr ?_)
    by_contra! h
    exact hz ⟨p, ⟨hp, by linarith⟩, rfl⟩
  · have h0 := H.radius_pos le_rfl
    have h1 : H.radius 0 ≤ H.radius t := hR.monotone (by linarith [ht.1])
    have h4 := h0.trans_le h1
    have h2 : |neckPoint w H.radius (z, t) 2| ≤ 1 / 2 := by
      have h3 : neckPoint w H.radius (z, t) 2 = w * z.im / (π * H.radius t ^ 2) := rfl
      rw [le_div_iff₀ (by positivity)] at hz
      rw [h3, abs_div, abs_mul, abs_of_pos hw, abs_of_pos (by positivity : 0 < π * H.radius t ^ 2),
        div_le_iff₀ (by positivity)]
      nlinarith [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h0.le h1 2) Real.pi_pos.le]
    refine (hθ (hmem ?_ (by linarith))).trans ((hfℓ t ht).2.2 z h2)
    rw [sqrt_neckPoint H _ (by linarith [ht.1])]
    exact hR.monotone (by linarith [ht.2])
  · by_cases hzD : z ∈ N.handle j '' H.turned l
    · obtain ⟨p, hp, rfl⟩ := hzD
      obtain ⟨t, ht, rfl⟩ := N.exists_eq_of_mem_calm hμ hδ hε hF hline hl (by linarith) hR0 (hDB hp)
        (H.notMem_closedBall (by linarith) hl hp) hp rfl id hz
      exact (hnear (hDB hp) (hfℓ t ⟨by linarith [ht.1], by linarith [ht.2]⟩).1).mono fun _ => .inl
    · exact (hU hzD).mono fun _ => .inr
  · by_cases hzD : Φ 0 1 z ∈ N.handle j '' H.turned l
    · obtain ⟨q, hq, hqz⟩ := hzD
      have hzt : z ∈ (N.handle j).target := by
        by_contra h
        rw [hΦ' 0 1 z h] at hqz
        exact h (hqz ▸ (N.handle j).map_source (hsource (hDB hq)))
      rw [← (N.handle j).image_source_eq_target, (N.isScaled j).source_eq] at hzt
      obtain ⟨p, hp, rfl⟩ := hzt
      have hpB : ψ 0 1 p ∈ ball 0 B := by
        by_contra h
        have h1 := hψ.apply_eq 1 (ψ 0 1 p) (by
          by_contra! h1
          exact h (hmem (h1.1.2.le.trans (hR.monotone (by linarith [hE.le_sub])))
            (by linarith [h1.2])))
        exact h (by rwa [(ψ 0 1).injective h1])
      obtain rfl : q = ψ 0 1 p := (N.handle j).injOn (hsource (hDB hq)) (hsource hpB)
        (hqz.trans (hΦ 0 1 p hp))
      have hp0 : p ∉ closedBall 0 (H.radius 0) := fun h => by
        refine H.notMem_closedBall (by linarith) hl hq ?_
        rwa [hψ.apply_eq 1 p (.inl fun h2 => h2.1.not_ge (le_trans ?_ (hR.monotone
          (zero_le_one.trans hE.one_le))))]
        refine (abs_le_of_sq_le_sq' ?_ (norm_nonneg p)).2.trans (mem_closedBall_zero_iff.1 h)
        nlinarith [norm_sq_eq p, sq_nonneg |p 2|]
      obtain ⟨t, ht, rfl⟩ := N.exists_eq_of_mem_calm hμ hδ hε hF hline hl (by linarith) hR0 hp hp0
        hq ((hψ.isWinding 1).sq_add_sq p).symm ((hψ.isWinding 1).apply_two_eq_zero p) hz
      have h1 := hψ.apply_neckPoint 1 (neckCurve d (x j) t) t (by linarith [ht.1])
        (by simpa using hκ)
      have h2 : sideStep w d t = w / 2 := by
        rw [sideStep, Real.smoothTransition.one_of_one_le, Real.smoothTransition.one_of_one_le,
          one_mul, mul_one]
        · rw [le_sub_comm, div_le_iff₀ (by linarith)]
          linarith [ht.2]
        · rw [le_sub_iff_add_le, le_div_iff₀ (by linarith)]
          linarith [ht.1]
      have h3 : ψ 0 1 (neckPoint w H.radius (neckCurve d (x j) t, t)) =
          neckPoint w H.radius (neckCurve d (x j) t + (w / 2 : ℝ), t) := by
        rw [Real.smoothTransition.one] at h1
        refine h1.trans (congrArg (fun z => neckPoint w H.radius (z, t)) (Complex.ext ?_ ?_))
        · simp [outSlide, h2]
        · simp
      rw [hΦ 0 1 _ hp]
      refine (hnear hpB ?_).mono fun _ => .inl
      rw [h3]
      exact (hfℓ t ⟨by linarith [ht.1], by linarith [ht.2]⟩).2.1
    · exact (hU hzD).mono fun _ => .inr

end SeibergWitten.HeegaardPlug
