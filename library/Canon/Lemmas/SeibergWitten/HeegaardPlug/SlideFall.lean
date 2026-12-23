/-
The fields of slow slides, compared with the moved static field.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.HolomorphicBoxes
import Canon.Lemmas.SeibergWitten.HeegaardPlug.SlideNeck
import Canon.Lemmas.SeibergWitten.HeegaardPlug.SlideStart
import Canon.Lemmas.SeibergWitten.HeegaardPlug.SlidingSmooth
import Canon.Lemmas.SeibergWitten.LargeField.ZerosCurvature

/-!
# Slow slides

A line slides in the neck of a handle. The field of a slow slide is near the static field that is
carried along, and on the line they are parallel. So the distance of these fields is small, compared
with a function that falls along the still lines.

## Main result

* `SeibergWitten.HeegaardPlug.AlignedField.IsSlide.exists_forall_dotProduct_le`
-/

open Complex Filter HeegaardFloer Manifold Metric Set SymmetricProductSpace Topology
open SeibergWitten.LargeField SeibergWitten.VortexSurface
open scoped ContDiff Manifold Matrix

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [TopologicalSpace S] [ChartedSpace ℂ S] {g : ℕ}
  {o : Manifold.Orientation (𝓡 3) M} {ι : S → M} {a b : Fin g → Circle → S}
  {c : OpenPartialHomeomorph S ℂ} {thin : Set (S × ℝ)} {T L w d : ℝ}
  {F : PlugField o ι a b c thin T L} {A : Set M} {H : Handle w d} {P : Fin g ⊕ Fin g → ℂ → S}
  {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ} {ε δ μ B : ℝ} {N : AlignedField F A H P ν ε δ μ B}
  {j : Fin g ⊕ Fin g} {E : Slide} {Θ Ψ : ℝ → M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M} {K : ℝ → ExactField o}

/-- The factors in the fields of slow lines are bounded. -/
private theorem IsSlidingLine.exists_sqrt_le [T2Space M] [CompactSpace M] {Z : ℝ → M → Fin 3 → ℝ}
    {n : ℂ × ℝ → M} {p q ζ : ℝ} (h : IsSlidingLine K Θ Z n p q ζ) :
    ∃ D, ∀ s ∈ Icc (0 : ℝ) 1, ∀ r ∈ Icc (-1 : ℝ) 1, ∀ y,
      let x := r • (Z s y ⨯₃ (K s).field y)
      √(1 + x ⬝ᵥ x) ≤ D := by
  let x (q : (ℝ × M) × ℝ) : Fin 3 → ℝ := q.2 • (Z q.1.1 q.1.2 ⨯₃ (K q.1.1).field q.1.2)
  have hx : Continuous x := continuous_snd.smul
    ((contMDiff_cross h.isSmoothFamily_velocity h.isSmoothFamily_field).continuous.comp
      continuous_fst)
  obtain ⟨D, hD⟩ := (((isCompact_Icc (a := (0 : ℝ)) (b := 1)).prod
    (isCompact_univ (X := M))).prod (isCompact_Icc (a := (-1 : ℝ)) (b := 1)))
      |>.exists_bound_of_continuousOn (f := fun q => √(1 + x q ⬝ᵥ x q))
        (Real.continuous_sqrt.comp (continuous_const.add (hx.dotProduct hx))).continuousOn
  exact ⟨D, fun s hs r hr y => (le_abs_self _).trans (hD ((s, y), r) ⟨⟨hs, trivial⟩, hr⟩)⟩

/-- Nothing happens off the part of the neck where the line moves. -/
private theorem AlignedField.IsSlide.field_eq_of_notMem [T2Space M]
    (h : N.IsSlide j E Θ K) (hB : ∀ p : ℂ × ℝ, |p.1.im| ≤ 1 → p.2 ∈ Icc 0 d →
      neckPoint w H.radius p ∈ ball 0 B) (hBp : E.part H ⊆ ball 0 B)
    {Z : ℝ → M → Fin 3 → ℝ} {ζ : ℝ} {Γ : ℝ → ℝ → ExactField o} (hζ : ζ ∈ Ioc 0 (1 / 4))
    (hZ : IsSlidingLine K Θ Z (fun p => N.neck j (p.1 + E.curve (0, p.2), p.2)) E.first E.last ζ)
    (hΓ : IsSpeedFamily K Θ Z (fun p => N.neck j (p.1 + E.curve (0, p.2), p.2)) E.first E.last ζ Γ)
    {z : ℂ} {t : ℝ} (ht : 0 < t) (htE : t ∉ Icc (E.first - ζ / 2) (E.last + ζ / 2))
    (hzt : neckPoint w H.radius (z, t) ∈ ball 0 B) (s r : ℝ) :
    let y := Θ s (N.neck j (z, t))
    Z s y = 0 ∧ (Γ s r).field y = (K s).field y := by
  have hζ0 := hζ.1
  have hE := h.isFlat
  have hs {p : EuclideanSpace ℝ (Fin 3)} (hp : p ∈ ball 0 B) : p ∈ (N.handle j).source :=
    (N.isScaled j).source_eq ▸ hp
  -- the moving part is closed
  have h1 : IsClosed ((fun p : ℂ × ℝ => N.neck j (p.1 + E.curve (0, p.2), p.2)) ''
      (closedBall 0 (ζ / 2) ×ˢ Icc (E.first - ζ / 2) (E.last + ζ / 2))) := by
    refine (((isCompact_closedBall _ _).prod isCompact_Icc).image_of_continuousOn
      fun p hp => ?_).isClosed
    exact (hZ.isLocalDiffeomorphAt p ⟨closedBall_subset_ball (by linarith) hp.1,
      Icc_subset_Ioo (by linarith) (by linarith) hp.2⟩).contMDiffAt.continuousAt.continuousWithinAt
  have h2 : N.neck j (z, t) ∉ (fun p : ℂ × ℝ => N.neck j (p.1 + E.curve (0, p.2), p.2)) ''
      (closedBall 0 (ζ / 2) ×ˢ Icc (E.first - ζ / 2) (E.last + ζ / 2)) := by
    rintro ⟨p, hp, hpz⟩
    have h3 := mem_closedBall_zero_iff.1 hp.1
    have h4 : p.2 ∈ Icc 0 d := ⟨by linarith [hp.2.1, hE.one_le, hζ.2],
      by linarith [hp.2.2, hE.le_sub, hζ.2]⟩
    have h5 := (N.handle j).injOn (hs (hB (p.1 + E.curve (0, p.2), p.2) (by
      simpa using (abs_im_le_norm p.1).trans (h3.trans (by linarith [hζ.2]))) h4)) (hs hzt) hpz
    exact htE ((H.eq_of_neckPoint_eq h4.1 ht.le h5).1 ▸ hp.2)
  have h3 : N.neck j (z, t) ∉ N.handle j '' E.part H := by
    rintro ⟨p, hp, hpz⟩
    obtain rfl := (N.handle j).injOn (hs (hBp hp)) (hs hzt) hpz
    have h4 := hp.1
    rw [neckPoint_sq_add_sq, Real.sqrt_sq (H.radius_pos ht.le).le] at h4
    exact htE ⟨by linarith [H.strictMono_radius.le_iff_le.1 h4.1],
      by linarith [H.strictMono_radius.le_iff_le.1 h4.2]⟩
  have h4 := (h.eq_of_notMem _ h3).1
  intro y
  refine ⟨?_, ?_⟩
  · have h5 : (fun s' => Θ s' (N.neck j (z, t))) = fun _ => N.neck j (z, t) := funext h4
    have h6 : (show EuclideanSpace ℝ (Fin 3) from mfderiv 𝓘(ℝ, ℝ) (𝓡 3)
        (fun s' => Θ s' (N.neck j (z, t))) s (1 : ℝ)) = 0 := by
      rw [h5, mfderiv_const]
      rfl
    refine ((K 0).coord_vector y (Z s y)).symm.trans ?_
    exact (congrArg ((K 0).coord y) ((hZ.velocity_eq s _).symm.trans h6)).trans (map_zero _)
  · refine ExactField.field_eq_of_eventually ?_ fun k => by
      rw [hΓ.frame_eq, ← h.frame_eq s]
    have h5 : ∀ᶠ x in 𝓝 (N.neck j (z, t)), (Γ s r).form (Θ s x) = (K s).form (Θ s x) :=
      eventually_of_mem (h1.isOpen_compl.mem_nhds h2) fun x hx => hΓ.form_eq s r x hx
    have h6 := ((Θ s).symm.continuous.continuousAt (x := y)).eventually
      (by rwa [(Θ s).symm_apply_apply])
    filter_upwards [h6] with x hx
    rwa [(Θ s).apply_symm_apply] at hx

/-- **Slow lines are near the moved field.** We compare the error with a function that falls along
the still lines. -/
theorem AlignedField.IsSlide.exists_forall_dotProduct_le [T2Space M] [CompactSpace M]
    (h : N.IsSlide j E Θ K) (hB : ∀ p : ℂ × ℝ, |p.1.im| ≤ 1 → p.2 ∈ Icc 0 d →
      neckPoint w H.radius p ∈ ball 0 B) (hBp : E.part H ⊆ ball 0 B)
    {G : ExactField o} {x : ℝ} (hΨ : N.LeadsToSlide j E x G (K 0) Ψ) {m : M → ℝ}
    {C : Set (EuclideanSpace ℝ (Fin 3))} (hCB : C ⊆ ball 0 B) (hm : ∀ κ > 0, ∃ k > 0, ∀ p ∈ C,
      k ≤ m (N.handle j p) ∨ ∃ (z : ℂ) (t : ℝ), 3 / 4 < t ∧ p = neckPoint w H.radius (z, t) ∧
        ‖z - neckCurve d x t‖ ≤ κ ∧ k * ‖z - neckCurve d x t‖ ^ 2 ≤ m (N.handle j p))
    {Z : ℝ → M → Fin 3 → ℝ} {ζ : ℝ} {Γ : ℝ → ℝ → ExactField o} (hζ : ζ ∈ Ioc 0 (1 / 4))
    (hZ : IsSlidingLine K Θ Z (fun p => N.neck j (p.1 + E.curve (0, p.2), p.2)) E.first E.last ζ)
    (hΓ : IsSpeedFamily K Θ Z (fun p => N.neck j (p.1 + E.curve (0, p.2), p.2)) E.first E.last ζ Γ)
    {δ' : ℝ} (hδ' : 0 < δ') :
    ∃ κ > 0, ∃ D : ℝ, ∀ s ∈ Icc (0 : ℝ) 1, ∀ r : ℝ, |r| ≤ κ → ∀ p ∈ C, ∃ ρ ∈ Ioc 0 D,
      let y := Θ s (Ψ 1 (N.handle j p))
      let v := (K s).field y
      let z := r • (Z s y ⨯₃ v) + v - ρ • (Γ s r).field y
      z ⬝ᵥ z ≤ δ' * m (N.handle j p) := by
  obtain ⟨D, hD⟩ := hZ.exists_sqrt_le
  obtain ⟨C₁, hC₁⟩ := hΓ.exists_norm_le
  obtain ⟨κ₁, hκ₁, m₁, hm₁, l, hl, hneck⟩ := hΨ.exists_neck_eq
  obtain ⟨C₂, hC₂B, -, hC₂, hrest⟩ := hΨ.exists_isCompact
  have hm1 : m₁ ≤ 1 := by
    by_contra! h1
    exact (((hl 0).1.trans (hl 0).2).trans_lt (inv_lt_one_of_one_lt₀ h1)).not_gt h1
  have hζ0 := hζ.1
  obtain ⟨k, hk, hm⟩ := hm (min κ₁ (m₁ * (ζ / 2))) (by positivity)
  let R : ℝ := √(δ' * k / 3)
  have hR : 0 < R := Real.sqrt_pos.2 (by positivity)
  have hR2 : R ^ 2 = δ' * k / 3 := Real.sq_sqrt (by positivity)
  refine ⟨min 1 (R * m₁ / (|C₁| + 1)), by positivity, D, fun s hs r hr p hp => ?_⟩
  rw [le_min_iff] at hr
  have hr1 : r ∈ Icc (-1 : ℝ) 1 := abs_le.1 hr.1
  have hCr : C₁ * |r| ≤ R * m₁ := by
    have h1 := (le_div_iff₀ (by positivity)).1 hr.2
    nlinarith [abs_nonneg r, abs_nonneg C₁, le_abs_self C₁]
  set w₀ := Ψ 1 (N.handle j p) with hw₀
  refine ⟨_, ⟨Real.sqrt_pos.2 ?_, hD s hs r hr1 (Θ s w₀)⟩, ?_⟩
  · exact add_pos_of_pos_of_nonneg one_pos (Finset.sum_nonneg fun i _ => mul_self_nonneg _)
  intro y v z
  obtain ⟨-, hd1, hd2⟩ := hC₁ s hs r hr1 w₀
  set x' := r • (Z s (Θ s w₀) ⨯₃ (K s).field (Θ s w₀)) with hx'
  have hz : ‖z‖ = ‖√(1 + x' ⬝ᵥ x') • (Γ s r).field (Θ s w₀) - ((K s).field (Θ s w₀) + x')‖ := by
    rw [norm_sub_rev, add_comm _ x']
  have hzz : z ⬝ᵥ z ≤ 3 * ‖z‖ ^ 2 :=
    (le_abs_self _).trans ((abs_dotProduct_le z z).trans_eq (by ring))
  rw [← hz] at hd1 hd2
  have hRm : R * m₁ ≤ R := mul_le_of_le_one_right hR.le hm1
  obtain h1 | ⟨z₀, t, ht, rfl, hz₀, h1⟩ := hm p hp
  · have h2 : ‖z‖ ^ 2 ≤ R ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hd1.trans (hCr.trans hRm)) 2
    calc z ⬝ᵥ z ≤ δ' * k := by linarith
      _ ≤ _ := by gcongr
  rw [le_min_iff] at hz₀
  set c₀ := neckCurve d x t with hc₀
  have him : |z₀.im| ≤ ‖z₀ - c₀‖ := by simpa using abs_im_le_norm (z₀ - c₀)
  have ht0 : 0 < t := by linarith
  have h0 : 0 ≤ m (N.handle j (neckPoint w H.radius (z₀, t))) := le_trans (by positivity) h1
  -- where nothing happens
  have hzero {z₁ : ℂ} (hz₁ : w₀ = N.neck j (z₁, t)) (hz₁B : neckPoint w H.radius (z₁, t) ∈ ball 0 B)
      (htE : t ∉ Icc (E.first - ζ / 2) (E.last + ζ / 2)) :
      z ⬝ᵥ z ≤ δ' * m (N.handle j (neckPoint w H.radius (z₀, t))) := by
    obtain ⟨h2, h3⟩ := h.field_eq_of_notMem hB hBp hζ hZ hΓ ht0 htE hz₁B s r
    rw [← hz₁] at h2 h3
    have h4 : x' = 0 := by rw [hx', h2, map_zero, LinearMap.zero_apply, smul_zero]
    have h5 : z = 0 := by
      change x' + (K s).field (Θ s w₀) - √(1 + x' ⬝ᵥ x') • (Γ s r).field (Θ s w₀) = 0
      rw [h4, h3]
      simp
    rw [h5, dotProduct_zero]
    positivity
  by_cases htd : t < d
  swap
  · rw [not_lt] at htd
    refine hzero (z₁ := z₀) (hrest _ ?_) (hCB hp) fun h2 => by
      linarith [h2.2, h.isFlat.le_sub, hζ.2]
    rintro ⟨p, hpC, hpz⟩
    have hs {p : EuclideanSpace ℝ (Fin 3)} (hp : p ∈ ball 0 B) : p ∈ (N.handle j).source :=
      (N.isScaled j).source_eq ▸ hp
    obtain rfl := (N.handle j).injOn (hs (hC₂B hpC)) (hs (hCB hp)) hpz
    have h2 := (hC₂ _ hpC).1
    rw [neckPoint_sq_add_sq, Real.sqrt_sq (H.radius_pos ht0.le).le,
      H.strictMono_radius.le_iff_le] at h2
    linarith
  have hl0 := hl (z₀.re, t)
  have hl1 : |l (z₀.re, t) * z₀.im| ≤ m₁⁻¹ * ‖z₀ - c₀‖ := by
    rw [abs_mul, abs_of_pos (hm₁.trans_le hl0.1)]
    gcongr
    exact hl0.2
  have hw₁ : w₀ = N.neck j (⟨z₀.re + E.curve (0, t) - c₀, l (z₀.re, t) * z₀.im⟩, t) :=
    hneck z₀ t ⟨ht0, htd⟩ (him.trans hz₀.1)
  have hmz : m₁⁻¹ * ‖z₀ - c₀‖ ≤ ζ / 2 := by
    rw [inv_mul_le_iff₀ hm₁]
    exact hz₀.2
  by_cases htI : t ∈ Icc (E.first - ζ / 2) (E.last + ζ / 2)
  swap
  · exact hzero hw₁ (hB _ (hl1.trans (by linarith [hζ.2])) ⟨ht0.le, htd.le⟩) htI
  -- the coordinates of the moved point
  let p' : ℂ × ℝ := (⟨z₀.re - c₀, l (z₀.re, t) * z₀.im⟩, t)
  have hp' : N.neck j (p'.1 + E.curve (0, p'.2), p'.2) = w₀ := by
    rw [hw₁]
    exact congrArg (N.neck j) (Prod.ext (Complex.ext (by simp [p']; ring) (by simp [p'])) rfl)
  have hp1 : ‖p'.1‖ ≤ m₁⁻¹ * ‖z₀ - c₀‖ := by
    refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
    rw [mul_pow, Complex.sq_norm, Complex.sq_norm, normSq_apply, normSq_apply]
    have h2 : (l (z₀.re, t)) ^ 2 ≤ m₁⁻¹ ^ 2 := pow_le_pow_left₀ (hm₁.le.trans hl0.1) hl0.2 2
    have h3 : 1 ≤ m₁⁻¹ ^ 2 := one_le_pow₀ ((one_le_inv₀ hm₁).2 hm1)
    simp only [p', sub_re, sub_im, ofReal_re, ofReal_im, sub_zero]
    nlinarith [sq_nonneg (z₀.re - c₀), sq_nonneg z₀.im]
  have h2 : ‖z‖ ≤ R * ‖z₀ - c₀‖ := by
    have h3 := hd2 p' ⟨mem_closedBall_zero_iff.2 (hp1.trans hmz), htI⟩ hp'
    calc ‖z‖ ≤ C₁ * |r| * ‖p'.1‖ := h3
      _ ≤ R * m₁ * (m₁⁻¹ * ‖z₀ - c₀‖) := by gcongr
      _ = _ := by field_simp
  have h3 : ‖z‖ ^ 2 ≤ R ^ 2 * ‖z₀ - c₀‖ ^ 2 := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) h2 2
  calc z ⬝ᵥ z ≤ δ' * (k * ‖z₀ - c₀‖ ^ 2) := by
        rw [hR2] at h3
        linarith
    _ ≤ _ := by gcongr

end SeibergWitten.HeegaardPlug
