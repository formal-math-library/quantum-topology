/-
The speed of the fields that follow a holomorphic disc.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.CollarBounds
import Canon.Lemmas.SeibergWitten.HeegaardPlug.GuidedEdges
import Canon.Lemmas.SeibergWitten.HeegaardPlug.GuidedField
import Canon.Lemmas.SeibergWitten.HeegaardPlug.HolomorphicBoxes
import Canon.Lemmas.SeibergWitten.HeegaardPlug.LinePlane
import Canon.Lemmas.SeibergWitten.HeegaardPlug.RelativeEstimate
import Canon.Lemmas.SeibergWitten.HeegaardPlug.SlowField
import Canon.Lemmas.SeibergWitten.HeegaardPlug.SteepFactor

/-!
# The speed of guided fields

A field that follows a holomorphic disc moves with the edges of the disc. At early and late times
the edges hardly move. We show that the speed of the field falls exponentially.

## Main results

* `SeibergWitten.HeegaardPlug.AlignedField.IsGuided.hasDerivAt_field`: the speed behind the pages.
* `SeibergWitten.HeegaardPlug.AlignedField.exists_norm_deriv_field_le`
-/

open Filter HeegaardFloer Manifold Set SymmetricProductSpace Topology
open scoped ContDiff Manifold Matrix

noncomputable section

namespace SeibergWitten.HeegaardPlug

/-- A bound for the speed extends to the closure. -/
private theorem norm_deriv_le_of_mem_closure {X Y : Type*} [TopologicalSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {F : ℝ → X → Y} {D : Set X} {b : ℝ → ℝ}
    (hF : ∀ s, Continuous (F s)) (hb : Continuous b)
    (h : ∀ x ∈ D, ∀ s, ∃ v, HasDerivAt (fun s => F s x) v s ∧ ‖v‖ ≤ b s) {x : X}
    (hx : x ∈ closure D) (s : ℝ) : ‖deriv (fun s => F s x) s‖ ≤ b s := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨r, hr, hr'⟩ := Metric.eventually_nhds_iff_ball.1
    ((hb.tendsto s).eventually_le_const (lt_add_of_pos_right _ hε))
  refine norm_deriv_le_of_lip' ?_ ?_
  · obtain ⟨y, hy⟩ := closure_nonempty_iff.1 ⟨x, hx⟩
    obtain ⟨v, -, hv⟩ := h y hy s
    linarith [norm_nonneg v]
  filter_upwards [Metric.ball_mem_nhds s hr] with t ht
  have h1 : IsClosed {y | ‖F t y - F s y‖ ≤ (b s + ε) * ‖t - s‖} :=
    isClosed_le (((hF t).sub (hF s)).norm) continuous_const
  refine closure_minimal (fun y hy => ?_) h1 hx
  choose v hv hv' using h y hy
  exact (convex_ball s r).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun t _ => (hv t).hasDerivWithinAt) (fun t ht => (hv' t).trans (hr' t ht))
    (Metric.mem_ball_self hr) ht

/-- **The lengths behind the pages.** -/
theorem IsSqueeze.exists_turnSq_stripTurn_le {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S]
    {P : ℂ → S} {ν : ℂ × ℝ → ℂ} {w δ d : ℝ} (hν : IsSqueeze w δ P ν)
    (hP : ∀ z : ℂ, |z.im| < δ → Function.Injective (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) P z)) (hw : 0 < w)
    (hδ : 0 < δ) (hd : 2 < d) (H : Handle w d) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ᶠ μ in 𝓝[>] 0, ∀ D, IsNeck H μ D ν →
      let h := neckHeight H.stretch μ D
      ∀ p : ℂ × ℝ, p.2 ∈ Ioo 0 D → |p.1.im| ≤ δ / 2 → ∀ u,
        turnSq (stripTurn μ ν h p) u ≤ (R * stripNorm (h p.2) u) ^ 2 := by
  obtain ⟨k, hk, -, hk'⟩ := hν.exists_neckHeight_eq hδ H
  obtain ⟨R₁, hR₁, h1⟩ := hν.exists_collarHeight_le hδ hd H
  obtain ⟨R₂, hR₂, h2⟩ := hν.exists_stripTurn_le hP hw hδ hd H
  refine ⟨5 * R₂ ^ 3 * Real.exp 2, by positivity, ?_⟩
  filter_upwards [h1, h2, hk' (d + 2) 1 one_pos, self_mem_nhdsWithin] with μ h1 h2 h3 hμ D hD
  replace hμ : 0 < μ := hμ
  intro h p hp hz u
  obtain ⟨hg, -, -, hg1, -⟩ := h1 D hD p.2 hp.2.le
  have h4 := (h2 D hD p.2 hp.2.le p.1 hz).1
  have hh : 0 < h p.2 := neckHeight_pos H.stretch_pos hμ.ne' _
  have hg2 : collarHeight μ h p.2 ≤ Real.exp 2 * h p.2 := by
    rcases le_total μ (p.2 * 16) with h5 | h5
    · have h6 : 1 ≤ 32 * p.2 / μ - 1 := by
        have : 2 ≤ 32 * p.2 / μ := (le_div_iff₀ hμ).2 (by linarith)
        linarith
      rw [collarHeight, Real.smoothTransition.one_of_one_le h6, one_mul, add_sub_cancel]
      exact le_mul_of_one_le_left hh.le (Real.one_le_exp (by norm_num))
    · obtain ⟨h6, h7, -⟩ := h3 D hD
      have h8 : h 0 = k := by simpa using h7 0 (by nlinarith)
      have h9 : h p.2 = k * Real.exp (-2 * (p.2 / μ)) := by
        rw [← mul_div_assoc]
        exact h7 p.2 (by nlinarith [hp.1])
      have h10 : p.2 / μ ≤ 1 := (div_le_one hμ).2 (by linarith [hp.1])
      have h11 : 0 < p.2 / μ := div_pos hp.1 hμ
      have h12 : h p.2 ≤ h 0 := by
        rw [h9, h8]
        exact mul_le_of_le_one_right hk.le (Real.exp_le_one_iff.2 (by linarith))
      have h13 : h 0 ≤ Real.exp 2 * h p.2 := by
        rw [h9, h8, mul_left_comm, ← Real.exp_add]
        exact le_mul_of_one_le_right hk.le (Real.one_le_exp (by linarith))
      refine le_trans ?_ h13
      exact add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos
        (Real.smoothTransition.nonneg _) (by linarith))
  have h5 := (turnSq_bounds hg hR₂ h4 u.1).1
  have h6 : turnSq (stripTurn μ ν h p) u = turnSq (stripTurn μ ν h p) (u.1, 0) + u.2 ^ 2 := by
    simp [turnSq]
  have h7 : 0 < √(h p.2) := Real.sqrt_pos.2 hh
  have h8 : h p.2 * u.1.re ^ 2 + u.1.im ^ 2 / h p.2 + u.2 ^ 2 ≤ stripNorm (h p.2) u ^ 2 := by
    have e1 : (√(h p.2) * |u.1.re|) ^ 2 = h p.2 * u.1.re ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hh.le, sq_abs]
    have e2 : (|u.1.im| / √(h p.2)) ^ 2 = u.1.im ^ 2 / h p.2 := by
      rw [div_pow, Real.sq_sqrt hh.le, sq_abs]
    rw [← e1, ← e2, ← sq_abs u.2, stripNorm]
    have e3 : 0 ≤ √(h p.2) * |u.1.re| := by positivity
    have e4 : 0 ≤ |u.1.im| / √(h p.2) := by positivity
    nlinarith [abs_nonneg u.2, mul_nonneg e3 e4, mul_nonneg e3 (abs_nonneg u.2),
      mul_nonneg e4 (abs_nonneg u.2)]
  have h9 : 1 ≤ Real.exp 2 := Real.one_le_exp (by norm_num)
  have h10 : 1 ≤ 5 * R₂ ^ 3 := by linarith [one_le_pow₀ hR₂ (n := 3)]
  have h11 : 1 ≤ 5 * R₂ ^ 3 * Real.exp 2 := one_le_mul_of_one_le_of_one_le h10 h9
  calc _ ≤ 5 * R₂ ^ 3 * (Real.exp 2 * h p.2 * u.1.re ^ 2 + u.1.im ^ 2 / h p.2) + u.2 ^ 2 := by
        rw [h6]
        gcongr
        refine h5.trans ?_
        gcongr
        exact hg1 hp.1.le
    _ ≤ 5 * R₂ ^ 3 * (Real.exp 2 * h p.2 * u.1.re ^ 2 + Real.exp 2 * (u.1.im ^ 2 / h p.2)) +
        5 * R₂ ^ 3 * Real.exp 2 * u.2 ^ 2 := by
        gcongr
        · exact le_mul_of_one_le_left (by positivity) h9
        · exact le_mul_of_one_le_left (sq_nonneg _) h11
    _ = 5 * R₂ ^ 3 * Real.exp 2 * (h p.2 * u.1.re ^ 2 + u.1.im ^ 2 / h p.2 + u.2 ^ 2) := by ring
    _ ≤ (5 * R₂ ^ 3 * Real.exp 2) ^ 2 * stripNorm (h p.2) u ^ 2 := by
        gcongr
        exact le_self_pow₀ h11 two_ne_zero
    _ = _ := (mul_pow _ _ _).symm

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [TopologicalSpace S] [ChartedSpace ℂ S] {g : ℕ}
  {o : Manifold.Orientation (𝓡 3) M} {ι : S → M} {a b : Fin g → Circle → S}
  {c : OpenPartialHomeomorph S ℂ} {T L w : ℝ} {P : Fin g ⊕ Fin g → ℂ → S}
  {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ}

/-- The speed of a field in coordinates along the lines. -/
theorem AlignedField.IsGuided.hasDerivAt_field {thin : Set (S × ℝ)} {d : ℝ}
    {F : PlugField o ι a b c thin T L} {A : Set M} {H : Handle w d} {ε δ μ B K κ ℓ η : ℝ}
    {N : AlignedField F A H P ν ε δ μ B} {q : ℂ → SymmetricProductSpace S g} {G : ℝ → ExactField o}
    {ξ : Fin g ⊕ Fin g → ℝ × ℝ → ℂ} {V : Fin g ⊕ Fin g → ℝ × ℂ × ℝ → ℂ × ℝ}
    (h : N.IsGuided K κ ℓ η q G ξ V) {j : Fin g ⊕ Fin g} {p : ℂ × ℝ} (hp : p ∈ N.strip η j)
    (s : ℝ) : ∃ v, HasDerivAt (fun s => (G s).field (N.line j p)) v s ∧
      v ⬝ᵥ v = turnSq (N.turn j p) (fderiv ℝ (V j) (s, p) (1, 0)) := by
  set x := N.line j p
  let L : ℂ × ℝ →ₗ[ℝ] (Fin 3 → ℝ) :=
    (N.coord x).toLinearMap ∘ₗ (mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 3) (N.line j) p).toLinearMap
  have h1 (s : ℝ) : (G s).field x = -zeroSign j • L (V j (s, p)) := by
    have h2 := congrArg (N.coord x) (h.vector_field j s p hp)
    have h3 : (G s).vector ((G s).field x) x = N.vector ((G s).field x) x := by
      simp only [ExactField.vector, h.frame_eq]
    rw [h3, N.coord_vector, map_smul] at h2
    exact h2
  have ho := (N.isLineStrip_strip (fun j p hp => h.mem_lineDomain j p hp.1 hp.2.le) j).isOpen
  have h2 : HasDerivAt (fun s => V j (s, p)) (fderiv ℝ (V j) (s, p) (1, 0)) s :=
    HasFDerivAt.comp_hasDerivAt (f := fun s => (s, p)) s
      (((h.isGuide j).contDiffOn_field.contDiffAt ((isOpen_univ.prod ho).mem_nhds
        ⟨trivial, hp⟩)).differentiableAt (by simp)).hasFDerivAt
      ((hasDerivAt_id s).prodMk (hasDerivAt_const s p))
  have hσ : (zeroSign j : ℝ) = 1 ∨ (zeroSign j : ℝ) = -1 := by
    cases j
    exacts [.inl rfl, .inr rfl]
  refine ⟨-zeroSign j • L (fderiv ℝ (V j) (s, p) (1, 0)), ?_, ?_⟩
  · simp only [h1]
    exact (L.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt s h2).const_smul (-zeroSign j : ℝ)
  · have h3 := (h.isLineMap j p hp).dotProduct_coord (by rcases hσ with h | h <;> simp [h])
      (h.im_turn_pos j p hp) (fderiv ℝ (V j) (s, p) (1, 0))
    have h4 : -(zeroSign j : ℝ) * -zeroSign j = 1 := by rcases hσ with h | h <;> simp [h]
    rw [smul_dotProduct, dotProduct_smul, smul_smul, h4, one_smul]
    exact h3

/-- **Guided fields change slowly** at early and late times. -/
theorem AlignedField.exists_norm_deriv_field_le {δ₀ κ ℓ : ℝ} (hw : 0 < w) (hδ₀ : 0 < δ₀)
    (hP : ∀ j, IsCollar (range (Sum.elim a b j)) w δ₀ (P j) ∧ IsSqueeze w δ₀ (P j) (ν j))
    (hκ : 0 < κ) (hℓ : 0 < ℓ) (C : ℕ → ℝ) :
    ∃ d₀, ∀ d ≥ d₀, ∀ H : Handle w d, ∃ K : ℝ, ∀ H' : Handle w d, H'.stretch = H.stretch →
      H'.radius = H.radius → ∀ (thin : Set (S × ℝ)) (F : PlugField o ι a b c thin T L) (A : Set M)
        (ε δ B : ℝ), δ ∈ Ioc 0 δ₀ → H.radius (d + 1) + 1 ≤ B →
      ∃ η₁ : ℝ, 0 < η₁ ∧ ∀ η ∈ Ioc 0 η₁, ∀ᶠ μ in 𝓝[>] 0, ∀ (N : AlignedField F A H' P ν ε δ μ B)
        (f : Fin g ⊕ Fin g → ℝ × ℝ → ℂ), (∀ j, IsEdge (zeroSign j) κ (2 * ℓ) C (ν j) (f j)) →
        ∀ (K' : ℝ) (q : ℂ → SymmetricProductSpace S g) (G : ℝ → ExactField o)
          (ξ : Fin g ⊕ Fin g → ℝ × ℝ → ℂ),
          N.IsGuided K' κ ℓ η q G ξ (fun j => curlField (N.edgeForm η j (f j))) →
            ∀ s x, ‖deriv (fun s => (G s).field x) s‖ ≤ K * Real.exp (-κ * |s|) := by
  have hσ (j : Fin g ⊕ Fin g) : (zeroSign j : ℝ) = 1 ∨ (zeroSign j : ℝ) = -1 := by
    cases j
    exacts [.inl rfl, .inr rfl]
  refine ⟨3, fun d hd H => ?_⟩
  have hd2 : 2 < d := by linarith
  choose K₁ h1 using fun j => (hP j).2.exists_stripNorm_fderiv_curlField_le
    (hP j).1.injective_mfderiv hw hδ₀ (hσ j) hκ (by positivity : 0 < 2 * ℓ) C hd H
  choose R₁ hR₁ h2 using fun j => (hP j).2.exists_collarHeight_le hδ₀ hd2 H
  choose R₂ hR₂ h3 using fun j =>
    (hP j).2.exists_turnSq_stripTurn_le (hP j).1.injective_mfderiv hw hδ₀ hd2 H
  obtain ⟨K, hK⟩ := Finite.exists_le fun j => R₂ j * K₁ j
  refine ⟨max K 0, fun H' hS hR thin F A ε δ B hδ hB => ?_⟩
  obtain ⟨⟨η₀, hη₀⟩, hη₀'⟩ := Finite.exists_ge fun j =>
    (⟨δ₀ / 2 / R₁ j, div_pos (half_pos hδ₀) (one_pos.trans_le (hR₁ j))⟩ : Ioi (0 : ℝ))
  refine ⟨min η₀ 1, lt_min hη₀ one_pos, fun η hη => ?_⟩
  have hη' (j) : η ≤ δ₀ / 2 / R₁ j := (hη.2.trans (min_le_left _ _)).trans (hη₀' j)
  filter_upwards [eventually_all.2 fun j => h1 j η ⟨hη.1, hη.2.trans (min_le_right _ _)⟩,
    eventually_all.2 h2, eventually_all.2 h3, self_mem_nhdsWithin]
    with μ h1 h2 h3 hμ N f hf K' q G ξ hG s x
  replace hμ : 0 < μ := hμ
  have h4 (j) (p) (hp : p ∈ N.strip η j) (s : ℝ) :
      ∃ v, HasDerivAt (fun s => (G s).field (N.line j p)) v s ∧
        ‖v‖ ≤ max K 0 * Real.exp (-κ * |s|) := by
    obtain ⟨v, hv, hv'⟩ := hG.hasDerivAt_field hp s
    refine ⟨v, hv, ?_⟩
    have hh : N.height j = neckHeight H.stretch μ (N.delay j) := by rw [height, hS]
    have hneck : IsNeck H μ (N.delay j) (ν j) :=
      ⟨(N.isNeck hδ.1 j).le, hS ▸ (N.isNeck hδ.1 j).turn_eq⟩
    have hp' : p ∈ guideStrip η (N.delay j) (neckHeight H.stretch μ (N.delay j)) := hh ▸ hp
    obtain ⟨-, hg1, -, hg2, -⟩ := h2 j _ hneck p.2 hp.1.2.le
    have hη0 : η * neckHeight H.stretch μ (N.delay j) p.2 ≤ δ₀ / 2 := by
      have hR0 : 0 < R₁ j := one_pos.trans_le (hR₁ j)
      exact (mul_le_mul (hη' j) ((hg2 hp.1.1.le).trans hg1)
        (neckHeight_pos H.stretch_pos hμ.ne' _).le (by positivity)).trans_eq
          (div_mul_cancel₀ _ hR0.ne')
    have h4 := h1 j _ _ (hf j) hneck s p hp'
    have h5 := h3 j _ hneck p hp.1 (hp'.2.le.trans hη0)
    rw [← hh] at h4 h5
    change stripNorm (N.height j p.2) (fderiv ℝ (curlField (N.edgeForm η j (f j))) (s, p) (1, 0)) ≤
      _ at h4
    replace h5 := hv'.trans_le (h5 (fderiv ℝ (curlField (N.edgeForm η j (f j))) (s, p) (1, 0)))
    have h6 : 0 ≤ R₂ j * stripNorm (N.height j p.2)
        (fderiv ℝ (curlField (N.edgeForm η j (f j))) (s, p) (1, 0)) := by
      refine mul_nonneg (hR₂ j) ?_
      unfold stripNorm
      positivity
    have h7 : ‖v‖ ≤ R₂ j * stripNorm (N.height j p.2)
        (fderiv ℝ (curlField (N.edgeForm η j (f j))) (s, p) (1, 0)) := by
      refine (pi_norm_le_iff_of_nonneg h6).2 fun k => abs_le_of_sq_le_sq ?_ h6
      rw [sq]
      exact (Finset.single_le_sum (f := fun k => v k * v k) (fun k _ => mul_self_nonneg _)
        (Finset.mem_univ k)).trans h5
    calc ‖v‖ ≤ R₂ j * (K₁ j * Real.exp (-κ * |s|)) :=
          h7.trans (mul_le_mul_of_nonneg_left h4 (hR₂ j))
      _ = R₂ j * K₁ j * Real.exp (-κ * |s|) := (mul_assoc _ _ _).symm
      _ ≤ _ := by
        gcongr
        exact (hK j).trans (le_max_left _ _)
  by_cases hx : x ∈ closure (⋃ j, N.line j '' N.strip η j)
  · refine norm_deriv_le_of_mem_closure (F := fun s x => (G s).field x)
      (b := fun s => max K 0 * Real.exp (-κ * |s|)) (fun s => (G s).contMDiff.continuous)
        (by fun_prop) (fun y hy s => ?_) hx s
    obtain ⟨j, p, hp, rfl⟩ := mem_iUnion.1 hy
    exact h4 j p hp s
  · have h5 : (fun s => (G s).field x) = fun _ => N.field x := funext fun s =>
      ExactField.field_eq_of_eventually (by
        filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hx] with y hy
        exact hG.form_eq s y fun j p hp _ hpy =>
          hy (subset_closure (mem_iUnion.2 ⟨j, p, hp, hpy⟩))) fun k => by rw [hG.frame_eq s]
    rw [h5, deriv_const, norm_zero]
    positivity

end SeibergWitten.HeegaardPlug
