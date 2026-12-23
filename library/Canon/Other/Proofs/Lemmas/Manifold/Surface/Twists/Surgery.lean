import Canon.Other.Proofs.Lemmas.Manifold.Surface.Twists.Corner
import Canon.Other.Proofs.Lemmas.Manifold.Surface.Twists.Loop
import Canon.Other.Proofs.Lemmas.Skein.CurveIsotopy

/-!
# The curve made of two arcs between two crossings

Two transverse curves cross at two points. The arc of the first between them and an arc of the
second, free of further crossings, make with rounded corners a simple closed curve. Away from the
corners it has the points of the two arcs, so it is transverse to every curve off the corners
which is transverse to both.

## Main results

* `Canon.exists_surgery`
-/

noncomputable section

open Set Function Filter
open scoped Manifold ContDiff Topology

namespace Canon

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {F : Type*} [TopologicalSpace F] [ChartedSpace H F]

namespace SimpleClosedCurve

/-- The velocity of a curve traversed affinely. -/
lemma mfderiv_affine_comp (γ : SimpleClosedCurve I F) (k c t : ℝ) :
    mfderiv 𝓘(ℝ) I (fun s => γ (k * s + c)) t (1 : ℝ) = k • γ.velocity (k * t + c) := by
  have hd : HasDerivAt (fun s : ℝ => k * s + c) k t := by
    simpa using ((hasDerivAt_id' t).const_mul k).add_const c
  have h := curveVelocity_comp (I := I) (γ := γ.toFun) (h := fun s => k * s + c) (t := t)
    (γ.contMDiff_toFun.mdifferentiableAt (by simp)) hd.differentiableAt
  rw [hd.deriv] at h
  exact h

/-- Negation is a change of parameter. -/
lemma isParameterChange_neg : IsParameterChange (fun t : ℝ => -t) where
  contDiff := contDiff_neg
  deriv_ne_zero t := by simp
  exists_shift := ⟨-1, .inr rfl, fun t => by push_cast; ring⟩

/-- The velocity of the reversed curve is the negative velocity. -/
lemma velocity_reparam_neg (γ : SimpleClosedCurve I F) (t : ℝ) :
    (γ.reparam _ isParameterChange_neg).velocity t = -γ.velocity (-t) := by
  change mfderiv 𝓘(ℝ) I (fun s => γ (-s)) t (1 : ℝ) = _
  rw [show (fun s : ℝ => γ (-s)) = fun s => γ (-1 * s + 0) from funext fun s => by simp]
  refine (γ.mfderiv_affine_comp (-1) 0 t).trans ?_
  simp
  rfl

/-- Transversality at a point does not change when a velocity is scaled. -/
lemma span_smul_pair {k : ℝ} (hk : k ≠ 0) (v w : E) :
    Submodule.span ℝ {k • v, w} = Submodule.span ℝ {v, w} := by
  rw [Submodule.span_insert, Submodule.span_insert,
    Submodule.span_singleton_smul_eq hk.isUnit]

end SimpleClosedCurve

variable {F : Type*} [TopologicalSpace F] [T2Space F]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F] [IsManifold (𝓡 2) ∞ F]

omit [T2Space F] [IsManifold (𝓡 2) ∞ F] in
/-- Composing a corner chart with the scaled corner, turned by a sign, gives nonzero velocity. -/
lemma mfderiv_cornerChart_ne_zero {κ : ℝ × ℝ → F} {ε σ c P t : ℝ} (hε : 0 < ε) (hσ : σ ≠ 0)
    (hP : P ≠ 0) {q : ℝ × ℝ} (hq : σ • corner ε (σ * (P * t - c)) = q)
    (hs : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ κ q)
    (hb : Bijective (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) κ q)) :
    mfderiv 𝓘(ℝ) (𝓡 2) (fun s => κ (σ • corner ε (σ * (P * s - c)))) t (1 : ℝ) ≠ 0 := by
  obtain ⟨d, hd, hcd⟩ := exists_hasDerivAt_corner hε (σ * (P * t - c))
  have hlin : HasDerivAt (fun s => σ * (P * s - c)) (σ * P) t := by
    simpa using (((hasDerivAt_id' t).const_mul P).sub_const c).const_mul σ
  have hg : HasDerivAt (fun s => σ • corner ε (σ * (P * s - c))) (σ • ((σ * P) • d)) t :=
    (hcd.scomp t hlin).const_smul σ
  subst hq
  change mfderiv 𝓘(ℝ) (𝓡 2) (κ ∘ fun s => σ • corner ε (σ * (P * s - c))) t (1 : ℝ) ≠ 0
  rw [mfderiv_comp (I' := 𝓘(ℝ, ℝ × ℝ)) t (hs.mdifferentiableAt (by simp))
    hg.differentiableAt.mdifferentiableAt, mfderiv_eq_fderiv, hg.hasFDerivAt.fderiv]
  intro h
  have h0 := hb.1 (a₁ := ContinuousLinearMap.toSpanSingleton ℝ (σ • ((σ * P) • d)) 1) (a₂ := 0)
    (by rw [map_zero]; exact h)
  have h0' : σ • ((σ * P) • d) = (0 : ℝ × ℝ) :=
    (ContinuousLinearMap.toSpanSingleton_apply_one ℝ _).symm.trans h0
  rw [smul_eq_zero, smul_eq_zero] at h0'
  rcases h0' with h0 | h0 | h0
  exacts [hσ h0, mul_ne_zero hσ hP h0, hd h0]

omit [T2Space F] [IsManifold (𝓡 2) ∞ F] in
/-- A point of an arc off a set which contains the ends of the arc lies away from the ends. -/
lemma mem_Icc_of_notMem {c : SimpleClosedCurve (𝓡 2) F} {N : Set F} {s₀ s₁ r x : ℝ}
    (h₀ : ∀ u, |u| < r → c (s₀ + u) ∈ N) (h₁ : ∀ u, |u| < r → c (s₁ + u) ∈ N) (hx : x ∈ Ioo s₀ s₁)
    (hN : c x ∉ N) : x ∈ Icc (s₀ + r) (s₁ - r) :=
  ⟨not_lt.1 fun h => hN (by
      have := h₀ (x - s₀) (by rw [abs_of_pos (sub_pos.2 hx.1)]; linarith)
      rwa [add_sub_cancel] at this),
    not_lt.1 fun h => hN (by
      have := h₁ (x - s₁) (by rw [abs_of_neg (sub_neg.2 hx.2)]; linarith)
      rwa [add_sub_cancel] at this)⟩

omit [T2Space F] [IsManifold (𝓡 2) ∞ F] in
/-- Two parameters of the rounded loop, each of which lies in a corner or on an arc at a known
place, coincide when their points do. -/
lemma eq_of_sorted {a b : SimpleClosedCurve (𝓡 2) F} {κ μ : ℝ × ℝ → F} {ρp ρq ε T : ℝ}
    (hε : 0 < ε) (hinjp : InjOn κ (Metric.ball 0 ρp)) (hinjq : InjOn μ (Metric.ball 0 ρq))
    {Vp Vq : Set F}
    (hp : ∀ q ∈ Metric.ball (0 : ℝ × ℝ) ρp,
      κ q ∈ Vp ∧ (∀ t, a t = κ q → q.2 = 0) ∧ ∀ t, b t = κ q → q.1 = 0)
    (hq : ∀ q ∈ Metric.ball (0 : ℝ × ℝ) ρq,
      μ q ∈ Vq ∧ (∀ t, a t = μ q → q.2 = 0) ∧ ∀ t, b t = μ q → q.1 = 0)
    (hV : Disjoint Vp Vq) (hp' : ∀ t, |t| < ε → corner ε t ∈ Metric.ball (0 : ℝ × ℝ) ρp)
    (hq' : ∀ t, |t - T| < ε → -corner ε (T - t) ∈ Metric.ball (0 : ℝ × ℝ) ρq)
    {x₀ x₁ φ₀ φ₁ : ℝ} (hx' : x₁ < x₀ + 1) (hφ' : φ₁ < φ₀ + 1)
    (hfree : ∀ t ∈ Ioo φ₀ φ₁, b t ∉ a.range) {g h : ℝ → ℝ} {i j : ℝ} {z w : F}
    (hi : (|i| < ε ∧ z = κ (corner ε i)) ∨ (|i - T| < ε ∧ z = μ (-corner ε (T - i))) ∨
      (∃ x ∈ Icc (x₀ + 2 * ε) (x₁ - 2 * ε), z = a x ∧ i = g x) ∨
      ∃ φ ∈ Icc (φ₀ + 2 * ε) (φ₁ - 2 * ε), z = b φ ∧ i = h φ)
    (hj : (|j| < ε ∧ w = κ (corner ε j)) ∨ (|j - T| < ε ∧ w = μ (-corner ε (T - j))) ∨
      (∃ x ∈ Icc (x₀ + 2 * ε) (x₁ - 2 * ε), w = a x ∧ j = g x) ∨
      ∃ φ ∈ Icc (φ₀ + 2 * ε) (φ₁ - 2 * ε), w = b φ ∧ j = h φ)
    (hzw : z = w) : i = j := by
  have hb : ∀ φ ∈ Icc (φ₀ + 2 * ε) (φ₁ - 2 * ε), φ ∈ Ioo φ₀ φ₁ := fun φ hφ =>
    ⟨by linarith [hφ.1], by linarith [hφ.2]⟩
  -- a point of a corner is on no arc
  have hc₁ : ∀ t, |t| < ε → ∀ x, a x ≠ κ (corner ε t) ∧ b x ≠ κ (corner ε t) := fun t ht x =>
    ⟨fun e => (corner_pos hε ht).2.ne' ((hp _ (hp' t ht)).2.1 x e),
      fun e => (corner_pos hε ht).1.ne' ((hp _ (hp' t ht)).2.2 x e)⟩
  have hc₂ : ∀ t, |t - T| < ε → ∀ x, a x ≠ μ (-corner ε (T - t)) ∧ b x ≠ μ (-corner ε (T - t)) :=
    fun t ht x => ⟨fun e => (corner_pos hε (abs_sub_comm T t ▸ ht)).2.ne'
        (neg_eq_zero.1 ((hq _ (hq' t ht)).2.1 x e)),
      fun e => (corner_pos hε (abs_sub_comm T t ▸ ht)).1.ne'
        (neg_eq_zero.1 ((hq _ (hq' t ht)).2.2 x e))⟩
  rcases hi with ⟨i₁, rfl⟩ | ⟨i₁, rfl⟩ | ⟨x, hx, rfl, rfl⟩ | ⟨φ, hφ, rfl, rfl⟩ <;>
    rcases hj with ⟨i₂, rfl⟩ | ⟨i₂, rfl⟩ | ⟨y, hy, rfl, rfl⟩ | ⟨ψ, hψ, rfl, rfl⟩
  · exact corner_injective hε (hinjp (hp' _ i₁) (hp' _ i₂) hzw)
  · exact (hV.ne_of_mem (hp _ (hp' _ i₁)).1 (hq _ (hq' _ i₂)).1 hzw).elim
  · exact ((hc₁ _ i₁ y).1 hzw.symm).elim
  · exact ((hc₁ _ i₁ ψ).2 hzw.symm).elim
  · exact (hV.ne_of_mem (hp _ (hp' _ i₂)).1 (hq _ (hq' _ i₁)).1 hzw.symm).elim
  · have := corner_injective hε (neg_injective (hinjq (hq' _ i₁) (hq' _ i₂) hzw))
    linarith
  · exact ((hc₂ _ i₁ y).1 hzw.symm).elim
  · exact ((hc₂ _ i₁ ψ).2 hzw.symm).elim
  · exact ((hc₁ _ i₂ x).1 hzw).elim
  · exact ((hc₂ _ i₂ x).1 hzw).elim
  · obtain ⟨m, hm⟩ := a.injective_mod x y hzw
    rw [int_eq_zero_of_abs_lt (m := m) (abs_lt.2 ⟨by linarith [hx.1, hx.2, hy.1, hy.2],
      by linarith [hx.1, hx.2, hy.1, hy.2]⟩), Int.cast_zero, add_zero] at hm
    rw [hm]
  · exact (hfree ψ (hb ψ hψ) ⟨x, hzw⟩).elim
  · exact ((hc₁ _ i₂ φ).2 hzw).elim
  · exact ((hc₂ _ i₂ φ).2 hzw).elim
  · exact (hfree φ (hb φ hφ) ⟨y, hzw.symm⟩).elim
  · obtain ⟨m, hm⟩ := b.injective_mod φ ψ hzw
    rw [int_eq_zero_of_abs_lt (m := m) (abs_lt.2 ⟨by linarith [hφ.1, hφ.2, hψ.1, hψ.2],
      by linarith [hφ.1, hφ.2, hψ.1, hψ.2]⟩), Int.cast_zero, add_zero] at hm
    rw [hm]

omit [T2Space F] [IsManifold (𝓡 2) ∞ F] in
/-- The path which follows the arcs and turns the two corners in the given charts, with its
formulas on five overlapping intervals. -/
lemma exists_roundedPath {a b : SimpleClosedCurve (𝓡 2) F} {κ μ : ℝ × ℝ → F}
    {x₀ x₁ φ₀ φ₁ ε T : ℝ} (hε : 0 < ε) (hT : T = x₁ - x₀ - 2 * ε) (hT' : 8 * ε ≤ x₁ - x₀)
    (hap : ∀ u, |u| < 5 * ε → κ (u, 0) = a (x₀ + u))
    (haq : ∀ u, |u| < 5 * ε → μ (u, 0) = a (x₁ + u))
    (hbp : ∀ u, |u| < 5 * ε → κ (0, u) = b (φ₀ + u))
    (hbq : ∀ u, |u| < 5 * ε → μ (0, u) = b (φ₁ + u)) :
    ∃ C : ℝ → F, (∀ t, t < -ε → -2 * ε ≤ t ∨ t ≤ -(3 / 2) * ε → C t = b (φ₀ + ε - t)) ∧
      (∀ t, -2 * ε < t → t < 2 * ε → C t = κ (corner ε t)) ∧
      (∀ t, ε < t → t < T - ε → C t = a (x₀ + ε + t)) ∧
      (∀ t, T - 2 * ε < t → t < T + 2 * ε → C t = μ (-corner ε (T - t))) ∧
      ∀ t, T + ε < t → C t = b (φ₁ - ε + T - t) := by
  set C : ℝ → F := fun t =>
    if t ≤ -(3 / 2) * ε then b (φ₀ + ε - t)
    else if t < 3 / 2 * ε then κ (corner ε t)
    else if t < T - 3 / 2 * ε then a (x₀ + ε + t)
    else if t < T + 3 / 2 * ε then μ (-corner ε (T - t))
    else b (φ₁ - ε + T - t) with hC
  -- the formulas on five overlapping intervals
  have hZ₁ : ∀ t, t < -ε → -2 * ε ≤ t ∨ t ≤ -(3 / 2) * ε → C t = b (φ₀ + ε - t) := fun t h h' => by
    simp only [hC]
    split_ifs with c₁ c₂
    · rfl
    · rw [corner_of_ge hε h.le, hbp _ (by rw [abs_of_pos] <;> linarith [hε])]
      ring_nf
    all_goals linarith
  have hZ₂ : ∀ t, -2 * ε < t → t < 2 * ε → C t = κ (corner ε t) := fun t h h' => by
    simp only [hC]
    split_ifs with c₁ c₂ c₃
    · rw [corner_of_ge hε (by linarith), hbp _ (by rw [abs_of_pos] <;> linarith [hε])]
      ring_nf
    · rfl
    · rw [corner_of_le hε (by linarith), hap _ (by rw [abs_of_pos] <;> linarith [hε])]
      ring_nf
    all_goals linarith
  have hZ₃ : ∀ t, ε < t → t < T - ε → C t = a (x₀ + ε + t) := fun t h h' => by
    simp only [hC]
    split_ifs with c₁ c₂ c₃ c₄
    · linarith
    · rw [corner_of_le hε h.le, hap _ (by rw [abs_of_pos] <;> linarith [hε])]
      ring_nf
    · rfl
    · rw [corner_of_le hε (by linarith : ε ≤ T - t), Prod.neg_mk, neg_zero,
        haq _ (by rw [abs_of_neg] <;> linarith [hε])]
      rw [hT]
      ring_nf
    · linarith
  have hZ₄ : ∀ t, T - 2 * ε < t → t < T + 2 * ε → C t = μ (-corner ε (T - t)) := fun t h h' => by
    simp only [hC]
    split_ifs with c₁ c₂ c₃ c₄
    · linarith
    · linarith
    · rw [corner_of_le hε (by linarith : ε ≤ T - t), Prod.neg_mk, neg_zero,
        haq _ (by rw [abs_of_neg] <;> linarith [hε])]
      rw [hT]
      ring_nf
    · rfl
    · rw [corner_of_ge hε (by linarith : T - t ≤ -ε), Prod.neg_mk, neg_zero,
        hbq _ (by rw [abs_of_neg] <;> linarith [hε])]
      ring_nf
  have hZ₅ : ∀ t, T + ε < t → C t = b (φ₁ - ε + T - t) := fun t h => by
    simp only [hC]
    split_ifs with c₁ c₂ c₃ c₄
    · linarith
    · linarith
    · linarith
    · rw [corner_of_ge hε (by linarith : T - t ≤ -ε), Prod.neg_mk, neg_zero,
        hbq _ (by rw [abs_of_neg] <;> linarith [hε])]
      ring_nf
    · rfl
  exact ⟨C, hZ₁, hZ₂, hZ₃, hZ₄, hZ₅⟩

/-- The loop along the two arcs with rounded corners: each of its points is near the crossings or
has a neighbourhood in it traversing one of the arcs affinely, and it covers the arcs away from
the crossings. -/
lemma exists_roundedLoop (o : ManifoldOrientation (𝓡 2) F)
    {a b : SimpleClosedCurve (𝓡 2) F} (ht : a.IsTransverse b) {x₀ x₁ φ₀ φ₁ : ℝ} (hx : x₀ < x₁)
    (hx' : x₁ < x₀ + 1) (hφ : φ₀ < φ₁) (hφ' : φ₁ < φ₀ + 1) (h₀ : a x₀ = b φ₀) (h₁ : a x₁ = b φ₁)
    (hfree : ∀ t ∈ Ioo φ₀ φ₁, b t ∉ a.range) {N : Set F} (hN : IsOpen N) (hN₀ : a x₀ ∈ N)
    (hN₁ : a x₁ ∈ N) :
    ∃ γ : SimpleClosedCurve (𝓡 2) F,
      (∀ t, γ t ∈ N ∨ ∃ s k d, k ≠ 0 ∧ γ t = γ s ∧ γ.velocity t = γ.velocity s ∧
        (((∀ᶠ r in 𝓝 s, γ r = a (k * r + d)) ∧ k * s + d ∈ Ioo x₀ x₁) ∨
          ((∀ᶠ r in 𝓝 s, γ r = b (k * r + d)) ∧ k * s + d ∈ Ioo φ₀ φ₁))) ∧
      (a.toFun '' Ioo x₀ x₁ ∪ b.toFun '' Ioo φ₀ φ₁) \ N ⊆ γ.range := by
  have hne : a x₀ ≠ a x₁ := fun h => by
    obtain ⟨m, hm⟩ := a.injective_mod x₀ x₁ h
    rw [int_eq_zero_of_abs_lt (m := m) (abs_lt.2 ⟨by linarith, by linarith⟩)] at hm
    simp at hm
    linarith
  obtain ⟨Vp, Vq, hVp, hVq, hpVp, hqVq, hV⟩ := t2_separation hne
  obtain ⟨κ, ρp, hρp, hinjp, hap, hbp, hp⟩ := exists_cornerChart o ht h₀ (hN.inter hVp)
    ⟨hN₀, hpVp⟩
  obtain ⟨μ, ρq, hρq, hinjq, haq, hbq, hq⟩ := exists_cornerChart o ht h₁ (hN.inter hVq)
    ⟨hN₁, hqVq⟩
  set L := x₁ - x₀ with hL
  set M := φ₁ - φ₀ with hM
  set ρ := min (min ρp ρq) (min L M) with hρ
  have hρ0 : 0 < ρ := lt_min (lt_min hρp hρq) (lt_min (by linarith) (by linarith))
  have hρLM : ρ ≤ L ∧ ρ ≤ M := ⟨(min_le_right _ _).trans (min_le_left _ _),
    (min_le_right _ _).trans (min_le_right _ _)⟩
  have hρpq : ρ ≤ ρp ∧ ρ ≤ ρq := ⟨(min_le_left _ _).trans (min_le_left _ _),
    (min_le_left _ _).trans (min_le_right _ _)⟩
  set ε := ρ / 10 with hεdef
  have hε : 0 < ε := by positivity
  set T := L - 2 * ε with hT
  set P := L + M - 4 * ε with hP
  have hP0 : 0 < P := by linarith
  have hcor : ∀ s, |s| ≤ 2 * ε → corner ε s ∈ Metric.ball (0 : ℝ × ℝ) ρp ∧
      -corner ε s ∈ Metric.ball (0 : ℝ × ℝ) ρq := fun s hs => by
    have h := (norm_corner_le hε s).trans (add_le_add_right hs ε)
    simp only [mem_ball_zero_iff, norm_neg]
    constructor <;> linarith [hρpq.1, hρpq.2]
  have hnap : ∀ u, |u| < ρ → a (x₀ + u) ∈ N := fun u hu => by
    rw [← hap u (hu.trans_le hρpq.1)]
    exact (hp _ (by simpa [Prod.norm_def] using hu.trans_le hρpq.1)).2.2.1.1
  have hnaq : ∀ u, |u| < ρ → a (x₁ + u) ∈ N := fun u hu => by
    rw [← haq u (hu.trans_le hρpq.2)]
    exact (hq _ (by simpa [Prod.norm_def] using hu.trans_le hρpq.2)).2.2.1.1
  have hnbp : ∀ u, |u| < ρ → b (φ₀ + u) ∈ N := fun u hu => by
    rw [← hbp u (hu.trans_le hρpq.1)]
    exact (hp _ (by simpa [Prod.norm_def] using hu.trans_le hρpq.1)).2.2.1.1
  have hnbq : ∀ u, |u| < ρ → b (φ₁ + u) ∈ N := fun u hu => by
    rw [← hbq u (hu.trans_le hρpq.2)]
    exact (hq _ (by simpa [Prod.norm_def] using hu.trans_le hρpq.2)).2.2.1.1
  obtain ⟨C, hZ₁, hZ₂, hZ₃, hZ₄, hZ₅⟩ := exists_roundedPath (a := a) (b := b) (κ := κ) (μ := μ)
    (x₁ := x₁) hε hT (by linarith only [hρLM.1, hεdef, hL, hε])
    (fun u hu => hap u (hu.trans_le (by linarith only [hρpq.1, hεdef, hε])))
    (fun u hu => haq u (hu.trans_le (by linarith only [hρpq.2, hεdef, hε])))
    (fun u hu => hbp u (hu.trans_le (by linarith only [hρpq.1, hεdef, hε])))
    (fun u hu => hbq u (hu.trans_le (by linarith only [hρpq.2, hεdef, hε])))
  -- the loop in the scaled parameter
  set c : ℝ → F := fun s => C (P * s) with hc
  have hev : ∀ (s : ℝ) {p : ℝ → Prop}, (∀ᶠ t in 𝓝 (P * s), p t) → ∀ᶠ r in 𝓝 s, p (P * r) :=
    fun s _ h => ((continuous_const.mul continuous_id).tendsto s).eventually h
  have hlocal : ∀ s, -5 * ε < P * s →
      (∃ k d, k ≠ 0 ∧ (∀ᶠ r in 𝓝 s, c r = a (k * r + d)) ∧ ε < P * s ∧ P * s < T - ε ∧
        k * s + d = x₀ + ε + P * s) ∨
      (∃ k d, k ≠ 0 ∧ (∀ᶠ r in 𝓝 s, c r = b (k * r + d)) ∧
        (P * s < -ε ∧ k * s + d = φ₀ + ε - P * s ∨
          T + ε < P * s ∧ k * s + d = φ₁ - ε + T - P * s)) ∨
      ((∀ᶠ r in 𝓝 s, c r = κ ((1 : ℝ) • corner ε (1 * (P * r - 0)))) ∧ |P * s| ≤ ε) ∨
      ((∀ᶠ r in 𝓝 s, c r = μ ((-1 : ℝ) • corner ε (-1 * (P * r - T)))) ∧ |P * s - T| ≤ ε) := by
    intro s hs
    rcases lt_or_ge (P * s) (-ε) with h₁ | h₁
    · refine .inr (.inl ⟨-P, φ₀ + ε, neg_ne_zero.2 hP0.ne', ?_, .inl ⟨h₁, by ring⟩⟩)
      filter_upwards [hev s (p := fun t => t < -ε) (gt_mem_nhds h₁)] with r hr
      rw [hc]
      simp only
      rw [hZ₁ _ hr (by rcases le_total (P * r) (-2 * ε) with h | h
                       · exact .inr (by linarith)
                       · exact .inl h)]
      ring_nf
    rcases le_or_gt (P * s) ε with h₂ | h₂
    · refine .inr (.inr (.inl ⟨?_, abs_le.2 ⟨h₁, h₂⟩⟩))
      filter_upwards [hev s (p := fun t => t ∈ Ioo (-2 * ε) (2 * ε))
        (Ioo_mem_nhds (by linarith) (by linarith))] with r hr
      simp only [hc, one_smul, one_mul, sub_zero]
      exact hZ₂ _ hr.1 hr.2
    rcases lt_or_ge (P * s) (T - ε) with h₃ | h₃
    · refine .inl ⟨P, x₀ + ε, hP0.ne', ?_, h₂, h₃, by ring⟩
      filter_upwards [hev s (p := fun t => t ∈ Ioo ε (T - ε)) (Ioo_mem_nhds h₂ h₃)] with r hr
      rw [hc]
      simp only
      rw [hZ₃ _ hr.1 hr.2]
      ring_nf
    rcases le_or_gt (P * s) (T + ε) with h₄ | h₄
    · refine .inr (.inr (.inr ⟨?_, abs_le.2 ⟨by linarith, by linarith⟩⟩))
      filter_upwards [hev s (p := fun t => t ∈ Ioo (T - 2 * ε) (T + 2 * ε))
        (Ioo_mem_nhds (by linarith) (by linarith))] with r hr
      simp only [hc, neg_smul, one_smul]
      rw [hZ₄ _ hr.1 hr.2]
      ring_nf
    · refine .inr (.inl ⟨-P, φ₁ - ε + T, neg_ne_zero.2 hP0.ne', ?_, .inr ⟨h₄, by ring⟩⟩)
      filter_upwards [hev s (p := fun t => T + ε < t) (lt_mem_nhds h₄)] with r hr
      rw [hc]
      simp only
      rw [hZ₅ _ hr]
      ring_nf
  set lo := -3 * ε / P with hlo
  have hPlo : P * lo = -3 * ε := by rw [hlo]; field_simp
  have hwin : ∀ {s}, lo ≤ s → -5 * ε < P * s := fun {s} h => by
    have := mul_le_mul_of_nonneg_left h hP0.le
    linarith
  have hsm : ∀ s ∈ Ioo (lo - ε / P) (lo + 1 + ε / P), ContMDiffAt 𝓘(ℝ) (𝓡 2) ∞ c s := by
    intro s hs
    have hs' : -5 * ε < P * s := by
      have := mul_lt_mul_of_pos_left hs.1 hP0
      rw [mul_sub, hPlo, mul_div_cancel₀ _ hP0.ne'] at this
      linarith
    rcases hlocal s hs' with ⟨k, d, -, he, -⟩ | ⟨k, d, -, he, -⟩ | ⟨he, hb'⟩ | ⟨he, hb'⟩
    · exact ((a.contMDiff_toFun _).comp s
        ((contDiff_const.mul contDiff_id).add contDiff_const).contMDiff.contMDiffAt
        ).congr_of_eventuallyEq he
    · exact ((b.contMDiff_toFun _).comp s
        ((contDiff_const.mul contDiff_id).add contDiff_const).contMDiff.contMDiffAt
        ).congr_of_eventuallyEq he
    · refine (((hp _ ?_).1).comp s (f := fun r => (1 : ℝ) • corner ε (1 * (P * r - 0)))
        (((contDiff_corner ε).comp (contDiff_const.mul ((contDiff_const.mul contDiff_id).sub
          contDiff_const))).const_smul _).contMDiff.contMDiffAt).congr_of_eventuallyEq he
      simpa using (hcor (P * s) (by linarith)).1
    · refine (((hq _ ?_).1).comp s (f := fun r => (-1 : ℝ) • corner ε (-1 * (P * r - T)))
        (((contDiff_corner ε).comp (contDiff_const.mul ((contDiff_const.mul contDiff_id).sub
          contDiff_const))).const_smul _).contMDiff.contMDiffAt).congr_of_eventuallyEq he
      simpa using (hcor (T - P * s) (by rw [abs_sub_comm]; linarith)).2
  have hper : ∀ s ∈ Ioo (lo - ε / P) (lo + ε / P), c (s + 1) = c s := by
    intro s hs
    have h₁ := mul_lt_mul_of_pos_left hs.1 hP0
    have h₂ := mul_lt_mul_of_pos_left hs.2 hP0
    rw [mul_sub, hPlo, mul_div_cancel₀ _ hP0.ne'] at h₁
    rw [mul_add, hPlo, mul_div_cancel₀ _ hP0.ne'] at h₂
    simp only [hc]
    rw [hZ₅ _ (by rw [mul_add]; linarith), hZ₁ _ (by linarith) (.inr (by linarith))]
    rw [hT, hP, hM]
    ring_nf
  -- every parameter of one period, sorted
  have hclass : ∀ s ∈ Ico lo (lo + 1),
      (|P * s| < ε ∧ c s = κ (corner ε (P * s))) ∨
      (|P * s - T| < ε ∧ c s = μ (-corner ε (T - P * s))) ∨
      (∃ x ∈ Icc (x₀ + 2 * ε) (x₁ - 2 * ε), c s = a x ∧ P * s = x - x₀ - ε) ∨
      ∃ φ ∈ Icc (φ₀ + 2 * ε) (φ₁ - 2 * ε), c s = b φ ∧
        P * s = if φ ≤ φ₀ + 4 * ε then φ₀ + ε - φ else φ₁ - ε + T - φ := by
    intro s hs
    have h₁ := mul_le_mul_of_nonneg_left hs.1 hP0.le
    have h₂ := mul_lt_mul_of_pos_left hs.2 hP0
    rw [hPlo] at h₁
    rw [mul_add, mul_one, hPlo] at h₂
    rcases le_or_gt (P * s) (-ε) with c₁ | c₁
    · refine .inr (.inr (.inr ⟨φ₀ + ε - P * s, ⟨by linarith, by linarith⟩, ?_, ?_⟩))
      · rcases c₁.eq_or_lt with e | e
        · simp only [hc]
          rw [hZ₂ _ (by linarith) (by linarith), corner_of_ge hε c₁,
            hbp _ (by rw [abs_of_pos] <;> linarith [hρpq.1])]
          ring_nf
        · exact hZ₁ _ e (by rcases le_total (P * s) (-2 * ε) with h | h
                            · exact .inr (by linarith)
                            · exact .inl h)
      · rw [if_pos (by linarith)]
        ring
    rcases lt_or_ge (P * s) ε with c₂ | c₂
    · exact .inl ⟨abs_lt.2 ⟨c₁, c₂⟩, hZ₂ _ (by linarith) (by linarith)⟩
    rcases le_or_gt (P * s) (T - ε) with c₃ | c₃
    · refine .inr (.inr (.inl ⟨x₀ + ε + P * s, ⟨by linarith, by linarith⟩, ?_, by ring⟩))
      rcases c₂.eq_or_lt with e | e
      · simp only [hc]
        rw [hZ₂ _ (by linarith) (by linarith), corner_of_le hε c₂,
          hap _ (by rw [abs_of_pos] <;> linarith [hρpq.1])]
        ring_nf
      rcases c₃.eq_or_lt with e' | e'
      · simp only [hc]
        rw [hZ₄ _ (by linarith) (by linarith), corner_of_le hε (by linarith), Prod.neg_mk, neg_zero,
          haq _ (by rw [abs_of_neg] <;> linarith [hρpq.2])]
        rw [hT, hL]
        ring_nf
      exact hZ₃ _ e e'
    rcases lt_or_ge (P * s) (T + ε) with c₄ | c₄
    · exact .inr (.inl ⟨abs_lt.2 ⟨by linarith, by linarith⟩, hZ₄ _ (by linarith) (by linarith)⟩)
    · refine .inr (.inr (.inr ⟨φ₁ - ε + T - P * s, ⟨by linarith, by linarith⟩, ?_, ?_⟩))
      · rcases c₄.eq_or_lt with e | e
        · simp only [hc]
          rw [hZ₄ _ (by linarith) (by linarith), corner_of_ge hε (by linarith), Prod.neg_mk,
            neg_zero, hbq _ (by rw [abs_of_neg] <;> linarith [hρpq.2])]
          ring_nf
        · exact hZ₅ _ e
      · rw [if_neg (by linarith)]
        ring
  have hinj : InjOn c (Ico lo (lo + 1)) := fun s hs r hr hsr => mul_left_cancel₀ hP0.ne'
    (eq_of_sorted hε hinjp hinjq (fun q hq => ⟨(hp q hq).2.2.1.2, (hp q hq).2.2.2⟩)
      (fun q hq' => ⟨(hq q hq').2.2.1.2, (hq q hq').2.2.2⟩) hV
      (fun t ht => (hcor t (by linarith)).1)
      (fun t ht => (hcor (T - t) (by rw [abs_sub_comm]; linarith)).2)
      hx' hφ' hfree (hclass s hs) (hclass r hr) hsr)
  have hd : ∀ s ∈ Ico lo (lo + 1), mfderiv 𝓘(ℝ) (𝓡 2) c s (1 : ℝ) ≠ 0 := by
    intro s hs
    rcases hlocal s (hwin hs.1) with ⟨k, d, hk, he, -⟩ | ⟨k, d, hk, he, -⟩ | ⟨he, hb'⟩ | ⟨he, hb'⟩
    · rw [EventuallyEq.mfderiv_eq he]
      exact fun h => smul_ne_zero hk (a.immersion _) ((a.mfderiv_affine_comp k d s).symm.trans h)
    · rw [EventuallyEq.mfderiv_eq he]
      exact fun h => smul_ne_zero hk (b.immersion _) ((b.mfderiv_affine_comp k d s).symm.trans h)
    · rw [EventuallyEq.mfderiv_eq he]
      have hm : (1 : ℝ) • corner ε (1 * (P * s - 0)) ∈ Metric.ball (0 : ℝ × ℝ) ρp := by
        simpa using (hcor (P * s) (by linarith)).1
      exact mfderiv_cornerChart_ne_zero hε one_ne_zero hP0.ne' rfl (hp _ hm).1 (hp _ hm).2.1
    · rw [EventuallyEq.mfderiv_eq he]
      have hm : (-1 : ℝ) • corner ε (-1 * (P * s - T)) ∈ Metric.ball (0 : ℝ × ℝ) ρq := by
        simpa using (hcor (T - P * s) (by rw [abs_sub_comm]; linarith)).2
      exact mfderiv_cornerChart_ne_zero hε (neg_ne_zero.2 one_ne_zero) hP0.ne' rfl (hq _ hm).1
        (hq _ hm).2.1
  obtain ⟨γ, hγ⟩ := exists_periodicLoop (div_pos hε hP0) hsm hper hinj hd
  have hval : ∀ s ∈ Ico lo (lo + 1), γ s = c s := fun s hs =>
    (hγ s (Ico_subset_Icc_self hs)).self_of_nhds
  refine ⟨γ, fun t => ?_, ?_⟩
  · set m := ⌊t - lo⌋
    have hs : t - m ∈ Ico lo (lo + 1) := ⟨by linarith [Int.floor_le (t - lo)],
      by linarith [Int.lt_floor_add_one (t - lo)]⟩
    have hw₁ := mul_le_mul_of_nonneg_left hs.1 hP0.le
    have hw₂ := mul_lt_mul_of_pos_left hs.2 hP0
    rw [hPlo] at hw₁
    rw [mul_add, mul_one, hPlo] at hw₂
    have hγt : γ t = γ (t - m) := by simpa using (γ.periodic.sub_int_mul_eq (x := t) m).symm
    have hvt : γ.velocity t = γ.velocity (t - m) := by
      conv_lhs => rw [← sub_add_cancel t (m : ℝ), γ.velocity_add_int]
    rcases hlocal _ (hwin hs.1) with ⟨k, d, hk, he, e₁, e₂, e₃⟩ | ⟨k, d, hk, he, hb'⟩ |
      ⟨he, hb'⟩ | ⟨he, hb'⟩
    · exact .inr ⟨_, k, d, hk, hγt, hvt,
        .inl ⟨EventuallyEq.trans (hγ _ (Ico_subset_Icc_self hs)) he,
        by rw [e₃]; constructor <;> linarith⟩⟩
    · refine .inr ⟨_, k, d, hk, hγt, hvt,
        .inr ⟨EventuallyEq.trans (hγ _ (Ico_subset_Icc_self hs)) he, ?_⟩⟩
      rcases hb' with ⟨e₁, e₂⟩ | ⟨e₁, e₂⟩ <;> rw [e₂] <;> constructor <;> linarith
    · refine .inl ?_
      rw [hγt, hval _ hs, he.self_of_nhds]
      exact (hp _ (by simpa using (hcor _ (by linarith)).1)).2.2.1.1
    · refine .inl ?_
      rw [hγt, hval _ hs, he.self_of_nhds]
      exact (hq _ (by
        simpa using (hcor (T - P * (t - m)) (by rw [abs_sub_comm]; linarith)).2)).2.2.1.1
  · rintro z ⟨hz, hzN⟩
    have hin : ∀ w, -3 * ε ≤ w → w < -3 * ε + P → C w = z → z ∈ γ.range := fun w h h' e =>
      ⟨w / P, by
        show γ _ = _
        rw [hval _ ⟨(le_div_iff₀ hP0).2 (by rw [mul_comm, hPlo]; exact h),
          (div_lt_iff₀ hP0).2 (by rw [mul_comm, mul_add, mul_one, hPlo]; exact h')⟩, hc, ← e]
        simp [mul_div_cancel₀ _ hP0.ne']⟩
    rcases hz with ⟨x, hx₂, rfl⟩ | ⟨φ, hφ₂, rfl⟩
    · obtain ⟨h₁, h₂⟩ := mem_Icc_of_notMem hnap hnaq hx₂ hzN
      refine hin (x - x₀ - ε) (by linarith only [h₁, hεdef, hε])
        (by linarith only [h₂, hεdef, hε, hP, hL, hρLM.2, hM]) ?_
      rw [hZ₃ _ (by linarith only [h₁, hεdef, hε]) (by linarith only [h₂, hεdef, hε, hT, hL])]
      ring_nf
    · obtain ⟨h₁, h₂⟩ := mem_Icc_of_notMem hnbp hnbq hφ₂ hzN
      refine hin (φ₁ - ε + T - φ) (by linarith only [h₂, hεdef, hε, hT, hρLM.1])
        (by linarith only [h₁, hεdef, hε, hT, hP, hM]) ?_
      rw [hZ₅ _ (by linarith only [h₂, hεdef, hε])]
      ring_nf

/-- The case in which the arc of the second curve is traversed forwards. -/
lemma exists_surgery_of_lt (o : ManifoldOrientation (𝓡 2) F) {U : Set F} (hU : IsOpen U)
    {a b : SimpleClosedCurve (𝓡 2) F} (ha : a.range ⊆ U) (hb : b.range ⊆ U)
    (ht : a.IsTransverse b) {x₀ x₁ φ₀ φ₁ : ℝ} (hx : x₀ < x₁) (hx' : x₁ < x₀ + 1) (hφ : φ₀ < φ₁)
    (hφ' : φ₁ < φ₀ + 1) (h₀ : a x₀ = b φ₀) (h₁ : a x₁ = b φ₁)
    (hfree : ∀ t ∈ Ioo φ₀ φ₁, b t ∉ a.range) {N : Set F} (hN : IsOpen N) (hN₀ : a x₀ ∈ N)
    (hN₁ : a x₁ ∈ N) :
    ∃ γ : SimpleClosedCurve (𝓡 2) F, γ.range ⊆ U ∧
      γ.range \ N = (a.toFun '' Ioo x₀ x₁ ∪ b.toFun '' Ioo φ₀ φ₁) \ N ∧
      ∀ g : SimpleClosedCurve (𝓡 2) F, Disjoint g.range N → a.IsTransverse g → b.IsTransverse g →
        γ.IsTransverse g := by
  obtain ⟨γ, hγ, hcover⟩ := exists_roundedLoop o ht hx hx' hφ hφ' h₀ h₁ hfree (hN.inter hU)
    ⟨hN₀, ha ⟨x₀, rfl⟩⟩ ⟨hN₁, ha ⟨x₁, rfl⟩⟩
  refine ⟨γ, range_subset_iff.2 fun t => ?_, ?_, fun g hgN hag hbg t u htu => ?_⟩
  · rcases hγ t with h | ⟨s, k, d, -, hts, -, ⟨he, -⟩ | ⟨he, -⟩⟩
    · exact h.2
    all_goals rw [show γ.toFun t = γ s from hts, he.self_of_nhds]
    exacts [ha ⟨_, rfl⟩, hb ⟨_, rfl⟩]
  · refine subset_antisymm ?_ fun z hz => ⟨hcover ⟨hz.1, fun h => hz.2 h.1⟩, hz.2⟩
    rintro _ ⟨⟨t, rfl⟩, htN⟩
    refine ⟨?_, htN⟩
    rcases hγ t with h | ⟨s, k, d, -, hts, -, ⟨he, hd⟩ | ⟨he, hd⟩⟩
    · exact absurd h.1 htN
    all_goals rw [show γ.toFun t = γ s from hts, he.self_of_nhds]
    exacts [.inl ⟨_, hd, rfl⟩, .inr ⟨_, hd, rfl⟩]
  · have hgz : γ t ∉ N := fun h => disjoint_left.1 hgN ⟨u, htu.symm⟩ h
    rcases hγ t with h | ⟨s, k, d, hk, hts, hvs, ⟨he, -⟩ | ⟨he, -⟩⟩
    · exact absurd h.1 hgz
    · have hv : γ.velocity s = k • a.velocity (k * s + d) := by
        rw [← a.mfderiv_affine_comp, SimpleClosedCurve.velocity, EventuallyEq.mfderiv_eq he]
        rfl
      rw [hvs, hv, SimpleClosedCurve.span_smul_pair hk]
      exact hag _ u (by rw [← htu, hts, he.self_of_nhds])
    · have hv : γ.velocity s = k • b.velocity (k * s + d) := by
        rw [← b.mfderiv_affine_comp, SimpleClosedCurve.velocity, EventuallyEq.mfderiv_eq he]
        rfl
      rw [hvs, hv, SimpleClosedCurve.span_smul_pair hk]
      exact hbg _ u (by rw [← htu, hts, he.self_of_nhds])

/-- From two transverse curves and two of their crossings which end an arc of the second curve
free of the first, a simple closed curve with the points of two arcs away from any given
neighbourhood of the crossings, transverse there to what is transverse to both. -/
theorem exists_surgery (o : ManifoldOrientation (𝓡 2) F) {U : Set F} (hU : IsOpen U)
    {a b : SimpleClosedCurve (𝓡 2) F} (ha : a.range ⊆ U) (hb : b.range ⊆ U)
    (ht : a.IsTransverse b) {x₀ x₁ φ₀ φ₁ : ℝ} (hx : x₀ < x₁) (hx' : x₁ < x₀ + 1)
    (hφ : φ₀ ≠ φ₁) (hφ' : |φ₁ - φ₀| < 1) (h₀ : a x₀ = b φ₀) (h₁ : a x₁ = b φ₁)
    (hfree : ∀ t ∈ uIoo φ₀ φ₁, b t ∉ a.range) {N : Set F} (hN : IsOpen N) (hN₀ : a x₀ ∈ N)
    (hN₁ : a x₁ ∈ N) :
    ∃ γ : SimpleClosedCurve (𝓡 2) F, γ.range ⊆ U ∧
      γ.range \ N = (a.toFun '' Ioo x₀ x₁ ∪ b.toFun '' uIoo φ₀ φ₁) \ N ∧
      ∀ g : SimpleClosedCurve (𝓡 2) F, Disjoint g.range N → a.IsTransverse g → b.IsTransverse g →
        γ.IsTransverse g := by
  obtain ⟨hd₁, hd₂⟩ := abs_lt.1 hφ'
  rcases hφ.lt_or_gt with h | h
  · rw [uIoo_of_lt h] at hfree ⊢
    exact exists_surgery_of_lt o hU ha hb ht hx hx' h (by linarith) h₀ h₁ hfree hN hN₀ hN₁
  set b' := b.reparam _ SimpleClosedCurve.isParameterChange_neg
  have hb'r : b'.range = b.range := b.range_reparam _
  have hneg : ∀ c : SimpleClosedCurve (𝓡 2) F, (∀ s t, c s = b t →
      Submodule.span ℝ {c.velocity s, b.velocity t} = ⊤) → ∀ s t, c s = b' t →
      Submodule.span ℝ {c.velocity s, b'.velocity t} = ⊤ := fun c hc s t hst => by
    rw [b.velocity_reparam_neg, pair_comm, ← neg_one_smul ℝ (b.velocity (-t)),
      SimpleClosedCurve.span_smul_pair (neg_ne_zero.2 one_ne_zero), pair_comm]
    exact hc s (-t) hst
  obtain ⟨γ, hγU, hγN, hγt⟩ := exists_surgery_of_lt o hU ha (hb'r ▸ hb) (hneg a ht) hx hx'
    (neg_lt_neg h) (by linarith) (h₀.trans (congrArg b.toFun (neg_neg φ₀).symm))
    (h₁.trans (congrArg b.toFun (neg_neg φ₁).symm))
    (fun t ht' => hfree (-t) (by rw [uIoo_of_gt h]; constructor <;> linarith [ht'.1, ht'.2]))
    hN hN₀ hN₁
  refine ⟨γ, hγU, ?_, fun g hgN hag hbg => hγt g hgN hag fun t u htu => ?_⟩
  · rw [hγN, uIoo_of_gt h, show b'.toFun '' Ioo (-φ₀) (-φ₁) = b.toFun '' Ioo φ₁ φ₀ by
      change (b.toFun ∘ Neg.neg) '' _ = _
      rw [image_comp, image_neg_Ioo, neg_neg, neg_neg]]
  · rw [b.velocity_reparam_neg, ← neg_one_smul ℝ (b.velocity (-t)),
      SimpleClosedCurve.span_smul_pair (neg_ne_zero.2 one_ne_zero)]
    exact hbg (-t) u htu

end Canon
