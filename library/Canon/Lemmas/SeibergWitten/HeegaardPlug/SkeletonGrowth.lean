/-
Sets that grow along the lines of a skeleton.
-/
import Canon.Lemmas.FloerAnalysis.SpinClass.GrownBalls
import Canon.Lemmas.SeibergWitten.HeegaardPlug.SkeletonField

/-!
# Sets that grow along the lines of a skeleton

A diffeomorphism that moves the points along the lines of a skeleton takes a neighbourhood of the
lines of a generator to a set that contains the first parts of all lines that begin at a zero and
the last parts of those that end at one.

## Main result

* `SeibergWitten.HeegaardPlug.Skeleton.IsField.exists_diffeomorph`
-/

open Filter FloerAnalysis.SpinClass Function HeegaardFloer.IsGeneratorSpinClass Manifold Set
open Topology
open scoped ContDiff Manifold

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] [TopologicalSpace S] [ChartedSpace ℂ S] {g : ℕ}
  {o : Manifold.Orientation (𝓡 3) M} {ι : S → M}
  {a b : Fin g → Circle → S} {K : Skeleton o ι a b} {w : (x : M) → TangentSpace (𝓡 3) x}

/-- The trajectory of a point of a line is the line. -/
theorem Skeleton.IsField.exists_line_eq (hK : K.IsField w)
    (hw : ContMDiff (𝓡 3) (𝓡 3).tangent ∞ fun q => (⟨q, w q⟩ : TangentBundle (𝓡 3) M)) {q : S × ℝ}
    (hq : q ∈ K.line.source) {γ : ℝ → M} (hγ : IsMIntegralCurve γ w) (h0 : γ 0 = K.line q) :
    (∀ t, ∃ s, (q.1, s) ∈ K.line.source ∧ γ t = K.line (q.1, s) ∧ (t ≤ 0 → s ≤ q.2) ∧
      (0 ≤ t → q.2 ≤ s)) ∧
      ∀ s, (q.1, s) ∈ K.line.source → ∃ t, γ t = K.line (q.1, s) ∧ (s ≤ q.2 → t ≤ 0) ∧
        (q.2 ≤ s → 0 ≤ t) := by
  have hmono : Monotone fun t => K.time (γ t) :=
    monotone_of_deriv_nonneg (fun t => (hasDerivAt_comp (K.contMDiff_time.mdifferentiable
      (by simp)) hγ t).differentiableAt) fun t => by
      rw [show (fun t => K.time (γ t)) = K.time ∘ γ from rfl,
        (hasDerivAt_comp (K.contMDiff_time.mdifferentiable (by simp)) hγ t).deriv]
      obtain h | h := eq_or_ne (w (γ t)) 0
      · rw [h]
        exact (map_zero _).ge
      · exact (hK.mfderiv_time_pos _ h).le
  obtain ⟨γ', hγ', -, hr⟩ := hK.exists_trajectory q.1
  obtain ⟨t₀, ht₀⟩ := hr.ge ⟨q, ⟨hq, rfl⟩, rfl⟩
  have h1 := FloerAnalysis.SpinBalls.curve_eq hw hγ (hγ'.comp_add t₀) (by simpa [ht₀] using h0)
  have h2 (t : ℝ) : γ t = γ' (t + t₀) := congrFun h1 t
  have ht {s : ℝ} (hs : (q.1, s) ∈ K.line.source) : K.time (K.line (q.1, s)) = s :=
    K.time_line _ hs
  have ht0 : K.time (γ 0) = q.2 := by rw [h0, K.time_line _ hq]
  constructor
  · intro t
    obtain ⟨⟨p, s⟩, ⟨hs, hp⟩, h⟩ := hr.le ⟨t + t₀, rfl⟩
    obtain rfl : p = q.1 := hp
    have h3 : K.time (γ t) = s := by rw [h2, ← h, ht hs]
    refine ⟨s, hs, by rw [h2, h], fun h4 => ?_, fun h4 => ?_⟩
    · rw [← h3, ← ht0]
      exact hmono h4
    · rw [← h3, ← ht0]
      exact hmono h4
  · intro s hs
    obtain ⟨t, h⟩ := hr.ge ⟨(q.1, s), ⟨hs, rfl⟩, rfl⟩
    have h3 : γ (t - t₀) = K.line (q.1, s) := by rw [h2, sub_add_cancel, h]
    obtain h4 | h4 := eq_or_ne s q.2
    · exact ⟨0, by rw [h0, h4], fun _ => le_rfl, fun _ => le_rfl⟩
    have h5 : K.time (γ (t - t₀)) = s := by rw [h3, ht hs]
    refine ⟨t - t₀, h3, fun h6 => ?_, fun h6 => ?_⟩
    · by_contra! h7
      exact h4 (h6.antisymm (by rw [← h5, ← ht0]; exact hmono h7.le))
    · by_contra! h7
      exact h4 (h6.antisymm' (by rw [← h5, ← ht0]; exact hmono h7.le))

variable [CompactSpace M] {H₁ H₂ : Set M}

/-- **Growing along the lines.** A diffeomorphism that moves the points along the lines, off the
closed set `D`, takes a neighbourhood of the lines of a generator to one that contains the first
parts of the lines that begin at a zero and the last parts of those that end at one. -/
theorem Skeleton.IsField.exists_diffeomorph (hK : K.IsField w)
    (hw : IsCompatibleField H₁ H₂ (fun i => ι ∘ a i) (fun i => ι ∘ b i) w)
    (ha : ∀ i, Continuous (ι ∘ a i)) (hb : ∀ i, Continuous (ι ∘ b i)) {x : Fin g → S}
    (σ τ : Equiv.Perm (Fin g)) (hxα : ∀ k, x k ∈ range (a (σ k)))
    (hxβ : ∀ k, x k ∈ range (b (τ k))) {D : Set M} (hD : IsClosed D)
    (hDa : Disjoint D (closure (K.line '' ({p | ∃ i, p ∈ range (a i)} ×ˢ Ioc 1 (5 / 4)))))
    (hDb : Disjoint D (closure (K.line '' ({p | ∃ i, p ∈ range (b i)} ×ˢ Ico (7 / 4) 2))))
    {O : Set M} (hO : IsOpen O)
    (hOx : ∀ γ, IsMIntegralCurve γ w → γ 0 ∈ range (ι ∘ x) → closure (range γ) ⊆ O) :
    ∃ Φ : M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M, (∀ p ∈ D, Φ p = p) ∧
      (∀ γ : ℝ → M, IsMIntegralCurve γ w → range γ ⊆ Φ '' range γ) ∧
      K.line '' ({p | ∃ i, p ∈ range (a i)} ×ˢ Ioc 1 (5 / 4)) ⊆ Φ '' O ∧
      K.line '' ({p | ∃ i, p ∈ range (b i)} ×ˢ Ico (7 / 4) 2) ⊆ Φ '' O := by
  have hs (p : S) {t : ℝ} (ht : t ∈ Ioo (1 : ℝ) 2) : (p, t) ∈ K.line.source := by
    rw [K.line_source]
    exact ⟨notMem_empty _, ⟨by linarith [ht.1], by linarith [ht.2]⟩,
      fun h => absurd ht.1 h.not_gt, fun h => absurd ht.2 h.not_gt⟩
  have h32 (p : S) : (p, (3 / 2 : ℝ)) ∈ K.line.source := hs p ⟨by norm_num, by norm_num⟩
  set A : Set M := closure (K.line '' ({p | ∃ i, p ∈ range (a i)} ×ˢ Ioc 1 (5 / 4)))
  set A' : Set M := closure (K.line '' ({p | ∃ i, p ∈ range (b i)} ×ˢ Ico (7 / 4) 2))
  have hAA' : Disjoint A A' := by
    have h1 : A ⊆ K.time ⁻¹' Iic (5 / 4) := closure_minimal (by
      rintro _ ⟨⟨p, t⟩, ⟨-, ht⟩, rfl⟩
      exact (K.time_line _ (hs p ⟨ht.1, by linarith [ht.2]⟩)).trans_le ht.2)
      (isClosed_Iic.preimage K.contMDiff_time.continuous)
    have h2 : A' ⊆ K.time ⁻¹' Ici (7 / 4) := closure_minimal (by
      rintro _ ⟨⟨p, t⟩, ⟨-, ht⟩, rfl⟩
      exact ht.1.trans_eq (K.time_line _ (hs p ⟨by linarith [ht.1], ht.2⟩)).symm)
      (isClosed_Ici.preimage K.contMDiff_time.continuous)
    refine disjoint_left.2 fun y hy hy' => ?_
    have h3 : K.time y ≤ 5 / 4 := h1 hy
    have h4 : 7 / 4 ≤ K.time y := h2 hy'
    linarith
  have hC {c : Circle → S} (hc : Continuous (ι ∘ c)) {t : ℝ} (ht : t ∈ Ioo (1 : ℝ) 2) :
      IsCompact (K.line '' (range c ×ˢ {t})) := by
    have h1 : Continuous c := by
      have h2 : c = fun s => (K.line.symm ((ι ∘ c) s)).1 := funext fun s => by
        rw [comp_apply, ← K.line_apply, K.line.left_inv (h32 _)]
      rw [h2]
      refine continuous_fst.comp (K.line.continuousOn_symm.comp_continuous hc fun s => ?_)
      rw [comp_apply, ← K.line_apply]
      exact K.line.map_source (h32 _)
    refine ((isCompact_range h1).prod isCompact_singleton).image_of_continuousOn
      (K.line.continuousOn.mono ?_)
    rintro ⟨p, t'⟩ ⟨-, rfl⟩
    exact hs p ht
  have hneg {γ : ℝ → M} (hγ : IsMIntegralCurve γ fun q => -w q) :
      IsMIntegralCurve (fun t => γ (-t)) w := by simpa using isMIntegralCurve_comp_neg hγ
  have hι (p : S) : K.line (p, 3 / 2) = ι p := K.line_apply p
  obtain ⟨Θ, -, hΘ0, hΘ, -, -⟩ := exists_flow hw.1
  -- the lines that end at a zero
  obtain ⟨Φ₁, hΦ₁, hΦ₁γ, hΦ₁O⟩ : ∃ Φ : M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M, (∀ p ∈ D ∪ A, Φ p = p) ∧
      (∀ γ : ℝ → M, IsMIntegralCurve γ w → range γ ⊆ Φ '' range γ) ∧ ∀ y ∈ K.line ''
        ({p | ∃ i, p ∈ range (b i)} ×ˢ Ico (7 / 4) 2), y ∈ Φ '' O := by
    obtain ⟨Φ, h1, h2, h3⟩ := exists_diffeomorph_of_isCompatibleField (f := fun y => -K.time y)
      K.contMDiff_time.neg (fun q hq => by
        have h := hK.mfderiv_time_pos q (neg_ne_zero.1 hq)
        have e : (show ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (-K.time) q (-w q)) =
            (show ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) K.time q (w q)) := by
          rw [mfderiv_neg]
          exact (congrArg Neg.neg (map_neg (mfderiv (𝓡 3) 𝓘(ℝ, ℝ) K.time q) (w q))).trans
            (neg_neg _)
        exact e ▸ h) (isCompatibleField_neg hw) (D := D ∪ A) (A := A')
      (C := fun i => K.line '' (range (b i) ×ˢ {7 / 4})) (O := O)
      (hD.union isClosed_closure) isClosed_closure (hDb.union_left hAA')
      (fun i => hC (hb i) ⟨by norm_num, by norm_num⟩) (fun i γ hγ h0 => by
        obtain ⟨⟨p, _⟩, ⟨hp, rfl⟩, h⟩ := h0
        obtain ⟨h1, h2⟩ := hK.exists_line_eq hw.1 (hs p (t := 7 / 4) ⟨by norm_num, by norm_num⟩)
          (hneg hγ) (by simpa using h.symm)
        refine ⟨?_, fun t ht => ?_⟩
        · obtain ⟨t, ht, -⟩ := h2 _ (h32 p)
          exact ⟨-t, by rw [ht, hι, range_comp]; exact mem_image_of_mem ι hp⟩
        · obtain ⟨s, hs1, hs2, -, hs3⟩ := h1 (-t)
          rw [neg_neg] at hs2
          rw [hs2]
          rw [K.line_source] at hs1
          exact subset_closure ⟨(p, s), ⟨⟨i, hp⟩, hs3 (by simpa using ht),
            not_le.1 fun h => hs1.2.2.2 h i hp⟩, rfl⟩) hO fun i => by
        obtain ⟨γ, hγ, h0, -⟩ := hK.exists_trajectory (x (τ.symm i))
        refine ⟨fun t => γ (-t), isMIntegralCurve_comp_neg hγ, ?_, ?_⟩
        · have h := hxβ (τ.symm i)
          rw [τ.apply_symm_apply] at h
          simp only [neg_zero, h0]
          exact (range_comp _ _).ge (mem_image_of_mem ι h)
        · rw [show (fun t => γ (-t)) = γ ∘ Neg.neg from rfl, neg_surjective.range_comp]
          exact hOx γ hγ ⟨_, h0.symm⟩
    refine ⟨Φ, h1, fun γ hγ => ?_, ?_⟩
    · have h := h2 _ (isMIntegralCurve_comp_neg hγ)
      rwa [show (fun t => γ (-t)) = γ ∘ Neg.neg from rfl, neg_surjective.range_comp] at h
    · rintro _ ⟨⟨p, t⟩, ⟨⟨i, hp⟩, ht⟩, rfl⟩
      have h4 := hs p (t := 7 / 4) ⟨by norm_num, by norm_num⟩
      obtain ⟨t', ht', -, h5⟩ := (hK.exists_line_eq hw.1 h4 (hΘ _) (hΘ0 _)).2 t
        (hs p ⟨by linarith [ht.1], ht.2⟩)
      have h6 := h3 i _ (isMIntegralCurve_comp_neg (hΘ (K.line (p, 7 / 4))))
        (by
          simp only [neg_zero, hΘ0]
          exact mem_image_of_mem K.line (mk_mem_prod hp (mem_singleton _)))
        (-t') (neg_nonpos.2 (h5 ht.1))
      rwa [neg_neg, ht'] at h6
  -- the lines that begin at a zero
  obtain ⟨Φ₂, hΦ₂, hΦ₂γ, hΦ₂O⟩ := exists_diffeomorph_of_isCompatibleField K.contMDiff_time
    hK.mfderiv_time_pos hw (D := D ∪ A') (A := A) (C := fun i => K.line '' (range (a i) ×ˢ {5 / 4}))
    (O := Φ₁ '' O) (hD.union isClosed_closure) isClosed_closure (hDa.union_left hAA'.symm)
    (fun i => hC (ha i) ⟨by norm_num, by norm_num⟩) (fun i γ hγ h0 => by
      obtain ⟨⟨p, _⟩, ⟨hp, rfl⟩, h⟩ := h0
      obtain ⟨h1, h2⟩ := hK.exists_line_eq hw.1 (hs p (t := 5 / 4) ⟨by norm_num, by norm_num⟩) hγ
        h.symm
      refine ⟨?_, fun t ht => ?_⟩
      · obtain ⟨t, ht, -⟩ := h2 _ (h32 p)
        exact ⟨t, by rw [ht, hι, range_comp]; exact mem_image_of_mem ι hp⟩
      · obtain ⟨s, hs1, hs2, hs3, -⟩ := h1 t
        rw [hs2]
        rw [K.line_source] at hs1
        exact subset_closure ⟨(p, s), ⟨⟨i, hp⟩, not_le.1 fun h => hs1.2.2.1 h i hp, hs3 ht⟩, rfl⟩)
    (Φ₁.toHomeomorph.isOpenMap _ hO) fun i => by
      obtain ⟨γ, hγ, h0, -⟩ := hK.exists_trajectory (x (σ.symm i))
      refine ⟨γ, hγ, ?_, ?_⟩
      · have h := hxα (σ.symm i)
        rw [σ.apply_symm_apply] at h
        rw [h0, range_comp]
        exact mem_image_of_mem ι h
      · refine (closure_mono (hΦ₁γ γ hγ)).trans ?_
        rw [← Φ₁.coe_toHomeomorph, ← Φ₁.toHomeomorph.image_closure]
        exact image_mono (hOx γ hγ ⟨_, h0.symm⟩)
  refine ⟨Φ₁.trans Φ₂, fun p hp => ?_, fun γ hγ => ?_, ?_, fun y hy => ?_⟩
  · rw [Φ₁.coe_trans, comp_apply, hΦ₁ p (Or.inl hp), hΦ₂ p (Or.inl hp)]
  · rw [Φ₁.coe_trans, image_comp]
    exact (hΦ₂γ γ hγ).trans (image_mono (hΦ₁γ γ hγ))
  · rintro _ ⟨⟨p, t⟩, ⟨⟨i, hp⟩, ht⟩, rfl⟩
    have h4 := hs p (t := 5 / 4) ⟨by norm_num, by norm_num⟩
    obtain ⟨t', ht', h5, -⟩ := (hK.exists_line_eq hw.1 h4 (hΘ _) (hΘ0 _)).2 t
      (hs p ⟨ht.1, by linarith [ht.2]⟩)
    rw [Φ₁.coe_trans, image_comp, ← ht']
    refine hΦ₂O i _ (hΘ _) ?_ t' (h5 ht.2)
    rw [hΘ0]
    exact mem_image_of_mem K.line (mk_mem_prod hp (mem_singleton _))
  · rw [Φ₁.coe_trans, image_comp]
    exact ⟨y, hΦ₁O y hy, hΦ₂ y (Or.inr (subset_closure hy))⟩

end SeibergWitten.HeegaardPlug
