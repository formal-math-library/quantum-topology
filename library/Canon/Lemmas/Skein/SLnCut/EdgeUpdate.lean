import Canon.Lemmas.Skein.SLnCut.SweepShift
import Canon.Lemmas.Skein.Wall.WallBoxes

/-!
# Changing one edge of a web near one end

An edge of a web may be changed near one end, keeping the framed end, if it meets nothing new
and its velocity there stays apart, modulo the framing, from those of the other edges.  A change
away from the points over the wall keeps a web good for given pushes.

## Main results

* `Skein.IsWebParam.exists_nhds_ends`: near a vertex a web consists of short pieces of edges.
* `Skein.IsWebParam.update_edge`: an edge changed near one end.
* `Skein.SLnCut.IsSweepGood.update_edge`: goodness of the changed web.
* `Skein.SLnCut.exists_bend_function`: the profiles of the changes.
-/

open scoped Manifold ContDiff Topology
open Set Filter Function

noncomputable section

namespace Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S]
  [IsManifold I ∞ S] {n nC nE : ℕ}
  {c : Fin nC → ℝ → TangentBundle (I.prod 𝓘(ℝ, ℝ)) (S × ℝ)}
  {e : Fin nE → ℝ → TangentBundle (I.prod 𝓘(ℝ, ℝ)) (S × ℝ)}

/-- Near an end a web consists of the pieces of its edges near their ends there. -/
theorem IsWebParam.exists_nhds_ends [T2Space S] (h : IsWebParam n c e) (x : Fin nE × Bool)
    {η : ℝ} (hη : 0 < η) :
    ∃ N, IsOpen N ∧ (endFrame e x).proj ∈ N ∧ (∀ i t, (c i t).proj ∉ N) ∧
      ∀ j, ∀ t ∈ Icc (0 : ℝ) 1, (e j t).proj ∈ N →
        ∃ y, y.1 = j ∧ (endFrame e y).proj = (endFrame e x).proj ∧ |t - endTime y.2| < η := by
  set P : Fin nE → Set ℝ := fun j => {t ∈ Icc (0 : ℝ) 1 |
    ∀ b, (endFrame e (j, b)).proj = (endFrame e x).proj → η ≤ |t - endTime b|}
  set Q : Set (S × ℝ) :=
    (⋃ i, (fun t => (c i t).proj) '' Icc (0 : ℝ) 1) ∪ ⋃ j, (fun t => (e j t).proj) '' P j
  have hPc : ∀ j, IsCompact (P j) := fun j => by
    refine isCompact_Icc.inter_right ?_
    have h1 : IsClosed (⋂ b, ⋂ (_ : (endFrame e (j, b)).proj = (endFrame e x).proj),
        {t : ℝ | η ≤ |t - endTime b|}) :=
      isClosed_iInter fun b => isClosed_iInter fun _ =>
        isClosed_le continuous_const (continuous_id.sub continuous_const).abs
    refine (congrArg IsClosed (?_ : _ = _)).mpr h1
    ext t
    simp only [mem_iInter, mem_ofPred_eq]
    rfl
  have hQ : IsClosed Q := ((isCompact_iUnion fun i => isCompact_Icc.image_of_continuousOn
    ((h.1 i).1.1.continuousOn.mono (subset_univ _))).union (isCompact_iUnion fun j =>
      (hPc j).image_of_continuousOn ((h.2.1 j).1.1.continuousOn.mono fun t ht => ht.1))).isClosed
  have hb : endTime x.2 ∈ Icc (0 : ℝ) 1 := by cases x.2 <;> simp [endTime]
  refine ⟨Qᶜ, hQ.isOpen_compl, ?_, fun i t ht => ht (.inl (mem_iUnion.2 ⟨i, Int.fract t,
    ⟨Int.fract_nonneg t, (Int.fract_lt_one t).le⟩, ?_⟩)), fun j t ht htN => ?_⟩
  · rintro (hx | hx) <;> obtain ⟨k, t, ht, hk⟩ := mem_iUnion.1 hx
    · exact h.2.2.2.1 k x.1 t (endTime x.2) hb hk
    · rcases h.2.2.2.2.1 k x.1 t ht.1 (endTime x.2) hb hk with ⟨rfl, rfl⟩ | ⟨h1, -, -⟩
      · exact absurd (ht.2 x.2 rfl) (by simp [not_le.2 hη])
      · rcases h1 with rfl | rfl
        · exact absurd (ht.2 false hk) (by simp [endTime, not_le.2 hη])
        · exact absurd (ht.2 true hk) (by simp [endTime, not_le.2 hη])
  · have h1 : Periodic (c i) 1 := (h.1 i).2.1
    show (c i (Int.fract t)).proj = (c i t).proj
    rw [Int.fract]
    simpa using congrArg Bundle.TotalSpace.proj (h1.sub_int_mul_eq (x := t) ⌊t⌋)
  · by_contra hcon
    push Not at hcon
    exact htN (.inr (mem_iUnion.2 ⟨j, t, ⟨ht, fun b hbx => hcon (j, b) rfl hbx⟩, rfl⟩))

omit [IsManifold I ∞ S] in
/-- An edge which is changed only near one of its ends, where it stays, has the same ends. -/
theorem endFrame_update_edge (j₀ : Fin nE) (bb : Bool) {η : ℝ} (hη : η ≤ 1 / 2)
    {g : ℝ → TangentBundle (I.prod 𝓘(ℝ, ℝ)) (S × ℝ)}
    (hb : g (endTime bb) = e j₀ (endTime bb))
    (hout : ∀ t, η ≤ |t - endTime bb| → g t = e j₀ t) (y : Fin nE × Bool) :
    endFrame (update e j₀ g) y = endFrame e y := by
  obtain ⟨j, b⟩ := y
  simp only [endFrame]
  rcases eq_or_ne j j₀ with rfl | hj
  · rw [update_self]
    rcases eq_or_ne b bb with rfl | h
    · exact hb
    · refine hout _ (hη.trans ?_)
      cases b <;> cases bb <;> simp [endTime] at h ⊢ <;> norm_num
  · rw [update_of_ne hj]

omit [IsManifold I ∞ S] in
/-- Off the closed window a changed edge has the old velocity. -/
theorem curveVelocity_eq_of_eq_outside {F g : ℝ → TangentBundle (I.prod 𝓘(ℝ, ℝ)) (S × ℝ)}
    {b η : ℝ} (hout : ∀ t, η ≤ |t - b| → g t = F t) {s : Set ℝ} {t : ℝ} (ht : η < |t - b|) :
    @Eq (E × ℝ) (curveVelocity g s t) (curveVelocity F s t) := by
  have heq : (fun r => (g r).proj) =ᶠ[𝓝[s] t] fun r => (F r).proj := by
    filter_upwards [mem_nhdsWithin_of_mem_nhds ((isOpen_lt continuous_const
      (continuous_id.sub continuous_const).abs).mem_nhds ht)] with z hz
    rw [hout z (le_of_lt hz)]
  exact congrArg (fun L : ℝ →L[ℝ] E × ℝ => L 1)
    (heq.mfderivWithin_eq (congrArg Bundle.TotalSpace.proj (hout t ht.le)))

/-- **Changing an edge near one end.**  An edge of a web may be replaced by a framed curve which
differs from it only near one end, has there the same framed end and, modulo multiples of the
framing, a velocity on a ray different from those of the other edges, and meets the web near this
end only there. -/
theorem IsWebParam.update_edge (h : IsWebParam n c e) (j₀ : Fin nE) (bb : Bool) {η : ℝ}
    (hη : η < 1 / 2) {g : ℝ → TangentBundle (I.prod 𝓘(ℝ, ℝ)) (S × ℝ)}
    (hg : IsFramedCurve g (Icc 0 1)) (hb : g (endTime bb) = e j₀ (endTime bb))
    (hout : ∀ t, η ≤ |t - endTime bb| → g t = e j₀ t)
    (hv : ∀ y, (endFrame e y).proj = (endFrame e (j₀, bb)).proj → y ≠ (j₀, bb) →
      (endFrame e y).proj.1 ∈ I.interior S → ∀ a r : ℝ, 0 < a →
      endVelocity e y ≠ a • endVelocity (update e j₀ g) (j₀, bb) + r • endFraming e (j₀, bb))
    (hint : ∀ t ∈ Icc (0 : ℝ) 1, |t - endTime bb| < η → (g t).proj.1 ∈ I.interior S)
    (hcirc : ∀ i t, ∀ t' ∈ Icc (0 : ℝ) 1, |t' - endTime bb| < η → (c i t).proj ≠ (g t').proj)
    (hmeet : ∀ t ∈ Icc (0 : ℝ) 1, |t - endTime bb| < η → ∀ j, j ≠ j₀ → ∀ t' ∈ Icc (0 : ℝ) 1,
      (g t).proj = (e j t').proj → t = endTime bb ∧ t' = endTime bb)
    (hself : ∀ t ∈ Icc (0 : ℝ) 1, |t - endTime bb| < η → ∀ t' ∈ Icc (0 : ℝ) 1,
      (g t).proj = (g t').proj → t = t') :
    IsWebParam n c (update e j₀ g) := by
  have hef := endFrame_update_edge j₀ bb hη.le hb hout
  have hb01 : endTime bb = 0 ∨ endTime bb = 1 := by cases bb <;> simp [endTime]
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
  have hfr : ∀ y, @Eq (E × ℝ) (endFraming (update e j₀ g) y) (endFraming e y) := fun y =>
    congrArg (fun z : TangentBundle (I.prod 𝓘(ℝ, ℝ)) (S × ℝ) => (z.2 : E × ℝ)) (hef y)
  have hev : ∀ y, y ≠ (j₀, bb) →
      @Eq (E × ℝ) (endVelocity (update e j₀ g) y) (endVelocity e y) := by
    rintro ⟨j, b⟩ hy
    rcases eq_or_ne j j₀ with rfl | hj
    · have hbb : b ≠ bb := fun h => hy (by rw [h])
      rw [endVelocity, endVelocity, update_self]
      refine curveVelocity_eq_of_eq_outside hout ?_
      cases b <;> cases bb <;> simp [endTime] at hbb ⊢ <;> linarith
    · rw [endVelocity, endVelocity, update_of_ne hj]
  have hedge : ∀ j, j ≠ j₀ → ∀ t ∈ Icc (0 : ℝ) 1, ∀ t' ∈ Icc (0 : ℝ) 1,
      (g t).proj = (e j t').proj →
        (t = 0 ∨ t = 1) ∧ (t' = 0 ∨ t' = 1) ∧ (g t).proj.1 ∈ I.interior S := by
    intro j hj t ht t' ht' heq
    rcases le_or_gt η |t - endTime bb| with htb | htb
    · rw [hout t htb] at heq ⊢
      rcases h5 j₀ j t ht t' ht' heq with ⟨k, -⟩ | k
      exacts [absurd k.symm hj, k]
    · obtain ⟨rfl, rfl⟩ := hmeet t ht htb j hj t' ht' heq
      exact ⟨hb01, hb01, hint _ ht htb⟩
  refine ⟨h1, fun j => ?_, h3, fun i j t t' ht' => ?_, fun j j' t ht t' ht' heq => ?_, ?_, ?_, ?_⟩
  · rcases eq_or_ne j j₀ with rfl | hj
    · rw [update_self]
      refine ⟨hg, fun t ht => ?_⟩
      rcases le_or_gt η |t - endTime bb| with htb | htb
      · rw [hout t htb]; exact (h2 j).2 t ht
      · exact hint t (Ioo_subset_Icc_self ht) htb
    · rw [update_of_ne hj]; exact h2 j
  · rcases eq_or_ne j j₀ with rfl | hj
    · rw [update_self]
      rcases le_or_gt η |t' - endTime bb| with htb | htb
      · rw [hout t' htb]; exact h4 i j t t' ht'
      · exact hcirc i t t' ht' htb
    · rw [update_of_ne hj]; exact h4 i j t t' ht'
  · rcases eq_or_ne j j₀ with rfl | hj
    · rw [update_self] at heq ⊢
      rcases eq_or_ne j' j with rfl | hj'
      · rw [update_self] at heq
        rcases le_or_gt η |t - endTime bb| with htb | htb
        · rcases le_or_gt η |t' - endTime bb| with htb' | htb'
          · rw [hout t htb, hout t' htb'] at heq
            rw [hout t htb]
            exact h5 j' j' t ht t' ht' heq
          · exact .inl ⟨rfl, (hself t' ht' htb' t ht heq.symm).symm⟩
        · exact .inl ⟨rfl, hself t ht htb t' ht' heq⟩
      · rw [update_of_ne hj'] at heq
        exact .inr (hedge j' hj' t ht t' ht' heq)
    · rw [update_of_ne hj] at heq ⊢
      rcases eq_or_ne j' j₀ with rfl | hj'
      · rw [update_self] at heq
        obtain ⟨k1, k2, k3⟩ := hedge j hj t' ht' t ht heq.symm
        exact .inr ⟨k2, k1, heq ▸ k3⟩
      · rw [update_of_ne hj'] at heq
        exact h5 j j' t ht t' ht' heq
  · simpa only [hef, hfr] using h6
  · simpa only [hef] using h7
  · intro y hy
    rw [hef] at hy
    obtain ⟨k1, k2⟩ := h8 y hy
    simp only [hef]
    refine ⟨k1, fun z hz => ?_⟩
    obtain ⟨m1, m2, m3⟩ := k2 z hz
    rcases eq_or_ne z y with rfl | hzy
    · exact ⟨m1, m2, .inl rfl⟩
    refine ⟨m1, m2, .inr fun a r ha heq => ?_⟩
    rw [hfr] at heq
    by_cases hy0 : y = (j₀, bb)
    · subst hy0
      rw [hev z hzy] at heq
      exact hv z hz hzy (hz ▸ hy) a r ha heq
    rw [hev y hy0] at heq
    by_cases hz0 : z = (j₀, bb)
    · subst hz0
      have hfz : endFraming e (j₀, bb) = endFraming e y :=
        congrArg (fun w : TangentBundle (I.prod 𝓘(ℝ, ℝ)) (S × ℝ) => (w.2 : E × ℝ)) m2
      refine hv y hz.symm (Ne.symm hzy) hy a⁻¹ (-(r / a)) (inv_pos.2 ha) ?_
      rw [heq, hfz, smul_add, smul_smul, smul_smul, inv_mul_cancel₀ ha.ne', one_smul]
      module
    · rw [hev z hz0] at heq
      exact (m3.resolve_left hzy) a r ha heq

/-- Changing an edge at times at which the web is off the wall after the pushes keeps it good. -/
theorem SLnCut.IsSweepGood.update_edge {A : Set S} {ψ : EuclideanSpace ℝ (Fin 3) → S × ℝ}
    {χ : EuclideanSpace ℝ (Fin 3) → ℝ} {K : Set (S × ℝ)} {T : Set (ℝ × ℝ)}
    (h : SLnCut.IsSweepGood n A ψ χ K T c e) {j₀ : Fin nE}
    {g : ℝ → TangentBundle (I.prod 𝓘(ℝ, ℝ)) (S × ℝ)}
    (hp : IsWebParam n c (update e j₀ g))
    (hends : ∀ y, endFrame (update e j₀ g) y = endFrame e y)
    (hg : ∀ t ∈ Icc (0 : ℝ) 1, (∀ᶠ z in 𝓝 t, g z = e j₀ z) ∨ ((g t).proj ∈ interior K ∧
      ∀ a ∈ T, (SLnCut.wallPush ψ χ a (g t).proj).1 ∉ A)) :
    SLnCut.IsSweepGood n A ψ χ K T c (update e j₀ g) := by
  refine ⟨hp, fun p hp' => ?_, fun a ha => ?_⟩
  · rcases SLnCut.mem_fst_webFrames_iff.1 hp' with ⟨i, t, rfl⟩ | ⟨j, t, ht, rfl⟩
    · exact h.2.1 (SLnCut.mem_fst_webFrames_iff.2 (.inl ⟨i, t, rfl⟩))
    · rcases eq_or_ne j j₀ with rfl | hj
      · rw [update_self]
        rcases hg t ht with h1 | h1
        · rw [h1.self_of_nhds]
          exact h.2.1 (SLnCut.mem_fst_webFrames_iff.2 (.inr ⟨j, t, ht, rfl⟩))
        · exact h1.1
      · rw [update_of_ne hj]
        exact h.2.1 (SLnCut.mem_fst_webFrames_iff.2 (.inr ⟨j, t, ht, rfl⟩))
  obtain ⟨P1, P2, P3, P4⟩ := h.2.2 a ha
  have hold : ∀ j, ∀ t ∈ Icc (0 : ℝ) 1, (SLnCut.wallPush ψ χ a (update e j₀ g j t).proj).1 ∈ A →
      ∀ᶠ z in 𝓝 t, update e j₀ g j z = e j z := by
    intro j t ht hA
    rcases eq_or_ne j j₀ with rfl | hj
    · rw [update_self] at hA ⊢
      rcases hg t ht with h1 | h1
      exacts [h1, absurd hA (h1.2 a ha)]
    · exact .of_forall fun z => by rw [update_of_ne hj]
  refine ⟨fun y => ?_, P2, fun j t ht hA => ?_, fun p hp' p' hp'' hpA hpA' => ?_⟩
  · show (SLnCut.wallPush ψ χ a (endFrame (update e j₀ g) y).proj).1 ∉ A
    rw [hends]
    exact P1 y
  · have h1 := hold j t (Ioo_subset_Icc_self ht) hA
    refine IsTransverseAtB.congr_of_eventuallyEq (P3 j t ht ?_) ?_
    · show (SLnCut.wallPush ψ χ a (e j t).proj).1 ∈ A
      rw [← h1.self_of_nhds]
      exact hA
    · filter_upwards [h1] with z hz
      show (SLnCut.wallPush ψ χ a (update e j₀ g j z).proj).1 = _
      rw [hz]
      rfl
  · have hconv : ∀ p ∈ Sigma.fst '' webFrames (SLnCut.moved (SLnCut.wallPush ψ χ a) c)
        (SLnCut.moved (SLnCut.wallPush ψ χ a) (update e j₀ g)), p.1 ∈ A →
        p ∈ Sigma.fst '' webFrames (SLnCut.moved (SLnCut.wallPush ψ χ a) c)
          (SLnCut.moved (SLnCut.wallPush ψ χ a) e) := by
      intro p hp' hpA
      rcases SLnCut.mem_fst_webFrames_iff.1 hp' with ⟨i, t, h1⟩ | ⟨j, t, ht, h1⟩
      · exact SLnCut.mem_fst_webFrames_iff.2 (.inl ⟨i, t, h1⟩)
      · refine SLnCut.mem_fst_webFrames_iff.2 (.inr ⟨j, t, ht, ?_⟩)
        rw [← h1]
        show SLnCut.wallPush ψ χ a (e j t).proj =
          SLnCut.wallPush ψ χ a (update e j₀ g j t).proj
        rw [(hold j t ht (by rw [← h1] at hpA; exact hpA)).self_of_nhds]
    exact P4 p (hconv p hp' hpA) p' (hconv p' hp'' hpA') hpA hpA'

namespace SLnCut

/-- A smooth function supported near `b`, zero at `b` with derivative `1` there, small, and with
derivative bounded independently of the size of the support. -/
theorem exists_bend_function : ∃ C : ℝ, 0 ≤ C ∧ ∀ b : ℝ, ∀ η > 0, ∃ ρ : ℝ → ℝ,
    ContDiff ℝ ∞ ρ ∧ ρ b = 0 ∧ deriv ρ b = 1 ∧ (∀ t, η ≤ |t - b| → ρ t = 0) ∧
      (∀ t, |ρ t| ≤ η) ∧ ∀ t, |deriv ρ t| ≤ C := by
  let β : ContDiffBump (0 : ℝ) := ⟨1 / 2, 1, by norm_num, by norm_num⟩
  set f : ℝ → ℝ := fun z => z * β z
  have hf : ContDiff ℝ ∞ f := contDiff_id.mul β.contDiff
  obtain ⟨C, hC⟩ := (hf.continuous_deriv (by simp)).bounded_above_of_compact_support
    ((β.hasCompactSupport.mul_left (f := fun z : ℝ => z)).deriv)
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0)
  refine ⟨C, hC0, fun b η hη => ⟨fun t => η * f ((t - b) / η), ?_, by simp [f], ?_, ?_, ?_, ?_⟩⟩
  · exact contDiff_const.mul (hf.comp ((contDiff_id.sub contDiff_const).div_const η))
  all_goals
    have hd : ∀ t, HasDerivAt (fun t => η * f ((t - b) / η)) (deriv f ((t - b) / η)) t :=
      fun t => by
      have h := ((hf.differentiable (by simp) ((t - b) / η)).hasDerivAt.comp t
        (((hasDerivAt_id t).sub_const b).div_const η)).const_mul η
      rw [show η * (deriv f ((t - b) / η) * (1 / η)) = deriv f ((t - b) / η) by field_simp] at h
      exact h
  · rw [(hd b).deriv, sub_self, zero_div]
    have h : f =ᶠ[𝓝 0] fun z => z := by
      filter_upwards [β.eventuallyEq_one] with z hz
      simp [f, hz]
    rw [h.deriv_eq, deriv_id'']
  · intro t ht
    have h : β ((t - b) / η) = 0 := β.zero_of_le_dist (by
      rw [Real.dist_eq, sub_zero, abs_div, abs_of_pos hη, le_div_iff₀ hη]
      show (1 : ℝ) * η ≤ _
      rw [one_mul]
      exact ht)
    simp [f, h]
  · intro t
    rw [abs_mul, abs_of_pos hη]
    refine mul_le_of_le_one_right hη.le ?_
    simp only [f, abs_mul, abs_of_nonneg β.nonneg]
    rcases le_or_gt 1 |(t - b) / η| with h | h
    · rw [β.zero_of_le_dist (by rwa [Real.dist_eq, sub_zero]), mul_zero]
      exact zero_le_one
    · exact mul_le_one₀ h.le β.nonneg β.le_one
  · intro t
    rw [(hd t).deriv]
    exact hC _

end SLnCut

end Skein
