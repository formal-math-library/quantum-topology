import Canon.Other.Proofs.Lemmas.Manifold.MorseDynamics.GradientField
import Canon.Other.Proofs.Lemmas.Manifold.MorseFlow.Limits
import Canon.Other.Proofs.Lemmas.Manifold.Morse.IndexTransform
import Canon.Other.Proofs.Lemmas.Manifold.Rokhlin.CrossingMinimum
import Canon.Other.Proofs.Lemmas.Manifold.Rokhlin.CrossingOne
import Canon.Other.Proofs.Lemmas.Manifold.Rokhlin.PresentedLevel
import Canon.Other.Proofs.Lemmas.Manifold.Rokhlin.ReversedSlices

/-!
# Presented levels across bands of critical points

A compact band with finitely many critical points of distinct values splits into bands with one
critical point each. So whatever carries presentations across one critical point carries them
across the band.

## Main results

* `Canon.IsPresentedLevel.of_crossings`: the passage through a band of critical points;
* `Canon.IsPresentedLevel.of_low_indices`: upwards through points of index at most one;
* `Canon.IsPresentedLevel.of_high_indices`: downwards through points of index at least three.
-/

noncomputable section

open Module Set Function Filter
open scoped Manifold ContDiff Topology

namespace Canon

variable {X : Type} [TopologicalSpace X] [T2Space X] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) X]
  [IsManifold (𝓡 4) ∞ X] {oX : ManifoldOrientation (𝓡 4) X}
  {v : X → EuclideanSpace ℝ (Fin 4)} {φ : ℝ → X → X} {f : X → ℝ}
  {hv : ContMDiff (𝓡 4) (𝓡 4).tangent ∞ fun x => (⟨x, v x⟩ : TangentBundle (𝓡 4) X)}
  {τ : ManifoldSpinStructure oX 4} {fl : Prop} {a b : ℝ} {m : ZMod 16}

namespace IsPresentedLevel

/-- Presentations pass through a compact band if they cross each of its critical points. -/
theorem of_crossings (h : IsGradientLike f v) (hφ : IsFlowOf φ v)
    (hf : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ f) (hinj : InjOn f {p | IsCriticalPoint (𝓡 4) f p})
    (hstep : ∀ p, IsCriticalPoint (𝓡 4) f p → f p ∈ Icc a b → ∀ c d, c < f p → f p < d →
      IsCompact (f ⁻¹' Icc c d) →
      (∀ q, IsCriticalPoint (𝓡 4) f q → f q ∈ Icc c d → q = p) →
      IsPresentedLevel hv τ f c m fl → IsPresentedLevel hv τ f d m fl)
    (hab : a ≤ b) (hK : IsCompact (f ⁻¹' Icc a b))
    (hfin : {p | IsCriticalPoint (𝓡 4) f p ∧ f p ∈ Icc a b}.Finite)
    (ha : ∀ p, IsCriticalPoint (𝓡 4) f p → f p ≠ a)
    (hb : ∀ p, IsCriticalPoint (𝓡 4) f p → f p ≠ b)
    (hP : IsPresentedLevel hv τ f a m fl) : IsPresentedLevel hv τ f b m fl := by
  classical
  suffices key : ∀ (s : Finset X) (c : ℝ), a ≤ c → c ≤ b →
      (∀ p, IsCriticalPoint (𝓡 4) f p → f p ≠ c) →
      (∀ p, p ∈ s ↔ IsCriticalPoint (𝓡 4) f p ∧ f p ∈ Icc c b) →
      IsPresentedLevel hv τ f c m fl → IsPresentedLevel hv τ f b m fl by
    exact key hfin.toFinset a le_rfl hab ha (fun p => hfin.mem_toFinset) hP
  intro s
  induction s using Finset.strongInduction with | _ s ih => ?_
  intro c hac hcb hc hs hPc
  have hsub : ∀ {u w}, c ≤ u → w ≤ b → IsCompact (f ⁻¹' Icc u w) := fun hu hw =>
    hK.of_isClosed_subset (isClosed_Icc.preimage hf.continuous)
      (preimage_mono (Icc_subset_Icc (hac.trans hu) hw))
  rcases s.eq_empty_or_nonempty with rfl | hne
  · exact hPc.of_regular h hφ hf hinj
      (fun p hp hpI => absurd ((hs p).2 ⟨hp, uIcc_of_le hcb ▸ hpI⟩) (Finset.notMem_empty p))
      (uIcc_of_le hcb ▸ hsub le_rfl le_rfl)
  obtain ⟨p, hp, hmin⟩ := s.exists_min_image f hne
  obtain ⟨hpc, hpI⟩ := (hs p).1 hp
  obtain ⟨d, ⟨hdb, hd⟩, hpd⟩ : ∃ d, (d < b ∧ ∀ q ∈ s, q ≠ p → d < f q) ∧ f p < d := by
    refine (Eventually.and (f := 𝓝[>] (f p)) ?_ self_mem_nhdsWithin).exists
    refine (eventually_nhdsWithin_of_eventually_nhds
      (eventually_lt_nhds (lt_of_le_of_ne hpI.2 (hb p hpc)))).and
      ((Finset.eventually_all s).2 fun q hq => ?_)
    rcases eq_or_ne q p with rfl | hqp
    · exact Eventually.of_forall fun _ hne' => absurd rfl hne'
    · exact (eventually_nhdsWithin_of_eventually_nhds (eventually_lt_nhds
        (lt_of_le_of_ne (hmin q hq) fun e => hqp (hinj ((hs q).1 hq).1 hpc e.symm)))).mono
          fun _ hlt _ => hlt
  have hdc : c ≤ d := hpI.1.trans hpd.le
  have honly : ∀ q, IsCriticalPoint (𝓡 4) f q → f q ∈ Icc c d → q = p := fun q hq hqI =>
    by_contra fun hne' =>
      (hd q ((hs q).2 ⟨hq, hqI.1, hqI.2.trans hdb.le⟩) hne').not_ge hqI.2
  have hdreg : ∀ q, IsCriticalPoint (𝓡 4) f q → f q ≠ d := fun q hq e => hpd.ne <| by
    rw [← e, honly q hq ⟨e ▸ hdc, e.le⟩]
  refine ih (s.erase p) (Finset.erase_ssubset hp) d (hac.trans hdc) hdb.le hdreg (fun q => ?_)
    (hstep p hpc ⟨hac.trans hpI.1, hpI.2⟩ c d (lt_of_le_of_ne hpI.1 (hc p hpc).symm) hpd
      (hsub le_rfl hdb.le) honly hPc)
  rw [Finset.mem_erase, hs]
  refine ⟨fun ⟨hne', hq, hqI⟩ => ⟨hq, (hd q ((hs q).2 ⟨hq, hqI⟩) hne').le, hqI.2⟩,
    fun ⟨hq, hqI⟩ => ⟨fun e => ?_, hq, hdc.trans hqI.1, hqI.2⟩⟩
  subst e
  exact hpd.not_ge hqI.1

/-- Presentations pass upwards through a compact band of critical points of index at most one. -/
theorem of_low_indices (h : IsGradientLike f v) (hφ : IsFlowOf φ v)
    (hf : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ f) (hinj : InjOn f {p | IsCriticalPoint (𝓡 4) f p})
    (hab : a ≤ b) (hK : IsCompact (f ⁻¹' Icc a b))
    (hfin : {p | IsCriticalPoint (𝓡 4) f p ∧ f p ∈ Icc a b}.Finite)
    (hne : ∀ p, IsCriticalPoint (𝓡 4) f p → f p ≠ a ∧ f p ≠ b)
    (hidx : ∀ p, IsCriticalPoint (𝓡 4) f p → f p ∈ Icc a b → ∃ i ≤ 1, HasMorseIndex 4 f p i)
    (hP : IsPresentedLevel hv τ f a m fl) : IsPresentedLevel hv τ f b m fl := by
  refine of_crossings h hφ hf hinj (fun p hp hpI c d hc hd hKcd honly hPc => ?_) hab hK hfin
    (fun q hq => (hne q hq).1) (fun q hq => (hne q hq).2) hP
  obtain ⟨i, hi, hind⟩ := hidx p hp hpI
  obtain ⟨j, χ, hm, hX⟩ := h.2.2 p hp
  have hm' : IsMorseChart f p (min j 4) χ :=
    ⟨hm.1, hm.2.1, hm.2.2.1, fun x hx => by simpa only [morseSign_min] using hm.2.2.2 x hx⟩
  obtain rfl : i = min j 4 := hind.unique ⟨min_le_right _ _, χ, hm'⟩
  have hl : IsLinearChart v p (min j 4) χ :=
    ⟨hm.1, hm.2.1, hm.2.2.1, fun x hx l => by rw [morseSign_min]; exact hX x hx l⟩
  obtain h0 | h1 : min j 4 = 0 ∨ min j 4 = 1 := by omega
  · rw [h0] at hm' hl
    obtain ⟨δ, hδ, hcδ, hδd⟩ : ∃ δ > 0, c ≤ f p - δ ∧ f p + δ ≤ d :=
      ⟨min (f p - c) (d - f p), lt_min (sub_pos.2 hc) (sub_pos.2 hd),
        by linarith [min_le_left (f p - c) (d - f p)],
        by linarith [min_le_right (f p - c) (d - f p)]⟩
    have hsub : ∀ {u w}, c ≤ u → w ≤ d → IsCompact (f ⁻¹' Icc u w) := fun hu hw =>
      hKcd.of_isClosed_subset (isClosed_Icc.preimage hf.continuous)
        (preimage_mono (Icc_subset_Icc hu hw))
    have hreg : ∀ {u w}, c ≤ u → w ≤ d → u ≤ w → f p ∉ Icc u w →
        ∀ q, IsCriticalPoint (𝓡 4) f q → f q ∉ uIcc u w := fun hu hw huw hpI q hq hqI => by
      rw [uIcc_of_le huw] at hqI
      exact hpI (honly q hq ⟨hu.trans hqI.1, hqI.2.trans hw⟩ ▸ hqI)
    have h₁ := hPc.of_regular (c' := f p - δ) h hφ hf hinj
      (hreg le_rfl (by linarith) hcδ fun e => by linarith [e.2])
      (uIcc_of_le hcδ ▸ hsub le_rfl (by linarith))
    have h₂ := cross_minimum h hφ hf hinj hm' hl hδ (hsub hcδ hδd)
      (fun q hq hqI => honly q hq ⟨hcδ.trans hqI.1, hqI.2.trans hδd⟩) h₁
    exact h₂.of_regular h hφ hf hinj (hreg (by linarith) le_rfl hδd fun e => by linarith [e.1])
      (uIcc_of_le hδd ▸ hsub (by linarith) le_rfl)
  · rw [h1] at hm' hl
    exact hPc.cross_saddle h hφ hf hinj hm' hl hc hd hKcd honly

/-- Presentations pass downwards through a compact band of critical points of index at least
three. -/
theorem of_high_indices (h : IsGradientLike f v) (hφ : IsFlowOf φ v)
    (hf : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ f) (hinj : InjOn f {p | IsCriticalPoint (𝓡 4) f p})
    (hab : a ≤ b) (hK : IsCompact (f ⁻¹' Icc a b))
    (hfin : {p | IsCriticalPoint (𝓡 4) f p ∧ f p ∈ Icc a b}.Finite)
    (hne : ∀ p, IsCriticalPoint (𝓡 4) f p → f p ≠ a ∧ f p ≠ b)
    (hidx : ∀ p, IsCriticalPoint (𝓡 4) f p → f p ∈ Icc a b → ∃ i, 3 ≤ i ∧ HasMorseIndex 4 f p i)
    (hP : IsPresentedLevel hv τ f b m fl) : IsPresentedLevel hv τ f a m fl := by
  have hIcc : ∀ {x}, -x ∈ Icc (-b) (-a) ↔ x ∈ Icc a b := fun {x} => by
    simp only [mem_Icc, neg_le_neg_iff, and_comm]
  have hK' : IsCompact ((fun x => -f x) ⁻¹' Icc (-b) (-a)) := by
    convert hK using 1; ext x; exact hIcc
  refine (isPresentedLevel_neg_iff (hv' := h.neg.1)).1 (of_low_indices h.neg hφ.reverse hf.neg
    (fun x hx y hy e => hinj (isCriticalPoint_neg_iff.1 hx) (isCriticalPoint_neg_iff.1 hy)
      (neg_injective e)) (neg_le_neg hab) hK' ?_
    (fun p hp => ⟨neg_injective.ne (hne p (isCriticalPoint_neg_iff.1 hp)).2,
      neg_injective.ne (hne p (isCriticalPoint_neg_iff.1 hp)).1⟩)
    (fun p hp hpI => ?_) (isPresentedLevel_neg_iff.2 hP))
  · convert hfin using 1
    ext x
    exact and_congr isCriticalPoint_neg_iff hIcc
  · obtain ⟨i, hi, hind⟩ := hidx p (isCriticalPoint_neg_iff.1 hp) (hIcc.1 hpI)
    exact ⟨4 - i, by omega, hind.neg⟩

end IsPresentedLevel

end Canon

end
