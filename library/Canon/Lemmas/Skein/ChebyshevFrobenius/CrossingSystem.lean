/-
Two simple closed curves of a surface which are transverse wherever they meet have a crossing
system.
-/
import Canon.Lemmas.Skein.ChebyshevFrobenius.CrossingChart

/-!
# Crossing systems of two transverse simple closed curves

Two simple closed curves in the interior of a surface which are transverse wherever they meet
have finitely many common points, and each of them is the centre of a crossing chart: a chart in
which the two curves are the coordinate axes, on a square so small that the rest of the two
curves stays outside its image.

## Main results

* `Skein.KCF.exists_isCrossingChart`: a chart in which two loops are the coordinate axes near a
  common point is a crossing chart on a small enough square.
* `Skein.KCF.finite_range_inter_range`: two loops which are transverse wherever they meet have
  finitely many common points.
* `Skein.KCF.exists_isCrossingSystem`: they have a crossing system.
-/

open scoped Manifold ContDiff
open Set

noncomputable section

namespace Skein.KCF

section Surface

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]

omit [FiniteDimensional ℝ E] [IsManifold I ∞ S] in
/-- A loop takes the same value at parameters which differ by an integer. -/
theorem IsLoop.apply_add_intCast {γ : ℝ → S} (hγ : IsLoop I γ) (t : ℝ) (k : ℤ) :
    γ (t + k) = γ t := by
  have h := hγ.periodic.int_mul k t
  rwa [mul_one] at h

omit [FiniteDimensional ℝ E] [IsManifold I ∞ S] in
/-- A loop takes the same value at a parameter and at its fractional part. -/
theorem IsLoop.apply_fract {γ : ℝ → S} (hγ : IsLoop I γ) (t : ℝ) : γ (Int.fract t) = γ t := by
  have h := hγ.apply_add_intCast t (-⌊t⌋)
  rw [← h, ← Int.self_sub_floor]
  congr 1
  push_cast
  ring

omit [FiniteDimensional ℝ E] [IsManifold I ∞ S] in
/-- The point `γ t₀` of a loop does not lie on the arc of the loop which stays away from the
parameters `t₀` and `t₀ + 1`. -/
theorem IsLoop.notMem_image_Icc {γ : ℝ → S} (hγ : IsLoop I γ) (t₀ : ℝ) {a : ℝ} (ha : 0 < a) :
    γ t₀ ∉ γ '' Icc (t₀ + a) (t₀ + 1 - a) := by
  rintro ⟨t, ⟨h1, h2⟩, ht⟩
  obtain ⟨k, hk⟩ := hγ.eq_add_int t₀ t ht.symm
  have hk1 : (0 : ℝ) < k := by linarith
  have hk2 : (k : ℝ) < 1 := by linarith
  have hk1' : (0 : ℤ) < k := by exact_mod_cast hk1
  have hk2' : k < 1 := by exact_mod_cast hk2
  omega

omit [FiniteDimensional ℝ E] [IsManifold I ∞ S] [TopologicalSpace S] [ChartedSpace H S] in
/-- Two curves which are the coordinate axes of an injective chart near a common point meet, near
that point, only there. -/
theorem eq_zero_of_apply_add_eq {γ c : ℝ → S} {ψ : ℝ × ℝ → S} {t₀ t₁ a : ℝ}
    (hinj : Function.Injective ψ) (hl : ∀ x, |x| ≤ a → ψ (x, 0) = γ (t₀ + x))
    (hr : ∀ y, |y| ≤ a → ψ (0, y) = c (t₁ + y)) {x y : ℝ} (hx : |x| ≤ a) (hy : |y| ≤ a)
    (h : γ (t₀ + x) = c (t₁ + y)) : x = 0 ∧ y = 0 := by
  have e : ((x, 0) : ℝ × ℝ) = (0, y) := hinj ((hl x hx).trans (h.trans (hr y hy).symm))
  exact ⟨(Prod.mk.inj e).1, (Prod.mk.inj e).2.symm⟩

omit [FiniteDimensional ℝ E] [IsManifold I ∞ S] in
/-- If a loop runs along the image of `g` under an injective map `ψ` near the parameter `t₀`, and
the image of a set `Q` under `ψ` misses the rest of the loop, then the loop meets the image of `Q`
only at parameters which, up to the period, are those of points of `Q` on the image of `g`. -/
theorem IsLoop.exists_int_abs_sub_le {γ : ℝ → S} (hγ : IsLoop I γ) {ψ : ℝ × ℝ → S}
    (hinj : Function.Injective ψ) {g : ℝ → ℝ × ℝ} {Q : Set (ℝ × ℝ)} {t₀ a a₁ : ℝ}
    (hg : ∀ x, g x ∈ Q → |x| ≤ a) (hl : ∀ x, |x| ≤ a₁ → ψ (g x) = γ (t₀ + x))
    (hK : Disjoint (ψ '' Q) (γ '' Icc (t₀ + a₁) (t₀ + 1 - a₁))) {t : ℝ} (ht : γ t ∈ ψ '' Q) :
    ∃ k : ℤ, |t - t₀ - k| ≤ a := by
  have hs1 : -a₁ ≤ t - t₀ - ⌊t - t₀ + a₁⌋ := by
    have := Int.floor_le (t - t₀ + a₁)
    linarith
  have hs2 : t - t₀ - ⌊t - t₀ + a₁⌋ < 1 - a₁ := by
    have := Int.lt_floor_add_one (t - t₀ + a₁)
    linarith
  have hγs : γ (t₀ + (t - t₀ - ⌊t - t₀ + a₁⌋)) = γ t := by
    rw [← hγ.apply_add_intCast (t₀ + (t - t₀ - ⌊t - t₀ + a₁⌋)) ⌊t - t₀ + a₁⌋]
    congr 1
    ring
  refine ⟨⌊t - t₀ + a₁⌋, ?_⟩
  by_cases h : a₁ ≤ t - t₀ - ⌊t - t₀ + a₁⌋
  · exact (Set.disjoint_left.1 hK ht ⟨_, ⟨by linarith, by linarith⟩, hγs⟩).elim
  · obtain ⟨p, hp, hpt⟩ := ht
    have hs : |t - t₀ - ⌊t - t₀ + a₁⌋| ≤ a₁ := abs_le.2 ⟨hs1, (not_le.1 h).le⟩
    have e : p = g (t - t₀ - ⌊t - t₀ + a₁⌋) := hinj (hpt.trans (hγs.symm.trans (hl _ hs).symm))
    exact hg _ (e ▸ hp)

omit [FiniteDimensional ℝ E] [IsManifold I ∞ S] in
/-- A chart in which two loops are the coordinate axes near a common point is a crossing chart
on a small enough square. -/
theorem exists_isCrossingChart [T2Space S] {γ c : ℝ → S} (hγ : IsLoop I γ) (hc : IsLoop I c)
    {t₀ t₁ : ℝ} {ψ : ℝ × ℝ → S} {a₀ : ℝ} (ha₀ : 0 < a₀)
    (hψ : ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ ψ)
    (hd : ∀ p, Function.Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) I ψ p)) (hinj : Function.Injective ψ)
    (hint : ∀ p, I.IsInteriorPoint (ψ p))
    (hl : ∀ x, |x| ≤ a₀ → ψ (x, 0) = γ (t₀ + x)) (hr : ∀ y, |y| ≤ a₀ → ψ (0, y) = c (t₁ + y)) :
    ∃ a, IsCrossingChart I γ c ψ t₀ t₁ a := by
  have ha₁ : 0 < min a₀ (1 / 4) := lt_min ha₀ (by norm_num)
  have hKc : IsClosed (γ '' Icc (t₀ + min a₀ (1 / 4)) (t₀ + 1 - min a₀ (1 / 4))) :=
    (isCompact_Icc.image hγ.contMDiff.continuous).isClosed
  have hKc' : IsClosed (c '' Icc (t₁ + min a₀ (1 / 4)) (t₁ + 1 - min a₀ (1 / 4))) :=
    (isCompact_Icc.image hc.contMDiff.continuous).isClosed
  have h0 : ψ (0, 0) ∈ (γ '' Icc (t₀ + min a₀ (1 / 4)) (t₀ + 1 - min a₀ (1 / 4)) ∪
      c '' Icc (t₁ + min a₀ (1 / 4)) (t₁ + 1 - min a₀ (1 / 4)))ᶜ := by
    rintro (h | h)
    · rw [hl 0 (by simpa using ha₀.le), add_zero] at h
      exact hγ.notMem_image_Icc t₀ ha₁ h
    · rw [hr 0 (by simpa using ha₀.le), add_zero] at h
      exact hc.notMem_image_Icc t₁ ha₁ h
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1
    ((hKc.union hKc').isOpen_compl.preimage hψ.continuous) (0, 0) h0
  have ha : 0 < min (min a₀ (1 / 4)) (ε / 2) := lt_min ha₁ (by positivity)
  have hsub : Icc (-min (min a₀ (1 / 4)) (ε / 2)) (min (min a₀ (1 / 4)) (ε / 2)) ×ˢ
      Icc (-min (min a₀ (1 / 4)) (ε / 2)) (min (min a₀ (1 / 4)) (ε / 2)) ⊆
        Metric.ball ((0 : ℝ), (0 : ℝ)) ε := by
    rintro ⟨x, y⟩ ⟨hx, hy⟩
    have hx' : |x| ≤ ε / 2 := (abs_le.2 hx).trans (min_le_right _ _)
    have hy' : |y| ≤ ε / 2 := (abs_le.2 hy).trans (min_le_right _ _)
    rw [Metric.mem_ball, Prod.dist_eq, Real.dist_eq, Real.dist_eq, sub_zero, sub_zero]
    exact (max_le hx' hy').trans_lt (by linarith)
  have hle : min (min a₀ (1 / 4)) (ε / 2) ≤ a₀ := (min_le_left _ _).trans (min_le_left _ _)
  have hle₁ : min (min a₀ (1 / 4)) (ε / 2) ≤ min a₀ (1 / 4) := min_le_left _ _
  have hmiss : ∀ p ∈ Icc (-min (min a₀ (1 / 4)) (ε / 2)) (min (min a₀ (1 / 4)) (ε / 2)) ×ˢ
      Icc (-min (min a₀ (1 / 4)) (ε / 2)) (min (min a₀ (1 / 4)) (ε / 2)),
      ψ p ∉ γ '' Icc (t₀ + min a₀ (1 / 4)) (t₀ + 1 - min a₀ (1 / 4)) ∪
        c '' Icc (t₁ + min a₀ (1 / 4)) (t₁ + 1 - min a₀ (1 / 4)) :=
    fun p hp => hball (hsub hp)
  refine ⟨min (min a₀ (1 / 4)) (ε / 2), ha, ?_, hψ, hd, hinj, hint, ?_, ?_, ?_, ?_⟩
  · exact (hle₁.trans (min_le_right _ _)).trans_lt (by norm_num)
  · exact fun x hx => hl x (hx.trans hle)
  · exact fun y hy => hr y (hy.trans hle)
  · intro t ht
    refine hγ.exists_int_abs_sub_le hinj (g := fun x => (x, 0)) (a₁ := min a₀ (1 / 4))
      (fun x hx => abs_le.2 hx.1)
      (fun x hx => hl x (hx.trans (min_le_left _ _))) ?_ ht
    refine Set.disjoint_left.2 ?_
    rintro _ ⟨p, hp, rfl⟩ hK
    exact hmiss p hp (Or.inl hK)
  · intro t ht
    refine hc.exists_int_abs_sub_le hinj (g := fun y => (0, y)) (a₁ := min a₀ (1 / 4))
      (fun y hy => abs_le.2 hy.2)
      (fun y hy => hr y (hy.trans (min_le_left _ _))) ?_ ht
    refine Set.disjoint_left.2 ?_
    rintro _ ⟨p, hp, rfl⟩ hK
    exact hmiss p hp (Or.inr hK)

/-- Two loops which are transverse wherever they meet have finitely many common points. -/
theorem finite_range_inter_range [T2Space S] (hE : Module.finrank ℝ E = 2) {γ c : ℝ → S}
    (hγ : IsLoop I γ) (hc : IsLoop I c)
    (htr : ∀ t t', γ t = c t' → IsTransverseAt I γ c t t') : (range γ ∩ range c).Finite := by
  have hXc : IsCompact ((Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) ∩ {p : ℝ × ℝ | γ p.1 = c p.2}) :=
    (isCompact_Icc.prod isCompact_Icc).inter_right
      (isClosed_eq (hγ.contMDiff.continuous.comp continuous_fst)
        (hc.contMDiff.continuous.comp continuous_snd))
  have hU : ∀ p : ℝ × ℝ, ∃ U ∈ nhds p, γ p.1 = c p.2 → ∀ q ∈ U, γ q.1 = c q.2 → q = p := by
    rintro ⟨t, t'⟩
    by_cases hp : γ t = c t'
    · obtain ⟨ψ, a, ha, -, -, hinj, -, hl, hr⟩ := exists_chart_of_isTransverseAt hE
        hγ.contMDiff hc.contMDiff hp (hγ.isInteriorPoint t) (htr t t' hp)
      refine ⟨Metric.closedBall (t, t') a, Metric.closedBall_mem_nhds _ ha, ?_⟩
      rintro - ⟨s, s'⟩ hq hq'
      rw [Metric.mem_closedBall, Prod.dist_eq, Real.dist_eq, Real.dist_eq] at hq
      have e := eq_zero_of_apply_add_eq hinj hl hr (x := s - t) (y := s' - t')
        ((le_max_left _ _).trans hq) ((le_max_right _ _).trans hq)
        (by simpa using hq')
      exact Prod.ext (sub_eq_zero.1 e.1) (sub_eq_zero.1 e.2)
    · exact ⟨univ, Filter.univ_mem, fun h => absurd h hp⟩
  choose U hU hU' using hU
  obtain ⟨T, hT, hcov⟩ := hXc.elim_nhds_subcover U fun p _ => hU p
  have hXfin : ((Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) ∩ {p : ℝ × ℝ | γ p.1 = c p.2}).Finite := by
    refine T.finite_toSet.subset fun q hq => ?_
    obtain ⟨p, hpT, hqU⟩ := mem_iUnion₂.1 (hcov hq)
    rw [hU' p (hT p hpT).2 q hqU hq.2]
    exact hpT
  refine (hXfin.image fun p => γ p.1).subset ?_
  rintro s ⟨⟨t, rfl⟩, t', ht'⟩
  refine ⟨(Int.fract t, Int.fract t'), ⟨⟨⟨Int.fract_nonneg t, (Int.fract_lt_one t).le⟩,
    ⟨Int.fract_nonneg t', (Int.fract_lt_one t').le⟩⟩, ?_⟩, hγ.apply_fract t⟩
  show γ (Int.fract t) = c (Int.fract t')
  rw [hγ.apply_fract, hc.apply_fract, ht']

/-- Two simple closed curves which are transverse wherever they meet meet in
finitely many points, each of which is the centre of a crossing chart. -/
theorem exists_isCrossingSystem [T2Space S] (hE : Module.finrank ℝ E = 2) {γ c : ℝ → S}
    (hγ : IsLoop I γ) (hc : IsLoop I c) (htr : ∀ t t', γ t = c t' → IsTransverseAt I γ c t t') :
    ∃ (n : ℕ) (ψ : Fin n → ℝ × ℝ → S) (t₀ t₁ a : Fin n → ℝ), IsCrossingSystem I γ c ψ t₀ t₁ a := by
  have hfin := finite_range_inter_range hE hγ hc htr
  obtain ⟨n, ⟨e⟩⟩ := hfin.exists_equiv_fin
  have hmem : ∀ j : Fin n, ∃ t t' : ℝ, γ t = (e.symm j : S) ∧ c t' = (e.symm j : S) := fun j => by
    obtain ⟨⟨t, ht⟩, t', ht'⟩ := (e.symm j).2
    exact ⟨t, t', ht, ht'⟩
  choose t₀ t₁ h₀ h₁ using hmem
  have hch : ∀ j : Fin n, ∃ (ψ : ℝ × ℝ → S) (a : ℝ), IsCrossingChart I γ c ψ (t₀ j) (t₁ j) a :=
    fun j => by
      have hj : γ (t₀ j) = c (t₁ j) := (h₀ j).trans (h₁ j).symm
      obtain ⟨ψ, a₀, ha₀, hψ, hd, hinj, hint, hl, hr⟩ := exists_chart_of_isTransverseAt hE
        hγ.contMDiff hc.contMDiff hj (hγ.isInteriorPoint _) (htr _ _ hj)
      obtain ⟨a, ha⟩ := exists_isCrossingChart hγ hc ha₀ hψ hd hinj hint hl hr
      exact ⟨ψ, a, ha⟩
  choose ψ a hψ using hch
  refine ⟨n, ψ, t₀, t₁, a, hψ, ?_, ?_⟩
  · intro t t' htt
    refine ⟨e ⟨γ t, ⟨t, rfl⟩, t', htt.symm⟩, ?_⟩
    have hj := h₀ (e ⟨γ t, ⟨t, rfl⟩, t', htt.symm⟩)
    rw [Equiv.symm_apply_apply] at hj
    exact hγ.eq_add_int _ _ hj
  · intro i j k hk
    have hij : (e.symm i : S) = (e.symm j : S) := by
      rw [← h₀ i, ← h₀ j, hk, hγ.apply_add_intCast]
    exact e.symm.injective (Subtype.ext hij)

end Surface

end Skein.KCF
