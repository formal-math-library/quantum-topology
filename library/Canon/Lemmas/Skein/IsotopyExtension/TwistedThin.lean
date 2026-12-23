/-
Germs of annuli and Möbius bands: thin bands of one common width along a family of germs.
-/
import Canon.Skein.TwistedBand
import Canon.Lemmas.Skein.BandGerm

/-!
# Germs of annuli and Möbius bands

A family of annuli and Möbius bands in a manifold `M` (`Skein.IsTwistedBandFamily`) is determined
up to isotopy by its behaviour along the core curves.  A *twisted band germ*
(`Skein.IsTwistedBandGerm`) is a family of smooth maps `b i : ℝ × ℝ → M` for which going once
around, that is adding `2π` to the first variable, either changes nothing or changes the sign of
the second variable, whose core curves `s ↦ b i (s, 0)` are embedded, pairwise disjoint closed
curves in the interior of `M`, and whose differential is injective at the points of the cores;
nothing is asked away from the cores.

## Main results

* `Skein.exists_pos_forall_isTwistedBandFamily_thinBand`: tubular neighbourhoods with a
  parameter.  For a jointly smooth family `G u` of twisted band germs, `u ∈ [0, 1]`, there is one
  `ε > 0` such that the thinner bands `(s, t) ↦ G u i (s, w * t)`, `0 < w ≤ ε`, are families of
  pairwise disjoint embedded annuli and Möbius bands for all `u ∈ [0, 1]`.
* `Skein.IsTwistedBandFamily.isTwistedBandGerm`: a family of annuli and Möbius bands is a
  twisted band germ.

The proof follows that of `Skein.exists_pos_forall_isBandFamily_thinBand`, the same statement for
annuli of period `1`.  The new point is that the symmetry which takes a parameter once around a
band depends on the band being an annulus or a Möbius band, a datum which is not given
continuously in `u`; the compactness argument therefore asks both candidates `(s + 2πm, ± a)` for
the shifted parameter to lie in the open set on which the map is injective.
-/

open Set Filter Topology
open scoped Manifold ContDiff

namespace Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- The maps `b i : ℝ × ℝ → M` are germs of annuli and Möbius bands along their core curves
`s ↦ b i (s, 0)`: each map is smooth; adding `2π` to the first variable either gives the same
point (an annulus) or the point with the opposite second coordinate (a Möbius band); the
differential of `b i` is injective at the points of the core; on the parameters in `[0, 2π)`,
which contain one parameter for each point of the cores, the cores together are injective, so
that they are embedded and pairwise disjoint closed curves; and the cores lie in the interior of
`M`.  Nothing is asked away from the cores. -/
def IsTwistedBandGerm (I : ModelWithCorners ℝ E H) {n : ℕ} (b : Fin n → ℝ × ℝ → M) : Prop :=
  (∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ (b i)) ∧
  (∀ i, (∀ s u, b i (s + 2 * Real.pi, u) = b i (s, u)) ∨
    ∀ s u, b i (s + 2 * Real.pi, u) = b i (s, -u)) ∧
  (∀ i s, Function.Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) I (b i) (s, 0))) ∧
  Set.InjOn (fun x : Fin n × ℝ => b x.1 (x.2, 0)) {x | x.2 ∈ Set.Ico 0 (2 * Real.pi)} ∧
  ∀ i s, I.IsInteriorPoint (b i (s, 0))

/-- A family of pairwise disjoint embedded annuli and Möbius bands is a germ of such a family
along its cores. -/
theorem IsTwistedBandFamily.isTwistedBandGerm [T2Space M] [IsManifold I ∞ M] {n : ℕ}
    {b : Fin n → ℝ × ℝ → M} (hb : IsTwistedBandFamily I b) : IsTwistedBandGerm I b := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := hb
  have h0 : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := by simp
  refine ⟨h1, h2, fun i s => h3 i s 0 h0, ?_, fun i s => h5 i s 0 h0⟩
  rintro ⟨i, s⟩ hs ⟨j, s'⟩ hs' heq
  have := @h4 (i, s, 0) ⟨hs, h0⟩ (j, s', 0) ⟨hs', h0⟩ heq
  simp only [Prod.mk.injEq] at this ⊢
  exact ⟨this.1, this.2.1⟩

/-- Going `k` times around an annulus or a Möbius band.  If adding `T` to the first variable of
a map of the strip either changes nothing or changes the sign of the second variable, then
adding `k * T` multiplies the second variable by a sign `e = ±1`, the same at all points. -/
theorem exists_sign_forall_apply_add_int_mul {X : Type*} {f : ℝ × ℝ → X} {T : ℝ}
    (hper : (∀ s a, f (s + T, a) = f (s, a)) ∨ ∀ s a, f (s + T, a) = f (s, -a)) (k : ℤ) :
    ∃ e : ℝ, (e = 1 ∨ e = -1) ∧ ∀ s a, f (s + k * T, a) = f (s, e * a) := by
  rcases hper with h | h
  · refine ⟨1, Or.inl rfl, fun s a => ?_⟩
    have hp : Function.Periodic (fun s : ℝ => f (s, a)) T := fun s => h s a
    have := (hp.int_mul k) s
    simpa using this
  · induction k using Int.induction_on with
    | zero => exact ⟨1, Or.inl rfl, fun s a => by simp⟩
    | succ k ih =>
      obtain ⟨e, he, hk⟩ := ih
      refine ⟨-e, ?_, fun s a => ?_⟩
      · rcases he with rfl | rfl <;> simp
      · have e1 : s + ((k + 1 : ℤ) : ℝ) * T = s + (k : ℤ) * T + T := by
          push_cast
          ring
        rw [e1, h, hk, mul_neg, neg_mul]
    | pred k ih =>
      obtain ⟨e, he, hk⟩ := ih
      refine ⟨-e, ?_, fun s a => ?_⟩
      · rcases he with rfl | rfl <;> simp
      · have e1 : s + ((-(k : ℤ) : ℤ) : ℝ) * T = s + ((-(k : ℤ) - 1 : ℤ) : ℝ) * T + T := by
          push_cast
          ring
        have := hk s (-a)
        rw [e1, h, neg_neg] at this
        rw [this, mul_neg, neg_mul]

/-- If a smooth map of the strip takes the same value at `(s + c, a)` and at `(s, e * a)` for all
`s` and `a`, where `e ≠ 0`, then its differential is injective at `(s + c, a)` as soon as it is
injective at `(s, e * a)`. -/
theorem injective_mfderiv_add_of_apply_add {f : ℝ × ℝ → M} (hf : ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ f)
    {c e : ℝ} (he : e ≠ 0) (hper : ∀ s a, f (s + c, a) = f (s, e * a)) {s a : ℝ}
    (h : Function.Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) I f (s, e * a))) :
    Function.Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) I f (s + c, a)) := by
  set B : ℝ × ℝ → ℝ × ℝ := fun p => (p.1 - c, e * p.2) with hB
  set L : ℝ × ℝ →L[ℝ] ℝ × ℝ :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).prod (e • ContinuousLinearMap.snd ℝ ℝ ℝ) with hL
  have hBd : HasFDerivAt B L (s + c, a) :=
    (hasFDerivAt_fst.sub_const c).prodMk (hasFDerivAt_snd.const_mul e)
  have hBm : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) B (s + c, a) :=
    hBd.differentiableAt.mdifferentiableAt
  have hBp : B (s + c, a) = (s, e * a) := by simp [hB]
  have hfd : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) I f (B (s + c, a)) := hf.mdifferentiableAt (by simp)
  have e0 : f ∘ B = f := by
    funext p
    rw [Function.comp_apply, hB]
    have := hper (p.1 - c) p.2
    rw [sub_add_cancel] at this
    exact this.symm
  have hLinj : Function.Injective L := by
    rw [injective_iff_map_eq_zero]
    rintro ⟨x, y⟩ hxy
    simp only [hL, ContinuousLinearMap.prod_apply, ContinuousLinearMap.coe_fst',
      smul_apply, ContinuousLinearMap.coe_snd', smul_eq_mul,
      Prod.mk_eq_zero, mul_eq_zero] at hxy
    rcases hxy with ⟨hx, hy | hy⟩
    · exact absurd hy he
    · rw [hx, hy]
      rfl
  have hcomp := mfderiv_comp (s + c, a) hfd hBm
  rw [e0, mfderiv_eq_fderiv, hBd.fderiv, hBp] at hcomp
  rw [hcomp]
  exact h.comp hLinj

/-- Two points of cores of a twisted band germ coincide only on the same core, at parameters
which differ by a multiple of `2π`. -/
theorem IsTwistedBandGerm.eq_of_core_eq {n : ℕ} {b : Fin n → ℝ × ℝ → M}
    (hb : IsTwistedBandGerm I b) {i j : Fin n} {s s' : ℝ} (h : b i (s, 0) = b j (s', 0)) :
    i = j ∧ ∃ m : ℤ, s = s' + m * (2 * Real.pi) := by
  have hT : (0 : ℝ) < 2 * Real.pi := Real.two_pi_pos
  have hred : ∀ (i : Fin n) (s : ℝ), b i (s, 0) = b i (toIcoMod hT 0 s, 0) := by
    intro i s
    obtain ⟨e, -, he⟩ := exists_sign_forall_apply_add_int_mul (hb.2.1 i) (toIcoDiv hT 0 s)
    have hs : s = toIcoMod hT 0 s + (toIcoDiv hT 0 s : ℤ) * (2 * Real.pi) := by
      have := toIcoMod_add_toIcoDiv_zsmul hT 0 s
      rw [zsmul_eq_mul] at this
      exact this.symm
    have := he (toIcoMod hT 0 s) 0
    rw [mul_zero, ← hs] at this
    exact this
  have hmem : ∀ s : ℝ, toIcoMod hT 0 s ∈ Ico 0 (2 * Real.pi) := by
    intro s
    have := toIcoMod_mem_Ico hT 0 s
    rwa [zero_add] at this
  rw [hred i s, hred j s'] at h
  have := @hb.2.2.2.1 (i, toIcoMod hT 0 s) (hmem s) (j, toIcoMod hT 0 s') (hmem s') h
  simp only [Prod.mk.injEq] at this
  refine ⟨this.1, toIcoDiv hT 0 s - toIcoDiv hT 0 s', ?_⟩
  have h1 := toIcoMod_add_toIcoDiv_zsmul hT 0 s
  have h2 := toIcoMod_add_toIcoDiv_zsmul hT 0 s'
  rw [zsmul_eq_mul] at h1 h2
  push_cast
  rw [this.2] at h1
  linarith

variable [IsManifold I ∞ M]

/-- Immersion near the cores, with a uniform width.  For a jointly smooth family `G u` of twisted
band germs, `u ∈ [0, 1]`, there is `ε > 0` such that at every parameter `(s, a)` with `|a| ≤ ε`
the differential of `G u i` is injective and the point `G u i (s, a)` is an interior point. -/
theorem exists_pos_forall_injective_mfderiv_of_isTwistedBandGerm {n : ℕ}
    {G : ℝ → Fin n → ℝ × ℝ → M}
    (hG : ∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) I ∞ fun p : ℝ × ℝ × ℝ => G p.1 i p.2)
    (hgerm : ∀ u ∈ Icc (0 : ℝ) 1, IsTwistedBandGerm I (G u)) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ u ∈ Icc (0 : ℝ) 1, ∀ (i : Fin n) (s a : ℝ), |a| ≤ ε →
      Function.Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) I (G u i) (s, a)) ∧
        I.IsInteriorPoint (G u i (s, a)) := by
  have hT : (0 : ℝ) < 2 * Real.pi := Real.two_pi_pos
  have key : ∀ i : Fin n, ∃ ε : ℝ, 0 < ε ∧ ∀ u ∈ Icc (0 : ℝ) 1, ∀ s a : ℝ, |a| ≤ ε →
      Function.Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) I (G u i) (s, a)) ∧
        I.IsInteriorPoint (G u i (s, a)) := by
    intro i
    set P : Set (ℝ × ℝ × ℝ) := {x | Function.Injective
      (mfderiv 𝓘(ℝ, ℝ × ℝ) I (fun q : ℝ × ℝ => G x.1 i q) x.2) ∧
        I.IsInteriorPoint (G x.1 i x.2)} with hP
    set K₀ : Set (ℝ × ℝ × ℝ) := Icc 0 1 ×ˢ (Icc 0 (2 * Real.pi) ×ˢ {0}) with hK₀
    have hK₀c : IsCompact K₀ := isCompact_Icc.prod (isCompact_Icc.prod isCompact_singleton)
    have hsub : K₀ ⊆ interior P := by
      rintro ⟨u, s, a⟩ ⟨hu, -, ha⟩
      have ha0 : a = 0 := ha
      subst ha0
      rw [mem_interior_iff_mem_nhds]
      have h1 := eventually_injective_mfderiv_slice (hG i) (x₀ := (u, (s, (0 : ℝ))))
        ((hgerm u hu).2.2.1 i s)
      have hopen : IsOpen ((fun p : ℝ × ℝ × ℝ => G p.1 i p.2) ⁻¹' I.interior M) :=
        (I.isOpen_interior (M := M) (n := ∞) (by simp)).preimage (hG i).continuous
      have h2 : ∀ᶠ x : ℝ × ℝ × ℝ in 𝓝 (u, (s, (0 : ℝ))), I.IsInteriorPoint (G x.1 i x.2) :=
        hopen.mem_nhds ((hgerm u hu).2.2.2.2 i s)
      filter_upwards [h1, h2] with x hx1 hx2
      exact ⟨hx1, hx2⟩
    obtain ⟨δ, hδ, hδsub⟩ := hK₀c.exists_thickening_subset_open isOpen_interior hsub
    refine ⟨δ / 2, by positivity, fun u hu s a ha => ?_⟩
    set s₀ := toIcoMod hT 0 s with hs₀
    have hs₀mem : s₀ ∈ Icc (0 : ℝ) (2 * Real.pi) := by
      have := toIcoMod_mem_Ico hT 0 s
      rw [zero_add] at this
      exact ⟨this.1, this.2.le⟩
    have hs : s = s₀ + (toIcoDiv hT 0 s : ℤ) * (2 * Real.pi) := by
      have := toIcoMod_add_toIcoDiv_zsmul hT 0 s
      rw [zsmul_eq_mul] at this
      exact this.symm
    obtain ⟨e, he, hper⟩ :=
      exists_sign_forall_apply_add_int_mul ((hgerm u hu).2.1 i) (toIcoDiv hT 0 s)
    have hea : |e * a| = |a| := by
      rcases he with rfl | rfl <;> simp
    have he0 : e ≠ 0 := by
      rcases he with rfl | rfl <;> norm_num
    have hx : ((u, (s₀, e * a)) : ℝ × ℝ × ℝ) ∈ Metric.thickening δ K₀ := by
      rw [Metric.mem_thickening_iff]
      refine ⟨(u, (s₀, 0)), ⟨hu, hs₀mem, rfl⟩, ?_⟩
      have hd : ∀ c : ℝ, dist ((u, (s₀, c)) : ℝ × ℝ × ℝ) (u, (s₀, 0)) = |c| := by
        intro c
        simp [Prod.dist_eq]
      rw [hd, hea]
      exact ha.trans_lt (half_lt_self hδ)
    obtain ⟨hx1, hx2⟩ := interior_subset (hδsub hx)
    rw [hs]
    refine ⟨injective_mfderiv_add_of_apply_add ((hgerm u hu).1 i) he0 hper hx1, ?_⟩
    rw [hper]
    exact hx2
  choose ε hε hεi using key
  obtain ⟨δ, hδ, hδi⟩ := NormalBand.exists_pos_forall_le ε hε
  exact ⟨δ, hδ, fun u hu i s a ha => hεi i u hu s a (ha.trans (hδi i))⟩

/-- Injectivity near the cores, with a uniform width.  For a jointly smooth family `G u` of
twisted band germs, `u ∈ [0, 1]`, there is `ε > 0` such that two parameters `(s, a)`, `(s', a')`
with `s, s' ∈ [0, 2π)` and `|a|, |a'| ≤ ε` have the same image under `G u i` and `G u j` only if
`i = j`, `s = s'` and `a = a'`. -/
theorem exists_pos_forall_eq_of_isTwistedBandGerm [T2Space M] {n : ℕ}
    {G : ℝ → Fin n → ℝ × ℝ → M}
    (hG : ∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) I ∞ fun p : ℝ × ℝ × ℝ => G p.1 i p.2)
    (hgerm : ∀ u ∈ Icc (0 : ℝ) 1, IsTwistedBandGerm I (G u)) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ u ∈ Icc (0 : ℝ) 1, ∀ (i j : Fin n) (s a s' a' : ℝ),
      s ∈ Ico 0 (2 * Real.pi) → s' ∈ Ico 0 (2 * Real.pi) → |a| ≤ ε → |a'| ≤ ε →
      G u i (s, a) = G u j (s', a') → i = j ∧ s = s' ∧ a = a' := by
  set Ψ : Fin n × ℝ × ℝ × ℝ → ℝ × M := fun y => (y.2.1, G y.2.1 y.1 y.2.2) with hΨ
  have hΨc : Continuous Ψ :=
    continuous_prod_of_discrete_left.2 fun i => continuous_fst.prodMk (hG i).continuous
  -- the two candidates for the parameter shifted `m` times around the band
  set σ : ℤ → ℝ → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ :=
    fun m e x => (x.1, x.2.1 + m * (2 * Real.pi), e * x.2.2) with hσ
  have hσc : ∀ m e, Continuous (σ m e) := fun m e =>
    continuous_fst.prodMk (((continuous_fst.comp continuous_snd).add continuous_const).prodMk
      (continuous_const.mul (continuous_snd.comp continuous_snd)))
  set K : Set (Fin n × ℝ × ℝ × ℝ) :=
    univ ×ˢ (Icc 0 1 ×ˢ Icc 0 (2 * Real.pi) ×ˢ Icc (-1) 1) with hKdef
  have hK : IsCompact K :=
    isCompact_univ.prod (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc))
  set h : Fin n × ℝ × ℝ × ℝ → ℝ := fun y => |y.2.2.2| with hh
  have hhc : Continuous h := (continuous_snd.comp (continuous_snd.comp continuous_snd)).abs
  set S : Set ((Fin n × ℝ × ℝ × ℝ) × (Fin n × ℝ × ℝ × ℝ)) := {z | Ψ z.1 = Ψ z.2} with hSdef
  have hS : IsClosed S := isClosed_eq (hΨc.comp continuous_fst) (hΨc.comp continuous_snd)
  set R : Set ((Fin n × ℝ × ℝ × ℝ) × (Fin n × ℝ × ℝ × ℝ)) :=
    {z | z.1.1 = z.2.1 ∧ ∃ (m : ℤ) (U : Set (ℝ × ℝ × ℝ)), IsOpen U ∧
      InjOn (fun x : ℝ × ℝ × ℝ => Ψ (z.1.1, x)) U ∧ z.1.2 ∈ U ∧ σ m 1 z.2.2 ∈ U ∧
        σ m (-1) z.2.2 ∈ U} with hRdef
  have hR : IsOpen R := by
    rw [isOpen_iff_mem_nhds]
    rintro z ⟨hij, m, U, hUo, hUinj, h1, h2, h3⟩
    set N : Set ((Fin n × ℝ × ℝ × ℝ) × (Fin n × ℝ × ℝ × ℝ)) :=
      {z' | z'.1.1 = z.1.1 ∧ z'.2.1 = z.1.1 ∧ z'.1.2 ∈ U ∧ σ m 1 z'.2.2 ∈ U ∧
        σ m (-1) z'.2.2 ∈ U} with hN
    have hNo : IsOpen N := by
      have e1 : IsOpen {z' : (Fin n × ℝ × ℝ × ℝ) × (Fin n × ℝ × ℝ × ℝ) | z'.1.1 = z.1.1} :=
        (isOpen_discrete {z.1.1}).preimage (continuous_fst.comp continuous_fst)
      have e2 : IsOpen {z' : (Fin n × ℝ × ℝ × ℝ) × (Fin n × ℝ × ℝ × ℝ) | z'.2.1 = z.1.1} :=
        (isOpen_discrete {z.1.1}).preimage (continuous_fst.comp continuous_snd)
      have e3 : IsOpen {z' : (Fin n × ℝ × ℝ × ℝ) × (Fin n × ℝ × ℝ × ℝ) | z'.1.2 ∈ U} :=
        hUo.preimage (continuous_snd.comp continuous_fst)
      have e4 : IsOpen
          {z' : (Fin n × ℝ × ℝ × ℝ) × (Fin n × ℝ × ℝ × ℝ) | σ m 1 z'.2.2 ∈ U} :=
        hUo.preimage ((hσc m 1).comp (continuous_snd.comp continuous_snd))
      have e5 : IsOpen
          {z' : (Fin n × ℝ × ℝ × ℝ) × (Fin n × ℝ × ℝ × ℝ) | σ m (-1) z'.2.2 ∈ U} :=
        hUo.preimage ((hσc m (-1)).comp (continuous_snd.comp continuous_snd))
      exact e1.inter (e2.inter (e3.inter (e4.inter e5)))
    have hzN : z ∈ N := ⟨rfl, hij.symm, h1, h2, h3⟩
    refine Filter.mem_of_superset (hNo.mem_nhds hzN) ?_
    rintro z' ⟨g1, g2, g3, g4, g5⟩
    refine ⟨g1.trans g2.symm, m, U, hUo, ?_, g3, g4, g5⟩
    rw [g1]
    exact hUinj
  have h0 : ∀ p ∈ K, ∀ q ∈ K, (p, q) ∈ S → h p ≤ 0 → h q ≤ 0 → (p, q) ∈ R := by
    rintro ⟨i, u, s, a⟩ ⟨-, hu, -⟩ ⟨j, u', s', a'⟩ - heq ha ha'
    have ha0 : a = 0 := abs_nonpos_iff.1 ha
    have ha0' : a' = 0 := abs_nonpos_iff.1 ha'
    subst ha0 ha0'
    simp only [hSdef, hΨ, mem_ofPred_eq, Prod.mk.injEq] at heq
    obtain ⟨huu, hcc⟩ := heq
    subst huu
    obtain ⟨hij, m, hm⟩ := (hgerm u hu).eq_of_core_eq hcc
    obtain ⟨U₀, hU₀, hU₀inj⟩ := exists_nhds_injOn_prodMk_of_injective_mfderiv_slice (hG i)
      (x₀ := (u, (s, (0 : ℝ)))) ((hgerm u hu).2.2.1 i s)
    obtain ⟨U, hUU₀, hUo, hU⟩ := mem_nhds_iff.1 hU₀
    have hσ0 : ∀ e : ℝ, σ m e (u, s', 0) = (u, s, 0) := by
      intro e
      simp only [hσ, mul_zero, Prod.mk.injEq, true_and, and_true]
      exact hm.symm
    refine ⟨hij, m, U, hUo, hU₀inj.mono hUU₀, hU, ?_, ?_⟩
    · show σ m 1 (u, s', 0) ∈ U
      rw [hσ0]
      exact hU
    · show σ m (-1) (u, s', 0) ∈ U
      rw [hσ0]
      exact hU
  obtain ⟨ε₀, hε₀, hmain⟩ := NormalBand.exists_pos_forall_mem_of_isCompact hK hhc hS hR h0
  refine ⟨min ε₀ 1, lt_min hε₀ one_pos, fun u hu i j s a s' a' hs hs' ha ha' heq => ?_⟩
  have ha1 : |a| ≤ 1 := ha.trans (min_le_right _ _)
  have ha1' : |a'| ≤ 1 := ha'.trans (min_le_right _ _)
  have hpK : ((i, u, s, a) : Fin n × ℝ × ℝ × ℝ) ∈ K :=
    ⟨mem_univ _, hu, ⟨hs.1, hs.2.le⟩, abs_le.1 ha1⟩
  have hqK : ((j, u, s', a') : Fin n × ℝ × ℝ × ℝ) ∈ K :=
    ⟨mem_univ _, hu, ⟨hs'.1, hs'.2.le⟩, abs_le.1 ha1'⟩
  have hpq : (((i, u, s, a), (j, u, s', a')) :
      (Fin n × ℝ × ℝ × ℝ) × (Fin n × ℝ × ℝ × ℝ)) ∈ S := by
    simp only [hSdef, hΨ, mem_ofPred_eq, Prod.mk.injEq, true_and]
    exact heq
  obtain ⟨hij, m, U, hUo, hUinj, hxU, hyU, hyU'⟩ :=
    hmain _ hpK _ hqK hpq (ha.trans (min_le_left _ _)) (ha'.trans (min_le_left _ _))
  have hij' : i = j := hij
  subst hij'
  refine ⟨rfl, ?_⟩
  by_cases hm : m = 0
  · -- no shift: both parameters lie in the set on which the map is injective
    have hy : ((u, s', a') : ℝ × ℝ × ℝ) ∈ U := by
      have : σ m 1 (u, s', a') = (u, s', a') := by
        simp [hσ, hm]
      rw [← this]
      exact hyU
    have hval : Ψ (i, (u, s, a)) = Ψ (i, (u, s', a')) := by
      simp only [hΨ, Prod.mk.injEq, true_and]
      exact heq
    have hpair := hUinj hxU hy hval
    simp only [Prod.mk.injEq, true_and] at hpair
    exact hpair
  · -- a shift by `m ≠ 0` turns is impossible for parameters in `[0, 2π)`
    exfalso
    obtain ⟨e, he, hper⟩ := exists_sign_forall_apply_add_int_mul ((hgerm u hu).2.1 i) m
    have hee : e * (e * a') = a' := by
      rcases he with rfl | rfl <;> simp
    have hy : ((u, s' + m * (2 * Real.pi), e * a') : ℝ × ℝ × ℝ) ∈ U := by
      rcases he with rfl | rfl
      · exact hyU
      · exact hyU'
    have hval : Ψ (i, (u, s, a)) = Ψ (i, (u, s' + m * (2 * Real.pi), e * a')) := by
      simp only [hΨ, Prod.mk.injEq, true_and]
      rw [hper, hee]
      exact heq
    have hpair := hUinj hxU hy hval
    simp only [Prod.mk.injEq, true_and] at hpair
    have hlt : |(m : ℝ) * (2 * Real.pi)| < 2 * Real.pi := by
      rw [abs_lt]
      constructor <;> linarith [hs.1, hs.2, hs'.1, hs'.2, hpair.1]
    have hm1 : |(m : ℝ)| < 1 := by
      rw [abs_mul, abs_of_pos Real.two_pi_pos] at hlt
      by_contra hge
      have := mul_le_mul_of_nonneg_right (not_lt.1 hge) Real.two_pi_pos.le
      linarith
    have : |m| < 1 := by exact_mod_cast hm1
    exact hm (Int.abs_lt_one_iff.1 this)

/-- **Tubular neighbourhoods of twisted band germs, with a uniform width.**  For a jointly
smooth family `G u` of germs of annuli and Möbius bands, `u ∈ [0, 1]`, there is `ε > 0` such that
for every `0 < w ≤ ε` and every `u ∈ [0, 1]` the thinner bands `(s, t) ↦ G u i (s, w * t)` form a
family of pairwise disjoint embedded annuli and Möbius bands in the interior of `M`. -/
theorem exists_pos_forall_isTwistedBandFamily_thinBand [T2Space M] {n : ℕ}
    {G : ℝ → Fin n → ℝ × ℝ → M}
    (hG : ∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) I ∞ fun p : ℝ × ℝ × ℝ => G p.1 i p.2)
    (hgerm : ∀ u ∈ Set.Icc (0 : ℝ) 1, IsTwistedBandGerm I (G u)) :
    ∃ ε > 0, ∀ w ∈ Set.Ioc 0 ε, ∀ u ∈ Set.Icc (0 : ℝ) 1,
      IsTwistedBandFamily I fun i q => G u i (q.1, w * q.2) := by
  obtain ⟨ε₁, hε₁, hA⟩ := exists_pos_forall_eq_of_isTwistedBandGerm hG hgerm
  obtain ⟨ε₂, hε₂, hB⟩ := exists_pos_forall_injective_mfderiv_of_isTwistedBandGerm hG hgerm
  refine ⟨min ε₁ ε₂, lt_min hε₁ hε₂, fun w hw u hu => ?_⟩
  have habs : ∀ t ∈ Icc (-1 : ℝ) 1, |w * t| ≤ min ε₁ ε₂ := fun t ht => by
    rw [abs_mul, abs_of_pos hw.1]
    exact (mul_le_of_le_one_right hw.1.le (abs_le.2 ht)).trans hw.2
  have hcomp : ∀ i, (fun q : ℝ × ℝ => G u i (q.1, w * q.2)) =
      fun q => G u i (widthAffine 0 w q) := by
    intro i
    funext q
    simp [widthAffine]
  refine ⟨fun i => ?_, fun i => ?_, fun i s t ht => ?_, ?_, fun i s t ht => ?_⟩
  · show ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ fun q : ℝ × ℝ => G u i (q.1, w * q.2)
    rw [hcomp i]
    exact ((hgerm u hu).1 i).comp (contDiff_widthAffine 0 w).contMDiff
  · rcases (hgerm u hu).2.1 i with h | h
    · exact Or.inl fun s t => h s (w * t)
    · refine Or.inr fun s t => ?_
      show G u i (s + 2 * Real.pi, w * t) = G u i (s, w * -t)
      rw [mul_neg]
      exact h s (w * t)
  · show Function.Injective
      (mfderiv 𝓘(ℝ, ℝ × ℝ) I (fun q : ℝ × ℝ => G u i (q.1, w * q.2)) (s, t))
    rw [hcomp i]
    refine injective_mfderiv_comp_widthAffine ((hgerm u hu).1 i) 0 hw.1.ne' (s, t) ?_
    rw [widthAffine_apply, zero_add]
    exact (hB u hu i s (w * t) ((habs t ht).trans (min_le_right _ _))).1
  · rintro ⟨i, s, t⟩ ⟨hs, ht⟩ ⟨j, s', t'⟩ ⟨hs', ht'⟩ heq
    obtain ⟨hij, hss, htt⟩ := hA u hu i j s (w * t) s' (w * t') hs hs'
      ((habs t ht).trans (min_le_left _ _)) ((habs t' ht').trans (min_le_left _ _)) heq
    rw [hij, hss, mul_left_cancel₀ hw.1.ne' htt]
  · exact (hB u hu i s (w * t) ((habs t ht).trans (min_le_right _ _))).2

end Skein
