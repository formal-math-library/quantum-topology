/-
Slices of small slope of a family of band germs are band germs.
-/
import Canon.Lemmas.Skein.BandPerturbation

/-!
# Slices of a family of band germs

Let `G u`, `u ∈ [0, 1]`, be a jointly smooth family of band germs.  If the time `u` of the
family is made to depend on the parameter `s` of the core, as `u = a + w * σ s` with a profile
`σ` of period `1` with values in `[0, 1]`, the maps `(s, t) ↦ G (a + w * σ s) i (s, t)` are
again band germs as soon as the slope `w` is small, uniformly in the base time `a` and in a
compact family of profiles (`Skein.exists_pos_forall_isBandGerm_slice`).

The proof reads the maps as the slices of one smooth map with the three parameters `(w, a, v)`.
For `w = 0` the slice is `G a`, and the two conditions of a band germ that are not immediate, the
injectivity of the differential along the core and the embedding of the cores, are open
conditions in the parameters near a compact set, by the slice lemmas
`Skein.eventually_injective_mfderiv_slice_prod` and
`Skein.exists_nhds_injOn_prodMk_of_injective_mfderiv_slice_prod` with a normed space of
parameters.
-/

open Set Filter Topology
open scoped Manifold ContDiff

noncomputable section

namespace Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]

/-- **Slices of small slope of a family of band germs are band germs.**  Let `G u`
be a jointly smooth family of maps of the strip which are band germs for `u` in `[0, 1]`, and
let `σ v i`, for `v` in `[0, 1]`, be smooth functions of period `1` on the parameter lines with
values in `[0, 1]`, depending smoothly on `v`.  Then there is `w₀ > 0` such that for every time
`a ≥ 0`, every `0 ≤ w ≤ w₀` with `a + w ≤ 1` and every `v` in `[0, 1]` the maps
`(s, t) ↦ G (a + w * σ v i s) i (s, t)`, in which the time of the family depends on the
parameter of the core, form a family of band germs. -/
theorem exists_pos_forall_isBandGerm_slice [T2Space M] {n : ℕ}
    {G : ℝ → Fin n → ℝ × ℝ → M}
    (hG : ∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) I ∞ fun q : ℝ × ℝ × ℝ => G q.1 i q.2)
    (hgerm : ∀ u ∈ Set.Icc (0 : ℝ) 1, IsBandGerm I (G u)) {σ : ℝ → Fin n → ℝ → ℝ}
    (hσ : ∀ i, ContDiff ℝ ∞ fun q : ℝ × ℝ => σ q.1 i q.2)
    (hper : ∀ v i s, σ v i (s + 1) = σ v i s)
    (h01 : ∀ v ∈ Set.Icc (0 : ℝ) 1, ∀ i s, σ v i s ∈ Set.Icc (0 : ℝ) 1) :
    ∃ w₀ : ℝ, 0 < w₀ ∧ ∀ a w v : ℝ, 0 ≤ a → 0 ≤ w → w ≤ w₀ → a + w ≤ 1 → v ∈ Set.Icc (0 : ℝ) 1 →
      IsBandGerm I fun i (q : ℝ × ℝ) => G (a + w * σ v i q.1) i q := by
  -- the maps with the three parameters `(w, a, v)`
  set Φ : Fin n → (ℝ × ℝ × ℝ) × (ℝ × ℝ) → M := fun i x =>
    G (x.1.2.1 + x.1.1 * σ x.1.2.2 i x.2.1) i x.2 with hΦdef
  have hΦ : ∀ i, ContMDiff 𝓘(ℝ, (ℝ × ℝ × ℝ) × (ℝ × ℝ)) I ∞ (Φ i) := by
    intro i
    have hσi : ContDiff ℝ ∞ fun x : (ℝ × ℝ × ℝ) × (ℝ × ℝ) => σ x.1.2.2 i x.2.1 :=
      (hσ i).comp ((contDiff_snd.comp (contDiff_snd.comp contDiff_fst)).prodMk
        (contDiff_fst.comp contDiff_snd))
    have hmap : ContDiff ℝ ∞ fun x : (ℝ × ℝ × ℝ) × (ℝ × ℝ) =>
        ((x.1.2.1 + x.1.1 * σ x.1.2.2 i x.2.1, x.2) : ℝ × ℝ × ℝ) :=
      ((contDiff_fst.comp (contDiff_snd.comp contDiff_fst)).add
        ((contDiff_fst.comp contDiff_fst).mul hσi)).prodMk contDiff_snd
    exact (hG i).comp (contMDiff_iff_contDiff.2 hmap)
  have hrange : ∀ a w v : ℝ, 0 ≤ a → 0 ≤ w → a + w ≤ 1 → v ∈ Icc (0 : ℝ) 1 → ∀ i s,
      a + w * σ v i s ∈ Icc (0 : ℝ) 1 := by
    intro a w v ha hw haw hv i s
    obtain ⟨h0, h1⟩ := h01 v hv i s
    have := mul_nonneg hw h0
    have := mul_le_of_le_one_right hw h1
    exact ⟨by linarith, by linarith⟩
  have hslice0 : ∀ i a, a ∈ Icc (0 : ℝ) 1 → ∀ v s : ℝ, Function.Injective
      (mfderiv 𝓘(ℝ, ℝ × ℝ) I (fun q : ℝ × ℝ => Φ i ((0, a, v), q)) (s, 0)) := by
    intro i a ha v s
    have e : (fun q : ℝ × ℝ => Φ i ((0, a, v), q)) = G a i := by
      funext q
      simp only [hΦdef, zero_mul, add_zero]
    rw [e]
    exact (hgerm a ha).2.2.1 i s
  -- immersion along the cores, for small `w`
  have himm : ∀ i : Fin n, ∃ ε : ℝ, 0 < ε ∧ ∀ w a v : ℝ, |w| ≤ ε → a ∈ Icc (0 : ℝ) 1 →
      v ∈ Icc (0 : ℝ) 1 → ∀ s ∈ Icc (0 : ℝ) 1, Function.Injective
        (mfderiv 𝓘(ℝ, ℝ × ℝ) I (fun q : ℝ × ℝ => Φ i ((w, a, v), q)) (s, 0)) := by
    intro i
    set Q : Set ((ℝ × ℝ × ℝ) × (ℝ × ℝ)) := {x | Function.Injective
      (mfderiv 𝓘(ℝ, ℝ × ℝ) I (fun q : ℝ × ℝ => Φ i (x.1, q)) x.2)} with hQ
    set K₀ : Set ((ℝ × ℝ × ℝ) × (ℝ × ℝ)) :=
      ({0} ×ˢ (Icc 0 1 ×ˢ Icc 0 1)) ×ˢ (Icc 0 1 ×ˢ {0}) with hK₀
    have hK₀c : IsCompact K₀ :=
      (isCompact_singleton.prod (isCompact_Icc.prod isCompact_Icc)).prod
        (isCompact_Icc.prod isCompact_singleton)
    have hsub : K₀ ⊆ interior Q := by
      rintro ⟨⟨w, a, v⟩, s, t⟩ ⟨⟨hw, ha, -⟩, -, ht⟩
      have hw0 : w = 0 := hw
      have ht0 : t = 0 := ht
      subst hw0 ht0
      rw [mem_interior_iff_mem_nhds]
      exact eventually_injective_mfderiv_slice_prod (hΦ i)
        (x₀ := ((0, a, v), (s, (0 : ℝ)))) (hslice0 i a ha v s)
    obtain ⟨δ, hδ, hδsub⟩ := hK₀c.exists_thickening_subset_open isOpen_interior hsub
    refine ⟨δ / 2, by positivity, fun w a v hw ha hv s hs => ?_⟩
    have hx : (((w, a, v), (s, 0)) : (ℝ × ℝ × ℝ) × (ℝ × ℝ)) ∈ Metric.thickening δ K₀ := by
      rw [Metric.mem_thickening_iff]
      refine ⟨((0, a, v), (s, 0)), ⟨⟨rfl, ha, hv⟩, hs, rfl⟩, ?_⟩
      have hd : dist (((w, a, v), (s, 0)) : (ℝ × ℝ × ℝ) × (ℝ × ℝ)) ((0, a, v), (s, 0)) =
          |w| := by
        simp [Prod.dist_eq]
      rw [hd]
      linarith
    exact interior_subset (hδsub hx)
  choose ε hε hεi using himm
  obtain ⟨δ₁, hδ₁, hδ₁i⟩ := NormalBand.exists_pos_forall_le ε hε
  -- embedding of the cores, for small `w`
  set Ψ : Fin n → (ℝ × ℝ × ℝ) × (ℝ × ℝ) → (ℝ × ℝ × ℝ) × M := fun i x => (x.1, Φ i x) with hΨ
  have hΨc : ∀ i, Continuous (Ψ i) := fun i => continuous_fst.prodMk (hΦ i).continuous
  set τ : ℤ → (ℝ × ℝ × ℝ) × (ℝ × ℝ) → (ℝ × ℝ × ℝ) × (ℝ × ℝ) :=
    fun k x => (x.1, x.2.1 + k, x.2.2) with hτ
  have hτc : ∀ k, Continuous (τ k) := fun k =>
    continuous_fst.prodMk (((continuous_fst.comp continuous_snd).add continuous_const).prodMk
      (continuous_snd.comp continuous_snd))
  set K : Set ((ℝ × ℝ × ℝ) × (ℝ × ℝ)) :=
    (Icc 0 1 ×ˢ (Icc 0 1 ×ˢ Icc 0 1)) ×ˢ (Icc 0 1 ×ˢ {0}) with hKdef
  have hK : IsCompact K :=
    (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)).prod
      (isCompact_Icc.prod isCompact_singleton)
  set h : (ℝ × ℝ × ℝ) × (ℝ × ℝ) → ℝ := fun x => |x.1.1| with hh
  have hhc : Continuous h := (continuous_fst.comp continuous_fst).abs
  have h0 : ∀ i j, ∀ x ∈ K, ∀ y ∈ K, h x ≤ 0 → h y ≤ 0 → Ψ i x = Ψ j y →
      i = j ∧ ∃ (k : ℤ) (U : Set ((ℝ × ℝ × ℝ) × (ℝ × ℝ))), IsOpen U ∧ InjOn (Ψ i) U ∧ x ∈ U ∧
        τ k y ∈ U := by
    rintro i j ⟨⟨w, a, v⟩, s, t⟩ ⟨⟨-, ha, -⟩, -, ht⟩ ⟨⟨w', a', v'⟩, s', t'⟩ ⟨-, -, ht'⟩ hw hw' heq
    have ht0 : t = 0 := ht
    have ht0' : t' = 0 := ht'
    have hw0 : w = 0 := abs_nonpos_iff.1 hw
    have hw0' : w' = 0 := abs_nonpos_iff.1 hw'
    subst ht0 ht0' hw0 hw0'
    simp only [hΨ, Prod.mk.injEq] at heq
    obtain ⟨⟨-, haa, hvv⟩, hcc⟩ := heq
    subst haa hvv
    simp only [hΦdef, zero_mul, add_zero] at hcc
    obtain ⟨hij, k, hk⟩ := (hgerm a ha).2.2.2.1 i j s s' hcc
    obtain ⟨U₀, hU₀, hU₀inj⟩ := exists_nhds_injOn_prodMk_of_injective_mfderiv_slice_prod (hΦ i)
      (x₀ := ((0, a, v), (s, (0 : ℝ)))) (hslice0 i a ha v s)
    obtain ⟨U, hUU₀, hUo, hU⟩ := mem_nhds_iff.1 hU₀
    refine ⟨hij, -k, U, hUo, hU₀inj.mono hUU₀, hU, ?_⟩
    have : s' + ((-k : ℤ) : ℝ) = s := by
      rw [hk]
      push_cast
      ring
    show (((0, a, v), (s' + ((-k : ℤ) : ℝ), (0 : ℝ))) : (ℝ × ℝ × ℝ) × (ℝ × ℝ)) ∈ U
    rw [this]
    exact hU
  obtain ⟨ε₀, hε₀, hmain⟩ := NormalBand.exists_pos_forall_injOn_shift hΨc hτc hK hhc h0
  refine ⟨min (min ε₀ 1) δ₁, lt_min (lt_min hε₀ one_pos) hδ₁, fun a w v ha hw hw₀ haw hv => ?_⟩
  have hwε : w ≤ ε₀ := hw₀.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hw1 : w ≤ 1 := hw₀.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hwδ : w ≤ δ₁ := hw₀.trans (min_le_right _ _)
  have ha1 : a ∈ Icc (0 : ℝ) 1 := ⟨ha, by linarith⟩
  have hu := hrange a w v ha hw haw hv
  have hsm : ∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ fun q : ℝ × ℝ => G (a + w * σ v i q.1) i q :=
    fun i => contMDiff_slice_prod (hΦ i) (w, a, v)
  have hp : ∀ i s t, G (a + w * σ v i (s + 1)) i (s + 1, t) = G (a + w * σ v i s) i (s, t) := by
    intro i s t
    rw [hper]
    exact (hgerm _ (hu i s)).2.1 i s t
  have hpk : ∀ (i : Fin n) (k : ℤ) (s t : ℝ),
      G (a + w * σ v i (s + k)) i (s + k, t) = G (a + w * σ v i s) i (s, t) := fun i k s t =>
    apply_add_int_of_periodic (f := fun q : ℝ × ℝ => G (a + w * σ v i q.1) i q) (hp i) k s t
  have hmod : ∀ s : ℝ, toIcoMod (one_pos : (0 : ℝ) < 1) 0 s ∈ Icc (0 : ℝ) 1 ∧
      s = toIcoMod (one_pos : (0 : ℝ) < 1) 0 s + (toIcoDiv (one_pos : (0 : ℝ) < 1) 0 s : ℤ) := by
    intro s
    have h1 := toIcoMod_mem_Ico (one_pos : (0 : ℝ) < 1) 0 s
    rw [zero_add] at h1
    have h2 := toIcoMod_add_toIcoDiv_zsmul (one_pos : (0 : ℝ) < 1) 0 s
    rw [zsmul_eq_mul, mul_one] at h2
    exact ⟨⟨h1.1, h1.2.le⟩, h2.symm⟩
  refine ⟨hsm, hp, fun i s => ?_, fun i j s s' heq => ?_, fun i s => (hgerm _ (hu i s)).2.2.2.2 i s⟩
  · obtain ⟨hs₀, hs⟩ := hmod s
    have hinj := hεi i w a v (by rw [abs_of_nonneg hw]; exact hwδ.trans (hδ₁i i)) ha1 hv _ hs₀
    rw [hs]
    exact injective_mfderiv_add_int_of_periodic (hsm i) (hp i) _ hinj
  · obtain ⟨hs₀, hs⟩ := hmod s
    obtain ⟨hs₀', hs'⟩ := hmod s'
    set s₀ := toIcoMod (one_pos : (0 : ℝ) < 1) 0 s with hs₀def
    set s₀' := toIcoMod (one_pos : (0 : ℝ) < 1) 0 s' with hs₀def'
    have hxK : (((w, a, v), (s₀, 0)) : (ℝ × ℝ × ℝ) × (ℝ × ℝ)) ∈ K :=
      ⟨⟨⟨hw, hw1⟩, ha1, hv⟩, hs₀, rfl⟩
    have hyK : (((w, a, v), (s₀', 0)) : (ℝ × ℝ × ℝ) × (ℝ × ℝ)) ∈ K :=
      ⟨⟨⟨hw, hw1⟩, ha1, hv⟩, hs₀', rfl⟩
    have hhw : h ((w, a, v), (s₀, 0)) ≤ ε₀ := by
      simp only [hh, abs_of_nonneg hw]
      exact hwε
    have hhw' : h ((w, a, v), (s₀', 0)) ≤ ε₀ := by
      simp only [hh, abs_of_nonneg hw]
      exact hwε
    have hxy : Ψ i ((w, a, v), (s₀, 0)) = Ψ j ((w, a, v), (s₀', 0)) := by
      simp only [hΨ, hΦdef, Prod.mk.injEq, true_and]
      rw [← hpk i (toIcoDiv (one_pos : (0 : ℝ) < 1) 0 s) s₀ 0,
        ← hpk j (toIcoDiv (one_pos : (0 : ℝ) < 1) 0 s') s₀' 0, ← hs, ← hs']
      exact heq
    obtain ⟨hij, k, U, hUo, hUinj, hxU, hyU⟩ := hmain i j _ hxK _ hyK hhw hhw' hxy
    subst hij
    have hval : Ψ i ((w, a, v), (s₀, 0)) = Ψ i (τ k ((w, a, v), (s₀', 0))) := by
      rw [hxy]
      simp only [hΨ, hτ, hΦdef, Prod.mk.injEq, true_and]
      exact (hpk i k s₀' 0).symm
    have hpair := hUinj hxU hyU hval
    simp only [hτ, Prod.mk.injEq, true_and, and_true] at hpair
    refine ⟨rfl, toIcoDiv (one_pos : (0 : ℝ) < 1) 0 s' - toIcoDiv (one_pos : (0 : ℝ) < 1) 0 s
      - k, ?_⟩
    push_cast
    linarith [hs, hs', hpair]

end Skein
