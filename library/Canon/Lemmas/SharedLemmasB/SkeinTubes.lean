import Canon.Lemmas.Skein.CoreTube
import Canon.Lemmas.Skein.IsotopyExtension.Main
import Canon.Lemmas.Skein.SameBands.Cores
import Canon.Lemmas.Skein.TwistedBandFamily
import Canon.Topology.Knot.ColoredJones.KauffmanBracket

/-!
# Tubes around smooth bands

`Skein.FramedLink` records a framed link in a smooth manifold as the union of smoothly embedded
annuli, `FramedLink` records it by closed tubes around the annuli.  In an oriented three-manifold
every family of smooth annuli is the family of the middle annuli of pairwise disjoint tubes, with
the same parameters.

## Main statements

* `SharedLemmasB.exists_circle_map`: a map of period one as a map of the circle.
* `SharedLemmasB.exists_tubes`: tubes around given bands.
* `SharedLemmasB.exists_framedLink_ribbon_eq`: a smooth framed link is the union of the annuli of a
  framed link given by tubes.
-/

open Set Topology unitInterval
open scoped Manifold ContDiff

noncomputable section

namespace SharedLemmasB

/-- A continuous map of period one in its first variable is a continuous map of the product of
the circle with the space of the other variable. -/
theorem exists_circle_map {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {g : ℝ × X → Y} (hg : Continuous g) (hper : ∀ s x, g (s + 1, x) = g (s, x)) :
    ∃ f : C(Circle × X, Y), ∀ s x, f (Circle.exp (2 * Real.pi * s), x) = g (s, x) := by
  have hpi : (0 : ℝ) < 2 * Real.pi := Real.two_pi_pos
  have hexp : IsOpenQuotientMap fun s : ℝ => Circle.exp (2 * Real.pi * s) := by
    have h1 : IsOpenQuotientMap Circle.exp :=
      ⟨fun z => ⟨Complex.arg z, Circle.exp_arg z⟩, Circle.exp.continuous,
        isLocalHomeomorph_circleExp.isOpenMap⟩
    exact h1.comp (Homeomorph.mulLeft₀ (2 * Real.pi) hpi.ne').isOpenQuotientMap
  have hq := (hexp.prodMap (IsOpenQuotientMap.id (X := X))).isQuotientMap
  have hint : ∀ (k : ℤ) s x, g (s + k, x) = g (s, x) := fun k s x => by
    have hp : Function.Periodic (fun s => g (s, x)) 1 := fun s => hper s x
    have := hp.int_mul k s
    simpa using this
  let q : C(ℝ × X, Circle × X) := ⟨_, hq.continuous⟩
  have hq' : IsQuotientMap q := hq
  have hfac : Function.FactorsThrough g q := by
    rintro ⟨s, x⟩ ⟨s', x'⟩ h
    obtain ⟨h1, h2⟩ := Prod.mk.inj h
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 h1
    have e : s = s' + m := by
      have : 2 * Real.pi * s = 2 * Real.pi * (s' + m) := by rw [hm]; ring
      exact mul_left_cancel₀ hpi.ne' this
    obtain rfl : x = x' := h2
    rw [e, hint]
  refine ⟨hq'.lift ⟨g, hg⟩ hfac, fun s x => ?_⟩
  have := DFunLike.congr_fun (hq'.lift_comp ⟨g, hg⟩ hfac) (s, x)
  exact this

/-- Every point of the circle is the image of a parameter. -/
theorem exists_circleExp_eq (θ : Circle) : ∃ s : ℝ, Circle.exp (2 * Real.pi * s) = θ :=
  ⟨Complex.arg θ / (2 * Real.pi), by
    rw [mul_div_cancel₀ _ Real.two_pi_pos.ne', Circle.exp_arg]⟩

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {J : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold J ∞ M]

/-- **Thin tubes.**  The thin bands of a family of bands of an oriented three-manifold, of some
width `w`, are the middle annuli of pairwise disjoint tubes. -/
theorem exists_thinTubes [T2Space M] (o : Manifold.Orientation J M)
    (hE : Module.finrank ℝ E = 3) {n : ℕ} {b : Fin n → ℝ × ℝ → M} (hb : Skein.IsBandFamily J b) :
    ∃ w : ℝ, 0 < w ∧ w ≤ 1 ∧ ∃ f : Fin n → C(Circle × I × I, M),
      (Function.Injective fun p : Fin n × (Circle × I × I) => f p.1 p.2) ∧
      ∀ i (s : ℝ) (t : I), f i (Circle.exp (2 * Real.pi * s), FramedLink.band t,
        ⟨1 / 2, by norm_num, by norm_num⟩) = b i (s, w * (2 * t - 1)) := by
  obtain ⟨hsm, hper, himm, hinj, hint⟩ := hb
  have hz : |(0 : ℝ)| ≤ 1 := by simp
  -- disjoint neighbourhoods of the cores
  have hK : ∀ i, IsCompact ((fun s : ℝ => b i (s, 0)) '' Icc 0 1) := fun i =>
    isCompact_Icc.image ((hsm i).continuous.comp (by fun_prop))
  have hrange : ∀ i s, b i (s, 0) ∈ (fun s : ℝ => b i (s, 0)) '' Icc 0 1 := fun i s => by
    have hp : Function.Periodic (fun s : ℝ => b i (s, 0)) 1 := fun s => hper i s 0
    refine ⟨Int.fract s, ⟨Int.fract_nonneg s, (Int.fract_lt_one s).le⟩, ?_⟩
    have h := hp.sub_int_mul_eq (x := s) ⌊s⌋
    rw [mul_one] at h
    exact h
  obtain ⟨V, hV, hKV, hVd⟩ := Skein.exists_pairwise_disjoint_isOpen_of_isCompact hK
    fun i j hij => Set.disjoint_left.2 (by
      rintro _ ⟨s, -, rfl⟩ ⟨s', -, h⟩
      exact hij (hinj i j s 0 s' 0 hz hz h.symm).1)
  have hbV : ∀ i s, b i (s, 0) ∈ V i := fun i s => hKV i (hrange i s)
  -- the bands thickened about their cores
  choose Ψ hΨ hΨper hΨb hpres using fun i => Skein.CoreTube.exists_preservesAt_axis o hE (hsm i)
    (hper i) (fun s => himm i s 0 hz) (fun s => hint i s 0 hz)
  have hax : ∀ i (s : ℝ), Ψ i !₂[s, 0, 0] = b i (s, 0) := fun i s => by
    rw [hΨb i _ (by simp)]
    simp
  choose r hr hbox hboxinj using fun i => Skein.CoreTube.exists_pos_forall_preservesAt_box (hΨ i)
    (hΨper i) (hax i) (hpres i) (fun s s' h => (hinj i i s 0 s' 0 hz hz h).2.2) (hV i) (hbV i)
  obtain ⟨ρ, hρ0, hρ1, hρr⟩ : ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ 1 ∧ ∀ i, ρ ≤ r i := by
    have h : ∀ᶠ ρ in 𝓝[>] (0 : ℝ), 0 < ρ ∧ ρ ≤ 1 ∧ ∀ i, ρ ≤ r i := by
      have h1 : ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ∀ i, ρ ∈ Ioc 0 (r i) :=
        Filter.eventually_all.2 fun i => Ioc_mem_nhdsGT (hr i)
      filter_upwards [h1, Ioc_mem_nhdsGT one_pos] with ρ h2 h3
      exact ⟨h3.1, h3.2, fun i => (h2 i).2⟩
    exact h.exists
  have habs : ∀ t : I, |ρ * (2 * (t : ℝ) - 1)| ≤ ρ := fun t => by
    rw [abs_mul, abs_of_pos hρ0]
    exact mul_le_of_le_one_right hρ0.le (abs_le.2 ⟨by linarith [t.2.1], by linarith [t.2.2]⟩)
  -- the tubes
  have htube : ∀ i, ∃ f : C(Circle × I × I, M), ∀ s (x : I × I),
      f (Circle.exp (2 * Real.pi * s), x) =
        Ψ i !₂[s, ρ * (2 * (x.1 : ℝ) - 1), ρ * (2 * (x.2 : ℝ) - 1)] := fun i =>
    exists_circle_map (g := fun p : ℝ × I × I =>
      Ψ i !₂[p.1, ρ * (2 * (p.2.1 : ℝ) - 1), ρ * (2 * (p.2.2 : ℝ) - 1)])
      ((hΨ i).continuous.comp (by fun_prop)) fun s x => by
        refine (congrArg (Ψ i) ?_).trans (hΨper i _)
        ext k
        fin_cases k <;> simp
  choose f hf using htube
  refine ⟨ρ / 2, by positivity, by linarith, f, ?_, fun i s t => ?_⟩
  · rintro ⟨i, θ, x⟩ ⟨j, θ', x'⟩ h
    obtain ⟨s, rfl⟩ := exists_circleExp_eq θ
    obtain ⟨s', rfl⟩ := exists_circleExp_eq θ'
    have h' : f i (Circle.exp (2 * Real.pi * s), x) = f j (Circle.exp (2 * Real.pi * s'), x') := h
    rw [hf, hf] at h'
    have hbd : ∀ (i : Fin n) (s : ℝ) (x : I × I),
        |(!₂[s, ρ * (2 * (x.1 : ℝ) - 1), ρ * (2 * (x.2 : ℝ) - 1)] : EuclideanSpace ℝ (Fin 3)) 1| ≤
          r i ∧
        |(!₂[s, ρ * (2 * (x.1 : ℝ) - 1), ρ * (2 * (x.2 : ℝ) - 1)] : EuclideanSpace ℝ (Fin 3)) 2| ≤
          r i := fun i s x => ⟨(habs x.1).trans (hρr i), (habs x.2).trans (hρr i)⟩
    obtain rfl : i = j := by
      by_contra hij
      exact Set.disjoint_left.1 (hVd hij) (hbox i _ (hbd i s x).1 (hbd i s x).2).2
        (h' ▸ (hbox j _ (hbd j s' x').1 (hbd j s' x').2).2)
    obtain ⟨k, hk⟩ := hboxinj i _ _ (hbd i s x).1 (hbd i s x).2 (hbd i s' x').1 (hbd i s' x').2 h'
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 0) hk
    have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 1) hk
    have h2 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 2) hk
    simp only [Skein.CoreTube.add_zsmul_single_apply] at h0 h1 h2
    have e0 : s' = s + k := by simpa using h0
    have e1 : (x'.1 : ℝ) = x.1 := by simpa [hρ0.ne'] using h1
    have e2 : (x'.2 : ℝ) = x.2 := by simpa [hρ0.ne'] using h2
    have ex : x = x' := Prod.ext (Subtype.ext e1.symm) (Subtype.ext e2.symm)
    have eθ : Circle.exp (2 * Real.pi * s) = Circle.exp (2 * Real.pi * s') := by
      rw [e0]
      exact Circle.exp_eq_exp.2 ⟨-k, by push_cast; ring⟩
    rw [ex, eθ]
  · rw [hf, hΨb i _ (show ρ * (2 * (1 / 2 : ℝ) - 1) = 0 by ring)]
    congr 1
    refine Prod.ext rfl ?_
    simp only [FramedLink.band, Matrix.cons_val_one, Matrix.cons_val_zero]
    ring

/-- **Tubes around given bands.**  A family of bands of an oriented three-manifold is the family
of the middle annuli of pairwise disjoint tubes, with the same parameters: the thin bands have
such tubes, and an ambient isotopy carries them to the given ones. -/
theorem exists_tubes [T2Space M] (o : Manifold.Orientation J M)
    (hE : Module.finrank ℝ E = 3) {n : ℕ} {b : Fin n → ℝ × ℝ → M} (hb : Skein.IsBandFamily J b) :
    ∃ f : Fin n → C(Circle × I × I, M),
      (Function.Injective fun p : Fin n × (Circle × I × I) => f p.1 p.2) ∧
      ∀ i (s : ℝ) (t : I), f i (Circle.exp (2 * Real.pi * s), FramedLink.band t,
        ⟨1 / 2, by norm_num, by norm_num⟩) = b i (s, 2 * t - 1) := by
  obtain ⟨w, hw0, hw1, f, hf, hfb⟩ := exists_thinTubes o hE hb
  obtain ⟨Φ, h1, -, -, hΦ⟩ := (Skein.isotopyCarries_thinBand hE hb.isTwistedBandFamily hw0 hw1).symm
  have hinj : Function.Injective fun x : M => (Φ (1, x)).2 := fun x y h => by
    have h' : Φ (1, x) = Φ (1, y) := Prod.ext ((h1 (1, x)).trans (h1 (1, y)).symm) h
    exact (Prod.mk.inj (Φ.injective h')).2
  have hcont : Continuous fun x : M => (Φ (1, x)).2 :=
    continuous_snd.comp (Φ.continuous.comp (by fun_prop))
  refine ⟨fun i => ContinuousMap.comp ⟨_, hcont⟩ (f i), fun p q h => hf (hinj h), fun i s t => ?_⟩
  have ht : |2 * (t : ℝ) - 1| ≤ 1 := abs_le.2 ⟨by linarith [t.2.1], by linarith [t.2.2]⟩
  have key := hΦ (i, 2 * Real.pi * s, 2 * (t : ℝ) - 1) ht
  have e : 2 * Real.pi * s / (2 * Real.pi) = s := mul_div_cancel_left₀ _ Real.two_pi_pos.ne'
  simp only [e] at key
  show (Φ (1, f i _)).2 = _
  rw [hfb, key]

/-- A smooth framed link of an oriented three-manifold is the union of the annuli of a framed
link given by tubes. -/
theorem exists_framedLink_ribbon_eq (o : Manifold.Orientation J M) (hE : Module.finrank ℝ E = 3)
    (L : Skein.FramedLink J M) : ∃ T : FramedLink M, T.ribbon = L := by
  have := L.t2Space
  obtain ⟨n, b, hb, hL⟩ := L.exists_bands
  obtain ⟨f, hf, hfb⟩ := exists_tubes o hE hb
  refine ⟨⟨Fin n, f, hf⟩, ?_⟩
  have hL' : (L : Set M) = Skein.bandSet b := hL
  rw [hL']
  ext x
  constructor
  · rintro ⟨i, θ, t, rfl⟩
    obtain ⟨s, rfl⟩ := exists_circleExp_eq θ
    exact ⟨i, s, 2 * t - 1, abs_le.2 ⟨by linarith [t.2.1], by linarith [t.2.2]⟩, (hfb i s t).symm⟩
  · rintro ⟨i, s, t, ht, rfl⟩
    refine ⟨i, Circle.exp (2 * Real.pi * s), ⟨(t + 1) / 2, by linarith [(abs_le.1 ht).1],
      by linarith [(abs_le.1 ht).2]⟩, ?_⟩
    refine (hfb i s _).trans ?_
    congr 2
    ring

end SharedLemmasB
