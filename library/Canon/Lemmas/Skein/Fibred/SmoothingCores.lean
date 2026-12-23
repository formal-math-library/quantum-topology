/-
The cores of a smoothing of a standard crossing have regular shadows with fewer crossings.
-/
import Canon.Lemmas.Skein.Fibred.ChartChange
import Canon.Lemmas.Skein.Fibred.Cores
import Canon.Lemmas.Skein.Fibred.StandardCores
import Canon.Lemmas.Skein.Kauffman.SmoothingStrip

/-!
# The cores of a smoothing

Let `p : M → F` be a fibred map from an oriented three-manifold and let `c` be a core system
with regular shadows which is standard at a crossing in a fibre chart `φ`
(`Skein.Fibred.IsStandardCores`).  A smoothing of the crossing replaces the two strands of `c` in
the image of the standard ball by the two arcs of a standard smoothing, which lie in the
horizontal plane of the chart.  This file shows that the cores of the smoothing have again
regular shadows, with fewer crossings.

Near each of its points a new core is an old core run through at another speed, or the image in
the chart of a band of the smoothing; so its shadow is immersed.  A point of a new core lies
outside the image of the ball, where it is a point of an old core, or on an arc of the smoothing;
no point of an old core outside the image of the ball lies over the shadow of the ball, and two
points of the arcs with the same shadow coincide.  So two different points of the new cores with
the same shadow are two such points of the old cores: the double points of the new shadows are
double points of the old shadows other than the crossing of the chart, with the same branches.

## Main statements

* `Skein.Fibred.IsCoreSystem.apply_eq_apply_iff`: two points of a core system coincide exactly
  if they are the same parameter point.
* `Skein.Fibred.IsFibreChart.deriv_shadow_comp_affine`: the velocity of the shadow of a curve
  run through at another speed.
* `Skein.Fibred.IsFibreChart.deriv_shadow_smoothingStrip_ne_zero`: in a fibre chart the shadow
  of the core of a band of a smoothing is immersed.
* `Skein.Fibred.IsStandardCores.isRegularOver_smoothing`: the cores of a smoothing are regular
  and have fewer crossings.
-/

open Set Filter Topology Function
open scoped Manifold ContDiff

noncomputable section

namespace Skein.Fibred

open Skein.KauffmanSphere (zeroArcs inftyArcs smoothingStrip axis)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {F : Type*} [TopologicalSpace F]

omit [IsManifold I ∞ M] in
/-- Two points of a core system coincide exactly if they lie on the same curve at parameters
differing by an integer. -/
theorem IsCoreSystem.apply_eq_apply_iff {n : ℕ} {c : Fin n → ℝ → M} (hc : IsCoreSystem I c)
    {i j : Fin n} {s s' : ℝ} : c i s = c j s' ↔ i = j ∧ ∃ k : ℤ, s' = s + k := by
  constructor
  · exact hc.2.2.2.1 i j s s'
  · rintro ⟨rfl, k, rfl⟩
    exact (hc.apply_add_intCast i s k).symm

section Chart

variable {o : Manifold.Orientation I M} {p : M → F}
  {e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2))} {ψ : EuclideanSpace ℝ (Fin 3) → M}

/-- **The shadow of a curve run through at another speed.**  If near the parameter `s` the curve
`τ` is the smooth curve `σ` run through from `a` with speed `w`, then the velocity at `s` of the
shadow of `τ`, read in the base chart of a fibre chart, is `w` times the velocity of the shadow
of `σ` at `a + w s`. -/
theorem IsFibreChart.deriv_shadow_comp_affine (h : IsFibreChart o p e ψ) {σ τ : ℝ → M}
    {a w s : ℝ} (hσ : ContMDiff 𝓘(ℝ, ℝ) I ∞ σ) (hi : I.IsInteriorPoint (σ (a + w * s)))
    (hs : p (σ (a + w * s)) ∈ e.source) (hev : ∀ᶠ r in 𝓝 s, τ r = σ (a + w * r)) :
    deriv (fun r => e (p (τ r))) s = w • deriv (fun t => e (p (σ t))) (a + w * s) := by
  have h1 : (fun r => e (p (τ r))) =ᶠ[𝓝 s] fun r => (fun t => e (p (σ t))) (a + w * r) := by
    filter_upwards [hev] with r hr
    rw [hr]
  rw [h1.deriv_eq]
  have h2 : DifferentiableAt ℝ (fun t => e (p (σ t))) (a + w * s) :=
    (h.contDiffAt_comp hσ hi hs).differentiableAt (by simp)
  have h3 : HasDerivAt (fun r : ℝ => a + w * r) w s := by
    simpa using ((hasDerivAt_id s).const_mul w).const_add a
  exact (h2.hasDerivAt.scomp s h3).deriv

/-- **The shadow of the core of a band of a smoothing is immersed.**  If near the parameter `s`
the curve `τ` is, in a fibre chart, the core of a band of a smoothing run through by a function
`θ` with nonzero derivative at `s`, then the shadow of `τ`, read in the base chart, has nonzero
velocity at `s`: the band is a horizontal immersed strip. -/
theorem IsFibreChart.deriv_shadow_smoothingStrip_ne_zero (h : IsFibreChart o p e ψ)
    {d d' : Fin 4} (hdd : d' = d + 1 ∨ d' = d + 3) {θ : ℝ → ℝ} {θ' s : ℝ}
    (hθ : HasDerivAt θ θ' s) (hθ' : θ' ≠ 0) {τ : ℝ → M}
    (hev : ∀ᶠ r in 𝓝 s, τ r = ψ (smoothingStrip (axis d) (axis d') (θ r, 0))) :
    deriv (fun r => e (p (τ r))) s ≠ 0 := by
  set σ := smoothingStrip (axis d) (axis d') with hσ
  have hσd : DifferentiableAt ℝ σ (θ s, 0) :=
    (KauffmanSphere.contDiff_smoothingStrip _ _).differentiable (by simp) _
  have hline : HasDerivAt (fun r : ℝ => ((θ r, 0) : ℝ × ℝ)) (θ', 0) s :=
    hθ.prodMk (hasDerivAt_const s 0)
  have hΓ : HasDerivAt (fun r => σ (θ r, 0)) (fderiv ℝ σ (θ s, 0) (θ', 0)) s :=
    HasFDerivAt.comp_hasDerivAt (l := σ) s hσd.hasFDerivAt hline
  have h1 : (fun r => e (p (τ r))) =ᶠ[𝓝 s] fun r => Reidemeister.shadowL (σ (θ r, 0)) := by
    filter_upwards [hev] with r hr
    rw [hr, h.chart_proj]
  have hd : deriv (fun r => Reidemeister.shadowL (σ (θ r, 0))) s =
      Reidemeister.shadowL (fderiv ℝ σ (θ s, 0) (θ', 0)) :=
    (Reidemeister.shadowL.hasFDerivAt.comp_hasDerivAt s hΓ).deriv
  rw [h1.deriv_eq, hd]
  intro h0
  have h2 : fderiv ℝ σ (θ s, 0) (θ', 0) 2 = 0 := by
    have ha : HasDerivAt (fun r => σ (θ r, 0) 2) (fderiv ℝ σ (θ s, 0) (θ', 0) 2) s :=
      (EuclideanSpace.proj (2 : Fin 3) :
        EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt s hΓ
    have hb : HasDerivAt (fun r => σ (θ r, 0) 2) 0 s := by
      simp only [hσ, KauffmanSphere.smoothingStrip_apply_two]
      exact hasDerivAt_const s 0
    exact ha.unique hb
  have h3 : fderiv ℝ σ (θ s, 0) (θ', 0) = 0 :=
    Reidemeister.eq_of_shadowL_eq_of_heightL_eq (by rw [h0, map_zero]) (by simp [h2])
  have h4 := KauffmanSphere.injective_fderiv_smoothingStrip hdd (T := θ s) (t := 0) (by simp)
    (h3.trans (map_zero _).symm)
  exact hθ' (congrArg Prod.fst h4)

end Chart

/-- **The cores of a smoothing are regular and have fewer crossings.**  Let the core
system `c` be standard at a crossing in the fibre chart `φ`, with regular shadows, and let `b` be
a family of maps of the plane with cores `c`.  If the cores of the family of bands `b'` are the
points of `c` outside the image of the standard ball together with the arcs `C` of a smoothing,
and `b'` is near each point of its cores the map `b` or, at a point of the box `crossBox` inside
the ball, a band of the smoothing, run through at another speed, then the cores of `b'` have
regular shadows with fewer crossings than `c`. -/
theorem IsStandardCores.isRegularOver_smoothing [T2Space F]
    {o : Manifold.Orientation I M} {p : M → F} (hp : IsFibred o p) {n : ℕ} {c : Fin n → ℝ → M}
    {e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2))} {φ : EuclideanSpace ℝ (Fin 3) → M}
    {i₁ i₂ : Fin n} {t₁ c₁ t₂ c₂ : ℝ} (hst : IsStandardCores o p c e φ i₁ i₂ t₁ c₁ t₂ c₂)
    (hc : IsCoreSystem I c) (hreg : IsRegularOver o p c univ)
    {b : Fin n → ℝ × ℝ → M} (hbc : ∀ i s, b i (s, 0) = c i s)
    {C : Set (EuclideanSpace ℝ (Fin 3))} (hC : C = zeroArcs ∨ C = inftyArcs)
    {n' : ℕ} {b' : Fin n' → ℝ × ℝ → M} (hb' : IsBandFamily I b')
    (hcore : ∀ x, (∃ i s, b' i (s, 0) = x) ↔
      ((∃ i s, b i (s, 0) = x) ∧ x ∉ φ '' standardBall) ∨ x ∈ φ '' (C ∩ standardBall))
    (hloc : ∀ i s, (∃ (i₀ : Fin n) (a w e : ℝ), w ≠ 0 ∧ |e| = 1 ∧
        ∀ᶠ q in 𝓝 ((s, 0) : ℝ × ℝ), b' i q = b i₀ (a + w * q.1, e * q.2)) ∨
      ∃ (d d' : Fin 4) (θ : ℝ → ℝ) (e : ℝ), (d' = d + 1 ∨ d' = d + 3) ∧ |e| = 1 ∧
        ContDiffAt ℝ ∞ θ s ∧ deriv θ s ≠ 0 ∧
        smoothingStrip (axis d) (axis d') (θ s, 0) ∈ KauffmanSphere.crossBox ∧
        ∀ᶠ q in 𝓝 ((s, 0) : ℝ × ℝ),
          b' i q = φ (smoothingStrip (axis d) (axis d') (θ q.1, e * q.2))) :
    IsRegularOver o p (fun i s => b' i (s, 0)) univ ∧
      (crossingSet p fun i s => b' i (s, 0)).ncard < (crossingSet p c).ncard := by
  have hφ := hst.chart
  set c' : Fin n' → ℝ → M := fun i s => b' i (s, 0) with hc'def
  have hc' : IsCoreSystem I c' := isCoreSystem_of_isBandFamily hb'
  have hC2 : ∀ q ∈ C, q 2 = 0 := by
    rcases hC with rfl | rfl <;> exact fun q hq => hq.1
  have hline : ∀ s : ℝ, Tendsto (fun r : ℝ => ((r, 0) : ℝ × ℝ)) (𝓝 s) (𝓝 (s, 0)) := fun s =>
    (continuous_id.prodMk continuous_const).tendsto s
  -- near each of its points a new core is an old core, or a core of the smoothing in the ball
  have hkind : ∀ i s,
      (∃ (i₀ : Fin n) (a w : ℝ), w ≠ 0 ∧ ∀ᶠ r in 𝓝 s, c' i r = c i₀ (a + w * r)) ∨
      (c' i s ∈ φ '' standardBall ∧ deriv (fun r => e (p (c' i r))) s ≠ 0) := by
    intro i s
    rcases hloc i s with ⟨i₀, a, w, ε, hw, -, hev⟩ | ⟨d, d', θ, ε, hdd, -, hθ, hθ', hball, hev⟩
    · left
      refine ⟨i₀, a, w, hw, ?_⟩
      filter_upwards [(hline s).eventually hev] with r hr
      show b' i (r, 0) = c i₀ (a + w * r)
      rw [hr, mul_zero, hbc]
    · right
      have hev' : ∀ᶠ r in 𝓝 s, c' i r = φ (smoothingStrip (axis d) (axis d') (θ r, 0)) := by
        filter_upwards [(hline s).eventually hev] with r hr
        show b' i (r, 0) = φ (smoothingStrip (axis d) (axis d') (θ r, 0))
        rw [hr, mul_zero]
      exact ⟨⟨_, fun k => (hball k).trans (by norm_num), hev'.self_of_nhds.symm⟩,
        hφ.deriv_shadow_smoothingStrip_ne_zero hdd
        (hθ.differentiableAt (by simp)).hasDerivAt hθ' hev'⟩
  -- a point of a new core is a point of an old core outside the ball or a point of the arcs
  have hpoint : ∀ i s, ((∃ i₀ s₀, c i₀ s₀ = c' i s) ∧ c' i s ∉ φ '' standardBall) ∨
      c' i s ∈ φ '' (C ∩ standardBall) := by
    intro i s
    have h0 := (hcore (c' i s)).1 ⟨i, s, rfl⟩
    simpa only [hbc] using h0
  -- the points of the old cores over the shadow of the ball lie in the image of the ball
  have hcol : ∀ i₀ s₀ (q : EuclideanSpace ℝ (Fin 3)), q ∈ standardBall →
      p (c i₀ s₀) = p (φ q) → c i₀ s₀ ∈ φ '' standardBall := by
    intro i₀ s₀ q hq hpq
    have h0 : |q 0| ≤ 3 := hq 0
    have h1 : |q 1| ≤ 3 := hq 1
    have hhill : ∀ x : ℝ, |hill x| ≤ 3 := fun x =>
      abs_le.2 ⟨by linarith [hill_nonneg x], by linarith [hill_le_one x]⟩
    rcases hst.column i₀ s₀ q (by linarith) (by linarith) hpq with ⟨-, h⟩ | ⟨-, h⟩
    · refine ⟨_, fun k => ?_, h.symm⟩
      fin_cases k
      · simpa using h0
      · simp
      · simpa using hhill (q 0)
    · refine ⟨_, fun k => ?_, h.symm⟩
      fin_cases k
      · simp
      · simpa using h1
      · simpa using hhill (q 1)
  -- two different points of the new cores with the same shadow lie outside the image of the ball
  have hpair : ∀ i j s s', p (c' i s) = p (c' j s') → c' i s ≠ c' j s' →
      c' i s ∉ φ '' standardBall := by
    intro i j s s' hsh hne
    rcases hpoint i s with ⟨-, h⟩ | ⟨q, ⟨hqC, hq⟩, hqx⟩
    · exact h
    · exfalso
      rcases hpoint j s' with ⟨⟨j₀, s₀, h0⟩, hout⟩ | ⟨q', ⟨hq'C, -⟩, hq'x⟩
      · apply hout
        rw [← h0]
        apply hcol j₀ s₀ q hq
        rw [h0, hqx, hsh]
      · apply hne
        rw [← hqx, ← hq'x]
        have hpq : p (φ q) = p (φ q') := by rw [hqx, hq'x, hsh]
        have hsh' : Reidemeister.shadowL q = Reidemeister.shadowL q' := by
          rw [← hφ.chart_proj, ← hφ.chart_proj, hpq]
        rw [Reidemeister.eq_of_shadowL_eq_of_heightL_eq hsh'
          (by simp [hC2 q hqC, hC2 q' hq'C])]
  -- near a point outside the image of the ball a new core is an old core
  have hold : ∀ i s, c' i s ∉ φ '' standardBall →
      ∃ (i₀ : Fin n) (a w : ℝ), w ≠ 0 ∧ ∀ᶠ r in 𝓝 s, c' i r = c i₀ (a + w * r) := by
    intro i s hout
    rcases hkind i s with h | ⟨h, -⟩
    · exact h
    · exact absurd h hout
  have hint : ∀ i s, I.IsInteriorPoint (c i s) := hc.2.2.2.2
  -- the new shadows are regular
  have hregular : IsRegularOver o p c' univ := by
    refine isRegularOver_of_exists_isFibreChart hc' (fun i s _ => ?_)
      (fun i j s s' _ hsh hne => ?_) (fun i j k s s' s'' _ hsh hsh' => ?_)
    · -- the shadows are immersed
      rcases hkind i s with ⟨i₀, a, w, hw, hev⟩ | ⟨⟨q, -, hq⟩, hne⟩
      · obtain ⟨e₀, ψ₀, h₀, hsrc⟩ := hp (c i₀ (a + w * s)) (hint _ _)
        have h0 : c' i s = c i₀ (a + w * s) := hev.self_of_nhds
        refine ⟨e₀, ψ₀, h₀, by rw [h0]; exact hsrc, ?_⟩
        rw [h₀.deriv_shadow_comp_affine (hc.1 i₀) (hint _ _) hsrc hev]
        exact smul_ne_zero hw (hreg.1 e₀ ψ₀ h₀ i₀ _ (mem_univ _) hsrc)
      · exact ⟨e, φ, hφ, by rw [← hq]; exact hφ.proj_mem_source q, hne⟩
    · -- the double points are transversal
      have hne' : c' i s ≠ c' j s' := fun h => hne (hc'.apply_eq_apply_iff.1 h)
      obtain ⟨i₀, a, w, hw, hev⟩ := hold i s (hpair i j s s' hsh hne')
      obtain ⟨j₀, a', w', hw', hev'⟩ := hold j s' (hpair j i s' s hsh.symm hne'.symm)
      have h0 : c' i s = c i₀ (a + w * s) := hev.self_of_nhds
      have h0' : c' j s' = c j₀ (a' + w' * s') := hev'.self_of_nhds
      obtain ⟨e₀, ψ₀, h₀, hsrc⟩ := hp (c i₀ (a + w * s)) (hint _ _)
      have hsh₀ : p (c i₀ (a + w * s)) = p (c j₀ (a' + w' * s')) := by rw [← h0, ← h0', hsh]
      have hsrc' : p (c j₀ (a' + w' * s')) ∈ e₀.source := by rw [← hsh₀]; exact hsrc
      refine ⟨e₀, ψ₀, h₀, by rw [h0]; exact hsrc, ?_⟩
      rw [h₀.deriv_shadow_comp_affine (hc.1 i₀) (hint _ _) hsrc hev,
        h₀.deriv_shadow_comp_affine (hc.1 j₀) (hint _ _) hsrc' hev']
      have hli := hreg.2.1 e₀ ψ₀ h₀ i₀ j₀ (a + w * s) (a' + w' * s') (mem_univ _) hsrc hsh₀
        (fun h => hne' (by rw [h0, h0']; exact hc.apply_eq_apply_iff.2 h))
      rw [LinearIndependent.pair_iff] at hli ⊢
      intro x y hxy
      rw [smul_smul, smul_smul] at hxy
      obtain ⟨hx, hy⟩ := hli _ _ hxy
      exact ⟨(mul_eq_zero.1 hx).resolve_right hw, (mul_eq_zero.1 hy).resolve_right hw'⟩
    · -- no triple points
      rw [← hc'.apply_eq_apply_iff, ← hc'.apply_eq_apply_iff, ← hc'.apply_eq_apply_iff]
      by_contra hcon
      have hij : c' i s ≠ c' j s' := fun h => hcon (Or.inl h)
      have hjk : c' j s' ≠ c' k s'' := fun h => hcon (Or.inr (Or.inl h))
      have hik : c' i s ≠ c' k s'' := fun h => hcon (Or.inr (Or.inr h))
      obtain ⟨i₀, a, w, -, hev⟩ := hold i s (hpair i j s s' hsh hij)
      obtain ⟨j₀, a', w', -, hev'⟩ := hold j s' (hpair j i s' s hsh.symm hij.symm)
      obtain ⟨k₀, a'', w'', -, hev''⟩ := hold k s'' (hpair k j s'' s' hsh'.symm hjk.symm)
      have h0 : c' i s = c i₀ (a + w * s) := hev.self_of_nhds
      have h0' : c' j s' = c j₀ (a' + w' * s') := hev'.self_of_nhds
      have h0'' : c' k s'' = c k₀ (a'' + w'' * s'') := hev''.self_of_nhds
      rw [h0, h0'] at hsh hij
      rw [h0', h0''] at hsh' hjk
      rw [h0, h0''] at hik
      rcases hreg.2.2 i₀ j₀ k₀ _ _ _ (mem_univ _) hsh hsh' with h | h | h
      · exact hij (hc.apply_eq_apply_iff.2 h)
      · exact hjk (hc.apply_eq_apply_iff.2 h)
      · exact hik (hc.apply_eq_apply_iff.2 h)
  -- the crossing of the chart is a crossing of the old shadows
  have hover := hst.strand_over 0 (by norm_num)
  have hunder := hst.strand_under 0 (by norm_num)
  rw [mul_zero, add_zero] at hover hunder
  have hy₀ : p (φ 0) ∈ crossingSet p c := by
    refine ⟨i₁, i₂, t₁, t₂, ?_, ?_, fun h => ?_⟩
    · rw [hover, hφ.proj, hφ.proj]
      simp
    · rw [hunder, hφ.proj, hφ.proj]
      simp
    · have h1 := hc.apply_eq_apply_iff.2 h
      rw [hover, hunder] at h1
      have h2 := congrArg (fun q : EuclideanSpace ℝ (Fin 3) => q 2) (hφ.injective h1)
      have h3 : (1 : ℝ) = -1 := by simpa [hill_zero] using h2
      norm_num at h3
  -- the crossings of the new shadows are crossings of the old shadows other than this one
  have hsub : crossingSet p c' ⊆ crossingSet p c \ {p (φ 0)} := by
    rintro y ⟨i, j, s, s', hi, hj, hne⟩
    have hne' : c' i s ≠ c' j s' := fun h => hne (hc'.apply_eq_apply_iff.1 h)
    have hsh : p (c' i s) = p (c' j s') := hi.trans hj.symm
    have hout := hpair i j s s' hsh hne'
    obtain ⟨i₀, a, w, -, hev⟩ := hold i s hout
    obtain ⟨j₀, a', w', -, hev'⟩ := hold j s' (hpair j i s' s hsh.symm hne'.symm)
    have h0 : c' i s = c i₀ (a + w * s) := hev.self_of_nhds
    have h0' : c' j s' = c j₀ (a' + w' * s') := hev'.self_of_nhds
    refine ⟨⟨i₀, j₀, a + w * s, a' + w' * s', by rw [← h0]; exact hi, by rw [← h0']; exact hj,
      fun h => hne' (by rw [h0, h0']; exact hc.apply_eq_apply_iff.2 h)⟩, fun hy => ?_⟩
    apply hout
    rw [h0]
    refine hcol i₀ _ 0 (fun k => by simp) ?_
    rw [← h0, hi]
    exact hy
  have hfin := hreg.finite_crossingSet hp hc
  exact ⟨hregular, Set.ncard_lt_ncard ⟨fun y hy => (hsub hy).1, fun h => (hsub (h hy₀)).2 rfl⟩
    hfin⟩

end Skein.Fibred
