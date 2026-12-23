/-
The shadows of the strands of a thin band near the shadows of its core: local statements.
-/
import Canon.Lemmas.Skein.MarkedReidemeister.Strands
import Canon.Lemmas.Diagram.MarkedShadow.Regular
import Canon.Lemmas.Diagram.MarkedShadow.Realization
import Canon.Lemmas.Skein.Fibred.ShadowTrack
import Canon.Lemmas.Skein.Fibred.Charts
import Canon.Lemmas.Reidemeister.EdgeData

/-!
# Shadows of the strands of a thin band: local statements

Let `b` be a family of bands realising the marked diagram `D` in the oriented three-manifold `M`
over the surface `F`, and let `ℓ k` be two multipliers.  The strands of the `i`-th band at the
levels `w ℓ k` have shadows `σ ↦ p (b i (σ, w ℓ k))` which for small `w` follow the `i`-th curve
of `D`.  This file describes where two such shadows can meet when `w` is small, near each pair
of parameters `(σ₀, τ₀)`:

* if the curve of `D` has different points at `σ₀` and `τ₀`, the strands do not meet
  (`Diagram.MarkedDiagram.eventually_shadow_strand_ne`);
* if `σ₀` and `τ₀` are the same point of the circle, the strands meet only where they are the
  same point of the same strand (`Diagram.MarkedDiagram.eventually_eq_of_shadow_strand_eq`),
  because the shadow of the band is an immersion of the strip;
* if `σ₀` and `τ₀` are the two parameters of a vertex of `D`, each strand through the first
  branch meets each strand through the second branch exactly once
  (`Diagram.MarkedDiagram.exists_strand_track`), transversally, and the velocities and the
  heights of the two strands there have the same relative position as those of the two branches
  of the core (`Diagram.MarkedDiagram.eventually_strand_sign`).
-/

open Set Filter Topology Function
open scoped Manifold ContDiff

noncomputable section

namespace Skein.Fibred

/-- A map with an injective strict derivative at a point is injective near the point. -/
theorem eventually_eq_of_hasStrictFDerivAt {P W : Type*} [NormedAddCommGroup P]
    [NormedSpace ℝ P] [FiniteDimensional ℝ P] [NormedAddCommGroup W] [NormedSpace ℝ W]
    {f : P → W} {L : P →L[ℝ] W} {x : P} (h : HasStrictFDerivAt f L x)
    (hL : Function.Injective L) : ∀ᶠ q : P × P in 𝓝 (x, x), f q.1 = f q.2 → q.1 = q.2 := by
  obtain ⟨K, hK0, hK⟩ := (L : P →ₗ[ℝ] W).exists_antilipschitzWith (LinearMap.ker_eq_bot.2 hL)
  have hc : (0 : ℝ) < (K : ℝ)⁻¹ / 2 := by
    have : (0 : ℝ) < K := by exact_mod_cast hK0
    positivity
  filter_upwards [h.isLittleO.def hc] with q hq hqq
  have h1 : ‖L (q.1 - q.2)‖ ≤ (K : ℝ)⁻¹ / 2 * ‖q.1 - q.2‖ := by
    have h0 := hq
    rw [hqq, sub_self, zero_sub, norm_neg] at h0
    exact h0
  have h2 : ‖q.1 - q.2‖ ≤ K * ‖L (q.1 - q.2)‖ := by
    have := hK.le_mul_dist (q.1 - q.2) 0
    simpa [dist_eq_norm] using this
  have hKpos : (0 : ℝ) < K := by exact_mod_cast hK0
  have h3 : ‖q.1 - q.2‖ ≤ ‖q.1 - q.2‖ / 2 := by
    calc ‖q.1 - q.2‖ ≤ K * ‖L (q.1 - q.2)‖ := h2
      _ ≤ K * ((K : ℝ)⁻¹ / 2 * ‖q.1 - q.2‖) := by gcongr
      _ = ‖q.1 - q.2‖ / 2 := by field_simp
  have h4 : ‖q.1 - q.2‖ ≤ 0 := by linarith [norm_nonneg (q.1 - q.2)]
  exact sub_eq_zero.1 (norm_le_zero_iff.1 h4)

end Skein.Fibred

namespace Diagram.MarkedDiagram

open Skein Skein.Fibred

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} {F : Type*} [TopologicalSpace F] [ChartedSpace H' F]
  {e e₁ : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2))}
  {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]

/-! ### Maps into the surface read in smooth local coordinates -/

/-- A smooth map into the surface read in smooth local coordinates is smooth. -/
theorem contDiffAt_chart_comp (he : ContMDiffOn J 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ∞ e e.source)
    {g : P → F} {x : P} (hg : ContMDiffAt 𝓘(ℝ, P) J ∞ g x) (hx : g x ∈ e.source) :
    ContDiffAt ℝ ∞ (fun y => e (g y)) x :=
  contMDiffAt_iff_contDiffAt.1 ((he.contMDiffAt (e.open_source.mem_nhds hx)).comp x hg)

/-- The derivative of a map into the surface read in smooth local coordinates is the image of
its derivative under the differential of the coordinates. -/
theorem fderiv_chart_comp (he : ContMDiffOn J 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ∞ e e.source)
    {g : P → F} {x : P} (hg : MDifferentiableAt 𝓘(ℝ, P) J g x) (hx : g x ∈ e.source) (v : P) :
    fderiv ℝ (fun y => e (g y)) x v =
      mfderiv J 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) e (g x) (mfderiv 𝓘(ℝ, P) J g x v) := by
  have h1 : MDifferentiableAt J 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) e (g x) :=
    (he.contMDiffAt (e.open_source.mem_nhds hx)).mdifferentiableAt (by simp)
  have h3 : mfderiv 𝓘(ℝ, P) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (e ∘ g) x =
      (mfderiv J 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) e (g x)).comp (mfderiv 𝓘(ℝ, P) J g x) :=
    mfderiv_comp x h1 hg
  have h4 : fderiv ℝ (fun y => e (g y)) x =
      mfderiv 𝓘(ℝ, P) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (e ∘ g) x := by
    rw [mfderiv_eq_fderiv]
    rfl
  rw [h4, h3]
  rfl

/-- A map into the surface with injective differential at a point has injective derivative
there when read in smooth local coordinates. -/
theorem injective_fderiv_chart_comp
    (he : ContMDiffOn J 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ∞ e e.source)
    (he' : ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) J ∞ e.symm e.target)
    {g : P → F} {x : P} (hg : MDifferentiableAt 𝓘(ℝ, P) J g x) (hx : g x ∈ e.source)
    (hinj : Injective (mfderiv 𝓘(ℝ, P) J g x)) : Injective (fderiv ℝ (fun y => e (g y)) x) := by
  intro v w hvw
  rw [fderiv_chart_comp he hg hx, fderiv_chart_comp he hg hx] at hvw
  exact hinj (injective_mfderiv_chart he he' hx hvw)

/-- If the images of two vectors under a linear map are linearly independent, so are their
images under an injective linear map. -/
theorem linearIndependent_pair_of_comp {V W : Type*} [AddCommGroup V] [Module ℝ V]
    [AddCommGroup W] [Module ℝ W] [TopologicalSpace V] [TopologicalSpace W]
    (A A₁ : V →L[ℝ] W) {v w : V} (h : LinearIndependent ℝ ![A v, A w]) (hA₁ : Injective A₁) :
    LinearIndependent ℝ ![A₁ v, A₁ w] := by
  have h2 : ![A v, A w] = (A : V →ₗ[ℝ] W) ∘ ![v, w] := by
    ext k
    fin_cases k <;> rfl
  rw [h2] at h
  have h1 := (h.of_comp _).map' (A₁ : V →ₗ[ℝ] W) (LinearMap.ker_eq_bot.2 hA₁)
  have h3 : ![A₁ v, A₁ w] = (A₁ : V →ₗ[ℝ] W) ∘ ![v, w] := by
    ext k
    fin_cases k <;> rfl
  rw [h3]
  exact h1

/-- Whether the velocities of two curves on the surface through a common point are linearly
independent does not depend on the smooth local coordinates in which they are read. -/
theorem linearIndependent_deriv_chart_of_chart
    (he : ContMDiffOn J 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ∞ e e.source)
    (he₁ : ContMDiffOn J 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ∞ e₁ e₁.source)
    (he₁' : ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) J ∞ e₁.symm e₁.target)
    {γ γ' : ℝ → F} {s t : ℝ} (hγ : MDifferentiableAt 𝓘(ℝ, ℝ) J γ s)
    (hγ' : MDifferentiableAt 𝓘(ℝ, ℝ) J γ' t) (h : γ s = γ' t) (hs : γ s ∈ e.source)
    (hs₁ : γ s ∈ e₁.source)
    (hli : LinearIndependent ℝ ![deriv (fun u => e (γ u)) s, deriv (fun u => e (γ' u)) t]) :
    LinearIndependent ℝ ![deriv (fun u => e₁ (γ u)) s, deriv (fun u => e₁ (γ' u)) t] := by
  have ht : γ' t ∈ e.source := h ▸ hs
  have ht₁ : γ' t ∈ e₁.source := h ▸ hs₁
  rw [deriv_chart_comp_eq he hγ hs, deriv_chart_comp_eq he hγ' ht] at hli
  rw [deriv_chart_comp_eq he₁ hγ hs₁, deriv_chart_comp_eq he₁ hγ' ht₁]
  have key : ∀ (y y' : F) (v w : E'), y = y' → y ∈ e₁.source →
      LinearIndependent ℝ
        ![(mfderiv J 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) e y : E' →L[ℝ] EuclideanSpace ℝ (Fin 2)) v,
          (mfderiv J 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) e y' : E' →L[ℝ] EuclideanSpace ℝ (Fin 2))
            w] →
      LinearIndependent ℝ
        ![(mfderiv J 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) e₁ y : E' →L[ℝ] EuclideanSpace ℝ (Fin 2)) v,
          (mfderiv J 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) e₁ y' : E' →L[ℝ] EuclideanSpace ℝ (Fin 2))
            w] := by
    rintro y _ v w rfl hy hvw
    exact linearIndependent_pair_of_comp _ _ hvw (injective_mfderiv_chart he₁ he₁' hy)
  exact key _ _ _ _ h hs₁ hli

/-! ### The shadow of a band -/

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace H M]
  [IsManifold I ∞ M] {n : ℕ} {D : MarkedDiagram J F n} {o : Manifold.Orientation I M}
  {p : M → F} {sec : F → M} {b : Fin n → ℝ × ℝ → M} {ψ : EuclideanSpace ℝ (Fin 3) → M}

/-- The shadow of a band is a smooth map of the plane of parameters into the surface. -/
theorem contMDiff_shadow_band (hps : IsSectioned I J p sec) (hb : IsTwistedBandFamily I b)
    (i : Fin n) : ContMDiff 𝓘(ℝ, ℝ × ℝ) J ∞ fun x => p (b i x) :=
  hps.contMDiff_proj.comp (hb.1 i)

/-- The shadows of the level curves of a band at the levels `w ℓ`, as a map of the plane of the
pairs `(w, σ)` into the surface, are smooth. -/
theorem contMDiff_shadow_strand (hps : IsSectioned I J p sec) (hb : IsTwistedBandFamily I b)
    (i : Fin n) (c : ℝ) : ContMDiff 𝓘(ℝ, ℝ × ℝ) J ∞ fun q : ℝ × ℝ => p (b i (q.2, q.1 * c)) :=
  (contMDiff_shadow_band hps hb i).comp
    (contDiff_snd.prodMk (contDiff_fst.mul contDiff_const)).contMDiff

/-- **The shadow of a band is locally injective** at the points of the strip at which its
differential is injective. -/
theorem eventually_eq_of_shadow_band_eq (hp : IsFibred o p)
    (hps : IsSectioned I J p sec) (hb : IsTwistedBandFamily I b) (i : Fin n) {x : ℝ × ℝ}
    (hx : |x.2| ≤ 1)
    (himm : Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) J (fun y => p (b i y)) x)) :
    ∀ᶠ q : (ℝ × ℝ) × (ℝ × ℝ) in 𝓝 (x, x), p (b i q.1) = p (b i q.2) → q.1 = q.2 := by
  obtain ⟨e, ψ, hψ, hsrc⟩ := hp (b i x) (hb.2.2.2.2 i x.1 x.2 (abs_le.1 hx))
  have hd := hψ.isDiscChart hps
  have hsm := contMDiff_shadow_band hps hb i
  have h1 : ContDiffAt ℝ ∞ (fun y => e (p (b i y))) x :=
    contDiffAt_chart_comp hd.1 hsm.contMDiffAt hsrc
  have h2 := injective_fderiv_chart_comp hd.1 hd.2.1 (hsm.mdifferentiableAt (by simp)) hsrc himm
  filter_upwards [eventually_eq_of_hasStrictFDerivAt (h1.hasStrictFDerivAt (by simp)) h2]
    with q hq hqq
  exact hq (congrArg e hqq)

/-! ### Strands over different points and over the same point of the core -/

/-- Near parameters at which the shadow of the core has different points, the shadows of the
strands of a thin band do not meet. -/
theorem eventually_shadow_strand_ne [T2Space F] (hps : IsSectioned I J p sec)
    (hb : IsTwistedBandFamily I b) (i : Fin n) (ℓ : Fin 2 → ℝ) {σ₀ τ₀ : ℝ}
    (hne : p (b i (σ₀, 0)) ≠ p (b i (τ₀, 0))) :
    ∀ᶠ z : ℝ × ℝ × ℝ in 𝓝 (0, σ₀, τ₀), ∀ k k',
      p (b i (z.2.1, z.1 * ℓ k)) ≠ p (b i (z.2.2, z.1 * ℓ k')) := by
  obtain ⟨U₁, U₂, hU₁, hU₂, h1, h2, hdisj⟩ := t2_separation hne
  have hcont := (contMDiff_shadow_band hps hb i).continuous
  rw [eventually_all]
  intro k
  rw [eventually_all]
  intro k'
  have hc₁ : ContinuousAt (fun z : ℝ × ℝ × ℝ => p (b i (z.2.1, z.1 * ℓ k))) (0, σ₀, τ₀) :=
    (hcont.comp (by fun_prop : Continuous fun z : ℝ × ℝ × ℝ => (z.2.1, z.1 * ℓ k))).continuousAt
  have hc₂ : ContinuousAt (fun z : ℝ × ℝ × ℝ => p (b i (z.2.2, z.1 * ℓ k'))) (0, σ₀, τ₀) :=
    (hcont.comp (by fun_prop : Continuous fun z : ℝ × ℝ × ℝ => (z.2.2, z.1 * ℓ k'))).continuousAt
  have m₁ : p (b i (((0 : ℝ), σ₀, τ₀).2.1, ((0 : ℝ), σ₀, τ₀).1 * ℓ k)) ∈ U₁ := by
    simpa using h1
  have m₂ : p (b i (((0 : ℝ), σ₀, τ₀).2.2, ((0 : ℝ), σ₀, τ₀).1 * ℓ k')) ∈ U₂ := by
    simpa using h2
  filter_upwards [hc₁.preimage_mem_nhds (hU₁.mem_nhds m₁),
    hc₂.preimage_mem_nhds (hU₂.mem_nhds m₂)] with z hz1 hz2 heq
  have hz2' : p (b i (z.2.1, z.1 * ℓ k)) ∈ U₂ := by rw [heq]; exact hz2
  exact Set.disjoint_left.1 hdisj hz1 hz2'

/-- Near parameters which are the same point of the circle of the core, the shadows of the
strands of a thin band meet only at the same point of the band: the second point of the strip is
obtained from the first by going around the band. -/
theorem eventually_eq_of_shadow_strand_eq (hp : IsFibred o p) (hps : IsSectioned I J p sec)
    (hb : IsRealizationBand D o p b) (i : Fin n) (ℓ : Fin 2 → ℝ) (σ₀ : ℝ) (j : ℤ) :
    ∀ᶠ z : ℝ × ℝ × ℝ in 𝓝 (0, σ₀, σ₀ + j * (2 * Real.pi)), ∀ k k',
      p (b i (z.2.1, z.1 * ℓ k)) = p (b i (z.2.2, z.1 * ℓ k')) →
        z.2.2 = z.2.1 + j * (2 * Real.pi) ∧ z.1 * ℓ k = windSign b i j * (z.1 * ℓ k') := by
  have hloc := eventually_eq_of_shadow_band_eq hp hps hb.1 i (x := (σ₀, 0)) (by simp)
    (hb.2.2.1 i σ₀ 0 (by simp))
  rw [eventually_all]
  intro k
  rw [eventually_all]
  intro k'
  have hcts : Tendsto (fun z : ℝ × ℝ × ℝ => (((z.2.1, z.1 * ℓ k) : ℝ × ℝ),
        ((z.2.2 - j * (2 * Real.pi), windSign b i j * (z.1 * ℓ k')) : ℝ × ℝ)))
      (𝓝 (0, σ₀, σ₀ + j * (2 * Real.pi))) (𝓝 ((σ₀, 0), (σ₀, 0))) := by
    have h1 : ContinuousAt (fun z : ℝ × ℝ × ℝ => (((z.2.1, z.1 * ℓ k) : ℝ × ℝ),
        ((z.2.2 - j * (2 * Real.pi), windSign b i j * (z.1 * ℓ k')) : ℝ × ℝ)))
        (0, σ₀, σ₀ + j * (2 * Real.pi)) := by fun_prop
    have h2 := h1.tendsto
    simpa using h2
  filter_upwards [hcts.eventually hloc] with z hz heq
  have h3 : b i (z.2.2, z.1 * ℓ k') =
      b i (z.2.2 - j * (2 * Real.pi), windSign b i j * (z.1 * ℓ k')) := by
    have := hb.1.apply_add_int_mul i j (z.2.2 - j * (2 * Real.pi)) (z.1 * ℓ k')
    rw [sub_add_cancel] at this
    exact this
  have h4 := hz (heq.trans (congrArg p h3))
  have h5 : z.2.1 = z.2.2 - j * (2 * Real.pi) := congrArg Prod.fst h4
  exact ⟨by linarith, congrArg Prod.snd h4⟩

/-- Near parameters which are the same point of the circle of the core, the shadows of two
strands of a thin band at levels with different absolute values meet only if they are the same
strand at the same point. -/
theorem eventually_same_of_shadow_strand_eq (hp : IsFibred o p) (hps : IsSectioned I J p sec)
    (hb : IsRealizationBand D o p b) (i : Fin n) {ℓ : Fin 2 → ℝ} (h0 : ∀ k, ℓ k ≠ 0)
    (hne : |ℓ 0| ≠ |ℓ 1|) (σ₀ : ℝ) (j : ℤ) :
    ∀ᶠ z : ℝ × ℝ × ℝ in 𝓝 (0, σ₀, σ₀ + j * (2 * Real.pi)), ∀ k k', z.1 ≠ 0 →
      p (b i (z.2.1, z.1 * ℓ k)) = p (b i (z.2.2, z.1 * ℓ k')) →
        k = k' ∧ ∃ m : ℤ, z.2.2 = z.2.1 + turns b i * m * (2 * Real.pi) := by
  filter_upwards [eventually_eq_of_shadow_strand_eq hp hps hb i ℓ σ₀ j] with z hz k k' hw heq
  obtain ⟨h1, h2⟩ := hz k k' heq
  have h3 : ℓ k = windSign b i j * ℓ k' := by
    have : z.1 * (ℓ k - windSign b i j * ℓ k') = 0 := by linarith
    have := (mul_eq_zero.1 this).resolve_left hw
    linarith
  have habs : |ℓ k| = |ℓ k'| := by rw [h3, abs_windSign_mul]
  have hkk : k = k' := by
    by_contra hkk
    have : (k = 0 ∧ k' = 1) ∨ (k = 1 ∧ k' = 0) := by
      fin_cases k <;> fin_cases k' <;> simp_all
    rcases this with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hne habs
    · exact hne habs.symm
  subst hkk
  refine ⟨rfl, ?_⟩
  have hw1 : windSign b i j = 1 := by
    rcases windSign_eq_one_or b i j with h | h
    · exact h
    · rw [h] at h3
      have : ℓ k = 0 := by linarith
      exact absurd this (h0 k)
  obtain ⟨m, rfl⟩ := exists_eq_turns_mul_of_windSign b i hw1
  exact ⟨m, by rw [h1]; push_cast; ring⟩

/-! ### Strands near a vertex of the core -/

/-- The shadows of the level curves of a band realising `D`, at the levels `w c` and read in the
base chart of a fibre chart, are smooth in `(w, σ)` at `(0, σ₀)`. -/
theorem contDiffAt_chart_shadow_strand (hps : IsSectioned I J p sec)
    (hb : IsRealizationBand D o p b) (hψ : IsFibreChart o p e ψ) (i : Fin n) (c : ℝ) {σ₀ : ℝ}
    (hsrc : D i σ₀ ∈ e.source) :
    ContDiffAt ℝ ∞ (fun q : ℝ × ℝ => e (p (b i (q.2, q.1 * c)))) (0, σ₀) := by
  refine contDiffAt_chart_comp (hψ.isDiscChart hps).1
    (contMDiff_shadow_strand hps hb.1 i c).contMDiffAt ?_
  show p (b i (σ₀, 0 * c)) ∈ e.source
  rw [zero_mul, hb.2.1]
  exact hsrc

/-- At the level `0` the velocity of the shadow of a level curve is the velocity of the curve of
the diagram. -/
theorem fderiv_chart_shadow_strand (hps : IsSectioned I J p sec)
    (hb : IsRealizationBand D o p b) (hψ : IsFibreChart o p e ψ) (i : Fin n) (c : ℝ) {σ₀ : ℝ}
    (hsrc : D i σ₀ ∈ e.source) :
    fderiv ℝ (fun q : ℝ × ℝ => e (p (b i (q.2, q.1 * c)))) (0, σ₀) (0, 1) =
      deriv (fun σ => e (D i σ)) σ₀ := by
  rw [← deriv_eq_fderiv_apply_snd
    ((contDiffAt_chart_shadow_strand hps hb hψ i c hsrc).differentiableAt (by simp))]
  simp only [zero_mul, hb.2.1]

/-- The velocity of the shadow of a level curve, read in the base chart of a fibre chart, is
continuous in the level and the parameter at the level `0`. -/
theorem continuousAt_deriv_chart_shadow_strand (hps : IsSectioned I J p sec)
    (hb : IsRealizationBand D o p b) (hψ : IsFibreChart o p e ψ) (i : Fin n) (c : ℝ) {σ₀ : ℝ}
    (hsrc : D i σ₀ ∈ e.source) :
    ContinuousAt (fun q : ℝ × ℝ => deriv (fun σ => e (p (b i (σ, q.1 * c)))) q.2) (0, σ₀) := by
  have hf := contDiffAt_chart_shadow_strand hps hb hψ i c hsrc
  have h1 : ContinuousAt
      (fun q : ℝ × ℝ => fderiv ℝ (fun q : ℝ × ℝ => e (p (b i (q.2, q.1 * c)))) q (0, 1))
      (0, σ₀) := (hf.continuousAt_fderiv (by simp)).clm_apply continuousAt_const
  refine h1.congr ?_
  filter_upwards [(hf.of_le (by simp : (1 : WithTop ℕ∞) ≤ ∞)).eventually (by simp)] with q hq
  exact (deriv_eq_fderiv_apply_snd
    (f := fun q : ℝ × ℝ => e (p (b i (q.2, q.1 * c)))) (hq.differentiableAt (by simp))).symm

/-- The height of a level curve in a fibre chart is continuous in the level and the parameter at
the level `0`. -/
theorem continuousAt_chartHeight_strand (hb : IsTwistedBandFamily I b)
    (hψ : IsFibreChart o p e ψ) (i : Fin n) (c : ℝ) {σ₀ : ℝ} (hr : b i (σ₀, 0) ∈ range ψ) :
    ContinuousAt (fun q : ℝ × ℝ => chartHeight ψ (b i (q.2, q.1 * c))) (0, σ₀) := by
  have hcb : ContinuousAt (fun q : ℝ × ℝ => b i (q.2, q.1 * c)) (0, σ₀) :=
    ((hb.1 i).continuous.comp (by fun_prop : Continuous fun q : ℝ × ℝ => (q.2, q.1 * c))).continuousAt
  have hval : (fun q : ℝ × ℝ => b i (q.2, q.1 * c)) (0, σ₀) = b i (σ₀, 0) := by simp
  have hinv : ContinuousAt (fibreInv ψ) ((fun q : ℝ × ℝ => b i (q.2, q.1 * c)) (0, σ₀)) := by
    rw [hval]
    exact (hψ.contMDiffAt_fibreInv hr).continuousAt
  have h1 : ContinuousAt (fun q : ℝ × ℝ => fibreInv ψ (b i (q.2, q.1 * c)) 2) (0, σ₀) :=
    (PiLp.continuous_apply 2 _ (2 : Fin 3)).continuousAt.comp
      (ContinuousAt.comp (g := fibreInv ψ) (f := fun q : ℝ × ℝ => b i (q.2, q.1 * c)) hinv hcb)
  refine h1.congr ?_
  have hr' : (fun q : ℝ × ℝ => b i (q.2, q.1 * c)) (0, σ₀) ∈ range ψ := by rw [hval]; exact hr
  filter_upwards [hcb.preimage_mem_nhds (hψ.isOpen_range.mem_nhds hr')] with q hq
  exact (hψ.chartHeight_eq hq).symm

/-- **The crossing of two strands over a vertex.**  Let `σ₀`, `τ₀` be the two parameters of a
vertex of the `i`-th curve of `D`.  For each pair of strands of a thin band over this curve,
the strand through the first branch and the strand through the second branch have shadows
which meet at exactly one pair of parameters near `(σ₀, τ₀)`, depending continuously on the
thickness. -/
theorem exists_strand_track (hp : IsFibred o p) (hps : IsSectioned I J p sec)
    (hb : IsRealizationBand D o p b) (i : Fin n) (ℓ : Fin 2 → ℝ) {σ₀ τ₀ : ℝ}
    (hst : D i σ₀ = D i τ₀) (hne : ¬ SameParam i i σ₀ τ₀) (k k' : Fin 2) :
    ∃ X Y : ℝ → ℝ, X 0 = σ₀ ∧ Y 0 = τ₀ ∧ ContinuousAt X 0 ∧ ContinuousAt Y 0 ∧
      (∀ᶠ w in 𝓝 (0 : ℝ), p (b i (X w, w * ℓ k)) = p (b i (Y w, w * ℓ k'))) ∧
      ∀ᶠ z : ℝ × ℝ × ℝ in 𝓝 (0, σ₀, τ₀),
        p (b i (z.2.1, z.1 * ℓ k)) = p (b i (z.2.2, z.1 * ℓ k')) →
          z.2.1 = X z.1 ∧ z.2.2 = Y z.1 := by
  obtain ⟨e, ψ, hψ, hsrc⟩ := hp (b i (σ₀, 0)) (hb.1.2.2.2.2 i σ₀ 0 (by simp))
  rw [hb.2.1] at hsrc
  have hsrc' : D i τ₀ ∈ e.source := hst ▸ hsrc
  have hd := hψ.isDiscChart hps
  have h₁ := contDiffAt_chart_shadow_strand hps hb hψ i (ℓ k) hsrc
  have h₂ := contDiffAt_chart_shadow_strand hps hb hψ i (ℓ k') hsrc'
  have heq : (fun q : ℝ × ℝ => e (p (b i (q.2, q.1 * ℓ k)))) (0, σ₀) =
      (fun q : ℝ × ℝ => e (p (b i (q.2, q.1 * ℓ k')))) (0, τ₀) := by
    simp only [zero_mul, hb.2.1, hst]
  have hli : LinearIndependent ℝ
      ![fderiv ℝ (fun q : ℝ × ℝ => e (p (b i (q.2, q.1 * ℓ k)))) (0, σ₀) (0, 1),
        fderiv ℝ (fun q : ℝ × ℝ => e (p (b i (q.2, q.1 * ℓ k')))) (0, τ₀) (0, 1)] := by
    rw [fderiv_chart_shadow_strand hps hb hψ i (ℓ k) hsrc,
      fderiv_chart_shadow_strand hps hb hψ i (ℓ k') hsrc']
    exact D.linearIndependent_deriv_chart hd.1 hd.2.1 hst hne hsrc
  obtain ⟨X, Y, N, hN, hX, hY, hXsm, hYsm, hev, huniq⟩ := exists_crossing_track h₁ h₂ heq hli
  refine ⟨X, Y, hX, hY, hXsm.continuousAt, hYsm.continuousAt, ?_, ?_⟩
  · have hcont := (contMDiff_shadow_band hps hb.1 i).continuous
    have hc₁ : ContinuousAt (fun w : ℝ => p (b i (X w, w * ℓ k))) 0 :=
      ContinuousAt.comp (f := fun w : ℝ => (X w, w * ℓ k)) (g := fun x : ℝ × ℝ => p (b i x))
        hcont.continuousAt (hXsm.continuousAt.prodMk (continuousAt_id.mul continuousAt_const))
    have hc₂ : ContinuousAt (fun w : ℝ => p (b i (Y w, w * ℓ k'))) 0 :=
      ContinuousAt.comp (f := fun w : ℝ => (Y w, w * ℓ k')) (g := fun x : ℝ × ℝ => p (b i x))
        hcont.continuousAt (hYsm.continuousAt.prodMk (continuousAt_id.mul continuousAt_const))
    have hm₁ : p (b i (X 0, 0 * ℓ k)) ∈ e.source := by rw [hX, zero_mul, hb.2.1]; exact hsrc
    have hm₂ : p (b i (Y 0, 0 * ℓ k')) ∈ e.source := by rw [hY, zero_mul, hb.2.1]; exact hsrc'
    filter_upwards [hev, hc₁.preimage_mem_nhds (e.open_source.mem_nhds hm₁),
      hc₂.preimage_mem_nhds (e.open_source.mem_nhds hm₂)] with w hw h1 h2
    exact e.injOn h1 h2 hw
  · filter_upwards [hN] with z hz hzz
    exact huniq z hz (congrArg e hzz)

/-- **The sign of the crossing of two strands over a vertex.**  Let `σ₀`, `τ₀` be the two
parameters of a vertex of the `i`-th curve of `D`, in the domain of the base chart `e` of a
fibre chart.  For parameters near `(σ₀, τ₀)` and small thickness, the shadows of a strand
through the first branch and a strand through the second branch lie in the domain of `e`, have
linearly independent velocities, and the determinant of these velocities times the difference
of the heights of the two strands has the sign of the same quantity for the two branches of the
core. -/
theorem eventually_strand_sign (hps : IsSectioned I J p sec) (hb : IsRealizationBand D o p b)
    (hψ : IsFibreChart o p e ψ) (i : Fin n) (ℓ : Fin 2 → ℝ) {σ₀ τ₀ : ℝ}
    (hst : D i σ₀ = D i τ₀) (hne : ¬ SameParam i i σ₀ τ₀) (hsrc : D i σ₀ ∈ e.source)
    (k k' : Fin 2) :
    ∀ᶠ z : ℝ × ℝ × ℝ in 𝓝 (0, σ₀, τ₀),
      p (b i (z.2.1, z.1 * ℓ k)) ∈ e.source ∧
      planeDet (deriv (fun σ => e (p (b i (σ, z.1 * ℓ k)))) z.2.1)
        (deriv (fun τ => e (p (b i (τ, z.1 * ℓ k')))) z.2.2) ≠ 0 ∧
      (0 < planeDet (deriv (fun σ => e (p (b i (σ, z.1 * ℓ k)))) z.2.1)
            (deriv (fun τ => e (p (b i (τ, z.1 * ℓ k')))) z.2.2) *
          (chartHeight ψ (b i (z.2.1, z.1 * ℓ k)) - chartHeight ψ (b i (z.2.2, z.1 * ℓ k'))) ↔
        0 < planeDet (deriv (fun σ => e (D i σ)) σ₀) (deriv (fun τ => e (D i τ)) τ₀) *
          (chartHeight ψ (b i (σ₀, 0)) - chartHeight ψ (b i (τ₀, 0)))) := by
  have hsrc' : D i τ₀ ∈ e.source := hst ▸ hsrc
  have hd := hψ.isDiscChart hps
  have hi : b i (σ₀, 0) ∈ range ψ :=
    hψ.mem_range _ (hb.1.2.2.2.2 i σ₀ 0 (by simp)) (by rw [hb.2.1]; exact hsrc)
  have hj : b i (τ₀, 0) ∈ range ψ :=
    hψ.mem_range _ (hb.1.2.2.2.2 i τ₀ 0 (by simp)) (by rw [hb.2.1]; exact hsrc')
  -- continuity of the four ingredients
  have hG : ContinuousAt (fun z : ℝ × ℝ × ℝ =>
      deriv (fun σ => e (p (b i (σ, z.1 * ℓ k)))) z.2.1) (0, σ₀, τ₀) :=
    ContinuousAt.comp (f := fun z : ℝ × ℝ × ℝ => (z.1, z.2.1))
      (g := fun q : ℝ × ℝ => deriv (fun σ => e (p (b i (σ, q.1 * ℓ k)))) q.2)
      (continuousAt_deriv_chart_shadow_strand hps hb hψ i (ℓ k) hsrc)
      (by fun_prop : Continuous fun z : ℝ × ℝ × ℝ => (z.1, z.2.1)).continuousAt
  have hG' : ContinuousAt (fun z : ℝ × ℝ × ℝ =>
      deriv (fun τ => e (p (b i (τ, z.1 * ℓ k')))) z.2.2) (0, σ₀, τ₀) :=
    ContinuousAt.comp (f := fun z : ℝ × ℝ × ℝ => (z.1, z.2.2))
      (g := fun q : ℝ × ℝ => deriv (fun σ => e (p (b i (σ, q.1 * ℓ k')))) q.2)
      (continuousAt_deriv_chart_shadow_strand hps hb hψ i (ℓ k') hsrc')
      (by fun_prop : Continuous fun z : ℝ × ℝ × ℝ => (z.1, z.2.2)).continuousAt
  have hH : ContinuousAt (fun z : ℝ × ℝ × ℝ => chartHeight ψ (b i (z.2.1, z.1 * ℓ k)))
      (0, σ₀, τ₀) :=
    ContinuousAt.comp (f := fun z : ℝ × ℝ × ℝ => (z.1, z.2.1))
      (g := fun q : ℝ × ℝ => chartHeight ψ (b i (q.2, q.1 * ℓ k)))
      (continuousAt_chartHeight_strand hb.1 hψ i (ℓ k) hi)
      (by fun_prop : Continuous fun z : ℝ × ℝ × ℝ => (z.1, z.2.1)).continuousAt
  have hH' : ContinuousAt (fun z : ℝ × ℝ × ℝ => chartHeight ψ (b i (z.2.2, z.1 * ℓ k')))
      (0, σ₀, τ₀) :=
    ContinuousAt.comp (f := fun z : ℝ × ℝ × ℝ => (z.1, z.2.2))
      (g := fun q : ℝ × ℝ => chartHeight ψ (b i (q.2, q.1 * ℓ k')))
      (continuousAt_chartHeight_strand hb.1 hψ i (ℓ k') hj)
      (by fun_prop : Continuous fun z : ℝ × ℝ × ℝ => (z.1, z.2.2)).continuousAt
  have hdet := Reidemeister.continuousAt_planeDet_comp hG hG'
  have hR := hdet.mul (hH.sub hH')
  -- the values at the vertex
  have hdet0 : planeDet (deriv (fun σ => e (D i σ)) σ₀) (deriv (fun τ => e (D i τ)) τ₀) ≠ 0 :=
    planeDet_ne_zero_of_linearIndependent
      (D.linearIndependent_deriv_chart hd.1 hd.2.1 hst hne hsrc)
  have hcne : b i (σ₀, 0) ≠ b i (τ₀, 0) := fun heq =>
    hne ((isCoreSystem_of_isTwistedBandFamily hb.1).sameParam_of_eq
      (c := fun i s => b i (s, 0)) heq)
  have hpp : p (b i (σ₀, 0)) = p (b i (τ₀, 0)) := by rw [hb.2.1, hb.2.1, hst]
  have hh0 : chartHeight ψ (b i (σ₀, 0)) - chartHeight ψ (b i (τ₀, 0)) ≠ 0 :=
    sub_ne_zero.2 (hψ.chartHeight_ne hi hj hpp hcne)
  have hval : (fun z : ℝ × ℝ × ℝ => planeDet (deriv (fun σ => e (p (b i (σ, z.1 * ℓ k)))) z.2.1)
        (deriv (fun τ => e (p (b i (τ, z.1 * ℓ k')))) z.2.2)) (0, σ₀, τ₀) =
      planeDet (deriv (fun σ => e (D i σ)) σ₀) (deriv (fun τ => e (D i τ)) τ₀) := by
    simp only [zero_mul, hb.2.1]
  have hvalR : (fun z : ℝ × ℝ × ℝ => planeDet (deriv (fun σ => e (p (b i (σ, z.1 * ℓ k)))) z.2.1)
        (deriv (fun τ => e (p (b i (τ, z.1 * ℓ k')))) z.2.2) *
        (chartHeight ψ (b i (z.2.1, z.1 * ℓ k)) - chartHeight ψ (b i (z.2.2, z.1 * ℓ k'))))
        (0, σ₀, τ₀) =
      planeDet (deriv (fun σ => e (D i σ)) σ₀) (deriv (fun τ => e (D i τ)) τ₀) *
        (chartHeight ψ (b i (σ₀, 0)) - chartHeight ψ (b i (τ₀, 0))) := by
    simp only [zero_mul, hb.2.1]
  have hdetne := hdet.eventually_ne (hval ▸ hdet0)
  have hcs : ContinuousAt (fun z : ℝ × ℝ × ℝ => p (b i (z.2.1, z.1 * ℓ k))) (0, σ₀, τ₀) :=
    ((contMDiff_shadow_band hps hb.1 i).continuous.comp
      (by fun_prop : Continuous fun z : ℝ × ℝ × ℝ => (z.2.1, z.1 * ℓ k))).continuousAt
  have hm : p (b i (((0 : ℝ), σ₀, τ₀).2.1, ((0 : ℝ), σ₀, τ₀).1 * ℓ k)) ∈ e.source := by
    simp only [zero_mul, hb.2.1]
    exact hsrc
  have hsource := hcs.preimage_mem_nhds (e.open_source.mem_nhds hm)
  rcases lt_or_gt_of_ne (mul_ne_zero hdet0 hh0) with hneg | hpos
  · have hev := hR.eventually (eventually_lt_nhds (hvalR ▸ hneg))
    filter_upwards [hev, hsource, hdetne] with z hz hs hdz
    exact ⟨hs, hdz, fun h => absurd h (not_lt.2 hz.le), fun h => absurd h (not_lt.2 hneg.le)⟩
  · have hev := hR.eventually (eventually_gt_nhds (hvalR ▸ hpos))
    filter_upwards [hev, hsource, hdetne] with z hz hs hdz
    exact ⟨hs, hdz, fun _ => hpos, fun _ => hz⟩

end Diagram.MarkedDiagram
