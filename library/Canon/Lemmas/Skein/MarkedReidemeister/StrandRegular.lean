/-
The strands of a thin band have regular shadows.
-/
import Canon.Lemmas.Skein.MarkedReidemeister.StrandLocal
import Canon.Lemmas.Diagram.PlaneExamples
import Canon.Lemmas.Diagram.MarkedShadow.Existence

/-!
# The shadows of the strands of a thin band are regular

Let `b` be a family of bands realising the marked diagram `D`, and let `ℓ 0`, `ℓ 1` be two
non-zero multipliers with different absolute values.  For every small `w ≠ 0` the two strands of
the `i`-th band at the levels `w ℓ k` have regular shadows: immersed curves which meet only in
transversal double points, without triple points
(`Diagram.MarkedDiagram.eventually_isRegularOver_strand`).  So they have a marked shadow.

The proof collects the local statements of `StrandLocal` over the compact square of the
parameters of the core: two strands meet only near the vertices of the curve of `D`, and there
transversally.
-/

open Set Filter Topology Function
open scoped Manifold ContDiff

noncomputable section

namespace Diagram.MarkedDiagram

open Skein Skein.Fibred

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace H M]
  [IsManifold I ∞ M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} {F : Type*} [TopologicalSpace F] [ChartedSpace H' F]
  {n : ℕ} {D : MarkedDiagram J F n} {o : Manifold.Orientation I M}
  {p : M → F} {sec : F → M} {b : Fin n → ℝ × ℝ → M}
  {e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2))} {ψ : EuclideanSpace ℝ (Fin 3) → M}

/-- The shadow of a level curve of a band realising a diagram, read in the base chart of a
fibre chart, has nonzero velocity. -/
theorem deriv_chart_shadow_level_ne_zero (hps : IsSectioned I J p sec)
    (hb : IsRealizationBand D o p b) (hψ : IsFibreChart o p e ψ) (i : Fin n) {σ u : ℝ}
    (hu : |u| ≤ 1) (hsrc : p (b i (σ, u)) ∈ e.source) :
    deriv (fun σ' => e (p (b i (σ', u)))) σ ≠ 0 := by
  have hd := hψ.isDiscChart hps
  have hsm := contMDiff_shadow_band hps hb.1 i
  have hf : ContDiffAt ℝ ∞ (fun y : ℝ × ℝ => e (p (b i y))) (σ, u) :=
    contDiffAt_chart_comp hd.1 hsm.contMDiffAt hsrc
  have hinj := injective_fderiv_chart_comp hd.1 hd.2.1 (hsm.mdifferentiableAt (by simp)) hsrc
    (hb.2.2.1 i σ u (abs_le.1 hu))
  have hline : HasDerivAt (fun σ' : ℝ => ((σ', u) : ℝ × ℝ)) ((1 : ℝ), (0 : ℝ)) σ :=
    (hasDerivAt_id σ).prodMk (hasDerivAt_const σ u)
  have hcomp : HasDerivAt (fun σ' => e (p (b i (σ', u))))
      (fderiv ℝ (fun y : ℝ × ℝ => e (p (b i y))) (σ, u) (1, 0)) σ :=
    HasFDerivAt.comp_hasDerivAt (l := fun y : ℝ × ℝ => e (p (b i y)))
      (f := fun σ' : ℝ => ((σ', u) : ℝ × ℝ)) σ
      (hf.differentiableAt (by simp)).hasFDerivAt hline
  rw [hcomp.deriv]
  intro h0
  have h1 := hinj (h0.trans (map_zero _).symm)
  simp at h1

/-- Near parameters which are the same point of the circle of the core, the shadows of two
strands of a thin band meet only if they are the same strand at the same point. -/
theorem eventually_same_of_sameParam (hp : IsFibred o p) (hps : IsSectioned I J p sec)
    (hb : IsRealizationBand D o p b) (i : Fin n) {ℓ : Fin 2 → ℝ} (h0 : ∀ k, ℓ k ≠ 0)
    (hne : |ℓ 0| ≠ |ℓ 1|) {σ₀ τ₀ : ℝ} (h : SameParam i i σ₀ τ₀) :
    ∀ᶠ z : ℝ × ℝ × ℝ in 𝓝 (0, σ₀, τ₀), ∀ k k', z.1 ≠ 0 →
      p (b i (z.2.1, z.1 * ℓ k)) = p (b i (z.2.2, z.1 * ℓ k')) →
        k = k' ∧ ∃ m : ℤ, z.2.2 = z.2.1 + turns b i * m * (2 * Real.pi) := by
  obtain ⟨-, j, hj⟩ := h
  have hτ : τ₀ = σ₀ + ((-j : ℤ) : ℝ) * (2 * Real.pi) := by push_cast; linarith
  rw [hτ]
  exact eventually_same_of_shadow_strand_eq hp hps hb i h0 hne σ₀ (-j)

/-- **Two strands of a thin band near a pair of parameters.**  Near every pair of parameters and
for small thickness, the shadows of two strands of a thin band meet only at the same point of
the same strand, or with linearly independent velocities in every fibre chart. -/
theorem eventually_strand_crossing [T2Space F] (hp : IsFibred o p) (hps : IsSectioned I J p sec)
    (hb : IsRealizationBand D o p b) (i : Fin n) {ℓ : Fin 2 → ℝ} (h0 : ∀ k, ℓ k ≠ 0)
    (hne : |ℓ 0| ≠ |ℓ 1|) (σ₀ τ₀ : ℝ) :
    ∀ᶠ z : ℝ × ℝ × ℝ in 𝓝 (0, σ₀, τ₀), ∀ k k', z.1 ≠ 0 →
      p (b i (z.2.1, z.1 * ℓ k)) = p (b i (z.2.2, z.1 * ℓ k')) →
        (k = k' ∧ ∃ m : ℤ, z.2.2 = z.2.1 + turns b i * m * (2 * Real.pi)) ∨
        ∀ e ψ, IsFibreChart o p e ψ → p (b i (z.2.1, z.1 * ℓ k)) ∈ e.source →
          LinearIndependent ℝ ![deriv (fun σ => e (p (b i (σ, z.1 * ℓ k)))) z.2.1,
            deriv (fun τ => e (p (b i (τ, z.1 * ℓ k')))) z.2.2] := by
  by_cases hst : D i σ₀ = D i τ₀
  swap
  · have hne' : p (b i (σ₀, 0)) ≠ p (b i (τ₀, 0)) := by rw [hb.2.1, hb.2.1]; exact hst
    filter_upwards [eventually_shadow_strand_ne hps hb.1 i ℓ hne'] with z hz k k' _ heq
    exact absurd heq (hz k k')
  by_cases hsame : SameParam i i σ₀ τ₀
  · filter_upwards [eventually_same_of_sameParam hp hps hb i h0 hne hsame] with z hz k k' hw heq
    exact Or.inl (hz k k' hw heq)
  · obtain ⟨e, ψ, hψ, hsrc⟩ := hp (b i (σ₀, 0)) (hb.1.2.2.2.2 i σ₀ 0 (by simp))
    rw [hb.2.1] at hsrc
    have hd := hψ.isDiscChart hps
    have hs : ∀ᶠ z : ℝ × ℝ × ℝ in 𝓝 (0, σ₀, τ₀), ∀ k k',
        p (b i (z.2.1, z.1 * ℓ k)) ∈ e.source ∧
        planeDet (deriv (fun σ => e (p (b i (σ, z.1 * ℓ k)))) z.2.1)
          (deriv (fun τ => e (p (b i (τ, z.1 * ℓ k')))) z.2.2) ≠ 0 := by
      rw [eventually_all]
      intro k
      rw [eventually_all]
      intro k'
      filter_upwards [eventually_strand_sign hps hb hψ i ℓ hst hsame hsrc k k'] with z hz
      exact ⟨hz.1, hz.2.1⟩
    filter_upwards [hs] with z hz k k' _ heq
    refine Or.inr fun e' ψ' hψ' hsrc' => ?_
    obtain ⟨hs₀, hdet⟩ := hz k k'
    have hd' := hψ'.isDiscChart hps
    have hγ : ∀ (c x : ℝ), MDifferentiableAt 𝓘(ℝ, ℝ) J (fun σ => p (b i (σ, c))) x := fun c x =>
      ((contMDiff_shadow_band hps hb.1 i).comp
        (contDiff_id.prodMk contDiff_const).contMDiff).mdifferentiableAt (by simp)
    exact linearIndependent_deriv_chart_of_chart hd.1 hd'.1 hd'.2.1 (hγ _ _) (hγ _ _) heq hs₀
      hsrc' (linearIndependent_of_planeDet_ne_zero hdet)

/-- **Three strands of a thin band near a triple of parameters.**  Near every triple of
parameters and for small thickness, three points of the strands of a thin band with the same
shadow are not three different points. -/
theorem eventually_strand_triple [T2Space F] (hp : IsFibred o p) (hps : IsSectioned I J p sec)
    (hb : IsRealizationBand D o p b) (i : Fin n) {ℓ : Fin 2 → ℝ} (h0 : ∀ k, ℓ k ≠ 0)
    (hne : |ℓ 0| ≠ |ℓ 1|) (σ₀ τ₀ ρ₀ : ℝ) :
    ∀ᶠ z : ℝ × ℝ × ℝ × ℝ in 𝓝 (0, σ₀, τ₀, ρ₀), ∀ k k' k'', z.1 ≠ 0 →
      p (b i (z.2.1, z.1 * ℓ k)) = p (b i (z.2.2.1, z.1 * ℓ k')) →
      p (b i (z.2.2.1, z.1 * ℓ k')) = p (b i (z.2.2.2, z.1 * ℓ k'')) →
        (k = k' ∧ ∃ m : ℤ, z.2.2.1 = z.2.1 + turns b i * m * (2 * Real.pi)) ∨
        (k' = k'' ∧ ∃ m : ℤ, z.2.2.2 = z.2.2.1 + turns b i * m * (2 * Real.pi)) ∨
        (k = k'' ∧ ∃ m : ℤ, z.2.2.2 = z.2.1 + turns b i * m * (2 * Real.pi)) := by
  have h12 : Tendsto (fun z : ℝ × ℝ × ℝ × ℝ => ((z.1, z.2.1, z.2.2.1) : ℝ × ℝ × ℝ))
      (𝓝 (0, σ₀, τ₀, ρ₀)) (𝓝 (0, σ₀, τ₀)) :=
    (by fun_prop : Continuous fun z : ℝ × ℝ × ℝ × ℝ => ((z.1, z.2.1, z.2.2.1) : ℝ × ℝ × ℝ)).tendsto _
  have h23 : Tendsto (fun z : ℝ × ℝ × ℝ × ℝ => ((z.1, z.2.2.1, z.2.2.2) : ℝ × ℝ × ℝ))
      (𝓝 (0, σ₀, τ₀, ρ₀)) (𝓝 (0, τ₀, ρ₀)) :=
    (by fun_prop : Continuous fun z : ℝ × ℝ × ℝ × ℝ => ((z.1, z.2.2.1, z.2.2.2) : ℝ × ℝ × ℝ)).tendsto _
  have h13 : Tendsto (fun z : ℝ × ℝ × ℝ × ℝ => ((z.1, z.2.1, z.2.2.2) : ℝ × ℝ × ℝ))
      (𝓝 (0, σ₀, τ₀, ρ₀)) (𝓝 (0, σ₀, ρ₀)) :=
    (by fun_prop : Continuous fun z : ℝ × ℝ × ℝ × ℝ => ((z.1, z.2.1, z.2.2.2) : ℝ × ℝ × ℝ)).tendsto _
  by_cases hst : D i σ₀ = D i τ₀
  swap
  · have hne' : p (b i (σ₀, 0)) ≠ p (b i (τ₀, 0)) := by rw [hb.2.1, hb.2.1]; exact hst
    filter_upwards [h12.eventually (eventually_shadow_strand_ne hps hb.1 i ℓ hne')]
      with z hz k k' k'' _ heq _
    exact absurd heq (hz k k')
  by_cases hst' : D i τ₀ = D i ρ₀
  swap
  · have hne' : p (b i (τ₀, 0)) ≠ p (b i (ρ₀, 0)) := by rw [hb.2.1, hb.2.1]; exact hst'
    filter_upwards [h23.eventually (eventually_shadow_strand_ne hps hb.1 i ℓ hne')]
      with z hz k k' k'' _ _ heq
    exact absurd heq (hz k' k'')
  rcases D.no_triple hst hst' with h | h | h
  · filter_upwards [h12.eventually (eventually_same_of_sameParam hp hps hb i h0 hne h)]
      with z hz k k' k'' hw heq _
    exact Or.inl (hz k k' hw heq)
  · filter_upwards [h23.eventually (eventually_same_of_sameParam hp hps hb i h0 hne h)]
      with z hz k k' k'' hw _ heq
    exact Or.inr (Or.inl (hz k' k'' hw heq))
  · filter_upwards [h13.eventually (eventually_same_of_sameParam hp hps hb i h0 hne h)]
      with z hz k k' k'' hw heq heq'
    exact Or.inr (Or.inr (hz k k'' hw (heq.trans heq')))

/-! ### All parameters at once -/

/-- A function on the line has the same derivative at two points which differ by a period. -/
theorem deriv_add_of_periodic {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {g : ℝ → V}
    {P : ℝ} (hg : ∀ x, g (x + P) = g x) (x : ℝ) : deriv g (x + P) = deriv g x := by
  have h1 : (fun y => g (y + P)) = g := funext hg
  calc deriv g (x + P) = deriv (fun y => g (y + P)) x := (deriv_comp_add_const g P x).symm
    _ = deriv g x := by rw [h1]

omit [TopologicalSpace M] [T2Space M] in
/-- Every parameter of a level curve of the `i`-th band differs from a parameter in the interval
`[0, 2π k]`, `k` the number of turns of the level curves, by a multiple of `2π k`. -/
theorem exists_mem_Icc_turns (b : Fin n → ℝ × ℝ → M) (i : Fin n) (σ : ℝ) :
    ∃ σ₀ ∈ Icc (0 : ℝ) (turns b i * (2 * Real.pi)), ∃ m : ℤ,
      σ = σ₀ + turns b i * m * (2 * Real.pi) := by
  have hT : (0 : ℝ) < turns b i := by exact_mod_cast turns_pos b i
  have hP : (0 : ℝ) < turns b i * (2 * Real.pi) := by positivity
  have h1 := toIcoMod_mem_Ico hP 0 σ
  rw [zero_add] at h1
  refine ⟨toIcoMod hP 0 σ, ⟨h1.1, h1.2.le⟩, toIcoDiv hP 0 σ, ?_⟩
  have h2 := toIcoMod_add_toIcoDiv_zsmul hP 0 σ
  rw [zsmul_eq_mul] at h2
  linarith

/-- **Two strands of a thin band.**  For small thickness `w ≠ 0`, the shadows of two strands of
a thin band meet only at the same point of the same strand, or with linearly independent
velocities in every fibre chart. -/
theorem eventually_forall_strand_crossing [T2Space F] (hp : IsFibred o p)
    (hps : IsSectioned I J p sec) (hb : IsRealizationBand D o p b) (i : Fin n)
    {ℓ : Fin 2 → ℝ} (h0 : ∀ k, ℓ k ≠ 0) (hne : |ℓ 0| ≠ |ℓ 1|) :
    ∀ᶠ w in 𝓝 (0 : ℝ), w ≠ 0 → ∀ (σ τ : ℝ) (k k' : Fin 2),
      p (b i (σ, w * ℓ k)) = p (b i (τ, w * ℓ k')) →
        (k = k' ∧ ∃ m : ℤ, τ = σ + turns b i * m * (2 * Real.pi)) ∨
        ∀ e ψ, IsFibreChart o p e ψ → p (b i (σ, w * ℓ k)) ∈ e.source →
          LinearIndependent ℝ ![deriv (fun σ' => e (p (b i (σ', w * ℓ k)))) σ,
            deriv (fun τ' => e (p (b i (τ', w * ℓ k')))) τ] := by
  have hK := (isCompact_Icc.prod isCompact_Icc : IsCompact
      (Icc (0 : ℝ) (turns b i * (2 * Real.pi)) ×ˢ Icc (0 : ℝ) (turns b i * (2 * Real.pi)))
    ).eventually_forall_of_forall_eventually (x₀ := (0 : ℝ))
    (P := fun w y => ∀ k k', w ≠ 0 → p (b i (y.1, w * ℓ k)) = p (b i (y.2, w * ℓ k')) →
      (k = k' ∧ ∃ m : ℤ, y.2 = y.1 + turns b i * m * (2 * Real.pi)) ∨
      ∀ e ψ, IsFibreChart o p e ψ → p (b i (y.1, w * ℓ k)) ∈ e.source →
        LinearIndependent ℝ ![deriv (fun σ' => e (p (b i (σ', w * ℓ k)))) y.1,
          deriv (fun τ' => e (p (b i (τ', w * ℓ k')))) y.2])
    (fun y _ => eventually_strand_crossing hp hps hb i h0 hne y.1 y.2)
  filter_upwards [hK] with w hwK hw σ τ k k' heq
  obtain ⟨σ₀, hσ₀, m, hσ⟩ := exists_mem_Icc_turns b i σ
  obtain ⟨τ₀, hτ₀, m', hτ⟩ := exists_mem_Icc_turns b i τ
  have hbσ : ∀ u, b i (σ, u) = b i (σ₀, u) := fun u => by
    rw [hσ]
    exact hb.1.apply_add_turns_mul i m σ₀ u
  have hbτ : ∀ u, b i (τ, u) = b i (τ₀, u) := fun u => by
    rw [hτ]
    exact hb.1.apply_add_turns_mul i m' τ₀ u
  rcases hwK (σ₀, τ₀) ⟨hσ₀, hτ₀⟩ k k' hw (by rw [← hbσ, ← hbτ]; exact heq) with
    ⟨hk, m'', hm''⟩ | hli
  · refine Or.inl ⟨hk, m'' + m' - m, ?_⟩
    have hm3 : τ₀ = σ₀ + turns b i * m'' * (2 * Real.pi) := hm''
    push_cast
    rw [hτ, hσ, hm3]
    ring
  · refine Or.inr fun e ψ hψ hsrc => ?_
    have h1 := hli e ψ hψ (by rw [← hbσ]; exact hsrc)
    have hd₁ : deriv (fun σ' => e (p (b i (σ', w * ℓ k)))) σ =
        deriv (fun σ' => e (p (b i (σ', w * ℓ k)))) σ₀ := by
      rw [hσ]
      exact deriv_add_of_periodic
        (fun x => by rw [hb.1.apply_add_turns_mul i m x (w * ℓ k)]) σ₀
    have hd₂ : deriv (fun τ' => e (p (b i (τ', w * ℓ k')))) τ =
        deriv (fun τ' => e (p (b i (τ', w * ℓ k')))) τ₀ := by
      rw [hτ]
      exact deriv_add_of_periodic
        (fun x => by rw [hb.1.apply_add_turns_mul i m' x (w * ℓ k')]) τ₀
    rw [hd₁, hd₂]
    exact h1

/-- **Three strands of a thin band.**  For small thickness `w ≠ 0`, three points of the strands
of a thin band with the same shadow are not three different points. -/
theorem eventually_forall_strand_triple [T2Space F] (hp : IsFibred o p)
    (hps : IsSectioned I J p sec) (hb : IsRealizationBand D o p b) (i : Fin n)
    {ℓ : Fin 2 → ℝ} (h0 : ∀ k, ℓ k ≠ 0) (hne : |ℓ 0| ≠ |ℓ 1|) :
    ∀ᶠ w in 𝓝 (0 : ℝ), w ≠ 0 → ∀ (σ τ ρ : ℝ) (k k' k'' : Fin 2),
      p (b i (σ, w * ℓ k)) = p (b i (τ, w * ℓ k')) →
      p (b i (τ, w * ℓ k')) = p (b i (ρ, w * ℓ k'')) →
        (k = k' ∧ ∃ m : ℤ, τ = σ + turns b i * m * (2 * Real.pi)) ∨
        (k' = k'' ∧ ∃ m : ℤ, ρ = τ + turns b i * m * (2 * Real.pi)) ∨
        (k = k'' ∧ ∃ m : ℤ, ρ = σ + turns b i * m * (2 * Real.pi)) := by
  have hK := (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc) : IsCompact
      (Icc (0 : ℝ) (turns b i * (2 * Real.pi)) ×ˢ (Icc (0 : ℝ) (turns b i * (2 * Real.pi)) ×ˢ
        Icc (0 : ℝ) (turns b i * (2 * Real.pi))))
    ).eventually_forall_of_forall_eventually (x₀ := (0 : ℝ))
    (P := fun w y => ∀ k k' k'', w ≠ 0 →
      p (b i (y.1, w * ℓ k)) = p (b i (y.2.1, w * ℓ k')) →
      p (b i (y.2.1, w * ℓ k')) = p (b i (y.2.2, w * ℓ k'')) →
        (k = k' ∧ ∃ m : ℤ, y.2.1 = y.1 + turns b i * m * (2 * Real.pi)) ∨
        (k' = k'' ∧ ∃ m : ℤ, y.2.2 = y.2.1 + turns b i * m * (2 * Real.pi)) ∨
        (k = k'' ∧ ∃ m : ℤ, y.2.2 = y.1 + turns b i * m * (2 * Real.pi)))
    (fun y _ => eventually_strand_triple hp hps hb i h0 hne y.1 y.2.1 y.2.2)
  filter_upwards [hK] with w hwK hw σ τ ρ k k' k'' heq heq'
  obtain ⟨σ₀, hσ₀, m, hσ⟩ := exists_mem_Icc_turns b i σ
  obtain ⟨τ₀, hτ₀, m', hτ⟩ := exists_mem_Icc_turns b i τ
  obtain ⟨ρ₀, hρ₀, m'', hρ⟩ := exists_mem_Icc_turns b i ρ
  have hbσ : ∀ u, b i (σ, u) = b i (σ₀, u) := fun u => by
    rw [hσ]
    exact hb.1.apply_add_turns_mul i m σ₀ u
  have hbτ : ∀ u, b i (τ, u) = b i (τ₀, u) := fun u => by
    rw [hτ]
    exact hb.1.apply_add_turns_mul i m' τ₀ u
  have hbρ : ∀ u, b i (ρ, u) = b i (ρ₀, u) := fun u => by
    rw [hρ]
    exact hb.1.apply_add_turns_mul i m'' ρ₀ u
  rcases hwK (σ₀, τ₀, ρ₀) ⟨hσ₀, hτ₀, hρ₀⟩ k k' k'' hw (by rw [← hbσ, ← hbτ]; exact heq)
    (by rw [← hbτ, ← hbρ]; exact heq') with ⟨hk, j, hj⟩ | ⟨hk, j, hj⟩ | ⟨hk, j, hj⟩
  · refine Or.inl ⟨hk, j + m' - m, ?_⟩
    have hj' : τ₀ = σ₀ + turns b i * j * (2 * Real.pi) := hj
    push_cast
    rw [hτ, hσ, hj']
    ring
  · refine Or.inr (Or.inl ⟨hk, j + m'' - m', ?_⟩)
    have hj' : ρ₀ = τ₀ + turns b i * j * (2 * Real.pi) := hj
    push_cast
    rw [hρ, hτ, hj']
    ring
  · refine Or.inr (Or.inr ⟨hk, j + m'' - m, ?_⟩)
    have hj' : ρ₀ = σ₀ + turns b i * j * (2 * Real.pi) := hj
    push_cast
    rw [hρ, hσ, hj']
    ring

/-! ### Regularity -/

/-- The levels `w ℓ k` lie in the strip for small `w`. -/
theorem eventually_abs_mul_le_one (ℓ : Fin 2 → ℝ) :
    ∀ᶠ w in 𝓝 (0 : ℝ), ∀ k, |w * ℓ k| ≤ 1 := by
  rw [eventually_all]
  intro k
  have h1 : Tendsto (fun w : ℝ => |w * ℓ k|) (𝓝 0) (𝓝 0) := by
    have h2 : Continuous fun w : ℝ => |w * ℓ k| := by fun_prop
    have h3 := h2.tendsto 0
    simpa using h3
  exact h1.eventually (eventually_le_nhds (by norm_num : (0 : ℝ) < 1))

/-- **The strands of a thin band have regular shadows.**  For every small thickness `w ≠ 0` the
shadows of the two strands of the `i`-th band at the levels `w ℓ k` are regular. -/
theorem eventually_isRegularOver_strand [T2Space F] (hp : IsFibred o p)
    (hps : IsSectioned I J p sec) (hb : IsRealizationBand D o p b) (i : Fin n)
    {ℓ : Fin 2 → ℝ} (h0 : ∀ k, ℓ k ≠ 0) (hne : |ℓ 0| ≠ |ℓ 1|) :
    ∀ᶠ w in 𝓝 (0 : ℝ), w ≠ 0 →
      IsRegularOver o p (fun k s => b i (turns b i * (2 * Real.pi * s), w * ℓ k)) univ := by
  have hT : (0 : ℝ) < turns b i := by exact_mod_cast turns_pos b i
  have hP : (0 : ℝ) < turns b i * (2 * Real.pi) := by positivity
  filter_upwards [eventually_forall_strand_crossing hp hps hb i h0 hne,
    eventually_forall_strand_triple hp hps hb i h0 hne, eventually_abs_mul_le_one ℓ]
    with w hpair htriple hlev hw
  have hfun : ∀ (e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2))) (k : Fin 2) (s : ℝ),
      deriv (fun s => e (p (b i (turns b i * (2 * Real.pi * s), w * ℓ k)))) s =
        (turns b i * (2 * Real.pi) : ℝ) •
          deriv (fun σ => e (p (b i (σ, w * ℓ k)))) (turns b i * (2 * Real.pi * s)) :=
    fun e k s => by
      have h1 := deriv_comp_mul_left (turns b i * (2 * Real.pi) : ℝ)
        (fun σ => e (p (b i (σ, w * ℓ k)))) s
      have h2 : ∀ x : ℝ, (turns b i : ℝ) * (2 * Real.pi) * x = turns b i * (2 * Real.pi * x) :=
        fun x => mul_assoc _ _ _
      simp only [h2] at h1
      exact h1
  have hint : ∀ {s s' : ℝ} {m : ℤ},
      turns b i * (2 * Real.pi * s') = turns b i * (2 * Real.pi * s) +
        turns b i * m * (2 * Real.pi) → s' = s + m := by
    intro s s' m h
    have h1 : turns b i * (2 * Real.pi) * (s' - s - m) = 0 := by linarith
    have h2 := (mul_eq_zero.1 h1).resolve_left hP.ne'
    linarith
  refine ⟨fun e ψ hψ k s _ hs => ?_, fun e ψ hψ k k' s s' _ hs heq hnot => ?_,
    fun k k' k'' s s' s'' _ h1 h2 => ?_⟩
  · rw [hfun e k]
    exact smul_ne_zero hP.ne' (deriv_chart_shadow_level_ne_zero hps hb hψ i (hlev k) hs)
  · rcases hpair hw _ _ k k' heq with ⟨hk, m, hm⟩ | hli
    · exact absurd ⟨hk, m, hint hm⟩ hnot
    · have h3 := (hli e ψ hψ hs).units_smul fun _ => Units.mk0 _ hP.ne'
      rw [hfun e k, hfun e k']
      convert h3 using 1
      ext j : 1
      fin_cases j <;> rfl
  · rcases htriple hw _ _ _ k k' k'' h1 h2 with ⟨hk, m, hm⟩ | ⟨hk, m, hm⟩ | ⟨hk, m, hm⟩
    · exact Or.inl ⟨hk, m, hint hm⟩
    · exact Or.inr (Or.inl ⟨hk, m, hint hm⟩)
    · exact Or.inr (Or.inr ⟨hk, m, hint hm⟩)

/-- **The strands of a thin band have a marked shadow.**  For every small thickness `w ≠ 0` the
two strands of the `i`-th band at the levels `w ℓ k` form a core system and have a marked
shadow. -/
theorem eventually_exists_isMarkedShadow_strand [T2Space F] (hE' : Module.finrank ℝ E' = 2)
    (hp : IsFibred o p) (hps : IsSectioned I J p sec) (hb : IsRealizationBand D o p b)
    (i : Fin n) {ℓ : Fin 2 → ℝ} (h0 : ∀ k, ℓ k ≠ 0) (hne : |ℓ 0| ≠ |ℓ 1|) :
    ∀ᶠ w in 𝓝 (0 : ℝ), w ≠ 0 →
      IsCoreSystem I (fun k s => b i (turns b i * (2 * Real.pi * s), w * ℓ k)) ∧
      ∃ D' : MarkedDiagram J F 2, D'.IsMarkedShadow o p fun k s => b i (turns b i * s, w * ℓ k) := by
  filter_upwards [eventually_isRegularOver_strand hp hps hb i h0 hne,
    eventually_abs_mul_le_one ℓ] with w hreg hlev hw
  have hcore : IsCoreSystem I (fun k s => b i (turns b i * (2 * Real.pi * s), w * ℓ k)) :=
    hb.1.isCoreSystem_levelStrand i (ℓ := fun k => w * ℓ k)
      (fun k => mul_ne_zero hw (h0 k)) hlev (by
        rw [abs_mul, abs_mul]
        intro h
        exact hne (mul_left_cancel₀ (abs_ne_zero.2 hw) h))
  have := D.isManifold
  exact ⟨hcore, IsRegularOver.exists_isMarkedShadow
    (c := fun k s => b i (turns b i * s, w * ℓ k)) hE' hp hps hcore (hreg hw)⟩

end Diagram.MarkedDiagram
