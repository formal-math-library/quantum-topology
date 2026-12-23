/-
The core curves of a skein triple are the three states of a crossing.
-/
import Canon.Lemmas.Skein.Homotopy.TraceStates
import Canon.Lemmas.Skein.Cores
import Canon.Lemmas.Skein.Fibred.StrandPoint
import Canon.Lemmas.Skein.SameSideManifold
import Canon.Lemmas.Skein.SmoothingTransfer
import Canon.Skein.Algebra

/-!
# The core curves of a skein triple

The three framed links of a skein triple differ only inside a coordinate ball, where the first is
the standard crossing and the other two are its two smoothings.  The first link is swept out by
bands which contain the two bands of the standard crossing as lengthwise pieces, so its core
curves are in standard position at the crossing (`Skein.Homotopy.IsCrossingCores`); the other two
links have core curves which agree with these outside the ball and are the branches of the
`0`-smoothing, respectively of the `∞`-smoothing, inside
(`Skein.IsSkeinTriple.exists_isCrossingCores`).  So the core curves of a skein triple are the
three states of a crossing of closed curves, to which the trace identity
`Skein.Homotopy.IsCrossingCores.prod_add_prod_add_prod_eq_zero` applies.
-/

open scoped Manifold ContDiff

open Set

noncomputable section

namespace Skein

open KauffmanSphere

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- The points of the core loops of a family of bands are the points of the centre lines of the
bands. -/
theorem IsBandFamily.mem_iUnion_range_coreLoop {n : ℕ} {b : Fin n → ℝ × ℝ → M}
    (hb : IsBandFamily I b) {x : M} :
    x ∈ ⋃ i, range (hb.coreLoop i) ↔ ∃ i s, b i (s, 0) = x := by
  rw [mem_iUnion]
  constructor
  · rintro ⟨i, z, rfl⟩
    obtain ⟨s, rfl⟩ := Circle.exists_exp_two_pi_mul z
    exact ⟨i, s, (hb.coreLoop_exp i s).symm⟩
  · rintro ⟨i, s, rfl⟩
    exact ⟨i, _, hb.coreLoop_exp i s⟩

variable [IsManifold I ∞ M]

/-- **The core curves of a skein triple.**  The first link of a skein triple has core curves
`d j` in standard position at a crossing, seen through the coordinate ball of the triple; the
other two links have core curves which agree with the curves `d j` outside the image of the
standard ball and consist, inside, of the two branches of the standard `0`-smoothing,
respectively of the standard `∞`-smoothing. -/
theorem IsSkeinTriple.exists_isCrossingCores [T2Space M] {o : Manifold.Orientation I M}
    {Lp L0 Li : FramedLink I M} (h : IsSkeinTriple o Lp L0 Li) :
    ∃ (n : ℕ) (κ : Fin n → C(ℝ, M)) (φ : C(E3, M)) (i₁ i₂ : Fin n) (t₁ c₁ t₂ c₂ : ℝ)
      (d : Fin n → C(Circle, M)) (n₀ : ℕ) (a : Fin n₀ → C(Circle, M)) (n₁ : ℕ)
      (b : Fin n₁ → C(Circle, M)),
      Homotopy.IsCrossingCores κ φ i₁ i₂ t₁ c₁ t₂ c₂ ∧
      (∀ j s, d j (Circle.exp (2 * Real.pi * s)) = κ j s) ∧
      Lp.HasCores d ∧ L0.HasCores a ∧ Li.HasCores b ∧
      ⋃ i, range (a i) = ((⋃ j, range (κ j)) \ φ '' standardBall) ∪
        φ '' (smoothingArcs 1 ∩ standardBall) ∧
      ⋃ i, range (b i) = ((⋃ j, range (κ j)) \ φ '' standardBall) ∪
        φ '' (smoothingArcs (-1) ∩ standardBall) := by
  obtain ⟨φ, hφ, ⟨n, b, hb, hLp, ⟨i₁, t₁, c₁, e₁, hc₁, he₁, hover⟩,
    ⟨i₂, t₂, c₂, e₂, hc₂, he₂, hunder⟩⟩, hP, h0, hi, hout0, houti⟩ := h
  obtain ⟨hφsm, hφpres, hφinj⟩ := hφ
  have hbij : ∀ x, Function.Bijective (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) I φ x) := by
    intro x
    obtain ⟨B, hB, -⟩ := hφpres x
    have hfun : ⇑(mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) I φ x) = ⇑B :=
      funext fun v => (hB v).symm
    rw [hfun]
    exact B.bijective
  have hfin : FiniteDimensional ℝ E := by
    obtain ⟨B, -, -⟩ := hφpres 0
    have B' : EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] E := B
    exact B'.finiteDimensional
  have hint : ∀ x, I.IsInteriorPoint (φ x) := fun x =>
    (hφsm.mdifferentiableAt (by simp)).isInteriorPoint_of_surjective_mfderiv (hbij x).2
      BoundarylessManifold.isInteriorPoint
  have hinter : bandSet b ∩ φ '' standardBall = φ '' (crossingTangle ∩ standardBall) := by
    rw [← hLp]
    exact hP
  -- the same side is up
  obtain ⟨m0, d0, hd0, hL0⟩ := L0.exists_bands
  obtain ⟨mi, di, hdi, hLi⟩ := Li.exists_bands
  have hL0' : (L0 : Set M) = bandSet d0 := hL0
  have hLi' : (Li : Set M) = bandSet di := hLi
  have hside : i₁ = i₂ → c₁ * e₁ * (c₂ * e₂) < 0 := by
    rintro rfl
    exact mul_mul_mul_neg_of_crossing_of_eq hb hφsm hφinj hc₁ hc₂ he₁ he₂ hover hunder
      hinter hd0 hdi (by rw [← hL0']; exact h0) (by rw [← hLi']; exact hi)
      (by rw [← hLp, ← hL0']; exact hout0) (by rw [← hLp, ← hLi']; exact houti)
  -- the bands of the two smoothings
  obtain ⟨n0, b0, hb0, hset0, hcore0, -⟩ := exists_bands_of_smoothing hb hφsm hφinj
    (fun x _ => (hbij x).1) (fun x _ => hint x) hc₁ hc₂ he₁ he₂ hover hunder hinter hside
    (T := zeroSmoothing) (C := zeroArcs) (Or.inl ⟨rfl, rfl⟩)
  obtain ⟨ni, bi, hbi, hseti, hcorei, -⟩ := exists_bands_of_smoothing hb hφsm hφinj
    (fun x _ => (hbij x).1) (fun x _ => hint x) hc₁ hc₂ he₁ he₂ hover hunder hinter hside
    (T := inftySmoothing) (C := inftyArcs) (Or.inr ⟨rfl, rfl⟩)
  have hL0b : (L0 : Set M) = bandSet b0 := by
    rw [hset0, ← hLp, hout0, ← h0]
    exact (Set.sdiff_union_inter _ _).symm
  have hLib : (Li : Set M) = bandSet bi := by
    rw [hseti, ← hLp, houti, ← hi]
    exact (Set.sdiff_union_inter _ _).symm
  -- the cores
  let κ : Fin n → C(ℝ, M) := fun j =>
    ⟨fun s => b j (s, 0), (hb.1 j).continuous.comp (by fun_prop)⟩
  let Φ : C(E3, M) := ⟨φ, hφsm.continuous⟩
  have hκ : ∀ x : M, x ∈ ⋃ j, range (κ j) ↔ ∃ i s, b i (s, 0) = x := fun x => by
    rw [mem_iUnion]
    exact ⟨fun ⟨i, s, hs⟩ => ⟨i, s, hs⟩, fun ⟨i, s, hs⟩ => ⟨i, s, hs⟩⟩
  have hst : Homotopy.IsCrossingCores κ Φ i₁ i₂ t₁ c₁ t₂ c₂ := by
    refine ⟨fun j s => hb.2.1 j s 0, fun j j' s s' hss' => ?_, hφinj, hc₁, hc₂, fun x hx => ?_,
      fun y hy => ?_, fun j s p hp hps => ?_⟩
    · obtain ⟨hj, -, hk⟩ := hb.2.2.2.1 j j' s 0 s' 0 (by simp) (by simp) hss'
      exact ⟨hj, hk⟩
    · have := hover x hx 0 (by norm_num)
      rwa [mul_zero] at this
    · have := hunder y hy 0 (by norm_num)
      rwa [mul_zero] at this
    · rcases Fibred.exists_strand_of_core_eq hb hφinj he₁ he₂ hover hunder hinter hp hps with
        ⟨t, ht, rfl, hj, hk⟩ | ⟨t, ht, rfl, hj, hk⟩
      · exact Or.inl ⟨hj, t, ht, rfl, hk⟩
      · exact Or.inr ⟨hj, t, ht, rfl, hk⟩
  refine ⟨n, κ, Φ, i₁, i₂, t₁, c₁, t₂, c₂, fun j => hb.coreLoop j, n0, fun j => hb0.coreLoop j,
    ni, fun j => hbi.coreLoop j, hst, fun j s => hb.coreLoop_exp j s,
    FramedLink.hasCores_coreLoop hb hLp, FramedLink.hasCores_coreLoop hb0 hL0b,
    FramedLink.hasCores_coreLoop hbi hLib, ?_, ?_⟩
  · ext x
    rw [hb0.mem_iUnion_range_coreLoop, hcore0 x, ← zeroArcs_eq_smoothingArcs, mem_union,
      mem_sdiff, hκ]
    rfl
  · ext x
    rw [hbi.mem_iUnion_range_coreLoop, hcorei x, ← inftyArcs_eq_smoothingArcs, mem_union,
      mem_sdiff, hκ]
    rfl

end Skein
