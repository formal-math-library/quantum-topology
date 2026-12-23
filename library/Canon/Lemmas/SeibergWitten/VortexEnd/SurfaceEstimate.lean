/-
The linearised Seiberg-Witten equations at approximate solutions along surfaces.
-/
import Canon.Lemmas.SeibergWitten.VortexEnd.CoreMass
import Canon.Lemmas.SeibergWitten.VortexEnd.ExistsStart
import Canon.Lemmas.SeibergWitten.VortexEnd.SurfaceTubes
import Canon.Lemmas.SeibergWitten.VortexEnd.ZeroEstimate
import Canon.Lemmas.SeibergWitten.VortexSurface.ConcentratedField
import Canon.Lemmas.SeibergWitten.VortexSurface.SurfacePart

/-!
# The linearised equations along surfaces

The perturbation of the Seiberg-Witten equations is a large multiple of a field that moves and has
zeros. We consider an approximate solution with vortices along a surface. If the linearised
equation of the surface can be solved between the zeros of the field and the multiple orbits, then
the linearised Seiberg-Witten equations are bounded below. The same holds for their adjoint. The
equations may have finitely many further unknowns, and finitely many products may be given. There
may also be one more field on the right side, which is concentrated on the surface.

## Main results

* `SeibergWitten.VortexEnd.StillSet.HasSurface.exists_pathMean_le`
-/

open Filter Manifold MeasureTheory MonopoleFloer FurtherProofs.MonopoleKnot
open SeibergWitten.LargeField SeibergWitten.VortexLine SeibergWitten.VortexSurface Set Topology
open scoped ContDiff Manifold Matrix Quaternion RealInnerProductSpace

noncomputable section

namespace SeibergWitten.VortexEnd

section Cutoffs

variable {Y : Type*} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
  {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y}

/-- Functions that are one near the set where the field does not move. Where the first one is not
zero, there is the core, or one of the functions `b j` is one. -/
private theorem StillSet.AreCutoffs.exists_cutoffs {J : Type*} {N : StillSet he u J} {η : ℝ}
    {b : J → Y → ℝ} (h : N.AreCutoffs η b) {W : Set Y} (hW : IsOpen W) (hNW : N.carrier ⊆ W) :
    ∃ ψ ψ' : Y → ℝ, (ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ ψ ∧ ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ ψ') ∧
      (∀ y, ψ y ∈ Icc 0 1 ∧ ψ' y ∈ Icc 0 1) ∧ (∀ y ∈ N.carrier, ∀ᶠ x in 𝓝 y, ψ x = 1 ∧ ψ' x = 1) ∧
      (∀ y, ψ y ≠ 0 → y ∈ N.core ∨ ∃ j, b j y = 1) ∧ ∀ y, ψ' y ≠ 0 → ψ y = 1 ∧ y ∈ W := by
  have key {O : Set Y} (hO : IsOpen O) (hNO : N.carrier ⊆ O) : ∃ ψ : Y → ℝ,
      ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ ψ ∧ (∀ y, ψ y ∈ Icc 0 1) ∧
        (∀ y ∈ N.carrier, ∀ᶠ x in 𝓝 y, ψ x = 1) ∧ ∀ y, ψ y ≠ 0 → y ∈ O := by
    obtain ⟨ψ, h0, h1, h2⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed (𝓡 3) (n := (⊤ : ℕ∞))
      hO.isClosed_compl N.isClosed_carrier (disjoint_compl_left_iff_subset.2 hNO)
    exact ⟨ψ, ψ.contMDiff, h2, fun y hy => eventually_nhdsSet_iff_forall.1 h1 y hy,
      fun y hy => by_contra fun hyO => hy (eventually_nhdsSet_iff_forall.1 h0 y hyO).self_of_nhds⟩
  obtain ⟨ψ, hψ, hψ1, hψN, hψO⟩ := key (O := interior N.core ∪ ⋃ j, interior {y | b j y = 1})
    (isOpen_interior.union (isOpen_iUnion fun _ => isOpen_interior)) fun y hy => by
      by_cases hc : y ∈ interior N.core
      · exact .inl hc
      · obtain ⟨j, hj⟩ := h.exists_eventually_eq y hy hc
        exact .inr (mem_iUnion.2 ⟨j, mem_interior_iff_mem_nhds.2 hj⟩)
  obtain ⟨ψ', hψ', hψ1', hψN', hψO'⟩ := key (hW.inter (isOpen_interior (s := {y | ψ y = 1})))
    fun y hy => ⟨hNW hy, mem_interior_iff_mem_nhds.2 (hψN y hy)⟩
  refine ⟨ψ, ψ', ⟨hψ, hψ'⟩, fun y => ⟨hψ1 y, hψ1' y⟩, fun y hy => (hψN y hy).and (hψN' y hy),
    fun y hy => (hψO y hy).imp (interior_subset ·) fun h => ?_, fun y hy =>
      ⟨(interior_subset (hψO' y hy).2 : y ∈ {y | ψ y = 1}), (hψO' y hy).1⟩⟩
  obtain ⟨j, hj⟩ := mem_iUnion.1 h
  exact ⟨j, (interior_subset hj : y ∈ {y | b j y = 1})⟩

omit [T2Space Y] [CompactSpace Y] in
/-- Approximate solutions with a weaker bound. -/
theorem IsSurfaceStart.mono {J ι : Type*} {N : StillSet he u J} {v : ℝ → Y → Fin 3 → ℝ}
    {μ : ℝ → Y → ℝ} {T : ι → LinearTube e} {k m m' : ι → ℕ} {ν : ι → ℝ}
    {κ ρ S l r δ δ' ε ε' K : ℝ} {f : ℂ → ℝ} {σ P B A φ : ℝ → Y → ℍ[ℝ]}
    {a : (i : ι) → Fin (m i) → ℂ → ℂ} {a' : (i : ι) → Fin (m' i) → ℂ → ℂ}
    (h : IsSurfaceStart N v μ T k m m' ν κ ρ S l r δ ε ε' K f σ P B a a' A φ) (hδ : δ ≤ δ') :
    IsSurfaceStart N v μ T k m m' ν κ ρ S l r δ' ε ε' K f σ P B a a' A φ where
  toIsTubeStart := h.toIsTubeStart.mono hδ
  norm_sub_le p hp hV := (h.norm_sub_le p hp hV).imp (·.trans hδ) (·.trans hδ)
  norm_sub_vacuum_le t y hy := (h.norm_sub_vacuum_le t y hy).imp (·.trans hδ) (·.trans hδ)
  exists_isNearSlices := h.exists_isNearSlices

end Cutoffs

variable {Y : Type*} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y]
  [BorelSpace Y]

/-- **The linearised equations along a surface** and their adjoint are bounded below at an
approximate solution, with the columns `G i` and the rows `H i`, if this is true along the surface
between the zeros of the field and the multiple orbits. On the right there may be a further field
`F`, concentrated on the surface. Its factor depends only on the bound along the surface. -/
theorem StillSet.HasSurface.exists_pathMean_le {κ : ℝ} (hκ : 0 < κ) :
    ∃ ε₀ η : ℝ, 0 < ε₀ ∧ 0 < η ∧ ∀ {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
      {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
      {u : (y : Y) → TangentSpace (𝓡 3) y}, (∀ x, u x ≠ 0) →
      ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
        (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y)) → ∀ {J ι : Type} [Finite J] [Finite ι]
      {N : StillSet he u J} {b : J → Y → ℝ} {v : ℝ → Y → Fin 3 → ℝ} {μ : ℝ → Y → ℝ}
      {T : ι → LinearTube e} {k m m' : ι → ℕ} {ν : ι → ℝ} {V : Set Y} {Z : Set (ℝ × Y)}
      {a : (i : ι) → Fin (m i) → ℂ → ℂ} {a' : (i : ι) → Fin (m' i) → ℂ → ℂ} {σ₀ : ℝ → Y → ℍ[ℝ]}
      {f : ℂ → ℝ} {s : ℝ}, N.AreCutoffs (η / (Nat.card J + 1)) b →
      N.HasSurface v μ T k m m' ν V Z a a' σ₀ → IsProfile κ f →
      (∀ i, 1 < m i ∨ 1 < m' i → Irrational (ν i * (T i).period / (2 * Real.pi))) →
      s = 1 ∨ s = -1 → (s = 1 → ∃ S, ∀ i,
        (1 < m i → IsNonresonant (T i).period (-ν i * (T i).period) S (a i)) ∧
        (1 < m' i → IsNonresonant (T i).period (ν i * (T i).period) S (a' i))) →
      ∃ ε l : ℝ, 0 < ε ∧ ∀ L, l ≤ L → ∃ S₀ : ℝ, ∀ S, S₀ ≤ S → ∃ r₀ > 0, ∀ (r c₀ d : ℝ)
        (σ P B : ℝ → Y → ℍ[ℝ]) (foot : ℝ × Y → ℝ × Y) (R : ℝ → Y → ℍ[ℝ] →L[ℝ] ℍ[ℝ]),
        0 < r → r ≤ r₀ →
        let Ω := simpleRegion T k m m' (S + L) r (1 / 2) \ {p | p.2 ∈ interior N.carrier}
        IsCurveSetting he u v Ω σ P B d foot R → IsTransverseSection he u v σ →
        IsPositiveMultiple Ω c₀ σ₀ σ → N.IsContinued (interior N.carrier) v μ σ →
        ∀ {ι₁ ι₂ : Type} [Fintype ι₁] [Fintype ι₂] {G : ι₁ → ℝ → ℝ → Y → SpinorPair}
          {H : ι₂ → ℝ → ℝ → Y → SpinorPair} {Z₀ Z₁ Z₂ : Set (ℝ × Y)} {W : Set Y} {K : ℝ},
          IsConcentrated e σ Z₀ G → IsConcentrated e σ Z₂ H → IsOpen W → N.carrier ⊆ W → 0 ≤ K →
          HasCurveBound he u v κ f σ P B d foot s G H Z₁ Z₂ K (1 / 4) →
          (∀ p, σ p.1 p.2 = 0 →
            (p ∈ Z₀ → p ∈ Z₂ ∩ simpleRegion T k m m' S (2 * r) (2 / 3) ∧ ∀ j, b j p.2 = 0) ∧
            (p ∈ simpleRegion T k m m' (S + l) r (1 / 2) → p.2 ∉ N.carrier →
              (∀ j, ¬∀ᶠ y in 𝓝 p.2, b j y = 1) → p ∈ Z₁) ∧
            (p ∈ Z₂ → p ∈ simpleRegion T k m m' (S + L - 1) (3 / 2 * r) (3 / 5) ∧ p.2 ∉ W)) →
          ∀ (M γ : ℝ) (D : (ℝ → Y → ℝ) → ℝ), 0 < γ → ∃ K' δ ρ₀ : ℝ, 0 < δ ∧
            ∀ (ρ : ℝ) (A φ : ℝ → Y → ℍ[ℝ]), ρ₀ ≤ ρ →
            IsSurfaceStart N v μ T k m m' ν κ ρ S L r δ ε₀ ε M f σ P B a a' A φ →
            ∀ (U F : ℝ → Y → SpinorPair) (c : ι₁ → ℝ) (n : ℝ), IsTestField univ U →
              IsConcentratedField e σ Z₀ D ρ n F →
              pathMean e U + ‖c‖ ≤ K' * (pathMean e (fun t y => pathHessian he u s A φ U t y +
                ∑ i, c i • G i ρ t y + F t y) + ∑ i, |∫ p : ℝ × Y, ⟪H i ρ p.1 p.2, U p.1 p.2⟫
                  ∂(volume.prod (frameVolume e))|) + 3 * (K + 1) * pathMean e F + γ * n := by
  obtain ⟨ε₀, C₀, hε₀, hC₀, hb⟩ := StillSet.AreCutoffs.exists_pathMean_le (Y := Y) hκ
  refine ⟨ε₀, 1 / (16 * C₀), hε₀, by positivity, fun {e he u} hu0 hu {J ι} _ _
    {N b v μ T k m m' ν V Z a a' σ₀ f s} hN h hf hν hs hr => ?_⟩
  have := Fintype.ofFinite J
  have := Fintype.ofFinite ι
  obtain ⟨K₁, ε, hK₁, hε, htube⟩ := h.exists_tubeCutoffs hu hu0 hκ hf hν hs hr
  obtain ⟨n, hn⟩ : ∃ n : ℝ, n = Fintype.card (ι × Fin 3) := ⟨_, rfl⟩
  have hn0 : 0 ≤ n := hn ▸ Nat.cast_nonneg _
  have hl4 : 4 ≤ 4 + 128 * (n * K₁) := le_add_of_nonneg_right (by positivity)
  obtain ⟨l, hl⟩ : ∃ l, l = 4 + 128 * (n * K₁) := ⟨_, rfl⟩
  rw [← hl] at hl4
  obtain ⟨_, hk'⟩ := h.exists_isSheets fun i => (h.disjoint_domain i).mono_left subset_union_left
  have hk (i : ι) (hi : 1 < k i) : 1 < m i ∧ 1 < m' i :=
    ⟨((hk' i).2.2 hi).1, ((hk' i).2.2 hi).2.1⟩
  refine ⟨ε, l, hε, fun L hL => ?_⟩
  obtain ⟨S₀, htube⟩ := htube l L hl4 hL
  obtain ⟨S₁, hring⟩ := h.exists_le_norm_of_ring L
  refine ⟨max S₀ S₁, fun S hS => ?_⟩
  obtain ⟨r₁, hr₁, htube⟩ := htube S ((le_max_left _ _).trans hS)
  obtain ⟨r₂, hr₂, hring⟩ := hring S ((le_max_right _ _).trans hS)
  have hr₃ : ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ i, 4 * r < (T i).radius := eventually_all.2 fun i =>
    eventually_of_mem (Ioo_mem_nhdsGT (by linarith [(T i).radius_pos] : 0 < (T i).radius / 4))
      fun r hr => by linarith [hr.2]
  obtain ⟨r₃, hr₃, hr₃0⟩ := (hr₃.and self_mem_nhdsWithin).exists
  refine ⟨min r₁ (min r₂ r₃), lt_min hr₁ (lt_min hr₂ hr₃0),
    fun r c₀ d σ P B foot R hr0 hr => ?_⟩
  simp only [le_min_iff] at hr
  obtain ⟨hr1, hr2, hr3⟩ := hr
  have hrT (i : ι) : 4 * r < (T i).radius := by linarith [hr₃ i]
  intro Ω hS' hσ hσσ₀ hNσ ι₁ ι₂ _ _ G H Z₀ Z₁ Z₂ W K hG hH hW hNW hK hE hZ M γ D₀ hγ
  obtain ⟨c, hc, hring⟩ := hring r c₀ σ hr0 hr2 hσσ₀
  obtain ⟨q, hq, hq0, hq1, hqS, hqS', hqT, C₁, ρ₁, htube⟩ :=
    htube r c₀ σ P B hr0 hr1 hS'.isNormalSection hσσ₀
  obtain ⟨ψ, ψ', ⟨hψ, hψ'⟩, hψ01, hψN, hψb, hψψ'⟩ := hN.exists_cutoffs hW hNW
  -- the functions `b j` have disjoint supports, which are not in the tubes
  have hbj (j : J) (y : Y) (h0 : b j y ≠ 0) :
      (∀ i, i ≠ j → b i y = 0) ∧ ∀ i, y ∉ (T i).image (T i).radius := by
    have h1 (i : J) (h0 : b i y ≠ 0) : y ∈ (N.chart i).toFun '' (N.chart i).region :=
      hN.tsupport_subset i (subset_tsupport _ h0)
    refine ⟨fun i hij => by_contra fun h2 => disjoint_left.1 (N.disjoint hij)
      (image_mono (subset_closure.trans (N.chart i).closure_subset) (h1 i h2))
      (image_mono (subset_closure.trans (N.chart j).closure_subset) (h1 j h0)), fun i hi => ?_⟩
    exact disjoint_left.1 (h.disjoint_domain i)
      (.inr (.inr (mem_iUnion.2 ⟨j, image_mono subset_closure (h1 j h0)⟩))) hi
  have hbs (j : J) (y : Y) (h0 : b j y ≠ 0) : ∑ i, b i y = b j y :=
    Finset.sum_eq_single j (fun i _ hi => (hbj j y h0).1 i hi) fun h => (h (Finset.mem_univ j)).elim
  have hqs (j : J) (t : ℝ) (y : Y) (h0 : b j y ≠ 0) (i : ι × Fin 3) : q i t y = 0 :=
    by_contra fun h1 => (hbj j y h0).2 i.1 (hqT i t y h1)
  obtain ⟨g, hg⟩ : ∃ g : ℝ → Y → ℝ, ∀ t y, g t y = 1 - ∑ j, q j t y - ∑ j, b j y :=
    ⟨_, fun _ _ => rfl⟩
  have hg01 (t : ℝ) (y : Y) : g t y ∈ Icc (0 : ℝ) 1 := by
    have h1 : 0 ≤ ∑ j, q j t y := Finset.sum_nonneg fun j _ => hq0 j t y
    have h2 : 0 ≤ ∑ j, b j y := Finset.sum_nonneg fun j _ => (hN.mem_Icc j y).1
    refine ⟨?_, by rw [hg]; linarith⟩
    by_cases h0 : ∃ j, b j y ≠ 0
    · obtain ⟨j, h0⟩ := h0
      rw [hg, hbs j y h0, Finset.sum_eq_zero fun i _ => hqs j t y h0 i]
      linarith [(hN.mem_Icc j y).2]
    · push Not at h0
      rw [hg, Finset.sum_eq_zero fun j _ => h0 j]
      linarith [hq1 t y]
  have hg1 (j : J) (t : ℝ) (y : Y) (h1 : b j y = 1) : g t y = 0 := by
    have h0 : b j y ≠ 0 := by rw [h1]; exact one_ne_zero
    rw [hg, hbs j y h0, Finset.sum_eq_zero fun i _ => hqs j t y h0 i, h1]
    norm_num
  have hmul {f g : ℝ → Y → ℝ} (hf : HasBoundedDerivs e f) (hg : HasBoundedDerivs e g) :
      HasBoundedDerivs e fun t y => f t y * g t y :=
    (hf.prodMk he hg).comp he (Φ := fun p => p.1 * p.2) contDiff_mul
  have hgB : HasBoundedDerivs e g := by
    have h1 := ((HasBoundedDerivs.sum he hq).prodMk he (hasBoundedDerivs_const he
      (contMDiff_finsetSum (t := Finset.univ) fun j _ => hN.contMDiff j))).comp he
        (Φ := fun p : ℝ × ℝ => 1 - p.1 - p.2) (by fun_prop)
    exact (funext₂ hg : g = _) ▸ h1
  have hψB : HasBoundedDerivs e fun _ y => ψ y := hasBoundedDerivs_const he hψ
  have hβB : HasBoundedDerivs e fun t y => (1 - ψ y) * g t y :=
    hmul (hasBoundedDerivs_const he (contMDiff_const.sub hψ)) hgB
  have hβ0 (t : ℝ) (y : Y) (h0 : (1 - ψ y) * g t y ≠ 0) :
      (t, y) ∈ simpleRegion T k m m' (S + l - 1) r (1 / 2) ∧ ψ y ≠ 1 := by
    refine ⟨by_contra fun h1 => h0 ?_, fun h1 => h0 (by rw [h1, sub_self, zero_mul])⟩
    have h2 : g t y = -∑ j, b j y := by rw [hg, hqS' (t, y) h1]; ring
    have h3 : 0 ≤ ∑ j, b j y := Finset.sum_nonneg fun j _ => (hN.mem_Icc j y).1
    rw [le_antisymm (by linarith) (hg01 t y).1, mul_zero]
  -- the distance from the ends of the region
  obtain ⟨χ, hχ, hχ01, hχ1, hχ0⟩ := exists_simpleRegion_cutoff (he := he) (T := T) k m m'
    (S := S + L - 1) (S' := S + L) (r := 3 / 2 * r) (r' := r) (a := 3 / 5) (a' := 1 / 2)
    (by linarith) (by linarith) (fun i => by linarith [hrT i]) (by norm_num) (by norm_num)
  have hzero (t : ℝ) (y : Y) (hp : (t, y) ∈ simpleRegion T k m m' (S + l - 1) r (1 / 2))
      (h0 : σ t y = 0) : (t, y) ∈ simpleRegion T k m m' (S + L - 1) (3 / 2 * r) (3 / 5) := by
    have hlt {i : ι} {p : ℝ × ℂ} {x : ℝ} (h1 : T i p ∉ (T i).image x) : x ≤ ‖p.2‖ :=
      not_lt.1 fun h2 => h1 ⟨p, h2, rfl⟩
    have hσ0 {i : ι} {p : ℝ × ℂ} (hpy : T i p = y) (h1 : c ≤ ‖σ t (T i p)‖) : False := by
      rw [hpy, h0, norm_zero] at h1
      exact hc.not_ge h1
    refine fun i => ⟨fun h1 ⟨p, hpr, hpy⟩ => ?_, fun h1 h2 ⟨p, hpr, hpy⟩ => ?_,
      fun h1 h2 ⟨p, hpr, hpy⟩ => ?_⟩
    · have hpr : ‖p.2‖ < 3 / 2 * r := hpr
      rcases le_or_gt |t| (S + L) with h2 | h2
      · exact hσ0 hpy (hring i t p (.inl ⟨h1, h2, hlt (hpy ▸ (hp i).1 h1), by linarith⟩))
      · rcases lt_abs.1 h2 with h2 | h2
        · linarith [hrT i, hlt (hpy ▸ (hp i).2.2 (hk i h1).2 (show S + l - 1 < t by linarith))]
        · linarith [hrT i, hlt (hpy ▸ (hp i).2.1 (hk i h1).1 (show t < -(S + l - 1) by linarith))]
    · have hpr : ‖p.2‖ < 3 / 5 * (T i).radius := hpr
      have h2 : t < -(S + L - 1) := h2
      exact hσ0 hpy (hring i t p (.inr ⟨.inl ⟨h1, by linarith⟩, by
        linarith [hlt (hpy ▸ (hp i).2.1 h1 (show t < -(S + l - 1) by linarith))],
          by linarith [(T i).radius_pos]⟩))
    · have hpr : ‖p.2‖ < 3 / 5 * (T i).radius := hpr
      have h2 : S + L - 1 < t := h2
      exact hσ0 hpy (hring i t p (.inr ⟨.inr ⟨h1, by linarith⟩, by
        linarith [hlt (hpy ▸ (hp i).2.2 h1 (show S + l - 1 < t by linarith))],
          by linarith [(T i).radius_pos]⟩))
  obtain ⟨m₀, hm₀, hμm⟩ := h.exists_pos
  have hv := h.isSteady_field.toHasBoundedDerivs
  have hμ := h.isSteady_length.toHasBoundedDerivs
  have hβN (y : Y) (hy : ψ y ≠ 1) : y ∉ N.carrier := fun h1 => hy (hψN y h1).self_of_nhds.1
  have hμσ : ∃ M, ∀ p ∈ Ω, |μ p.1 p.2 - 1| ≤ M * ‖σ p.1 p.2‖ ^ 2 := by
    obtain ⟨M₁, hM₁⟩ := h.exists_abs_sub_le
    obtain ⟨C, hC, h1⟩ := hσσ₀.exists_norm_le
    refine ⟨|M₁| * C ^ 2, fun p hp => (hM₁ p.1 p.2 fun h2 => hp.2 (h.subset_interior h2)).trans ?_⟩
    calc M₁ * ‖σ₀ p.1 p.2‖ ^ 2 ≤ |M₁| * (C * ‖σ p.1 p.2‖) ^ 2 := by
          gcongr
          · exact le_abs_self M₁
          · exact (h1 p hp).1
      _ = _ := by ring
  have hG₂ : IsConcentrated e σ Z₂ G := ⟨hG.isTestField, hG.exists_pathMean_le, fun χ hχ h0 =>
    hG.exists_pathMean_smul_le χ hχ fun t y h1 h2 => h0 t y ((hZ (t, y) h2).1 h1).1.1 h2⟩
  obtain ⟨w, hw⟩ : ∃ w : ℝ → Y → ℝ, ∀ t y, w t y = 5 * (χ t y * (1 - ψ' y)) := ⟨_, fun _ _ => rfl⟩
  have hwB : HasBoundedDerivs e w := (funext₂ hw : w = _) ▸ (hmul hχ
    (hasBoundedDerivs_const he (contMDiff_const.sub hψ'))).comp he (contDiff_const.mul contDiff_id)
  have hw5 (t : ℝ) (y : Y) (h0 : (t, y) ∈ simpleRegion T k m m' (S + L - 1) (3 / 2 * r) (3 / 5))
      (h1 : ψ' y = 0) : w t y = 5 := by
    rw [hw, hχ1 _ h0, h1]
    norm_num
  have hmono {x x' : ℝ} (hx : x ≤ x') :
      simpleRegion T k m m' x r (1 / 2) ⊆ simpleRegion T k m m' x' r (1 / 2) := fun p hp i =>
    ⟨(hp i).1, fun h1 h2 => (hp i).2.1 h1 (by linarith), fun h1 h2 => (hp i).2.2 h1 (by linarith)⟩
  have hwΩ (t : ℝ) (y : Y) (h0 : 0 < w t y) : (t, y) ∈ Ω := by
    rw [hw] at h0
    refine ⟨hχ0 (t, y) ((hχ01 t y).1.lt_of_ne fun h1 => ?_), fun h1 => ?_⟩
    · rw [← h1, zero_mul, mul_zero] at h0
      exact h0.false
    · rw [(hψN y (interior_subset h1)).self_of_nhds.2, sub_self, mul_zero, mul_zero] at h0
      exact h0.false
  have hβΩ (t : ℝ) (y : Y) (h0 : (1 - ψ y) * g t y ≠ 0) : (t, y) ∈ Ω :=
    ⟨hmono (by linarith) (hβ0 t y h0).1, fun h1 => hβN y (hβ0 t y h0).2 (interior_subset h1)⟩
  have hβw (t : ℝ) (y : Y) (h0 : (1 - ψ y) * g t y ≠ 0) (h1 : σ t y = 0) : 4 ≤ w t y := by
    rw [hw5 t y (hzero t y (hβ0 t y h0).1 h1) (by_contra fun h2 => (hβ0 t y h0).2 (hψψ' y h2).1)]
    norm_num
  have hβZ (p : ℝ × Y) (hp : p ∈ tsupport fun p : ℝ × Y => (1 - ψ p.2) * g p.1 p.2)
      (h0 : σ p.1 p.2 = 0) : p ∈ Z₁ := by
    refine (hZ p h0).2.1 (hmono (by linarith) (closure_minimal (fun p hp => (hβ0 _ _ hp).1)
      (isClosed_simpleRegion he k m m' (S + l - 1) (fun i => by linarith [hrT i]) (by norm_num))
      hp)) (fun h1 => ?_) fun j h1 => ?_
    · refine notMem_tsupport_iff_eventuallyEq.2 ?_ hp
      filter_upwards [continuousAt_snd.eventually (hψN p.2 h1)] with x hx
      rw [hx.1, sub_self, zero_mul, Pi.zero_apply]
    · refine notMem_tsupport_iff_eventuallyEq.2 ?_ hp
      filter_upwards [continuousAt_snd.eventually h1] with x hx
      rw [hg1 j x.1 x.2 hx, mul_zero, Pi.zero_apply]
  -- the surface
  obtain ⟨M₈, hM₈, h8⟩ := hE.exists_pathMean_smul_le (β := fun t y => (1 - ψ y) * g t y) hG₂ hH hS'
    hσ hf hκ hμ hm₀ hμm hμσ hwB hwΩ (fun t y h1 h0 => (hw5 t y ((hZ (t, y) h0).2.2 h1).1 (by
      by_contra h2
      exact ((hZ (t, y) h0).2.2 h1).2 (hψψ' y h2).2)).ge) hβB
    (fun t y => ⟨mul_nonneg (by linarith [(hψ01 y).1.2]) (hg01 t y).1,
      mul_le_one₀ (by linarith [(hψ01 y).1.1]) (hg01 t y).1 (hg01 t y).2⟩) hβΩ hβw hβZ hs hK
    (by norm_num)
  obtain ⟨α, hα, hα1, hα8, hαK⟩ : ∃ α, 0 < α ∧ α ≤ 1 ∧ M₈ * α ≤ 1 / 16 ∧ n * K₁ * α ≤ 1 / 16 := by
    have h1 : 0 ≤ n * K₁ := by positivity
    refine ⟨1 / (16 * (M₈ + n * K₁ + 1)), by positivity, ?_, ?_, ?_⟩
    · rw [div_le_one (by positivity)]
      linarith
    · rw [mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith
    · rw [mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith
  obtain ⟨C₄, ρ₄, h8⟩ := h8 α hα (by linarith)
  -- the core
  obtain ⟨C₃, ρ₃, hcore⟩ := N.exists_pathMean_smul_le hu hu0 hκ (χ := fun t y => ψ y * g t y)
    (hmul hψB hgB) fun t y h0 => (hψb y (left_ne_zero_of_mul h0)).resolve_right fun ⟨j, hj⟩ =>
      right_ne_zero_of_mul h0 (hg1 j t y hj)
  -- the charts
  have hη : 0 ≤ 1 / (16 * C₀) / (Nat.card J + 1 : ℝ) := by positivity
  obtain ⟨K₂, ρ₂, hb⟩ := hb hu0 hu (S := S) (l := L) (r := r) (ε' := ε) (M := M) (T := T) (k := k)
    (m := m) (m' := m') (ν := ν) (a := a) (a' := a') hN hη hv h.dotProduct_self hμ hm₀ hμm hf
    hS'.isNormalSection hNσ fun i => ⟨by linarith [hrT i],
      (h.disjoint_domain i).mono_left subset_union_right⟩
  -- the columns and the further field
  have htest {p : ℝ → Y → ℝ} (hp : HasBoundedDerivs e p) {W : ℝ → Y → SpinorPair}
      (hW : IsTestField univ W) : IsTestField univ fun t y => p t y • W t y :=
    hW.smul_of_tsupport hp.contMDiff (subset_univ _)
  have hcol {p : ℝ → Y → ℝ} (hp : HasBoundedDerivs e p)
      (hp0 : ∀ t y, (t, y) ∈ Z₀ → σ t y = 0 → p t y = 0) : ∃ C, 0 ≤ C ∧
        ∀ ρ (c : ι₁ → ℝ) (m₀ : ℝ) (F : ℝ → Y → SpinorPair), 1 ≤ ρ →
          IsConcentratedField e σ Z₀ D₀ ρ m₀ F →
          ρ * pathMean e (fun t y => p t y • (∑ i, c i • G i ρ t y + F t y)) ≤ C * (‖c‖ + m₀) := by
    obtain ⟨C, hC, h1⟩ := hG.exists_cutoff_le he (χ := fun t y => 1 - p t y)
      (hp.comp he (contDiff_const.sub contDiff_id)) fun t y h1 h2 => by rw [hp0 t y h1 h2, sub_zero]
    simp only [sub_sub_cancel] at h1
    refine ⟨C + |D₀ p|, by positivity, fun ρ c m₀ F hρ hF => ?_⟩
    have h2 := (htest hp (hG.isTestField_sum hρ c)).isCompactPath.pathMean_add_le he
      (htest hp hF.isTestField).isCompactPath
    have h3 := mul_le_mul_of_nonneg_left h2 (zero_le_one.trans hρ)
    have h4 : 0 ≤ m₀ := (pathMean_nonneg F).trans hF.pathMean_le
    have h5 := mul_le_mul_of_nonneg_right (le_abs_self (D₀ p)) h4
    have h6 : 0 ≤ C * m₀ := by positivity
    have h7 : 0 ≤ |D₀ p| * ‖c‖ := by positivity
    simp only [smul_add]
    linarith [(h1 ρ hρ).1 c, hF.mul_pathMean_smul_le p hp hp0]
  choose D hD hqG using fun j => hcol (hq j) fun t y h1 h2 => by
    have h3 := hqS (t, y) ((hZ (t, y) h2).1 h1).1.2
    exact (Finset.sum_eq_zero_iff_of_nonneg fun j _ => hq0 j t y).1 h3 j (Finset.mem_univ j)
  choose D' hD' hbG using fun j => hcol (hasBoundedDerivs_const he (hN.contMDiff j))
    fun t y h1 h2 => ((hZ (t, y) h2).1 h1).2 j
  obtain ⟨C₆, hC₆, hsum⟩ := hG.exists_pathMean_sum_le he
  have hDj (j : ι × Fin 3) : D j ≤ ∑ j, D j :=
    Finset.single_le_sum (fun j _ => hD j) (Finset.mem_univ j)
  have hDj' (j : J) : D' j ≤ ∑ j, D' j :=
    Finset.single_le_sum (fun j _ => hD' j) (Finset.mem_univ j)
  obtain ⟨n', hn'⟩ : ∃ n' : ℝ, n' = Nat.card J := ⟨_, rfl⟩
  have hn'0 : 0 ≤ n' := hn' ▸ Nat.cast_nonneg _
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = n * (K₁ * ∑ j, D j + |C₁| * (2 + C₆)) +
    n' * (|K₂| * (∑ j, D' j + (2 + C₆))) + |C₃| * (2 + C₆) + |C₄| := ⟨_, rfl⟩
  obtain ⟨θ, hθ0, hθ1, hθγ⟩ : ∃ θ > 0, θ ≤ 1 / 16 ∧ 3 * θ ≤ γ :=
    ⟨min (1 / 16) (γ / 3), by positivity, min_le_left _ _, by
      linarith [min_le_right (1 / 16) (γ / 3)]⟩
  refine ⟨3 * (n * K₁ + n' * |K₂| + K + 1), α, max (max 1 (Q / θ)) (max (max ρ₁ ρ₂) (max ρ₃ ρ₄)),
    hα, fun ρ A φ hρ hst U F₀ c m₀ hU hF₀ => ?_⟩
  simp only [max_le_iff] at hρ
  obtain ⟨⟨hρ1, hρQ⟩, ⟨r1, r2⟩, r3, r4⟩ := hρ
  have hρ0 : 0 < ρ := one_pos.trans_le hρ1
  have hA := hst.contMDiff_form
  have hφ := hst.contMDiff_spinor
  have hL := hU.pathHessian (he := he) hu hu0 hA hφ s
  have hGs := hG.isTestField_sum hρ1 c
  have hGc : IsTestField univ fun t y => ∑ i, c i • G i ρ t y + F₀ t y :=
    ⟨hGs.1.add hF₀.isTestField.1, (hGs.isCompactPath.add hF₀.isTestField.isCompactPath).2,
      subset_univ _⟩
  have e1 := htube ρ α ε₀ M A φ U r1 hα.le hα1 hst hU
  have e2 := hb s ρ A φ U hs r2 (hst.mono hα1) hU
  have e3 := hcore s ρ A φ U hs r3 hA hφ (fun t y hy => (hst.norm_sub_vacuum_le t y hy).imp
    (·.trans hα1) (·.trans hα1)) hU
  have e4 := h8 ρ A φ U c r4 hA hφ (fun p hp => hst.norm_sub_le p hp.1 hp.2) hU
  obtain ⟨F, hF⟩ : ∃ F : ℝ → Y → SpinorPair, ∀ t y, F t y =
    pathHessian he u s A φ U t y + (∑ i, c i • G i ρ t y + F₀ t y) := ⟨_, fun _ _ => rfl⟩
  have hFU : IsTestField univ F := (funext₂ hF : F = _) ▸
    ⟨hL.1.add hGc.1, (hL.isCompactPath.add hGc.isCompactPath).2, subset_univ _⟩
  simp only [add_assoc, ← hF]
  have hpart {p : ℝ → Y → ℝ} (hp : HasBoundedDerivs e p) (hp1 : ∀ t y, p t y ∈ Icc (0 : ℝ) 1) :
      pathMean e (fun t y => p t y • pathHessian he u s A φ U t y) ≤
        1 * pathMean e F + 1 * pathMean e fun t y =>
          p t y • (∑ i, c i • G i ρ t y + F₀ t y) := by
    refine hFU.pathMean_le_add he (htest hp hGc) zero_le_one zero_le_one fun t y => ?_
    rw [eq_sub_of_add_eq (hF t y).symm, smul_sub, one_mul, one_mul]
    refine (norm_sub_le _ _).trans (add_le_add_left ?_ _)
    rw [norm_smul, Real.norm_of_nonneg (hp1 t y).1]
    exact mul_le_of_le_one_left (norm_nonneg _) (hp1 t y).2
  have hq1' (j : ι × Fin 3) (t : ℝ) (y : Y) : q j t y ∈ Icc (0 : ℝ) 1 := ⟨hq0 j t y,
    (Finset.single_le_sum (f := fun j => q j t y) (fun j _ => hq0 j t y)
      (Finset.mem_univ j)).trans (hq1 t y)⟩
  have h0 := hFU.pathMean_le_add he hGc (F := pathHessian he u s A φ U) zero_le_one zero_le_one
    fun t y => by
      rw [eq_sub_of_add_eq (hF t y).symm, one_mul, one_mul]
      exact norm_sub_le _ _
  have h0' := hFU.pathMean_le_add he hF₀.isTestField (F := fun t y => pathHessian he u s A φ U t y +
    ∑ i, c i • G i ρ t y) zero_le_one zero_le_one fun t y => by
      rw [hF, ← add_assoc, one_mul, one_mul]
      exact norm_le_add_norm_add _ _
  -- the sum of the parts
  have hsplit : pathMean e U ≤ (∑ j, pathMean e (fun t y => q j t y • U t y) +
      ∑ j, pathMean e fun t y => b j y • U t y) + (pathMean e (fun t y => (ψ y * g t y) • U t y) +
        pathMean e fun t y => ((1 - ψ y) * g t y) • U t y) := by
    have h1 (j : ι × Fin 3) := (htest (hq j) hU).isCompactPath
    have h2 (j : J) := (htest (hasBoundedDerivs_const he (hN.contMDiff j)) hU).isCompactPath
    have h3 := (htest (hmul hψB hgB) hU).isCompactPath
    have h4 := (htest hβB hU).isCompactPath
    have h5 := IsCompactPath.sum Finset.univ fun j _ => h1 j
    have h6 := IsCompactPath.sum Finset.univ fun j _ => h2 j
    refine Eq.trans_le (congrArg (pathMean e) ?_) (((h5.add h6).pathMean_add_le he
      (h3.add h4)).trans (add_le_add ((h5.pathMean_add_le he h6).trans (add_le_add
        (IsCompactPath.pathMean_sum_le he _ fun j _ => h1 j)
        (IsCompactPath.pathMean_sum_le he _ fun j _ => h2 j))) (h3.pathMean_add_le he h4)))
    funext t y
    simp only [← Finset.sum_smul, ← add_smul]
    have h7 : ∑ j, q j t y + ∑ j, b j y + (ψ y * g t y + (1 - ψ y) * g t y) = 1 := by
      rw [hg]
      ring
    rw [h7, one_smul]
  obtain ⟨E, hE'⟩ : ∃ E, E = ρ⁻¹ * (pathMean e U + (‖c‖ + m₀) + pathMean e F) := ⟨_, rfl⟩
  have hU0 := pathMean_nonneg (e := e) U
  have hF0 := pathMean_nonneg (e := e) F
  have hc0 := norm_nonneg c
  have hF1 := pathMean_nonneg (e := e) F₀
  have hm0 := hF1.trans hF₀.pathMean_le
  have ht0 : 0 < ρ⁻¹ := inv_pos.2 hρ0
  have hE0 : 0 ≤ E := hE' ▸ by positivity
  have hcE {C r : ℝ} (hC : 0 ≤ C) (h1 : ρ * r ≤ C * (‖c‖ + m₀)) : r ≤ C * E := by
    have h2 : r ≤ C * (ρ⁻¹ * (‖c‖ + m₀)) := by
      rw [← le_div_iff₀' hρ0, div_eq_mul_inv] at h1
      linarith
    refine h2.trans (mul_le_mul_of_nonneg_left ?_ hC)
    rw [hE']
    exact mul_le_mul_of_nonneg_left (by linarith) ht0.le
  have hLE : ρ⁻¹ * (pathMean e U + pathMean e (pathHessian he u s A φ U)) ≤ (2 + C₆) * E := by
    rw [hE', mul_left_comm]
    refine mul_le_mul_of_nonneg_left ?_ ht0.le
    have h1 := hGs.isCompactPath.pathMean_add_le he hF₀.isTestField.isCompactPath
    linarith [hsum ρ c hρ1, mul_nonneg hC₆ hU0, mul_nonneg hC₆ hF0, mul_nonneg hC₆ hm0,
      hF₀.pathMean_le]
  have hCE {C r : ℝ} (h1 : r ≤ C / ρ *
      (pathMean e U + pathMean e (pathHessian he u s A φ U))) : r ≤ |C| * (2 + C₆) * E := by
    rw [div_eq_mul_inv, mul_assoc] at h1
    refine h1.trans ((mul_le_mul_of_nonneg_right (le_abs_self C) (mul_nonneg ht0.le
      (add_nonneg hU0 (pathMean_nonneg _)))).trans ?_)
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left hLE (abs_nonneg C)
  have f1 (j : ι × Fin 3) : pathMean e (fun t y => q j t y • U t y) ≤ K₁ * pathMean e F +
      K₁ * (8 / l + α) * pathMean e U + (K₁ * ∑ j, D j + |C₁| * (2 + C₆)) * E := by
    have h1 := hpart (hq j) (hq1' j)
    have h2 := (hcE (hD j) (hqG j ρ c m₀ F₀ hρ1 hF₀)).trans
      (mul_le_mul_of_nonneg_right (hDj j) hE0)
    have h3 := mul_le_mul_of_nonneg_left (h1.trans (add_le_add_right
      (mul_le_mul_of_nonneg_left h2 zero_le_one) _)) hK₁
    have h4 := e1 j
    have h5 := hCE (C := C₁) le_rfl
    linarith
  have f2 (j : J) : pathMean e (fun t y => b j y • U t y) ≤ |K₂| * pathMean e F +
      C₀ * (1 / (16 * C₀) / (Nat.card J + 1)) * pathMean e U +
        |K₂| * (∑ j, D' j + (2 + C₆)) * E := by
    have h1 := hpart (hasBoundedDerivs_const he (hN.contMDiff j)) fun _ => hN.mem_Icc j
    have h2 := (hcE (hD' j) (hbG j ρ c m₀ F₀ hρ1 hF₀)).trans
      (mul_le_mul_of_nonneg_right (hDj' j) hE0)
    have h3 := mul_le_mul_of_nonneg_left (h1.trans (add_le_add_right
      (mul_le_mul_of_nonneg_left h2 zero_le_one) _)) (abs_nonneg K₂)
    have h4 := e2 j
    have h5 := hCE (C := K₂) le_rfl
    have h6 := mul_le_mul_of_nonneg_right (le_abs_self K₂)
      (pathMean_nonneg (e := e) fun t y => b j y • pathHessian he u s A φ U t y)
    linarith
  have f3 : pathMean e (fun t y => (ψ y * g t y) • U t y) ≤ |C₃| * (2 + C₆) * E := by
    refine hCE ?_
    rw [div_mul_eq_mul_div, le_div_iff₀' hρ0]
    exact e3
  have f4 := Finset.sum_le_card_nsmul Finset.univ _ _ fun j _ => f1 j
  have f5 := Finset.sum_le_card_nsmul Finset.univ _ _ fun j _ => f2 j
  rw [Finset.card_univ, nsmul_eq_mul] at f4 f5
  rw [← hn] at f4
  rw [← Nat.card_eq_fintype_card, ← hn'] at f5
  obtain ⟨R₀, hR0, hR₀, hR⟩ : ∃ R₀, 0 ≤ R₀ ∧ pathMean e (fun t y => pathHessian he u s A φ U t y +
      ∑ i, c i • G i ρ t y) = R₀ ∧ R₀ ≤ pathMean e F + pathMean e F₀ :=
    ⟨_, pathMean_nonneg _, rfl, by linarith⟩
  simp only at e4
  rw [hR₀] at e4
  have f6 : C₄ / ρ * (pathMean e U + ‖c‖ + R₀) ≤ |C₄| * E := by
    rw [div_eq_mul_inv, mul_assoc, hE']
    refine mul_le_mul (le_abs_self _) (mul_le_mul_of_nonneg_left ?_ ht0.le) (by positivity)
      (abs_nonneg _)
    linarith [hF₀.pathMean_le]
  have f7 : Q * E ≤ θ * (pathMean e U + (‖c‖ + m₀) + pathMean e F) := by
    rw [hE', ← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    rw [← div_eq_mul_inv, div_le_iff₀ hρ0, ← div_le_iff₀' hθ0]
    exact hρQ
  have f8 : n * K₁ * (8 / l) ≤ 1 / 16 := by
    rw [mul_div_assoc', div_le_div_iff₀ (by linarith) (by norm_num)]
    linarith
  have f9 : n' * (C₀ * (1 / (16 * C₀) / (n' + 1))) ≤ 1 / 16 := by
    have h1 : n' * (C₀ * (1 / (16 * C₀) / (n' + 1))) = n' / (16 * (n' + 1)) := by field_simp
    rw [h1, div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  obtain ⟨h', hh', hh0⟩ : ∃ h', ∑ i, |∫ p : ℝ × Y, ⟪H i ρ p.1 p.2, U p.1 p.2⟫
      ∂(volume.prod (frameVolume e))| = h' ∧ 0 ≤ h' :=
    ⟨_, rfl, Finset.sum_nonneg fun _ _ => abs_nonneg _⟩
  rw [hh'] at e4 ⊢
  rw [hQ] at f7
  have g1 := mul_le_mul_of_nonneg_right f8 hU0
  have g2 := mul_le_mul_of_nonneg_right hαK hU0
  have g3 := mul_le_mul_of_nonneg_right f9 hU0
  have g4 := mul_le_mul_of_nonneg_right hα8 (add_nonneg (add_nonneg hU0 hc0) hR0)
  have g5 : 0 ≤ n * K₁ * pathMean e F := by positivity
  have g6 : 0 ≤ n * K₁ * h' := by positivity
  have g7 : 0 ≤ n' * |K₂| * pathMean e F := by positivity
  have g8 : 0 ≤ n' * |K₂| * h' := by positivity
  have g9 : 0 ≤ K * pathMean e F := by positivity
  have g10 : 0 ≤ K * h' := by positivity
  have g11 := mul_le_mul_of_nonneg_left hR hK
  have g12 := mul_le_mul_of_nonneg_right hθ1 (add_nonneg (add_nonneg hU0 hc0) hF0)
  have g13 := mul_le_mul_of_nonneg_right hθγ hm0
  have g14 : 0 ≤ K * pathMean e F₀ := by positivity
  have g15 : 0 ≤ θ * m₀ := by positivity
  linarith

end SeibergWitten.VortexEnd
