/-
Isotopies which follow the regular levels of a family of functions.
-/
import Canon.Lemmas.Manifold.LevelFamily.Basic
import Canon.Lemmas.Manifold.LevelFamily.Core
import Canon.Lemmas.Manifold.NormalisedField
import Canon.Lemmas.Manifold.SmoothFlow
import Canon.Lemmas.Knot.IsotopyFlow
import Mathlib.Geometry.Manifold.Diffeomorph
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# Following the regular levels of a family of functions

Let `H t`, `t ∈ ℝ`, be a smooth family of functions on a compact manifold with boundary and `C` a
closed set of values which, for `t ∈ [0, 1]`, are regular values taken only at interior points.
Then a smooth family of diffeomorphisms `ψ t`, starting at the identity and fixed near the
boundary, carries the levels of `H 0` at the values in `C` to those of `H t`, side by side.

On `ℝ × M` the time field is corrected by a vertical field on which the differential of `H` is
`1` near the levels, so that the result keeps `H` constant there; its flow, read at the times
`τ t`, is the family.

## Main results

* `Manifold.exists_diffeomorph_family_keeping_levels`: the family.
-/

open Set Filter Function Topology Bundle
open scoped Manifold ContDiff

noncomputable section

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H' : Type*} [TopologicalSpace H'] {I : ModelWithCorners ℝ E H'}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H' M] [IsManifold I ∞ M]

/-- A smooth cut-off of the line which is `1` on an interval and has compact support. -/
theorem exists_contDiff_one_on_Icc (a b : ℝ) :
    ∃ χ : ℝ → ℝ, ContDiff ℝ ∞ χ ∧ (∀ s ∈ Icc a b, χ s = 1) ∧
      (∀ s ∉ Icc (a - 1) (b + 1), χ s = 0) ∧ ∀ s, χ s ∈ Icc (0 : ℝ) 1 := by
  obtain ⟨f, h1, h0, hf⟩ := exists_contMDiffMap_one_nhds_of_subset_interior 𝓘(ℝ, ℝ) (n := (⊤ : ℕ∞))
    (s := Icc a b) (t := Icc (a - 1) (b + 1)) isClosed_Icc (by
      rw [interior_Icc]
      exact Icc_subset_Ioo (by linarith) (by linarith))
  exact ⟨f, f.contMDiff.contDiff, fun s hs => h1.self_of_nhdsSet s hs, h0, hf⟩

omit [FiniteDimensional ℝ E] in
/-- An integral curve of a field on the product with the line is constant in the manifold if it
starts outside a closed set outside which the field has no component along the manifold. -/
theorem snd_eq_of_isMIntegralCurve [T2Space M]
    {X : (p : ℝ × M) → TangentSpace (𝓘(ℝ, ℝ).prod I) p} {K : Set M} (hK : IsClosed K)
    (h0 : ∀ p : ℝ × M, p.2 ∉ K → (X p : ℝ × E).2 = 0) {γ : ℝ → ℝ × M}
    (hγ : IsMIntegralCurve γ X) {t₀ : ℝ} (ht₀ : (γ t₀).2 ∉ K) (t : ℝ) :
    (γ t).2 = (γ t₀).2 := by
  have hcl : IsClosed {t | (γ t).2 = (γ t₀).2} :=
    isClosed_eq (continuous_snd.comp hγ.continuous) continuous_const
  suffices h : IsOpen {t | (γ t).2 = (γ t₀).2} by
    exact (IsClopen.eq_univ ⟨hcl, h⟩ ⟨t₀, rfl⟩).ge (mem_univ t)
  refine isOpen_iff_mem_nhds.2 fun s hs => ?_
  have hev : ∀ᶠ u in 𝓝 s, (γ u).2 ∈ Kᶜ :=
    ((continuous_snd.comp hγ.continuous).continuousAt).eventually
      (hK.isOpen_compl.mem_nhds (show (γ s).2 ∈ Kᶜ from
        (show (γ s).2 = (γ t₀).2 from hs).symm ▸ ht₀))
  have hint : IsMIntegralCurveAt (fun u => (γ u).2) (0 : (x : M) → TangentSpace I x) s := by
    filter_upwards [hev] with u hu
    have h := (hasMFDerivAt_snd (I := 𝓘(ℝ, ℝ)) (I' := I) (γ u)).comp u (hγ u)
    refine h.congr_mfderiv (ContinuousLinearMap.ext_ring ?_)
    change ((1 : ℝ) • (X (γ u) : ℝ × E)).2 = (1 : ℝ) • (0 : E)
    rw [one_smul, smul_zero]
    exact h0 _ hu
  have hIM : IsManifold I 1 M := IsManifold.of_le (show (1 : ℕ∞ω) ≤ ∞ by simp)
  filter_upwards [eventually_eq_of_isMIntegralCurveAt_of_eventually_eq_zero hint
    (Eventually.of_forall fun _ => rfl)] with u hu
  exact hu.trans hs

/-- **Isotopies follow the regular levels of a family of functions.**  If `H` is a smooth family
of functions on a compact manifold and the values in the closed set `C` are, for the times of the
unit interval, taken only at interior points and are regular, then a smooth family of
diffeomorphisms, starting at the identity and fixed near the boundary, carries the levels and the
two sides of `H 0` at these values to those of `H t`. -/
theorem exists_diffeomorph_family_keeping_levels [T2Space M] [CompactSpace M] {H : ℝ → M → ℝ}
    (hH : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ (uncurry H)) {C : Set ℝ} (hC : IsClosed C)
    (hint : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x, H t x ∈ C → I.IsInteriorPoint x)
    (hreg : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x, H t x ∈ C → mfderiv I 𝓘(ℝ, ℝ) (H t) x ≠ 0) :
    ∃ ψ : ℝ → M ≃ₘ^∞⟮I, I⟯ M,
      ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ (fun q : ℝ × M => ψ q.1 q.2) ∧
      (∀ x, ψ 0 x = x) ∧
      (∃ V : Set M, IsOpen V ∧ I.boundary M ⊆ V ∧ ∀ t, ∀ x ∈ V, ψ t x = x) ∧
      ∀ t ∈ Icc (0 : ℝ) 1, ∀ c ∈ C, ∀ x,
        (H t (ψ t x) = c ↔ H 0 x = c) ∧ (H t (ψ t x) ≤ c ↔ H 0 x ≤ c) ∧
          (c ≤ H t (ψ t x) ↔ c ≤ H 0 x) := by
  set J := 𝓘(ℝ, ℝ).prod I
  have hIint : IsOpen (I.interior M) := I.isOpen_interior (n := ∞) (by simp)
  -- a compact set of interior points around the levels
  set L : Set (ℝ × M) := (Icc (0 : ℝ) 1 ×ˢ univ) ∩ uncurry H ⁻¹' C
  have hL : IsCompact L :=
    (isCompact_Icc.prod isCompact_univ).inter_right (hC.preimage hH.continuous)
  obtain ⟨K₀, hK₀, hLK₀, hK₀int⟩ := exists_compact_between (hL.image continuous_snd) hIint
    (by rintro _ ⟨p, hp, rfl⟩; exact hint p.1 hp.1.1 p.2 hp.2)
  obtain ⟨K₁, hK₁, hK₀K₁, hK₁int⟩ := exists_compact_between hK₀ hIint hK₀int
  -- where a vertical field raises `H` at unit speed
  set G : Set (ℝ × M) := interior {p | p.2 ∈ interior K₀} ∩
    interior {p | ∃ U : Set (ℝ × M), IsOpen U ∧ p ∈ U ∧
      ∃ Z : (q : ℝ × M) → TangentSpace J q,
        ContMDiffOn J J.tangent ∞ (fun q => (⟨q, Z q⟩ : TangentBundle J (ℝ × M))) U ∧
        ∀ q ∈ U, (Z q : ℝ × E).1 = 0 ∧ mfderiv J 𝓘(ℝ, ℝ) (uncurry H) q (Z q) = 1}
  have hG : IsOpen G := isOpen_interior.inter isOpen_interior
  have hLG : L ⊆ G := by
    intro p hp
    have hpK : p.2 ∈ interior K₀ := hLK₀ ⟨p, hp, rfl⟩
    refine ⟨mem_interior_iff_mem_nhds.2
      ((isOpen_interior.preimage continuous_snd).mem_nhds hpK), ?_⟩
    obtain ⟨U₀, hU₀, Z₀, hZ₀, hZ₀1⟩ := exists_local_field_mfderiv_eq_one
      (f := H p.1) (hH.comp (contMDiff_const.prodMk contMDiff_id)) (hreg p.1 hp.1.1 p.2 hp.2)
    set U₁ : Set (ℝ × M) := univ ×ˢ interior U₀
    let Z₁ : (q : ℝ × M) → TangentSpace J q := fun q => ((0 : ℝ), Z₀ q.2)
    have hZ₁ : ContMDiffOn J J.tangent ∞
        (fun q => (⟨q, Z₁ q⟩ : TangentBundle J (ℝ × M))) U₁ :=
      contMDiffOn_verticalField (hZ₀.mono interior_subset)
    set g : ℝ × M → ℝ := fun q => mfderiv J 𝓘(ℝ, ℝ) (uncurry H) q (Z₁ q)
    have hg : ContMDiffOn J 𝓘(ℝ, ℝ) ∞ g U₁ := contMDiffOn_mfderiv_apply_field hH hZ₁
    have hU₁ : IsOpen U₁ := isOpen_univ.prod isOpen_interior
    have hp1 : p ∈ U₁ := ⟨mem_univ _, mem_interior_iff_mem_nhds.2 hU₀⟩
    have hgp : g p = 1 := by
      refine (mfderiv_prod_eq_add_apply ((hH p).mdifferentiableAt (by simp))).trans ?_
      refine (congrArg (· + _) (map_zero _)).trans ((zero_add _).trans ?_)
      exact hZ₀1 p.2 (mem_of_mem_nhds hU₀)
    set U : Set (ℝ × M) := U₁ ∩ g ⁻¹' {0}ᶜ
    have hU : IsOpen U := hg.continuousOn.isOpen_inter_preimage hU₁ isOpen_compl_singleton
    have hpU : p ∈ U := ⟨hp1, by simp [hgp]⟩
    have hmem : ∀ q ∈ U, ((g q)⁻¹ • Z₁ q : ℝ × E).1 = 0 ∧
        mfderiv J 𝓘(ℝ, ℝ) (uncurry H) q ((g q)⁻¹ • Z₁ q) = 1 := fun q hq => by
      refine ⟨mul_zero _, ?_⟩
      rw [map_smul]
      exact inv_mul_cancel₀ hq.2
    refine mem_interior.2 ⟨U, fun q hq => ⟨U, hU, hq, fun q => (g q)⁻¹ • Z₁ q, ?_, hmem⟩, hU, hpU⟩
    exact ((hg.mono inter_subset_left).inv₀ fun q hq => hq.2).smul_section
      (hZ₁.mono inter_subset_left)
  obtain ⟨B, hB, hLB, hBG⟩ := exists_compact_between hL hG hLG
  -- the vertical field
  obtain ⟨Z, hZ⟩ := exists_contMDiffSection_forall_mem_convex_of_local J
    (TangentSpace J) (n := (⊤ : ℕ∞))
    (fun p : ℝ × M => {v : TangentSpace J p | (v : ℝ × E).1 = 0 ∧
      (p ∈ B → mfderiv J 𝓘(ℝ, ℝ) (uncurry H) p v = 1) ∧
      (p.2 ∉ interior K₀ → (v : ℝ × E).2 = 0)})
    (fun p v hv w hw a b _ _ hab => ⟨by
        show a * (v : ℝ × E).1 + b * (w : ℝ × E).1 = 0
        rw [hv.1, hw.1]; ring, fun hp => by
        rw [map_add, map_smul, map_smul, hv.2.1 hp, hw.2.1 hp]
        show a * 1 + b * 1 = (1 : ℝ)
        linarith, fun hp => by
        show a • (v : ℝ × E).2 + b • (w : ℝ × E).2 = 0
        rw [hv.2.2 hp, hw.2.2 hp, smul_zero, smul_zero, add_zero]⟩)
    (by
      intro p
      by_cases hp : p ∈ B
      · obtain ⟨hpK, hpZ⟩ := hBG hp
        obtain ⟨U, hU, hpU, Z₀, hZ₀, hZ₀1⟩ := interior_subset hpZ
        refine ⟨U ∩ {q | q.2 ∈ interior K₀}, inter_mem (hU.mem_nhds hpU)
          ((isOpen_interior.preimage continuous_snd).mem_nhds (interior_subset hpK :)), Z₀,
          hZ₀.mono inter_subset_left, fun q hq => ⟨(hZ₀1 q hq.1).1, fun _ => (hZ₀1 q hq.1).2,
            fun h => absurd hq.2 h⟩⟩
      · refine ⟨Bᶜ, hB.isClosed.isOpen_compl.mem_nhds hp, fun _ => 0,
          (Bundle.contMDiff_zeroSection ℝ (TangentSpace J (M := ℝ × M))).contMDiffOn,
          fun q hq => ⟨rfl, fun h => absurd h hq, fun _ => rfl⟩⟩)
  -- the field with support in a compact set of interior points
  obtain ⟨χ, hχ, hχ1, hχ0, hχI⟩ := exists_contDiff_one_on_Icc (-3) 4
  obtain ⟨ρ, hρ1, hρ0, -⟩ := exists_contMDiffMap_one_nhds_of_subset_interior I (n := (⊤ : ℕ∞))
    hK₀.isClosed hK₀K₁
  let T : (p : ℝ × M) → TangentSpace J p := fun p => (χ p.1 * ρ p.2) • ((1 : ℝ), (0 : E))
  let d : ℝ × M → ℝ := fun p => mfderiv J 𝓘(ℝ, ℝ) (uncurry H) p (T p)
  let X : (p : ℝ × M) → TangentSpace J p := fun p => T p - d p • Z p
  have hT : ContMDiff J J.tangent ∞ (fun p => (⟨p, T p⟩ : TangentBundle J (ℝ × M))) :=
    ContMDiff.smul_section ((hχ.contMDiff.comp contMDiff_fst).mul
      (ρ.contMDiff.comp contMDiff_snd)) contMDiff_timeField
  have hd : ContMDiff J 𝓘(ℝ, ℝ) ∞ d :=
    contMDiffOn_univ.1 (contMDiffOn_mfderiv_apply_field hH hT.contMDiffOn)
  have hX : ContMDiff J J.tangent ∞ (fun p => (⟨p, X p⟩ : TangentBundle J (ℝ × M))) :=
    hT.sub_section (hd.smul_section Z.contMDiff)
  have hX0 : ∀ p, p ∉ Icc (-4 : ℝ) 5 ×ˢ K₁ → X p = 0 := by
    intro p hp
    have h0 : χ p.1 * ρ p.2 = 0 := by
      rw [mem_prod, not_and_or] at hp
      rcases hp with hp | hp
      · rw [hχ0 _ (by norm_num; exact fun h => not_le.1 fun h' => hp ⟨h, h'⟩), zero_mul]
      · rw [hρ0 _ hp, mul_zero]
    have hT0 : T p = 0 := by simp only [T, h0, zero_smul]; rfl
    simp only [X, d, hT0, map_zero, zero_sub, neg_eq_zero]
    exact zero_smul ℝ _
  have hX1 : ∀ p : ℝ × M, (X p : ℝ × E).1 = χ p.1 * ρ p.2 := fun p => by
    show χ p.1 * ρ p.2 * 1 - d p * (Z p : ℝ × E).1 = _
    rw [(hZ p).1]; ring
  have hX2 : ∀ p : ℝ × M, p.2 ∉ K₀ → (X p : ℝ × E).2 = 0 := fun p hp => by
    show (χ p.1 * ρ p.2) • (0 : E) - d p • (Z p : ℝ × E).2 = 0
    rw [(hZ p).2.2 fun h => hp (interior_subset h), smul_zero, smul_zero, sub_zero]
  have hXH : ∀ p ∈ B, mfderiv J 𝓘(ℝ, ℝ) (uncurry H) p (X p) = 0 := fun p hp => by
    simp only [X, map_sub, map_smul, (hZ p).2.1 hp]
    show d p - d p * (1 : ℝ) = 0
    ring
  obtain ⟨Θ, hΘ, hΘ0, hΘc, hΘadd, -, -, -⟩ := exists_contMDiff_flow hX
    (K := Icc (-4 : ℝ) 5 ×ˢ K₁) (isCompact_Icc.prod hK₁)
    (fun p hp => by
      show p ∈ J.interior (ℝ × M)
      rw [ModelWithCorners.interior_prod]
      exact ⟨BoundarylessManifold.isInteriorPoint, hK₁int hp.2⟩) hX0
  -- points outside `K₀` stay, the others move at unit speed in time
  have hstay : ∀ p : ℝ × M, p.2 ∉ K₀ → ∀ r, (Θ r p).2 = p.2 := fun p hp r => by
    have := snd_eq_of_isMIntegralCurve hK₀.isClosed hX2 (hΘc p) (t₀ := 0)
      (by simpa [hΘ0] using hp) r
    simpa [hΘ0] using this
  have hkeep : ∀ p : ℝ × M, p.2 ∈ K₀ → ∀ r, (Θ r p).2 ∈ K₀ := fun p hp r => by
    by_contra h
    have := snd_eq_of_isMIntegralCurve hK₀.isClosed hX2 (hΘc p) (t₀ := r) h 0
    simp only [hΘ0] at this
    exact h (this ▸ hp)
  have hfst : ∀ p : ℝ × M, p.2 ∈ K₀ → ∀ r, p.1 ∈ Icc (-3 : ℝ) 4 → p.1 + r ∈ Icc (-3 : ℝ) 4 →
      (Θ r p).1 = p.1 + r := by
    intro p hp r h0 hr
    have hu : ∀ t, HasDerivAt (fun t => (Θ t p).1) (χ ((Θ t p).1) * 1) t := fun t => by
      have := IsotopyFlow.hasDerivAt_fst_of_isMIntegralCurve (hΘc p) t
      rw [hX1, show ρ (Θ t p).2 = 1 from hρ1.self_of_nhdsSet _ (hkeep p hp t)] at this
      exact this
    simp only [mul_one] at hu
    have := eq_add_of_hasDerivAt_comp hu (fun y => (hχI y).1) (fun y => (hχI y).2) hχ1 (r := r)
      (by simpa [hΘ0] using h0)
      (by simpa [hΘ0] using hr)
    simpa [hΘ0] using this
  -- the times
  obtain ⟨κ, hκ, hκ1, hκ0, hκI⟩ := exists_contDiff_one_on_Icc 0 1
  set τ : ℝ → ℝ := fun t => κ t * t
  have hτ : ContDiff ℝ ∞ τ := hκ.mul contDiff_id
  have hτI : ∀ t, τ t ∈ Icc (-3 : ℝ) 4 := fun t => by
    by_cases ht : t ∈ Icc (-1 : ℝ) 2
    · obtain ⟨h0, h1⟩ := hκI t
      simp only [τ]
      constructor <;> nlinarith [ht.1, ht.2]
    · simp only [τ, hκ0 t (by norm_num; simpa [mem_Icc] using ht)]
      norm_num
  have hinv : ∀ r, r ∈ Icc (-3 : ℝ) 4 → ∀ x,
      (Θ (-r) (r, (Θ r (0, x)).2)).2 = x ∧ (Θ r (0, (Θ (-r) (r, x)).2)).2 = x := by
    intro r hr x
    by_cases hx : x ∈ K₀
    · have h1 : Θ r (0, x) = (r, (Θ r (0, x)).2) :=
        Prod.ext (by simpa using hfst (0, x) hx r (by norm_num) (by simpa using hr)) rfl
      have h2 : Θ (-r) (r, x) = (0, (Θ (-r) (r, x)).2) :=
        Prod.ext (by simpa using hfst (r, x) hx (-r) hr (by norm_num)) rfl
      constructor
      · rw [← h1, ← hΘadd, neg_add_cancel, hΘ0]
      · rw [← h2, ← hΘadd, add_neg_cancel, hΘ0]
    · constructor
      · rw [hstay (0, x) hx r, hstay (r, x) hx (-r)]
      · rw [hstay (r, x) hx (-r), hstay (0, x) hx r]
  have hs1 : ∀ t, ContMDiff I I ∞ fun x => (Θ (τ t) (0, x)).2 := fun t =>
    contMDiff_snd.comp (hΘ.comp (contMDiff_const.prodMk (contMDiff_const.prodMk contMDiff_id)))
  have hs2 : ∀ t, ContMDiff I I ∞ fun x => (Θ (-τ t) (τ t, x)).2 := fun t =>
    contMDiff_snd.comp (hΘ.comp (contMDiff_const.prodMk (contMDiff_const.prodMk contMDiff_id)))
  let ψ : ℝ → M ≃ₘ^∞⟮I, I⟯ M := fun t =>
    { toFun := fun x => (Θ (τ t) (0, x)).2
      invFun := fun x => (Θ (-τ t) (τ t, x)).2
      left_inv := fun x => (hinv _ (hτI t) x).1
      right_inv := fun x => (hinv _ (hτI t) x).2
      contMDiff_toFun := hs1 t
      contMDiff_invFun := hs2 t }
  refine ⟨ψ, ?_, fun x => ?_,
    ⟨K₀ᶜ, hK₀.isClosed.isOpen_compl, fun x hx hxK => ?_, fun t x hx => ?_⟩,
    fun t ht c hc x => ?_⟩
  · exact contMDiff_snd.comp (hΘ.comp ((hτ.contMDiff.comp contMDiff_fst).prodMk
      (contMDiff_const.prodMk contMDiff_snd)))
  · show (Θ (τ 0) (0, x)).2 = x
    simp [τ, hΘ0]
  · exact ((I.isInteriorPoint_iff_not_isBoundaryPoint x).1 (hK₀int hxK)) hx
  · exact hstay (0, x) hx _
  set v : ℝ → ℝ := fun s => uncurry H (s, (Θ s (0, x)).2) with hvdef
  have hvc : Continuous v :=
    hH.continuous.comp (continuous_id.prodMk (continuous_snd.comp (hΘc (0, x)).continuous))
  have hψv : ∀ s ∈ Icc (0 : ℝ) 1, H s (ψ s x) = v s := fun s hs => by
    show H s (Θ (τ s) (0, x)).2 = _
    simp only [τ, hκ1 s hs, one_mul]
    rfl
  have h00 : v 0 = H 0 x := by simp [hvdef, hΘ0]
  -- a level in `C` once met is never left
  have heq : ∀ a ∈ Icc (0 : ℝ) 1, ∀ b ∈ Icc (0 : ℝ) 1, v a = c → v b = c := by
    intro a ha b hb hva
    by_cases hx : x ∈ K₀
    · let S : Set (Icc (0 : ℝ) 1) := {s | v s = c}
      have hSc : IsClosed S := isClosed_eq (hvc.comp continuous_subtype_val) continuous_const
      have hSo : IsOpen S := by
        refine isOpen_iff_mem_nhds.2 fun s hs => ?_
        set u : ℝ → ℝ := fun r => uncurry H (Θ r (0, x))
        have hΘs : ∀ r ∈ Icc (0 : ℝ) 1, Θ r (0, x) = (r, (Θ r (0, x)).2) := fun r hr =>
          Prod.ext ((hfst (0, x) hx r (by norm_num)
            (by constructor <;> simp <;> linarith [hr.1, hr.2])).trans (zero_add r)) rfl
        have huv : ∀ r ∈ Icc (0 : ℝ) 1, u r = v r := fun r hr => congrArg (uncurry H) (hΘs r hr)
        have hu : ∀ r, HasDerivAt u (mfderiv J 𝓘(ℝ, ℝ) (uncurry H) (Θ r (0, x))
            (X (Θ r (0, x)))) r := fun r =>
          hasDerivAt_comp_of_hasMFDerivAt ((hH _).mdifferentiableAt (by simp)) (hΘc (0, x) r)
        have hsB : Θ (s : ℝ) (0, x) ∈ interior B := by
          refine hLB ⟨?_, ?_⟩
          · rw [hΘs _ s.2]; exact ⟨s.2, mem_univ _⟩
          · show u s ∈ C
            rw [huv _ s.2, show v s = c from hs]
            exact hc
        have hev : ∀ᶠ r in 𝓝 (s : ℝ), Θ r (0, x) ∈ interior B :=
          (hΘc (0, x)).continuous.continuousAt.eventually (isOpen_interior.mem_nhds hsB)
        obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff_ball.1 hev
        have hd : ∀ r ∈ Metric.ball (s : ℝ) ε, HasDerivAt u 0 r := fun r hr => by
          exact (hu r).congr_deriv (hXH _ (interior_subset (hball r hr)))
        refine Filter.mem_of_superset (continuous_subtype_val.continuousAt.preimage_mem_nhds
          (Metric.ball_mem_nhds (s : ℝ) hε)) fun r hr => ?_
        show v r = c
        rw [← huv _ r.2, ← show v s = c from hs, ← huv _ s.2]
        exact (convex_ball (s : ℝ) ε).is_const_of_fderivWithin_eq_zero
          (fun t ht => (hd t ht).differentiableAt.differentiableWithinAt)
          (fun t ht => by
            rw [fderivWithin_of_isOpen Metric.isOpen_ball ht, (hd t ht).hasFDerivAt.fderiv]
            simp) hr (Metric.mem_ball_self hε)
      exact ((IsClopen.eq_univ ⟨hSc, hSo⟩ ⟨⟨a, ha⟩, hva⟩).ge (mem_univ ⟨b, hb⟩) :)
    · refine absurd (interior_subset (hLK₀ ⟨(a, x), ⟨⟨ha, mem_univ _⟩, ?_⟩, rfl⟩)) hx
      show H a x ∈ C
      rw [show H a x = c by simpa [hvdef, hstay (0, x) hx a] using hva]
      exact hc
  have h0m : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := by norm_num
  have key : ∀ a ∈ Icc (0 : ℝ) 1, ∀ b ∈ Icc (0 : ℝ) 1,
      (v a ≤ c → v b ≤ c) ∧ (c ≤ v a → c ≤ v b) := by
    intro a ha b hb
    constructor <;> intro h <;> by_contra hcon <;> (
      obtain ⟨r, hr, hvr⟩ := intermediate_value_uIcc hvc.continuousOn
        (show c ∈ uIcc (v a) (v b) by
          rcases le_total (v a) (v b) with h' | h' <;> simp [uIcc_of_le, uIcc_of_ge, h'] <;>
            constructor <;> linarith [not_le.1 hcon])
      linarith [not_le.1 hcon, heq r (uIcc_subset_Icc ha hb hr) b hb hvr])
  rw [hψv t ht, ← h00]
  exact ⟨⟨heq t ht 0 h0m, heq 0 h0m t ht⟩, ⟨(key t ht 0 h0m).1, (key 0 h0m t ht).1⟩,
    ⟨(key t ht 0 h0m).2, (key 0 h0m t ht).2⟩⟩

end Manifold
