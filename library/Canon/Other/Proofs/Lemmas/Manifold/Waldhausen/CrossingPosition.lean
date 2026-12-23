import Canon.Other.Proofs.Lemmas.Manifold.Waldhausen.BandShift
import Canon.Other.Proofs.Lemmas.Manifold.Waldhausen.CrossingBand
import Canon.Other.Proofs.Lemmas.Manifold.Waldhausen.CrossingEdge

/-!
# A surface and its image in crossing position

Let a homeomorphism be smooth with smooth local inverses in the interior and the identity near the
boundary. Then a surface, slid along a band by a small multiple of a function that changes sign at
a low height in a collar, crosses the image of the surface in curves, and near that height the side is read
off the sum of the coordinates of the tube.

## Main results

* `Canon.exists_crossing_position`
-/

noncomputable section

open Set Filter Function Topology
open scoped Manifold ContDiff unitInterval

namespace Canon

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]

/-- A function that is another less a constant near a point has the same differential there. -/
private theorem mfderiv_eq_of_eventuallyEq_sub {u v : M → ℝ} {x : M} {K : ℝ}
    (hu : MDifferentiableAt (𝓡∂ 3) 𝓘(ℝ, ℝ) u x) (h : v =ᶠ[𝓝 x] fun y => u y - K) (w : E3) :
    (show ℝ from mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) v x w) = mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) u x w := by
  have h1 := ((hasFDerivAt_id (u x)).sub_const K).hasMFDerivAt.comp x hu.hasMFDerivAt
  rw [(h1.congr_of_eventuallyEq h).mfderiv]
  rfl

variable [IsManifold (𝓡∂ 3) ∞ M]

/-- A surface has a motion, still where a height function vanishes and keeping its sign, after
which it crosses its image under a homeomorphism that is the identity near the boundary; the
crossing is at non-negative height, its points at height zero are open in it, and over these the
sign of the height is that of the sum of the coordinates. The common part has arcs. -/
theorem exists_crossing_position [T2Space M] [CompactSpace M] {S V₀ : Set M}
    (hS : IsSmoothTwoSidedSurface S) {f : M ≃ₜ M}
    (hfs : ∀ x ∉ (𝓡∂ 3).boundary M, IsLocalDiffeomorphAt (𝓡∂ 3) (𝓡∂ 3) ∞ f x)
    (hV₀ : IsOpen V₀) (hbV : manifoldBoundary 3 M ⊆ V₀) (hfV : EqOn f id V₀) :
    ∃ (c : manifoldBoundary 3 M × Ico (0 : ℝ) 1 → M) (ρ : M → M) (τ g : M → ℝ)
      (Φ : I → M → M) (φ : M ≃ₜ M),
      IsSurfaceCollar S c ρ τ ∧ (∀ z ∈ range c, f z = z) ∧ Continuous g ∧
      (∀ z ∉ range c, 0 < g z) ∧
      (∀ z ∈ range c, (g z = 0 ↔ τ z = 1 / 4) ∧ (0 < g z ↔ 1 / 4 < τ z)) ∧
      Continuous (fun p : I × M => Φ p.1 p.2) ∧ (∀ t, Bijective (Φ t)) ∧ (∀ x, Φ 0 x = x) ∧
      (∀ x, Φ 1 x = φ x) ∧ (∀ t x, g x = 0 → Φ t x = x) ∧
      (∀ t x, 0 ≤ g (Φ t x) ↔ 0 ≤ g x) ∧
      ∃ X : Crossing (φ '' S) (f '' S) (manifoldInterior 3 M),
        HasArcs ↥(φ '' S ∩ f '' S ∩ manifoldInterior 3 M) ∧
        IsOpen {p : (φ '' S ∩ f '' S ∩ manifoldInterior 3 M : Set M) | g p = 0} ∧
        ∀ p : (φ '' S ∩ f '' S ∩ manifoldInterior 3 M : Set M), 0 ≤ g p ∧
          ∀ α β, g p = 0 → (0 ≤ g (X.tube (p, α, β)) ↔ (0 : ℝ) ≤ (α : ℝ) + β) ∧
            (g (X.tube (p, α, β)) = 0 ↔ (α : ℝ) + β = 0) := by
  have : SecondCountableTopology (EuclideanHalfSpace 3) :=
    inferInstanceAs (SecondCountableTopology {p : EuclideanSpace ℝ (Fin 3) // 0 ≤ p 0})
  have : SecondCountableTopology M :=
    ChartedSpace.secondCountable_of_sigmaCompact (EuclideanHalfSpace 3) M
  obtain ⟨hScl, U, l, hU, hl, hSl, hreg⟩ := hS
  have hbd : manifoldBoundary 3 M = (𝓡∂ 3).boundary M := manifoldBoundary_eq_boundary
  obtain ⟨c, ρ, τ, hc, hcV, hτreg⟩ := exists_regularCollar hScl hU hl hSl hreg hV₀ hbV
  obtain ⟨g, hg, hg1, hgout, hgc⟩ := hc.exists_heightFunction
  have hfc : ∀ z ∈ range c, f z = z := fun z hz => hfV (hcV hz)
  have hg0c : ∀ z, g z ≤ 0 → z ∈ range c := fun z hz =>
    by_contra fun h => (hgout z h).not_ge hz
  have hτb : ∀ z ∈ manifoldBoundary 3 M, g z < 0 := fun z hz => by
    have hτ0 : τ z = 0 := by
      have := hc.height_apply (⟨z, hz⟩, ⟨0, by simp⟩)
      rwa [hc.apply_zero] at this
    rw [((hgc z ⟨_, hc.apply_zero ⟨z, hz⟩⟩).2.2 (by rw [hτ0]; norm_num)), hτ0]
    norm_num
  have hint : ∀ x, 0 ≤ g x → x ∈ manifoldInterior 3 M := fun x hx =>
    by_contra fun h => (hτb x h).not_ge hx
  have hind : ∀ x ∈ S, g x = 0 → ∃ v : E3, mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) l x v = (0 : ℝ) ∧
      mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) g x v ≠ (0 : ℝ) := fun x hx h0 => by
    have hxc := hg0c x h0.le
    obtain ⟨v, hv, hv'⟩ := hτreg x ⟨hx, hxc⟩ ((hgc x hxc).1.1 h0)
    refine ⟨v, hv, fun h => hv' ((mfderiv_eq_of_eventuallyEq_sub
      ((hc.smooth_height.contMDiffAt (hc.isOpenEmbedding.isOpen_range.mem_nhds hxc)
        ).mdifferentiableAt (by simp)) (K := 1 / 4) ?_ v).symm.trans h)⟩
    have hlt : ∀ᶠ y in 𝓝 x, τ y < 1 / 2 :=
      (hc.smooth_height.continuousOn.continuousAt
        (hc.isOpenEmbedding.isOpen_range.mem_nhds hxc)).eventually_lt_const
        (by rw [(hgc x hxc).1.1 h0]; norm_num)
    filter_upwards [hlt, hc.isOpenEmbedding.isOpen_range.mem_nhds hxc] with y hy hyc
    exact (hgc y hyc).2.2 hy.le
  obtain ⟨ε, r, k, Ω, hε, hk, hkU, hSk, hrs, hkv, hk0, -, hΩ, hSΩ, hrΩ, hsgn⟩ :=
    exists_signBand hScl hU hl hSl hreg hg (fun x _ h0 => hint x h0.ge) hind
  have hkro : IsOpen (range k) := hk.isOpen_range
  have hw : ContMDiffOn (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ (fun z => g (r z)) (range k) :=
    hg.comp_contMDiffOn hrs
  -- the image of the surface
  obtain ⟨hsym, hfsm⟩ := contMDiff_symm_of_eqOn hfs hV₀ (hbd ▸ hbV) hfV
  set V := f '' range k
  have hV : IsOpen V := f.isOpenMap _ hkro
  let b : M → ℝ := fun z => -l (f.symm z)
  have hb : ContMDiffOn (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ b V :=
    (hl.comp hsym.contMDiffOn fun z (hz : z ∈ V) => by
      obtain ⟨y, hy, rfl⟩ := hz
      simpa using hkU hy).neg
  have hT : {z ∈ V | b z = 0} = f '' S := by
    ext z
    constructor
    · rintro ⟨⟨y, hy, rfl⟩, h0⟩
      exact ⟨y, hSl ▸ ⟨hkU hy, by simpa [b] using h0⟩, rfl⟩
    · rintro ⟨y, hy, rfl⟩
      exact ⟨⟨y, hSk hy, rfl⟩, by simp [b, (hSl.subset hy).2]⟩
  have hbR : ∀ x ∈ {z ∈ V | b z = 0}, ∃ v : E3, (x ∈ (𝓡∂ 3).boundary M → v 0 = 0) ∧
      mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) b x v ≠ (0 : ℝ) := fun x hx => by
    obtain ⟨y, hy, rfl⟩ := hT.subset hx
    obtain ⟨v, hv0, hv⟩ := hreg y hy
    refine ⟨(mfderiv (𝓡∂ 3) (𝓡∂ 3) f y : E3 →L[ℝ] E3) v, fun hb' => ?_, fun h => ?_⟩
    · have hfy : f (f y) = f y := hfV (hbV (hbd ▸ hb'))
      have hyb : y ∈ (𝓡∂ 3).boundary M := f.injective hfy ▸ hb'
      have he : f =ᶠ[𝓝 y] id := eventuallyEq_of_mem (hV₀.mem_nhds (hbV (hbd ▸ hyb))) hfV
      rw [he.mfderiv_eq, mfderiv_id]
      exact hv0 hyb
    · have hbd' := ((hb.contMDiffAt (hV.mem_nhds hx.1)).mdifferentiableAt
        (by simp)).hasMFDerivAt.comp y ((hfsm y).mdifferentiableAt (by simp)).hasMFDerivAt
      have hld := ((hl.contMDiffAt (hU.mem_nhds (hSl.subset hy).1)).mdifferentiableAt
        (by simp)).hasMFDerivAt.neg
      rw [show b ∘ f = -l from funext fun z => by simp [b]] at hbd'
      have he := DFunLike.congr_fun (hasMFDerivAt_unique hbd' hld) v
      exact hv (neg_eq_zero.1 (he.symm.trans h))
  -- the slope and the motion
  obtain ⟨c₁, hc₁, hslope⟩ := exists_regular_slope hkro (hl.mono hkU) hw hV hb
    (show -ε / 4 < 0 by linarith)
  let a : M → ℝ := fun z => l z - c₁ * g (r z)
  have ha : ContMDiffOn (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ a (range k) :=
    (hl.mono hkU).sub (contMDiffOn_const.mul hw)
  let μ : S → ℝ := fun s => c₁ * g s / ε
  have hμ : ∀ s, |μ s| ≤ 1 / 4 := fun s => by
    rw [abs_div, abs_mul, abs_of_pos hε, div_le_iff₀ hε]
    have h1 : |c₁| ≤ ε / 4 := abs_le.2 ⟨by linarith [hc₁.1], by linarith [hc₁.2]⟩
    calc |c₁| * |g s| ≤ ε / 4 * 1 := mul_le_mul h1 (hg1 s) (abs_nonneg _) (by linarith)
      _ = 1 / 4 * ε := by ring
  have hμc : Continuous μ := (continuous_const.mul
    (hg.continuous.comp continuous_subtype_val)).div_const ε
  obtain ⟨Φ, hΦc, hΦb, hΦ0, hΦout, hΦk, hΦ1⟩ := exists_bandShift hScl hk hμc hμ
  let φ : M ≃ₜ M := (show Continuous (Equiv.ofBijective _ (hΦb 1)) from
    hΦc.comp (Continuous.prodMk_right 1)).homeoOfEquivCompactToT2
  have hΦ1φ : ∀ x, Φ 1 x = φ x := fun x => rfl
  have hS' : {z ∈ range k | a z = 0} = φ '' S := by
    ext z
    constructor
    · rintro ⟨⟨⟨s, t⟩, rfl⟩, h0⟩
      obtain ⟨h, he⟩ := hΦ1 s
      refine ⟨s, s.2, ?_⟩
      rw [← hΦ1φ, ← hk0 s, he]
      refine congrArg k (Prod.ext rfl (Subtype.ext ?_))
      simp only [a, (hkv s t).1, (hkv s t).2] at h0
      show c₁ * g s / ε = t
      rw [div_eq_iff hε.ne']
      linarith
    · rintro ⟨s, hs, rfl⟩
      obtain ⟨h, he⟩ := hΦ1 ⟨s, hs⟩
      rw [hk0] at he
      rw [← hΦ1φ, he]
      refine ⟨mem_range_self _, ?_⟩
      simp only [a, (hkv _ _).1, (hkv _ _).2, μ]
      field_simp
      ring
  -- zeros of the multiple, sign
  have hzero : ∀ x ∈ range k, a x = 0 → g (r x) = 0 → x ∈ S ∧ g x = 0 := fun x hx h0 hr0 =>
    ⟨hSl ▸ ⟨hkU hx, by simpa [a, hr0] using h0⟩, (hsgn x hx).1.2 hr0⟩
  have hder : ∀ x ∈ range k, x ∈ S → g x = 0 → ∀ v : E3,
      mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) l x v = (0 : ℝ) →
        (show ℝ from mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) a x v) =
          -(c₁ * show ℝ from mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) g x v) := fun x hx hxS h0 v hv => by
    have h1 := ((hl.contMDiffAt (hU.mem_nhds (hkU hx))).mdifferentiableAt
      (by simp)).hasMFDerivAt.sub (((hg x).mdifferentiableAt (by simp)).hasMFDerivAt.const_smul c₁)
    have he : a =ᶠ[𝓝 x] l - c₁ • g := by
      filter_upwards [(hkro.inter hΩ).mem_nhds ⟨hx, hSΩ ⟨hxS, h0⟩⟩] with y hy
      simp [a, hrΩ y hy]
    rw [(h1.congr_of_eventuallyEq he).mfderiv]
    show (show ℝ from mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) l x v) - c₁ * _ = _
    rw [show (show ℝ from mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) l x v) = 0 from hv, zero_sub]
    rfl
  have hnn : ∀ z ∈ {z ∈ range k | a z = 0} ∩ {z ∈ V | b z = 0}, 0 ≤ g z := fun z hz => by
    by_contra! hlt
    obtain ⟨y, hy, rfl⟩ := hT.subset hz.2
    have hfy : f y = y := f.injective (hfc _ (hg0c _ hlt.le))
    rw [hfy] at hz hlt
    have hr : r y = y := by
      have := (hkv ⟨y, hy⟩ ⟨0, by simp⟩).1
      rwa [hk0] at this
    have h0 := hz.1.2
    simp only [a, hr, (hSl.subset hy).2, zero_sub, neg_eq_zero, mul_eq_zero] at h0
    exact h0.elim hc₁.2.ne hlt.ne
  have hcl' : IsClosed {z ∈ range k | a z = 0} := by
    rw [hS']
    exact φ.isClosedMap _ hScl
  have hclT : IsClosed {z ∈ V | b z = 0} := by
    rw [hT]
    exact f.isClosedMap _ hScl
  set W := (range k ∩ Ω) ∩ (range c ∩ V)
  have hW : IsOpen W := (hkro.inter hΩ).inter (hc.isOpenEmbedding.isOpen_range.inter hV)
  have hWv : ∀ z ∈ W, a z + b z = -(c₁ * g z) := fun z hz => by
    simp only [a, b, hrΩ z hz.1, f.symm_apply_eq.2 (hfc z hz.2.1).symm]
    ring
  have hC₀ : IsClosed (g ⁻¹' {0}) := isClosed_singleton.preimage hg.continuous
  have hrw : ∀ z ∈ {z ∈ range k | a z = 0} ∩ {z ∈ V | b z = 0}, g z = 0 → z ∈ S ∧ z ∈ W :=
    fun z hz h0 => by
      obtain ⟨y, hy, rfl⟩ := hT.subset hz.2
      have hyc := hg0c _ h0.le
      have hfy : f y = y := f.injective (hfc _ hyc)
      rw [hfy] at hz h0 hyc ⊢
      exact ⟨hy, ⟨hz.1.1, hSΩ ⟨hy, h0⟩⟩, hyc, hz.2.1⟩
  have hinda : ∀ p ∈ {z ∈ range k | a z = 0} ∩ {z ∈ V | b z = 0} ∩ manifoldInterior 3 M,
      ∃ v : E3, mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) b p v = (0 : ℝ) ∧
        mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) a p v ≠ (0 : ℝ) := fun p hp => by
    by_cases hr0 : g (r p) = 0
    · obtain ⟨hpS, hp0⟩ := hzero p hp.1.1.1 hp.1.1.2 hr0
      obtain ⟨v, hv, hv'⟩ := hind p hpS hp0
      refine ⟨v, ?_, (hder p hp.1.1.1 hpS hp0 v hv).trans_ne
        (neg_ne_zero.2 (mul_ne_zero hc₁.2.ne hv'))⟩
      have he : b =ᶠ[𝓝 p] -l := by
        filter_upwards [hW.mem_nhds (hrw p hp.1 hp0).2] with y hy
        simp [b, f.symm_apply_eq.2 (hfc y hy.2.1).symm]
      rw [((((hl.contMDiffAt (hU.mem_nhds (hkU hp.1.1.1))).mdifferentiableAt
        (by simp)).hasMFDerivAt.neg).congr_of_eventuallyEq he).mfderiv]
      show -(show ℝ from mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) l p v) = 0
      exact neg_eq_zero.2 hv
    · exact (hslope p hp.1.1.1 hr0 (sub_eq_zero.1 hp.1.1.2)).2 hp.1.2.1 hp.1.2.2
        (fun h => absurd (hτb p (hbd ▸ h))
          (hnn p ⟨hp.1.1, hp.1.2⟩).not_gt) ((hbR p hp.1.2).imp fun v hv => hv.2)
  have harcs := hasArcs_transverse_inter hkro ha hV hb
    (fun p hp => (hbR p hp.1.2).imp fun v hv => hv.2) hinda
  obtain ⟨X, d, hd, hX⟩ := exists_crossing_of_transverse (C₀ := g ⁻¹' {0}) hkro ha hcl'
    (fun x hx => by
      by_cases hr0 : g (r x) = 0
      · obtain ⟨hxS, hx0⟩ := hzero x hx.1 hx.2 hr0
        obtain ⟨v, hv, hv'⟩ := hind x hxS hx0
        refine ⟨v, fun h => absurd (hτb x (hbd ▸ h)) hx0.not_lt, ?_⟩
        exact (hder x hx.1 hxS hx0 v hv).trans_ne (neg_ne_zero.2 (mul_ne_zero hc₁.2.ne hv'))
      · exact (hslope x hx.1 hr0 (sub_eq_zero.1 hx.2)).1)
    hV hb hclT hbR
    (by
      rw [inter_eq_left.2 fun z hz => hint z (hnn z hz)]
      exact (hcl'.inter hclT).isCompact)
    hW hC₀ (fun z hz => (hrw z hz.1.1 hz.2).2)
    hinda
  refine ⟨c, ρ, τ, g, Φ, φ, hc, hfc, hg.continuous, hgout, fun z hz => ⟨(hgc z hz).1,
    (hgc z hz).2.1⟩, hΦc, hΦb, hΦ0, hΦ1φ, fun t x hx => ?_, fun t x => ?_, ?_⟩
  · by_cases hxk : x ∈ range k
    · obtain ⟨⟨s, u⟩, rfl⟩ := hxk
      obtain ⟨u', hu', he⟩ := hΦk t s u
      rw [hu', he]
      have := (hsgn _ (mem_range_self (s, u))).1.1 hx
      rw [(hkv s u).1] at this
      simp [μ, this]
    · exact hΦout t x hxk
  · by_cases hxk : x ∈ range k
    · obtain ⟨⟨s, u⟩, rfl⟩ := hxk
      obtain ⟨u', hu', -⟩ := hΦk t s u
      obtain ⟨h1, h2⟩ := hsgn _ (mem_range_self (s, u))
      obtain ⟨h1', h2'⟩ := hsgn _ (mem_range_self (s, u'))
      rw [(hkv s u).1] at h1 h2
      rw [(hkv s u').1] at h1' h2'
      rw [hu', le_iff_lt_or_eq, le_iff_lt_or_eq, h2, h2', eq_comm, h1', eq_comm (a := (0 : ℝ)),
        h1]
    · rw [hΦout t x hxk]
  revert X harcs
  rw [hS', hT]
  intro harcs X hX
  have hmem : ∀ p : (φ '' S ∩ f '' S ∩ manifoldInterior 3 M : Set M),
      (p : M) ∈ {z ∈ range k | a z = 0} ∩ {z ∈ V | b z = 0} := fun p =>
    ⟨hS'.symm.subset p.2.1.1, hT.symm.subset p.2.1.2⟩
  refine ⟨X, harcs, ?_, fun p => ⟨hnn p (hmem p), fun α β h0 => ?_⟩⟩
  · rw [show {p : (φ '' S ∩ f '' S ∩ manifoldInterior 3 M : Set M) | g p = 0} =
      Subtype.val ⁻¹' W from ext fun p => ⟨fun h0 => (hrw p (hmem p) h0).2, fun hp => ?_⟩]
    · exact hW.preimage continuous_subtype_val
    · have h4 := hWv p hp
      rw [(hmem p).1.2, (hmem p).2.2, add_zero, eq_comm, neg_eq_zero, mul_eq_zero] at h4
      exact h4.resolve_left hc₁.2.ne
  obtain ⟨h1, h2, h3⟩ := hX p α β
  have h4 := hWv _ (h3 h0)
  rw [h1, h2, ← mul_add] at h4
  refine ⟨⟨fun h => ?_, fun h => ?_⟩, fun h => ?_, fun h => ?_⟩
  · nlinarith [hc₁.2]
  · nlinarith [hc₁.2]
  · rw [h, mul_zero, neg_zero] at h4
    exact (mul_eq_zero.1 h4).resolve_left hd.ne'
  · rw [h, mul_zero, eq_comm, neg_eq_zero] at h4
    exact (mul_eq_zero.1 h4).resolve_left hc₁.2.ne

end Canon

end
