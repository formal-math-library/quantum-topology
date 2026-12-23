import Canon.Other.Proofs.Lemmas.Analysis.MonotoneExtension
import Canon.Other.Proofs.Lemmas.Analysis.SmoothTransition
import Canon.Other.Proofs.Lemmas.Knot.Virtual.FaceLoop
import Canon.Other.Proofs.Lemmas.Knot.Virtual.SideChart

/-!
# Pushing the upper side of a bigon across it

When two edges with crossings of opposite signs bound a bigon, a strip along one of them has the
other strand going down across both of its ends. On a cellular link the other side, with two
short arms, is homotopic to a path in that strip beside the first edge, which runs between the
same ends and crosses nothing.

## Main definitions

* `Canon.SurfaceLink.IsBigonStrip`: the strip along one side of a bigon.

## Main results

* `Canon.SurfaceLink.IsGeneric.exists_isBigonStrip`;
* `Canon.exists_bigonPath`;
* `Canon.SurfaceLink.IsBigonStrip.intervalHomotopic_push`.
-/

noncomputable section

open Set Filter Function Metric Real
open scoped Manifold ContDiff Topology

namespace Canon

/-- A path from the foot of the left arm to the foot of the right one below a segment: it goes up
the left arm, crosses below the segment and goes down the right arm, at unit speed near both
ends. -/
theorem exists_bigonPath {ℓ η a₀ a₁ : ℝ} (hℓ : 0 < ℓ) (hη : 0 < η) (ha : a₀ ≤ a₁) :
    ∃ z : ℝ → ℝ × ℝ, ContDiff ℝ ∞ z ∧
      (∀ᶠ t in 𝓝 (a₀ - η), z t = (0, t - a₀)) ∧ (∀ᶠ t in 𝓝 (a₁ + η), z t = (ℓ, a₁ - t)) ∧
      MapsTo z (Icc (a₀ - η) (a₁ + η)) (Icc 0 ℓ ×ˢ Ico (-η) 0) ∧
      InjOn z (Icc (a₀ - η) (a₁ + η)) ∧
      ∀ t ∈ Icc (a₀ - η) (a₁ + η), deriv z t ≠ 0 ∧
        ((z t).1 ∈ Ioo 0 ℓ → 0 < deriv (fun s => (z s).1) t) := by
  set k := η / 4 with hk
  have hk0 : 0 < k := by positivity
  set f : ℝ → ℝ := fun t => (t - (a₀ - η / 2)) / k
  set g : ℝ → ℝ := fun t => 1 + (t - (a₁ + η / 2)) / k
  have hdf : ∀ t, deriv f t = 1 / k := fun t => by simp [f]
  have hdg : ∀ t, deriv g t = 1 / k := fun t => by simp [g]
  obtain ⟨τ, hτ, hτa, hτb, hτd⟩ := exists_increasing_germs (f := f) (g := g) (a := a₀ - η)
    (b := a₁ + η) (U := univ) (V := univ) (by linarith) isOpen_univ trivial
    (by apply ContDiff.contDiffOn; fun_prop) isOpen_univ trivial
    (by apply ContDiff.contDiffOn; fun_prop) (by rw [hdf]; positivity) (by rw [hdg]; positivity)
    (by
      have h1 : f (a₀ - η) < 0 := div_neg_of_neg_of_pos (by linarith) hk0
      have h2 : 0 < (a₁ + η - (a₁ + η / 2)) / k := div_pos (by linarith) hk0
      simp only [g]
      linarith)
  set U : ℝ → ℝ := fun t => ℓ * smoothTransition (τ t) with hU
  set V : ℝ → ℝ := fun t => -(η / 2) + k * (τ t - (2 * τ t - 1) * smoothTransition (τ t)) with hV
  have hσ : ContDiff ℝ ∞ smoothTransition := smoothTransition.contDiff
  have hmono : StrictMonoOn τ (Icc (a₀ - η) (a₁ + η)) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc _ _) hτ.continuous.continuousOn fun t ht => ?_
    rw [interior_Icc] at ht
    exact hτd t (Ioo_subset_Icc_self ht)
  have hτlo : τ (a₀ - η) = -2 := by
    rw [hτa.eq_of_nhds]; simp only [f, hk]; field_simp; ring
  have hτhi : τ (a₁ + η) = 3 := by
    rw [hτb.eq_of_nhds]; simp only [g, hk]; field_simp; ring
  have hτI : ∀ t ∈ Icc (a₀ - η) (a₁ + η), τ t ∈ Icc (-2) 3 := fun t ht =>
    ⟨hτlo ▸ hmono.monotoneOn ⟨le_rfl, by linarith⟩ ht ht.1,
      hτhi ▸ hmono.monotoneOn ht ⟨by linarith, le_rfl⟩ ht.2⟩
  have hσ0 : ∀ {x : ℝ}, smoothTransition x = 0 → x ≤ 0 := fun {x} h => by
    by_contra! hx
    exact (smoothTransition.pos_of_pos hx).ne' h
  have hσ1 : ∀ {x : ℝ}, smoothTransition x = 1 → 1 ≤ x := fun {x} h => by
    by_contra! hx
    exact (smoothTransition.lt_one_of_lt_one hx).ne h
  have hleft : ∀ t, τ t ≤ 0 → U t = 0 ∧ V t = -(η / 2) + k * τ t := fun t h => by
    simp [hU, hV, smoothTransition.zero_of_nonpos h]
  have hright : ∀ t, 1 ≤ τ t → U t = ℓ ∧ V t = -(η / 2) + k * (1 - τ t) := fun t h => by
    refine ⟨by simp [hU, smoothTransition.one_of_one_le h], ?_⟩
    simp only [hV, smoothTransition.one_of_one_le h]
    ring
  have hgl : ∀ᶠ t in 𝓝 (a₀ - η), (U t, V t) = ((0 : ℝ), t - a₀) := by
    filter_upwards [hτa, (hτ.continuous.tendsto' (a₀ - η) (-2) hτlo).eventually_lt_const
      (show (-2 : ℝ) < 0 by norm_num)] with t he hlt
    obtain ⟨h1, h2⟩ := hleft t hlt.le
    rw [h1, h2, he, Prod.mk.injEq]
    refine ⟨rfl, ?_⟩
    simp only [f]; field_simp; ring
  have hgr : ∀ᶠ t in 𝓝 (a₁ + η), (U t, V t) = (ℓ, a₁ - t) := by
    filter_upwards [hτb, (hτ.continuous.tendsto' (a₁ + η) 3 hτhi).eventually_const_lt
      (show (1 : ℝ) < 3 by norm_num)] with t he hlt
    obtain ⟨h1, h2⟩ := hright t hlt.le
    rw [h1, h2, he, Prod.mk.injEq]
    refine ⟨rfl, ?_⟩
    simp only [g]; field_simp; ring
  refine ⟨fun t => (U t, V t), by simp only [hU, hV]; fun_prop, hgl, hgr, fun t ht => ?_, ?_,
    fun t ht => ?_⟩
  · obtain ⟨h1, h2⟩ := hτI t ht
    have hs := smoothTransition.nonneg (τ t)
    have hs' := smoothTransition.le_one (τ t)
    refine ⟨⟨mul_nonneg hℓ.le hs, mul_le_of_le_one_right hℓ.le hs'⟩, ?_⟩
    show V t ∈ Ico (-η) 0
    rcases le_total (τ t) 0 with h | h
    · rw [(hleft t h).2]
      constructor <;> nlinarith
    rcases le_total 1 (τ t) with h' | h'
    · rw [(hright t h').2]
      constructor <;> nlinarith
    · have hlo : 0 ≤ τ t - (2 * τ t - 1) * smoothTransition (τ t) := by
        nlinarith [mul_nonneg h (sub_nonneg.2 hs'), mul_nonneg (sub_nonneg.2 h') hs]
      have hhi : τ t - (2 * τ t - 1) * smoothTransition (τ t) ≤ 1 := by
        nlinarith [mul_le_mul_of_nonneg_right h' (sub_nonneg.2 hs'),
          mul_le_mul_of_nonneg_right (show 1 - τ t ≤ 1 by linarith) hs]
      simp only [hV]
      constructor <;> nlinarith
  · intro t ht u hu he
    obtain ⟨e1, e2⟩ := Prod.ext_iff.1 he
    refine hmono.injOn ht hu ?_
    have e1' : smoothTransition (τ t) = smoothTransition (τ u) := mul_left_cancel₀ hℓ.ne' e1
    rcases le_or_gt (τ t) 0 with h | h
    · have h' : τ u ≤ 0 := hσ0 (e1'.symm.trans (smoothTransition.zero_of_nonpos h))
      simp only [(hleft t h).2, (hleft u h').2] at e2
      exact mul_left_cancel₀ hk0.ne' (add_left_cancel e2)
    rcases le_or_gt 1 (τ t) with h' | h'
    · have h'' : 1 ≤ τ u := hσ1 (e1'.symm.trans (smoothTransition.one_of_one_le h'))
      simp only [(hright t h').2, (hright u h'').2] at e2
      linarith [mul_left_cancel₀ hk0.ne' (add_left_cancel e2)]
    · have hu0 : 0 < τ u := by
        by_contra! hc
        exact h.not_ge (hσ0 (e1'.trans (smoothTransition.zero_of_nonpos hc)))
      have hu1 : τ u < 1 := by
        by_contra! hc
        exact h'.not_ge (hσ1 (e1'.trans (smoothTransition.one_of_one_le hc)))
      exact smoothTransition_strictMonoOn.injOn ⟨h.le, h'.le⟩ ⟨hu0.le, hu1.le⟩ e1'
  · have dτ : HasDerivAt τ (deriv τ t) t := (hτ.differentiable (by simp) t).hasDerivAt
    have dσ : HasDerivAt (fun s => smoothTransition (τ s))
        (deriv smoothTransition (τ t) * deriv τ t) t :=
      ((hσ.differentiable (by simp) (τ t)).hasDerivAt).comp t dτ
    have dU : HasDerivAt U (ℓ * (deriv smoothTransition (τ t) * deriv τ t)) t := dσ.const_mul ℓ
    have dV : HasDerivAt V (k * (deriv τ t - (2 * deriv τ t * smoothTransition (τ t) +
        (2 * τ t - 1) * (deriv smoothTransition (τ t) * deriv τ t)))) t :=
      ((dτ.sub (((dτ.const_mul 2).sub_const 1).mul dσ)).const_mul k).const_add (-(η / 2))
    have hpos := hτd t ht
    refine ⟨fun h0 => ?_, fun hin => ?_⟩
    · rw [(dU.prodMk dV).deriv, Prod.mk_eq_zero] at h0
      obtain ⟨e1, e2⟩ := h0
      rcases le_or_gt (τ t) 0 with h | h
      · rw [smoothTransition.zero_of_nonpos h, deriv_smoothTransition_eq_zero (.inl h)] at e2
        nlinarith
      rcases le_or_gt 1 (τ t) with h' | h'
      · rw [smoothTransition.one_of_one_le h', deriv_smoothTransition_eq_zero (.inr h')] at e2
        nlinarith
      · exact (mul_pos hℓ (mul_pos (deriv_smoothTransition_pos h h') hpos)).ne' e1
    · have hσ0' : 0 < τ t := by
        by_contra! hc
        simp [(hleft t hc).1] at hin
      have hσ1' : τ t < 1 := by
        by_contra! hc
        simp [(hright t hc).1] at hin
      rw [dU.deriv]
      exact mul_pos hℓ (mul_pos (deriv_smoothTransition_pos hσ0' hσ1') hpos)

namespace SurfaceLink

variable {S : ClosedOrientedManifold 2} {L : SurfaceLink S}

/-- A strip along the side that leaves `b₀` in the direction `δ` of a bigon whose other side runs
forwards from `a₀` for the time `g`: this other side goes down across the ends of the strip. -/
structure IsBigonStrip (L : SurfaceLink S) (i : Fin L.numComponents) (a₀ g : ℝ)
    (j : Fin L.numComponents) (b₀ δ ℓ : ℝ) (c : ℝ × ℝ → S.carrier) (r : ℝ) : Prop where
  pos : 0 < r
  two_mul_lt : 2 * r < ℓ
  smoothOn : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ c (edgeRect ℓ r)
  bijective : ∀ z ∈ edgeRect ℓ r, Bijective (differential 𝓘(ℝ, ℝ × ℝ) (𝓡 2) c z)
  injOn : InjOn c (edgeRect ℓ r)
  axis : ∀ u ∈ Ioo (-r) (ℓ + r), c (u, 0) = L.shadow j (b₀ + δ * u)
  left : ∀ v, |v| < r → c (0, v) = L.shadow i (a₀ + v)
  right : ∀ v, |v| < r → c (ℓ, v) = L.shadow i (a₀ + g - v)
  eq_shadow : ∀ z ∈ edgeRect ℓ r, ∀ x, L.shadow x.1 x.2 = c z →
    (z.2 = 0 ∧ SameParam x (j, b₀ + δ * z.1)) ∨ (z.1 = 0 ∧ SameParam x (i, a₀ + z.2)) ∨
      (z.1 = ℓ ∧ SameParam x (i, a₀ + g - z.2))

/-- Two sides of a bigon with crossings of opposite signs have a strip along the second, and on a
cellular link they are homotopic in every set that holds both and the regions. -/
theorem IsGeneric.exists_isBigonStrip (hL : L.IsGeneric) (hc : L.IsCellular)
    {i j : Fin L.numComponents} {a₀ g b₀ δ ℓ : ℝ} (hg : 0 < g) (hg1 : g ≤ 1) (hℓ : 0 < ℓ)
    (hℓ1 : ℓ ≤ 1) (hδ : δ = 1 ∨ δ = -1) (h₀ : L.shadow j b₀ = L.shadow i a₀)
    (h₁ : L.shadow j (b₀ + δ * ℓ) = L.shadow i (a₀ + g)) (hne₀ : ¬SameParam (j, b₀) (i, a₀))
    (hne₁ : ¬SameParam (j, b₀ + δ * ℓ) (i, a₀ + g))
    (hdist : L.shadow i a₀ ≠ L.shadow i (a₀ + g))
    (hnoα : ∀ u ∈ Ioo 0 g, ¬L.IsDoublePoint (i, a₀ + u))
    (hnoβ : ∀ u ∈ Ioo 0 ℓ, ¬L.IsDoublePoint (j, b₀ + δ * u))
    (hsign : IsPositiveFrame (S.orientation.orient (L.shadow j b₀))
        (planeFrame (L.shadowVelocity j b₀) (L.shadowVelocity i a₀)) ↔
      ¬IsPositiveFrame (S.orientation.orient (L.shadow j (b₀ + δ * ℓ)))
        (planeFrame (L.shadowVelocity j (b₀ + δ * ℓ)) (L.shadowVelocity i (a₀ + g)))) :
    ∃ c r, L.IsBigonStrip i a₀ g j b₀ δ ℓ c r ∧
      ∀ W : Set S.carrier, L.shadowImageᶜ ⊆ W → (∀ u ∈ Icc 0 g, L.shadow i (a₀ + u) ∈ W) →
        (∀ u ∈ Icc 0 ℓ, c (u, 0) ∈ W) →
        IntervalHomotopic W 0 1 (fun s => L.shadow i (a₀ + g * s)) fun s => c (ℓ * s, 0) := by
  obtain ⟨ψ₀, r₀, hψ₀⟩ := hL.exists_isCrossingMap (p := (j, b₀)) (q := (i, a₀)) h₀ hne₀
  obtain ⟨ψ₁, r₁, hψ₁⟩ := hL.exists_isCrossingMap (p := (j, b₀ + δ * ℓ)) (q := (i, a₀ + g)) h₁ hne₁
  have hopp : IsPositiveMapAt ψ₀ 0 ↔ ¬IsPositiveMapAt ψ₁ 0 := by
    rw [hψ₀.isPositiveMapAt_iff, hψ₁.isPositiveMapAt_iff]
    exact hsign
  obtain ⟨c, r, ε₁, hr₀, hr₁, hε₁, hrule, hc', hinj⟩ := hL.exists_isEdgeStrip hδ (ε₀ := 1)
    (.inl rfl) hℓ hℓ1 hψ₀ hψ₁ hnoβ
  obtain rfl : ε₁ = -1 := hε₁.resolve_left fun h => by
    exact iff_not_self ((hrule.1 h).symm.trans hopp)
  -- the other side, walked back
  have hψ₁' : L.IsCrossingMap (i, a₀ + g) (j, b₀ + δ * ℓ) (ψ₁ ∘ Prod.swap) r₁ := hψ₁.swap
  have hψ₀' : L.IsCrossingMap (i, a₀ + g + (-1) * g) (j, b₀) (ψ₀ ∘ Prod.swap) r₀ := by
    rw [show a₀ + g + (-1) * g = a₀ by ring]; exact hψ₀.swap
  obtain ⟨d, r', ε, hr₁', hr₀', hε, hrule', hd, -⟩ := hL.exists_isEdgeStrip
    (p := (i, a₀ + g)) (δ := -1) (ε₀ := -δ) (ℓ := g) (.inr rfl)
    (by rcases hδ with rfl | rfl <;> norm_num) hg hg1 hψ₁' hψ₀' fun u hu => by
      rw [show a₀ + g + (-1) * u = a₀ + (g - u) by ring]
      exact hnoα _ ⟨by linarith [hu.2], by linarith [hu.1]⟩
  have hswap : ∀ {p q : Fin L.numComponents × ℝ} {ψ : ℝ × ℝ → S.carrier} {R : ℝ},
      L.IsCrossingMap p q ψ R → (IsPositiveMapAt (ψ ∘ Prod.swap) 0 ↔ ¬IsPositiveMapAt ψ 0) :=
    fun hψ => (not_iff.1 hψ.isPositiveMapAt_swap).symm
  have hεδ : ε = δ := by
    have hne : ε ≠ -δ := fun h => by
      have := hrule'.1 h
      rw [hswap hψ₁, hswap hψ₀, not_iff_not] at this
      exact iff_not_self (this.trans hopp)
    rcases hε with rfl | rfl <;> rcases hδ with h | h <;> subst h <;>
      first
      | rfl
      | norm_num at hne
  subst ε
  refine ⟨c, r, ⟨hc'.pos, hc'.two_mul_lt, hc'.smoothOn, hc'.bijective,
    hinj (fun h => hdist (by rw [← h₀, ← h₁, h])), hc'.axis, fun v hv => ?_, fun v hv => ?_,
    fun z hz x hx => ?_⟩, fun W hW hα hβ => ?_⟩
  · rw [hc'.start (0, v) (mem_ball_zero_prod.2 ⟨by simpa using hc'.pos, hv⟩)]
    simpa using hψ₀.right v (hv.trans_le hr₀)
  · have := hc'.finish (0, v) (mem_ball_zero_prod.2 ⟨by simpa using hc'.pos, hv⟩)
    rw [add_zero] at this
    rw [this]
    simpa [sub_eq_add_neg] using hψ₁.right (-1 * v) (by simpa using hv.trans_le hr₁)
  · have hz2 : |z.2| < r := abs_lt.2 ⟨(mem_edgeRect.1 hz).2.1, (mem_edgeRect.1 hz).2.2⟩
    rcases hc'.eq_shadow z hz x hx with h | h | h
    · exact .inl h
    · have hb : (0, z.2) ∈ ball (0 : ℝ × ℝ) r := mem_ball_zero_prod.2 ⟨by simpa using hc'.pos, hz2⟩
      rw [show z = (0, z.2) from Prod.ext h rfl, hc'.start _ hb] at hx
      rcases hψ₀.eq_shadow _ (mem_ball_zero_prod.2 (by
          simpa using ⟨hψ₀.pos, hz2.trans_le hr₀⟩)) x hx with ⟨h2, hs⟩ | ⟨-, hs⟩
      · exact .inl ⟨by simpa using h2, by simpa [h] using hs⟩
      · exact .inr (.inl ⟨h, by simpa using hs⟩)
    · have hb : (0, z.2) ∈ ball (0 : ℝ × ℝ) r := mem_ball_zero_prod.2 ⟨by simpa using hc'.pos, hz2⟩
      have hcz : c z = ψ₁ (δ * 0, -1 * z.2) := by
        rw [← hc'.finish _ hb, add_zero]
        exact congrArg c (Prod.ext h rfl)
      rw [hcz] at hx
      rcases hψ₁.eq_shadow _ (mem_ball_zero_prod.2 (by
          simpa using ⟨hψ₁.pos, hz2.trans_le hr₁⟩)) x hx with ⟨h2, hs⟩ | ⟨-, hs⟩
      · exact .inl ⟨by simpa using h2, by simpa [h] using hs⟩
      · exact .inr (.inr ⟨h, by simpa [sub_eq_add_neg] using hs⟩)
  · -- the bigon
    have hdax : ∀ u ∈ Icc 0 g, d (u, 0) = L.shadow i (a₀ + (g - u)) := fun u hu => by
      rw [hd.axis u ⟨by linarith [hu.1, hd.pos], by linarith [hu.2, hd.pos]⟩]
      congr 1
      ring
    have hbot : ∀ u ∈ Icc 0 g, d (u, 0) ∈ W := fun u hu => by
      rw [hdax u hu]
      exact hα _ ⟨by linarith [hu.2], by linarith [hu.1]⟩
    refine ((hc.intervalHomotopic_bigon hc' hd hW hβ hbot (fun v hv => ?_) fun v hv => ?_).congr
      zero_le_one (fun _ _ => rfl) fun s hs => ?_).symm zero_le_one
    · exact hc'.corner hd rfl rfl hv
    · refine hd.corner (ψ₂ := ψ₁) (p' := (j, b₀)) (ε₁' := -1) hc' rfl (by norm_num) ?_
      rwa [min_comm]
    · rw [hdax _ ⟨mul_nonneg hg.le (by linarith [hs.2]),
        mul_le_of_le_one_right hg.le (by linarith [hs.1])⟩]
      congr 1
      ring

namespace IsBigonStrip

variable {i j : Fin L.numComponents} {a₀ g b₀ δ ℓ r η : ℝ} {c : ℝ × ℝ → S.carrier}

/-- Close to the first corner the other side has no further double point. -/
theorem not_isDoublePoint_left (h : L.IsBigonStrip i a₀ g j b₀ δ ℓ c r) {v : ℝ} (hv : v ≠ 0)
    (hvr : |v| < r) : ¬L.IsDoublePoint (i, a₀ + v) := by
  rintro ⟨q, -, hne, he⟩
  have hz : ((0, v) : ℝ × ℝ) ∈ edgeRect ℓ r :=
    mem_edgeRect.2 ⟨⟨by linarith [h.pos], by linarith [h.pos, h.two_mul_lt]⟩, abs_lt.1 hvr⟩
  rcases h.eq_shadow _ hz q (he.trans (h.left v hvr).symm) with ⟨e, -⟩ | ⟨-, hs⟩ | ⟨e, -⟩
  exacts [hv e, hne hs, absurd e (by simp only; linarith [h.pos, h.two_mul_lt])]

/-- Close to the second corner the other side has no further double point. -/
theorem not_isDoublePoint_right (h : L.IsBigonStrip i a₀ g j b₀ δ ℓ c r) {v : ℝ} (hv : v ≠ 0)
    (hvr : |v| < r) : ¬L.IsDoublePoint (i, a₀ + g - v) := by
  rintro ⟨q, -, hne, he⟩
  have hz : ((ℓ, v) : ℝ × ℝ) ∈ edgeRect ℓ r :=
    mem_edgeRect.2 ⟨⟨by linarith [h.pos, h.two_mul_lt], by linarith [h.pos]⟩, abs_lt.1 hvr⟩
  rcases h.eq_shadow _ hz q (he.trans (h.right v hvr).symm) with ⟨e, -⟩ | ⟨e, -⟩ | ⟨-, hs⟩
  exacts [hv e, absurd e (by simp only; linarith [h.pos, h.two_mul_lt]), hne hs]

/-- A path in the strip below the segment between the feet of the arms is homotopic, off the two
ramps outside the arms, to the other side with its arms. -/
theorem intervalHomotopic_push (h : L.IsBigonStrip i a₀ g j b₀ δ ℓ c r) (hg : 0 < g) (hη : 0 < η)
    (hηr : 3 * η < r) {W : Set S.carrier}
    (hWin : ∀ z ∈ Icc 0 ℓ ×ˢ Icc (-η) 0, c z ∈ W)
    (hh : IntervalHomotopic W 0 1 (fun s => L.shadow i (a₀ + g * s)) fun s => c (ℓ * s, 0))
    (hWα : ∀ t ∈ Icc (a₀ - η) (a₀ + g + η), L.shadow i t ∈ W) {z : ℝ → ℝ × ℝ}
    (hz : ContinuousOn z (Icc (a₀ - η) (a₀ + g + η)))
    (hzC : MapsTo z (Icc (a₀ - η) (a₀ + g + η)) (Icc 0 ℓ ×ˢ Icc (-η) 0))
    (hza : z (a₀ - η) = (0, -η)) (hzb : z (a₀ + g + η) = (ℓ, -η)) :
    IntervalHomotopic W (a₀ - η) (a₀ + g + η) (L.shadow i) fun t => c (z t) := by
  have hℓ : 0 < ℓ := by linarith [h.pos, h.two_mul_lt]
  set q : ℝ → ℝ × ℝ := fun t =>
    (ℓ * max 0 (min 1 ((t - a₀) / g)), min 0 (min (t - a₀) (a₀ + g - t))) with hq
  have hqc : Continuous q := by simp only [hq]; fun_prop
  have hcont : ContinuousOn (L.shadow i) (Icc (a₀ - η) (a₀ + g + η)) :=
    (L.contMDiff_shadow i).continuous.continuousOn
  have hsub : Icc (0 : ℝ) ℓ ×ˢ Icc (-η) 0 ⊆ edgeRect ℓ r := fun w ⟨hw1, hw2⟩ =>
    mem_edgeRect.2 ⟨⟨by linarith [hw1.1, h.pos], by linarith [hw1.2, h.pos]⟩,
      by linarith [hw2.1], by linarith [hw2.2, h.pos]⟩
  have h1 : IntervalHomotopic W (a₀ - η) a₀ (L.shadow i) fun t => c (q t) := by
    refine (IntervalHomotopic.refl (hcont.mono (Icc_subset_Icc le_rfl (by linarith)))
      (fun t ht => hWα t ⟨ht.1, by linarith [ht.2]⟩)).congr (by linarith) (fun _ _ => rfl)
      fun t ht => ?_
    have : q t = (0, t - a₀) := by
      simp only [hq]
      rw [max_eq_left ((min_le_right _ _).trans
          (div_nonpos_of_nonpos_of_nonneg (by linarith [ht.2]) hg.le)),
        min_eq_left (by linarith [ht.2] : t - a₀ ≤ a₀ + g - t),
        min_eq_right (by linarith [ht.2]), mul_zero]
    rw [this, h.left _ (abs_lt.2 ⟨by linarith [ht.1], by linarith [ht.2, h.pos]⟩), add_sub_cancel]
  have h2 : IntervalHomotopic W a₀ (a₀ + g) (L.shadow i) fun t => c (q t) := by
    refine (hh.comp (σ := fun t => (t - a₀) / g) (by fun_prop) (fun t ht =>
      ⟨div_nonneg (by linarith [ht.1]) hg.le, (div_le_one hg).2 (by linarith [ht.2])⟩)
      (by simp) (by simp [hg.ne'])).congr (by linarith) (fun t _ => ?_) fun t ht => ?_
    · show L.shadow i (a₀ + g * ((t - a₀) / g)) = _
      rw [mul_div_cancel₀ _ hg.ne', add_sub_cancel]
    · simp only [hq]
      rw [min_eq_right ((div_le_one hg).2 (by linarith [ht.2])),
        max_eq_right (div_nonneg (by linarith [ht.1]) hg.le),
        min_eq_left (le_min (by linarith [ht.1]) (by linarith [ht.2]))]
  have h3 : IntervalHomotopic W (a₀ + g) (a₀ + g + η) (L.shadow i) fun t => c (q t) := by
    refine (IntervalHomotopic.refl (hcont.mono (Icc_subset_Icc (by linarith) le_rfl))
      (fun t ht => hWα t ⟨by linarith [ht.1], ht.2⟩)).congr (by linarith) (fun _ _ => rfl)
      fun t ht => ?_
    have : q t = (ℓ, a₀ + g - t) := by
      simp only [hq]
      rw [min_eq_left ((one_le_div hg).2 (by linarith [ht.1])), max_eq_right zero_le_one,
        min_eq_right (by linarith [ht.1] : a₀ + g - t ≤ t - a₀), min_eq_right (by linarith [ht.1]),
        mul_one]
    rw [this, h.right _ (abs_lt.2 ⟨by linarith [ht.2], by linarith [ht.1, h.pos]⟩), sub_sub_cancel]
  refine ((h1.concat h2 (by linarith) (by linarith)).concat h3 (by linarith) (by linarith)).trans ?_
    (by linarith)
  refine .of_convex ((convex_Icc _ _).prod (convex_Icc _ _)) (h.smoothOn.continuousOn.mono hsub)
    hWin (by linarith) hqc.continuousOn hz (fun t ht => ⟨⟨by positivity,
      mul_le_of_le_one_right hℓ.le (max_le zero_le_one (min_le_left _ _))⟩,
      le_min (by linarith) (le_min (by linarith [ht.1]) (by linarith [ht.2])), min_le_left _ _⟩)
    hzC ?_ ?_ (fun _ _ => rfl) fun _ _ => rfl
  · rw [hza]
    simp only [hq]
    rw [max_eq_left ((min_le_right _ _).trans
        (div_nonpos_of_nonpos_of_nonneg (by linarith) hg.le)), mul_zero,
      min_eq_left (by linarith : a₀ - η - a₀ ≤ a₀ + g - (a₀ - η)), min_eq_right (by linarith)]
    simp
  · rw [hzb]
    simp only [hq]
    rw [min_eq_left ((one_le_div hg).2 (by linarith)), max_eq_right zero_le_one, mul_one,
      min_eq_right (by linarith : a₀ + g - (a₀ + g + η) ≤ a₀ + g + η - a₀),
      min_eq_right (by linarith)]
    simp

end IsBigonStrip

end SurfaceLink

end Canon

end
