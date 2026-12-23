/-
Isotopy extension for ribbons and walls which they cross.
-/
import Canon.Lemmas.IsotopyExtension.Ambient
import Canon.Lemmas.Manifold.TrackField
import Canon.Lemmas.Manifold.TrackFlow

/-!
# Isotopy extension for ribbons and walls

Ribbons and walls in a vector space, which the middle lines of the ribbons cross transversally, move
smoothly.  A family of diffeomorphisms carries them along.

## Main results

* `Manifold.exists_supportedFamily_of_tracks`
-/

open Set Filter Topology Function
open scoped ContDiff

namespace Manifold

variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  {ι κ : Type*} [Finite ι] [Finite κ]

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
/-- The track of a moving compact set is closed. -/
theorem isClosed_movingImage {Y : Type*} [TopologicalSpace Y] {f : ℝ × Y → E} (hf : Continuous f)
    {B : Set Y} (hB : IsCompact B) : IsClosed {q : ℝ × E | ∃ y ∈ B, f (q.1, y) = q.2} := by
  refine ⟨isOpen_iff_eventually.2 fun q hq => ?_⟩
  filter_upwards [hB.eventually_forall_of_forall_eventually (x₀ := q)
    (P := fun q y => f (q.1, y) ≠ q.2) fun y hy => (isOpen_ne_fun
      (hf.comp (continuous_fst.fst.prodMk continuous_snd)) continuous_fst.snd).mem_nhds
        fun h => hq ⟨y, hy, h⟩] with q hq ⟨y, hy, h⟩ using hq y hy h

/-- **Isotopy extension for ribbons and walls.**  The ribbons `e i` depend on the time, on the
parameter `t` in `[0, 1]` along the ribbon, with the period `P i` for closed ribbons, and on the
small parameter `u` across it.  The walls `d k` depend on the time and on the point of the compact
set `B` with the rim `R`.  They move at the times in `[0, 1]` only.  At all times the middle lines
`u = 0` and the walls are embedded, and the former cross the latter transversally, off the rims.
The walls and the ribbons are inside the compact set `K`, but for pieces of ribbons that are at rest
or slide along themselves.  Then a family of diffeomorphisms supported in a neighbourhood of `K`
carries the walls along, and the lines `u = const` of narrow ribbons. -/
theorem exists_supportedFamily_of_tracks {e : ι → ℝ × ℝ × ℝ → E} (he : ∀ i, ContDiff ℝ ∞ (e i))
    {P : ι → ℝ} (hP : ∀ i, P i = 0 ∨ P i = 1)
    (hper : ∀ i s t u, e i (s, t + P i, u) = e i (s, t, u))
    {d : κ → ℝ × X → E} (hd : ∀ k, ContDiff ℝ ∞ (d k)) {B R : Set X} (hB : IsCompact B)
    (hR : IsClosed R) (hBR : ∀ x ∈ B, x ∉ R → B ∈ 𝓝 x)
    (hinj : ∀ s i j, ∀ t ∈ Icc (0 : ℝ) 1, ∀ t' ∈ Icc (0 : ℝ) 1, e i (s, t, 0) = e j (s, t', 0) →
      i = j ∧ ∃ m : ℤ, t' = t + m * P i)
    (hinjd : ∀ s k l, ∀ x ∈ B, ∀ y ∈ B, d k (s, x) = d l (s, y) → k = l ∧ x = y)
    (himm : ∀ s i, ∀ t ∈ Icc (0 : ℝ) 1, Injective fun v : ℝ × ℝ => fderiv ℝ (e i) (s, t, 0) (0, v))
    (himmd : ∀ s k, ∀ x ∈ B, Injective fun v : X => fderiv ℝ (d k) (s, x) (0, v))
    (htr : ∀ s i k, ∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ B, e i (s, t, 0) = d k (s, x) → x ∉ R ∧
      Bijective fun c : ℝ × X =>
        c.1 • fderiv ℝ (e i) (s, t, 0) (0, 1, 0) + fderiv ℝ (d k) (s, x) (0, c.2))
    (hconst : ∀ s ∉ Icc (0 : ℝ) 1, (∀ i t u, fderiv ℝ (e i) (s, t, u) (1, 0) = 0) ∧
      ∀ k x, fderiv ℝ (d k) (s, x) (1, 0) = 0)
    {K O : Set E} (hK : IsCompact K) (hKO : K ⊆ O)
    (hends : ∀ s i, P i = 0 → e i (s, 0, 0) ∉ interior K ∧ e i (s, 1, 0) ∉ interior K)
    (hstill : ∀ s i, ∀ t ∈ Icc (0 : ℝ) 1, e i (s, t, 0) ∉ interior K → ∀ᶠ r in 𝓝 (s, t, (0 : ℝ)),
      r.2.1 ∈ Icc (0 : ℝ) 1 →
        ∃ a : ℝ, fderiv ℝ (e i) r (1, a, 0) = 0 ∧ (P i = 0 → r.2.1 ∉ Ioo (0 : ℝ) 1 → a = 0))
    (hwall : ∀ s k, ∀ x ∈ B, d k (s, x) ∈ interior K) :
    ∃ Θ : ℝ → E → E, IsSupportedFamily O Θ ∧
      (∃ ε > 0, ∀ i u, |u| ≤ ε → ∀ x, (∃ t ∈ Icc (0 : ℝ) 1, e i (1, t, u) = Θ 1 x) ↔
        ∃ t ∈ Icc (0 : ℝ) 1, e i (0, t, u) = x) ∧
      ∀ k x, (∃ w ∈ B, d k (1, w) = Θ 1 x) ↔ ∃ w ∈ B, d k (0, w) = x := by
  set Q : Set (ℝ × E) := Icc (-1) 2 ×ˢ K with hQ
  have hQc : IsCompact Q := isCompact_Icc.prod hK
  -- the fields that follow a ribbon or a wall
  let F : ι → (ℝ × E → E) → ℝ × ℝ × ℝ → Prop := fun i g r => r.2.1 ∈ Icc (0 : ℝ) 1 →
    ∃ a : ℝ, g (r.1, e i r) = fderiv ℝ (e i) r (1, a, 0) ∧
      (P i = 0 → r.2.1 ∉ Ioo (0 : ℝ) 1 → a = 0)
  let W : κ → (ℝ × E → E) → ℝ × X → Prop := fun k g r =>
    ∃ b : X, g (r.1, d k r) = fderiv ℝ (d k) r (1, b) ∧ (r.2 ∈ R → b = 0)
  let C : ℝ → ℝ × E → Set E := fun ε q => {v |
    (∀ i, ∀ t ∈ Icc (0 : ℝ) 1, ∀ u, |u| ≤ ε → e i (q.1, t, u) = q.2 → ∃ a : ℝ,
      v = fderiv ℝ (e i) (q.1, t, u) (1, a, 0) ∧ (P i = 0 → t ∉ Ioo (0 : ℝ) 1 → a = 0)) ∧
    (∀ k, ∀ x ∈ B, d k (q.1, x) = q.2 → ∃ b : X,
      v = fderiv ℝ (d k) (q.1, x) (1, b) ∧ (x ∈ R → b = 0)) ∧ (q ∉ Q → v = 0)}
  -- Step 1: fields near a point
  have hloc : ∀ q₀ : ℝ × E, ∃ g : ℝ × E → E, (∀ᶠ q in 𝓝 q₀, ContDiffAt ℝ ∞ g q) ∧
      (∀ i, ∀ t ∈ Icc (0 : ℝ) 1, e i (q₀.1, t, 0) = q₀.2 →
        ∀ᶠ r in 𝓝 (q₀.1, t, (0 : ℝ)), F i g r) ∧
      (∀ k, ∀ x ∈ B, d k (q₀.1, x) = q₀.2 → ∀ᶠ r in 𝓝 (q₀.1, x), W k g r) ∧
      ∀ᶠ q in 𝓝 q₀, q ∉ Q → g q = 0 := by
    rintro ⟨s, p⟩
    by_cases hin : s ∈ Icc (0 : ℝ) 1 ∧ p ∈ interior K
    · have hQn : Q ∈ 𝓝 (s, p) := prod_mem_nhds
        (Icc_mem_nhds (by linarith [hin.1.1]) (by linarith [hin.1.2]))
          (mem_interior_iff_mem_nhds.1 hin.2)
      have hQ' : ∀ g : ℝ × E → E, ∀ᶠ q in 𝓝 (s, p), q ∉ Q → g q = 0 := fun g => by
        filter_upwards [hQn] with q hq h using (h hq).elim
      have hF : ∀ (g : ℝ × E → E) (i : ι), ∀ t ∈ Icc (0 : ℝ) 1, e i (s, t, 0) = p →
          (∀ᶠ r in 𝓝 (s, t, (0 : ℝ)), ∃ a : ℝ, g (r.1, e i r) = fderiv ℝ (e i) r (1, a, 0)) → ∀ j,
            ∀ t' ∈ Icc (0 : ℝ) 1, e j (s, t', 0) = p → ∀ᶠ r in 𝓝 (s, t', (0 : ℝ)), F j g r := by
        intro g i t ht hi hg j t' ht' hj
        obtain ⟨rfl, n, rfl⟩ := hinj s i j t ht t' ht' (hi.trans hj.symm)
        have h1 : ∀ r, e i (r + (0, n * P i, 0)) = e i r := fun r => by
          have h2 : Periodic (fun t => e i (r.1, t, r.2.2)) (P i) := fun t => hper i _ t _
          rw [show r + (0, n * P i, 0) = (r.1, r.2.1 + n * P i, r.2.2) from
            Prod.ext (add_zero _) (Prod.ext rfl (add_zero _))]
          exact h2.int_mul n r.2.1
        have h2 : ∀ r, fderiv ℝ (e i) (r + (0, n * P i, 0)) = fderiv ℝ (e i) r := fun r => by
          rw [← fderiv_comp_add_right]
          simp only [h1]
        have h3 : Tendsto (fun r : ℝ × ℝ × ℝ => r - (0, n * P i, 0)) (𝓝 (s, t + n * P i, 0))
            (𝓝 (s, t, 0)) := by
          have h4 : Continuous fun r : ℝ × ℝ × ℝ => r - (0, n * P i, 0) := by fun_prop
          simpa using h4.tendsto (s, t + n * P i, 0)
        have h4 : P i = 0 → ∀ᶠ r : ℝ × ℝ × ℝ in 𝓝 (s, t + n * P i, 0), r.2.1 ∈ Ioo (0 : ℝ) 1 :=
          fun hi0 => by
            refine continuous_snd.fst.continuousAt.eventually (Ioo_mem_nhds ?_ ?_)
            · rw [hi0, mul_zero, add_zero]
              refine ht.1.lt_of_ne ?_
              rintro rfl
              exact (hends s i hi0).1 (hi ▸ hin.2)
            · rw [hi0, mul_zero, add_zero]
              refine ht.2.lt_of_ne ?_
              rintro rfl
              exact (hends s i hi0).2 (hi ▸ hin.2)
        have h5 : ∀ᶠ r : ℝ × ℝ × ℝ in 𝓝 (s, t + n * P i, 0), P i = 0 → r.2.1 ∈ Ioo (0 : ℝ) 1 := by
          by_cases hi0 : P i = 0
          · filter_upwards [h4 hi0] with r hr _ using hr
          · exact .of_forall fun r h => (hi0 h).elim
        filter_upwards [h3.eventually hg, h5] with r ⟨a, ha⟩ hr _
        refine ⟨a, ?_, fun h hn => (hn (hr h)).elim⟩
        have h6 := h1 (r - (0, n * P i, 0))
        have h7 := h2 (r - (0, n * P i, 0))
        rw [sub_add_cancel] at h6 h7
        rw [h6, h7, ← ha]
        simp
      have hW : ∀ (g : ℝ × E → E) (k : κ), ∀ x ∈ B, d k (s, x) = p → (∀ᶠ r in 𝓝 (s, x), W k g r) →
          ∀ l, ∀ y ∈ B, d l (s, y) = p → ∀ᶠ r in 𝓝 (s, y), W l g r := by
        intro g k x hx hk hg l y hy hl
        obtain ⟨rfl, rfl⟩ := hinjd s k l x hx y hy (hk.trans hl.symm)
        exact hg
      by_cases h1 : ∃ i, ∃ t ∈ Icc (0 : ℝ) 1, e i (s, t, 0) = p
      · obtain ⟨i, t, ht, hi⟩ := h1
        by_cases h2 : ∃ k, ∃ x ∈ B, d k (s, x) = p
        · obtain ⟨k, x, hx, hk⟩ := h2
          obtain ⟨hxR, hb⟩ := htr s i k t ht x hx (hi.trans hk.symm)
          obtain ⟨g, hg, hge, hgd⟩ := exists_field_along_of_transversal (he i) (hd k)
            (himm s i t ht) (himmd s k x hx) (hi.trans hk.symm) (j := (1, 0)) hb
          rw [hi] at hg
          refine ⟨g, hg, hF g i t ht hi ?_, hW g k x hx hk ?_, hQ' g⟩
          · filter_upwards [hge] with r hr
            simpa using hr
          · filter_upwards [hgd, continuous_snd.continuousAt.eventually
              (hR.isOpen_compl.mem_nhds hxR)] with r hr hr'
            obtain ⟨b, hb⟩ := hr
            exact ⟨b, hb, fun h => (hr' h).elim⟩
        · obtain ⟨g, hg, hge⟩ := exists_field_along (he i) (himm s i t ht)
          rw [hi] at hg
          refine ⟨g, hg, hF g i t ht hi ?_, fun k x hx hk => (h2 ⟨k, x, hx, hk⟩).elim, hQ' g⟩
          filter_upwards [hge] with r hr using ⟨0, hr⟩
      · by_cases h2 : ∃ k, ∃ x ∈ B, d k (s, x) = p
        · obtain ⟨k, x, hx, hk⟩ := h2
          obtain ⟨g, hg, hgd⟩ := exists_field_along (hd k) (himmd s k x hx)
          rw [hk] at hg
          refine ⟨g, hg, fun i t ht hi => (h1 ⟨i, t, ht, hi⟩).elim, hW g k x hx hk ?_, hQ' g⟩
          filter_upwards [hgd] with r hr using ⟨0, hr, fun _ => rfl⟩
        · exact ⟨fun _ => 0, .of_forall fun _ => contDiffAt_const, fun i t ht hi =>
            (h1 ⟨i, t, ht, hi⟩).elim, fun k x hx hk => (h2 ⟨k, x, hx, hk⟩).elim, hQ' _⟩
    · refine ⟨fun _ => 0, .of_forall fun _ => contDiffAt_const, fun i t ht hi => ?_,
        fun k x hx hk => ?_, .of_forall fun _ _ => rfl⟩
      · obtain rfl : e i (s, t, 0) = p := hi
        by_cases hs : s ∈ Icc (0 : ℝ) 1
        · filter_upwards [hstill s i t ht fun h => hin ⟨hs, h⟩] with r hr hr'
          obtain ⟨a, ha, h⟩ := hr hr'
          exact ⟨a, ha.symm, h⟩
        · filter_upwards [continuous_fst.continuousAt.eventually
            (isClosed_Icc.isOpen_compl.mem_nhds hs)] with r hr _
          exact ⟨0, ((hconst r.1 hr).1 i r.2.1 r.2.2).symm, fun _ _ => rfl⟩
      · obtain rfl : d k (s, x) = p := hk
        filter_upwards [continuous_fst.continuousAt.eventually (isClosed_Icc.isOpen_compl.mem_nhds
          fun hs => hin ⟨hs, hwall s k x hx⟩)] with r hr
        exact ⟨0, ((hconst r.1 hr).2 k r.2).symm, fun _ => rfl⟩
  -- Step 2: small ribbons
  have hsmall : ∀ q₀ : ℝ × E, ∃ g : ℝ × E → E, ∃ ε > 0, ∀ᶠ q in 𝓝 q₀,
      ContDiffAt ℝ ∞ g q ∧ g q ∈ C ε q := fun q₀ => by
    obtain ⟨g, hg, hgF, hgW, hgQ⟩ := hloc q₀
    have h1 : ∀ i, ∀ᶠ z : (ℝ × E) × ℝ in 𝓝 (q₀, 0), ∀ t ∈ Icc (0 : ℝ) 1,
        e i (z.1.1, t, z.2) = z.1.2 → F i g (z.1.1, t, z.2) := fun i => by
      refine isCompact_Icc.eventually_forall_of_forall_eventually fun t ht => ?_
      have hc : Continuous fun z : ((ℝ × E) × ℝ) × ℝ => (z.1.1.1, z.2, z.1.2) := by fun_prop
      by_cases h : e i (q₀.1, t, 0) = q₀.2
      · filter_upwards [hc.continuousAt.eventually (hgF i t ht h)] with z hz _ using hz
      · have hc' : Continuous fun z : ((ℝ × E) × ℝ) × ℝ => z.1.1.2 := by fun_prop
        filter_upwards [(isOpen_ne_fun ((he i).continuous.comp hc) hc').mem_nhds h] with z hz hz'
          using (hz hz').elim
    have h2 : ∀ k, ∀ᶠ q in 𝓝 q₀, ∀ x ∈ B, d k (q.1, x) = q.2 → W k g (q.1, x) := fun k => by
      refine hB.eventually_forall_of_forall_eventually fun x hx => ?_
      have hc : Continuous fun z : (ℝ × E) × X => (z.1.1, z.2) := by fun_prop
      by_cases h : d k (q₀.1, x) = q₀.2
      · filter_upwards [hc.continuousAt.eventually (hgW k x hx h)] with z hz _ using hz
      · have hc' : Continuous fun z : (ℝ × E) × X => z.1.2 := by fun_prop
        filter_upwards [(isOpen_ne_fun ((hd k).continuous.comp hc) hc').mem_nhds h] with z hz hz'
          using (hz hz').elim
    have h3 := eventually_all.2 h1
    rw [nhds_prod_eq] at h3
    obtain ⟨pa, hpa, pb, hpb, hp⟩ := eventually_prod_iff.1 h3
    obtain ⟨ε, hε, hεp⟩ := Metric.eventually_nhds_iff.1 hpb
    refine ⟨g, ε / 2, half_pos hε, ?_⟩
    filter_upwards [hg, hpa, eventually_all.2 h2, hgQ] with q hq hqa hqW hqQ
    refine ⟨hq, fun i t ht u hu h => ?_, fun k x hx h => ?_, hqQ⟩
    · have h4 := hp hqa (hεp (y := u) (by
        rw [Real.dist_eq, sub_zero]
        linarith)) i t ht h ht
      rwa [h] at h4
    · have h4 := hqW k x hx h
      simp only [W, h] at h4
      exact h4
  -- Step 3: ribbons of one width
  have hunif : ∃ ε > 0, ∀ q₀ : ℝ × E, ∃ U ∈ 𝓝 q₀, ∃ g : ℝ × E → E,
      ContDiffOn ℝ ∞ g U ∧ ∀ q ∈ U, g q ∈ C ε q := by
    have hmono : ∀ {ε ε' : ℝ}, ε ≤ ε' → ∀ q, C ε' q ⊆ C ε q := fun h q v hv =>
      ⟨fun i t ht u hu => hv.1 i t ht u (hu.trans h), hv.2⟩
    set Z : Set (ℝ × E) := Icc (-1) 2 ×ˢ
      (K ∪ ⋃ i, e i '' (Icc (-1) 2 ×ˢ Icc 0 1 ×ˢ Icc (-1) 1)) with hZ
    have hZc : IsCompact Z := isCompact_Icc.prod (hK.union (isCompact_iUnion fun i =>
      (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)).image (he i).continuous))
    obtain ⟨ε, hε, h⟩ := hZc.induction_on (p := fun S => ∃ ε > 0, ∀ q₀ ∈ S, ∃ U ∈ 𝓝 q₀,
        ∃ g : ℝ × E → E, ContDiffOn ℝ ∞ g U ∧ ∀ q ∈ U, g q ∈ C ε q)
      ⟨1, one_pos, fun q hq => hq.elim⟩
      (fun S T hST ⟨ε, hε, h⟩ => ⟨ε, hε, fun q hq => h q (hST hq)⟩)
      (fun S T ⟨ε, hε, h⟩ ⟨ε', hε', h'⟩ => ⟨min ε ε', lt_min hε hε', fun q hq => by
        rcases hq with hq | hq
        · obtain ⟨U, hU, g, hg, hgC⟩ := h q hq
          exact ⟨U, hU, g, hg, fun q hq => hmono (min_le_left _ _) q (hgC q hq)⟩
        · obtain ⟨U, hU, g, hg, hgC⟩ := h' q hq
          exact ⟨U, hU, g, hg, fun q hq => hmono (min_le_right _ _) q (hgC q hq)⟩⟩)
      fun q _ => by
        obtain ⟨g, ε, hε, h⟩ := hsmall q
        obtain ⟨U, hU, hUo, hqU⟩ := eventually_nhds_iff.1 h
        exact ⟨U, mem_nhdsWithin_of_mem_nhds (hUo.mem_nhds hqU), ε, hε, fun q hq => ⟨U,
          hUo.mem_nhds hq, g, fun q hq => (hU q hq).1.contDiffWithinAt, fun q hq => (hU q hq).2⟩⟩
    refine ⟨min ε 1, lt_min hε one_pos, fun q₀ => ?_⟩
    by_cases hq₀ : q₀ ∈ Z
    · obtain ⟨U, hU, g, hg, hgC⟩ := h q₀ hq₀
      exact ⟨U, hU, g, hg, fun q hq => hmono (min_le_left _ _) q (hgC q hq)⟩
    · refine ⟨Zᶜ, hZc.isClosed.isOpen_compl.mem_nhds hq₀, fun _ => 0, contDiffOn_const,
        fun q hq => ⟨fun i t ht u hu h => ⟨0, ?_, fun _ _ => rfl⟩, fun k x hx h =>
          ⟨0, ?_, fun _ => rfl⟩, fun _ => rfl⟩⟩
      · refine ((hconst q.1 fun hs => hq ⟨⟨by linarith [hs.1], by linarith [hs.2]⟩, .inr ?_⟩).1
          i t u).symm
        exact mem_iUnion.2 ⟨i, _, ⟨⟨by linarith [hs.1], by linarith [hs.2]⟩, ht,
          abs_le.1 (hu.trans (min_le_right _ _))⟩, h⟩
      · exact ((hconst q.1 fun hs => hq ⟨⟨by linarith [hs.1], by linarith [hs.2]⟩, .inl
          (h ▸ interior_subset (hwall q.1 k x hx))⟩).2 k x).symm
  obtain ⟨ε, hε, hU⟩ := hunif
  have hC : ∀ q, Convex ℝ (C ε q) := by
    rintro q v ⟨h1, h2, h3⟩ w ⟨k1, k2, k3⟩ a b - - hab
    refine ⟨fun i t ht u hu h => ?_, fun k x hx h => ?_, fun hq => by
      rw [h3 hq, k3 hq, smul_zero, smul_zero, add_zero]⟩
    · obtain ⟨c, rfl, hc⟩ := h1 i t ht u hu h
      obtain ⟨c', rfl, hc'⟩ := k1 i t ht u hu h
      refine ⟨a * c + b * c', ?_, fun hi hI => by rw [hc hi hI, hc' hi hI, mul_zero, mul_zero,
        add_zero]⟩
      rw [← map_smul, ← map_smul, ← map_add]
      exact congrArg _ (by simp [hab])
    · obtain ⟨c, rfl, hc⟩ := h2 k x hx h
      obtain ⟨c', rfl, hc'⟩ := k2 k x hx h
      refine ⟨a • c + b • c', ?_, fun hxR => by rw [hc hxR, hc' hxR, smul_zero, smul_zero,
        add_zero]⟩
      rw [← map_smul, ← map_smul, ← map_add]
      exact congrArg _ (by simp [hab])
  obtain ⟨V, hV, hVC⟩ := IsotopyExtension.exists_contDiff_forall_mem_convex_of_local hC hU
  obtain ⟨Θ, hΘ, hΘS⟩ := exists_supportedFamily_of_field hV hQc (fun q hq => (hVC q).2.2 hq)
    fun q hq => hKO hq.2
  refine ⟨Θ, hΘ, ⟨ε, hε, fun i u hu x => ?_⟩, fun k x => ?_⟩
  · refine hΘS {q | ∃ t ∈ Icc (0 : ℝ) 1, e i (q.1, t, u) = q.2}
      (isClosed_movingImage (f := fun q : ℝ × ℝ => e i (q.1, q.2, u))
        ((he i).continuous.comp (by fun_prop)) isCompact_Icc) ?_ 1 x
    rintro ⟨s, p⟩ ⟨t, ht, hp⟩
    obtain rfl : e i (s, t, u) = p := hp
    obtain ⟨a, ha, ha0⟩ := (hVC (s, e i (s, t, u))).1 i t ht u hu rfl
    have hl : HasDerivAt (fun r : ℝ => t + (r - s) * a) a s := by
      simpa using (((hasDerivAt_id s).sub_const s).mul_const a).const_add t
    refine ⟨fun r => e i (r, t + (r - s) * a, u), by simp, ?_, ?_⟩
    · rw [ha]
      have h1 := (((he i).differentiable (by simp))
        (s, t + (s - s) * a, u)).hasFDerivAt.comp_hasDerivAt s
          ((hasDerivAt_id s).prodMk (hl.prodMk (hasDerivAt_const s u)))
      simpa [comp_def] using h1
    · rcases hP i with hi | hi
      · by_cases htI : t ∈ Ioo (0 : ℝ) 1
        · have h1 := hl.continuousAt.tendsto
          rw [sub_self, zero_mul, add_zero] at h1
          filter_upwards [h1.eventually (Icc_mem_nhds htI.1 htI.2)] with r hr using ⟨_, hr, rfl⟩
        · rw [ha0 hi htI]
          exact .of_forall fun r => ⟨t, ht, by simp⟩
      · refine .of_forall fun r => ⟨Int.fract (t + (r - s) * a), ⟨Int.fract_nonneg _,
          (Int.fract_lt_one _).le⟩, ?_⟩
        have h1 : Periodic (fun t => e i (r, t, u)) (P i) := fun t => hper i _ t _
        have h2 := h1.int_mul ⌊t + (r - s) * a⌋ (Int.fract (t + (r - s) * a))
        rw [hi, mul_one, Int.fract_add_floor] at h2
        exact h2.symm
  · refine hΘS {q | ∃ w ∈ B, d k (q.1, w) = q.2} (isClosed_movingImage (hd k).continuous hB) ?_ 1 x
    rintro ⟨s, p⟩ ⟨w, hw, hp⟩
    obtain rfl : d k (s, w) = p := hp
    obtain ⟨b, hb, hb0⟩ := (hVC (s, d k (s, w))).2.1 k w hw rfl
    have hl : HasDerivAt (fun r : ℝ => w + (r - s) • b) b s := by
      simpa using (((hasDerivAt_id s).sub_const s).smul_const b).const_add w
    refine ⟨fun r => d k (r, w + (r - s) • b), by simp, ?_, ?_⟩
    · rw [hb]
      have h1 := (((hd k).differentiable (by simp))
        (s, w + (s - s) • b)).hasFDerivAt.comp_hasDerivAt s ((hasDerivAt_id s).prodMk hl)
      simpa [comp_def] using h1
    · by_cases hwR : w ∈ R
      · rw [hb0 hwR]
        exact .of_forall fun r => ⟨w, hw, by simp⟩
      · have h1 := hl.continuousAt.tendsto
        rw [sub_self, zero_smul, add_zero] at h1
        filter_upwards [h1.eventually (hBR w hw hwR)] with r hr using ⟨_, hr, rfl⟩

end Manifold
