/-
A curve with boundary that carries a nowhere vanishing field and has a boundary point is an
interval.
-/
import Canon.Lemmas.Manifold.OneManifold.TimeFunction
import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection
import Mathlib.Topology.Connected.Clopen

/-!
# Connected curves with boundary are intervals

Let `v` be a smooth nowhere vanishing vector field on a compact connected one-manifold `M` with
boundary.  If `M` has a boundary point, `M` has a global time: a smooth injective function `φ`
with `dφ (v) = 1` whose image is a segment `[0, L]`.

The proof follows the integral curve from a boundary point at which the field points inwards.
It is injective, so by compactness it stops after a finite time, and it can only stop at a
boundary point at which the field points outwards; its image is then open and closed.

## Main results

* `Manifold.exists_time_of_isBoundaryPoint`: the global time.
-/

open Set Filter Function Topology
open scoped Manifold ContDiff

noncomputable section

namespace Manifold

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 1) M]
  {v : (x : M) → TangentSpace (𝓡∂ 1) x}

/-- A curve `c` follows the field `v` on a set of times: read by any time function, it runs with
unit speed. -/
structure IsTimedCurve (v : (x : M) → TangentSpace (𝓡∂ 1) x) (c : ℝ → M) (s : Set ℝ) :
    Prop where
  continuousOn : ContinuousOn c s
  eventually_sub_eq : ∀ t ∈ s, ∀ (U : Set M) (τ : M → ℝ), IsTimeFunction v U τ → c t ∈ U →
    ∀ᶠ u in 𝓝[s] t, τ (c u) - u = τ (c t) - t

/-- The field points into the manifold at `p`: some time function has its least value there. -/
def IsStartPoint (v : (x : M) → TangentSpace (𝓡∂ 1) x) (p : M) : Prop :=
  ∃ (U : Set M) (τ : M → ℝ), IsTimeFunction v U τ ∧ p ∈ U ∧ τ p = 0 ∧
    τ '' U ⊆ Ici 0 ∧ τ '' U ∈ 𝓝[≥] 0

/-- The field points out of the manifold at `p`: some time function has its greatest value
there. -/
def IsStopPoint (v : (x : M) → TangentSpace (𝓡∂ 1) x) (p : M) : Prop :=
  ∃ (U : Set M) (τ : M → ℝ), IsTimeFunction v U τ ∧ p ∈ U ∧ τ p = 0 ∧
    τ '' U ⊆ Iic 0 ∧ τ '' U ∈ 𝓝[≤] 0

namespace IsTimedCurve

variable {c c' : ℝ → M} {s : Set ℝ}

/-- A timed curve restricts. -/
theorem mono {s' : Set ℝ} (h : IsTimedCurve v c s) (hs : s' ⊆ s) : IsTimedCurve v c s' where
  continuousOn := h.continuousOn.mono hs
  eventually_sub_eq t ht U τ hτ htU :=
    (h.eventually_sub_eq t (hs ht) U τ hτ htU).filter_mono (nhdsWithin_mono t hs)

/-- A shift in time of a timed curve is timed. -/
theorem comp_add {s' : Set ℝ} (h : IsTimedCurve v c s) {d : ℝ}
    (hs : ∀ u ∈ s', u + d ∈ s) : IsTimedCurve v (fun u => c (u + d)) s' where
  continuousOn := h.continuousOn.comp (by fun_prop) hs
  eventually_sub_eq t ht U τ hτ htU := by
    have hc : Tendsto (fun u : ℝ => u + d) (𝓝[s'] t) (𝓝[s] (t + d)) :=
      ((continuous_id.add continuous_const).continuousWithinAt).tendsto_nhdsWithin hs
    filter_upwards [hc.eventually (h.eventually_sub_eq _ (hs t ht) U τ hτ htU)] with u hu
    linarith

/-- A timed curve cannot come to a start point from earlier times. -/
theorem not_isStartPoint {a b t : ℝ} (h : IsTimedCurve v c (Icc a b)) (ht : a < t) (htb : t ≤ b) :
    ¬ IsStartPoint v (c t) := by
  rintro ⟨U, τ, hτ, hU, h0, hle, -⟩
  have hmem : t ∈ Icc a b := ⟨ht.le, htb⟩
  have hev := h.eventually_sub_eq t hmem U τ hτ hU
  have hin : ∀ᶠ u in 𝓝[Icc a b] t, c u ∈ U :=
    (h.continuousOn t hmem).preimage_mem_nhdsWithin (hτ.isOpen.mem_nhds hU)
  have hleft : 𝓝[<] t ≤ 𝓝[Icc a b] t :=
    nhdsWithin_le_iff.2 (mem_of_superset (Ioo_mem_nhdsLT ht)
      fun u hu => ⟨hu.1.le, hu.2.le.trans htb⟩)
  obtain ⟨u, ⟨⟨hu1, hu2⟩, hu3⟩⟩ :=
    (((hev.filter_mono hleft).and (hin.filter_mono hleft)).and self_mem_nhdsWithin).exists
  have := mem_Ici.1 (hle ⟨c u, hu2, rfl⟩)
  have hu3' : u < t := hu3
  linarith

/-- A timed curve cannot go on from a stop point. -/
theorem not_isStopPoint {a b t : ℝ} (h : IsTimedCurve v c (Icc a b)) (hat : a ≤ t) (ht : t < b) :
    ¬ IsStopPoint v (c t) := by
  rintro ⟨U, τ, hτ, hU, h0, hle, -⟩
  have hmem : t ∈ Icc a b := ⟨hat, ht.le⟩
  have hev := h.eventually_sub_eq t hmem U τ hτ hU
  have hin : ∀ᶠ u in 𝓝[Icc a b] t, c u ∈ U :=
    (h.continuousOn t hmem).preimage_mem_nhdsWithin (hτ.isOpen.mem_nhds hU)
  have hright : 𝓝[>] t ≤ 𝓝[Icc a b] t :=
    nhdsWithin_le_iff.2 (mem_of_superset (Ioo_mem_nhdsGT ht)
      fun u hu => ⟨hat.trans hu.1.le, hu.2.le⟩)
  obtain ⟨u, ⟨⟨hu1, hu2⟩, hu3⟩⟩ :=
    (((hev.filter_mono hright).and (hin.filter_mono hright)).and self_mem_nhdsWithin).exists
  have := mem_Iic.1 (hle ⟨c u, hu2, rfl⟩)
  have hu3' : t < u := hu3
  linarith

end IsTimedCurve

variable [IsManifold (𝓡∂ 1) ∞ M]

omit [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 1) M] [IsManifold (𝓡∂ 1) ∞ M] in
/-- The values of `-τ` are the negatives of the values of `τ`. -/
theorem image_neg_eq_preimage_neg (τ : M → ℝ) (U : Set M) :
    (-τ) '' U = Neg.neg ⁻¹' (τ '' U) := by
  ext t
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact ⟨y, hy, by simp⟩
  · rintro ⟨y, hy, hyt⟩
    exact ⟨y, hy, by simp [hyt]⟩

omit [IsManifold (𝓡∂ 1) ∞ M] in
/-- A time function of `-v` is minus a time function of `v`. -/
theorem IsTimeFunction.neg {U : Set M} {τ : M → ℝ} (h : IsTimeFunction v U τ) :
    IsTimeFunction (fun x => -v x) U (-τ) where
  isOpen := h.isOpen
  contMDiffOn := contDiff_neg.contMDiff.comp_contMDiffOn h.contMDiffOn
  mfderiv_apply y hy := by
    have hd : MDifferentiableAt (𝓡∂ 1) 𝓘(ℝ, ℝ) τ y :=
      (h.contMDiffOn.contMDiffAt (h.isOpen.mem_nhds hy)).mdifferentiableAt (by simp)
    have key : ∀ (A : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ) (w : EuclideanSpace ℝ (Fin 1)),
        A w = 1 → (-A) (-w) = 1 := fun A w hA => by simp [hA]
    rw [hd.hasMFDerivAt.neg.mfderiv]
    exact key _ (v y) (h.mfderiv_apply y hy)
  ordConnected := by
    rw [image_neg_eq_preimage_neg]
    exact h.ordConnected.preimage_anti fun _ _ hab => neg_le_neg hab
  exists_inverse := by
    obtain ⟨σ, hσ, hinv⟩ := h.exists_inverse
    refine ⟨fun t => σ (-t), hσ.comp continuous_neg.continuousOn ?_, fun y hy => by
      simpa using hinv y hy⟩
    rintro _ ⟨y, hy, rfl⟩
    exact ⟨y, hy, by simp⟩
  abs_sub_lt y hy z hz := by
    have := h.abs_sub_lt z hz y hy
    simpa [neg_add_eq_sub] using this

omit [IsManifold (𝓡∂ 1) ∞ M] in
/-- A stop point of `v` is a start point of `-v`. -/
theorem IsStopPoint.neg {p : M} (h : IsStopPoint v p) : IsStartPoint (fun x => -v x) p := by
  obtain ⟨U, τ, hτ, hU, h0, hle, hmem⟩ := h
  have himg := image_neg_eq_preimage_neg τ U
  refine ⟨U, -τ, hτ.neg, hU, by simp [h0], ?_, ?_⟩
  · rw [himg]
    intro t ht
    have := mem_Iic.1 (hle ht)
    exact mem_Ici.2 (by linarith)
  · rw [himg]
    have hc : Tendsto (fun t : ℝ => -t) (𝓝[≥] 0) (𝓝[≤] (-0)) :=
      (continuous_neg.continuousWithinAt).tendsto_nhdsWithin fun t ht => by
        rw [mem_Iic]
        simpa using ht
    rw [neg_zero] at hc
    exact hc hmem

variable (hv : ContMDiff (𝓡∂ 1) (𝓡∂ 1).tangent ∞
      (fun y => (⟨y, v y⟩ : TangentBundle (𝓡∂ 1) M)))
  (hv0 : ∀ y, v y ≠ 0)

include hv0 in
/-- Being timed can be tested with one time function at each time. -/
theorem IsTimedCurve.of_exists {c : ℝ → M} {s : Set ℝ} (hc : ContinuousOn c s)
    (h : ∀ t ∈ s, ∃ (U : Set M) (τ : M → ℝ), IsTimeFunction v U τ ∧ c t ∈ U ∧
      ∀ᶠ u in 𝓝[s] t, τ (c u) - u = τ (c t) - t) : IsTimedCurve v c s where
  continuousOn := hc
  eventually_sub_eq t ht U' τ' hτ' htU' := by
    obtain ⟨U, τ, hτ, htU, hev⟩ := h t ht
    have h1 : ∀ᶠ u in 𝓝[s] t, τ' (c u) - τ' (c t) = τ (c u) - τ (c t) :=
      (hc t ht).eventually (hτ.eventually_sub_eq hτ' hv0 htU htU')
    filter_upwards [hev, h1] with u hu hu'
    linarith

include hv hv0 in
/-- Two timed curves on a connected set of times which agree at one time agree everywhere. -/
theorem IsTimedCurve.eqOn [T2Space M] {c c' : ℝ → M} {s : Set ℝ} (hc : IsTimedCurve v c s)
    (hc' : IsTimedCurve v c' s) (hs : IsPreconnected s) {t₀ : ℝ} (ht₀ : t₀ ∈ s)
    (h : c t₀ = c' t₀) : EqOn c c' s := by
  have : PreconnectedSpace s := isPreconnected_iff_preconnectedSpace.1 hs
  set A : Set s := {t | c t = c' t} with hA
  have hclosed : IsClosed A :=
    isClosed_eq (continuousOn_iff_continuous_domRestrict.1 hc.continuousOn)
      (continuousOn_iff_continuous_domRestrict.1 hc'.continuousOn)
  have hopen : IsOpen A := by
    refine isOpen_iff_mem_nhds.2 fun t ht => ?_
    obtain ⟨U, τ, hτ, htU, -⟩ := exists_isTimeFunction hv hv0 (c t)
    have ht' : c t = c' t := ht
    have h1 := hc.eventually_sub_eq t t.2 U τ hτ htU
    have h2 := hc'.eventually_sub_eq t t.2 U τ hτ (ht' ▸ htU)
    have h3 : ∀ᶠ u in 𝓝[s] (t : ℝ), c u ∈ U :=
      (hc.continuousOn t t.2).preimage_mem_nhdsWithin (hτ.isOpen.mem_nhds htU)
    have h4 : ∀ᶠ u in 𝓝[s] (t : ℝ), c' u ∈ U :=
      (hc'.continuousOn t t.2).preimage_mem_nhdsWithin (hτ.isOpen.mem_nhds (ht' ▸ htU))
    have h5 : ∀ᶠ u in 𝓝[s] (t : ℝ), c u = c' u := by
      filter_upwards [h1, h2, h3, h4] with u a b cU cU'
      refine hτ.injOn cU cU' ?_
      rw [← ht'] at b
      linarith
    rw [nhdsWithin_eq_map_subtype_coe t.2, eventually_map] at h5
    exact h5
  have huniv := IsClopen.eq_univ ⟨hclosed, hopen⟩ ⟨⟨t₀, ht₀⟩, h⟩
  intro u hu
  have : (⟨u, hu⟩ : s) ∈ A := huniv ▸ mem_univ _
  exact this

include hv0 in
/-- Two timed curves on adjacent intervals which agree at the common end form one. -/
theorem IsTimedCurve.concat {c c' : ℝ → M} {a b e : ℝ} (hab : a ≤ b) (hbe : b ≤ e)
    (hc : IsTimedCurve v c (Icc a b)) (hc' : IsTimedCurve v c' (Icc b e)) (h : c b = c' b)
    (hex : ∀ x : M, ∃ (U : Set M) (τ : M → ℝ), IsTimeFunction v U τ ∧ x ∈ U) :
    IsTimedCurve v (fun u => if u ≤ b then c u else c' u) (Icc a e) := by
  set d := fun u => if u ≤ b then c u else c' u with hd
  have hd1 : EqOn d c (Icc a b) := fun u hu => if_pos hu.2
  have hd2 : EqOn d c' (Icc b e) := fun u hu => by
    rcases hu.1.eq_or_lt with heq | hlt
    · rw [← heq, hd]
      simp [h]
    · exact if_neg hlt.not_ge
  rw [← Icc_union_Icc_eq_Icc hab hbe]
  refine IsTimedCurve.of_exists hv0
    ((hc.continuousOn.congr hd1).union_of_isClosed (hc'.continuousOn.congr hd2)
      isClosed_Icc isClosed_Icc) fun t ht => ?_
  obtain ⟨U, τ, hτ, htU⟩ := hex (d t)
  refine ⟨U, τ, hτ, htU, ?_⟩
  rw [nhdsWithin_union, eventually_sup]
  constructor
  · by_cases h1 : t ∈ Icc a b
    · filter_upwards [hc.eventually_sub_eq t h1 U τ hτ (hd1 h1 ▸ htU), self_mem_nhdsWithin]
        with u hu hus
      rwa [hd1 hus, hd1 h1]
    · rw [notMem_closure_iff_nhdsWithin_eq_bot.1 (by rwa [isClosed_Icc.closure_eq])]
      exact eventually_bot
  · by_cases h2 : t ∈ Icc b e
    · filter_upwards [hc'.eventually_sub_eq t h2 U τ hτ (hd2 h2 ▸ htU), self_mem_nhdsWithin]
        with u hu hus
      rwa [hd2 hus, hd2 h2]
    · rw [notMem_closure_iff_nhdsWithin_eq_bot.1 (by rwa [isClosed_Icc.closure_eq])]
      exact eventually_bot

include hv0 in
/-- Inside the domain of one time function the timed curve through a point at a given time. -/
theorem IsTimeFunction.exists_isTimedCurve {U : Set M} {τ : M → ℝ} (hτ : IsTimeFunction v U τ)
    {y : M} (hy : y ∈ U) (t : ℝ) {s : Set ℝ} (hs : ∀ u ∈ s, τ y + (u - t) ∈ τ '' U) :
    ∃ c : ℝ → M, IsTimedCurve v c s ∧ c t = y ∧ ∀ u ∈ s, ∀ z ∈ U, τ z = τ y + (u - t) → c u = z := by
  obtain ⟨σ, hσc, hσ⟩ := hτ.exists_inverse
  refine ⟨fun u => σ (τ y + (u - t)), ?_, by simp [hσ y hy], fun u _ z hz hzu => ?_⟩
  · have hval : ∀ u ∈ s, σ (τ y + (u - t)) ∈ U ∧ τ (σ (τ y + (u - t))) = τ y + (u - t) := by
      intro u hu
      obtain ⟨z, hz, hzu⟩ := hs u hu
      rw [← hzu, hσ z hz]
      exact ⟨hz, rfl⟩
    refine IsTimedCurve.of_exists hv0 (hσc.comp (by fun_prop) hs) fun u hu =>
      ⟨U, τ, hτ, (hval u hu).1, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with w hw
    rw [(hval w hw).2, (hval u hu).2]
    ring
  · change σ (τ y + (u - t)) = z
    rw [← hzu, hσ z hz]

variable [T2Space M]

include hv hv0

/-- A timed curve from a start point is injective. -/
theorem IsTimedCurve.injOn {c : ℝ → M} {L : ℝ} (hc : IsTimedCurve v c (Icc 0 L))
    (hp : IsStartPoint v (c 0)) : InjOn c (Icc 0 L) := by
  have key : ∀ s t, s ∈ Icc 0 L → t ∈ Icc 0 L → s < t → c s ≠ c t := by
    intro s t hs ht hst heq
    have h1 : IsTimedCurve v (fun u => c (u + (t - s))) (Icc 0 s) := hc.comp_add fun u hu =>
      ⟨by linarith [hu.1], by linarith [hu.2, ht.2]⟩
    have h2 : IsTimedCurve v c (Icc 0 s) := hc.mono (Icc_subset_Icc le_rfl hs.2)
    have h3 := h1.eqOn hv hv0 h2 isPreconnected_Icc (t₀ := s) ⟨hs.1, le_rfl⟩
      (by simp [heq]) (⟨le_rfl, hs.1⟩ : (0 : ℝ) ∈ Icc 0 s)
    have h4 : c (t - s) = c 0 := by simpa using h3
    exact hc.not_isStartPoint (t := t - s) (by linarith) (by linarith [hs.1, ht.2]) (h4 ▸ hp)
  intro s hs t ht heq
  rcases lt_trichotomy s t with h | h | h
  · exact absurd heq (key s t hs ht h)
  · exact h
  · exact absurd heq.symm (key t s ht hs h)

/-- Timed curves from a start point are bounded in length on a compact manifold. -/
theorem exists_timedCurve_bound [CompactSpace M] :
    ∃ B : ℝ, ∀ (c : ℝ → M) (L : ℝ), IsTimedCurve v c (Icc 0 L) → IsStartPoint v (c 0) → L ≤ B := by
  choose U τ hτ hmem _ _ using exists_isTimeFunction hv hv0
  obtain ⟨S, hS⟩ := isCompact_univ.elim_finite_subcover U (fun x => (hτ x).isOpen)
    fun x _ => mem_iUnion.2 ⟨x, hmem x⟩
  refine ⟨(S.card : ℝ) + 2, fun c L hc hp => ?_⟩
  by_contra hL
  have hcov : ∀ y : M, ∃ x ∈ S, y ∈ U x := fun y => by
    simpa only [mem_iUnion, exists_prop] using hS (mem_univ y)
  choose ix hixS hix using hcov
  obtain ⟨i, hi, j, hj, hij, hsame⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to
    (s := Finset.Icc 1 (S.card + 1)) (t := S) (f := fun n : ℕ => ix (c n))
    (by simp) (fun n _ => hixS _)
  wlog hlt : i < j generalizing i j
  · exact this j hj i hi hij.symm hsame.symm (by omega)
  rw [Finset.mem_Icc] at hi hj
  set x := ix (c i) with hx
  have hciU : c i ∈ U x := hix _
  have hcjU : c j ∈ U x := hsame ▸ hix (c j)
  set δ := τ x (c i) - τ x (c j) with hδ
  have hδlt : |δ| < 1 / 2 := (hτ x).abs_sub_lt _ hciU _ hcjU
  rw [abs_lt] at hδlt
  have hi1 : (1 : ℝ) ≤ i := by exact_mod_cast hi.1
  have hj1 : (i : ℝ) + 1 ≤ j := by exact_mod_cast hlt
  have hj2 : (j : ℝ) ≤ S.card + 1 := by exact_mod_cast hj.2
  have hsub : uIcc (j : ℝ) (j + δ) ⊆ Icc 0 L := by
    intro u hu
    rw [mem_uIcc] at hu
    rcases hu with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> constructor <;> linarith [not_le.1 hL]
  obtain ⟨c₁, hc₁, hc₁j, hc₁u⟩ := (hτ x).exists_isTimedCurve hv0 hcjU (j : ℝ)
    (s := uIcc (j : ℝ) (j + δ)) fun u hu => by
      refine (hτ x).ordConnected.uIcc_subset (mem_image_of_mem _ hcjU) (mem_image_of_mem _ hciU) ?_
      rw [mem_uIcc] at hu ⊢
      rcases hu with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · left; constructor <;> linarith
      · right; constructor <;> linarith
  have heq := (hc.mono hsub).eqOn hv hv0 hc₁ isPreconnected_uIcc left_mem_uIcc hc₁j.symm
    right_mem_uIcc
  rw [hc₁u _ right_mem_uIcc _ hciU (by linarith)] at heq
  have := hc.injOn hv hv0 hp (hsub right_mem_uIcc) ⟨by linarith, by linarith [not_le.1 hL]⟩ heq
  linarith

omit [T2Space M] in
/-- A timed curve which does not end at a stop point extends. -/
theorem IsTimedCurve.extend {c : ℝ → M} {L : ℝ} (hL : 0 ≤ L) (hc : IsTimedCurve v c (Icc 0 L))
    (h : ¬ IsStopPoint v (c L)) :
    ∃ (L' : ℝ) (c' : ℝ → M), L < L' ∧ IsTimedCurve v c' (Icc 0 L') ∧ c' 0 = c 0 := by
  obtain ⟨U, τ, hτ, hU, h0, htri⟩ := exists_isTimeFunction hv hv0 (c L)
  have hge : τ '' U ∈ 𝓝[≥] (0 : ℝ) := by
    rcases htri with ⟨-, h1⟩ | ⟨-, h1⟩ | ⟨h1, h2⟩
    · exact mem_nhdsWithin_of_mem_nhds h1
    · exact h1
    · exact absurd ⟨U, τ, hτ, hU, h0, h1, h2⟩ h
  obtain ⟨ε, hε, hsub⟩ := mem_nhdsGE_iff_exists_Icc_subset.1 hge
  obtain ⟨c₁, hc₁, hc₁L, -⟩ := hτ.exists_isTimedCurve hv0 hU L (s := Icc L (L + ε))
    fun u hu => hsub ⟨by linarith [hu.1, h0], by linarith [hu.2, h0]⟩
  refine ⟨L + ε, fun u => if u ≤ L then c u else c₁ u, by linarith [show (0:ℝ) < ε from hε],
    hc.concat hv0 hL (by linarith [show (0:ℝ) < ε from hε]) hc₁ hc₁L.symm fun x => ?_, if_pos hL⟩
  obtain ⟨U, τ, hτ, hU, -⟩ := exists_isTimeFunction hv hv0 x
  exact ⟨U, τ, hτ, hU⟩

/-- From a start point the timed curve runs to a stop point. -/
theorem exists_timedCurve_to_stop [CompactSpace M] {p : M} (hp : IsStartPoint v p) :
    ∃ (L : ℝ) (c : ℝ → M), 0 < L ∧ IsTimedCurve v c (Icc 0 L) ∧ c 0 = p ∧
      IsStopPoint v (c L) := by
  have hexU : ∀ x : M, ∃ (U : Set M) (τ : M → ℝ), IsTimeFunction v U τ ∧ x ∈ U := fun x => by
    obtain ⟨U, τ, hτ, hU, -⟩ := exists_isTimeFunction hv hv0 x
    exact ⟨U, τ, hτ, hU⟩
  set S := {L : ℝ | 0 ≤ L ∧ ∃ c : ℝ → M, IsTimedCurve v c (Icc 0 L) ∧ c 0 = p} with hSdef
  obtain ⟨B, hB⟩ := exists_timedCurve_bound hv hv0
  have hbdd : BddAbove S := ⟨B, fun L ⟨_, c, hc, hc0⟩ => hB c L hc (hc0 ▸ hp)⟩
  obtain ⟨U, τ, hτ, hU, h0, hIci, hge⟩ := id hp
  obtain ⟨ε, hε, hsub⟩ := mem_nhdsGE_iff_exists_Icc_subset.1 hge
  have hε' : 0 < ε := hε
  have hεS : ε ∈ S := by
    obtain ⟨c₁, hc₁, hc₁0, -⟩ := hτ.exists_isTimedCurve hv0 hU 0 (s := Icc 0 ε)
      fun u hu => hsub ⟨by linarith [hu.1, h0], by linarith [hu.2, h0]⟩
    exact ⟨hε'.le, c₁, hc₁, hc₁0⟩
  set L := sSup S with hLdef
  have hL : 0 < L := hε'.trans_le (le_csSup hbdd hεS)
  have hdown : ∀ t, 0 ≤ t → t < L → ∃ c : ℝ → M, IsTimedCurve v c (Icc 0 t) ∧ c 0 = p := by
    intro t _ htL
    obtain ⟨L', ⟨_, c, hc, hc0⟩, hlt⟩ := exists_lt_of_lt_csSup ⟨ε, hεS⟩ htL
    exact ⟨c, hc.mono (Icc_subset_Icc le_rfl hlt.le), hc0⟩
  have : Nonempty M := ⟨p⟩
  have hdown' : ∀ t, ∃ c : ℝ → M, 0 ≤ t → t < L → IsTimedCurve v c (Icc 0 t) ∧ c 0 = p := fun t => by
    by_cases h : 0 ≤ t ∧ t < L
    · obtain ⟨c, hc⟩ := hdown t h.1 h.2
      exact ⟨c, fun _ _ => hc⟩
    · exact ⟨fun _ => p, fun h1 h2 => absurd ⟨h1, h2⟩ h⟩
  choose d hd' using hdown'
  have hd : ∀ t, 0 ≤ t → t < L → IsTimedCurve v (d t) (Icc 0 t) := fun t h1 h2 => (hd' t h1 h2).1
  have hd0 : ∀ t, 0 ≤ t → t < L → d t 0 = p := fun t h1 h2 => (hd' t h1 h2).2
  set cc := fun t => d t t with hcc
  have hcomp : ∀ t t', 0 ≤ t → t ≤ t' → t' < L → d t' t = cc t := fun t t' ht htt' htL =>
    ((hd t' (ht.trans htt') htL).mono (Icc_subset_Icc le_rfl htt')).eqOn hv hv0
      (hd t ht (htt'.trans_lt htL)) isPreconnected_Icc (t₀ := 0) ⟨le_rfl, ht⟩
      ((hd0 t' (ht.trans htt') htL).trans (hd0 t ht (htt'.trans_lt htL)).symm) ⟨ht, le_rfl⟩
  obtain ⟨x, hx⟩ : ∃ x, ClusterPt x (map cc (𝓝[<] L)) := exists_clusterPt_of_compactSpace _
  obtain ⟨U, τ, η, hτ, hU, h0, hη, hcase⟩ : ∃ (U : Set M) (τ : M → ℝ) (η : ℝ),
      IsTimeFunction v U τ ∧ x ∈ U ∧ τ x = 0 ∧ 0 < η ∧
        (Icc (0 : ℝ) (2 * η) ⊆ τ '' U ∨ τ '' U ⊆ Iic 0 ∧ IsStopPoint v x) := by
    obtain ⟨U, τ, hτ, hU, h0, htri⟩ := exists_isTimeFunction hv hv0 x
    have hcase : τ '' U ∈ 𝓝[≥] (0 : ℝ) ∨ τ '' U ⊆ Iic 0 ∧ IsStopPoint v x := by
      rcases htri with ⟨-, h1⟩ | ⟨-, h1⟩ | ⟨h1, h2⟩
      · exact Or.inl (mem_nhdsWithin_of_mem_nhds h1)
      · exact Or.inl h1
      · exact Or.inr ⟨h1, U, τ, hτ, hU, h0, h1, h2⟩
    rcases hcase with h | h
    · obtain ⟨η, hη, hsub⟩ := mem_nhdsGE_iff_exists_Icc_subset.1 h
      exact ⟨U, τ, η / 2, hτ, hU, h0, half_pos hη,
        Or.inl (by rwa [mul_div_cancel₀ η two_ne_zero])⟩
    · exact ⟨U, τ, 1, hτ, hU, h0, one_pos, Or.inr h⟩
  have hW : U ∩ τ ⁻¹' Ioo (-η) η ∈ 𝓝 x :=
    (hτ.contMDiffOn.continuousOn.isOpen_inter_preimage hτ.isOpen isOpen_Ioo).mem_nhds
      ⟨hU, by simp [h0, hη]⟩
  have hnear : ∀ᶠ t in 𝓝[<] L, t ∈ Ioo (max 0 (L - η)) L :=
    Ioo_mem_nhdsLT (max_lt hL (by linarith))
  obtain ⟨t, ⟨htU, htτ⟩, ht⟩ : ∃ t, cc t ∈ U ∩ τ ⁻¹' Ioo (-η) η ∧ t ∈ Ioo (max 0 (L - η)) L :=
    (((mapClusterPt_iff_frequently.1 hx) _ hW).and_eventually hnear).exists
  have ht0 : 0 < t := (le_max_left _ _).trans_lt ht.1
  have htη : L - η < t := (le_max_right _ _).trans_lt ht.1
  have hct : τ (cc t) ∈ τ '' U := mem_image_of_mem _ htU
  have hmid : τ (cc t) + (L - t) ∈ τ '' U := by
    rcases hcase with hs | ⟨hle0, hstop⟩
    · exact hτ.ordConnected.out hct (hs ⟨by linarith, le_rfl⟩)
        ⟨by linarith [ht.2], by linarith [htτ.2]⟩
    · by_contra hnot
      -- otherwise the curve would pass the stop point `x` before the time `L`
      have hpos : 0 < τ (cc t) + (L - t) := by
        by_contra hle
        exact hnot (hτ.ordConnected.out hct ⟨x, hU, h0⟩ ⟨by linarith [ht.2], not_lt.1 hle⟩)
      have hnonpos : τ (cc t) ≤ 0 := mem_Iic.1 (hle0 hct)
      obtain ⟨c₁, hc₁, hc₁t, hc₁u⟩ := hτ.exists_isTimedCurve hv0 htU t
        (s := Icc t (t - τ (cc t))) fun u hu => hτ.ordConnected.out hct ⟨x, hU, h0⟩
          ⟨by linarith [hu.1], by linarith [hu.2]⟩
      obtain ⟨w, hw1, hw2⟩ := exists_between (show t - τ (cc t) < L by linarith)
      have hdw := hd w (by linarith) hw2
      have heq : EqOn (d w) c₁ (Icc t (t - τ (cc t))) :=
        (hdw.mono (Icc_subset_Icc ht0.le hw1.le)).eqOn hv hv0 hc₁ isPreconnected_Icc
          (t₀ := t) ⟨le_rfl, by linarith⟩
          ((hcomp t w ht0.le (by linarith) hw2).trans hc₁t.symm)
      have hdx : d w (t - τ (cc t)) = x := (heq ⟨by linarith, le_rfl⟩).trans
        (hc₁u _ ⟨by linarith, le_rfl⟩ x hU (by linarith))
      exact hdw.not_isStopPoint (t := t - τ (cc t)) (by linarith) hw1 (hdx.symm ▸ hstop)
  obtain ⟨c₁, hc₁, hc₁t, -⟩ := hτ.exists_isTimedCurve hv0 htU t (s := Icc t L) fun u hu =>
    hτ.ordConnected.out hct hmid ⟨by linarith [hu.1], by linarith [hu.2]⟩
  have hcat := (hd t ht0.le ht.2).concat hv0 ht0.le ht.2.le hc₁ hc₁t.symm hexU
  refine ⟨L, _, hL, hcat, (if_pos ht0.le).trans (hd0 t ht0.le ht.2), ?_⟩
  by_contra hstop
  obtain ⟨L', c', hLL', hc', hc'0⟩ := hcat.extend hv hv0 hL.le hstop
  have hmem : L' ∈ S :=
    ⟨hL.le.trans hLL'.le, c', hc', hc'0.trans ((if_pos ht0.le).trans (hd0 t ht0.le ht.2))⟩
  exact (hLL'.trans_le (le_csSup hbdd hmem)).false

/-- **Global time.**  On a compact connected one-manifold with a boundary point where the field
points inwards there is a smooth injective function with derivative `1` along the field whose
image is a segment `[0, L]`. -/
theorem exists_time_of_isStartPoint [CompactSpace M] [ConnectedSpace M] {p : M}
    (hp : IsStartPoint v p) :
    ∃ (L : ℝ) (φ : M → ℝ), 0 < L ∧ ContMDiff (𝓡∂ 1) 𝓘(ℝ, ℝ) ∞ φ ∧ Injective φ ∧
      range φ = Icc 0 L ∧ ∀ y, mfderiv (𝓡∂ 1) 𝓘(ℝ, ℝ) φ y (v y) = (1 : ℝ) := by
  obtain ⟨L, c, hL, hc, hc0, hstop⟩ := exists_timedCurve_to_stop hv hv0 hp
  have hinj := hc.injOn hv hv0 (hc0.symm ▸ hp)
  -- around each point of the curve the time function reads the time
  have hlocal : ∀ t ∈ Icc 0 L, ∃ (W : Set M) (τ : M → ℝ), IsOpen W ∧ c t ∈ W ∧
      ContMDiffOn (𝓡∂ 1) 𝓘(ℝ, ℝ) ∞ τ W ∧ ∀ z ∈ W,
        mfderiv (𝓡∂ 1) 𝓘(ℝ, ℝ) τ z (v z) = (1 : ℝ) ∧ t + τ z ∈ Icc 0 L ∧ c (t + τ z) = z := by
    intro t ht
    obtain ⟨U, τ, ε, hτ, hU, h0, hε, hside⟩ : ∃ (U : Set M) (τ : M → ℝ) (ε : ℝ),
        IsTimeFunction v U τ ∧ c t ∈ U ∧ τ (c t) = 0 ∧ 0 < ε ∧
          ∀ z ∈ U, |τ z| < ε → t + τ z ∈ Icc 0 L := by
      rcases ht.1.eq_or_lt with h | h
      · obtain ⟨U, τ, hτ, hU, h0, hle, -⟩ := hp
        have hct : c t = p := h ▸ hc0
        refine ⟨U, τ, L, hτ, hct ▸ hU, hct ▸ h0, hL, fun z hz hlt => ?_⟩
        have := mem_Ici.1 (hle ⟨z, hz, rfl⟩)
        rw [abs_lt] at hlt
        constructor <;> linarith
      rcases ht.2.eq_or_lt with h' | h'
      · obtain ⟨U, τ, hτ, hU, h0, hle, -⟩ := hstop
        have hct : c t = c L := congrArg c h'
        refine ⟨U, τ, L, hτ, hct ▸ hU, hct ▸ h0, hL, fun z hz hlt => ?_⟩
        have := mem_Iic.1 (hle ⟨z, hz, rfl⟩)
        rw [abs_lt] at hlt
        constructor <;> linarith
      · obtain ⟨U, τ, hτ, hU, h0, -⟩ := exists_isTimeFunction hv hv0 (c t)
        refine ⟨U, τ, min t (L - t), hτ, hU, h0, lt_min h (by linarith), fun z _ hlt => ?_⟩
        rw [abs_lt] at hlt
        constructor <;> linarith [min_le_left t (L - t), min_le_right t (L - t)]
    refine ⟨U ∩ τ ⁻¹' Ioo (-ε) ε, τ,
      hτ.contMDiffOn.continuousOn.isOpen_inter_preimage hτ.isOpen isOpen_Ioo,
      ⟨hU, by simp [h0, hε]⟩, hτ.contMDiffOn.mono inter_subset_left,
      fun z ⟨hz, hzε⟩ => ⟨hτ.mfderiv_apply z hz, hside z hz (abs_lt.2 hzε), ?_⟩⟩
    have htz := hside z hz (abs_lt.2 hzε)
    obtain ⟨c₁, hc₁, hc₁t, hc₁u⟩ := hτ.exists_isTimedCurve hv0 hU t (s := uIcc t (t + τ z))
      fun u hu => hτ.ordConnected.uIcc_subset (mem_image_of_mem _ hU) (mem_image_of_mem _ hz) (by
        rw [mem_uIcc] at hu ⊢
        rw [h0]
        rcases hu with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · left; constructor <;> linarith
        · right; constructor <;> linarith)
    have heq := (hc.mono (ordConnected_Icc.uIcc_subset ht htz)).eqOn hv hv0 hc₁ isPreconnected_uIcc
      left_mem_uIcc hc₁t.symm right_mem_uIcc
    exact heq.trans (hc₁u _ right_mem_uIcc z hz (by linarith))
  have himg : c '' Icc 0 L = univ := by
    refine IsClopen.eq_univ ⟨(isCompact_Icc.image_of_continuousOn hc.continuousOn).isClosed, ?_⟩
      ((nonempty_Icc.2 hL.le).image c)
    refine isOpen_iff_mem_nhds.2 ?_
    rintro _ ⟨t, ht, rfl⟩
    obtain ⟨W, τ, hWo, htW, -, hW⟩ := hlocal t ht
    exact mem_of_superset (hWo.mem_nhds htW) fun z hz => ⟨_, (hW z hz).2.1, (hW z hz).2.2⟩
  have hsurj : ∀ y, ∃ t ∈ Icc 0 L, c t = y := fun y =>
    (himg.symm ▸ mem_univ y : y ∈ c '' Icc 0 L)
  choose φ hφ hcφ using hsurj
  have hφc : ∀ t ∈ Icc 0 L, φ (c t) = t := fun t ht => hinj (hφ _) ht (hcφ _)
  have hloc : ∀ y, ∃ (W : Set M) (τ : M → ℝ), IsOpen W ∧ y ∈ W ∧
      ContMDiffOn (𝓡∂ 1) 𝓘(ℝ, ℝ) ∞ τ W ∧
      mfderiv (𝓡∂ 1) 𝓘(ℝ, ℝ) τ y (v y) = (1 : ℝ) ∧ ∀ z ∈ W, φ z = φ y + τ z := by
    intro y
    obtain ⟨W, τ, hWo, htW, hsm, hW⟩ := hlocal (φ y) (hφ y)
    rw [hcφ] at htW
    refine ⟨W, τ, hWo, htW, hsm, (hW y htW).1, fun z hz => ?_⟩
    have h := hφc _ (hW z hz).2.1
    rwa [(hW z hz).2.2] at h
  refine ⟨L, φ, hL, fun y => ?_, fun a b hab => ?_, ?_, fun y => ?_⟩
  · obtain ⟨W, τ, hWo, hyW, hsm, -, heq⟩ := hloc y
    exact (((contDiff_const.add contDiff_id).contMDiff.comp_contMDiffOn hsm).congr heq).contMDiffAt
      (hWo.mem_nhds hyW)
  · rw [← hcφ a, hab, hcφ b]
  · exact Subset.antisymm (range_subset_iff.2 hφ) fun t ht => ⟨c t, hφc t ht⟩
  · obtain ⟨W, τ, hWo, hyW, hsm, hd, heq⟩ := hloc y
    have hev : φ =ᶠ[𝓝 y] fun z => φ y + τ z := eventually_of_mem (hWo.mem_nhds hyW) heq
    rw [hev.mfderiv_eq]
    have hτd : MDifferentiableAt (𝓡∂ 1) 𝓘(ℝ, ℝ) τ y :=
      (hsm.contMDiffAt (hWo.mem_nhds hyW)).mdifferentiableAt (by simp)
    have h2 := ((hasMFDerivAt_const (φ y) y).add hτd.hasMFDerivAt).mfderiv
    change mfderiv (𝓡∂ 1) 𝓘(ℝ, ℝ) ((fun _ => φ y) + τ) y (v y) = (1 : ℝ)
    have key : ∀ (A : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ) (w : EuclideanSpace ℝ (Fin 1)),
        A w = 1 → (0 + A) w = 1 := fun A w hA => by simpa using hA
    rw [h2]
    exact key _ (v y) hd

/-- **Global time.**  A compact connected one-manifold with a boundary point and a nowhere
vanishing smooth field has a smooth injective function with derivative `1` along the field whose
image is a segment `[0, L]`. -/
theorem exists_time_of_isBoundaryPoint [CompactSpace M] [ConnectedSpace M] {p : M}
    (hp : (𝓡∂ 1).IsBoundaryPoint p) :
    ∃ (L : ℝ) (φ : M → ℝ), 0 < L ∧ ContMDiff (𝓡∂ 1) 𝓘(ℝ, ℝ) ∞ φ ∧ Injective φ ∧
      range φ = Icc 0 L ∧ ∀ y, mfderiv (𝓡∂ 1) 𝓘(ℝ, ℝ) φ y (v y) = (1 : ℝ) := by
  obtain ⟨U, τ, hτ, hU, h0, htri⟩ := exists_isTimeFunction hv hv0 p
  rcases htri with ⟨hint, -⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact absurd hp hint
  · exact exists_time_of_isStartPoint hv hv0 ⟨U, τ, hτ, hU, h0, h1, h2⟩
  · have hneg := IsStopPoint.neg ⟨U, τ, hτ, hU, h0, h1, h2⟩
    obtain ⟨L, φ, hL, hsm, hinj, hrange, hd⟩ := exists_time_of_isStartPoint
      (v := fun x => -v x) hv.neg_section (fun y => neg_ne_zero.2 (hv0 y)) hneg
    refine ⟨L, fun y => L - φ y, hL, (contDiff_const.sub contDiff_id).contMDiff.comp hsm, fun a b hab => hinj ?_, ?_,
      fun y => ?_⟩
    · simpa using hab
    · rw [show (fun y => L - φ y) = (fun t => L - t) ∘ φ from rfl, range_comp, hrange,
        image_const_sub_Icc, sub_self, sub_zero]
    · have hφd : MDifferentiableAt (𝓡∂ 1) 𝓘(ℝ, ℝ) φ y := hsm.mdifferentiableAt (by simp)
      change mfderiv (𝓡∂ 1) 𝓘(ℝ, ℝ) ((fun _ => L) - φ) y (v y) = (1 : ℝ)
      have key : ∀ (A : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ) (w : EuclideanSpace ℝ (Fin 1)),
          A (-w) = 1 → (0 - A) w = 1 := fun A w hA => by simpa using hA
      rw [((hasMFDerivAt_const L y).sub hφd.hasMFDerivAt).mfderiv]
      exact key _ (v y) (hd y)

end Manifold
