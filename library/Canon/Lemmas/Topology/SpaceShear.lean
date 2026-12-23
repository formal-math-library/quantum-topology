/-
A shear of a compact space in a chart to three-space.
-/
import Mathlib.Algebra.Order.GroupWithZero.Unbundled.Basic
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Topology.Order.IntermediateValue

/-!
# Shears

In a chart `φ` of an open set of a compact space to `ℝ³` a graph over the first axis can be pushed
along the second axis onto a higher graph by a homeomorphism that moves points only near the swept
strip, by less and less towards the ends of the graph.

## Main results

* `Manifold3.exists_shear`: the homeomorphism.
-/

noncomputable section

open Set Function Filter Topology Metric

namespace Manifold3

/-- The piecewise linear displacement of a line: one at `u`, falling to zero at `u - r` and at
`w + r`. -/
def bump (u w r t : ℝ) : ℝ := max 0 (min ((t - (u - r)) / r) ((w + r - t) / (w + r - u)))

/-- The bump is one at the point `u`. -/
theorem bump_self {u w r : ℝ} (hr : 0 < r) (huw : u ≤ w) : bump u w r u = 1 := by
  have h1 : (u - (u - r)) / r = 1 := by rw [sub_sub_cancel, div_self hr.ne']
  rw [bump, h1, div_self (by linarith : w + r - u ≠ 0), min_self, max_eq_right zero_le_one]

/-- The bump is positive on the open interval about `[u, w]`. -/
theorem bump_pos_iff {u w r t : ℝ} (hr : 0 < r) (huw : u ≤ w) :
    0 < bump u w r t ↔ t ∈ Ioo (u - r) (w + r) := by
  simp [bump, div_pos_iff_of_pos_right hr,
    div_pos_iff_of_pos_right (by linarith : 0 < w + r - u)]

/-- A shift by at most `w - u` times the bump keeps the order of the line. -/
theorem strictMono_add_bump {u w r c : ℝ} (hr : 0 < r) (hc : 0 ≤ c) (hcw : c ≤ w - u) :
    StrictMono fun t => t + c * bump u w r t := by
  have h : (fun t => t + c * bump u w r t) = fun t =>
      max t (min (t + c * ((t - (u - r)) / r)) (t + c * ((w + r - t) / (w + r - u)))) := by
    funext t
    rw [bump, mul_max_of_nonneg _ _ hc, mul_zero, mul_min_of_nonneg _ _ hc, ← max_add_add_left,
      ← min_add_add_left, add_zero]
  rw [h]
  intro a b hab
  refine max_lt_max hab (min_lt_min ?_ ?_)
  · have : (a - (u - r)) / r ≤ (b - (u - r)) / r := div_le_div_of_nonneg_right (by linarith) hr.le
    nlinarith
  · have hd : 0 < w + r - u := by linarith
    show a + c * ((w + r - a) / (w + r - u)) < b + c * ((w + r - b) / (w + r - u))
    have hc1 : c / (w + r - u) < 1 := (div_lt_one hd).2 (by linarith)
    have : a + c * ((w + r - a) / (w + r - u)) - (b + c * ((w + r - b) / (w + r - u))) =
        (a - b) * (1 - c / (w + r - u)) := by ring
    nlinarith [mul_neg_of_neg_of_pos (sub_neg.2 hab) (sub_pos.2 hc1)]

/-- A number within `r` of an interval is within `r` of one of its points. -/
theorem exists_mem_Icc_abs_sub_le {u v r t : ℝ} (hr : 0 ≤ r) (huv : u ≤ v) (hlo : u - r ≤ t)
    (hhi : t ≤ v + r) : ∃ l ∈ Icc (0 : ℝ) 1, |t - (u + l * (v - u))| ≤ r := by
  rcases lt_or_ge t u with h | h
  · exact ⟨0, by simp, by rw [abs_le]; constructor <;> linarith⟩
  rcases lt_or_ge v t with h' | h'
  · exact ⟨1, by simp, by rw [abs_le]; constructor <;> linarith⟩
  rcases eq_or_lt_of_le huv with he | hlt
  · exact ⟨0, by simp, by rw [abs_le]; constructor <;> linarith⟩
  · refine ⟨(t - u) / (v - u), ⟨div_nonneg (by linarith) (by linarith),
      (div_le_one (by linarith)).2 (by linarith)⟩, ?_⟩
    rw [div_mul_cancel₀ _ (by linarith : v - u ≠ 0)]
    simpa using hr

variable {M : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M]

/-- **Shears.** Let `φ` be injective and open on an open set `O` and `f ≥ 0` continuous. When over
every `s` in `(-1, 1)` the segment from `(s, u s, 0)` to `(s, v s, 0)` is the image of points of
`O` with `f = 0`, and a point with `f = 0` over `(±1, 0, 0)` is determined by its image, some
homeomorphism fixing the complement of `O` takes those points over `(s, u s, 0)` to those over
`(s, v s, 0)`. -/
theorem exists_shear {φ : M → Fin 3 → ℝ} (hφ : Continuous φ) {O : Set M} (hO : IsOpen O)
    (hinj : InjOn φ O) (hopen : ∀ U ⊆ O, IsOpen U → IsOpen (φ '' U))
    {f : M → ℝ} (hf : Continuous f) (hf0 : ∀ p, 0 ≤ f p) {u v : ℝ → ℝ} (hu : Continuous u)
    (hv : Continuous v) (huv : ∀ s, |s| < 1 → 0 ≤ u s ∧ u s ≤ v s ∧ v s ≤ 1 - |s|)
    (hseg : ∀ s, |s| < 1 → ∀ t ∈ Icc (u s) (v s), ∃ q ∈ O, f q = 0 ∧ φ q = ![s, t, 0])
    (hend : ∀ p p', f p = 0 → f p' = 0 → |φ p 0| = 1 → φ p 1 = 0 → φ p 2 = 0 → φ p' = φ p →
      p' = p) :
    ∃ Φ : M ≃ₜ M, (∀ p ∉ O, Φ p = p) ∧
      ∀ p ∈ O, f p = 0 → ∀ s, |s| < 1 → φ p = ![s, u s, 0] →
        Φ p ∈ O ∧ f (Φ p) = 0 ∧ φ (Φ p) = ![s, v s, 0] := by
  classical
  rcases isEmpty_or_nonempty M with hM | hM
  · exact ⟨Homeomorph.refl M, fun p _ => rfl, fun p => isEmptyElim p⟩
  set O' : Set M := O ∩ {p | f p < 1 - |φ p 0|}
  have hO' : IsOpen O' := hO.inter (isOpen_lt hf (continuous_const.sub
    (continuous_abs.comp ((continuous_apply 0).comp hφ))))
  have hinj' : InjOn φ O' := hinj.mono inter_subset_left
  set U := φ '' O'
  have hU : IsOpen U := hopen _ inter_subset_left hO'
  have hUs : ∀ y ∈ U, |y 0| < 1 := by
    rintro _ ⟨p, ⟨-, hp⟩, rfl⟩
    have := hf0 p
    change f p < 1 - |φ p 0| at hp
    linarith
  have hUc : (Uᶜ).Nonempty := by
    refine nonempty_compl.2 fun h => noncompact_univ (Fin 3 → ℝ) ?_
    exact (isCompact_univ.image hφ).of_isClosed_subset isClosed_univ
      (h ▸ image_mono (subset_univ O'))
  -- the margin
  let k : ℝ → ℝ → Fin 3 → ℝ := fun s l => ![s, u s + l * (v s - u s), 0]
  have hk : Continuous (uncurry k) := by
    refine continuous_pi fun i => ?_
    fin_cases i <;> simp [k, uncurry] <;> fun_prop
  let D : ℝ → ℝ := fun s => sInf ((fun l => infDist (k s l) Uᶜ) '' Icc 0 1)
  have hD : Continuous D := isCompact_Icc.continuous_sInf ((continuous_infDist_pt _).comp hk)
  have hkU : ∀ s, |s| < 1 → ∀ l ∈ Icc (0 : ℝ) 1, k s l ∈ U := by
    intro s hs l hl
    obtain ⟨h0, h1, h2⟩ := huv s hs
    obtain ⟨q, hqO, hqf, hqφ⟩ := hseg s hs (u s + l * (v s - u s))
      ⟨by nlinarith [hl.1], by nlinarith [hl.2]⟩
    exact ⟨q, ⟨hqO, by simp [hqf, hqφ, sub_pos.2 hs]⟩, hqφ⟩
  have hDpos : ∀ s, |s| < 1 → 0 < D s := by
    intro s hs
    obtain ⟨l, hl, hle⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_sInf_image_eq
      (nonempty_Icc.2 zero_le_one)
      ((continuous_infDist_pt Uᶜ).comp (hk.comp (Continuous.prodMk_right s))).continuousOn
    show 0 < D s
    rw [show D s = infDist (k s l) Uᶜ from hle]
    exact (hU.isClosed_compl.notMem_iff_infDist_pos hUc).1 fun h => h (hkU s hs l hl)
  have hDle : ∀ s, ∀ l ∈ Icc (0 : ℝ) 1, D s ≤ infDist (k s l) Uᶜ := fun s l hl =>
    csInf_le ⟨0, by rintro _ ⟨l, -, rfl⟩; exact infDist_nonneg⟩ (mem_image_of_mem _ hl)
  let r : ℝ → ℝ := fun s => min (D s / 4) ((1 - |s|) / 4)
  have hr : Continuous r := (hD.div_const 4).min (by fun_prop)
  have hrpos : ∀ s, |s| < 1 → 0 < r s := fun s hs =>
    lt_min (by linarith [hDpos s hs]) (by linarith)
  -- the shear
  let g : (Fin 3 → ℝ) → ℝ := fun y =>
    (v (y 0) - u (y 0)) * max 0 (1 - |y 2| / r (y 0)) * bump (u (y 0)) (v (y 0)) (r (y 0)) (y 1)
  let F : (Fin 3 → ℝ) → (Fin 3 → ℝ) := fun y => ![y 0, y 1 + g y, y 2]
  let S : Set (Fin 3 → ℝ) := {y | |y 0| < 1 ∧ |y 2| < r (y 0) ∧
    y 1 ∈ Ioo (u (y 0) - r (y 0)) (v (y 0) + r (y 0))}
  have hoff : ∀ y : Fin 3 → ℝ, |y 0| < 1 → y ∉ S → F y = y := by
    intro y hy hyS
    have hg : g y = 0 := by
      by_cases h : |y 2| < r (y 0)
      · have : ¬ 0 < bump (u (y 0)) (v (y 0)) (r (y 0)) (y 1) := fun h' =>
          hyS ⟨hy, h, (bump_pos_iff (hrpos _ hy) (huv _ hy).2.1).1 h'⟩
        simp [g, le_antisymm (not_lt.1 this) (le_max_left _ _)]
      · have : 1 - |y 2| / r (y 0) ≤ 0 := by
          rw [sub_nonpos, le_div_iff₀ (hrpos _ hy), one_mul]
          exact not_lt.1 h
        simp [g, max_eq_left this]
    funext i
    fin_cases i <;> simp [F, hg]
  have hfac : ∀ y : Fin 3 → ℝ, |y 0| < 1 → 0 ≤ (v (y 0) - u (y 0)) * max 0 (1 - |y 2| / r (y 0)) ∧
      (v (y 0) - u (y 0)) * max 0 (1 - |y 2| / r (y 0)) ≤ v (y 0) - u (y 0) := by
    intro y hy
    obtain ⟨-, h1, -⟩ := huv _ hy
    refine ⟨mul_nonneg (by linarith) (le_max_left _ _), mul_le_of_le_one_right (by linarith) ?_⟩
    exact max_le zero_le_one (sub_le_self _ (div_nonneg (abs_nonneg _) (hrpos _ hy).le))
  have hmono : ∀ s σ : ℝ, |s| < 1 → StrictMono fun t => F ![s, t, σ] 1 := by
    intro s σ hs
    have h := hfac ![s, 0, σ] (by simpa using hs)
    exact strictMono_add_bump (hrpos s hs) h.1 h.2
  have hSU : ∀ y ∈ S, y ∈ U := by
    rintro y ⟨hy, h2, h1⟩
    obtain ⟨l, hl, hlt⟩ :=
      exists_mem_Icc_abs_sub_le (hrpos _ hy).le (huv _ hy).2.1 h1.1.le h1.2.le
    have hdist : dist (k (y 0) l) y ≤ r (y 0) := by
      refine (dist_pi_le_iff (hrpos _ hy).le).2 fun i => ?_
      rw [Real.dist_eq]
      fin_cases i <;> simp [k]
      · exact (hrpos _ hy).le
      · rwa [abs_sub_comm]
      · exact h2.le
    by_contra hyU
    have h3 : D (y 0) ≤ r (y 0) :=
      ((hDle _ l hl).trans (infDist_le_dist_of_mem hyU)).trans hdist
    have h4 : r (y 0) ≤ D (y 0) / 4 := min_le_left _ _
    linarith [hDpos _ hy]
  have hFeq : ∀ y, F y 0 = y 0 ∧ F y 2 = y 2 := fun y => by simp [F]
  have hvec : ∀ y : Fin 3 → ℝ, y = ![y 0, y 1, y 2] := fun y => by
    funext i; fin_cases i <;> rfl
  have hFS : ∀ y ∈ S, F y ∈ S := by
    rintro y ⟨hy, h2, h1⟩
    refine ⟨hy, by simpa [F] using h2, ?_⟩
    obtain ⟨h0, huv', -⟩ := huv _ hy
    have hm := hmono (y 0) (y 2) hy
    have hfix : ∀ t, t ∉ Ioo (u (y 0) - r (y 0)) (v (y 0) + r (y 0)) →
        F ![y 0, t, y 2] 1 = t := fun t ht =>
      congrFun (hoff _ (by simpa using hy) fun h => ht (by simpa using h.2.2)) 1
    have hl := hm h1.1
    have hh := hm h1.2
    simp only [hfix _ fun h => lt_irrefl _ h.1, ← hvec] at hl
    simp only [hfix _ fun h => lt_irrefl _ h.2, ← hvec] at hh
    simpa [F] using And.intro hl hh
  have hFU : MapsTo F U U := fun y hy => by
    by_cases hyS : y ∈ S
    · exact hSU _ (hFS y hyS)
    · rwa [hoff y (hUs y hy) hyS]
  have hFbij : BijOn F U U := by
    refine ⟨hFU, fun y hy y' hy' h => ?_, fun y hy => ?_⟩
    · have h0 : y 0 = y' 0 := by simpa [(hFeq _).1] using congrFun h 0
      have h2 : y 2 = y' 2 := by simpa [(hFeq _).2] using congrFun h 2
      have h1 := congrFun h 1
      rw [hvec y, hvec y', ← h0, ← h2] at h1
      rw [hvec y, hvec y', ← h0, ← h2, (hmono _ _ (hUs y hy)).injective h1]
    · by_cases hyS : y ∈ S
      · obtain ⟨hy0, h2, h1⟩ := id hyS
        have hr0 := hrpos _ hy0
        let G : ℝ → ℝ := fun t => F ![y 0, t, y 2] 1
        have hG : Continuous G := by
          simp only [G, F, g, bump, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
          fun_prop
        have hend' : ∀ t, t ∉ Ioo (u (y 0) - r (y 0)) (v (y 0) + r (y 0)) → G t = t := fun t ht =>
          congrFun (hoff _ (by simpa using hy0) fun h => ht (by simpa using h.2.2)) 1
        obtain ⟨t, -, ht⟩ := intermediate_value_Icc (show u (y 0) - r (y 0) ≤ v (y 0) + r (y 0) by
            linarith [(huv _ hy0).2.1]) hG.continuousOn
          (show y 1 ∈ Icc (G (u (y 0) - r (y 0))) (G (v (y 0) + r (y 0))) by
            rw [hend' _ fun h => lt_irrefl _ h.1, hend' _ fun h => lt_irrefl _ h.2]
            exact ⟨h1.1.le, h1.2.le⟩)
        have hF : F ![y 0, t, y 2] = y := by
          funext i
          fin_cases i
          · simp [F]
          · exact ht
          · simp [F]
        refine ⟨![y 0, t, y 2], ?_, hF⟩
        by_cases htS : ![y 0, t, y 2] ∈ S
        · exact hSU _ htS
        · rwa [← hoff _ (by simpa using hy0) htS, hF]
      · exact ⟨y, hy, hoff y (hUs y hy) hyS⟩
  have hFc : ContinuousOn F U := by
    have h0 : ∀ y ∈ U, r (y 0) ≠ 0 := fun y hy => (hrpos _ (hUs y hy)).ne'
    have h0' : ∀ y ∈ U, v (y 0) + r (y 0) - u (y 0) ≠ 0 := fun y hy => by
      have := (huv _ (hUs y hy)).2.1
      linarith [hrpos _ (hUs y hy)]
    refine continuousOn_pi.2 fun i => ?_
    fin_cases i <;> simp [F, g, bump] <;> fun_prop (disch := assumption)
  -- back in the space
  let ψ : (Fin 3 → ℝ) → M := invFunOn φ O'
  have hψmem : ∀ y ∈ U, ψ y ∈ O' := fun y hy => invFunOn_mem hy
  have hφψ : ∀ y ∈ U, φ (ψ y) = y := fun y hy => invFunOn_eq hy
  have hψφ : ∀ p ∈ O', ψ (φ p) = p := fun p hp => hinj'.leftInvOn_invFunOn hp
  have hψc : ContinuousOn ψ U := by
    refine (continuousOn_open_iff hU).2 fun V hV => ?_
    have : U ∩ ψ ⁻¹' V = φ '' (O' ∩ V) := by
      ext y
      constructor
      · rintro ⟨hy, hyV⟩
        exact ⟨ψ y, ⟨hψmem y hy, hyV⟩, hφψ y hy⟩
      · rintro ⟨p, ⟨hp, hpV⟩, rfl⟩
        exact ⟨mem_image_of_mem φ hp, show ψ (φ p) ∈ V from (hψφ p hp).symm ▸ hpV⟩
    rw [this]
    exact hopen _ (inter_subset_left.trans inter_subset_left) (hO'.inter hV)
  let Φ : M → M := fun p => if p ∈ O' then ψ (F (φ p)) else p
  have hΦin : ∀ p ∈ O', Φ p ∈ O' ∧ φ (Φ p) = F (φ p) := fun p hp => by
    have hFp := hFU (mem_image_of_mem φ hp)
    simp only [Φ, if_pos hp]
    exact ⟨hψmem _ hFp, hφψ _ hFp⟩
  have hΦout : ∀ p ∉ O', Φ p = p := fun p hp => if_neg hp
  have hΦstill : ∀ p, φ p ∉ S → Φ p = p := fun p hp => by
    by_cases hp' : p ∈ O'
    · obtain ⟨h1, h2⟩ := hΦin p hp'
      exact hinj' h1 hp' (h2.trans (hoff _ (hUs _ (mem_image_of_mem φ hp')) hp))
    · exact hΦout p hp'
  have hbij : Bijective Φ := by
    refine ⟨fun p q h => ?_, fun q => ?_⟩
    · by_cases hp : p ∈ O' <;> by_cases hq : q ∈ O'
      · refine hinj' hp hq (hFbij.injOn (mem_image_of_mem φ hp) (mem_image_of_mem φ hq) ?_)
        rw [← (hΦin p hp).2, h, (hΦin q hq).2]
      · exact absurd (hΦout q hq ▸ h ▸ (hΦin p hp).1) hq
      · exact absurd (hΦout p hp ▸ h.symm ▸ (hΦin q hq).1) hp
      · rwa [hΦout p hp, hΦout q hq] at h
    · by_cases hq : q ∈ O'
      · obtain ⟨y, hy, hyq⟩ := hFbij.surjOn (mem_image_of_mem φ hq)
        refine ⟨ψ y, hinj' (hΦin _ (hψmem y hy)).1 hq ?_⟩
        rw [(hΦin _ (hψmem y hy)).2, hφψ y hy, hyq]
      · exact ⟨q, hΦout q hq⟩
  have hcont : Continuous Φ := by
    refine continuous_iff_continuousAt.2 fun p => ?_
    by_cases hp : p ∈ O'
    · have hc : ContinuousOn (fun q => ψ (F (φ q))) O' :=
        hψc.comp (hFc.comp hφ.continuousOn (mapsTo_image φ O')) fun q hq =>
          hFU (mem_image_of_mem φ hq)
      exact (hc.continuousAt (hO'.mem_nhds hp)).congr
        (eventuallyEq_of_mem (hO'.mem_nhds hp) fun q hq => (if_pos hq).symm)
    by_cases hmv : p ∈ closure {q | q ∈ O' ∧ φ q ∈ S}
    swap
    · refine continuousAt_id.congr ((eventuallyEq_of_mem
        (isClosed_closure.isOpen_compl.mem_nhds hmv) fun q hq => ?_))
      by_cases hq' : q ∈ O'
      · exact (hΦstill q fun h => hq (subset_closure ⟨hq', h⟩)).symm
      · exact (hΦout q hq').symm
    -- the points over the ends
    have hclosed : ∀ {a b : M → ℝ}, Continuous a → Continuous b →
        (∀ q, q ∈ O' ∧ φ q ∈ S → a q ≤ b q) → a p ≤ b p := fun ha hb h =>
      closure_minimal h (isClosed_le ha hb) hmv
    have hc : ∀ i : Fin 3, Continuous fun q => φ q i := fun i => (continuous_apply i).comp hφ
    have hs1 : |φ p 0| ≤ 1 :=
      hclosed (continuous_abs.comp (hc 0)) continuous_const fun q h => h.2.1.le
    have hp1 : |φ p 0| = 1 := by
      by_contra hne
      have hlt : |φ p 0| < 1 := lt_of_le_of_ne hs1 hne
      have hσ : |φ p 2| ≤ r (φ p 0) :=
        hclosed (continuous_abs.comp (hc 2)) (hr.comp (hc 0)) fun q h => h.2.2.1.le
      have hlo : u (φ p 0) - r (φ p 0) ≤ φ p 1 :=
        hclosed ((hu.comp (hc 0)).sub (hr.comp (hc 0))) (hc 1) fun q h => h.2.2.2.1.le
      have hhi : φ p 1 ≤ v (φ p 0) + r (φ p 0) :=
        hclosed (hc 1) ((hv.comp (hc 0)).add (hr.comp (hc 0))) fun q h => h.2.2.2.2.le
      -- the image is still near the swept segment
      have hyU : φ p ∈ U := by
        have hr0 := hrpos _ hlt
        obtain ⟨l, hl, hll⟩ := exists_mem_Icc_abs_sub_le hr0.le (huv _ hlt).2.1 hlo hhi
        by_contra hyU
        have hd : dist (k (φ p 0) l) (φ p) ≤ r (φ p 0) := by
          refine (dist_pi_le_iff hr0.le).2 fun i => ?_
          rw [Real.dist_eq]
          fin_cases i <;> simp [k]
          · exact hr0.le
          · rwa [abs_sub_comm]
          · exact hσ
        have : D (φ p 0) ≤ r (φ p 0) :=
          ((hDle _ l hl).trans (infDist_le_dist_of_mem hyU)).trans hd
        linarith [show r (φ p 0) ≤ D (φ p 0) / 4 from min_le_left _ _, hDpos _ hlt]
      -- two preimages would contradict injectivity
      obtain ⟨q, hq, hqp⟩ := hyU
      obtain ⟨A, B, hA, hB, hqA, hpB, hAB⟩ := t2_separation (fun h : q = p => hp (h ▸ hq))
      have himg : φ '' (O' ∩ A) ∈ 𝓝 (φ p) := hqp ▸ (hopen _
        (inter_subset_left.trans inter_subset_left) (hO'.inter hA)).mem_nhds
        (mem_image_of_mem φ ⟨hq, hqA⟩)
      obtain ⟨z, hz, hzW, -⟩ := mem_closure_iff_nhds.1 hmv _
        (inter_mem (hB.mem_nhds hpB) (hφ.continuousAt.preimage_mem_nhds himg))
      obtain ⟨z', ⟨hz', hz'A⟩, hzz'⟩ := hz.2
      exact disjoint_left.1 hAB hz'A ((hinj' hz' hzW hzz').symm ▸ hz.1)
    have hzero : ∀ {a : M → ℝ}, Continuous a →
        (∀ q, q ∈ O' ∧ φ q ∈ S → a q ≤ 2 * (1 - |φ q 0|)) → a p ≤ 0 := fun ha h => by
      have := hclosed ha (continuous_const.mul (continuous_const.sub
        (continuous_abs.comp (hc 0)))) h
      simpa [hp1] using this
    have hbound : ∀ q, φ q ∈ S → |φ q 1| + |φ q 2| ≤ 2 * (1 - |φ q 0|) := by
      rintro q ⟨h0, h2, h1⟩
      have h4 : r (φ q 0) ≤ (1 - |φ q 0|) / 4 := min_le_right _ _
      obtain ⟨hu0, -, hv1⟩ := huv _ h0
      have : |φ q 1| ≤ 1 - |φ q 0| + r (φ q 0) :=
        abs_le.2 ⟨by linarith [h1.1], by linarith [h1.2]⟩
      linarith
    have hfp : f p = 0 := le_antisymm (hzero hf fun q hq => by
      have h : f q < 1 - |φ q 0| := hq.1.2
      linarith [hUs _ (mem_image_of_mem φ hq.1), hf0 q]) (hf0 p)
    have h12 : |φ p 1| + |φ p 2| = 0 := le_antisymm (hzero
      ((continuous_abs.comp (hc 1)).add (continuous_abs.comp (hc 2))) fun q hq => hbound q hq.2)
      (by positivity)
    have h1z : φ p 1 = 0 := abs_eq_zero.1 (by linarith [abs_nonneg (φ p 1), abs_nonneg (φ p 2)])
    have h2z : φ p 2 = 0 := abs_eq_zero.1 (by linarith [abs_nonneg (φ p 1), abs_nonneg (φ p 2)])
    -- how far a point is from `p`, and what bounds it after the shear
    let e : M → ℝ := fun z => f z + |φ z 0 - φ p 0| + |φ z 1| + |φ z 2|
    let E : M → ℝ := fun z => e z + 3 * |(1 - |φ z 0|)|
    have he : Continuous e := by fun_prop
    have hE : Continuous E := by fun_prop
    have hep : ∀ z, z ≠ p → 0 < e z := fun z hz => by
      by_contra hle
      have h0 := abs_nonneg (φ z 0 - φ p 0)
      have h1 := abs_nonneg (φ z 1)
      have h2 := abs_nonneg (φ z 2)
      have := hf0 z
      simp only [e, not_lt] at hle
      have e0 : φ z 0 = φ p 0 := sub_eq_zero.1 (abs_eq_zero.1 (by linarith))
      have e1 : φ z 1 = φ p 1 := (abs_eq_zero.1 (by linarith)).trans h1z.symm
      have e2 : φ z 2 = φ p 2 := (abs_eq_zero.1 (by linarith)).trans h2z.symm
      refine hz (hend p z hfp (by linarith) hp1 h1z h2z (funext fun i => ?_))
      fin_cases i
      exacts [e0, e1, e2]
    have hEp : E p = 0 := by simp [E, e, hfp, hp1, h1z, h2z]
    have hbd : ∀ q, e (Φ q) ≤ E q := fun q => by
      by_cases hq : q ∈ O' ∧ φ q ∈ S
      · obtain ⟨hq', hqS⟩ := hq
        obtain ⟨hΦq, hφΦ⟩ := hΦin q hq'
        have hb := hbound (Φ q) (by rw [hφΦ]; exact hFS _ hqS)
        have hfl : f (Φ q) < 1 - |φ (Φ q) 0| := hΦq.2
        have h00 : φ (Φ q) 0 = φ q 0 := by rw [hφΦ]; exact (hFeq _).1
        rw [h00] at hb hfl
        simp only [e, E, h00]
        linarith [le_abs_self (1 - |φ q 0|), hf0 q, abs_nonneg (φ q 1), abs_nonneg (φ q 2)]
      · have : Φ q = q := by
          by_cases hq' : q ∈ O'
          · exact hΦstill q fun h => hq ⟨hq', h⟩
          · exact hΦout q hq'
        rw [this]
        simp only [E]
        linarith [abs_nonneg (1 - |φ q 0|)]
    rw [ContinuousAt, hΦout p hp, _root_.tendsto_nhds]
    intro N hN hpN
    rcases (Nᶜ).eq_empty_or_nonempty with h0 | h0
    · simp [compl_empty_iff.1 h0]
    obtain ⟨z, hz, hmin⟩ := hN.isClosed_compl.isCompact.exists_isMinOn h0 he.continuousOn
    refine mem_of_superset ((isOpen_lt hE continuous_const).mem_nhds
      (show E p < e z by rw [hEp]; exact hep z fun h => hz (h ▸ hpN))) fun q hq => ?_
    by_contra hqN
    exact absurd ((hmin hqN).trans (hbd q)) (not_le.2 hq)
  refine ⟨hcont.homeoOfEquivCompactToT2 (f := Equiv.ofBijective Φ hbij),
    fun p hp => hΦout p fun h => hp h.1, fun p hp hfp s hs hps => ?_⟩
  have hp' : p ∈ O' := ⟨hp, by simp [hfp, hps, sub_pos.2 hs]⟩
  obtain ⟨hΦp, hφΦ⟩ := hΦin p hp'
  show Φ p ∈ O ∧ f (Φ p) = 0 ∧ φ (Φ p) = _
  obtain ⟨h0, h1, -⟩ := huv s hs
  have htarget : φ (Φ p) = ![s, v s, 0] := by
    rw [hφΦ, hps]
    funext i
    fin_cases i <;> simp [F, g, bump_self (hrpos s hs) h1]
  obtain ⟨q, hqO, hqf, hqφ⟩ := hseg s hs (v s) ⟨h1, le_rfl⟩
  have hqp : q = Φ p := hinj hqO hΦp.1 (hqφ.trans htarget.symm)
  exact ⟨hΦp.1, hqp ▸ hqf, htarget⟩

end Manifold3

end
