import Canon.Other.Proofs.Lemmas.Manifold.MorseFlow.Splitting.CutSlide
import Mathlib.Topology.TietzeExtension

/-!
# Moving a cut onto a given set of crossed points

A compact set of crossed points which meets each orbit once is carried into the level of a cut by
sliding along the orbits.

## Main results

* `IsFlowCut.exists_homeomorph_shift`: the slide;
* `IsFlowOf.eventually_sides_iff`: near a level the sides are those of the function.
-/

noncomputable section

open Set Filter Function
open scoped Manifold ContDiff Topology

namespace Canon.IsFlowCut

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M] [T2Space M] [CompactSpace M] {X : M → EuclideanSpace ℝ (Fin n)}
  {φ : ℝ → M → M} {h : M → ℝ}

/-- A compact set of crossed points meeting each orbit once is moved into the level by a
homeomorphism; along the orbit of each of its points the sides of the level then change exactly at
that point. -/
theorem exists_homeomorph_shift (hh : IsFlowCut X h)
    (hφ : IsFlowOf φ X) {C : Set M} (hC : IsCompact C) (hCD : C ⊆ crossed φ h)
    (honce : ∀ c ∈ C, ∀ s, φ s c ∈ C → s = 0) :
    ∃ ψ : M ≃ₜ M, ∀ c ∈ C, ∀ s, (φ s c ∈ ψ '' {x | h x ≤ 0} ↔ s ≤ 0) ∧
      (φ s c ∈ ψ '' {x | 0 ≤ h x} ↔ 0 ≤ s) := by
  classical
  set D := crossed φ h
  set T := crossTime φ h
  have hDo : IsOpen D := isOpen_iff_mem_nhds.2 fun x hx => (hh.contMDiffAt_crossTime hφ hx).1
  have hT : ContinuousOn T D := fun x hx =>
    (hh.contMDiffAt_crossTime hφ hx).2.continuousAt.continuousWithinAt
  set π : M → M := fun x => φ (-T x) x
  have hflow : ∀ x ∈ D, ∀ s, φ s x ∈ D ∧ T (φ s x) = T x + s ∧ π (φ s x) = π x := fun x hx s => by
    obtain ⟨h1, h2⟩ := hh.crossTime_flow hφ hx s
    refine ⟨h1, h2, ?_⟩
    change φ (-crossTime φ h (φ s x)) (φ s x) = φ (-crossTime φ h x) x
    rw [h2, ← hφ.map_add]
    ring_nf
  have hπ : ContinuousOn π D := hφ.continuous.comp_continuousOn (hT.neg.prodMk continuousOn_id)
  have hπ0 : ∀ x ∈ D, h (π x) = 0 := fun x hx => apply_crossTime hx
  have hback : ∀ x, φ (T x) (π x) = x := fun x => by
    change φ (T x) (φ (-T x) x) = x
    rw [← hφ.map_add]
    simp [hφ.map_zero]
  -- the time of each point of `C`, as a function on the level
  have hinj : InjOn π C := fun a ha b hb e => by
    have he : φ (T a - T b) b = a := by
      conv_rhs => rw [← hback a, e]
      change φ (T a - T b) b = φ (T a) (φ (-T b) b)
      rw [← hφ.map_add]
      ring_nf
    have h0 := honce b hb _ (he.symm ▸ ha)
    rw [h0, hφ.map_zero] at he
    exact he.symm
  have : CompactSpace C := isCompact_iff_compactSpace.1 hC
  have hemb : Topology.IsClosedEmbedding fun c : C => π c :=
    (((hπ.mono hCD).domRestrict)).isClosedEmbedding fun a b e => Subtype.ext (hinj a.2 b.2 e)
  obtain ⟨σ, hσ⟩ :=
    ContinuousMap.exists_extension hemb ⟨fun c : C => T c, (hT.mono hCD).domRestrict⟩
  have hσC : ∀ c ∈ C, σ (π c) = T c := fun c hc => DFunLike.congr_fun hσ ⟨c, hc⟩
  obtain ⟨A, hA⟩ := (isCompact_univ (X := M)).exists_bound_of_continuousOn σ.continuous.continuousOn
  set R : ℝ := |A| + 1
  have hR : 0 < R := by positivity
  have hσR : ∀ y, |σ y| < R := fun y => by
    have := hA y (mem_univ y)
    rw [Real.norm_eq_abs] at this
    linarith [le_abs_self A]
  set ξ : ℝ → ℝ → ℝ := fun a u => u + a * max 0 (1 - |u| / R)
  have hξ0 : ∀ a, ξ a 0 = a := fun a => by simp [ξ]
  have hξout : ∀ a u, R ≤ |u| → ξ a u = u := fun a u hu => by
    simp only [ξ, max_eq_left (show 1 - |u| / R ≤ 0 by rw [sub_nonpos, le_div_iff₀ hR]; linarith),
      mul_zero, add_zero]
  have hξmono : ∀ a, |a| < R → StrictMono (ξ a) := fun a ha u v huv => by
    have h1 : |max 0 (1 - |u| / R) - max 0 (1 - |v| / R)| ≤ (v - u) / R := by
      refine (abs_max_sub_max_le_abs _ _ 0 |>.trans' (by rw [max_comm 0, max_comm 0])).trans ?_
      rw [show 1 - |u| / R - (1 - |v| / R) = (|v| - |u|) / R by ring, abs_div, abs_of_pos hR]
      gcongr
      exact (abs_abs_sub_abs_le_abs_sub v u).trans (abs_of_pos (sub_pos.2 huv)).le
    have h2 : |a * (max 0 (1 - |u| / R) - max 0 (1 - |v| / R))| ≤ |a| * ((v - u) / R) := by
      rw [abs_mul]; gcongr
    have h3 : |a| * ((v - u) / R) < v - u := by
      rw [mul_div_assoc', div_lt_iff₀ hR]
      nlinarith [sub_pos.2 huv]
    have h4 := (le_abs_self _).trans (h2.trans h3.le)
    have h5 := (le_abs_self _).trans_lt (h2.trans_lt h3)
    simp only [ξ]
    nlinarith
  have hξsurj : ∀ a, Surjective (ξ a) := fun a w => by
    have hc : Continuous (ξ a) := by fun_prop
    set r := max R |w| with hr
    have h1 : ξ a (-r) = -r := hξout a _ (by rw [abs_neg, abs_of_nonneg] <;> simp [r, hR.le])
    have h2 : ξ a r = r := hξout a _ (by rw [abs_of_nonneg] <;> simp [r, hR.le])
    exact intermediate_value_univ (-r) r hc
      ⟨h1.le.trans (by linarith [neg_abs_le w, le_max_right R |w|]),
        le_trans ((le_abs_self w).trans (le_max_right _ _)) h2.ge⟩
  -- the slide
  set d : M → ℝ := fun x => σ (π x) * max 0 (1 - |T x| / R)
  set ψ₀ : M → M := fun x => if x ∈ D then φ (d x) x else x
  have hψin : ∀ x ∈ D, ψ₀ x ∈ D ∧ π (ψ₀ x) = π x ∧ T (ψ₀ x) = ξ (σ (π x)) (T x) := fun x hx => by
    obtain ⟨h1, h2, h3⟩ := hflow x hx (d x)
    simp only [ψ₀, if_pos hx]
    exact ⟨h1, h3, h2⟩
  set S : Set M := (fun q : ℝ × M => φ q.1 q.2) '' (Icc (-R) R ×ˢ {y | h y = 0})
  have hSc : IsClosed S := ((isCompact_Icc.prod (isClosed_eq hh.contMDiff.continuous
    continuous_const).isCompact).image hφ.continuous).isClosed
  have hSD : S ⊆ D := by
    rintro _ ⟨⟨s, y⟩, ⟨-, hy⟩, rfl⟩
    exact (hflow y ⟨0, by rwa [hφ.map_zero]⟩ s).1
  have hid : ∀ x ∉ S, ψ₀ x = x := fun x hx => by
    by_cases hxD : x ∈ D
    · have hT' : R < |T x| := by
        by_contra hle
        exact hx ⟨(T x, π x), ⟨abs_le.1 (not_lt.1 hle), hπ0 x hxD⟩, hback x⟩
      simp [ψ₀, hxD, d, max_eq_left (show 1 - |T x| / R ≤ 0 by
        rw [sub_nonpos, le_div_iff₀ hR]; linarith), hφ.map_zero]
    · simp [ψ₀, hxD]
  have hcont : Continuous ψ₀ := continuous_iff_continuousAt.2 fun x => by
    by_cases hx : x ∈ D
    · have hd : ContinuousOn d D := (σ.continuous.comp_continuousOn hπ).mul
        ((continuous_const.max (continuous_const.sub
          (continuous_abs.div_const R))).comp_continuousOn hT)
      refine ((hφ.continuous.comp_continuousOn (hd.prodMk continuousOn_id)).continuousAt
        (hDo.mem_nhds hx)).congr (eventually_of_mem (hDo.mem_nhds hx) fun y hy => ?_)
      simp [ψ₀, hy]
    · exact continuousAt_id.congr (eventually_of_mem
        (hSc.isOpen_compl.mem_nhds fun h' => hx (hSD h')) fun y hy => (hid y hy).symm)
  have hbij : Bijective ψ₀ := by
    refine ⟨fun a b e => ?_, fun y => ?_⟩
    · by_cases ha : a ∈ D <;> by_cases hb : b ∈ D
      · obtain ⟨-, a2, a3⟩ := hψin a ha
        obtain ⟨-, b2, b3⟩ := hψin b hb
        have hp : π a = π b := by rw [← a2, e, b2]
        have ht : T a = T b := (hξmono _ (hσR (π a))).injective (by rw [← a3, e, b3, hp])
        rw [← hback a, ← hback b, ht, hp]
      · exact absurd ((show b = ψ₀ a from e.trans (if_neg hb) |>.symm) ▸ (hψin a ha).1) hb
      · exact absurd ((show a = ψ₀ b from (if_neg ha).symm.trans e) ▸ (hψin b hb).1) ha
      · simpa [ψ₀, ha, hb] using e
    · by_cases hy : y ∈ D
      · obtain ⟨u, hu⟩ := hξsurj (σ (π y)) (T y)
        refine ⟨φ (u - T y) y, ?_⟩
        obtain ⟨x1, x2, x3⟩ := hflow y hy (u - T y)
        obtain ⟨-, p2, p3⟩ := hψin _ x1
        rw [← hback (ψ₀ _), p2, p3, x2, x3, add_sub_cancel, hu, hback]
      · exact ⟨y, if_neg hy⟩
  let ψ : M ≃ₜ M := Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective ψ₀ hbij) hcont
  refine ⟨ψ, fun c hc s => ?_⟩
  obtain ⟨u, hu⟩ := hξsurj (σ (π c)) (T c + s)
  obtain ⟨x1, x2, x3⟩ := hflow c (hCD hc) (u - T c)
  obtain ⟨-, p2, p3⟩ := hψin _ x1
  have he : ψ₀ (φ (u - T c) c) = φ s c := by
    obtain ⟨-, y2, y3⟩ := hflow c (hCD hc) s
    rw [← hback (ψ₀ _), ← hback (φ s c), p2, p3, x2, x3, y2, y3, add_sub_cancel, hu]
  have hle : u ≤ 0 ↔ s ≤ 0 := by
    rw [← (hξmono _ (hσR (π c))).le_iff_le, hξ0, hu, hσC c hc]
    constructor <;> intro h <;> linarith
  have hge : 0 ≤ u ↔ 0 ≤ s := by
    rw [← (hξmono _ (hσR (π c))).le_iff_le, hξ0, hu, hσC c hc]
    constructor <;> intro h <;> linarith
  have hmem : ∀ P : M → Prop, φ s c ∈ ψ '' {x | P x} ↔ P (φ (u - T c) c) := fun P =>
    ⟨fun ⟨z, hz, hzc⟩ => (hbij.1 (hzc.trans he.symm)) ▸ hz, fun h' => ⟨_, h', he⟩⟩
  have hTx : crossTime φ h (φ (u - T c) c) = u := x2.trans (by ring)
  refine ⟨(hmem _).trans (Iff.trans ?_ hle), (hmem _).trans (Iff.trans ?_ hge)⟩
  · rw [← not_lt, hh.pos_iff hφ x1, hTx, not_lt]
  · rw [le_iff_lt_or_eq, hh.pos_iff hφ x1, eq_comm, hh.eq_zero_iff hφ x1, hTx,
      le_iff_lt_or_eq, eq_comm (a := (0 : ℝ))]

/-- If along each orbit through a point of `S` two sets lie on the two sides of that point, then
near a point of an open set in which `S` is a level of a function increasing along the flow they
are the two sides of that level. -/
theorem _root_.Canon.IsFlowOf.eventually_sides_iff {n : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
    {X : M → EuclideanSpace ℝ (Fin n)} {φ : ℝ → M → M} (hφ : IsFlowOf φ X) {f : M → ℝ}
    (hf : Continuous f) {c : ℝ} {C S N U V : Set M} {q : M}
    (hmono : ∀ x ∈ C, StrictMonoOn (fun s => f (φ s x)) {s | φ s x ∈ C}) (hN : IsOpen N)
    (hNC : N ⊆ C) (hq : q ∈ N) (hqc : f q = c) (hNS : ∀ x ∈ N, f x = c → x ∈ S)
    (hsides : ∀ y ∈ S, ∀ s, (φ s y ∈ U ↔ s ≤ 0) ∧ (φ s y ∈ V ↔ 0 ≤ s)) :
    ∀ᶠ x in 𝓝 q, (x ∈ U ↔ f x ≤ c) ∧ (x ∈ V ↔ c ≤ f x) := by
  obtain ⟨J, hJ, O, hO, hJO⟩ := mem_nhds_prod_iff.1
    ((hN.preimage hφ.continuous).mem_nhds (x := ((0 : ℝ), q)) (by simpa [hφ.map_zero] using hq))
  obtain ⟨r, hr, hrJ⟩ := Metric.nhds_basis_closedBall.mem_iff.1 hJ
  have hin : ∀ s ∈ Icc (-r) r, ∀ x ∈ O, φ s x ∈ N := fun s hs x hx =>
    hJO (show (s, x) ∈ J ×ˢ O from ⟨hrJ (mem_closedBall_zero_iff.2 (abs_le.2 hs)), hx⟩)
  have hcs : ∀ s, Continuous fun x => f (φ s x) := fun s =>
    hf.comp (hφ.continuous.comp (continuous_const.prodMk continuous_id))
  have hq0 : φ 0 q ∈ C := by rw [hφ.map_zero]; exact hNC hq
  have e1 : c < f (φ r q) := by
    simpa [hφ.map_zero, hqc] using hmono q (hNC hq) hq0
      (hNC (hin r ⟨by linarith, le_rfl⟩ q (mem_of_mem_nhds hO))) hr
  have e2 : f (φ (-r) q) < c := by
    simpa [hφ.map_zero, hqc] using hmono q (hNC hq)
      (hNC (hin (-r) ⟨le_rfl, by linarith⟩ q (mem_of_mem_nhds hO))) hq0 (neg_lt_zero.2 hr)
  filter_upwards [hO, ((hcs r).tendsto q).eventually (eventually_gt_nhds e1),
    ((hcs (-r)).tendsto q).eventually (eventually_lt_nhds e2)] with x hx hx1 hx2
  obtain ⟨s, hs, hsx⟩ := intermediate_value_Icc (show -r ≤ r by linarith)
    (hf.comp (hφ.continuous.comp
      (continuous_id.prodMk (continuous_const (y := x))))).continuousOn
    (show c ∈ Icc (f (φ (-r) x)) (f (φ r x)) from ⟨hx2.le, hx1.le⟩)
  obtain ⟨s1, s2⟩ := hsides _ (hNS _ (hin s hs x hx) hsx) (-s)
  rw [hφ.neg_apply] at s1 s2
  have hfs : f (φ s x) = c := hsx
  have hsC : φ s x ∈ C := hNC (hin s hs x hx)
  have h0C : φ 0 x ∈ C := hNC (hin 0 ⟨by linarith, by linarith⟩ x hx)
  have hm := hmono x (hφ.map_zero x ▸ h0C)
  refine ⟨s1.trans ?_, s2.trans ?_⟩
  · rw [← hfs, neg_nonpos]
    simpa [hφ.map_zero] using (hm.le_iff_le h0C hsC).symm
  · rw [← hfs, le_neg, neg_zero]
    simpa [hφ.map_zero] using (hm.le_iff_le hsC h0C).symm

end Canon.IsFlowCut

end
