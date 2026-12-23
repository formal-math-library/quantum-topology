/-
The domain of a class upstairs of a local biholomorphism, summed over the fibres.
-/
import Canon.Lemmas.FloerAnalysis.NICE.ModelEmbedded
import Canon.Lemmas.SymmetricProduct.Basic
import Canon.Lemmas.Sutured.Decomposition.FibreSum
import Canon.Lemmas.Sutured.Decomposition.IndexAlong

/-!
# Domains pushed forward

Let a local biholomorphism with finite fibres carry the curves of a pair upstairs onto those of a
pair downstairs.  The sum over the fibres of a function upstairs with compact support that is
constant on the regions is constant on the regions downstairs, and at a crossing its four values
have the sum of the alternating sums at the points over it: at such a point that is no crossing
upstairs the function does not jump along one of the two lines, so adds nothing.  So the sum has
the corners of the images of the two ends, and by the index along the map its index sum on a
refinement of the pair is four times the index upstairs.

## Main results

* `FloerAnalysis.Sheet.isRegionConstant_fibreSum`: the sum is constant on regions.
* `FloerAnalysis.Sheet.hasDefect_fibreSum`: it has the corners of the images.
* `FloerAnalysis.Sheet.indexSum_fibreSum`: its index sum on a refinement.
-/

noncomputable section

open Set Filter Metric Topology HeegaardFloer HeegaardFloer.CurveFamily
open scoped Manifold ContDiff

namespace FloerAnalysis.Sheet

open Cells Cells.CurvePair

variable {S T : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]
  [TopologicalSpace T] [ChartedSpace ℂ T] [RiemannSurface T] {d n : ℕ} {π : T → S}
  {P₀ : CurvePair S d} {Q : CurvePair T d} (hQ : ∀ c i, π ∘ Q.curve c i = P₀.curve c i)
include hQ

omit [RiemannSurface S] [RiemannSurface T] in
/-- The curves upstairs lie over those downstairs. -/
theorem mem_union_of_mem {c : Bool} {z : T} (h : z ∈ Q.union c) : π z ∈ P₀.union c := by
  obtain ⟨i, t, rfl⟩ := mem_iUnion.1 h
  exact mem_iUnion.2 ⟨i, t, (congrFun (hQ c i) t).symm⟩

omit [RiemannSurface S] [RiemannSurface T] in
/-- A point over a point off the curves is off them. -/
theorem mem_off_of_mem_off {z : T} (h : π z ∈ P₀.off) : z ∈ Q.off :=
  Q.mem_off_iff.2 fun c hc => P₀.mem_off_iff.1 h c (mem_union_of_mem hQ hc)

omit hQ [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [TopologicalSpace T]
  [ChartedSpace ℂ T] [RiemannSurface T] in
/-- The sums of two functions that agree off the curves agree there. -/
theorem fibreSum_congr {f f' : T → ℤ} {q : S} (h : ∀ z, π z = q → f z = f' z) :
    fibreSum π f q = fibreSum π f' q :=
  finsum_mem_congr rfl h

variable (hπ : IsLocalDiffeomorph 𝓘(ℂ) 𝓘(ℂ) ω π) (hfib : ∀ q, (π ⁻¹' {q}).Finite) {f : T → ℤ}
  (hf : Q.IsRegionConstant f) {K : Set T} (hK : IsCompact K)
  (hsupp : ∀ z ∈ Q.off, z ∉ K → f z = 0)
include hπ hfib hf hK hsupp

/-- **The sum over the fibres is constant on the regions.** -/
theorem isRegionConstant_fibreSum : P₀.IsRegionConstant (fibreSum π f) := by
  intro q hq r hr
  have hloc : ∀ s ∈ P₀.off, ∀ᶠ s' in 𝓝 s, fibreSum π f s' = fibreSum π f s := fun s hs =>
    eventually_fibreSum_eq hπ.isLocalHomeomorph hK P₀.isOpen_off
      (fun z hzK hzO => hsupp z (mem_off_of_mem_off hQ hzO) hzK) hs (hfib s) fun z hz => by
      have hzo : z ∈ Q.off := mem_off_of_mem_off hQ (hz ▸ hs)
      filter_upwards [(Q.isOpen_regionOf z).mem_nhds (mem_connectedComponentIn hzo)] with w hw
      exact hf z hzo w hw
  have hcont : ContinuousOn (fibreSum π f) (P₀.regionOf q) := fun s hs =>
    (continuousAt_const.congr
      ((hloc s (connectedComponentIn_subset _ _ hs)).mono fun _ h => h.symm)).continuousWithinAt
  exact isPreconnected_connectedComponentIn.constant hcont hr (mem_connectedComponentIn hq)

/-- **The corners of the sum.**  It has at every crossing the corners of the images of two
tuples of which the function upstairs has the corners. -/
theorem hasDefect_fibreSum {x y : SymmetricProductSpace T d}
    (hx : x ∈ torus (Q.circles false) ∩ torus (Q.circles true))
    (hy : y ∈ torus (Q.circles false) ∩ torus (Q.circles true)) (hdef : Q.HasDefect x y f) :
    P₀.HasDefect (SymmetricProductSpace.map π x) (SymmetricProductSpace.map π y)
      (fibreSum π f) := by
  classical
  intro p
  have hg := isRegionConstant_fibreSum hQ hπ hfib hf hK hsupp
  set F := P₀.frame p
  set f' := Q.off.indicator f
  have hf' : ∀ w ∈ Q.off, f' w = f w := fun w hw => indicator_of_mem hw f
  set Z := (hfib (p : S)).toFinset
  have hZ : ∀ z, z ∈ Z ↔ π z = (p : S) := fun z => (hfib _).mem_toFinset
  -- a sheet at every point, at a crossing one that carries the curves
  have hsheet : ∀ z, ∃ e : OpenPartialHomeomorph T S, z ∈ e.source ∧ EqOn π e e.source ∧
      (z ∈ Q.crossings → IsHolomorphic e ∧
        CarriesCurves e (P₀.circles false) (P₀.circles true) (Q.circles false) (Q.circles true) ∧
        ∃ ι : Bool → Fin d → Fin d, ∀ c k θ, P₀.path c k θ ∈ e.target →
          e.symm (P₀.path c k θ) = Q.path c (ι c k) θ) := fun z => by
    by_cases hz : z ∈ Q.crossings
    · obtain ⟨i, s, hs⟩ := mem_iUnion.1 hz.1
      obtain ⟨j, t, ht⟩ := mem_iUnion.1 hz.2
      obtain ⟨e, hze, heq, hhol, hcar, ι, hι⟩ := IND.exists_sheet_carriesCurves (α := id)
        (β := id) hπ (Q.isCurveFamily false) (Q.isCurveFamily true) (fun i => hQ false i)
        (fun i => hQ true i) hs ht
      exact ⟨e, hze, heq, fun _ => ⟨hhol, hcar, ι, hι Q rfl rfl⟩⟩
    · obtain ⟨e, hze, he⟩ := hπ.isLocalHomeomorph z
      exact ⟨e, hze, fun w _ => congrFun he w, fun h => absurd h hz⟩
  choose e hze heq hcross using hsheet
  set m : ZMod 4 → ℂ := fun j => (1 + Complex.I) / 2 * dir j
  have hm : ∀ j, m j ∈ sector j := fun j => CornerChart.middle_mem_sector j
  set ray : ℝ → ZMod 4 → S := fun s j => F.chart.symm ((s : ℂ) * m j)
  set val : T → ℝ → ZMod 4 → ℤ := fun z s j => f' ((e z).symm (ray s j))
  have h0t : (0 : ℂ) ∈ F.chart.target := by rw [F.target_eq]; exact mem_ball_self one_pos
  have hscale : ∀ w : ℂ, Tendsto (fun s : ℝ => (s : ℂ) * w) (𝓝[>] 0) (𝓝 0) := fun w =>
    tendsto_nhdsWithin_of_tendsto_nhds
      ((by fun_prop : Continuous fun s : ℝ => (s : ℂ) * w).tendsto' 0 0 (by simp))
  have hray : ∀ j, Tendsto (fun s => ray s j) (𝓝[>] 0) (𝓝 (p : S)) := fun j =>
    F.symm_zero ▸ (F.chart.continuousAt_symm h0t).tendsto.comp (hscale (m j))
  -- the alternating sum on each sheet
  have key : ∀ (q : S) (G : P₀.Frame q) (z : T), π z = q →
      ∀ᶠ s : ℝ in 𝓝[>] 0,
        f' ((e z).symm (G.chart.symm ((s : ℂ) * m 1))) +
            f' ((e z).symm (G.chart.symm ((s : ℂ) * m 3))) -
          f' ((e z).symm (G.chart.symm ((s : ℂ) * m 0))) -
          f' ((e z).symm (G.chart.symm ((s : ℂ) * m 2))) =
        ((SymmetricProductSpace.points y).count z : ℤ) -
          (SymmetricProductSpace.points x).count z := by
    intro q G z hzq
    obtain rfl : e z z = q := (heq z (hze z)).symm.trans hzq
    by_cases hz : z ∈ Q.crossings
    · obtain ⟨hhol, hcar, ι, hι⟩ := hcross z hz
      obtain ⟨G', r, hr, hr1, hG'⟩ := exists_frame hhol hcar hι (hze z) G
      filter_upwards [Ioo_mem_nhdsGT hr] with s hs
      have hval : ∀ j, f' ((e z).symm (G.chart.symm ((s : ℂ) * m j))) =
          Q.dartValue f (⟨z, hz⟩, j) := fun j => by
        have hw : ((s / r : ℝ) : ℂ) * m j ∈ sector j :=
          Manifold3.smul_mem_sector (hm j) (div_pos hs.1 hr) ((div_le_one hr).2 hs.2.le)
        obtain ⟨hsrc, he⟩ := hG' _ (Manifold3.sector_subset_ball j hw)
        have hrs : (r : ℂ) * (((s / r : ℝ) : ℂ) * m j) = (s : ℂ) * m j := by
          rw [← mul_assoc, ← Complex.ofReal_mul, mul_div_cancel₀ _ hr.ne']
        rw [hrs] at he
        have hoff : G'.chart.symm (((s / r : ℝ) : ℂ) * m j) ∈ Q.off :=
          G'.sector_subset_off j ⟨_, hw, rfl⟩
        rw [← he, (e z).left_inv hsrc, hf' _ hoff, G'.apply_eq_middle hf hw]
        exact (G'.dartValue_eq hf (p := ⟨z, hz⟩) j).symm
      simp only [hval]
      exact hdef ⟨z, hz⟩
    -- away from the crossings upstairs there is no jump along one of the lines
    have h0 : (SymmetricProductSpace.points x).count z = 0 ∧
        (SymmetricProductSpace.points y).count z = 0 :=
      ⟨Multiset.count_eq_zero_of_notMem fun h => hz (mem_crossings_of_mem_points hx h),
        Multiset.count_eq_zero_of_notMem fun h => hz (mem_crossings_of_mem_points hy h)⟩
    rw [h0.1, h0.2]
    obtain ⟨c, hc⟩ : ∃ c, z ∉ Q.union c := by
      by_contra h
      push Not at h
      exact hz ⟨h false, h true⟩
    have hG0 : (0 : ℂ) ∈ G.chart.target := by rw [G.target_eq]; exact mem_ball_self one_pos
    have hev : ∀ᶠ w in 𝓝 (0 : ℂ), w ∈ ball (0 : ℂ) 1 ∧ G.chart.symm w ∈ (e z).target ∧
        (e z).symm (G.chart.symm w) ∉ Q.union c := by
      have hlim : Tendsto G.chart.symm (𝓝 0) (𝓝 (e z z)) := by
        simpa [ContinuousAt, G.symm_zero] using G.chart.continuousAt_symm hG0
      have hlim' : Tendsto (fun w => (e z).symm (G.chart.symm w)) (𝓝 0) (𝓝 z) := by
        have h := ((e z).continuousAt_symm ((e z).map_source (hze z))).tendsto.comp hlim
        rwa [(e z).left_inv (hze z)] at h
      exact (isOpen_ball.eventually_mem (mem_ball_self one_pos)).and
        ((hlim.eventually ((e z).open_target.mem_nhds ((e z).map_source (hze z)))).and
          (hlim'.eventually ((Q.isClosed_union c).isOpen_compl.mem_nhds hc)))
    obtain ⟨ρ, hρ, hball⟩ := Metric.eventually_nhds_iff_ball.1 hev
    -- on a half disc off the line of the other family the function is constant
    have pair : ∀ U : Set ℂ, Convex ℝ U →
        (∀ w ∈ U, w ∈ ball (0 : ℂ) 1 → G.chart.symm w ∉ P₀.union (!c)) →
        ∀ v ∈ U ∩ ball 0 ρ, ∀ w ∈ U ∩ ball 0 ρ,
          f' ((e z).symm (G.chart.symm v)) = f' ((e z).symm (G.chart.symm w)) := by
      intro U hU hne v hv w hw
      set L := fun w => (e z).symm (G.chart.symm w)
      have hsub : L '' (U ∩ ball 0 ρ) ⊆ Q.off := by
        rintro _ ⟨u, hu, rfl⟩
        obtain ⟨hu1, hu2, hu3⟩ := hball u hu.2
        refine Q.mem_off_iff.2 fun c' h => ?_
        by_cases hc' : c' = c
        · exact hu3 (hc' ▸ h)
        · have h' := mem_union_of_mem hQ h
          rw [heq z ((e z).map_target hu2), (e z).right_inv hu2] at h'
          exact hne u hu.1 hu1 (Bool.eq_not.2 hc' ▸ h')
      have hpre : IsPreconnected (L '' (U ∩ ball 0 ρ)) :=
        (hU.inter (convex_ball 0 ρ)).isPreconnected.image L <|
          (e z).continuousOn_symm.comp
            (G.chart.continuousOn_symm.mono fun u hu => G.target_eq.symm ▸ (hball u hu.2).1)
            fun u hu => (hball u hu.2).2.1
      rw [hf' _ (hsub ⟨v, hv, rfl⟩), hf' _ (hsub ⟨w, hw, rfl⟩)]
      exact hf _ (hsub ⟨w, hw, rfl⟩) _ (hpre.subset_connectedComponentIn ⟨w, hw, rfl⟩ hsub
        ⟨v, hv, rfl⟩)
    filter_upwards [(Filter.eventually_all).2
        fun j => (hscale (m j)).eventually (ball_mem_nhds (0 : ℂ) hρ), self_mem_nhdsWithin]
      with s hsball hspos
    replace hspos : (0 : ℝ) < s := hspos
    have e0 : m 0 = (1 + Complex.I) / 2 := by simp [m, dir]
    have e1 : m 1 = (-1 + Complex.I) / 2 := by
      simp only [m, dir, show (1 : ZMod 4).val = 1 from rfl, pow_one]
      linear_combination Complex.I_sq / 2
    have e2 : m 2 = -m 0 := by
      simp only [m, dir, show (2 : ZMod 4).val = 2 from rfl, ZMod.val_zero, pow_zero, Complex.I_sq]
      ring
    have e3 : m 3 = -m 1 := by
      simp only [m, dir, show (3 : ZMod 4).val = 3 from rfl, show (1 : ZMod 4).val = 1 from rfl,
        Complex.I_pow_three, pow_one]
      ring
    simp only [Nat.cast_zero, sub_self]
    cases c
    · have hR := pair {w | 0 < w.re} (convex_halfSpace_re_gt 0) fun w hw hw1 h =>
        (ne_of_gt hw) ((G.mem_union_iff w hw1).2.1 h)
      have hL := pair {w | w.re < 0} (convex_halfSpace_re_lt 0) fun w hw hw1 h =>
        (ne_of_lt hw) ((G.mem_union_iff w hw1).2.1 h)
      rw [hR _ ⟨by simp [e0]; linarith, hsball 0⟩ _
          ⟨by simp [e3, e1]; linarith, hsball 3⟩,
        hL _ ⟨by simp [e1]; linarith, hsball 1⟩ _
          ⟨by simp [e2, e0]; linarith, hsball 2⟩]
      ring
    · have hU := pair {w | 0 < w.im} (convex_halfSpace_im_gt 0) fun w hw hw1 h =>
        (ne_of_gt hw) ((G.mem_union_iff w hw1).1.1 h)
      have hD := pair {w | w.im < 0} (convex_halfSpace_im_lt 0) fun w hw hw1 h =>
        (ne_of_lt hw) ((G.mem_union_iff w hw1).1.1 h)
      rw [hU _ ⟨by simp [e1]; linarith, hsball 1⟩ _
          ⟨by simp [e0]; linarith, hsball 0⟩,
        hD _ ⟨by simp [e3, e1]; linarith, hsball 3⟩ _
          ⟨by simp [e2, e0]; linarith, hsball 2⟩]
      ring
  -- the values downstairs are the sums over the sheets
  have hsum := eventually_fibreSum_eq_sum (f := f') hπ.isLocalHomeomorph hK isOpen_univ
    (fun z hzK _ => by
      by_cases hz : z ∈ Q.off
      · rw [hf' z hz]; exact hsupp z hz hzK
      · exact indicator_of_notMem hz f)
    (mem_univ (p : S)) (hfib _) (e := e) fun z _ => ⟨hze z, heq z⟩
  obtain ⟨s, ⟨hs0, hs1⟩, hsj, hkey⟩ :=
    ((show ∀ᶠ s : ℝ in 𝓝[>] 0, s ∈ Ioo 0 1 from Ioo_mem_nhdsGT one_pos).and ((Filter.eventually_all.2 fun j => (hray j).eventually hsum).and
      ((Filter.eventually_all_finset Z).2 fun z hz => key _ F z ((hZ z).1 hz)))).exists
  have hcorner : ∀ j, P₀.dartValue (fibreSum π f) (p, j) = ∑ z ∈ Z, val z s j := fun j => by
    have hw : (s : ℂ) * m j ∈ sector j := Manifold3.smul_mem_sector (hm j) hs0 hs1.le
    rw [F.dartValue_eq hg j, ← F.apply_eq_middle hg hw, ← hsj j]
    refine fibreSum_congr fun z hz => (hf' z (mem_off_of_mem_off hQ ?_)).symm
    exact hz.symm ▸ F.sector_subset_off j ⟨_, hw, rfl⟩
  have hcount : ∀ w : SymmetricProductSpace T d,
      ((SymmetricProductSpace.points (SymmetricProductSpace.map π w)).count (p : S) : ℤ) =
        ∑ z ∈ Z, ((SymmetricProductSpace.points w).count z : ℤ) := fun w => by
    rw [SymmetricProductSpace.points_map, Multiset.count_map, ← Nat.cast_sum]
    refine congrArg _ ?_
    rw [← Multiset.sum_count_eq_card (s := Z)
      (fun z hz => (hZ z).2 (Multiset.mem_filter.1 hz).2.symm)]
    exact Finset.sum_congr rfl fun z hz => Multiset.count_filter_of_pos ((hZ z).1 hz).symm
  rw [hcorner, hcorner, hcorner, hcorner, hcount, hcount, ← Finset.sum_add_distrib,
    ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl hkey

omit hK hsupp in
open Classical in
/-- **The index sum of the sum.**  For the domain of a class upstairs that vanishes over the
marked points, with ends that are alone in their fibres, the index sum of the sum over the fibres
on a nice refinement of the pair is four times the index. -/
theorem indexSum_fibreSum [Nonempty T] [Nonempty S] [CompactSpace S] {P : CurvePair S n}
    [Fintype P.Dart] {W : Set S} (R : Refinement P₀ P W)
    (hsm : ∀ c i, ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ fun θ : ℝ => P.curve c i (Circle.exp θ))
    (hn : P.IsNice W) {K : Set T} (hK : IsCompact K) (hsupp : ∀ z ∈ Q.off, z ∉ K → f z = 0)
    (hfW : ∀ z, π z ∈ W → f z = 0) {x y : SymmetricProductSpace T d}
    (hx : x ∈ torus (Q.circles false) ∩ torus (Q.circles true))
    (hy : y ∈ torus (Q.circles false) ∩ torus (Q.circles true))
    (hsingle : ∀ p, p ∈ SymmetricProductSpace.points x ∨ p ∈ SymmetricProductSpace.points y →
      ∀ᶠ q in 𝓝 p, π ⁻¹' {π q} = {q})
    {φ : WhitneyClass (torus (Q.circles false)) (torus (Q.circles true)) x y} {μ : ℤ}
    (hμ : IsMaslovIndex (Q.circles false) (Q.circles true) φ μ)
    (hφ : IsDomain (Q.circles false) (Q.circles true) φ f) {x' y' : SymmetricProductSpace S n}
    (hx'm : x' ∈ torus (P.circles false) ∩ torus (P.circles true))
    (hy'm : y' ∈ torus (P.circles false) ∩ torus (P.circles true))
    (hx' : SymmetricProductSpace.points x' =
      (SymmetricProductSpace.points x).map π + R.pad)
    (hy' : SymmetricProductSpace.points y' =
      (SymmetricProductSpace.points y).map π + R.pad) :
    DartMap.indexSum P.dartMap (P.vertexSet x') (P.vertexSet y')
      (P.dartValue (fibreSum π f)) = 4 * μ :=
  IND.indexSum_eq_along (α := R.index false) (β := R.index true) hπ (Q.isCurveFamily false)
    (Q.isCurveFamily true) Q.crosses (fun i => (hQ false i).trans (R.curve_eq false i).symm)
    (fun i => (hQ true i).trans (R.curve_eq true i).symm) hsm hfib hn hx hy hμ hφ
    (R.isRegionConstant (isRegionConstant_fibreSum hQ hπ hfib hf hK hsupp))
    (fun _ hq => fibreSum_eq_zero fun z hz => hfW z (hz.symm ▸ hq))
    (fun _ _ => fibreSum_eq_sum (hfib _))
    (fun p hp => (hsingle p hp).mono fun _ hq _ => fibreSum_of_unique hq)
    R.marked_pad hx'm hy'm hx' hy'

end FloerAnalysis.Sheet
