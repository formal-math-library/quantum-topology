/-
The value of a loop around one puncture, and doubled values on the sphere with three punctures.
-/
import Canon.Lemmas.Skein.Peripheral.TwoDiscs
import Canon.Lemmas.Skein.RogerYang.Independence.ArcLoop
import Canon.Lemmas.Skein.RogerYang.Independence.DoublingBands
import Canon.Lemmas.Skein.RogerYang.Independence.Main
import Canon.Lemmas.Skein.RogerYang.Independence.ThreePunctured

/-!
# Loops around one puncture

A loop that bounds a closed disc with one puncture inside, and no disc free of punctures, has the
value `2`: shrunk towards the puncture it follows the lift of a punctured chart, whose turns are
parabolic.  On the sphere with three punctures the loop around an arc is such a loop, so the
doubled values of reduced links are constants.

## Main results

* `Skein.RogerYang.loopValue_eq_two_of_chart`, `Skein.RogerYang.loopValue_eq_two_of_disc`: the
  value, for a plane around the puncture and on an oriented surface.
* `Skein.RogerYang.exists_doubledValue_eq_of_three_punctures`: the constants.
-/

open scoped Manifold ContDiff MatrixGroups
open UpperHalfPlane Set Filter Topology Teichmuller

noncomputable section

namespace Skein.RogerYang

variable {S Sbar : Type*} [TopologicalSpace S] [TopologicalSpace Sbar]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) Sbar] [IsManifold (𝓡 2) ∞ Sbar] [T2Space Sbar]
  {ι : S → Sbar} {g n : ℕ}

omit [TopologicalSpace S] [T2Space Sbar] in
/-- A point off the set has an embedded plane around it that meets the complement of the set only
in this point. -/
theorem exists_punctureChart (o : Manifold.Orientation (𝓡 2) Sbar) {v : Sbar}
    {T : Set Sbar} (hT : IsClosed (Tᶜ \ {v})) :
    ∃ E : ℂ → Sbar, IsOpenEmbedding E ∧ E 0 = v ∧ ∀ z, z ≠ 0 → E z ∈ T := by
  obtain ⟨χ, hvχ, hsub, htgt, -⟩ := SurfaceFraming.exists_oriented_chart
    (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 2)) o (x := v)
    BoundarylessManifold.isInteriorPoint (hT.isOpen_compl.mem_nhds (x := v) fun h => h.2 rfl)
  let L : ℂ ≃L[ℝ] EuclideanSpace ℝ (Fin 2) := ContinuousLinearEquiv.ofFinrankEq (by simp)
  have hsymm : IsOpenEmbedding χ.symm := χ.symm.isOpenEmbedding (by simpa using htgt)
  have hE : IsOpenEmbedding fun z : ℂ => χ.symm (χ v + L z) :=
    hsymm.comp ((Homeomorph.addLeft (χ v)).isOpenEmbedding.comp L.toHomeomorph.isOpenEmbedding)
  have h0 : (fun z : ℂ => χ.symm (χ v + L z)) 0 = v := by simp [χ.left_inv hvχ]
  refine ⟨_, hE, h0, fun z hz => ?_⟩
  have h1 : χ.symm (χ v + L z) ∈ χ.source :=
    χ.map_target (htgt.symm ▸ mem_univ _)
  by_contra hn
  exact hsub h1 ⟨hn, fun e => hz (hE.injective (e.trans h0.symm))⟩

/-- **The value of a loop around one puncture is two.**  The closed curve `k` bounds a closed
disc with exactly one puncture inside and none free of punctures, and `E` is a plane around this
puncture. -/
theorem loopValue_eq_two_of_chart {S Sbar : Type*} [TopologicalSpace S] [TopologicalSpace Sbar]
    [T2Space Sbar] {ι : S → Sbar} {g n : ℕ}
    (hS : Surface.IsPuncturedSurface ι g n) {k : ℝ → Sbar} (hk : Continuous k)
    (hper : Function.Periodic k 1) (hmem : ∀ s, k s ∈ range ι) {v : Sbar}
    {E : ℂ → Sbar} (hE : IsOpenEmbedding E) (hE0 : E 0 = v) (hET : ∀ z, z ≠ 0 → E z ∈ range ι)
    {d : C(Metric.closedBall (0 : ℂ) 1, Sbar)} (hd : IsEmbedding d)
    (hdk : d '' {z | ‖(z : ℂ)‖ = 1} = range k)
    (hdv : d '' {z | ‖(z : ℂ)‖ < 1} \ range ι = {v})
    (hfree : ¬∃ d : C(Metric.closedBall (0 : ℂ) 1, Sbar), IsEmbedding d ∧
      d '' {z | ‖(z : ℂ)‖ = 1} = range k ∧ d '' {z | ‖(z : ℂ)‖ < 1} ⊆ range ι)
    (x : DecoratedSpace ι) : loopValue x k = 2 := by
  classical
  have hι := hS.2.1
  obtain ⟨⟨a, ha, had⟩, hv⟩ : v ∈ d '' {z | ‖(z : ℂ)‖ < 1} \ range ι := hdv ▸ mem_singleton v
  -- the curve in the disc
  have hkd : ∀ s, ∃ z : Metric.closedBall (0 : ℂ) 1, ‖(z : ℂ)‖ = 1 ∧ d z = k s := fun s =>
    (hdk.symm ▸ mem_range_self s : k s ∈ d '' {z | ‖(z : ℂ)‖ = 1})
  choose φ hφ hφk using hkd
  have hφc : Continuous φ :=
    hd.continuous_iff.2 (by rw [show d ∘ φ = k from funext hφk]; exact hk)
  have hφp : Function.Periodic φ 1 := fun s => hd.injective (by rw [hφk, hφk, hper])
  let u : ℝ → ℝ := fun r => min 1 (max r 0)
  have hu0 : ∀ r, 0 ≤ u r ∧ u r ≤ 1 := fun r =>
    ⟨le_min zero_le_one (le_max_right _ _), min_le_left _ _⟩
  let z : ℝ × ℝ → Metric.closedBall (0 : ℂ) 1 := fun q =>
    ⟨(1 - u q.2) • (a : ℂ) + u q.2 • (φ q.1 : ℂ),
      (convex_closedBall (0 : ℂ) 1) a.2 (φ q.1).2 (by linarith [hu0 q.2]) (hu0 q.2).1 (by ring)⟩
  have hzc : Continuous z := by
    refine Continuous.subtype_mk ?_ _
    fun_prop
  have hzp : ∀ r, Function.Periodic (fun s => z (s, r)) 1 := fun r s => by
    simp only [z, hφp s]
  -- a small time, in the plane around the puncture
  have hopen : IsOpen ((fun q => d (z q)) ⁻¹' range E) :=
    hE.isOpen_range.preimage (d.continuous.comp hzc)
  have hsub : Icc (0 : ℝ) 1 ×ˢ ({0} : Set ℝ) ⊆ (fun q => d (z q)) ⁻¹' range E := by
    rintro ⟨s, r⟩ ⟨-, hr⟩
    obtain rfl : r = 0 := hr
    refine ⟨0, ?_⟩
    rw [hE0, ← had]
    congr 1
    ext
    simp [z, u]
  obtain ⟨δ, hδ, hδE⟩ :=
    (isCompact_Icc.prod isCompact_singleton).exists_thickening_subset_open hopen hsub
  set r₀ : ℝ := min (δ / 2) 1 with hr₀
  have hr₀0 : 0 < r₀ := lt_min (half_pos hδ) one_pos
  have hu_r₀ : u r₀ = r₀ := by
    simp only [u]
    rw [max_eq_left hr₀0.le, min_eq_right (min_le_right _ _)]
  have hsmall : ∀ s, d (z (s, r₀)) ∈ range E := fun s => by
    have h : d (z (Int.fract s, r₀)) ∈ range E := by
      refine hδE (a := (Int.fract s, r₀)) (Metric.mem_thickening_iff.2
        ⟨(Int.fract s, 0), ⟨⟨Int.fract_nonneg s, (Int.fract_lt_one s).le⟩, rfl⟩, ?_⟩)
      rw [Prod.dist_eq, dist_self, Real.dist_eq, sub_zero, max_eq_right (abs_nonneg _),
        abs_of_pos hr₀0]
      exact (min_le_left _ _).trans_lt (half_lt_self hδ)
    have hp := (hzp r₀).sub_int_mul_eq ⌊s⌋ (x := s)
    simp only [mul_one] at hp
    rwa [show z (s, r₀) = z (Int.fract s, r₀) from hp.symm]
  -- positive times avoid the punctures
  have hne : ∀ s r, 0 < u r → d (z (s, r)) ∈ range ι := fun s r hr => by
    rcases (mem_closedBall_zero_iff.1 (z (s, r)).2).lt_or_eq with h | h
    · by_contra hn
      have h1 : d (z (s, r)) ∈ ({v} : Set Sbar) := hdv ▸ ⟨mem_image_of_mem d h, hn⟩
      have h2 : z (s, r) = a := hd.injective ((mem_singleton_iff.1 h1).trans had.symm)
      have h3 : u r • (φ s : ℂ) = u r • (a : ℂ) := by
        have h4 := congrArg Subtype.val h2
        simp only [z, sub_smul, one_smul] at h4
        linear_combination h4
      have h5 := smul_right_injective ℂ hr.ne' h3
      have ha' : ‖(a : ℂ)‖ < 1 := ha
      rw [← h5, hφ] at ha'
      exact lt_irrefl _ ha'
    · have h1 : d (z (s, r)) ∈ range k := hdk ▸ mem_image_of_mem d h
      obtain ⟨t, ht⟩ := h1
      exact ht ▸ hmem t
  choose ρ hρ using fun q : ℝ × ℝ => hne q.1 (r₀ + (1 - r₀) * min 1 (max q.2 0))
    (by
      have h1 : r₀ ≤ 1 := min_le_right _ _
      have h2 : r₀ ≤ r₀ + (1 - r₀) * min 1 (max q.2 0) :=
        le_add_of_nonneg_right (mul_nonneg (by linarith) (le_min zero_le_one (le_max_right _ _)))
      simp only [u]
      exact lt_min one_pos (lt_max_of_lt_left (hr₀0.trans_le h2)))
  have hρc : Continuous ρ := by
    rw [hι.isInducing.continuous_iff, show ι ∘ ρ = _ from funext hρ]
    exact d.continuous.comp (hzc.comp (by fun_prop))
  obtain ⟨γ₀, γ₁, hγ₀, hγ₁, hhom⟩ := exists_homotopic_of_periodic hρc fun r s =>
    hι.injective (by rw [hρ, hρ]; exact congrArg d (hzp _ s))
  have hk₀ : ∀ s, ι (γ₀ (Circle.exp (2 * Real.pi * s))) = d (z (s, r₀)) := fun s => by
    rw [hγ₀, hρ]
    simp
  have hk₁ : ∀ s, ι (γ₁ (Circle.exp (2 * Real.pi * s))) = k s := fun s => by
    rw [hγ₁, hρ, ← hφk s]
    congr 1
    ext
    simp [z, u]
  -- lift in the chart
  choose w hw using hsmall
  have hwc : Continuous w := hE.continuous_iff.2 (by
    rw [show E ∘ w = fun s => d (z (s, r₀)) from funext hw]
    exact d.continuous.comp (hzc.comp (by fun_prop)))
  have hw0 : ∀ s, w s ≠ 0 := fun s h => hv (by
    rw [← hE0, ← h, hw]
    exact hne s r₀ (by rw [hu_r₀]; exact hr₀0))
  let W : C(ℝ, {y : ℂ // y ≠ 0}) := ⟨fun s => ⟨w s, hw0 s⟩, hwc.subtype_mk _⟩
  obtain ⟨l, ⟨-, hl⟩, -⟩ := Complex.isCoveringMap_exp.existsUnique_continuousMap_lifts W (0 : ℝ)
    (Complex.log (w 0)) (Subtype.ext (Complex.exp_log (hw0 0)))
  have hl' : ∀ s, Complex.exp (l s) = w s := fun s => congrArg Subtype.val (congrFun hl s)
  have hwp : w 1 = w 0 := hE.injective (by
    rw [hw, hw]
    exact congrArg d (by simpa using hzp r₀ 0))
  obtain ⟨m, hm⟩ := Complex.exp_eq_exp_iff_exists_int.1
    (show Complex.exp (l 1) = Complex.exp (l 0) by rw [hl', hl', hwp])
  obtain ⟨⟨p, hpA⟩, hx⟩ := Quot.exists_rep x.forget
  obtain ⟨Δ, hp⟩ := hpA.1
  have : T2Space S := hι.isEmbedding.t2Space
  have hmemE : ∀ y : ℂ, E (Complex.exp y) ∈ range ι := fun y => hET _ (Complex.exp_ne_zero y)
  obtain ⟨y₀, hy₀⟩ := hmemE 0
  obtain ⟨u₀, rfl⟩ := hp.2.1.surjective y₀
  obtain ⟨γ, Φ, L, -⟩ := hp.exists_isEndLift_of_chart hι hv hE hE0 hmemE hy₀
  obtain ⟨D, hDm, hDs, hDf⟩ := hpA.exists_measurableSet
  obtain ⟨c, -, ⟨e, -, hturn⟩, -⟩ := L.exists_isCuspChart_turn_tendsto hDm hDs hDf
  have hpow : ∀ j : ℤ, (∀ y : ℂ, Φ (y + j * (2 * Real.pi * Complex.I)) = γ ^ j • Φ y) ∧
      ∀ w : ℍ, γ ^ j • c • w = c • Teichmuller.trans (e * j) • w := by
    intro j
    induction j using Int.induction_on with
    | zero => simp [trans_zero]
    | succ i hi =>
      refine ⟨fun y => ?_, fun w => ?_⟩
      · rw [zpow_add_one, mul_smul, ← L.apply_add, ← hi.1]
        push_cast
        ring_nf
      · rw [zpow_add_one, mul_smul, hturn, hi.2, ← mul_smul (Teichmuller.trans _), ← trans_add]
        push_cast
        ring_nf
    | pred i hi =>
      refine ⟨fun y => ?_, fun w => ?_⟩
      · rw [zpow_sub_one, mul_smul,
          show γ⁻¹ • Φ y = Φ (y - 2 * Real.pi * Complex.I) by
            rw [inv_smul_eq_iff, ← L.apply_add, sub_add_cancel],
          ← hi.1]
        push_cast
        ring_nf
      · rw [zpow_sub_one, mul_smul,
          show γ⁻¹ • c • w = c • Teichmuller.trans (-e) • w by
            rw [inv_smul_eq_iff, hturn, ← mul_smul (Teichmuller.trans e), ← trans_add,
              add_neg_cancel, trans_zero, one_smul],
          hi.2, ← mul_smul (Teichmuller.trans _), ← trans_add]
        push_cast
        ring_nf
  have hlen : 2 * Real.cosh (FiniteAreaSpace.lengthFunction γ₀ x.forget / 2) = 2 := by
    rw [Classical.two_cosh_lengthFunction (M := γ ^ m) hp (hpA := hpA) hx
      (l := (⟨Φ, L.continuous_lift⟩ : C(ℂ, ℍ)).comp l) (fun s => hι.injective (by
        show ι (p (Φ (l s))) = _
        rw [L.proj_apply, hl', hw, hk₀]))
      (Δ.zpow_mem L.mem m) (by
        show γ ^ m • Φ (l 0) = Φ (l 1)
        rw [hm, (hpow m).1]), abs_trace_eq_two_of_trans (hpow m).2, max_self]
  have hex : ∃ γ' : C(Circle, S), ∀ s, ι (γ' (Circle.exp (2 * Real.pi * s))) = k s := ⟨γ₁, hk₁⟩
  have hch : hex.choose = γ₁ := by
    ext y
    obtain ⟨s, rfl⟩ := Circle.exists_exp_two_pi_mul y
    exact hι.injective ((hex.choose_spec s).trans (hk₁ s).symm)
  rw [loopValue, if_neg hfree, dif_pos hex, hch,
    ← lengthFunction_eq_of_homotopic hhom, hlen]
  norm_num

/-- The value of a loop around one puncture of an oriented surface is two. -/
theorem loopValue_eq_two_of_disc (o : Manifold.Orientation (𝓡 2) Sbar)
    (hS : Surface.IsPuncturedSurface ι g n) {k : ℝ → Sbar} (hk : Continuous k)
    (hper : Function.Periodic k 1) (hmem : ∀ s, k s ∈ range ι) {v : Sbar}
    {d : C(Metric.closedBall (0 : ℂ) 1, Sbar)} (hd : IsEmbedding d)
    (hdk : d '' {z | ‖(z : ℂ)‖ = 1} = range k)
    (hdv : d '' {z | ‖(z : ℂ)‖ < 1} \ range ι = {v})
    (hfree : ¬∃ d : C(Metric.closedBall (0 : ℂ) 1, Sbar), IsEmbedding d ∧
      d '' {z | ‖(z : ℂ)‖ = 1} = range k ∧ d '' {z | ‖(z : ℂ)‖ < 1} ⊆ range ι)
    (x : DecoratedSpace ι) : loopValue x k = 2 := by
  obtain ⟨E, hE, hE0, hET⟩ :=
    exists_punctureChart o (v := v) (T := range ι) hS.2.2.1.sdiff.isClosed
  exact loopValue_eq_two_of_chart hS hk hper hmem hE hE0 hET hd hdk hdv hfree x

/-- **Doubled values on the sphere with three punctures.**  The square of the value of a reduced
link times the horocycle lengths at its ends is a nonzero constant there. -/
theorem exists_doubledValue_eq_of_three_punctures (o : Manifold.Orientation (𝓡 2) Sbar)
    (hS : Surface.IsPuncturedSurface ι 0 3) {L : Link (range ι)ᶜ} {p q : ℕ}
    {c : Fin p → ℝ × ℝ → Sbar × ℝ} {a : Fin q → ℝ × ℝ → Sbar × ℝ}
    (hL : L.IsCrossingless c a) (he : IsEssentialParam L c a) (ha : Span.HasSimpleEnds a) :
    p = 0 ∧ ∀ x : DecoratedSpace ι, classicalValue x c a * classicalValue x c a *
      ∏ j : Fin q × Bool, endLength x (Straighten.endPoint (a j.1) j.2) = 4 ^ q := by
  classical
  have hp : p = 0 := by
    by_contra hp
    let i : Fin p := ⟨0, Nat.pos_of_ne_zero hp⟩
    exact he.2.2 i (exists_disc_of_loop o hS (hL.contMDiff_core i).continuous (hL.periodic_core i)
      (fun s t h => (hL.core_eq_imp h).2) fun s => not_not.1 (hL.core_notMem i s))
  subst hp
  refine ⟨rfl, fun x => ?_⟩
  have hj : ∀ j, endLength x (Straighten.endPoint (a j) false) *
      endLength x (Straighten.endPoint (a j) true) *
        arcValue x (fun t => (a j (t, 0)).1) ^ 2 = 4 := by
    intro j
    obtain ⟨h₀, h₁, ℓ, hℓc, -, hℓp, hℓi, hℓm, ⟨d₁, hd₁, -, hd₁s, hd₁k, hd₁V⟩, hid⟩ :=
      exists_arcLoop_core hS hL j (ha.ne j) isOpen_univ (subset_univ _)
    have hℓι : ∀ s, ℓ s ∈ range ι := fun s => (hℓm (mem_range_self s)).2
    obtain ⟨d, hd, hds, hsub⟩ := exists_disc_of_loop o hS hℓc.continuous hℓp hℓi hℓι
    have hfree : ¬∃ d : C(Metric.closedBall (0 : ℂ) 1, Sbar), IsEmbedding d ∧
        d '' {z | ‖(z : ℂ)‖ = 1} = range ℓ ∧ d '' {z | ‖(z : ℂ)‖ < 1} ⊆ range ι := by
      rintro ⟨f, hf, hfs, hfU⟩
      have hsub' : range f ⊆ range ι := by
        rintro _ ⟨z, rfl⟩
        rcases (mem_closedBall_zero_iff.1 z.2).lt_or_eq with h | h
        · exact hfU ⟨z, h, rfl⟩
        · obtain ⟨t, ht⟩ : f z ∈ range ℓ := hfs ▸ mem_image_of_mem f h
          exact ht ▸ hℓι t
      have hend : (a j (0, 0)).1 ∈ range d₁ := image_subset_range _ _
        (hd₁k ⟨0, left_mem_Icc.2 zero_le_one, rfl⟩)
      obtain ⟨-, huniv⟩ := hS.1.eq_zero_and_union_eq_univ_of_discs hd₁ hf (hd₁s.trans hfs.symm)
        fun h => h₀ (hsub' (h ▸ hend))
      have hV : (range ι)ᶜ ⊆ {(a j (0, 0)).1, (a j (1, 0)).1} := fun y hy => by
        rcases (huniv.symm ▸ mem_univ y : y ∈ range d₁ ∪ range f) with ⟨z, rfl⟩ | h
        · rw [← hd₁V]
          refine ⟨⟨z, ?_, rfl⟩, hy⟩
          refine lt_of_le_of_ne (mem_closedBall_zero_iff.1 z.2) fun h => hy ?_
          obtain ⟨t, ht⟩ : d₁ z ∈ range ℓ := hd₁s ▸ mem_image_of_mem d₁ h
          exact ht ▸ hℓι t
        · exact absurd (hsub' h) hy
      have hcard := (ncard_le_ncard hV (toFinite _)).trans (ncard_pair (ha.ne j)).le
      rw [hS.2.2.2] at hcard
      omega
    obtain ⟨v, hv⟩ : ∃ v, d '' {z | ‖(z : ℂ)‖ < 1} \ range ι = {v} := by
      rcases hsub.eq_empty_or_singleton with h | h
      · exact absurd ⟨d, hd, hds, sdiff_eq_empty.1 h⟩ hfree
      · exact h
    have hends : Straighten.endPoint (a j) false = (a j (0, 0)).1 ∧
        Straighten.endPoint (a j) true = (a j (1, 0)).1 := by
      simp [Straighten.endPoint, Straighten.endFlip]
    have h := hid x
    rw [loopValue_eq_two_of_disc o hS hℓc.continuous hℓp hℓι hd hds hv hfree x,
      Complex.ofReal_mul] at h
    rw [hends.1, hends.2, endLength, endLength, dif_pos h₀, dif_pos h₁]
    linear_combination h
  rw [Fintype.prod_prod_type]
  simp only [classicalValue, Finset.univ_eq_empty, Finset.prod_empty, one_mul, Fintype.prod_bool]
  rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib,
    Finset.prod_congr rfl fun j _ => show _ = (4 : ℂ) by linear_combination hj j]
  simp

end Skein.RogerYang

end
