/-
Logarithms along the two halves of the boundary of a branched cover of the disc.
-/
import Canon.Lemmas.RiemannSurface.DiscFibreTuple
import Canon.Lemmas.RiemannSurface.UnbranchedSheets
import Canon.Lemmas.Topology.Bruschlinsky

/-!
# Logarithms on the boundary of a branched cover

Over each of the two halves of the unit circle between `1` and `-1` a branched cover of the closed
disc consists of as many paths as its degree.  For a map of the cover to the circle, the changes of
its logarithms along these paths have the same sum over both halves, as the product of the map over
the fibres has a logarithm on the whole disc.

## Main definitions

* `Supplements.DiscLogs.arc`: the two halves of the circle.

## Main results

* `Supplements.DiscLogs.exists_sections`: the paths over a half.
* `Supplements.DiscLogs.exists_change`: the sum of the changes.
-/

open Set Function Metric Topology DiscBranchedCover
open scoped Manifold

noncomputable section

namespace Supplements.DiscLogs

/-- The half of the unit circle from `1` to `-1` on the side `ε` of the real axis. -/
def arc (ε t : ℝ) : ℂ :=
  ⟨-t, ε * √(1 - t ^ 2)⟩

theorem continuous_arc (ε : ℝ) : Continuous (arc ε) := by
  have : arc ε = fun t => ((-t : ℝ) : ℂ) + ((ε * √(1 - t ^ 2) : ℝ) : ℂ) * Complex.I :=
    funext fun t => Complex.ext (by simp [arc]) (by simp [arc])
  rw [this]
  fun_prop

theorem norm_arc {ε t : ℝ} (hε : ε ^ 2 = 1) (ht : t ∈ Icc (-1 : ℝ) 1) : ‖arc ε t‖ = 1 := by
  have h : 0 ≤ 1 - t ^ 2 := by nlinarith [ht.1, ht.2]
  rw [Complex.norm_def, Real.sqrt_eq_one, Complex.normSq_apply]
  show -t * -t + ε * √(1 - t ^ 2) * (ε * √(1 - t ^ 2)) = 1
  linear_combination (√(1 - t ^ 2)) ^ 2 * hε + Real.sq_sqrt h

variable {X : Type*} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 2) X]
  [BorderedRiemannSurface X] [CompactSpace X] {f : X → ℂ} {d : ℕ}

/-- The paths `S i` are the whole of the cover `f` over the half `ε` of the circle. -/
def IsSections (f : X → ℂ) (ε : ℝ) (S : Fin d → ℝ → X) : Prop :=
  ∀ t ∈ Icc (-1 : ℝ) 1, Injective (fun i => S i t) ∧ range (fun i => S i t) = f ⁻¹' {arc ε t}

/-- **The paths over a half of the circle.** -/
theorem exists_sections (hf : IsDiscMap f) (hnc : IsNowhereConstant f)
    (hd : ∀ w : ℂ, ‖w‖ ≤ 1 → (f ⁻¹' {w}).ncard ≤ d ∧
      ((∀ q, f q = w → IsSimplePoint f q) → (f ⁻¹' {w}).ncard = d)) {ε : ℝ} (hε : ε ^ 2 = 1) :
    ∃ S : Fin d → ℝ → X, (∀ i, ContinuousOn (S i) (Icc (-1) 1)) ∧ IsSections f ε S := by
  have hcirc : ∀ q, ‖f q‖ = 1 → IsSimplePoint f q := fun q hq =>
    hf.isSimplePoint_of_mem_boundary hnc (hf.mem_boundary_of_norm_eq_one hnc hq)
  let C : Set ℂ := {w | w.im = 0 ∧ w.re ∈ Icc (-1 : ℝ) 1}
  have hC : Convex ℝ C := by
    refine Convex.inter ?_ ?_
    · exact (convex_singleton (0 : ℝ)).linear_preimage Complex.imLm
    · exact (convex_Icc (-1 : ℝ) 1).linear_preimage Complex.reLm
  obtain ⟨S, hSc, hSf, hSi, hSs⟩ := hf.exists_sections hnc (fun w hw => (hd w hw).1) hC
    ⟨0, by simp [C]⟩ (g := fun w => arc ε w.re)
    ((continuous_arc ε).comp Complex.continuous_re).continuousOn
    (fun w hw => (norm_arc hε hw.2).le) fun w hw => (hd _ (norm_arc hε hw.2).le).2 fun q hq =>
      hcirc q (by rw [hq, norm_arc hε hw.2])
  have hmem : ∀ t ∈ Icc (-1 : ℝ) 1, (t : ℂ) ∈ C := fun t ht => ⟨by simp, by simpa using ht⟩
  refine ⟨fun i t => S i t, fun i => (hSc i).comp Complex.continuous_ofReal.continuousOn hmem,
    fun t ht => ⟨hSi t (hmem t ht),
      Subset.antisymm (range_subset_iff.2 fun i => ?_) fun q hq => ?_⟩⟩
  · simpa using hSf i t (hmem t ht)
  · exact hSs t (hmem t ht) q (by simpa using hq)

/-- **The changes of the logarithms over the two halves.**  For a map of the cover to the circle
the logarithms along the paths over a half of the circle change by the same sum for both halves. -/
theorem exists_change (hf : IsDiscMap f) (hnc : IsNowhereConstant f)
    (hd : ∀ w : ℂ, ‖w‖ ≤ 1 → (∀ q, f q = w → IsSimplePoint f q) → (f ⁻¹' {w}).ncard = d)
    (c : C(X, Circle)) : ∃ Δ : ℝ, ∀ ε : ℝ, ε ^ 2 = 1 → ∀ S : Fin d → ℝ → X, IsSections f ε S →
      ∀ ℓ : Fin d → ℝ → ℝ, (∀ i, ContinuousOn (ℓ i) (Icc (-1) 1)) →
        (∀ i, ∀ t ∈ Icc (-1 : ℝ) 1, Circle.exp (ℓ i t) = c (S i t)) →
          ∑ i, (ℓ i 1 - ℓ i (-1)) = Δ := by
  obtain ⟨F, -, hF⟩ := hf.exists_fibreTuple hnc hd c.continuous
  have hprod : Continuous fun s : SymmetricProductSpace Circle d =>
      (SymmetricProductSpace.points s).prod := by
    refine SymmetricProductSpace.isQuotientMap_mk.continuous_iff.2 ?_
    have : (fun s : SymmetricProductSpace Circle d => (SymmetricProductSpace.points s).prod) ∘
        SymmetricProductSpace.mk = fun p : Fin d → Circle => ∏ i, p i := funext fun p => by
      rw [comp_apply, SymmetricProductSpace.points_mk, Multiset.prod_coe, List.prod_ofFn]
    rw [this]
    fun_prop
  have : ContractibleSpace (closedBall (0 : ℂ) 1) :=
    (convex_closedBall (0 : ℂ) 1).contractibleSpace ⟨0, by simp⟩
  obtain ⟨L, hL⟩ := Bruschlinsky.isNull_of_contractibleSpace
    (⟨fun z => (SymmetricProductSpace.points (F z)).prod, hprod.comp F.continuous⟩ :
      C(closedBall (0 : ℂ) 1, Circle))
  refine ⟨L ⟨-1, by simp⟩ - L ⟨1, by simp⟩, fun ε hε S hS ℓ hℓ hℓS => ?_⟩
  have hmem : ∀ t : Icc (-1 : ℝ) 1, arc ε t ∈ closedBall (0 : ℂ) 1 := fun t =>
    mem_closedBall_zero_iff.2 (norm_arc hε t.2).le
  have hlog : ∀ t : Icc (-1 : ℝ) 1, Circle.exp (L ⟨arc ε t, hmem t⟩) =
      Circle.exp (∑ i, ℓ i t) := fun t => by
    obtain ⟨hi, hr⟩ := hS t t.2
    have hfib : (hf.finite_fibre hnc (arc ε t)).toFinset = Finset.univ.map ⟨fun i => S i t, hi⟩ :=
      Finset.coe_injective (by simp [hr])
    have hsum : Circle.exp (∑ i, ℓ i t) = ∏ i, Circle.exp (ℓ i t) :=
      map_sum Circle.expHom (fun i => ℓ i t) Finset.univ
    refine (hL _).symm.trans ?_
    show (SymmetricProductSpace.points (F ⟨arc ε t, hmem t⟩)).prod = _
    rw [hF ⟨arc ε t, hmem t⟩ fun q hq => hf.isSimplePoint_of_mem_boundary hnc
      (hf.mem_boundary_of_norm_eq_one hnc (by rw [hq, norm_arc hε t.2])), hfib, hsum]
    show ∏ q ∈ Finset.univ.map ⟨fun i => S i t, hi⟩, c q = _
    rw [Finset.prod_map]
    exact Finset.prod_congr rfl fun i _ => (hℓS i t t.2).symm
  have : PreconnectedSpace (Icc (-1 : ℝ) 1) := Subtype.preconnectedSpace isPreconnected_Icc
  have : Nonempty (Icc (-1 : ℝ) 1) := ⟨0, by norm_num⟩
  obtain ⟨m, hm⟩ := Circle.exists_int_of_exp_eq (A := Icc (-1 : ℝ) 1)
    (L.continuous.comp (((continuous_arc ε).comp continuous_subtype_val).subtype_mk hmem))
    (continuousOn_iff_continuous_domRestrict.1 (continuousOn_finsetSum _ fun i _ => hℓ i)) hlog
  have h1 := hm ⟨1, by norm_num⟩
  have h0 := hm ⟨-1, by norm_num⟩
  have e1 : (⟨arc ε 1, hmem ⟨1, by norm_num⟩⟩ : closedBall (0 : ℂ) 1) = ⟨-1, by simp⟩ :=
    Subtype.ext (Complex.ext (by simp [arc]) (by simp [arc]))
  have e0 : (⟨arc ε (-1), hmem ⟨-1, by norm_num⟩⟩ : closedBall (0 : ℂ) 1) = ⟨1, by simp⟩ :=
    Subtype.ext (Complex.ext (by simp [arc]) (by simp [arc]))
  simp only [comp_apply, domRestrict_apply] at h1 h0
  rw [e1] at h1
  rw [e0] at h0
  rw [h1, h0, Finset.sum_sub_distrib]
  ring

/-- A function with finitely many jumps is continuous after they are taken off. -/
theorem continuousOn_sub_jumps {I : Set ℝ} {g j : ℝ → ℝ} (Q : Finset ℝ) (hj : ∀ t ∉ Q, j t = 0)
    (hg : ∀ t ∈ I, ContinuousWithinAt (fun s => g s - if t < s then j t else 0) I t) :
    ContinuousOn (fun s => g s - ∑ τ ∈ Q, if τ < s then j τ else 0) I := by
  classical
  intro t ht
  have hsplit : ∀ s, g s - ∑ τ ∈ Q, (if τ < s then j τ else 0) =
      (g s - if t < s then j t else 0) - ∑ τ ∈ Q.erase t, if τ < s then j τ else 0 := fun s => by
    by_cases hQ : t ∈ Q
    · rw [← Finset.add_sum_erase Q _ hQ]
      ring
    · rw [hj t hQ, Finset.erase_eq_of_notMem hQ]
      simp
  have hconst : ∀ᶠ s in 𝓝 t, ∀ τ ∈ Q.erase t, (τ < s ↔ τ < t) :=
    (Q.erase t).eventually_all.2 fun τ hτ => by
      rcases (Finset.ne_of_mem_erase hτ).lt_or_gt with h | h
      · filter_upwards [Ioi_mem_nhds h] with s hs using iff_of_true hs h
      · filter_upwards [Iio_mem_nhds h] with s hs using iff_of_false (lt_asymm hs) (lt_asymm h)
  refine ContinuousWithinAt.congr (ContinuousWithinAt.sub (hg t ht) ?_) (fun s _ => hsplit s)
    (hsplit t)
  refine (continuousWithinAt_const
    (b := ∑ τ ∈ Q.erase t, if τ < t then j τ else 0)).congr_of_eventuallyEq ?_ rfl
  filter_upwards [mem_nhdsWithin_of_mem_nhds hconst] with s hs
  exact Finset.sum_congr rfl fun τ hτ => if_congr (hs τ hτ) rfl rfl

/-- **The change over a half of the circle from a logarithm with jumps.**  A logarithm `G` over a
half of the circle that jumps by `J q` turns at finitely many points `q` changes by the same sum for
both halves, up to these jumps. -/
theorem exists_change_of_jumps (hf : IsDiscMap f) (hnc : IsNowhereConstant f) (c : C(X, Circle)) :
    ∃ Δ : ℝ, ∀ ε : ℝ, ε ^ 2 = 1 → ∀ (G : X → ℝ) (J : X → ℤ) (E : Finset X), (∀ q ∉ E, J q = 0) →
      (∀ q ∈ E, ∃ t ∈ Ioo (-1 : ℝ) 1, f q = arc ε t) →
      (∀ t ∈ Icc (-1 : ℝ) 1, ∀ q, f q = arc ε t → Circle.exp (G q) = c q ∧
        ContinuousWithinAt (fun p => G p - if t < -(f p).re then J q * (2 * Real.pi) else 0)
          {p | ∃ s ∈ Icc (-1 : ℝ) 1, f p = arc ε s} q) →
      ∑ᶠ q ∈ f ⁻¹' {-1}, G q - ∑ᶠ q ∈ f ⁻¹' {1}, G q = Δ + (∑ q ∈ E, J q : ℤ) * (2 * Real.pi) := by
  classical
  obtain ⟨d, hd⟩ := hf.exists_degree hnc
  obtain ⟨Δ, hΔ⟩ := exists_change hf hnc (fun w hw => (hd w hw).2) c
  refine ⟨Δ, fun ε hε G J E hJ hE hG => ?_⟩
  obtain ⟨S, hSc, hS⟩ := exists_sections hf hnc hd hε
  have hSf : ∀ i, ∀ t ∈ Icc (-1 : ℝ) 1, f (S i t) = arc ε t := fun i t ht =>
    (hS t ht).2.subset (mem_range_self i)
  set Q : Finset ℝ := E.image fun q => -(f q).re
  have hQ : ∀ i, ∀ t ∈ Icc (-1 : ℝ) 1, t ∉ Q → J (S i t) = 0 := fun i t ht htQ => hJ _ fun hE' =>
    htQ (Finset.mem_image.2 ⟨_, hE', by rw [hSf i t ht]; simp [arc]⟩)
  have hQI : ∀ τ ∈ Q, τ ∈ Ioo (-1 : ℝ) 1 := fun τ hτ => by
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hτ
    obtain ⟨t, ht, htq⟩ := hE q hq
    rw [htq]
    simpa [arc] using ht
  let j : Fin d → ℝ → ℤ := fun i τ => if τ ∈ Q then J (S i τ) else 0
  have hj : ∀ i, ∀ t ∈ Icc (-1 : ℝ) 1, j i t = J (S i t) := fun i t ht => by
    by_cases h : t ∈ Q
    · exact if_pos h
    · exact (if_neg h).trans (hQ i t ht h).symm
  let K : Fin d → ℝ → ℤ := fun i t => ∑ τ ∈ Q, if τ < t then j i τ else 0
  have hK : ∀ i t, ((K i t : ℤ) : ℝ) * (2 * Real.pi) =
      ∑ τ ∈ Q, if τ < t then (j i τ : ℝ) * (2 * Real.pi) else 0 := fun i t => by
    simp only [K, Int.cast_sum, Finset.sum_mul, Int.cast_ite, Int.cast_zero, ite_mul, zero_mul]
  have hsum := hΔ ε hε S hS (fun i t => G (S i t) - K i t * (2 * Real.pi)) (fun i => ?_)
    fun i t ht => ?_
  · have h1 : ∑ i, G (S i 1) = ∑ᶠ q ∈ f ⁻¹' {-1}, G q := by
      obtain ⟨hi, hr⟩ := hS 1 (by norm_num)
      rw [show (-1 : ℂ) = arc ε 1 from Complex.ext (by simp [arc]) (by simp [arc]), ← hr,
        finsum_mem_range hi, finsum_eq_sum_of_fintype]
    have h0 : ∑ i, G (S i (-1)) = ∑ᶠ q ∈ f ⁻¹' {1}, G q := by
      obtain ⟨hi, hr⟩ := hS (-1) (by norm_num)
      rw [show (1 : ℂ) = arc ε (-1) from Complex.ext (by simp [arc]) (by simp [arc]), ← hr,
        finsum_mem_range hi, finsum_eq_sum_of_fintype]
    have hK0 : ∀ i, K i (-1) = 0 := fun i =>
      Finset.sum_eq_zero fun τ hτ => if_neg (hQI τ hτ).1.not_gt
    have hK1 : ∑ i, K i 1 = ∑ q ∈ E, J q := by
      have hτ : ∀ τ ∈ Q, ∑ i, (if τ < 1 then j i τ else 0) =
          ∑ q ∈ E.filter (fun q => -(f q).re = τ), J q := fun τ hτ => by
        have hI := Ioo_subset_Icc_self (hQI τ hτ)
        obtain ⟨hi, hr⟩ := hS τ hI
        simp only [if_pos (hQI τ hτ).2, hj _ τ hI]
        rw [← Finset.sum_image (f := J) (g := fun i => S i τ) fun a _ b _ h => hi h]
        refine (Finset.sum_subset (fun q hq => ?_) fun q hq hn => hJ q fun hqE => hn ?_).symm
        · obtain ⟨hqE, rfl⟩ := Finset.mem_filter.1 hq
          obtain ⟨t, -, ht⟩ := hE q hqE
          obtain ⟨i, hi⟩ : q ∈ range fun i => S i (-(f q).re) := by
            rw [hr, mem_preimage, mem_singleton_iff, ht]
            simp [arc]
          exact Finset.mem_image.2 ⟨i, Finset.mem_univ _, hi⟩
        · obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hq
          exact Finset.mem_filter.2 ⟨hqE, by rw [hSf i τ hI]; simp [arc]⟩
      rw [Finset.sum_comm, Finset.sum_congr rfl hτ]
      exact Finset.sum_fiberwise_of_maps_to (fun q hq => Finset.mem_image_of_mem _ hq) J
    rw [← h1, ← h0, ← hsum, ← hK1, Int.cast_sum, Finset.sum_mul, ← Finset.sum_sub_distrib,
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by rw [hK0, Int.cast_zero]; ring
  · simp only [hK]
    refine continuousOn_sub_jumps Q (fun t ht => by simp [j, ht]) fun t ht => ?_
    refine ((hG t ht _ (hSf i t ht)).2.comp (hSc i t ht)
      fun s hs => ⟨s, hs, hSf i s hs⟩).congr (fun s hs => ?_) ?_
    · simp [hSf i s hs, hj i t ht, arc]
    · simp [hSf i t ht, arc]
  · rw [Circle.exp_sub, Circle.exp_int_mul_two_pi, div_one]
    exact (hG t ht _ (hSf i t ht)).1

end Supplements.DiscLogs
