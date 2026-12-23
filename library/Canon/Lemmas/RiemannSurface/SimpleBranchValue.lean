/-
A branched cover of the disc over a convex set with one simple branch value.
-/
import Canon.Lemmas.RiemannSurface.SectorPuncture
import Canon.Lemmas.RiemannSurface.UnbranchedSheets

/-!
# One simple branch value

Over a convex set in which one value has one preimage fewer than the degree and all others as
many, a branched cover of the disc consists of the connected double cover through the branch
point and single sheets.  The logarithms seen from the branch value lift in as many ways as the
degree; the period fixes the lifts that start next to the simple points, and exchanges the other
two, as a punctured neighbourhood of the branch point is connected.

## Main results

* `DoubleCover.exists_lifts`: the lifts over the logarithms.
* `DiscBranchedCover.IsDiscMap.exists_branch_point`: the branch point and the neighbourhoods.
* `DiscBranchedCover.IsDiscMap.exists_split`: the double cover and the single sheets.
-/

noncomputable section

open Set Metric Filter Topology
open scoped Manifold ContDiff Real

namespace DoubleCover

variable {D : Set ℂ} {b : ℂ} {E : Type*} [TopologicalSpace E] [T2Space E]
  {f : E → ↥(D \ {b})}

/-- The logarithms form a connected set. -/
theorem preconnectedSpace_logSet (hD : Convex ℝ D) (hb : D ∈ 𝓝 b) :
    PreconnectedSpace (logSet D b) := by
  obtain ⟨ξ₀, H, hH⟩ := exists_contraction hD hb
  exact ⟨isPreconnected_of_forall ξ₀ fun η _ => ⟨(fun t : unitInterval => H (t, η)) '' univ,
    subset_univ _, ⟨0, mem_univ _, (hH η).1⟩, ⟨1, mem_univ _, (hH η).2⟩,
    isPreconnected_univ.image _ (H.continuous.comp (by fun_prop)).continuousOn⟩⟩

/-- **The lifts over the logarithms**: as many as the points of a fibre, through all of them. -/
theorem exists_lifts (hD : Convex ℝ D) (hb : D ∈ 𝓝 b) (hf : IsLocalHomeomorph f) {n : ℕ}
    (hn : 0 < n) (h : ∀ x, (f ⁻¹' {x}).ncard = n) :
    ∃ Λ : Fin n → logSet D b → E, (∀ i, Continuous (Λ i)) ∧ (∀ i ξ, f (Λ i ξ) = ofLog ξ) ∧
      (∀ ξ, Function.Injective fun i => Λ i ξ) ∧ ∀ ξ e, f e = ofLog ξ → ∃ i, Λ i ξ = e := by
  obtain ⟨ξ₀, H, hH⟩ := exists_contraction hD hb
  have := preconnectedSpace_logSet hD hb
  have hfin : ∀ x, (f ⁻¹' {x}).Finite := fun x => finite_of_ncard_pos (by rw [h]; exact hn)
  have := (hfin (ofLog ξ₀)).to_subtype
  set eqv : Fin n ≃ f ⁻¹' {ofLog ξ₀} :=
    (Finite.equivFinOfCardEq (by rw [Nat.card_coe_set_eq, h])).symm
  have hcov := isCoveringMap_of_forall_ncard_eq hf hn h
  set G : C(unitInterval × logSet D b, ↥(D \ {b})) :=
    ⟨ofLog ∘ H, continuous_ofLog.comp H.continuous⟩
  have hG0 : ∀ i, ∀ ξ, G (0, ξ) = f ((ContinuousMap.const (logSet D b) (eqv i).1) ξ) := fun i ξ => by
    show ofLog (H (0, ξ)) = f (eqv i).1
    rw [(hH ξ).1, show f (eqv i).1 = ofLog ξ₀ from (eqv i).2]
  set Λ : Fin n → logSet D b → E := fun i ξ =>
    hcov.liftHomotopy G (ContinuousMap.const _ (eqv i).1) (hG0 i) (1, ξ)
  have hc : ∀ i, Continuous (Λ i) := fun i => by fun_prop
  have hl : ∀ i ξ, f (Λ i ξ) = ofLog ξ := fun i ξ => by
    refine (congrFun (hcov.liftHomotopy_lifts G _ (hG0 i)) (1, ξ)).trans ?_
    show ofLog (H (1, ξ)) = _
    rw [(hH ξ).2]
  have hinj : ∀ ξ, Function.Injective fun i => Λ i ξ := fun ξ i j hij => by
    set Fi := hcov.liftHomotopy G (ContinuousMap.const _ (eqv i).1) (hG0 i) with hFi
    set Fj := hcov.liftHomotopy G (ContinuousMap.const _ (eqv j).1) (hG0 j) with hFj
    have := hcov.eq_of_comp_eq (g₁ := fun t => Fi (t, ξ)) (g₂ := fun t => Fj (t, ξ))
      (Fi.continuous.comp (by fun_prop)) (Fj.continuous.comp (by fun_prop))
      (funext fun t => (congrFun (hcov.liftHomotopy_lifts G _ (hG0 i)) (t, ξ)).trans
        (congrFun (hcov.liftHomotopy_lifts G _ (hG0 j)) (t, ξ)).symm) 1 hij
    have h0 := congrFun this 0
    simp only [hFi, hFj, hcov.liftHomotopy_zero] at h0
    exact eqv.injective (Subtype.ext h0)
  refine ⟨Λ, hc, hl, hinj, fun ξ e he => ?_⟩
  have := (hfin (ofLog ξ)).to_subtype
  obtain ⟨i, hi⟩ := (Function.Injective.bijective_of_nat_card_le
    (f := fun i => (⟨Λ i ξ, hl i ξ⟩ : f ⁻¹' {ofLog ξ}))
    (fun i j h' => hinj ξ (congrArg Subtype.val h'))
    (by rw [Nat.card_coe_set_eq, h, Nat.card_fin])).2 ⟨e, he⟩
  exact ⟨i, congrArg Subtype.val hi⟩

/-- Lifts that agree somewhere after a translation agree everywhere. -/
theorem comp_translate_eq (hD : Convex ℝ D) (hb : D ∈ 𝓝 b) (hf : IsLocalHomeomorph f) {n : ℕ}
    (hn : 0 < n) (h : ∀ x, (f ⁻¹' {x}).ncard = n) {Λ Λ' : logSet D b → E} (hc : Continuous Λ)
    (hc' : Continuous Λ') (hl : ∀ ξ, f (Λ ξ) = ofLog ξ) (hl' : ∀ ξ, f (Λ' ξ) = ofLog ξ) {m : ℤ}
    {ξ₁ : logSet D b} (he : Λ (translate m ξ₁) = Λ' ξ₁) (ξ : logSet D b) :
    Λ (translate m ξ) = Λ' ξ := by
  have := preconnectedSpace_logSet hD hb
  exact congrFun ((isCoveringMap_of_forall_ncard_eq hf hn h).eq_of_comp_eq
    (g₁ := Λ ∘ translate m) (hc.comp (continuous_translate m)) hc'
    (funext fun η => by simp only [Function.comp_apply, hl, hl', ofLog_translate]) ξ₁ he) ξ

omit [T2Space E] in
/-- The range of a lift over the logarithms is open. -/
theorem isOpen_range_lift (hf : IsLocalHomeomorph f) {Λ : logSet D b → E} (hc : Continuous Λ)
    (hl : ∀ ξ, f (Λ ξ) = ofLog ξ) : IsOpen (range Λ) := by
  refine isOpen_iff_mem_nhds.2 ?_
  rintro _ ⟨η, rfl⟩
  obtain ⟨W, hW, hWe⟩ := isLocalHomeomorph_iff_isOpenEmbedding_restrict.1 hf (Λ η)
  obtain ⟨V, hVW, hVo, hV⟩ := _root_.mem_nhds_iff.1 hW
  have hV' := (isOpenMap_ofLog _ (hc.isOpen_preimage V hVo)).mem_nhds
    (mem_image_of_mem ofLog (show η ∈ Λ ⁻¹' V from hV))
  rw [← hl η] at hV'
  filter_upwards [hf.continuous.continuousAt.preimage_mem_nhds hV', hVo.mem_nhds hV] with p hp hpV
  obtain ⟨ζ, hζV, hζ⟩ := hp
  exact ⟨ζ, congrArg Subtype.val (hWe.injective (a₁ := ⟨Λ ζ, hVW hζV⟩) (a₂ := ⟨p, hVW hpV⟩)
    ((hl ζ).trans hζ))⟩

omit [TopologicalSpace E] [T2Space E] in
/-- A lift fixed by the period is fixed by all its multiples. -/
theorem eq_of_ofLog_eq {Λ : logSet D b → E} (hper : ∀ ξ, Λ (translate 1 ξ) = Λ ξ)
    {ξ η : logSet D b} (h : ofLog ξ = ofLog η) : Λ ξ = Λ η := by
  obtain ⟨n, rfl⟩ := exists_eq_translate h
  induction n using Int.induction_on generalizing η with
  | zero => rw [translate_zero]
  | succ m ih =>
    rw [add_comm, ← translate_translate, hper]
    exact ih (ofLog_translate _ _)
  | pred m ih =>
    rw [← hper, translate_translate, show (1 : ℤ) + (-m - 1) = -m by ring]
    exact ih (ofLog_translate _ _)

end DoubleCover

namespace DiscBranchedCover

open EuclideanHalfSpace DoubleCover

namespace IsDiscMap

variable {X : Type*} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 2) X]
  [BorderedRiemannSurface X] [CompactSpace X] {f : X → ℂ}
  (hf : IsDiscMap f) (hnc : IsNowhereConstant f)
include hf hnc

omit [CompactSpace X] in
/-- Near a point that is not simple the punctured neighbourhoods contain connected ones. -/
theorem exists_punctured_connected {y : X} (hy : ¬ IsSimplePoint f y) {N : Set X} (hN : N ∈ 𝓝 y) :
    ∃ P ⊆ N, y ∉ P ∧ IsPreconnected P ∧ P ∪ {y} ∈ 𝓝 y := by
  set e := chartAt (EuclideanHalfSpace 2) y
  have hs : y ∈ e.source := mem_chart_source _ y
  have hpos : 0 < (coord e y).im := (coord_im_nonneg e y).lt_of_ne fun h =>
    hy (hf.isSimplePoint_of_mem_boundary hnc
      ((coord_im_eq_zero_iff (chart_mem_atlas _ y) hs).1 h.symm))
  obtain ⟨r₀, hr₀, hr₀'⟩ := exists_half_disc e hs hN
  set r := min r₀ (coord e y).im
  have hr : 0 < r := lt_min hr₀ hpos
  have him : ∀ z ∈ ball (coord e y) r, 0 < z.im := fun z hz => by
    rw [mem_ball_iff_norm] at hz
    have h1 := (Complex.abs_im_le_norm (z - coord e y)).trans_lt
      (hz.trans_le (min_le_right r₀ (coord e y).im))
    rw [Complex.sub_im] at h1
    linarith [(abs_lt.1 h1).1]
  have hin : ∀ z ∈ ball (coord e y) r, z ∈ half e ∧ param e z ∈ N := fun z hz =>
    hr₀' z (ball_subset_ball (min_le_left _ _) hz) (him z hz).le
  refine ⟨param e '' ((fun z => coord e y + z) '' (ball 0 r \ {0})), ?_, ?_, ?_, ?_⟩
  · rintro _ ⟨_, ⟨z, hz, rfl⟩, rfl⟩
    exact (hin _ (by simpa using hz.1)).2
  · rintro ⟨_, ⟨z, hz, rfl⟩, hzy⟩
    have := congrArg (coord e) hzy
    rw [coord_param e (hin _ (by simpa using hz.1)).1] at this
    exact hz.2 (by simpa using this)
  · refine ((SectorPuncture.isPreconnected_ball_diff r).image _ (by fun_prop)).image _ ?_
    refine (continuousOn_param e).mono ?_
    rintro _ ⟨z, hz, rfl⟩
    exact (hin _ (by simpa using hz.1)).1.2
  · have : ∀ᶠ q in 𝓝 y, q ∈ e.source ∧ coord e q ∈ ball (coord e y) r :=
      (e.open_source.eventually_mem hs).and
        (((continuousOn_coord e).continuousAt (e.open_source.mem_nhds hs)).eventually_mem
          (ball_mem_nhds _ hr))
    filter_upwards [this] with q ⟨hq, hqr⟩
    rcases eq_or_ne q y with rfl | hne
    · exact Or.inr rfl
    · refine Or.inl ⟨coord e q, ⟨coord e q - coord e y, ⟨?_, ?_⟩, add_sub_cancel _ _⟩,
        param_coord e hq⟩
      · rw [mem_ball_zero_iff, ← dist_eq_norm]
        exact hqr
      · intro h0
        rw [mem_singleton_iff, sub_eq_zero] at h0
        exact hne (by rw [← param_coord e hq, h0, param_coord e hs])

variable {d : ℕ} (hd : ∀ w : ℂ, ‖w‖ ≤ 1 → (f ⁻¹' {w}).ncard ≤ d)
  (hfullNhds : ∀ c : ℂ, ‖c‖ ≤ 1 → ∀ P : ℂ → Prop, (∀ᶠ w in 𝓝 c, P w) →
    ∃ w, P w ∧ ‖w‖ ≤ 1 ∧ w ≠ c ∧ (f ⁻¹' {w}).ncard = d)
include hd hfullNhds

omit hd in
/-- **The branch point.**  In a fibre with one point fewer than the degree one point has two
values nearby, the others one, and together they take all. -/
theorem exists_branch_point {c : ℂ} (hc : ‖c‖ ≤ 1) (hc1 : (f ⁻¹' {c}).ncard + 1 = d) :
    ∃ y₀, f y₀ = c ∧ ¬ IsSimplePoint f y₀ ∧ (∀ y, f y = c → y ≠ y₀ → IsSimplePoint f y) ∧
      ∀ N : X → Set X, (∀ y, f y = c → N y ∈ 𝓝 y) → ∃ U : X → Set X,
        (∀ y, f y = c → U y ⊆ N y ∧ IsOpen (U y) ∧ y ∈ U y ∧
          (∀ p ∈ U y, f p = c → p = y) ∧ (y ≠ y₀ → InjOn f (U y))) ∧
        (f ⁻¹' {c}).Pairwise (Function.onFun Disjoint U) ∧
        ∀ᶠ w in 𝓝 c, (∀ p, f p = w → ∃ y, f y = c ∧ p ∈ U y) ∧
          (‖w‖ ≤ 1 → w ≠ c → {p ∈ U y₀ | f p = w}.ncard = 2 ∧
            ∀ y, f y = c → y ≠ y₀ → ∃ p ∈ U y, f p = w) := by
  classical
  set F := (hf.finite_fibre hnc c).toFinset with hF
  have hmem : ∀ p, p ∈ F ↔ f p = c := fun p => by simp [hF]
  choose deg hdeg0 hdeg using fun p => hf.exists_local_fibres hnc p
  obtain ⟨O, hO, hdisj⟩ := (hf.finite_fibre hnc c).t2_separation
  have key : ∀ N : X → Set X, (∀ y, f y = c → N y ∈ 𝓝 y) → ∃ U : X → Set X,
      (∀ y, f y = c → U y ⊆ N y ∧ IsOpen (U y) ∧ y ∈ U y ∧ (∀ p ∈ U y, f p = c → p = y) ∧
        (deg y = 1 → InjOn f (U y))) ∧
      (f ⁻¹' {c}).Pairwise (Function.onFun Disjoint U) ∧
      ∀ᶠ w in 𝓝 c, (∀ p, f p = w → ∃ y, f y = c ∧ p ∈ U y) ∧
        (‖w‖ ≤ 1 → w ≠ c → ∀ y, f y = c → {p ∈ U y | f p = w}.ncard = deg y ∧
          ∀ p ∈ U y, f p = w → IsSimplePoint f p) := by
    intro N hN
    choose U hUsub hUo hpU hUuniq hUinj hUev using fun p =>
      hdeg p (if f p = c then N p ∩ O p else univ) (by
        split_ifs with h
        · exact inter_mem (hN p h) ((hO p).2.mem_nhds (hO p).1)
        · exact univ_mem)
    have hsub : ∀ y, f y = c → U y ⊆ N y ∩ O y := fun y hy => by
      have := hUsub y
      rwa [if_pos hy] at this
    refine ⟨U, fun y hy => ⟨fun p hp => (hsub y hy hp).1, hUo y, hpU y,
      fun p hp hpc => hUuniq y p hp (hpc.trans hy.symm), hUinj y⟩, fun a ha a' ha' hne =>
      ((hdisj ha ha' hne).mono (fun p hp => (hsub a ha hp).2) fun p hp => (hsub a' ha' hp).2), ?_⟩
    have hclosed : IsClosed (f '' (⋃ y ∈ F, U y)ᶜ) :=
      (((isOpen_biUnion fun y _ => hUo y).isClosed_compl).isCompact.image hf.continuous).isClosed
    have hnot : c ∉ f '' (⋃ y ∈ F, U y)ᶜ := by
      rintro ⟨p, hp, hpc⟩
      exact hp (mem_biUnion ((hmem p).2 hpc) (hpU p))
    have h2 : ∀ᶠ w in 𝓝 c, ∀ y ∈ F, ‖w‖ ≤ 1 → w ≠ c →
        {p ∈ U y | f p = w}.ncard = deg y ∧ ∀ p ∈ U y, f p = w → IsSimplePoint f p :=
      (eventually_all_finset F).2 fun y hy => by
        have := hUev y
        rwa [(hmem y).1 hy] at this
    filter_upwards [hclosed.isOpen_compl.mem_nhds hnot, h2] with w hw hw'
    refine ⟨fun p hp => ?_, fun h1 h2 y hy => hw' y ((hmem y).2 hy) h1 h2⟩
    by_contra hno
    refine hw ⟨p, fun hp' => hno ?_, hp⟩
    obtain ⟨y, hy, hpy⟩ := mem_iUnion₂.1 hp'
    exact ⟨y, (hmem y).1 hy, hpy⟩
  obtain ⟨U, hU, hUd, hev⟩ := key (fun _ => univ) fun _ _ => univ_mem
  obtain ⟨w, ⟨hcov, hcount⟩, hw1, hwc, hwd⟩ := hfullNhds c hc _ hev
  have hsum : ∑ y ∈ F, deg y = d := by
    have hspl : f ⁻¹' {w} = ⋃ y : F, {p ∈ U y | f p = w} := by
      ext p
      simp only [mem_preimage, mem_singleton_iff, mem_iUnion, mem_ofPred_eq]
      exact ⟨fun hp => let ⟨y, hy, hpy⟩ := hcov p hp; ⟨⟨y, (hmem y).2 hy⟩, hpy, hp⟩,
        fun ⟨_, _, hp⟩ => hp⟩
    rw [← hwd, hspl, ncard_iUnion_of_finite
      (fun y => (hf.finite_fibre hnc w).subset fun p hp => hp.2) (fun y y' hyy => ?_),
      finsum_eq_sum_of_fintype, ← Finset.sum_coe_sort]
    · exact Finset.sum_congr rfl fun y _ => ((hcount hw1 hwc y ((hmem y).1 y.2)).1).symm
    · exact (hUd ((hmem y).1 y.2) ((hmem y').1 y'.2) (Subtype.coe_ne_coe.2 hyy)).mono
        (fun p hp => hp.1) fun p hp => hp.1
  have hcard : F.card + 1 = d := by rw [← hc1, ncard_eq_toFinset_card _ (hf.finite_fibre hnc c)]
  obtain ⟨y₀, hy₀, hy₀2⟩ : ∃ y₀ ∈ F, 1 < deg y₀ := by
    by_contra! h
    have := (Finset.sum_le_sum h).trans_eq (Finset.sum_const_nat fun _ _ => rfl)
    omega
  have hrest : deg y₀ = 2 ∧ ∀ y ∈ F, y ≠ y₀ → deg y = 1 := by
    have h1 := Finset.add_sum_erase F deg hy₀
    have h2 : ∀ y ∈ F.erase y₀, 1 ≤ deg y := fun y _ => hdeg0 y
    have h3 := Finset.card_erase_add_one hy₀
    have h4 : ∑ y ∈ F.erase y₀, 1 ≤ ∑ y ∈ F.erase y₀, deg y := Finset.sum_le_sum h2
    rw [← Finset.card_eq_sum_ones] at h4
    refine ⟨by omega, fun y hy hne => le_antisymm ?_ (hdeg0 y)⟩
    by_contra hlt
    have h5 : ∑ y ∈ F.erase y₀, 1 < ∑ y ∈ F.erase y₀, deg y :=
      Finset.sum_lt_sum h2 ⟨y, Finset.mem_erase.2 ⟨hne, hy⟩, not_le.1 hlt⟩
    rw [← Finset.card_eq_sum_ones] at h5
    omega
  have hy₀c := (hmem y₀).1 hy₀
  refine ⟨y₀, hy₀c, fun hs => ?_, fun y hy hne => ?_, fun N hN => ?_⟩
  · have := hf.exists_local_fibres_simple hs (hdeg0 y₀) (hdeg y₀)
    omega
  · obtain ⟨-, hUy, hyU, -, hinj⟩ := hU y hy
    exact ⟨U y, hUy.mem_nhds hyU, hinj (hrest.2 y ((hmem y).2 hy) hne)⟩
  obtain ⟨U', hU', hUd', hev'⟩ := key N hN
  refine ⟨U', fun y hy => ?_, hUd', hev'.mono fun w ⟨h1, h2⟩ => ⟨h1, fun hw1 hw2 => ⟨?_, fun y hy hne => ?_⟩⟩⟩
  · obtain ⟨a, b, c', e, g⟩ := hU' y hy
    exact ⟨a, b, c', e, fun hne => g (hrest.2 y ((hmem y).2 hy) hne)⟩
  · rw [(h2 hw1 hw2 y₀ hy₀c).1, hrest.1]
  · obtain ⟨p, hp, hpw⟩ := nonempty_of_ncard_ne_zero (s := {p ∈ U' y | f p = w})
      (by rw [(h2 hw1 hw2 y hy).1, hrest.2 y ((hmem y).2 hy) hne]; exact one_ne_zero)
    exact ⟨p, hp, hpw⟩

omit hfullNhds in
/-- **The double cover and the single sheets** over a convex set with one simple branch value. -/
theorem exists_split {C : Set ℂ} (hC : Convex ℝ C) {b : ℂ} (hb : C ∈ 𝓝 b) {g gi : ℂ → ℂ}
    (hg : ContinuousOn g C) (hgi : ContinuousOn gi (g '' C)) (hli : LeftInvOn gi g C)
    (hgb : g '' C ∈ 𝓝 (g b)) (hg1 : ∀ w ∈ C, ‖g w‖ ≤ 1)
    (hfull : ∀ w ∈ C, w ≠ b → (f ⁻¹' {g w}).ncard = d)
    (hb1 : (f ⁻¹' {g b}).ncard + 1 = d) :
    ∃ (y₀ : X) (S₂ : Set X) (s : Fin (d - 2) → ℂ → X), f y₀ = g b ∧ y₀ ∈ S₂ ∧
      (∀ y ∈ S₂, f y ∈ g '' C) ∧ IsPreconnected (S₂ \ {y₀}) ∧
      (∀ y ∈ S₂, f y = g b → y = y₀) ∧
      (∀ w ∈ C, w ≠ b → {y ∈ S₂ | f y = g w}.ncard = 2) ∧
      (∀ y ∈ S₂, ∀ᶠ p in 𝓝 y, f p ∈ g '' C → p ∈ S₂) ∧
      (∀ i, ContinuousOn (s i) C ∧ ∀ w ∈ C, f (s i w) = g w ∧ s i w ∉ S₂) ∧
      (∀ w ∈ C, Function.Injective fun i => s i w) ∧
      (∀ w ∈ C, ∀ y, f y = g w → y ∈ S₂ ∨ ∃ i, s i w = y) ∧
      ∀ y, f y ∈ g '' C → y ≠ y₀ → ∀ N ∈ 𝓝 y, ∃ U ⊆ N, IsOpen U ∧ y ∈ U ∧ InjOn f U ∧
        ∀ᶠ w in 𝓝 (f y), ‖w‖ ≤ 1 → ∃ p ∈ U, f p = w := by
  classical
  have hbC : b ∈ C := mem_of_mem_nhds hb
  have hne : ∀ c : ℂ, ‖c‖ ≤ 1 → ∀ P : ℂ → Prop, (∀ᶠ w in 𝓝 c, P w) →
      ∃ w, P w ∧ ‖w‖ ≤ 1 ∧ w ≠ c ∧ (f ⁻¹' {w}).ncard = d := by
    obtain ⟨d', hd'⟩ := hf.exists_degree hnc
    have hsf := hf.finite_not_isSimplePoint hnc
    obtain ⟨w₀, hw₀C, hw₀b, hw₀⟩ : ∃ w ∈ C, w ≠ b ∧ ∀ q, f q = g w → IsSimplePoint f q := by
      have hbad : (C ∩ g ⁻¹' (f '' {q | ¬ IsSimplePoint f q})).Finite :=
        Finite.of_finite_image ((hsf.image f).subset (image_subset_iff.2 fun w hw => hw.2))
          (hli.injOn.mono inter_subset_left)
      obtain ⟨w, hwC, hw⟩ :=
        (((infinite_of_mem_nhds b hb).sdiff (hbad.union (finite_singleton b)))).nonempty
      exact ⟨w, hwC, fun e => hw (Or.inr e), fun q hq => by_contra fun hs =>
        hw (Or.inl ⟨hwC, q, hs, hq⟩)⟩
    have hdd : d' = d := by rw [← hfull w₀ hw₀C hw₀b, (hd' _ (hg1 w₀ hw₀C)).2 hw₀]
    intro c hc P hP
    have hev : ∀ᶠ w in 𝓝 c, P w ∧ (w ≠ c → ∀ q, f q = w → IsSimplePoint f q) := by
      refine hP.and ?_
      have hfin : ((f '' {q | ¬ IsSimplePoint f q}) \ {c}).Finite :=
        (hsf.image f).subset sdiff_subset
      filter_upwards [hfin.isClosed.isOpen_compl.mem_nhds fun h : c ∈ _ \ _ => h.2 rfl]
        with w hw hwc q hq
      by_contra hs
      exact hw ⟨⟨q, hs, hq⟩, hwc⟩
    obtain ⟨w, ⟨hw, hws⟩, hw1, hw2⟩ := exists_ne_of_eventually hc hev
    exact ⟨w, hw, hw1, hw2, hdd ▸ (hd' w hw1).2 (hws hw2)⟩
  obtain ⟨y₀, hy₀, hns, -, hkey⟩ :=
    hf.exists_branch_point hnc hne (hg1 b hbC) hb1
  have hd2 : 2 ≤ d := by
    have : 0 < (f ⁻¹' {g b}).ncard := (ncard_pos (hf.finite_fibre hnc _)).2 ⟨y₀, hy₀⟩
    omega
  obtain ⟨U, hU, hUd, hUev⟩ := hkey (fun _ => univ) fun _ _ => univ_mem
  -- the cover of the punctured set
  set E : Set X := {p | f p ∈ g '' C ∧ f p ≠ g b}
  have hmem : ∀ p : E, gi (f p) ∈ C \ {b} ∧ g (gi (f p)) = f p := fun ⟨p, ⟨w, hw, he⟩, hne⟩ => by
    show gi (f p) ∈ C \ {b} ∧ g (gi (f p)) = f p
    rw [← he, hli hw]
    exact ⟨⟨hw, fun h => hne (by rw [← he, show w = b from h])⟩, rfl⟩
  set π' : E → ↥(C \ {b}) := fun p => ⟨gi (f p), (hmem p).1⟩
  have hπg : ∀ p : E, g (π' p) = f p := fun p => (hmem p).2
  have hπc : Continuous π' := Continuous.subtype_mk
    (hgi.comp_continuous (hf.continuous.comp continuous_subtype_val) fun p => p.2.1) _
  have hsimple : ∀ p : E, ∀ N ∈ 𝓝 (p : X), ∃ U ⊆ N, IsOpen U ∧ (p : X) ∈ U ∧ InjOn f U ∧
      ∀ᶠ w in 𝓝 (f p), ‖w‖ ≤ 1 → ∃ r ∈ U, f r = w := fun p N hN =>
    hf.exists_injOn_of_ncard_eq hnc hd
      (by rw [← hπg p]; exact hfull _ (π' p).2.1 (π' p).2.2) hN
  have hgE : ∀ w : ↥(C \ {b}), g w ∈ g '' C ∧ g w ≠ g b := fun w =>
    ⟨mem_image_of_mem g w.2.1, fun h => w.2.2 (hli.injOn w.2.1 hbC h)⟩
  have hπo : IsOpenMap π' := by
    rw [isOpenMap_iff_nhds_le]
    intro p
    rw [le_map_iff]
    intro W hW
    rw [nhds_subtype_eq_comap, mem_comap] at hW
    obtain ⟨N, hN, hNW⟩ := hW
    obtain ⟨U₁, hUN, -, -, -, hev⟩ := hsimple p N hN
    have hgc : ContinuousAt (fun w : ↥(C \ {b}) => g w) (π' p) :=
      (hg.comp_continuous continuous_subtype_val fun w => w.2.1).continuousAt
    have hev' : ∀ᶠ w : ↥(C \ {b}) in 𝓝 (π' p), ‖g w‖ ≤ 1 → ∃ r ∈ U₁, f r = g w :=
      (show Tendsto (fun w : ↥(C \ {b}) => g w) (𝓝 (π' p)) (𝓝 (f p)) from hπg p ▸ hgc).eventually hev
    filter_upwards [hev'] with w hw
    obtain ⟨r, hr, hrw⟩ := hw (hg1 w w.2.1)
    exact ⟨⟨r, show f r ∈ g '' C ∧ f r ≠ g b from hrw ▸ hgE w⟩, hNW (hUN hr),
      Subtype.ext (show gi (f r) = w by rw [hrw, hli w.2.1])⟩
  have hloc : IsLocalHomeomorph π' := by
    refine isLocalHomeomorph_iff_isOpenEmbedding_restrict.2 fun p => ?_
    obtain ⟨U₁, -, hUo, hpU, hinj, -⟩ := hsimple p univ univ_mem
    exact ⟨_, (hUo.preimage continuous_subtype_val).mem_nhds hpU,
      IsOpenEmbedding.of_continuous_injective_isOpenMap (hπc.comp continuous_subtype_val)
        (fun p p' h => Subtype.ext (Subtype.ext (hinj p.2 p'.2 (by
          rw [← hπg p.1, ← hπg p'.1]
          exact congrArg (fun w : ↥(C \ {b}) => g w) h))))
        (hπo.comp (hUo.preimage continuous_subtype_val).isOpenMap_subtype_val)⟩
  have hcount : ∀ w, (π' ⁻¹' {w}).ncard = d := fun w => by
    rw [← hfull w w.2.1 w.2.2, ← ncard_image_of_injective _ Subtype.val_injective]
    congr 1
    ext r
    exact ⟨fun ⟨p, hp, hpr⟩ => hpr ▸ (hπg p).symm.trans
        (congrArg (fun w : ↥(C \ {b}) => g w) hp),
      fun hr => ⟨⟨r, show f r ∈ g '' C ∧ f r ≠ g b from (show f r = g w from hr) ▸ hgE w⟩,
        Subtype.ext (show gi (f r) = w by rw [show f r = g w from hr, hli w.2.1]), rfl⟩⟩
  have hd0 : 0 < d := by omega
  obtain ⟨Λ, hΛc, hΛ, hΛi, hΛall⟩ := exists_lifts hC hb hloc hd0 hcount
  have hfΛ : ∀ i ξ, f (Λ i ξ : X) = g (ofLog ξ : ↥(C \ {b})) := fun i ξ => by
    rw [← hπg, hΛ]
  -- far left the lifts stay next to the fibre of the branch value
  obtain ⟨c, hc⟩ : ∃ c : ℝ, ∀ ξ : ℂ, ξ.re ≤ c → ξ ∈ logSet C b ∧
      ((∀ p, f p = g (b + Complex.exp ξ) → ∃ y, f y = g b ∧ p ∈ U y) ∧
        {p ∈ U y₀ | f p = g (b + Complex.exp ξ)}.ncard = 2 ∧
        ∀ y, f y = g b → y ≠ y₀ → ∃ p ∈ U y, f p = g (b + Complex.exp ξ)) := by
    obtain ⟨δ, hδ, hδs⟩ := Metric.mem_nhds_iff.1
      (inter_mem hb ((hg.continuousAt hb).preimage_mem_nhds hUev))
    refine ⟨Real.log (δ / 2), fun ξ hξ => ?_⟩
    have hin := hδs (show b + Complex.exp ξ ∈ ball b δ by
      rw [mem_ball, dist_eq_norm, add_sub_cancel_left, Complex.norm_exp]
      exact (Real.exp_le_exp.2 hξ).trans_lt (by rw [Real.exp_log] <;> linarith))
    obtain ⟨h1, h2⟩ := hin.2
    refine ⟨hin.1, h1, h2 (hg1 _ hin.1) fun e => ?_⟩
    have := hli.injOn hin.1 hbC e
    simp [Complex.exp_ne_zero] at this
  set K : Set (logSet C b) := {ξ | (ξ : ℂ).re ≤ c} with hK
  have hKp : IsPreconnected K := by
    rw [← IsInducing.subtypeVal.isPreconnected_image]
    have : Subtype.val '' K = {ξ : ℂ | ξ.re ≤ c} := by
      ext ξ
      exact ⟨fun ⟨η, hη, he⟩ => he ▸ hη, fun h => ⟨⟨ξ, (hc ξ h).1⟩, h, rfl⟩⟩
    rw [this]
    exact (convex_halfSpace_le Complex.reLm.isLinear c).isPreconnected
  set ξ' : logSet C b := ⟨c, (hc c (by simp)).1⟩ with hξ'
  have hξK : ξ' ∈ K := show ((c : ℂ)).re ≤ c by simp
  have hTK : ∀ (n : ℤ) {ξ}, ξ ∈ K → translate n ξ ∈ K := fun n ξ hξ => by
    show (((ξ : ℂ) + n * (2 * π * Complex.I))).re ≤ c
    simpa using (show (ξ : ℂ).re ≤ c from hξ)
  have hinU : ∀ i, ∀ ξ ∈ K, ∃ y, f y = g b ∧ (Λ i ξ : X) ∈ U y := fun i ξ hξ =>
    (hc ξ hξ).2.1 _ (hfΛ i ξ)
  choose lab hlab using fun i => hinU i ξ' hξK
  have hdisj : ∀ {y y' p}, f y = g b → f y' = g b → p ∈ U y → p ∈ U y' → y = y' :=
    fun {y y' p} hy hy' hp hp' => by
      by_contra hne'
      exact disjoint_left.1 (hUd hy hy' hne') hp hp'
  have hstay : ∀ i, ∀ ξ ∈ K, (Λ i ξ : X) ∈ U (lab i) := by
    intro i ξ hξ
    have hpc : IsPreconnected ((fun ξ => (Λ i ξ : X)) '' K) :=
      hKp.image _ (continuous_subtype_val.comp (hΛc i)).continuousOn
    refine hpc.subset_left_of_subset_union (u := U (lab i))
      (v := ⋃ y ∈ f ⁻¹' {g b} \ {lab i}, U y) (hU _ (hlab i).1).2.1
      (isOpen_biUnion fun y hy => (hU y hy.1).2.1) ?_ ?_ ⟨_, mem_image_of_mem _ hξK, (hlab i).2⟩
      (mem_image_of_mem _ hξ)
    · exact disjoint_iUnion₂_right.2 fun y hy => hUd (hlab i).1 hy.1 fun e => hy.2 e.symm
    · rintro _ ⟨η, hη, rfl⟩
      obtain ⟨y, hy, hyU⟩ := hinU i η hη
      rcases eq_or_ne y (lab i) with rfl | hne'
      exacts [Or.inl hyU, Or.inr (mem_biUnion ⟨hy, hne'⟩ hyU)]
  -- exactly two lifts start next to the branch point
  set A := {i | lab i = y₀}
  have hA : A.ncard = 2 := by
    have hset : {p ∈ U y₀ | f p = g (b + Complex.exp (ξ' : ℂ))} =
        (fun i => (Λ i ξ' : X)) '' A := by
      ext p
      constructor
      · rintro ⟨hp, hpe⟩
        have hpE : p ∈ E := show f p ∈ g '' C ∧ f p ≠ g b from hpe ▸ hgE (ofLog ξ')
        obtain ⟨i, hi⟩ := hΛall ξ' ⟨p, hpE⟩ (Subtype.ext (by
          show gi (f p) = _
          rw [hpe]
          exact hli (ofLog ξ' : ↥(C \ {b})).2.1))
        exact ⟨i, hdisj (hlab i).1 hy₀ (hlab i).2 (by rw [hi]; exact hp), congrArg Subtype.val hi⟩
      · rintro ⟨i, hi, rfl⟩
        exact ⟨(show lab i = y₀ from hi) ▸ (hlab i).2, hfΛ i ξ'⟩
    rw [← (hc c (by simp)).2.2.1, hset, ncard_image_of_injective _
      (fun i j h => hΛi ξ' (Subtype.ext h))]
  obtain ⟨i₀, i₁, h01, hA01⟩ := ncard_eq_two.1 hA
  have hi₀ : lab i₀ = y₀ := show i₀ ∈ A from hA01 ▸ mem_insert i₀ {i₁}
  have hi₁ : lab i₁ = y₀ := show i₁ ∈ A from hA01 ▸ mem_insert_of_mem i₀ rfl
  have hfix : ∀ i, lab i ≠ y₀ → ∀ ξ, Λ i (translate 1 ξ) = Λ i ξ := fun i hi =>
    comp_translate_eq hC hb hloc hd0 hcount (hΛc i) (hΛc i) (hΛ i) (hΛ i) (ξ₁ := ξ') <|
      Subtype.ext <| (hU _ (hlab i).1).2.2.2.2 hi (hstay i _ (hTK 1 hξK)) (hlab i).2
        (by rw [hfΛ, hfΛ, ofLog_translate])
  have hmove : ∀ i, lab i = y₀ → ∃ j ∈ A, ∀ ξ, Λ i (translate 1 ξ) = Λ j ξ := fun i hi => by
    obtain ⟨j, hj⟩ := hΛall ξ' (Λ i (translate 1 ξ')) (by rw [hΛ, ofLog_translate])
    refine ⟨j, ?_, comp_translate_eq hC hb hloc hd0 hcount (hΛc i) (hΛc j) (hΛ i) (hΛ j) hj.symm⟩
    have h1 := hstay i _ (hTK 1 hξK)
    rw [hi, ← hj] at h1
    exact hdisj (hlab j).1 hy₀ (hlab j).2 h1
  have hrange : ∀ i, IsOpen (range (Λ i)) := fun i => isOpen_range_lift hloc (hΛc i) (hΛ i)
  have hswap : (∀ ξ, Λ i₀ (translate 1 ξ) = Λ i₁ ξ) ∧ ∀ ξ, Λ i₁ (translate 1 ξ) = Λ i₀ ξ := by
    obtain ⟨j₀, hj₀, he₀⟩ := hmove i₀ hi₀
    obtain ⟨j₁, hj₁, he₁⟩ := hmove i₁ hi₁
    have hne01 : j₀ ≠ j₁ := fun e => h01 (hΛi (translate 1 ξ') (by
      show Λ i₀ _ = Λ i₁ _
      rw [he₀, he₁, e]))
    rw [hA01] at hj₀ hj₁
    rcases hj₀ with rfl | hj₀
    swap
    · rw [mem_singleton_iff] at hj₀
      subst hj₀
      rcases hj₁ with rfl | hj₁
      · exact ⟨he₀, he₁⟩
      · exact absurd (mem_singleton_iff.1 hj₁).symm hne01
    exfalso
    have hj₁' : j₁ = i₁ := by
      rcases hj₁ with rfl | hj₁
      exacts [absurd rfl hne01, mem_singleton_iff.1 hj₁]
    rw [hj₁'] at he₁
    have hper : ∀ i ξ, Λ i (translate 1 ξ) = Λ i ξ := fun i => by
      by_cases hi : lab i = y₀
      · rcases (show i ∈ ({j₀, i₁} : Set _) from hA01 ▸ hi) with rfl | hi'
        exacts [he₀, (mem_singleton_iff.1 hi') ▸ he₁]
      · exact hfix i hi
    -- a connected punctured neighbourhood lies in one range
    obtain ⟨P, hPsub, hy₀P, hPc, hPn⟩ := hf.exists_punctured_connected hnc hns
      (inter_mem ((hU y₀ hy₀).2.1.mem_nhds (hU y₀ hy₀).2.2.1)
        (hf.continuous.continuousAt.preimage_mem_nhds (hy₀.symm ▸ hgb)))
    have hPE : P ⊆ E := fun p hp => ⟨(hPsub hp).2, fun e =>
      hy₀P (((hU y₀ hy₀).2.2.2.1 p (hPsub hp).1 e) ▸ hp)⟩
    obtain ⟨p₀, hp₀⟩ : P.Nonempty := by
      by_contra hem
      rw [not_nonempty_iff_eq_empty] at hem
      rw [hem, empty_union] at hPn
      exact hns ⟨_, hPn, injOn_singleton f y₀⟩
    have hcover : ∀ q : E, ∃ i, q ∈ range (Λ i) := fun q => by
      obtain ⟨ξ, hξ⟩ := exists_ofLog_eq (π' q)
      obtain ⟨i, hi⟩ := hΛall ξ q hξ.symm
      exact ⟨i, ξ, hi⟩
    obtain ⟨i, hi⟩ := hcover ⟨p₀, hPE hp₀⟩
    have hPsubE : Subtype.val ⁻¹' P ⊆ range (Λ i) := by
      refine (IsInducing.subtypeVal.isPreconnected_image.1 ?_).subset_left_of_subset_union
        (v := ⋃ j ∈ {j | j ≠ i}, range (Λ j)) (hrange i)
        (isOpen_biUnion fun j _ => hrange j) ?_ ?_ ⟨⟨p₀, hPE hp₀⟩, hp₀, hi⟩
      · rwa [Subtype.image_preimage_coe, inter_eq_right.2 hPE]
      · refine disjoint_iUnion₂_right.2 fun j hj => disjoint_left.2 ?_
        rintro _ ⟨ξ, rfl⟩ ⟨η, hη⟩
        have he : ofLog η = ofLog ξ := by rw [← hΛ j η, hη, hΛ]
        exact hj (hΛi ξ ((eq_of_ofLog_eq (hper j) he).symm.trans hη))
      · intro q _
        obtain ⟨j, hj⟩ := hcover q
        rcases eq_or_ne j i with rfl | hne'
        exacts [Or.inl hj, Or.inr (mem_biUnion hne' hj)]
    refine hns ⟨_, hPn, ?_⟩
    rintro p hp p' hp' hpp
    rcases hp with hp | hp <;> rcases hp' with hp' | hp'
    · obtain ⟨ξ, hξ⟩ := hPsubE (show (⟨p, hPE hp⟩ : E) ∈ Subtype.val ⁻¹' P from hp)
      obtain ⟨η, hη⟩ := hPsubE (show (⟨p', hPE hp'⟩ : E) ∈ Subtype.val ⁻¹' P from hp')
      have he : ofLog ξ = ofLog η := by
        rw [← hΛ i ξ, ← hΛ i η, hξ, hη]
        exact Subtype.ext (congrArg gi hpp)
      exact congrArg Subtype.val (hξ.symm.trans ((eq_of_ofLog_eq (hper i) he).trans hη))
    · exact absurd (hpp.trans (by rw [show p' = y₀ from hp', hy₀])) (hPE hp).2
    · exact absurd (hpp.symm.trans (by rw [show p = y₀ from hp, hy₀])) (hPE hp').2
    · exact (show p = y₀ from hp).trans (show p' = y₀ from hp').symm
  obtain ⟨hsw₀, hsw₁⟩ := hswap
  -- the two lifts at any logarithm exhaust the range of the first
  have hpair : ∀ (n : ℤ) ξ, (Λ i₀ (translate n ξ) = Λ i₀ ξ ∨ Λ i₀ (translate n ξ) = Λ i₁ ξ) := by
    intro n
    induction n using Int.induction_on with
    | zero => exact fun ξ => Or.inl (by rw [translate_zero])
    | succ m ih =>
      intro ξ
      rw [← translate_translate]
      rcases ih (translate 1 ξ) with h | h <;> rw [h]
      exacts [Or.inr (hsw₀ ξ), Or.inl (hsw₁ ξ)]
    | pred m ih =>
      intro ξ
      have hh : translate (-(m : ℤ)) ξ = translate (-m) (translate 0 ξ) := by rw [translate_zero]
      rw [show -(m : ℤ) - 1 = -m + -1 by ring, ← translate_translate]
      have h1 : translate 1 (translate (-1) ξ) = ξ := by
        rw [translate_translate, show (1 : ℤ) + -1 = 0 by ring, translate_zero]
      have e₀ : Λ i₀ (translate (-1) ξ) = Λ i₁ ξ := by rw [← hsw₁ (translate (-1) ξ), h1]
      have e₁ : Λ i₁ (translate (-1) ξ) = Λ i₀ ξ := by rw [← hsw₀ (translate (-1) ξ), h1]
      rcases ih (translate (-1) ξ) with h | h <;> rw [h]
      exacts [Or.inr e₀, Or.inl e₁]
  set T : Set X := (fun ξ => (Λ i₀ ξ : X)) '' univ
  have hT01 : ∀ ξ, (Λ i₁ ξ : X) ∈ T := fun ξ =>
    ⟨translate 1 ξ, mem_univ _, congrArg Subtype.val (hsw₀ ξ)⟩
  have hTfib : ∀ ξ j, (Λ j ξ : X) ∈ T → j = i₀ ∨ j = i₁ := fun ξ j ⟨η, _, hη⟩ => by
    have he : ofLog η = ofLog ξ := by
      rw [← hΛ i₀ η, ← hΛ j ξ]
      exact congrArg π' (Subtype.ext hη)
    obtain ⟨n, rfl⟩ := exists_eq_translate he
    have hη' : (Λ i₀ (translate n ξ) : X) = Λ j ξ := hη
    rcases hpair n ξ with h | h <;> rw [h] at hη'
    exacts [Or.inl (hΛi ξ (Subtype.ext hη'.symm)), Or.inr (hΛi ξ (Subtype.ext hη'.symm))]
  have hTne : y₀ ∉ T := by
    rintro ⟨η, -, hη⟩
    exact (Λ i₀ η).2.2 ((congrArg f hη).trans hy₀)
  -- the single sheets
  have hrest : Nat.card (↥Aᶜ) = d - 2 := by
    rw [Nat.card_coe_set_eq, ncard_compl, hA, Nat.card_fin]
  set idx : Fin (d - 2) ≃ ↥Aᶜ := (Finite.equivFinOfCardEq hrest).symm
  have hsolve : ∀ w : ℂ, ∃ ξ : logSet C b, ∀ h : w ∈ C \ {b}, ofLog ξ = ⟨w, h⟩ := fun w => by
    by_cases h : w ∈ C \ {b}
    · obtain ⟨ξ, hξ⟩ := exists_ofLog_eq (D := C) ⟨w, h⟩
      exact ⟨ξ, fun _ => hξ⟩
    · exact ⟨ξ', fun h' => absurd h' h⟩
  choose lg hlg using hsolve
  have hwd : ∀ (i : ↥Aᶜ) {ξ η}, ofLog ξ = ofLog η → Λ i ξ = Λ i η := fun i ξ η h =>
    eq_of_ofLog_eq (hfix i i.2) h
  set s : Fin (d - 2) → ℂ → X := fun i w =>
    if w = b then lab (idx i) else (Λ (idx i) (lg w) : X)
  have hsne : ∀ {i w}, w ≠ b → s i w = (Λ (idx i) (lg w) : X) := fun h => if_neg h
  have hsb : ∀ i, s i b = lab (idx i) := fun i => if_pos rfl
  have hsv : ∀ i, ∀ w ∈ C, f (s i w) = g w := fun i w hw => by
    rcases eq_or_ne w b with rfl | h
    · rw [hsb]; exact (hlab _).1
    · rw [hsne h, hfΛ, hlg w ⟨hw, h⟩]
  refine ⟨y₀, insert y₀ T, s, hy₀, mem_insert _ _, ?_, ?_, ?_, fun w hw hwb => ?_, ?_,
    fun i => ⟨?_, fun w hw => ⟨hsv i w hw, ?_⟩⟩, fun w hw i j hij => ?_, fun w hw y hy => ?_, ?_⟩
  · rintro y (rfl | ⟨η, -, rfl⟩)
    exacts [hy₀ ▸ mem_image_of_mem g hbC, (Λ i₀ η).2.1]
  · have : insert y₀ T \ {y₀} = T := insert_sdiff_self_of_notMem hTne
    rw [this]
    have := preconnectedSpace_logSet hC hb
    exact isPreconnected_univ.image _ (continuous_subtype_val.comp (hΛc i₀)).continuousOn
  · rintro y (rfl | ⟨η, -, rfl⟩) h
    exacts [rfl, absurd h (Λ i₀ η).2.2]
  · obtain ⟨ξ, hξ⟩ := exists_ofLog_eq (D := C) ⟨w, hw, hwb⟩
    have hval : ∀ j, f (Λ j ξ : X) = g w := fun j => by rw [hfΛ, hξ]
    rw [show {y ∈ insert y₀ T | f y = g w} = {(Λ i₀ ξ : X), (Λ i₁ ξ : X)} from ?_,
      ncard_pair fun e => h01 (hΛi ξ (Subtype.ext e))]
    ext y
    constructor
    · rintro ⟨rfl | hyT, hyw⟩
      · exact absurd (hli.injOn hw hbC (hyw.symm.trans hy₀)) hwb
      · have hyE : y ∈ E := show f y ∈ g '' C ∧ f y ≠ g b from hyw ▸ hgE ⟨w, hw, hwb⟩
        obtain ⟨j, hj⟩ := hΛall ξ ⟨y, hyE⟩ (Subtype.ext (by
          show gi (f y) = _
          rw [hyw, hli hw, hξ]))
        rcases hTfib ξ j (by rw [hj]; exact hyT) with rfl | rfl
        exacts [Or.inl (congrArg Subtype.val hj).symm, Or.inr (congrArg Subtype.val hj).symm]
    · rintro (rfl | rfl)
      exacts [⟨Or.inr ⟨ξ, mem_univ _, rfl⟩, hval i₀⟩, ⟨Or.inr (hT01 ξ), hval i₁⟩]
  · -- relatively open
    rintro y (rfl | hyT)
    · have hev : ∀ᶠ p in 𝓝 y, p ∈ U y ∧
          (f p ∈ g '' C → dist (gi (f p)) b < Real.exp c) := by
        refine ((hU y hy₀).2.1.eventually_mem (hU y hy₀).2.2.1).and ?_
        have h1 : ∀ᶠ z in 𝓝[g '' C] g b, dist (gi z) b < Real.exp c :=
          (hgi (g b) (mem_image_of_mem g hbC)).eventually (by
            rw [hli hbC]
            exact ball_mem_nhds _ (Real.exp_pos c))
        rw [eventually_nhdsWithin_iff, ← hy₀] at h1
        exact hf.continuous.continuousAt.eventually h1
      filter_upwards [hev] with p ⟨hpU, hpd⟩ hpC
      rcases eq_or_ne (f p) (g b) with he | he
      · exact Or.inl ((hU y hy₀).2.2.2.1 p hpU he)
      · obtain ⟨ξ, hξ⟩ := exists_ofLog_eq (π' ⟨p, hpC, he⟩)
        have hξK' : ξ ∈ K := by
          have h1 : b + Complex.exp (ξ : ℂ) = gi (f p) := congrArg Subtype.val hξ
          have h2 := hpd hpC
          rw [← h1, dist_eq_norm, add_sub_cancel_left, Complex.norm_exp] at h2
          exact (Real.exp_lt_exp.1 h2).le
        obtain ⟨j, hj⟩ := hΛall ξ ⟨p, hpC, he⟩ hξ.symm
        have hjy : lab j = y := hdisj (hlab j).1 hy₀ (hstay j ξ hξK') (by rw [hj]; exact hpU)
        refine Or.inr ?_
        rcases (show j ∈ ({i₀, i₁} : Set _) from hA01 ▸ hjy) with rfl | hj'
        · exact ⟨ξ, mem_univ _, congrArg Subtype.val hj⟩
        · rw [mem_singleton_iff] at hj'
          rw [show p = (Λ j ξ : X) from (congrArg Subtype.val hj).symm, hj']
          exact hT01 ξ
    · obtain ⟨η, -, rfl⟩ := hyT
      have h1 := (hrange i₀).mem_nhds (mem_range_self η)
      rw [nhds_subtype_eq_comap, mem_comap] at h1
      obtain ⟨N, hN, hNs⟩ := h1
      filter_upwards [hN, hf.continuous.continuousAt.eventually
        (eventually_ne_nhds (Λ i₀ η).2.2)] with p hpN hpne hpC
      obtain ⟨ζ, hζ⟩ := hNs (show (⟨p, hpC, hpne⟩ : E) ∈ Subtype.val ⁻¹' N from hpN)
      exact Or.inr ⟨ζ, mem_univ _, congrArg Subtype.val hζ⟩
  · -- continuity of a single sheet
    intro w hw
    rcases eq_or_ne w b with rfl | hwb
    · rw [ContinuousWithinAt, hsb]
      intro N hN
      have hli' : lab (idx i) ≠ y₀ := (idx i).2
      obtain ⟨U', hU', -, hev⟩ := hkey
        (fun y => if y = lab (idx i) then N ∩ U y else univ) fun y hy => by
          split_ifs with h
          · exact inter_mem (h ▸ hN) ((hU y hy).2.1.mem_nhds (hU y hy).2.2.1)
          · exact univ_mem
      have hsub := (hU' _ (hlab (idx i)).1).1
      rw [if_pos rfl] at hsub
      have hgt : Tendsto g (𝓝[C] w) (𝓝 (g w)) := hg w hw
      rw [Filter.mem_map]
      filter_upwards [hgt.eventually hev, self_mem_nhdsWithin,
        nhdsWithin_le_nhds (ball_mem_nhds w (Real.exp_pos c))] with z hz hzC hzd
      show s i z ∈ N
      rcases eq_or_ne z w with rfl | hzw
      · rw [hsb]; exact mem_of_mem_nhds hN
      · obtain ⟨p, hpU, hpz⟩ := (hz.2 (hg1 z hzC)
          fun e => hzw (hli.injOn hzC hw e)).2 _ (hlab (idx i)).1 hli'
        have hl := congrArg Subtype.val (hlg z ⟨hzC, hzw⟩)
        have hlgK : lg z ∈ K := by
          rw [mem_ball, dist_eq_norm, ← show w + Complex.exp (lg z : ℂ) = z from hl,
            add_sub_cancel_left, Complex.norm_exp] at hzd
          exact (Real.exp_lt_exp.1 hzd).le
        have hp : (Λ (idx i) (lg z) : X) = p := (hU _ (hlab (idx i)).1).2.2.2.2 hli'
          (hstay _ _ hlgK) (hsub hpU).2 (by rw [hpz, hfΛ, hlg z ⟨hzC, hzw⟩])
        rw [hsne hzw, hp]
        exact (hsub hpU).1
    · set η := lg w
      have hη : b + Complex.exp (η : ℂ) = w := congrArg Subtype.val (hlg w ⟨hw, hwb⟩)
      set L : ℂ → ℂ := fun z => (η : ℂ) + Complex.log ((z - b) / Complex.exp (η : ℂ)) with hL
      have hev : ∀ᶠ z in 𝓝[C] w, z ∈ C ∧ z ≠ b :=
        eventually_mem_nhdsWithin.and (eventually_nhdsWithin_of_eventually_nhds
          (eventually_ne_nhds hwb))
      have hLe : ∀ z ∈ C, z ≠ b → b + Complex.exp (L z) = z := fun z hz hzb => by
        rw [hL, Complex.exp_add, Complex.exp_log (div_ne_zero (sub_ne_zero.2 hzb)
          (Complex.exp_ne_zero _))]
        field_simp
        ring
      have hL1 : (w - b) / Complex.exp (η : ℂ) = 1 := by
        rw [← hη]; simp
      have hLc : ContinuousAt L w := by
        refine continuousAt_const.add (ContinuousAt.clog (by fun_prop) ?_)
        show (w - b) / _ ∈ Complex.slitPlane
        rw [hL1]
        exact Complex.one_mem_slitPlane
      have hLw : L w = η := by simp [hL, hL1]
      set M : ℂ → logSet C b := fun z => if h : L z ∈ logSet C b then ⟨L z, h⟩ else η
      have hMz : ∀ z ∈ C, z ≠ b → (M z : ℂ) = L z := fun z hz hzb => by
        simp only [M, dif_pos (show L z ∈ logSet C b from
          (show b + Complex.exp (L z) ∈ C by rw [hLe z hz hzb]; exact hz))]
      have hMc : Tendsto M (𝓝[C] w) (𝓝 η) := by
        refine tendsto_subtype_rng.2 ?_
        refine Tendsto.congr' ?_ ((hLw ▸ hLc.tendsto).mono_left nhdsWithin_le_nhds)
        filter_upwards [hev] with z hz using (hMz z hz.1 hz.2).symm
      rw [ContinuousWithinAt, hsne hwb]
      refine ((continuous_subtype_val.comp (hΛc (idx i))).tendsto η |>.comp hMc).congr' ?_
      filter_upwards [hev] with z hz
      rw [hsne hz.2]
      refine congrArg Subtype.val (hwd (idx i) ?_)
      rw [hlg z hz]
      exact Subtype.ext (by show b + Complex.exp (M z : ℂ) = z; rw [hMz z hz.1 hz.2, hLe z hz.1 hz.2])
  · intro h
    rcases eq_or_ne w b with rfl | hwb
    · rw [hsb] at h
      rcases h with h | ⟨η, -, hη⟩
      exacts [(idx i).2 h, (Λ i₀ η).2.2 ((congrArg f hη).trans (hlab _).1)]
    · rw [hsne hwb] at h
      rcases h with h | h
      · exact (Λ (idx i) (lg w)).2.2 (h ▸ hy₀)
      · have hiA := (idx i).2
        refine hiA ?_
        rcases hTfib _ _ h with e | e <;> rw [e]
        exacts [hi₀, hi₁]
  · rcases eq_or_ne w b with rfl | hwb
    · simp only [hsb] at hij
      refine idx.injective (Subtype.ext ?_)
      have h1 := (hlab (idx i)).2
      have h2 := (hlab (idx j)).2
      exact hΛi ξ' (Subtype.ext ((hU _ (hlab (idx i)).1).2.2.2.2 (idx i).2 h1 (hij ▸ h2)
        (by rw [hfΛ, hfΛ])))
    · simp only [hsne hwb] at hij
      exact idx.injective (Subtype.ext (hΛi (lg w) (Subtype.ext hij)))
  · rcases eq_or_ne w b with rfl | hwb
    · rcases eq_or_ne y y₀ with rfl | hne'
      · exact Or.inl (Or.inl rfl)
      · obtain ⟨p, hpU, hpe⟩ := (hc c (by simp)).2.2.2 y hy hne'
        have hpE : p ∈ E := show f p ∈ g '' C ∧ f p ≠ g w from hpe ▸ hgE (ofLog ξ')
        obtain ⟨j, hj⟩ := hΛall ξ' ⟨p, hpE⟩ (Subtype.ext (by
          show gi (f p) = _
          rw [hpe]
          exact hli (ofLog ξ' : ↥(C \ {w})).2.1))
        have hjy : lab j = y := hdisj (hlab j).1 hy (hlab j).2 (by rw [hj]; exact hpU)
        have hjA : j ∉ A := fun h => hne' (hjy.symm.trans h)
        exact Or.inr ⟨idx.symm ⟨j, hjA⟩, by rw [hsb, Equiv.apply_symm_apply]; exact hjy⟩
    · have hyE : y ∈ E := show f y ∈ g '' C ∧ f y ≠ g b from hy ▸ hgE ⟨w, hw, hwb⟩
      obtain ⟨j, hj⟩ := hΛall (lg w) ⟨y, hyE⟩ (Subtype.ext (by
        show gi (f y) = _
        rw [hy, hli hw, hlg w ⟨hw, hwb⟩]))
      by_cases hjA : j ∈ A
      · refine Or.inl (Or.inr ?_)
        rw [show y = (Λ j (lg w) : X) from (congrArg Subtype.val hj).symm]
        rw [hA01] at hjA
        rcases hjA with rfl | hjA
        · exact ⟨_, mem_univ _, rfl⟩
        · rw [mem_singleton_iff.1 hjA]; exact hT01 _
      · exact Or.inr ⟨idx.symm ⟨j, hjA⟩, by
          rw [hsne hwb, Equiv.apply_symm_apply]; exact congrArg Subtype.val hj⟩
  · intro y hyC hyne N hN
    by_cases he : f y = g b
    · obtain ⟨U', hU', -, hev⟩ := hkey (fun z => if z = y then N else univ) fun z _ => by
        split_ifs with h
        exacts [h ▸ hN, univ_mem]
      obtain ⟨h1, h2, h3, -, h5⟩ := hU' y he
      rw [if_pos rfl] at h1
      refine ⟨U' y, h1, h2, h3, h5 hyne, ?_⟩
      rw [he]
      filter_upwards [hev] with z hz hz1
      rcases eq_or_ne z (g b) with rfl | hzb
      · exact ⟨y, h3, he⟩
      · exact (hz.2 hz1 hzb).2 y he hyne
    · exact hsimple ⟨y, hyC, he⟩ N hN

end IsDiscMap

end DiscBranchedCover
