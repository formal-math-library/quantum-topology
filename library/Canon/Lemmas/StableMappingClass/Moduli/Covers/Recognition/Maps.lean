/-
The maps of the core and of the models into a curve that follows a branched cover.
-/
import Canon.Lemmas.StableMappingClass.Moduli.Covers.Recognition.Models

/-!
# The maps of the core and of the models

Into a curve following a cover the core is mapped by the lift, completed over the discs at the
marks by the charts there, and the models side by side by their maps at the sites.  The two maps
meet only along the collars and together cover the curve.

## Main results

* `StableMappingClass.Moduli.CoverDiscs.Follows.exists_core_map`
* `StableMappingClass.Moduli.CoverDiscs.exists_pieces_map`
-/

open Set Filter Topology Metric Function
open scoped Manifold ContDiff

noncomputable section

namespace StableMappingClass.Moduli.CoverDiscs

variable {g n : ℕ} {C : StableNodalCurve g n} {F : CoverDiscs C} {f : C.carrier → ℂ}
  {P : Finset C.carrier} {r : ℂ} {R η : ℝ} {D : StableNodalCurve g n}
  {h : C.carrier → D.carrier} {G : D.carrier → ℂ} {q : P → D.carrier}
  {neck : Fin C.nodes → Set D.carrier} {cap : Fin n → Set D.carrier} {U : Set C.carrier}
  {Φ : C.carrier → D.carrier}

/-- A point of the core in a cut disc has coordinate of norm more than `1`. -/
theorem one_lt_norm_of_mem_core {c : Cut F.crit C.nodes} {z : ℂ}
    (hx : (F.coord (.inl c)).symm z ∈ F.core) : 1 < ‖z‖ :=
  not_le.1 fun hle => hx (mem_iUnion.2 ⟨c, z, mem_closedBall_zero_iff.2 hle, rfl⟩)

/-- The site of a cut disc is a critical point or a node. -/
theorem cutSite_ne_mark (c : Cut F.crit C.nodes) (i : Fin n) : F.cutSite c ≠ .inr (.inr i) := by
  rcases c with j | p <;> simp [cutSite]

/-- The model of a collar belongs to the site of the collar. -/
theorem cutSite_pieceSource (w : Param F.crit C.nodes n) (s : Cut F.crit C.nodes) :
    F.cutSite (pieceSource w s) = F.cutSite s := by
  rcases s with j | ⟨k, b⟩ <;> rfl

namespace Follows

variable (hF : F.Follows f P r R η D h G q neck cap U Φ)
include hF

/-- A point of the core off the small discs at the marks is outside all small discs. -/
theorem mem_outside_of_mem_core {x : C.carrier} (hx : x ∈ F.core)
    (hout : ∀ i, x ∉ F.disc (.inr i) (2 * η)) : x ∈ F.outside η := by
  rintro (c | i) ⟨z, hz, rfl⟩ <;> rw [mem_ball_zero_iff] at hz
  · linarith [one_lt_norm_of_mem_core hx, hF.small]
  · exact hout i ⟨z, mem_closedBall_zero_iff.2 (by linarith [hF.pos]), rfl⟩

/-- A lift from the core in a part over a disc of values comes from the open disc of radius `2`
of that site. -/
theorem exists_openDisc_of_lift_mem {i : Fin F.crit ⊕ Fin C.nodes ⊕ Fin n} {x : C.carrier}
    (hx : x ∈ F.core) (hout : ∀ i, x ∉ F.disc (.inr i) (2 * η))
    (hy : Φ x ∈ F.sitePart f r R η h G neck cap i) :
    ∃ s ∈ F.siteDiscs i, x ∈ F.openDisc s 2 := by
  have hr := norm_pos_iff.2 hF.scale_ne_zero
  have hU := hF.subset (hF.mem_outside_of_mem_core hx hout)
  obtain ⟨s, hs, z, hz, rfl⟩ := hF.mem_siteDiscs_of_mem_siteRegion hU (fun s => by
    rintro ⟨v, hv, he⟩
    rw [mem_ball_zero_iff] at hv
    rcases s with p | m
    · exact absurd (one_lt_norm_of_mem_core (c := .inr p) (he ▸ hx))
        (not_lt.2 (by linarith [hF.small]))
    · exact hout m ⟨v, mem_closedBall_zero_iff.2 hv.le, he⟩) hy.1
  refine ⟨s, hs, mem_image_of_mem _ (mem_ball_zero_iff.2 ?_)⟩
  have hv := hy.2
  rw [mem_preimage, hF.apply_symm (mem_ball_zero_iff.1 hz).le hU, mem_ball_iff_norm] at hv
  rcases i with j | k | m
  · obtain rfl := hs
    change ‖f (F.center (.inl (.inl j))) + r ^ 2 * z ^ 2 - f (F.center (.inl (.inl j)))‖ <
      4 * ‖r‖ ^ 2 at hv
    rw [add_sub_cancel_left, norm_mul, norm_pow, norm_pow, mul_comm 4,
      mul_lt_mul_iff_of_pos_left (pow_pos hr 2)] at hv
    nlinarith [norm_nonneg z]
  · obtain ⟨t, ⟨b, rfl⟩, rfl⟩ := hs
    rw [normalForm_site] at hv
    change ‖f (F.siteCentre (.inl (k, b))) + r * z - _‖ < 2 * ‖r‖ at hv
    rw [hF.node_centre_eq, add_sub_cancel_left, norm_mul] at hv
    nlinarith
  · obtain rfl := hs
    change ‖f (F.center (.inr m)) + r * z - f (F.center (.inr m))‖ < 2 * ‖r‖ at hv
    rw [add_sub_cancel_left, norm_mul] at hv
    nlinarith

/-- **The map of the core**: the lift, completed over the discs at the marks.  It meets the parts
at critical points and nodes only in the collars and reaches everything else. -/
theorem exists_core_map (hN : F.Normalises f P r) :
    ∃ (Φ' : C.carrier → D.carrier) (ξ : Fin n → ℂ),
      MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) Φ' F.core ∧ InjOn Φ' F.core ∧
      (∀ x ∈ F.core, G (Φ' x) = f x) ∧
      (∀ x ∈ F.core, (∀ i, x ∉ F.disc (.inr i) (2 * η)) → Φ' x = Φ x) ∧
      (∀ i, ‖ξ i‖ ≤ 3 * η ∧ Φ' ((F.coord (.inr i)).symm (ξ i)) = D.mark i) ∧
      (∀ x ∈ F.core, ∀ c, Φ' x ∈ F.sitePart f r R η h G neck cap (F.cutSite c) →
        ∃ s, x ∈ F.collar s) ∧
      ∀ y, (∀ c, y ∉ F.sitePart f r R η h G neck cap (F.cutSite c)) → y ∈ Φ' '' F.core := by
  classical
  have hr := norm_pos_iff.2 hF.scale_ne_zero
  choose e ξ he hsrc htgt heq hξ hmark hGmark using hF.exists_mark_chart
  set Φ' : C.carrier → D.carrier := fun x =>
    if hx : ∃ i, x ∈ F.openDisc (.inr i) 2 then (e hx.choose).symm (f x) else Φ x
  -- over the disc of a mark it is the inverse of the chart
  have hin : ∀ i x, x ∈ F.openDisc (.inr i) 2 → Φ' x = (e i).symm (f x) ∧ f x ∈ (e i).target := by
    rintro i _ ⟨z, hz, rfl⟩
    have hex : ∃ i', (F.coord (.inr i)).symm z ∈ F.openDisc (.inr i') 2 :=
      ⟨i, mem_image_of_mem _ hz⟩
    obtain ⟨z', hz', he'⟩ := hex.choose_spec
    rw [mem_ball_zero_iff] at hz hz'
    have hi : hex.choose = i := Sum.inr_injective (F.eq_of_symm_eq hz'.le hz.le he').1
    refine ⟨?_, ?_⟩
    · simp only [Φ', dif_pos hex]
      rw [hi]
    · rw [htgt, mem_ball_iff_norm, hN.mark_eq i z hz.le]
      change ‖f (F.center (.inr i)) + r * z - f (F.center (.inr i))‖ < _
      rw [add_sub_cancel_left, norm_mul]
      nlinarith
  have hout' : ∀ x, (¬∃ i, x ∈ F.openDisc (.inr i) 2) → ∀ i, x ∉ F.disc (.inr i) (2 * η) :=
    fun x hx i hxi => hx ⟨i, image_mono (closedBall_subset_ball (by linarith [hF.small])) hxi⟩
  -- off the small discs at the marks it is the lift
  have hΦ : ∀ x ∈ F.core, (∀ i, x ∉ F.disc (.inr i) (2 * η)) → Φ' x = Φ x := fun x hx hout => by
    by_cases hex : ∃ i, x ∈ F.openDisc (.inr i) 2
    · obtain ⟨i, hi⟩ := hex
      have hU := hF.subset (hF.mem_outside_of_mem_core hx hout)
      rw [(hin i x hi).1, ← hF.apply_eq x hU, ← heq i]
      obtain ⟨z, hz, rfl⟩ := hi
      refine (e i).left_inv (hsrc i ▸ hF.lift_mem_sitePart (i := .inr (.inr i)) (s := .inr i) rfl
        (not_le.1 fun hle => hout i ⟨z, mem_closedBall_zero_iff.2 hle, rfl⟩)
        (mem_ball_zero_iff.1 hz))
    · simp only [Φ', dif_neg hex]
  -- only the disc of a mark reaches the part of that mark
  have hmarkpart : ∀ i, ∀ x ∈ F.core, Φ' x ∈ F.sitePart f r R η h G neck cap (.inr (.inr i)) →
      x ∈ F.openDisc (.inr i) 2 := fun i x hx hy => by
    by_cases hex : ∃ i', x ∈ F.openDisc (.inr i') 2
    · obtain ⟨i', hi'⟩ := hex
      obtain ⟨hv, ht⟩ := hin i' x hi'
      have hy' : Φ' x ∈ F.sitePart f r R η h G neck cap (.inr (.inr i')) :=
        hv ▸ hsrc i' ▸ (e i').map_target ht
      by_cases hii : i' = i
      · exact hii ▸ hi'
      · exact absurd hy.1 (Set.disjoint_left.1 (hF.disjoint_siteRegion fun h' =>
          hii (Sum.inr_injective (Sum.inr_injective h'))) hy'.1)
    · rw [hΦ x hx (hout' x hex)] at hy
      obtain ⟨s, hs, hxs⟩ := hF.exists_openDisc_of_lift_mem hx (hout' x hex) hy
      obtain rfl := hs
      exact hxs
  have hfix : ∀ x ∈ F.core, G (Φ' x) = f x := fun x hx => by
    by_cases hex : ∃ i, x ∈ F.openDisc (.inr i) 2
    · obtain ⟨i, hi⟩ := hex
      obtain ⟨hv, ht⟩ := hin i x hi
      rw [hv, ← heq i, (e i).right_inv ht]
    · rw [hΦ x hx (hout' x hex), hF.apply_eq x
        (hF.subset (hF.mem_outside_of_mem_core hx (hout' x hex)))]
  refine ⟨Φ', ξ, fun x hx => ?_, fun x hx x' hx' hxx => ?_, hfix, hΦ, fun i => ⟨hξ i, ?_⟩,
    fun x hx c hy => ?_, fun y hy => ?_⟩
  · -- holomorphic
    by_cases hex : ∃ i, x ∈ F.openDisc (.inr i) 2
    · obtain ⟨i, hi⟩ := hex
      have hxP : x ∉ P := fun hP =>
        hN.pole_notMem x hP (.inr i) (image_mono ball_subset_closedBall hi)
      refine (MDifferentiableAt.congr_of_eventuallyEq
        ((((contMDiffOn_symm_of_mem_maximalAtlas (he i)).mdifferentiableOn (n := ω) (by simp)
          ).mdifferentiableAt ((e i).open_target.mem_nhds (hin i x hi).2)).comp x
            (hN.mdifferentiableAt x hxP)) ?_).mdifferentiableWithinAt
      filter_upwards [(hF.forms.isOpen_openDisc (.inr i) hF.forms.two_lt.le).mem_nhds hi]
        with v hv using (hin i v hv).1
    · set V : Set C.carrier := (⋃ i, F.disc (.inr i) (2 * η))ᶜ
      have hV : IsOpen V := (isClosed_iUnion_of_finite fun i => (hF.forms.isCompact_disc (.inr i)
        (by linarith [hF.small, hF.forms.two_lt])).isClosed).isOpen_compl
      have hxV : x ∈ V := fun hh => by
        obtain ⟨i, hi⟩ := mem_iUnion.1 hh
        exact hout' x hex i hi
      refine (MDifferentiableAt.congr_of_eventuallyEq (hF.mdifferentiableOn.mdifferentiableAt
        (hF.isOpen.mem_nhds (hF.subset (hF.mem_outside_of_mem_core hx (hout' x hex))))) ?_
        ).mdifferentiableWithinAt
      filter_upwards [hV.mem_nhds hxV, F.core.isOpen.mem_nhds hx] with v hv hvc
      exact hΦ v hvc fun i hi => hv (mem_iUnion.2 ⟨i, hi⟩)
  · -- injective
    have hval : f x = f x' := by rw [← hfix x hx, ← hfix x' hx', hxx]
    by_cases hex : ∃ i, x ∈ F.openDisc (.inr i) 2
    · obtain ⟨i, hi⟩ := hex
      obtain ⟨hv, ht⟩ := hin i x hi
      obtain ⟨z, hz, rfl⟩ := hi
      obtain ⟨z', hz', rfl⟩ := hmarkpart i x' hx' (hxx ▸ hv ▸ hsrc i ▸ (e i).map_target ht)
      rw [mem_ball_zero_iff] at hz hz'
      rw [hN.mark_eq i z hz.le, hN.mark_eq i z' hz'.le, add_right_inj] at hval
      rw [mul_left_cancel₀ hF.scale_ne_zero hval]
    · by_cases hex' : ∃ i, x' ∈ F.openDisc (.inr i) 2
      · obtain ⟨i, hi⟩ := hex'
        obtain ⟨hv, ht⟩ := hin i x' hi
        exact absurd ⟨i, hmarkpart i x hx (hxx.symm ▸ hv ▸ hsrc i ▸ (e i).map_target ht)⟩ hex
      · rw [hΦ x hx (hout' x hex), hΦ x' hx' (hout' x' hex')] at hxx
        exact hF.injOn (hF.subset (hF.mem_outside_of_mem_core hx (hout' x hex)))
          (hF.subset (hF.mem_outside_of_mem_core hx' (hout' x' hex'))) hxx
  · -- the marks
    have hlt : ‖ξ i‖ < 2 := (hξ i).trans_lt (by linarith [hF.small])
    rw [(hin i _ ⟨ξ i, mem_ball_zero_iff.2 hlt, rfl⟩).1, hN.mark_eq i _ hlt.le]
    change (e i).symm (F.siteValue f (.inr (.inr i)) + r * ξ i) = _
    rw [← hGmark i, ← heq i, (e i).left_inv (hmark i)]
  · -- only the collars reach the parts at critical points and nodes
    by_cases hex : ∃ i, x ∈ F.openDisc (.inr i) 2
    · obtain ⟨i, hi⟩ := hex
      obtain ⟨hv, ht⟩ := hin i x hi
      exact absurd hy.1 (Set.disjoint_left.1 (hF.disjoint_siteRegion (cutSite_ne_mark c i).symm)
        (hv ▸ hsrc i ▸ (e i).map_target ht : Φ' x ∈ F.sitePart f r R η h G neck cap _).1)
    · rw [hΦ x hx (hout' x hex)] at hy
      obtain ⟨s, hs, z, hz, rfl⟩ := hF.exists_openDisc_of_lift_mem hx (hout' x hex) hy
      obtain ⟨c', rfl⟩ : ∃ c', s = .inl c' := by
        rcases c with j | ⟨k, b⟩
        · exact ⟨.inl j, hs⟩
        · obtain ⟨t, ⟨b', rfl⟩, rfl⟩ := hs
          exact ⟨.inr (k, b'), rfl⟩
      exact ⟨c', F.symm_mem_collar (one_lt_norm_of_mem_core hx) (mem_ball_zero_iff.1 hz)⟩
  · -- everything else is reached
    rcases hF.mem_sitePart_or_lift y with ⟨i, hi⟩ | ⟨x, hxU, hxd, rfl⟩
    · rcases i with j | k | m
      · exact absurd hi (hy (.inl j))
      · exact absurd hi (hy (.inr (k, false)))
      · have hys : y ∈ (e m).source := hsrc m ▸ hi
        have hv := hi.2
        rw [mem_preimage, mem_ball_iff_norm] at hv
        change ‖G y - f (F.center (.inr m))‖ < 2 * ‖r‖ at hv
        set z := (G y - f (F.center (.inr m))) / r
        have hz : ‖z‖ < 2 := by rwa [norm_div, div_lt_iff₀ hr]
        refine ⟨(F.coord (.inr m)).symm z, (F.symm_mem_core_iff hz.le).2 (by simp), ?_⟩
        rw [(hin m _ ⟨z, mem_ball_zero_iff.2 hz, rfl⟩).1, hN.mark_eq m z hz.le]
        rw [mul_div_cancel₀ _ hF.scale_ne_zero, add_sub_cancel, ← heq m, (e m).left_inv hys]
    · refine ⟨x, fun hx => ?_, ?_⟩
      · obtain ⟨c, z, hz, rfl⟩ := mem_iUnion.1 hx
        exact hxd (.inl c) ⟨z, closedBall_subset_closedBall (by norm_num) hz, rfl⟩
      · refine hΦ x (fun hx => ?_) fun i hi => hxd (.inr i)
          (image_mono (closedBall_subset_closedBall (by linarith [hF.small])) hi)
        obtain ⟨c, z, hz, rfl⟩ := mem_iUnion.1 hx
        exact hxd (.inl c) ⟨z, closedBall_subset_closedBall (by norm_num) hz, rfl⟩

end Follows

/-- **The map of the models**, side by side, put together from the models of the sites. -/
theorem exists_pieces_map (hF : F.Follows f P r R η D h G q neck cap U Φ)
    {w : Param F.crit C.nodes n} (hw : ‖w‖ < 1 / 8)
    (ψ : Fin F.crit ⊕ Fin C.nodes ⊕ Fin n → Cut F.crit C.nodes → ℂ → D.carrier)
    (hψ : ∀ c, F.IsSiteModel f r R η h G neck cap Φ (F.cutSite c) w (ψ (F.cutSite c))) :
    ∃ Ψ : ℂ → D.carrier, MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) Ψ (F.pieces w) ∧ InjOn Ψ (F.pieces w) ∧
      (∀ x s, x ∈ F.collar s →
        Ψ (F.shift (pieceSource w s) + toPiece w s (F.coord (.inl s) x)) = Φ x) ∧
      (∀ y ∈ F.pieces w, G (Ψ y) = F.piecesFun f r w y) ∧
      (∀ y ∈ F.pieces w, ∃ c, Ψ y ∈ F.sitePart f r R η h G neck cap (F.cutSite c)) ∧
      (∀ c, F.sitePart f r R η h G neck cap (F.cutSite c) ⊆ Ψ '' F.pieces w) ∧
      ∀ c, ∀ u ∈ pieceDom w c, Ψ (F.shift c + u) = ψ (F.cutSite c) c u := by
  classical
  set Ψ : ℂ → D.carrier := fun y => if hy : ∃ c, y - F.shift c ∈ pieceDom w c then
    ψ (F.cutSite hy.choose) hy.choose (y - F.shift hy.choose) else Φ F.nonempty_core.some
  have hΨ : ∀ c, ∀ u ∈ pieceDom w c, Ψ (F.shift c + u) = ψ (F.cutSite c) c u := fun c u hu => by
    have hc : F.shift c + u - F.shift c ∈ pieceDom w c := by rwa [add_sub_cancel_left]
    have hex : ∃ c', F.shift c + u - F.shift c' ∈ pieceDom w c' := ⟨c, hc⟩
    simp only [Ψ, dif_pos hex]
    rw [piece_unique hw hex.choose_spec hc, add_sub_cancel_left]
  have hmem : ∀ y ∈ F.pieces w, ∃ c, ∃ u ∈ pieceDom w c, y = F.shift c + u := fun y hy => by
    obtain ⟨c, hc⟩ := mem_iUnion.1 hy
    exact ⟨c, _, hc, (add_sub_cancel _ _).symm⟩
  refine ⟨Ψ, fun y hy => ?_, fun y hy y' hy' he => ?_, fun x s hs => ?_, fun y hy => ?_,
    fun y hy => ?_, fun c y hy => ?_, hΨ⟩
  · obtain ⟨c, u, hu, rfl⟩ := hmem y hy
    refine (MDifferentiableAt.congr_of_eventuallyEq
      (f := fun y => ψ (F.cutSite c) c (y - F.shift c)) ?_ ?_).mdifferentiableWithinAt
    · refine ((((hψ c).mdifferentiableOn c rfl).mdifferentiableAt
        ((isOpen_pieceDom w c).mem_nhds hu))).comp_of_eq _ ?_ (add_sub_cancel_left _ _)
      exact (differentiableAt_id.sub_const _).mdifferentiableAt
    · filter_upwards [((isOpen_pieceDom w c).preimage (by fun_prop : Continuous fun y : ℂ =>
        y - F.shift c)).mem_nhds (by simpa using hu : F.shift c + u ∈ _)] with v hv
      have := hΨ c _ hv
      rwa [add_sub_cancel] at this
  · obtain ⟨c, u, hu, rfl⟩ := hmem y hy
    obtain ⟨c', u', hu', rfl⟩ := hmem y' hy'
    rw [hΨ c u hu, hΨ c' u' hu'] at he
    have h1 := (hψ c).mapsTo c rfl hu
    have h2 := (hψ c').mapsTo c' rfl hu'
    have hsite : F.cutSite c' = F.cutSite c := by
      by_contra hne
      exact Set.disjoint_left.1 (hF.disjoint_siteRegion hne) h2.1 (he ▸ h1.1)
    rw [hsite] at he
    obtain rfl : c = c' := by
      by_contra hne
      exact Set.disjoint_left.1 ((hψ c).disjoint c c' rfl hsite hne) (mem_image_of_mem _ hu)
        (he ▸ mem_image_of_mem _ hu')
    rw [(hψ c).injOn c rfl hu hu' he]
  · obtain ⟨-, h1, h2, h4⟩ := F.mem_collar hs
    rw [hΨ _ _ (toPiece_mem hw s h1 h2), cutSite_pieceSource]
    exact ((hψ s).glue s rfl _ h1 h2).trans (congrArg Φ h4)
  · obtain ⟨c, u, hu, rfl⟩ := hmem y hy
    rw [hΨ c u hu, (hψ c).apply_eq c rfl u hu,
      piecesFun_eq hw (p := c) (by rwa [add_sub_cancel_left]), add_sub_cancel_left]
  · obtain ⟨c, u, hu, rfl⟩ := hmem y hy
    exact ⟨c, hΨ c u hu ▸ (hψ c).mapsTo c rfl hu⟩
  · obtain ⟨c', hc', u, hu, rfl⟩ := (hψ c).cover y hy
    exact ⟨_, shift_add_mem hu, by rw [hΨ c' u hu, hc']⟩

end StableMappingClass.Moduli.CoverDiscs
