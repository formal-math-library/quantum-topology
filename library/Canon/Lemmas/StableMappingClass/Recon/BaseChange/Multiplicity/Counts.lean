/-
The integral counts a point of a compatible chart with the order of its group.
-/
import Canon.Lemmas.StableMappingClass.Moduli.Orbifold.LiftedBall
import Canon.Lemmas.StableMappingClass.Recon.BaseChange.Multiplicity.Point

/-!
# Counting the centre of a compatible chart

A chart compatible with an atlas may be moved to a point where its map is locally injective,
keeping the elements acting trivially as its group.  Doing this along a sequence tending to the
centre changes the atlas only on a countable set, hence not the integral, and gives sheets over
the points of the sequence: so the integral counts a ball in the chart at the centre with the
order of the group.

## Main results

* `StableMappingClass.Recon.countsPoint_integral_chart`.
-/

open AlgebraicTopology Set Metric Topology Filter
open ModuliIntersectionData (CountsPoint)
open StableMappingClass.Moduli

universe u

noncomputable section

namespace StableMappingClass.Recon

variable {d : ℕ} {X : Type u} [TopologicalSpace X]

/-- The chart moved to the point `v`, on a ball where its map is injective. -/
private def movedChart (c : OrbifoldChart d X) (v : Fin d → ℂ) {r : ℝ} (hr : 0 < r)
    (hs : ball v r ⊆ c.source) (hinj : InjOn c.toFun (ball v r)) : OrbifoldChart d X where
  G := c.act.ker
  act := 1
  source := ball 0 r
  isOpen_source := isOpen_ball
  convex_source := convex_ball 0 r
  zero_mem := mem_ball_self hr
  act_mem _ _ h := h
  toFun w := c.toFun (v + w)
  continuousOn := c.continuousOn.comp (continuousOn_const.add continuousOn_id) fun w hw =>
    hs (by simpa [mem_ball, dist_eq_norm] using hw)
  isOpen_image U hU hUo := by
    rw [show (fun w => c.toFun (v + w)) = c.toFun ∘ (v + ·) from rfl, image_comp]
    refine c.isOpen_image _ (image_subset_iff.2 fun w hw => hs ?_) ((Homeomorph.addLeft v).isOpenMap
      U hUo)
    simpa [mem_ball, dist_eq_norm] using hU hw
  eq_iff a ha b hb := by
    refine ⟨fun h => ⟨1, ?_⟩, ?_⟩
    · show a = b
      exact add_left_cancel (hinj (by simpa [mem_ball, dist_eq_norm] using ha)
        (by simpa [mem_ball, dist_eq_norm] using hb) h)
    · rintro ⟨γ, rfl⟩
      rfl

variable {c : OrbifoldChart d X} {v : Fin d → ℂ} {r : ℝ} {hr : 0 < r}
  {hs : ball v r ⊆ c.source} {hinj : InjOn c.toFun (ball v r)}

private theorem add_mem_ball {w : Fin d → ℂ} (hw : w ∈ ball (0 : Fin d → ℂ) r) :
    v + w ∈ ball v r := by
  simpa [mem_ball, dist_eq_norm] using hw

/-- The moved chart has the weights of the chart. -/
private theorem stabilizerCard_movedChart {w : Fin d → ℂ} (hw : w ∈ ball (0 : Fin d → ℂ) r) :
    (movedChart c v hr hs hinj).stabilizerCard w = c.stabilizerCard (v + w) := by
  refine (Nat.card_congr (Equiv.subtypeUnivEquiv (α := c.act.ker) fun _ => rfl)).trans
    (Nat.card_congr (Equiv.subtypeEquivRight fun γ => ⟨fun hγ => ?_, fun hγ => ?_⟩))
  · rw [MonoidHom.mem_ker.1 hγ]
    rfl
  · exact MonoidHom.mem_ker.2 (ContinuousLinearEquiv.ext (funext fun z =>
      c.act_eq_self_of_injOn hs isOpen_ball hinj (add_mem_ball hw) hγ z))

/-- Into a chart through the chart. -/
private theorem isCompatible_movedChart_left {b : OrbifoldChart d X} (h : c.IsCompatible b) :
    (movedChart c v hr hs hinj).IsCompatible b := fun U hU hUo hne hmap => by
  obtain ⟨W, hW, hWo, ⟨p, hp⟩, φ, hφ, hφi, hφm, hφe⟩ := h ((v + ·) '' U)
    (image_subset_iff.2 fun w hw => hs (add_mem_ball (hU hw)))
    ((Homeomorph.addLeft v).isOpenMap U hUo) (hne.image _)
    (by rintro _ ⟨w, hw, rfl⟩; exact hmap hw)
  refine ⟨(v + ·) ⁻¹' W, fun w hw => ?_, hWo.preimage (continuous_const_add v), ?_,
    fun w => φ (v + w), hφ.comp (differentiableOn_id.const_add v) fun w hw => hw,
    fun w hw w' hw' he => add_left_cancel (hφi hw hw' he), fun w hw => hφm hw,
    fun w hw => hφe hw⟩
  · obtain ⟨u, hu, huw⟩ := hW hw
    rwa [← add_left_cancel huw]
  · obtain ⟨u, -, rfl⟩ := hW hp
    exact ⟨u, hp⟩

/-- From a chart through the chart. -/
private theorem isCompatible_movedChart_right {b : OrbifoldChart d X} (h : b.IsCompatible c) :
    b.IsCompatible (movedChart c v hr hs hinj) := fun U hU hUo hne hmap => by
  classical
  obtain ⟨W, hW, hWo, ⟨p, hp⟩, φ, hφ, hφi, hφm, hφe⟩ := h U hU hUo hne fun u hu => by
    obtain ⟨w, hw, hwu⟩ := hmap hu
    exact ⟨v + w, hs (add_mem_ball hw), hwu⟩
  -- one translate of the ball contains the image of `p`
  obtain ⟨w, hw, hwp⟩ := hmap (hW hp)
  obtain ⟨γ, hγ⟩ := (c.eq_iff (φ p) (hφm hp) (v + w) (hs (add_mem_ball hw))).1
    ((hφe hp).trans hwp.symm)
  refine ⟨W ∩ (fun u => c.act γ (φ u)) ⁻¹' ball v r, inter_subset_left.trans hW,
    ((c.act γ).continuous.comp_continuousOn hφ.continuousOn).isOpen_inter_preimage hWo isOpen_ball,
    ⟨p, hp, show c.act γ (φ p) ∈ ball v r by rw [hγ]; exact add_mem_ball hw⟩,
    fun u => c.act γ (φ u) - v,
    ((c.act γ).differentiable.comp_differentiableOn (hφ.mono inter_subset_left)).sub_const v,
    fun u hu u' hu' he => hφi hu.1 hu'.1 ((c.act γ).injective (sub_left_inj.1 he)),
    fun u hu => ?_, fun u hu => ?_⟩
  · simpa [movedChart, mem_ball, dist_eq_norm] using hu.2
  · change c.toFun (v + (c.act γ (φ u) - v)) = b.toFun u
    rw [add_sub_cancel, ← hφe hu.1]
    exact ((c.eq_iff _ (hφm hu.1) _ (c.act_mem γ _ (hφm hu.1))).2 ⟨γ, rfl⟩).symm

/-- A chart is compatible with itself. -/
private theorem isCompatible_self (c : OrbifoldChart d X) : c.IsCompatible c :=
  fun U hU hUo hne _ => ⟨U, Subset.rfl, hUo, hne, id, differentiableOn_id, injOn_id _,
    fun _ hu => hU hu, fun _ _ => rfl⟩

variable {weight : X → ℕ} {chart : X → OrbifoldChart d X}

/-- The atlas with the charts at the values `c (v k)` moved from `c`. -/
private theorem exists_movedAtlas [T2Space X] [CompactSpace X]
    (h : IsOrbifoldAtlas weight chart) (hd : d ≠ 0) (hc : c.IsChartOf weight chart)
    {v : ℕ → Fin d → ℂ} {r : ℕ → ℝ} (hr : ∀ k, 0 < r k) (hs : ∀ k, ball (v k) (r k) ⊆ c.source)
    (hinj : ∀ k, InjOn c.toFun (ball (v k) (r k)))
    (hlim : Tendsto (fun k => c.toFun (v k)) atTop (𝓝 (c.toFun 0))) :
    ∃ (chart' : X → OrbifoldChart d X) (h' : IsOrbifoldAtlas weight chart'),
      h'.integral = h.integral ∧ ∀ k, ∃ (l : ℕ), c.toFun (v l) = c.toFun (v k) ∧
        chart' (c.toFun (v k)) = movedChart c (v l) (hr l) (hs l) (hinj l) := by
  classical
  let chart' : X → OrbifoldChart d X := fun x => if hx : ∃ k, c.toFun (v k) = x then
    movedChart c (v hx.choose) (hr _) (hs _) (hinj _) else chart x
  have hcases : ∀ x, (∃ k, c.toFun (v k) = x ∧
      chart' x = movedChart c (v k) (hr k) (hs k) (hinj k)) ∨
        ((∀ k, c.toFun (v k) ≠ x) ∧ chart' x = chart x) := fun x => by
    by_cases hx : ∃ k, c.toFun (v k) = x
    · exact Or.inl ⟨hx.choose, hx.choose_spec, dif_pos hx⟩
    · exact Or.inr ⟨fun k hk => hx ⟨k, hk⟩, dif_neg hx⟩
  have h' : IsOrbifoldAtlas weight chart' := by
    refine ⟨fun x => ?_, fun x w hw => ?_, fun x y => ?_⟩
    · obtain ⟨k, hk, he⟩ | ⟨-, he⟩ := hcases x <;> rw [he]
      · show c.toFun (v k + 0) = x
        rw [add_zero, hk]
      · exact h.apply_zero x
    · obtain ⟨k, -, he⟩ | ⟨-, he⟩ := hcases x <;> rw [he] at hw ⊢
      · rw [stabilizerCard_movedChart hw]
        exact hc.weight_eq _ (hs k (add_mem_ball hw))
      · exact h.weight_eq x w hw
    · obtain ⟨k, -, he⟩ | ⟨-, he⟩ := hcases x <;>
        obtain ⟨l, -, he'⟩ | ⟨-, he'⟩ := hcases y <;> rw [he, he']
      · exact isCompatible_movedChart_left (isCompatible_movedChart_right (isCompatible_self c))
      · exact isCompatible_movedChart_left (hc.compatible y)
      · exact isCompatible_movedChart_right (hc.compatible' x)
      · exact h.compatible x y
  refine ⟨chart', h', ?_, fun k => ?_⟩
  · refine h.eq_integral hd (fun j a hj => h'.integral_of_ne hj a) fun O hO hne => ?_
    -- avoid the closure of the sequence, which is countable
    set D : Set X := insert (c.toFun 0) (range fun k => c.toFun (v k))
    have hD : IsClosed D := hlim.isCompact_insert_range.isClosed
    have hne' : (O \ D).Nonempty := by
      by_contra hempty
      rw [not_nonempty_iff_eq_empty, sdiff_eq_empty] at hempty
      obtain ⟨y, hy⟩ := hne
      set b := chart y
      have hB : IsOpen (b.source ∩ b.toFun ⁻¹' O) :=
        b.continuousOn.isOpen_inter_preimage b.isOpen_source hO
      have hcount : (b.source ∩ b.toFun ⁻¹' O).Countable := by
        have hfib : ∀ x : X, (b.source ∩ b.toFun ⁻¹' {x}).Countable := fun x => by
          by_cases hx : ∃ w₀ ∈ b.source, b.toFun w₀ = x
          · obtain ⟨w₀, hw₀, rfl⟩ := hx
            refine (finite_range fun γ => b.act γ w₀).countable.mono fun w hw => ?_
            exact (b.eq_iff w₀ hw₀ w hw.1).1 (Eq.symm hw.2)
          · exact countable_empty.mono fun w hw => hx ⟨w, hw.1, hw.2⟩
        have hDc : D.Countable := (countable_range fun k => c.toFun (v k)).insert _
        refine Set.Countable.mono ?_ (hDc.biUnion fun x _ => hfib x)
        intro w hw
        exact mem_iUnion₂.2 ⟨b.toFun w, hempty hw.2, hw.1, rfl⟩
      have : Nonempty (Fin d) := Fin.pos_iff_nonempty.1 (Nat.pos_of_ne_zero hd)
      obtain ⟨w, hw, hw'⟩ := (hcount.dense_compl ℂ).inter_open_nonempty _ hB
        ⟨0, b.zero_mem, show b.toFun 0 ∈ O by rwa [h.apply_zero]⟩
      exact hw' hw
    obtain ⟨φ, hφ, hmem, f, hf, hfs, heq⟩ := h.exists_liftedBall (hO.sdiff hD) hne'
    have hsame : chart' (φ ⟨0, mem_ball_self one_pos⟩) = chart (φ ⟨0, mem_ball_self one_pos⟩) := by
      obtain ⟨k, hk, -⟩ | ⟨-, he⟩ := hcases (φ ⟨0, mem_ball_self one_pos⟩)
      · have hkD : φ ⟨0, mem_ball_self one_pos⟩ ∈ D := mem_insert_of_mem _ ⟨k, hk⟩
        exact absurd hkD hmem.2
      · exact he
    refine ⟨φ, _, hφ, hmem.1, ?_, h'.countsPoint_integral hφ isOpen_ball (mem_ball_self one_pos)
      Subset.rfl hf (by rw [hsame]; exact hfs) (by rw [hsame]; exact heq),
      h.countsPoint_integral hφ isOpen_ball (mem_ball_self one_pos) Subset.rfl hf hfs heq⟩
    rw [← h.natCard_group]
    exact Nat.card_pos.ne'
  · obtain ⟨l, hl, he⟩ | ⟨he, -⟩ := hcases (c.toFun (v k))
    · exact ⟨l, hl, he⟩
    · exact absurd rfl (he k)

/-- **The centre of a compatible chart counts with the order of its group.** -/
theorem countsPoint_integral_chart [T2Space X] [CompactSpace X]
    (h : IsOrbifoldAtlas weight chart) (hd : d ≠ 0) (hc : c.IsChartOf weight chart)
    {Φ : (Fin d → ℂ) → (Fin d → ℂ)} (hΦ : DifferentiableOn ℂ Φ (ball 0 1))
    (hΦi : InjOn Φ (ball 0 1)) (hΦs : MapsTo Φ (ball 0 1) c.source) (hΦ0 : Φ 0 = 0) :
    CountsPoint (fun b : ball (0 : Fin d → ℂ) 1 => c.toFun (Φ b)) (Nat.card c.G) h.integral := by
  classical
  have := Fintype.ofFinite c.G
  -- an invariant neighbourhood of the centre in the image of a small ball
  have hT : IsOpen (Φ '' ball 0 (1 / 4)) :=
    Brouwer.isOpen_image_of_injOn_of_finrank_eq rfl isOpen_ball
      (hΦ.continuousOn.mono (ball_subset_ball (by norm_num)))
      (hΦi.mono (ball_subset_ball (by norm_num)))
  set U₀ : Set (Fin d → ℂ) := c.source ∩ ⋂ γ, c.act γ ⁻¹' (Φ '' ball 0 (1 / 4))
  have hU₀ : IsOpen U₀ := c.isOpen_source.inter
    (isOpen_iInter_of_finite fun γ => hT.preimage (c.act γ).continuous)
  have h0U₀ : (0 : Fin d → ℂ) ∈ U₀ := ⟨c.zero_mem, mem_iInter.2 fun γ => by
    rw [mem_preimage, map_zero]
    exact ⟨0, mem_ball_self (by norm_num), hΦ0⟩⟩
  -- points tending to the centre near which the chart map is injective
  have hex : ∀ k : ℕ, ∃ (v : Fin d → ℂ) (r : ℝ), 0 < r ∧
      ball v r ⊆ U₀ ∩ ball 0 (1 / (k + 1)) ∧ InjOn c.toFun (ball v r) := fun k => by
    obtain ⟨W, hW, hWo, ⟨v, hv⟩, hi⟩ := c.exists_injOn (U := U₀ ∩ ball 0 (1 / (k + 1)))
      (inter_subset_left.trans inter_subset_left) (hU₀.inter isOpen_ball)
      ⟨0, h0U₀, mem_ball_self (by positivity)⟩
    obtain ⟨r, hr, hrW⟩ := Metric.isOpen_iff.1 hWo v hv
    exact ⟨v, r, hr, hrW.trans hW, hi.mono hrW⟩
  choose v r hr hsub hi using hex
  have hv0 : Tendsto v atTop (𝓝 0) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun k => norm_nonneg _) (fun k => ?_)
      tendsto_one_div_add_atTop_nhds_zero_nat
    have := (hsub k (mem_ball_self (hr k))).2
    rw [mem_ball_zero_iff] at this
    simpa using this.le
  have hlim : Tendsto (fun k => c.toFun (v k)) atTop (𝓝 (c.toFun 0)) :=
    ((c.continuousOn.continuousAt (c.isOpen_source.mem_nhds c.zero_mem)).tendsto).comp hv0
  obtain ⟨chart', h', hint, hchart⟩ := exists_movedAtlas h hd hc hr
    (fun k => (hsub k).trans (inter_subset_left.trans inter_subset_left)) hi hlim
  rw [← hint]
  have hφc : Continuous fun b : ball (0 : Fin d → ℂ) 1 => c.toFun (Φ b) :=
    (c.continuousOn.comp hΦ.continuousOn hΦs).domRestrict
  refine h'.countsPoint_integral_of_branched hφc (fun b hb => ?_) fun O hO hO0 => ?_
  · obtain ⟨γ, hγ⟩ := (c.eq_iff _ (hΦs (mem_ball_self one_pos)) _ (hΦs b.2)).1 hb.symm
    rw [hΦ0, map_zero] at hγ
    exact hΦi b.2 (mem_ball_self one_pos) (hγ.symm.trans hΦ0.symm)
  have hev : ∀ᶠ k in atTop, c.toFun (v k) ∈ O :=
    hlim.eventually (hO.mem_nhds (by simpa [hΦ0] using hO0))
  obtain ⟨k, hk⟩ := hev.exists
  obtain ⟨l, hl, hx⟩ := hchart k
  have hvl : v l ∈ c.source := (hsub l (mem_ball_self (hr l))).1.1
  have hker : ∀ γ, c.act γ (v l) = v l → γ ∈ c.act.ker := fun γ hγ =>
    MonoidHom.mem_ker.2 (ContinuousLinearEquiv.ext (funext fun z => c.act_eq_self_of_injOn
      ((hsub l).trans (inter_subset_left.trans inter_subset_left)) isOpen_ball (hi l)
      (mem_ball_self (hr l)) hγ z))
  -- the preimages in the ball
  have hpre : ∀ γ : c.G, ∃ b : ball (0 : Fin d → ℂ) 1,
      ‖(b : Fin d → ℂ)‖ ≤ 1 / 2 ∧ Φ b = c.act γ (v l) := fun γ => by
    obtain ⟨b, hb, hbγ⟩ := mem_iInter.1 (hsub l (mem_ball_self (hr l))).1.2 γ
    exact ⟨⟨b, ball_subset_ball (by norm_num) hb⟩,
      (mem_ball_zero_iff.1 hb).le.trans (by norm_num), hbγ⟩
  choose β hβn hβ using hpre
  set F : Finset (ball (0 : Fin d → ℂ) 1) := Finset.univ.image β
  have hF : ∀ b, b ∈ F ↔ c.toFun (Φ b) = c.toFun (v k) ∧ ‖(b : Fin d → ℂ)‖ ≤ 1 / 2 := by
    intro b
    refine ⟨fun hb => ?_, fun hb => ?_⟩
    · obtain ⟨γ, -, rfl⟩ := Finset.mem_image.1 hb
      refine ⟨?_, hβn γ⟩
      rw [hβ, ← hl]
      exact ((c.eq_iff _ hvl _ (c.act_mem γ _ hvl)).2 ⟨γ, rfl⟩).symm
    · obtain ⟨γ, hγ⟩ := (c.eq_iff _ hvl _ (hΦs b.2)).1 (hl.trans hb.1.symm)
      exact Finset.mem_image.2 ⟨γ, Finset.mem_univ _,
        Subtype.ext (hΦi (β γ).2 b.2 ((hβ γ).trans hγ))⟩
  have hcard : Nat.card c.G = F.card * weight (c.toFun (v k)) := by
    let σ : c.G ⧸ c.act.ker → F := fun q => Quotient.liftOn' q
      (fun γ => (⟨β γ, Finset.mem_image_of_mem β (Finset.mem_univ γ)⟩ : F)) fun γ δ hγδ => by
        refine Subtype.ext (Subtype.ext (hΦi (β γ).2 (β δ).2 ?_))
        rw [hβ, hβ, (MonoidHom.eq_iff c.act).2 (QuotientGroup.leftRel_apply.1 hγδ)]
    have hσ : Function.Bijective σ := by
      refine ⟨fun q q' hqq => ?_, fun ⟨b, hb⟩ => ?_⟩
      · induction q using QuotientGroup.induction_on with
        | H γ =>
          induction q' using QuotientGroup.induction_on with
          | H δ =>
            refine QuotientGroup.eq.2 (hker _ ?_)
            have he : c.act γ (v l) = c.act δ (v l) := by
              rw [← hβ, ← hβ, show β γ = β δ from congrArg Subtype.val hqq]
            rw [map_mul]
            show c.act γ⁻¹ (c.act δ (v l)) = v l
            rw [← he, map_inv]
            exact (c.act γ).symm_apply_apply _
      · obtain ⟨γ, -, hγ⟩ := Finset.mem_image.1 hb
        exact ⟨γ, Subtype.ext hγ⟩
    rw [Subgroup.card_eq_card_quotient_mul_card_subgroup c.act.ker,
      Nat.card_eq_of_bijective σ hσ, Nat.card_eq_finsetCard, ← hl, hc.weight_eq _ hvl]
    refine congrArg (_ * ·)
      (Nat.card_congr (Equiv.subtypeEquivRight fun γ => ⟨fun hγ => ?_, hker γ⟩))
    rw [MonoidHom.mem_ker.1 hγ]
    rfl
  refine ⟨_, hk, F, hF, hcard, fun b hb => ?_⟩
  obtain ⟨γ, -, rfl⟩ := Finset.mem_image.1 hb
  rw [hx]
  set U : Set (Fin d → ℂ) := ball 0 1 ∩ (fun u => c.act γ⁻¹ (Φ u)) ⁻¹' ball (v l) (r l)
  have hUo : IsOpen U :=
    ((c.act γ⁻¹).continuous.comp_continuousOn hΦ.continuousOn).isOpen_inter_preimage isOpen_ball
      isOpen_ball
  have hback : ∀ u ∈ U, c.toFun (c.act γ⁻¹ (Φ u)) = c.toFun (Φ u) := fun u hu =>
    ((c.eq_iff _ (hΦs hu.1) _ (c.act_mem _ _ (hΦs hu.1))).2 ⟨γ⁻¹, rfl⟩).symm
  refine ⟨U, inter_subset_left, hUo, ⟨(β γ).2, ?_⟩, ?_, fun u => c.act γ⁻¹ (Φ u) - v l,
    ((c.act γ⁻¹).differentiable.comp_differentiableOn (hΦ.mono inter_subset_left)).sub_const _,
    fun u hu => ?_, fun u hu => ?_⟩
  · show c.act γ⁻¹ (Φ (β γ)) ∈ ball (v l) (r l)
    rw [hβ, map_inv]
    exact ((c.act γ).symm_apply_apply (v l)).symm ▸ mem_ball_self (hr l)
  · refine IsOpenEmbedding.of_continuous_injective_isOpenMap
      (hφc.comp (continuous_subtype_val.subtype_mk _)) (fun a b hab => ?_) fun O' hO' => ?_
    · refine Subtype.ext (hΦi a.2.1 b.2.1 ((c.act γ⁻¹).injective (hi l a.2.2 b.2.2 ?_)))
      rw [hback a a.2, hback b b.2]
      exact hab
    · rw [show (fun u : U => c.toFun (Φ u)) = c.toFun ∘ Φ ∘ Subtype.val from rfl, image_comp,
        image_comp]
      refine c.isOpen_image _ (image_subset_iff.2 fun u hu => hΦs ?_)
        (Brouwer.isOpen_image_of_injOn_of_finrank_eq rfl (hUo.isOpenMap_subtype_val O' hO')
          (hΦ.continuousOn.mono ?_) (hΦi.mono ?_))
      · obtain ⟨u', -, rfl⟩ := hu
        exact u'.2.1
      all_goals
        rintro _ ⟨u', -, rfl⟩
        exact u'.2.1
  · simpa [movedChart, mem_ball, dist_eq_norm] using hu.2
  · change c.toFun (v l + (c.act γ⁻¹ (Φ u) - v l)) = _
    rw [add_sub_cancel, hback u hu]

end StableMappingClass.Recon
