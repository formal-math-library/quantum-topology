/-
Passing the events of a generic family of tangles: the members in Morse position near any
time have a common class, and the words of the two ends give the same morphism.
-/
import Canon.Lemmas.Tangle.BandDouble
import Canon.Lemmas.Tangle.BandEvent
import Canon.Lemmas.Tangle.BandStable
import Canon.Lemmas.Tangle.BoardInvariance
import Canon.Lemmas.Tangle.CuspSlab
import Canon.Lemmas.Tangle.EventBirthWord
import Canon.Lemmas.Tangle.EventCrossCrit
import Canon.Lemmas.Tangle.MarkSum
import Canon.Lemmas.Tangle.MarksAtTime
import Canon.Lemmas.Tangle.MorseFamily
import Canon.Lemmas.Tangle.Ribbon.CuspRelations
import Canon.Lemmas.Tangle.TangencyWord
import Canon.Lemmas.Tangle.TripleWord

/-!
# Words along a generic family of tangles

Let `G` be a smooth family of tangles with fixed end points and collars. A class of a member
in Morse position is the morphism of the ribbon category read from its diagram with marks that
make up for the difference between given framing numbers and the blackboard numbers
(`TangleB.HasClass`).

* `TangleB.isBandStable_of_slab`: at a time with nondegenerate defects and generic heights, a
  slab between two regular levels that contains no cusp keeps its morphism near this time. The
  slab is cut at its finitely many exceptional and marked levels, and each thin slab round such
  a level keeps its morphism by the relations of the ribbon category.
* `TangleB.exists_hasClass_of_hasGenericHeights`: near such a time any two members in Morse
  position have a common class. At the time of a cusp the slab of the cusp is passed with one
  more mark, which makes up for the jump of the blackboard number.
* `TangleB.ofWord_eq_of_generic_family`: if the members at the times `0` and `1` are in Morse
  position with the same blackboard numbers, their words give the same morphism.
-/

open Set Filter CategoryTheory Autonomous.WordCat
open scoped Topology

namespace TangleB

variable {a c : ℕ}

/-- The words on the bottom and on the top line are the same for all members of a smooth
family of tangles with fixed end points. -/
theorem HasFixedEnds.botWord_topWord_eq {G : ℝ → TangleB a c} (hG : IsSmoothFamily G)
    (hE : HasFixedEnds G) (u : ℝ) :
    (G u).botWord = (G 0).botWord ∧ (G u).topWord = (G 0).topWord := by
  have hF : IsSmoothFamily fun s => G (s * u) :=
    hG.comp (contDiff_id.mul contDiff_const)
  have hFE : HasFixedEnds fun s => G (s * u) := hE.comp _
  have h : (G 0).FixedEndIsotopic (G u) :=
    ⟨fun s => G (s * u), hF, hFE, by simpa using IsReparam.refl (G 0),
      by simpa using IsReparam.refl (G u)⟩
  exact ⟨h.botWord_eq.symm, h.topWord_eq.symm⟩

/-- From a box that keeps its morphism to a common class: if near the time `e` the whole box
of the members in Morse position keeps its morphism with the marks `𝓜 u`, and these marks are
pairwise different, sit at parameters of their components and have the sums that the framing
numbers `K` ask for, then any two members in Morse position near `e` have a common class. -/
theorem IsBandStable.exists_hasClass {G : ℝ → TangleB a c} (hG : IsSmoothFamily G)
    (hE : HasFixedEnds G) {e : ℝ} {𝓜 : ℝ → List (Mark a c)}
    (h : IsBandStable G e 𝓜 0 (G e).height) (K : Fin a ⊕ Fin c → ℤ)
    (hM : ∀ᶠ u in 𝓝 e, IsMorseAt G u → (𝓜 u).Nodup ∧
      (∀ m ∈ 𝓜 u, m.param ∈ familyDomain (a := a) (c := c) m.comp) ∧
      ∀ κ, (markSum (𝓜 u) κ : ℝ) = K κ - boardNumber (G u) κ) :
    ∃ ε > 0, ∀ u v : ℝ, |u - e| < ε → |v - e| < ε → IsMorseAt G u → IsMorseAt G v →
      ∃ X : RibbonCat.ofList (G 0).botWord ⟶ RibbonCat.ofList (G 0).topWord,
        HasClass (G u) (fun κ => (K κ : ℝ)) X ∧ HasClass (G v) (fun κ => (K κ : ℝ)) X := by
  obtain ⟨ε₁, hε₁, hband⟩ := h
  obtain ⟨ε₂, hε₂, hmarks⟩ := Metric.eventually_nhds_iff.1 hM
  refine ⟨min ε₁ ε₂, lt_min hε₁ hε₂, fun u v hu hv hmu hmv => ?_⟩
  obtain ⟨l, l', W, W', hp, hp', hlu, hlu', -, -, hWu, hWv, heq⟩ :=
    hband u v (hu.trans_le (min_le_left _ _)) (hv.trans_le (min_le_left _ _)) hmu hmv
  have hhu : (G e).height = (G u).height := hG.height_eq e u
  have hhv : (G e).height = (G v).height := hG.height_eq e v
  obtain rfl : l = (G 0).botWord :=
    hlu.eq_botWord.trans (HasFixedEnds.botWord_topWord_eq hG hE u).1
  obtain rfl : l' = (G 0).topWord := by
    rw [hhu] at hlu'
    exact hlu'.eq_topWord.trans (HasFixedEnds.botWord_topWord_eq hG hE u).2
  obtain ⟨hnu, hdu, hsu⟩ := hmarks (by
    rw [Real.dist_eq]; exact hu.trans_le (min_le_right _ _)) hmu
  obtain ⟨hnv, hdv, hsv⟩ := hmarks (by
    rw [Real.dist_eq]; exact hv.trans_le (min_le_right _ _)) hmv
  refine ⟨RibbonCat.ofWord W hp, ⟨𝓜 u, W, hp, hnu, hdu, ?_, hsu, rfl⟩,
    ⟨𝓜 v, W', hp', hnv, hdv, ?_, hsv, heq⟩⟩
  · rw [← hhu]; exact hWu
  · rw [← hhv]; exact hWv

/-- Thin slabs round an exceptional level without cusp keep their morphism: at a time with
nondegenerate defects and generic heights, a level strictly inside the box that is neither
regular nor a level with one node, that is not the level of a cusp and carries no mark, has a
neighbourhood in which every slab round the level keeps its morphism. -/
theorem exists_isBandStable_of_exceptional {G : ℝ → TangleB a c} (hG : IsSmoothFamily G)
    {e : ℝ} (hd : HasNondegenerateDefects G e) (hh : HasGenericHeights G e) {z : ℝ}
    (hz : 0 < z ∧ z < (G e).height)
    (hex : ¬ ((∃ l, (G e).IsLevelWord 0 (G e).width z l) ∨
      ∃ s, (G e).IsLayerAt 0 (G e).width z s))
    (hc : ∀ κ t₀, IsCuspEvent G e κ t₀ → (projCurve G κ e t₀).2 ≠ z)
    {M : List (Mark a c)} (hM : ∀ m ∈ M, m.height (G e) ≠ z) :
    ∃ δ > 0, ∀ p q : ℝ, z - δ < p → p < z → z < q → q < z + δ →
      IsBandStable G e (fun _ => M) p q := by
  rcases hh.level_cases hG z with h1 | ⟨x, hx, rfl, L, R, hL, hR⟩ |
    ⟨x, y, rfl, hy, hxy, g, g', L, K, R, hg, hg', hL, hK, hR⟩
  · exact absurd h1 hex
  · have hnot : ¬ IsMorseAt G e := fun hm => hm.not_isHeightDefectOver x hx
    have hx1 : 0 < x.1 ∧ x.1 < (G e).width := by
      obtain ⟨j₀, hj₀, hq, -⟩ := hx.isNodeOver.exists_mem_jets
      have h1 := (G e).fst_mem_Ioo_of_mem_jets hj₀
      have h2 : x.1 = j₀.1.1 := by rw [← hq]; rfl
      rw [h2]
      exact h1
    rcases (hh.isHeightEventAt hG hd hx).2 with ⟨k, t₀, hcusp, hpx, -⟩ |
      ⟨k₁, t₁, k₂, t₂, htan, hpx, hz₁, hz₂⟩ | ⟨k, t, htri, hpx, hzl⟩ | ⟨k, t₀, hbirth, hpx⟩ |
      ⟨k₁, t₁, k₂, t₂, hcc, hpx⟩
    · exact absurd (congrArg Prod.snd hpx) (hc k t₀ hcusp)
    · obtain ⟨p, s, t, hpair⟩ := htan.exists_isWordPairAt hG hz₁ hz₂ (by rw [hpx]; exact hz)
      rw [hpx] at hpair
      exact hpair.exists_isBandStable hG hnot hx1 hz hL hR
        (fun l l' h₁ h₂ => (RibbonCat.ofWord_cross_cross p s t h₂ h₁).symm) hM
    · obtain ⟨p₁₂, p₁₃, p₂₃, s₁, s₂, s₃, hdepth, hpair⟩ :=
        htri.exists_isWordPairAt hG hzl (by rw [hpx]; exact hz)
      rw [hpx] at hpair
      exact hpair.exists_isBandStable hG hnot hx1 hz hL hR
        (fun l l' h₁ h₂ => RibbonCat.ofWord_braid p₁₂ p₁₃ p₂₃ s₁ s₂ s₃ hdepth h₁ h₂) hM
    · obtain ⟨b, hpair | hpair⟩ := hbirth.exists_isWordPairAt hG (by rw [hpx]; exact hz)
      · rw [hpx] at hpair
        exact hpair.exists_isBandStable hG hnot hx1 hz hL hR
          (fun l l' h₁ h₂ => (RibbonCat.ofWord_zig b h₂ h₁).symm) hM
      · rw [hpx] at hpair
        exact hpair.exists_isBandStable hG hnot hx1 hz hL hR
          (fun l l' h₁ h₂ => (RibbonCat.ofWord_zag b h₂ h₁).symm) hM
    · obtain ⟨p, s, t, hpair | hpair⟩ := hcc.exists_isWordPairAt hG
      · rw [hpx] at hpair
        exact hpair.exists_isBandStable hG hnot hx1 hz hL hR
          (fun l l' h₁ h₂ => RibbonCat.ofWord_cross_cap p s t h₁ h₂) hM
      · rw [hpx] at hpair
        exact hpair.exists_isBandStable hG hnot hx1 hz hL hR
          (fun l l' h₁ h₂ => RibbonCat.ofWord_cup_cross p s t h₁ h₂) hM
  · exact exists_isBandStable_of_isNode_isNode hG hxy hy hz hg hg' hL hK hR hM

/-- A slab between two regular levels without marks keeps its morphism, at a time with
nondegenerate defects and generic heights, when the marks sit at regular points of pairwise
different heights and the slab does not contain the level of a cusp. -/
theorem isBandStable_of_slab {G : ℝ → TangleB a c} (hG : IsSmoothFamily G) {e : ℝ}
    (hd : HasNondegenerateDefects G e) (hh : HasGenericHeights G e) {M : List (Mark a c)}
    (hMark : ∀ m ∈ M, ∃ ws, (G e).IsMarkAt 0 (G e).width (m.height (G e)) m ws)
    (hinj : ∀ m ∈ M, ∀ m' ∈ M, m.height (G e) = m'.height (G e) → m = m')
    {P Q : ℝ} (hPQ : P < Q) (hP0 : 0 ≤ P) (hQ : Q ≤ (G e).height)
    (hP : ∃ l, (G e).IsLevelWord 0 (G e).width P l) (hPM : ∀ m ∈ M, m.height (G e) ≠ P)
    (hQl : ∃ l, (G e).IsLevelWord 0 (G e).width Q l) (hQM : ∀ m ∈ M, m.height (G e) ≠ Q)
    (hc : ∀ κ t₀, IsCuspEvent G e κ t₀ → (projCurve G κ e t₀).2 ∉ Icc P Q) :
    IsBandStable G e (fun _ => M) P Q := by
  set R : Set ℝ := {z | (∃ l, (G e).IsLevelWord 0 (G e).width z l) ∧
    ∀ m ∈ M, m.height (G e) ≠ z} with hRdef
  set E : Set ℝ := {z | ¬ ((∃ l, (G e).IsLevelWord 0 (G e).width z l) ∨
    ∃ s, (G e).IsLayerAt 0 (G e).width z s)} ∪ {z | ∃ m ∈ M, m.height (G e) = z} with hEdef
  have hmarked : {z | ∃ m ∈ M, m.height (G e) = z}.Finite := by
    refine (M.finite_toSet.image fun m => m.height (G e)).subset ?_
    rintro z ⟨m, hm, rfl⟩
    exact ⟨m, hm, rfl⟩
  have hEfin : E.Finite := by
    rw [hEdef]
    refine Set.Finite.union ?_ hmarked
    exact (hh.finite_setOf_not_isLevelWord hG hd).subset fun z hz h => hz (Or.inl h)
  have hRdense : ∀ p q : ℝ, p < q → ∃ r ∈ Ioo p q, r ∈ R := by
    intro p q hpq
    obtain ⟨r, hr, hr'⟩ := (Ioo_infinite hpq).exists_notMem_finite
      ((hh.finite_setOf_not_isLevelWord hG hd).union hmarked)
    refine ⟨r, hr, ?_, fun m hm hmr => hr' (Or.inr ⟨m, hm, hmr⟩)⟩
    by_contra hcon
    exact hr' (Or.inl hcon)
  -- slabs without exceptional level
  have hfree : ∀ p q : ℝ, p ≤ q → p ∈ R → q ∈ R → 0 ≤ p → q ≤ (G e).height →
      (∀ z ∈ Ioo p q, z ∉ E) → IsBandStable G e (fun _ => M) p q := by
    intro p q hpq hp hq h0 hH hno
    refine isBandStable_of_forall_level hG hpq h0 hH hp.1 hq.1 (fun z hz => ?_) fun m hm hmz => ?_
    · rcases eq_or_lt_of_le hz.1 with h1 | h1
      · rw [← h1]; exact Or.inl hp.1
      rcases eq_or_lt_of_le hz.2 with h2 | h2
      · rw [h2]; exact Or.inl hq.1
      by_contra hcon
      exact hno z ⟨h1, h2⟩ (Or.inl hcon)
    · rcases eq_or_lt_of_le hmz.1 with h1 | h1
      · exact hp.2 m hm h1.symm
      rcases eq_or_lt_of_le hmz.2 with h2 | h2
      · exact hq.2 m hm h2
      exact hno _ ⟨h1, h2⟩ (Or.inr ⟨m, hm, rfl⟩)
  refine slab_induction (E := E) (R := R)
    (P := fun p q => 0 ≤ p → q ≤ (G e).height →
      (∀ κ t₀, IsCuspEvent G e κ t₀ → (projCurve G κ e t₀).2 ∉ Icc p q) →
      IsBandStable G e (fun _ => M) p q) hEfin hRdense ?_ ?_ hPQ ⟨hP, hPM⟩ ⟨hQl, hQM⟩ hP0 hQ hc
  · intro p q hpq hp hq hs h0 hH hcpq
    by_cases hem : ∀ z ∈ Ioo p q, z ∉ E
    · exact hfree p q hpq.le hp hq h0 hH hem
    push Not at hem
    obtain ⟨z, hzpq, hzE⟩ := hem
    have hz : 0 < z ∧ z < (G e).height := ⟨h0.trans_lt hzpq.1, hzpq.2.trans_le hH⟩
    obtain ⟨δ, hδ, hthin⟩ : ∃ δ > 0, ∀ p' q' : ℝ, z - δ < p' → p' < z → z < q' → q' < z + δ →
        IsBandStable G e (fun _ => M) p' q' := by
      by_cases hmz : ∃ m ∈ M, m.height (G e) = z
      · obtain ⟨m, hm, rfl⟩ := hmz
        obtain ⟨ws, hws⟩ := hMark m hm
        exact hws.exists_isBandStable hG hm (fun m' hm' h' => hinj m' hm' m hm h') hz
      · have hex : ¬ ((∃ l, (G e).IsLevelWord 0 (G e).width z l) ∨
            ∃ s, (G e).IsLayerAt 0 (G e).width z s) := hzE.resolve_right hmz
        push Not at hmz
        exact exists_isBandStable_of_exceptional hG hd hh hz hex
          (fun κ t₀ hcusp hcz => hcpq κ t₀ hcusp (by rw [hcz]; exact ⟨hzpq.1.le, hzpq.2.le⟩))
          hmz
    obtain ⟨p', hp', hp'R⟩ := hRdense (max p (z - δ)) z (max_lt hzpq.1 (by linarith))
    obtain ⟨q', hq', hq'R⟩ := hRdense z (min q (z + δ)) (lt_min hzpq.2 (by linarith))
    have hpp' : p < p' := (le_max_left _ _).trans_lt hp'.1
    have hq'q : q' < q := hq'.2.trans_le (min_le_left _ _)
    have h1 : IsBandStable G e (fun _ => M) p p' :=
      hfree p p' hpp'.le hp hp'R h0 (hp'.2.le.trans hz.2.le) fun z' hz' hz'E => by
        have := hs ⟨hz'E, hz'.1, hz'.2.trans (hp'.2.trans hzpq.2)⟩ ⟨hzE, hzpq⟩
        rw [this] at hz'
        exact absurd hz'.2 (not_lt.2 hp'.2.le)
    have h2 : IsBandStable G e (fun _ => M) p' q' :=
      hthin p' q' ((le_max_right _ _).trans_lt hp'.1) hp'.2 hq'.1
        (hq'.2.trans_le (min_le_right _ _))
    have h3 : IsBandStable G e (fun _ => M) q' q :=
      hfree q' q hq'q.le hq'R hq (hz.1.le.trans hq'.1.le) hH fun z' hz' hz'E => by
        have := hs ⟨hz'E, (hzpq.1.trans hq'.1).trans hz'.1, hz'.2⟩ ⟨hzE, hzpq⟩
        rw [this] at hz'
        exact absurd hz'.1 (not_lt.2 hq'.1.le)
    exact (h1.trans h2 hpp'.le (hp'.2.trans hq'.1).le).trans h3 (hpp'.trans (hp'.2.trans hq'.1)).le
      hq'q.le
  · intro p q r hpq hqr hp hq hr h1 h2 h0 hH hcpr
    exact (h1 h0 (hqr.le.trans hH) fun κ t₀ hcusp hcz =>
        hcpr κ t₀ hcusp ⟨hcz.1, hcz.2.trans hqr.le⟩).trans
      (h2 (h0.trans hpq.le) hH fun κ t₀ hcusp hcz =>
        hcpr κ t₀ hcusp ⟨hpq.le.trans hcz.1, hcz.2⟩) hpq.le hqr.le

/-- The arcs of the members of a family with collars are transversal to the two faces at
their end points. -/
theorem IsCollared.deriv_arc_snd_snd_ne_zero {G : ℝ → TangleB a c} {η ζ : ℝ}
    (hcol : IsCollared G η ζ) (u : ℝ) (i : Fin a) :
    (deriv ((G u).arc i) 0).2.2 ≠ 0 ∧ (deriv ((G u).arc i) 1).2.2 ≠ 0 := by
  obtain ⟨ε, hε, hv⟩ := IsCollared.hasVerticalEnds hcol u i
  have h0 := hv 0 (Or.inl ⟨le_rfl, hε.le⟩)
  have h1 := hv 1 (Or.inr ⟨by linarith, le_rfl⟩)
  exact ⟨fun h => (G u).arc_deriv_ne_zero i 0 ⟨le_rfl, zero_le_one⟩
      (Prod.ext h0.1 (Prod.ext h0.2 h)),
    fun h => (G u).arc_deriv_ne_zero i 1 ⟨zero_le_one, le_rfl⟩
      (Prod.ext h1.1 (Prod.ext h1.2 h))⟩

/-- A time without cusp: the members in Morse position near the time have a common class. -/
theorem exists_hasClass_of_not_cusp {G : ℝ → TangleB a c} (hG : IsSmoothFamily G)
    (hE : HasFixedEnds G) {η ζ : ℝ} (hcol : IsCollared G η ζ) {e : ℝ}
    (hd : HasNondegenerateDefects G e) (hh : HasGenericHeights G e)
    (hnc : ¬ ∃ κ t₀, IsCuspEvent G e κ t₀) (K : Fin a ⊕ Fin c → ℤ) :
    ∃ ε > 0, ∀ u v : ℝ, |u - e| < ε → |v - e| < ε → IsMorseAt G u → IsMorseAt G v →
      ∃ X : RibbonCat.ofList (G 0).botWord ⟶ RibbonCat.ofList (G 0).topWord,
        HasClass (G u) (fun κ => (K κ : ℝ)) X ∧ HasClass (G v) (fun κ => (K κ : ℝ)) X := by
  have himm := hd.isProjImmersed hnc
  choose b hb using fun κ => exists_int_boardNumber (G e) κ
  obtain ⟨M, hnd, hdom, hsum, hMark, hinj⟩ :=
    hh.exists_marks hG hd (fun κ => K κ - b κ) (F := ∅) finite_empty
  have hends := IsCollared.deriv_arc_snd_snd_ne_zero hcol e
  have hband : IsBandStable G e (fun _ => M) 0 (G e).height :=
    isBandStable_of_slab hG hd hh (fun m hm => (hMark m hm).2.2.2) hinj (G e).height_pos le_rfl
      le_rfl ((G e).exists_isLevelWord_of_face hends (Or.inl rfl))
      (fun m hm => (hMark m hm).2.1.ne')
      ((G e).exists_isLevelWord_of_face hends (Or.inr rfl))
      (fun m hm => (hMark m hm).2.2.1.ne) fun κ t₀ hc => absurd ⟨κ, t₀, hc⟩ hnc
  refine hband.exists_hasClass hG hE K ?_
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 (himm.eventually hG)
  refine Metric.eventually_nhds_iff.2 ⟨ε, hε, fun u hu _ => ⟨hnd, hdom, fun κ => ?_⟩⟩
  have hbu : boardNumber (G e) κ = boardNumber (G u) κ :=
    boardNumber_eq_of_forall_isProjImmersed hG hE (fun v hv => hball (by
      rw [Real.dist_eq] at hu ⊢
      rcases le_total e u with h | h
      · rw [uIcc_of_le h] at hv
        rw [abs_of_nonneg (by linarith)] at hu
        rw [abs_of_nonneg (by linarith [hv.1])]
        linarith [hv.2]
      · rw [uIcc_of_ge h] at hv
        rw [abs_of_nonpos (by linarith)] at hu
        rw [abs_of_nonpos (by linarith [hv.2])]
        linarith [hv.1])) κ
  rw [hsum κ, ← hbu, hb κ]
  push_cast
  ring

/-- The time of a cusp: the members in Morse position near the time have a common class. -/
theorem IsCuspEvent.exists_hasClass {G : ℝ → TangleB a c} (hG : IsSmoothFamily G)
    (hE : HasFixedEnds G) {η ζ : ℝ} (hcol : IsCollared G η ζ) {e : ℝ}
    (hd : HasNondegenerateDefects G e) (hh : HasGenericHeights G e) {κ : Fin a ⊕ Fin c}
    {t₀ : ℝ} (hcusp : IsCuspEvent G e κ t₀) (K : Fin a ⊕ Fin c → ℤ) :
    ∃ ε > 0, ∀ u v : ℝ, |u - e| < ε → |v - e| < ε → IsMorseAt G u → IsMorseAt G v →
      ∃ X : RibbonCat.ofList (G 0).botWord ⟶ RibbonCat.ofList (G 0).topWord,
        HasClass (G u) (fun κ => (K κ : ℝ)) X ∧ HasClass (G v) (fun κ => (K κ : ℝ)) X := by
  have hends := IsCollared.deriv_arc_snd_snd_ne_zero hcol e
  have hz'' := hh.cusp κ t₀ hcusp.mem hcusp.deriv_eq_zero
  have hcuspOver : IsDefectOver G e (projCurve G κ e t₀) :=
    Or.inl ⟨κ, t₀, hcusp.mem, rfl, hcusp.deriv_eq_zero⟩
  have hdef : IsHeightDefectOver G e (projCurve G κ e t₀) := Or.inr (Or.inr hcuspOver)
  have hnot : ¬ IsMorseAt G e := fun hm => hm.not_isHeightDefectOver _ hdef
  obtain ⟨L, R, hL, hR⟩ := hh.exists_isStrandWord_left_right hG hdef
  set x : ℝ × ℝ := projCurve G κ e t₀ with hxdef
  have hx1 : 0 < x.1 ∧ x.1 < (G e).width := by
    obtain ⟨j₀, hj₀, hq, -⟩ := hdef.isNodeOver.exists_mem_jets
    have h1 := (G e).fst_mem_Ioo_of_mem_jets hj₀
    have h2 : x.1 = j₀.1.1 := by rw [← hq]; rfl
    rw [h2]
    exact h1
  have hzH : 0 < x.2 ∧ x.2 < (G e).height := by
    have hv0 : (deriv ((G e).comp κ) t₀).2.2 = 0 := by
      rw [← snd_deriv_projCurve, hcusp.deriv_eq_zero]
      rfl
    rcases κ with i | j
    · have ht : t₀ ∈ Icc (0 : ℝ) 1 := hcusp.mem
      rcases eq_or_lt_of_le ht.1 with h0 | h0
      · rw [← h0] at hv0
        exact absurd hv0 (hends i).1
      rcases eq_or_lt_of_le ht.2 with h1 | h1
      · rw [h1] at hv0
        exact absurd hv0 (hends i).2
      have hbox := (G e).arc_mem_openBox i t₀ ⟨h0, h1⟩
      exact ⟨hbox.2.2.2.2.1, hbox.2.2.2.2.2⟩
    · have hbox := (G e).circle_mem_openBox j t₀
      exact ⟨hbox.2.2.2.2.1, hbox.2.2.2.2.2⟩
  obtain ⟨b, σ, hσ, hboard, hbandC⟩ :=
    hcusp.exists_isBandStable hG hd hz'' hx1 hzH hL hR
  choose b' hb' using fun (κ' : Fin a ⊕ Fin c) (hκ : κ' ≠ κ) =>
    hcusp.eventually_boardNumber_eq hG hE hd hκ
  classical
  set n : Fin a ⊕ Fin c → ℤ := fun κ' => if h : κ' = κ then K κ - b - σ else K κ' - b' κ' h
    with hn
  obtain ⟨M, hnd, hdom, hsum, hMark, hinj⟩ :=
    hh.exists_marks hG hd n (F := {x.2}) (finite_singleton _)
  have hMx : ∀ m ∈ M, m.height (G e) ≠ x.2 := fun m hm => (hMark m hm).1
  -- a bound for the slab of the cusp
  obtain ⟨δ, hδ, hδx, hδH, hδM⟩ : ∃ δ > 0, δ ≤ x.2 ∧ δ ≤ (G e).height - x.2 ∧
      ∀ m ∈ M, δ ≤ |m.height (G e) - x.2| := by
    have key : ∀ M' : List (Mark a c), (∀ m ∈ M', m.height (G e) ≠ x.2) →
        ∃ δ > 0, ∀ m ∈ M', δ ≤ |m.height (G e) - x.2| := by
      intro M'
      induction M' with
      | nil => exact fun _ => ⟨1, one_pos, fun m hm => absurd hm List.not_mem_nil⟩
      | cons m₁ M' ih =>
        intro h
        obtain ⟨δ, hδ, hδ'⟩ := ih fun m hm => h m (List.mem_cons_of_mem _ hm)
        have h1 : 0 < |m₁.height (G e) - x.2| :=
          abs_pos.2 (sub_ne_zero.2 (h m₁ List.mem_cons_self))
        refine ⟨min δ |m₁.height (G e) - x.2|, lt_min hδ h1, fun m hm => ?_⟩
        rcases List.mem_cons.1 hm with rfl | hm
        · exact min_le_right _ _
        · exact (min_le_left _ _).trans (hδ' m hm)
    obtain ⟨δ, hδ, hδ'⟩ := key M hMx
    exact ⟨min δ (min x.2 ((G e).height - x.2)),
      lt_min hδ (lt_min hzH.1 (by linarith [hzH.2])),
      (min_le_right _ _).trans (min_le_left _ _), (min_le_right _ _).trans (min_le_right _ _),
      fun m hm => (min_le_left _ _).trans (hδ' m hm)⟩
  obtain ⟨p, q, t₁, hp1, hp2, hq1, hq2, ht₁, hm₀, hpl, hql, hm₀h, hband⟩ := hbandC M hMx δ hδ
  set m₀ : Mark a c := ⟨κ, t₁, σ⟩ with hm₀def
  have hMp : ∀ m ∈ M, m.height (G e) ≠ p := fun m hm h => by
    have := hδM m hm
    rw [h, abs_of_neg (by linarith)] at this
    linarith
  have hMq : ∀ m ∈ M, m.height (G e) ≠ q := fun m hm h => by
    have := hδM m hm
    rw [h, abs_of_pos (by linarith)] at this
    linarith
  have hcx : ∀ κ' t', IsCuspEvent G e κ' t' → projCurve G κ' e t' = x := fun κ' t' hc' =>
    hd.unique _ x (Or.inl ⟨κ', t', hc'.mem, rfl, hc'.deriv_eq_zero⟩) hcuspOver
  have hlow : IsBandStable G e (fun _ => M) 0 p :=
    isBandStable_of_slab hG hd hh (fun m hm => (hMark m hm).2.2.2) hinj (by linarith) le_rfl
      (by linarith [hzH.2]) ((G e).exists_isLevelWord_of_face hends (Or.inl rfl))
      (fun m hm => (hMark m hm).2.1.ne') hpl hMp fun κ' t' hc' hmem => by
        rw [hcx κ' t' hc'] at hmem
        linarith [hmem.2]
  have hhigh : IsBandStable G e (fun _ => M) q (G e).height :=
    isBandStable_of_slab hG hd hh (fun m hm => (hMark m hm).2.2.2) hinj (by linarith)
      (by linarith) le_rfl hql hMq ((G e).exists_isLevelWord_of_face hends (Or.inr rfl))
      (fun m hm => (hMark m hm).2.2.1.ne) fun κ' t' hc' hmem => by
        rw [hcx κ' t' hc'] at hmem
        linarith [hmem.1]
  set 𝓜 : ℝ → List (Mark a c) := fun u => if boardNumber (G u) κ = b then m₀ :: M else M
    with h𝓜
  have hlow' : IsBandStable G e 𝓜 0 p := by
    refine hlow.congr_marks ?_
    filter_upwards [hm₀h] with u hu _ w
    by_cases hbu : boardNumber (G u) κ = b
    · simp only [h𝓜, if_pos hbu]
      exact (isWordIn_cons_iff fun hmem => absurd hmem.2 (not_le.2 hu.1)).symm
    · simp only [h𝓜, if_neg hbu]
  have hhigh' : IsBandStable G e 𝓜 q (G e).height := by
    refine hhigh.congr_marks ?_
    filter_upwards [hm₀h] with u hu _ w
    by_cases hbu : boardNumber (G u) κ = b
    · simp only [h𝓜, if_pos hbu]
      exact (isWordIn_cons_iff fun hmem => absurd hmem.1 (not_le.2 hu.2)).symm
    · simp only [h𝓜, if_neg hbu]
  have htotal : IsBandStable G e 𝓜 0 (G e).height :=
    (hlow'.trans hband (by linarith) (by linarith)).trans hhigh' (by linarith) (by linarith)
  refine htotal.exists_hasClass hG hE K ?_
  have hother : ∀ κ' : Fin a ⊕ Fin c, ∀ᶠ u in 𝓝 e, u ≠ e → ∀ hκ : κ' ≠ κ,
      boardNumber (G u) κ' = b' κ' hκ := by
    intro κ'
    by_cases hκ : κ' = κ
    · exact Eventually.of_forall fun u _ h => absurd hκ h
    · exact (eventually_nhdsWithin_iff.1 (hb' κ' hκ)).mono fun u hu hue _ => hu hue
  filter_upwards [eventually_nhdsWithin_iff.1 hboard, eventually_all.2 hother] with u hu1 hu2 hmu
  have hue : u ≠ e := fun h => hnot (h ▸ hmu)
  have hbd := hu1 hue hmu
  have hm₀M : m₀ ∉ M := hm₀
  refine ⟨?_, ?_, fun κ' => ?_⟩
  · by_cases hbu : boardNumber (G u) κ = b
    · simp only [h𝓜, if_pos hbu]
      exact List.nodup_cons.2 ⟨hm₀M, hnd⟩
    · simp only [h𝓜, if_neg hbu]
      exact hnd
  · intro m hm
    by_cases hbu : boardNumber (G u) κ = b
    · simp only [h𝓜, if_pos hbu] at hm
      rcases List.mem_cons.1 hm with rfl | hm
      · exact ht₁
      · exact hdom m hm
    · simp only [h𝓜, if_neg hbu] at hm
      exact hdom m hm
  · by_cases hκ : κ' = κ
    · subst hκ
      have hnκ : markSum M κ' = K κ' - b - σ := by rw [hsum, hn]; simp
      by_cases hbu : boardNumber (G u) κ' = b
      · simp only [h𝓜, if_pos hbu]
        rw [markSum_cons, hnκ, hbu, hm₀def]
        simp
      · simp only [h𝓜, if_neg hbu]
        rw [hnκ, hbd.resolve_left hbu]
        push_cast
        ring
    · have hnκ : markSum M κ' = K κ' - b' κ' hκ := by rw [hsum, hn]; simp [hκ]
      have hbk := hu2 κ' hue hκ
      by_cases hbu : boardNumber (G u) κ = b
      · simp only [h𝓜, if_pos hbu]
        rw [markSum_cons, hnκ, hbk, hm₀def]
        simp [Ne.symm hκ]
      · simp only [h𝓜, if_neg hbu]
        rw [hnκ, hbk]
        push_cast
        ring

/-- A tangle has at most one class with given framing numbers between its words on the bottom
and on the top line. -/
theorem HasClass.unique {T : TangleB a c} {k : Fin a ⊕ Fin c → ℝ} {v w : List Bool}
    (hv : T.botWord = v) (hw : T.topWord = w)
    {X X' : RibbonCat.ofList v ⟶ RibbonCat.ofList w} (h : HasClass T k X)
    (h' : HasClass T k X') : X = X' := by
  subst hv hw
  obtain ⟨M, W, hp, hnd, hdom, hW, hsum, rfl⟩ := h
  obtain ⟨M', W', hp', hnd', hdom', hW', hsum', rfl⟩ := h'
  exact hW.ofWord_eq_of_markSum_eq hW' hnd hnd' hdom hdom'
    (fun κ => Int.cast_injective (α := ℝ) ((hsum κ).trans (hsum' κ).symm)) hp hp'

/-- **The members in Morse position near any time have a common class.**  At a time with
nondegenerate defects and generic heights of a family of tangles with fixed end points and
collars, any two members in Morse position near this time have a common class, for any integer
framing numbers. -/
theorem exists_hasClass_of_hasGenericHeights {G : ℝ → TangleB a c} (hG : IsSmoothFamily G)
    (hE : HasFixedEnds G) {η ζ : ℝ} (hcol : IsCollared G η ζ) {e : ℝ}
    (hd : HasNondegenerateDefects G e) (hh : HasGenericHeights G e) (K : Fin a ⊕ Fin c → ℤ) :
    ∃ ε > 0, ∀ u v : ℝ, |u - e| < ε → |v - e| < ε → IsMorseAt G u → IsMorseAt G v →
      ∃ X : RibbonCat.ofList (G 0).botWord ⟶ RibbonCat.ofList (G 0).topWord,
        HasClass (G u) (fun κ => (K κ : ℝ)) X ∧ HasClass (G v) (fun κ => (K κ : ℝ)) X := by
  by_cases hc : ∃ κ t₀, IsCuspEvent G e κ t₀
  · obtain ⟨κ, t₀, hcusp⟩ := hc
    exact hcusp.exists_hasClass hG hE hcol hd hh K
  · exact exists_hasClass_of_not_cusp hG hE hcol hd hh hc K

/-- **Words along a generic family.**  Along a smooth family of tangles with fixed end points
and collars, with nondegenerate defects and generic heights at all times of `[0, 1]`, whose
members at the times `0` and `1` are in Morse position and have the same blackboard numbers,
the words of these two members give the same morphism of the ribbon category. -/
theorem ofWord_eq_of_generic_family {G : ℝ → TangleB a c} (hG : IsSmoothFamily G)
    (hE : HasFixedEnds G) {η ζ : ℝ} (hcol : IsCollared G η ζ)
    (hgen : ∀ u ∈ Icc (0 : ℝ) 1, HasNondegenerateDefects G u ∧ HasGenericHeights G u)
    (hm0 : IsMorseAt G 0) (hm1 : IsMorseAt G 1)
    (hb : ∀ κ, boardNumber (G 0) κ = boardNumber (G 1) κ)
    {W W' : List (Slab RibbonCat.sig)} (hW : (G 0).IsMorseWord W) (hW' : (G 1).IsMorseWord W')
    (hp : IsPath (G 0).botWord W (G 0).topWord) (hp' : IsPath (G 0).botWord W' (G 0).topWord) :
    RibbonCat.ofWord W hp = RibbonCat.ofWord W' hp' := by
  choose K hK using fun κ => exists_int_boardNumber (G 0) κ
  set J : ℝ → Set (RibbonCat.ofList (G 0).botWord ⟶ RibbonCat.ofList (G 0).topWord) :=
    fun u => {X | HasClass (G u) (fun κ => (K κ : ℝ)) X} with hJ
  have hends := fun u => HasFixedEnds.botWord_topWord_eq hG hE u
  have key : J 0 = J 1 := by
    refine eq_of_forall_isMorseAt_eq hG hgen hm0 hm1 fun e he => ?_
    obtain ⟨ε, hε, hloc⟩ :=
      exists_hasClass_of_hasGenericHeights hG hE hcol (hgen e he).1 (hgen e he).2 K
    refine ⟨ε, hε, fun u v _ _ hmu hmv hu hv => ?_⟩
    obtain ⟨X, hXu, hXv⟩ := hloc u v hu hv hmu hmv
    ext Y
    exact ⟨fun hY => (HasClass.unique (hends u).1 (hends u).2 hY hXu) ▸ hXv,
      fun hY => (HasClass.unique (hends v).1 (hends v).2 hY hXv) ▸ hXu⟩
  have h0 : RibbonCat.ofWord W hp ∈ J 0 :=
    ⟨[], W, hp, List.nodup_nil, fun m hm => absurd hm List.not_mem_nil, hW,
      fun κ => by simp [markSum, hK κ], rfl⟩
  have h1 : RibbonCat.ofWord W' hp' ∈ J 1 :=
    ⟨[], W', hp', List.nodup_nil, fun m hm => absurd hm List.not_mem_nil, hW',
      fun κ => by simp [markSum, ← hb κ, hK κ], rfl⟩
  rw [key] at h0
  exact HasClass.unique (hends 1).1 (hends 1).2 h0 h1

end TangleB
