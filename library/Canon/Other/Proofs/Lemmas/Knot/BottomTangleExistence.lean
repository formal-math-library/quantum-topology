import Canon.Other.Proofs.Lemmas.Braid.BraidedLink.Alexander
import Canon.Other.Proofs.Lemmas.Braid.BraidedLink.Outermost
import Canon.Other.Proofs.Lemmas.Braid.Labelled.Closure
import Canon.Other.Proofs.Lemmas.Knot.BlackboardDiagram
import Canon.Other.Proofs.Lemmas.Knot.DiagramIso
import Canon.Other.Proofs.Lemmas.Knot.Tangle.CutClosureTangle

/-!
# Every framed link is the closure of a bottom tangle

A framed link is the blackboard framed projection of a braided link on which every component
comes outermost somewhere. The braid word read from it, cut open at these levels, is a bottom
tangle whose plain closure is a diagram of the framed link.
-/

noncomputable section

open Set

namespace Canon

open Braiding (planeDot planeDot_self_pos)

namespace Link

/-- A point strictly outside on its ray is no double point. -/
lemma IsOuterPoint.not_isDoublePoint {L : Link} {i : Fin L.numComponents} {s : ℝ}
    (h : L.IsOuterPoint i s) : ¬ L.IsDoublePoint (i, s) := by
  rintro ⟨q, -, hne, heq⟩
  rcases h q.1 q.2 (by rw [heq]; simp [planeCross]; ring)
      (by rw [heq]; exact add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)) with
    ⟨hiq, k, hk⟩ | hlt
  · exact hne ⟨hiq.symm, -k, by push_cast; simp only at hk ⊢; linarith⟩
  · rw [heq] at hlt
    exact lt_irrefl _ hlt

end Link

namespace Link.IsBraided

variable {L : Link} (hb : L.IsBraided)

/-- A point strictly outside on its ray has rank zero. -/
lemma rank_eq_zero_of_isOuterPoint {i : Fin L.numComponents} {s : ℝ}
    (h : L.IsOuterPoint i s) : hb.rank i s = 0 := by
  rw [rank, numOuter, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro a _ hlt
  set φ := L.turns i s
  set t := hb.paramAt a.1 (φ + (a.2 : ℕ))
  have hr := L.radius_pos i s
  have hsh : L.shadow a.1 t = (L.radius a.1 t / L.radius i s) • L.shadow i s :=
    hb.ray_of_turns_eq (k := ((a.2 : ℕ) : ℤ)) (by simp [t, φ, hb.turns_paramAt])
  have hpos : 1 < L.radius a.1 t / L.radius i s := (one_lt_div hr).2 hlt
  set c := L.radius a.1 t / L.radius i s
  have hp := planeDot_self_pos (hb.shadow_ne_zero i s)
  rcases h a.1 t (by rw [hsh]; simp [planeCross]; ring)
      (by rw [hsh]; simp only [planeDot, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at hp ⊢; nlinarith) with
    hsame | hsmall
  · have : a = hb.selfSheet i := hb.eq_of_sameParam (φ := φ) (by
      rw [hb.pointAt_selfSheet]
      exact hsame.symm)
    subst this
    simp [φ, hb.sheetRadius_selfSheet] at hlt
  · rw [hsh] at hsmall
    simp only [planeDot, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at hsmall hp
    nlinarith [mul_pos hp (sub_pos.2 hpos), mul_pos hp (show 0 < c by linarith)]

variable {D : LinkDiagram} {strand : Fin D.numCrossings × Bool → Fin L.numComponents × ℝ}

/-- The first crossing after an outermost point is at level zero, and the strand of the point
is there the outer one of the two. -/
lemma level_eq_of_rank_eq_zero (hV : D.IsVisitPlacement L strand) (hL : L.IsGeneric)
    {i : Fin L.numComponents} {s δ : ℝ} (hr : hb.rank i s = 0) (hδ : 0 < δ)
    {y : Fin D.numCrossings × Bool} (hy : (strand y).1 = i) {k : ℤ}
    (hk : s + δ = (strand y).2 + k) (hnone : ∀ u ∈ Ico s (s + δ), ¬ L.IsDoublePoint (i, u)) :
    hb.level strand y.1 = 0 ∧ (D.isPositive y.1 != y.2) = true := by
  obtain ⟨u, hu⟩ := nonempty_Ioo.2 (show s < s + δ by linarith)
  obtain ⟨hry, l, hl⟩ := hb.turns_visit hV y
  have hu0 : hb.rank i u = 0 := by
    rw [← hr]
    exact hb.rank_eq_of_no_doublePoint isPreconnected_Ico hnone (Ioo_subset_Ico_self hu)
      ⟨le_rfl, by linarith⟩
  have hrank : hb.rank i (s + δ) = hb.level strand y.1 := by
    rw [← hb.numOuter_eq_of_turns (φ := L.crossingAngle strand y.1)
      (k := l + k * hb.winding i)
      (by rw [hk, hb.turns_add_int, ← hy, hl]; push_cast; ring),
      hk, hb.radius_add_int, ← hy, hry, level]
  have hsh : L.shadow i (s + δ) =
      L.shadow (strand (y.1, !y.2)).1 (strand (y.1, !y.2)).2 := by
    rw [hk, L.shadow_add_int, ← hy]
    exact hV.shadow_other y
  have h := hb.rank_eq_left hL hδ hsh
    (fun e => hV.not_sameParam_other y (SameParam.trans ⟨hy, k, hk⟩ e))
    (by rw [add_sub_cancel_right]; exact fun v hv => hnone v (Ioo_subset_Ico_self hv)) u
    (by rw [add_sub_cancel_right]; exact hu)
  have hder : deriv (L.shadow i) (s + δ) = deriv (L.shadow (strand y).1) (strand y).2 := by
    rw [hk, L.deriv_shadow_add_int, hy]
  rw [hu0, hrank, hder] at h
  simp only [hV.planeCross_neg_iff hL] at h
  cases hpb : (D.isPositive y.1 != y.2) <;> simp [hpb] at h ⊢
  omega

/-- If no letter moves the outermost position and each component comes outermost somewhere,
there is one component. -/
lemma component_eq_of_untouched (hV : D.IsVisitPlacement L strand) (hL : L.IsGeneric)
    (hN : 0 < Fintype.card hb.Sheet)
    (hu : ∀ c, ¬ (hb.braidWord hV).Touches c ⟨0, hN⟩)
    (hout : ∀ i, ∃ s, hb.rank i s = 0 ∧ ¬ L.IsDoublePoint (i, s))
    (i j : Fin L.numComponents) : i = j := by
  have hfree : ∀ i x, (strand x).1 ≠ i := by
    intro i x hx
    obtain ⟨s, hr, hs⟩ := hout i
    obtain ⟨y, δ, hδ, hy, ⟨k, hk⟩, hnone⟩ := hV.exists_first_visit hx hs
    obtain ⟨hy', hlev⟩ := hb.level_eq_of_rank_eq_zero hV hL hr hδ hy hk hnone
    refine hu (hb.letterEquiv hV y.1) ((hb.touches_letterEquiv hV _ _).2 (Or.inl ?_))
    simpa using hy'.symm
  obtain ⟨φ, hφ⟩ := hb.exists_ray_without_doublePoint hV
  have hrank : ∀ i, hb.rank i (hb.paramAt i (φ + ((hb.selfSheet i).2 : ℕ))) = 0 := fun i => by
    obtain ⟨s, hr, -⟩ := hout i
    rw [← hr]
    exact hb.rank_eq_of_no_doublePoint isPreconnected_univ
      (fun u _ => hV.not_isDoublePoint_of_forall_ne (hfree i) u) (mem_univ _) (mem_univ _)
  exact congrArg Sigma.fst
    (hb.rank_pointAt_injective hφ (a := hb.selfSheet i) (a' := hb.selfSheet j)
      ((hrank i).trans (hrank j).symm))

/-- Below some level of the word the outermost position carries a given component, if that
component comes outermost somewhere. -/
lemma exists_level (hL : L.IsGeneric) (hs : D.IsProjectionVia L strand)
    (hout : ∀ i, ∃ s, hb.rank i s = 0 ∧ ¬ L.IsDoublePoint (i, s))
    {f : Fin (Fintype.card hb.Sheet) → Fin L.numComponents}
    (hs' : (hb.braidWord hs.isVisitPlacement).closureDiagram.IsProjectionVia L
      fun x => strand ((hb.letterEquiv hs.isVisitPlacement).symm x.1, x.2))
    (hf : (hb.braidWord hs.isVisitPlacement).LabelsPositions L
      (fun x => strand ((hb.letterEquiv hs.isVisitPlacement).symm x.1, x.2)) f)
    (i : Fin L.numComponents) (hN : 0 < Fintype.card hb.Sheet) :
    ∃ k ≤ (hb.braidWord hs.isVisitPlacement).length,
      f (BraidWord.topOf (hb.braidWord hs.isVisitPlacement) k ⟨0, hN⟩) = i := by
  classical
  have hV := hs.isVisitPlacement
  set w := hb.braidWord hV with hw
  set e := hb.letterEquiv hV with he
  by_cases hu : ∀ c, ¬ w.Touches c ⟨0, hN⟩
  · exact ⟨0, Nat.zero_le _, hb.component_eq_of_untouched hV hL hN hu hout _ _⟩
  obtain ⟨s, hr, hns⟩ := hout i
  push Not at hu
  have hne : ∀ {u : ℝ} {x : Fin w.length} {z : ℤ}, ¬ L.IsDoublePoint (i, u) →
      L.turns i u = L.crossingAngle strand (e.symm x) + z → hb.rank i u = 0 →
        ¬ w.Touches x ⟨0, hN⟩ := by
    intro u x z hd hz h0 hx
    have := hb.rank_ne_level hV hd hz
    rw [h0] at this
    rw [← e.apply_symm_apply x, hb.touches_letterEquiv hV] at hx
    simp only at hx
    omega
  obtain ⟨x₀, hx₀⟩ : ∃ x, (strand x).1 = i := by
    by_contra hcon
    push Not at hcon
    obtain ⟨c, hc⟩ := hu
    have hfree := hV.not_isDoublePoint_of_forall_ne hcon
    refine hne (z := 0) (hfree (hb.paramAt i (L.crossingAngle strand (e.symm c)))) (by
      simp [hb.turns_paramAt]) ?_ hc
    rw [← hr]
    exact hb.rank_eq_of_no_doublePoint isPreconnected_univ (fun u _ => hfree u) (mem_univ _)
      (mem_univ _)
  obtain ⟨y, δ, hδ, hy, ⟨k₀, hk₀⟩, hnone⟩ := hV.exists_first_visit hx₀ hns
  obtain ⟨hlev, hside⟩ := hb.level_eq_of_rank_eq_zero hV hL hr hδ hy hk₀ hnone
  set α : Fin w.length → ℝ := fun x => L.crossingAngle strand (e.symm x) with hα
  have hα01 : ∀ x, 0 ≤ α x ∧ α x < 1 := fun x => ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
  set φ := Int.fract (L.turns i s) with hφ
  set c' := e y.1 with hc'
  have hαc : α c' = L.crossingAngle strand y.1 := by simp [hα, hc']
  have hc0 : w.Touches c' ⟨0, hN⟩ := (hb.touches_letterEquiv hV _ _).2 (Or.inl hlev.symm)
  obtain ⟨-, l₁, hl₁⟩ := hb.turns_visit hV y
  set l := l₁ + k₀ * hb.winding i with hl
  have hend : L.turns i (s + δ) = α c' + l := by
    rw [hk₀, hb.turns_add_int, ← hy, hl₁, hαc, hl, hy]
    push_cast
    ring
  have hlt : L.turns i s < L.turns i (s + δ) := hb.turns_strictMono i (by linarith)
  have hbet : ∀ x, w.Touches x ⟨0, hN⟩ → ∀ z : ℤ,
      α x + z ∉ Ico (L.turns i s) (L.turns i (s + δ)) := fun x hx z hz => by
    have hmem : hb.paramAt i (α x + z) ∈ Ico s (s + δ) := by
      constructor
      · exact (hb.turns_strictMono i).le_iff_le.1 (by rw [hb.turns_paramAt]; exact hz.1)
      · exact (hb.turns_strictMono i).lt_iff_lt.1 (by rw [hb.turns_paramAt]; exact hz.2)
    refine hne (hnone _ hmem) (z := z) (by rw [hb.turns_paramAt]) ?_ hx
    rw [← hr]
    exact hb.rank_eq_of_no_doublePoint isPreconnected_Ico hnone hmem ⟨le_rfl, by linarith⟩
  have ha : L.turns i s = φ + (⌊L.turns i s⌋ : ℤ) := (Int.fract_add_floor _).symm
  set a₀ := ⌊L.turns i s⌋
  have hφ01 : 0 ≤ φ ∧ φ < 1 := ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
  have hupper : ∀ x, w.Touches x ⟨0, hN⟩ →
      (φ ≤ α x → α c' + l ≤ α x + a₀) ∧ (α x < φ → α c' + l ≤ α x + a₀ + 1) := fun x hx => by
    constructor <;> intro hx' <;> by_contra hcon <;> push Not at hcon
    · exact hbet x hx a₀ ⟨by linarith, by linarith⟩
    · exact hbet x hx (a₀ + 1) ⟨by push_cast; linarith [(hα01 x).1, hφ01.2],
        by push_cast; linarith⟩
  set k := (Finset.univ.filter fun x => α x < φ).card with hk
  have hk_iff : ∀ x : Fin w.length, (x : ℕ) < k ↔ α x < φ := by
    intro x
    have hmono : Monotone α := hb.monotone_angle hV
    constructor
    · intro hx
      by_contra hcon
      have : k ≤ x := by
        rw [hk, ← Fin.card_Iio x]
        refine Finset.card_le_card fun z hz => Finset.mem_Iio.2 ?_
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz
        by_contra hzx
        exact hcon (lt_of_le_of_lt (hmono (not_lt.1 hzx)) hz)
      omega
    · intro hx
      have : (x : ℕ) + 1 ≤ k := by
        rw [hk, ← Fin.card_Iic x]
        refine Finset.card_le_card fun z hz => ?_
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact lt_of_le_of_lt (hmono (Finset.mem_Iic.1 hz)) hx
      omega
  have hkle : k ≤ w.length := (Finset.card_le_univ _).trans_eq (Fintype.card_fin _)
  refine ⟨k, hkle, ?_⟩
  have hlab : f (BraidWord.topOf w c' ⟨0, hN⟩) = i := by
    have h := hf.component_eq_slotTop hs' (BraidWord.slotOf w c' false ⟨0, hN⟩)
    rw [BraidWord.slotTop_slotOf hc0] at h
    simp only [Bool.false_eq_true, if_false, Nat.add_zero] at h
    rw [← h]
    have hin : BraidWord.slotOf w c' false ⟨0, hN⟩ = (c', w.closureDiagram.inSlot c' y.2) := by
      have hg := hb.get_letterEquiv hV y.1
      have hne0 : decide ((⟨0, hN⟩ : Fin (Fintype.card hb.Sheet)) =
          BraidGroup.right (w.get c').1) = false := by
        simp [BraidGroup.right, Fin.ext_iff]
      refine Prod.ext rfl ?_
      show BraidWord.slotAt (w.get c').2 false _ = w.closureDiagram.inSlot c' y.2
      rw [hne0]
      have hposc : w.closureDiagram.isPositive c' = D.isPositive y.1 := hg.2
      have hget : (w.get c').2 = D.isPositive y.1 := hg.2
      simp only [LinkDiagram.inSlot, hposc, hget]
      revert hside
      cases D.isPositive y.1 <;> cases y.2 <;> simp [BraidWord.slotAt]
    rw [hin]
    refine (BraidWord.component_inSlot c' y.2).trans ?_
    show (strand (e.symm c', y.2)).1 = i
    rw [hc', Equiv.symm_apply_apply]
    exact hy
  have heqc : ∀ x, w.Touches x ⟨0, hN⟩ → α x = α c' → x = c' := fun x hx h =>
    hb.eq_of_touches hV hL hx hc0 h
  by_cases hex : ∃ x : Fin w.length, k ≤ x ∧ w.Touches x ⟨0, hN⟩
  · obtain ⟨d, hd, hmin⟩ := (Finset.univ.filter fun x : Fin w.length =>
      k ≤ (x : ℕ) ∧ w.Touches x ⟨0, hN⟩).exists_min_image id (by
        obtain ⟨x, hx⟩ := hex
        exact ⟨x, by simp [hx]⟩)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hd hmin
    have hdφ : φ ≤ α d := not_lt.1 fun h => absurd ((hk_iff d).2 h) (by omega)
    have hle := (hupper d hd.2).1 hdφ
    have hcφ : φ ≤ α c' := by
      by_contra hcon
      push Not at hcon
      have h1 : (a₀ : ℝ) < l := by linarith
      have : a₀ + 1 ≤ l := by exact_mod_cast h1
      have : (a₀ : ℝ) + 1 ≤ l := by exact_mod_cast this
      linarith [(hα01 d).2, (hα01 c').1]
    have hl0 : a₀ ≤ l := by
      have h1 : (a₀ : ℝ) < l + 1 := by linarith [(hα01 c').2, hφ01.1]
      have : a₀ < l + 1 := by exact_mod_cast h1
      omega
    have hl0' : (a₀ : ℝ) ≤ l := by exact_mod_cast hl0
    have hck : k ≤ (c' : ℕ) := not_lt.1 fun h => absurd ((hk_iff c').1 h) (not_lt.2 hcφ)
    have hdc : d ≤ c' := hmin c' ⟨hck, hc0⟩
    have h₂ : α d ≤ α c' := hb.monotone_angle hV hdc
    obtain rfl := heqc d hd.2 (by linarith)
    rw [← hlab, BraidWord.topOf_eq_of_untouched hd.1 (c'.isLt.le) _ fun x h₁ h₂ hx =>
      absurd (hmin x ⟨h₁, hx⟩) (by simp [Fin.lt_def, h₂])]
  · push Not at hex
    have hcφ : α c' < φ := (hk_iff c').1 (not_le.1 fun h => hex c' h hc0)
    obtain ⟨d, hd⟩ := BraidWord.exists_isFirst ⟨c', hc0⟩
    have hdφ : α d < φ := (hk_iff d).1 (not_le.1 fun h => hex d h hd.1)
    have hle := (hupper d hd.1).2 hdφ
    have h1 : (a₀ : ℝ) < l := by linarith
    have : a₀ + 1 ≤ l := by exact_mod_cast h1
    have hl1 : (a₀ : ℝ) + 1 ≤ l := by exact_mod_cast this
    have hdc : d ≤ c' := not_lt.1 fun h => hd.2 c' h hc0
    have h₂ : α d ≤ α c' := hb.monotone_angle hV hdc
    obtain rfl := heqc d hd.1 (by linarith)
    rw [hd.topOf_eq] at hlab
    rw [← hlab, ← BraidWord.topOf_eq_of_untouched hkle le_rfl ⟨0, hN⟩ fun x h₁ _ => hex x h₁,
      BraidWord.topOf_length]
    exact (hf.apply_eq_iff hs' _ _).2 (Equiv.Perm.sameCycle_apply_left.2 (.refl _ _))

end Link.IsBraided

open BraidWord BraidGroup in
/-- A framed link is the plain closure, with the blackboard framing, of a bottom tangle with one
component for each of its components. -/
theorem SpatialFramedLink.exists_bottomTangle (F : SpatialFramedLink) :
    ∃ (n : ℕ) (T : BottomTangleDiagram n),
      (T.framedClosure 0).linkDiagram.toUnorientedDiagram.RepresentsFramed F := by
  classical
  obtain ⟨L₀, hL₀, hb₀⟩ := F.toLink.exists_isIsotopic_isBraided
  obtain ⟨G, rfl, hFG⟩ := F.exists_isIsotopic_toLink_eq hL₀
  obtain ⟨M₀, hM₀b, hM₀g, hGM⟩ := BraidTwist.exists_isIsotopic_blackboard hb₀
  obtain ⟨M, hb, hg, hout, hMM⟩ := hM₀b.exists_outerPoints hM₀g
  obtain ⟨D, -, strand, hs⟩ := hg.exists_isProjectionOf
  have hV := hs.isVisitPlacement
  have hs' := hs.reindex (D' := (hb.braidWord hV).closureDiagram)
    (hs.2.2.2.2.trans (hb.card_untouched hV hg).symm) (hb.letterEquiv hV)
    (fun c => (hb.get_letterEquiv hV c).2) (hb.map_edge_letterEquiv hg hs)
  obtain ⟨f, hf⟩ := exists_labelsPositions hs'
  have hout' : ∀ i, ∃ s, hb.rank i s = 0 ∧ ¬ M.IsDoublePoint (i, s) := fun i =>
    let ⟨s, h⟩ := hout i
    ⟨s, hb.rank_eq_zero_of_isOuterPoint h, h.not_isDoublePoint⟩
  have hN : ∀ i : Fin M.numComponents, 0 < Fintype.card hb.Sheet := fun i =>
    Fintype.card_pos_iff.2 ⟨hb.selfSheet i⟩
  choose k hk hki using fun i => hb.exists_level hg hs hout' hs' hf i (hN i)
  set σ := Tuple.sort k
  have hinj : Function.Injective k := fun i j h => by
    rw [← hki i, ← hki j, h]
  obtain ⟨T, hT⟩ := exists_bottomTangle_isIso (hb.braidWord hV) (k ∘ σ)
    ((Tuple.monotone_sort k).strictMono_of_injective (hinj.comp σ.injective)) (fun r => hk _)
    (fun r => topOf (hb.braidWord hV) (k (σ r)) ⟨0, hN (σ r)⟩) (fun r => ⟨hN (σ r), rfl⟩)
    (fun p => σ.symm (f p))
    (fun p q => σ.symm.injective.eq_iff.trans (hf.apply_eq_iff hs' p q))
    fun r => (congrArg σ.symm (hki (σ r))).trans (σ.symm_apply_apply r)
  refine ⟨_, T, ?_⟩
  have hD : LinkDiagram.RepresentsFramed _ (M.blackboard hg.immersed) :=
    ⟨M, ⟨hg, _, hs'⟩, SpatialFramedLink.isIsotopic_refl _⟩
  exact UnorientedDiagram.RepresentsFramed.of_linkDiagram
    ((LinkDiagram.RepresentsFramed.of_isIso hD hT.symm).of_isIsotopic
      (((hFG.trans hGM).trans hMM).symm)) (UnorientedDiagram.isIso_refl _)

end Canon
