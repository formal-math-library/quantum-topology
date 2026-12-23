import Canon.Other.Proofs.Lemmas.Knot.Cobordism.Fine.RestingCrossings
import Canon.Other.Proofs.Lemmas.Knot.Drawing.Edges
import Canon.Other.Proofs.Lemmas.Knot.Drawing.Numbering
import Canon.Other.Proofs.Lemmas.Knot.Drawing.Side
import Canon.Other.Proofs.Lemmas.Knot.Reidemeister.CuspEvent
import Canon.Other.Proofs.LinkHomology.Khovanov.Movie

/-!
# A cusp as a first move over a disc

A moving link with a cusp over a small disc, which rests outside it, makes a first Reidemeister
move over the disc: just before and just after, one of the two drawings has one more crossing, the
last, at which a loop drawn over the disc starts.

## Main definitions

* `LinkDiagram.Drawing.IsLoopBetween`.

## Main results

* `CurveFamily.IsCuspAt.eventually_notMem_roundDisc`: the other crossings lie off small discs;
* `CurveFamily.IsCuspAt.exists_drawn_move`.
-/

noncomputable section

open Set Filter Topology
open scoped ContDiff

namespace Canon

/-- The edge at the slot `x` is a loop between the parameters `u` and `v` of the component `i`:
these visit its crossing, and the parameters between lie on it. -/
def LinkDiagram.Drawing.IsLoopBetween {D : LinkDiagram} {L : Link} (V : D.Drawing L)
    (x : Fin D.numCrossings × Fin 4) (i : Fin L.numComponents) (u v : ℝ) : Prop :=
  (∃ b, SameParam (V.strand (x.1, b)) (i, u) ∧ SameParam (V.strand (x.1, !b)) (i, v)) ∧
    ∀ t ∈ Ioo u v, V.LiesOn (.inl x) (i, t)

namespace CurveFamily

open LinkHomology

variable {F : CurveFamily} {τ₀ : ℝ}

/-- Every meeting of a time with listed crossings is over the place of one of them. -/
private theorem exists_place {C : Type*} {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1)
    {P : C × Bool → Fin F.numComponents × ℝ} (hP : (F.link hτ).IsCrossingList P)
    {p q : Fin F.numComponents × ℝ} (hpq : F.IsMeeting τ p q) :
    ∃ c, F.plane p.1 (τ, p.2) = F.plane (P (c, true)).1 (τ, (P (c, true)).2) := by
  rcases lt_or_gt_of_ne (height_ne_of_isMeeting hτ hpq) with hz | hz
  · obtain ⟨c, hc, -⟩ := hP.exists_of_meet q p ((link_shadow_eq_iff hτ q p).2 hpq.1.symm)
      ((link_height_lt_iff hτ p q).2 hz)
    exact ⟨c, hpq.1.trans (plane_eq_of_sameParam hc τ)⟩
  · obtain ⟨c, hc, -⟩ := hP.exists_of_meet p q ((link_shadow_eq_iff hτ p q).2 hpq.1)
      ((link_height_lt_iff hτ q p).2 hz)
    exact ⟨c, plane_eq_of_sameParam hc τ⟩

/-- At the time of a cusp all crossings lie outside every small disc about its place. -/
theorem IsCuspAt.eventually_notMem_roundDisc (hτ₀ : τ₀ ∈ Ioo (0 : ℝ) 1)
    {x : Fin F.numComponents × ℝ} (h : F.IsCuspAt τ₀ x) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ p q, F.IsMeeting τ₀ p q →
      F.plane p.1 (τ₀, p.2) ∉ roundDisc (F.plane x.1 (τ₀, x.2)) r := by
  obtain ⟨C, _, P, κ, -, -, -, hplace, hev⟩ := h.exists_lists hτ₀ one_pos
  have hI := Ioo_subset_Icc_self hτ₀
  obtain ⟨-, hlist, -⟩ := hev.self_of_nhds hI
  filter_upwards [eventually_all.2 fun c =>
    Canon.eventually_notMem_roundDisc (hplace (c, true))] with r hr p q hpq
  obtain ⟨c, hc⟩ := exists_place hI (hlist (by simp)) hpq
  exact hc ▸ hr c

/-- The free circles of a link before a loop is put on a component can be numbered as those after,
followed by that component if it was free. -/
private theorem exists_numbering {n m' : ℕ} {A B : Fin n → Prop} (i₀ : Fin n)
    (hB : ∀ i, B i ↔ A i ∧ i ≠ i₀) (τ : Fin m' ≃ {i // B i}) :
    ∃ (m : ℕ) (σ : Fin m ≃ {i // A i}), ∀ k : Fin m,
      if h : (k : ℕ) < m' then (σ k).1 = (τ ⟨k, h⟩).1 else (σ k).1 = i₀ := by
  classical
  by_cases hA : A i₀
  · let e : Option {i // B i} ≃ {i // A i} :=
      { toFun := fun o => o.elim ⟨i₀, hA⟩ fun i => ⟨i.1, ((hB _).1 i.2).1⟩
        invFun := fun i => if h : i.1 = i₀ then none else some ⟨i.1, (hB _).2 ⟨i.2, h⟩⟩
        left_inv := by
          rintro (_ | ⟨i, hi⟩)
          · simp
          · simp [((hB i).1 hi).2]
        right_inv := by
          rintro ⟨i, hi⟩
          dsimp only
          split_ifs with h
          · simp [h]
          · rfl }
    refine ⟨m' + 1, (finSuccEquivLast.trans (Equiv.optionCongr τ)).trans e, fun k => ?_⟩
    refine Fin.lastCases ?_ (fun j => ?_) k
    · rw [dif_neg (by simp)]
      simp [e]
    · rw [dif_pos (by simp)]
      simp [e]
  · refine ⟨m', τ.trans (Equiv.subtypeEquivRight fun i => (hB i).trans
      ⟨And.left, fun h => ⟨h, fun e => hA (e ▸ h)⟩⟩), fun k => ?_⟩
    rw [dif_pos k.2]
    rfl

/-- Two times of a moving link, one with a loop over `U` and one without, with everything else at
rest outside `U`, have drawings that differ by a first move over `U`. -/
private theorem exists_drawn_move_one {C : Type} [Fintype C] {σ τ : ℝ} (hσ : σ ∈ Icc (0 : ℝ) 1)
    (hτ : τ ∈ Icc (0 : ℝ) 1) (hgσ : (F.link hσ).IsGeneric) (hgτ : (F.link hτ).IsGeneric)
    {U : Set (ℝ × ℝ)} {P : C × Bool → Fin F.numComponents × ℝ}
    {Q : Option C × Bool → Fin F.numComponents × ℝ} (hP : (F.link hσ).IsCrossingList P)
    (hQ : (F.link hτ).IsCrossingList Q) (hcomp : ∀ y, (Q (Prod.map some id y)).1 = (P y).1)
    (hfloor : ∀ y z, (P y).1 = (P z).1 → y ≠ z → ⌊(P z).2 - (P y).2⌋ =
      ⌊(Q (Prod.map some id z)).2 - (Q (Prod.map some id y)).2⌋)
    (hsign : ∀ c, 0 < F.cross σ (P (c, true)) (P (c, false)) ↔
      0 < F.cross τ (Q (some c, true)) (Q (some c, false)))
    (hplace : ∀ c, F.plane (Q (some c, true)).1 (τ, (Q (some c, true)).2) =
        F.plane (P (c, true)).1 (σ, (P (c, true)).2) ∧
      F.plane (P (c, true)).1 (σ, (P (c, true)).2) ∉ closure U)
    {b : Bool} {i₀ : Fin F.numComponents} {u v : ℝ} (hb : Q (none, b) = (i₀, u))
    (hb' : Q (none, !b) = (i₀, v)) (huv : u < v) (hvu : v < u + 1)
    (hgap : ∀ y, (Q (Prod.map some id y)).1 = i₀ →
      circleGap u v < circleGap u (Q (Prod.map some id y)).2)
    (hwin : ∀ t ∈ Icc u v, F.plane i₀ (τ, t) ∈ U)
    {w w' : ℝ} (hwu : w < u) (hvw : v - 1 ≤ w) (hvw' : v < w') (hwu' : w' ≤ u + 1)
    (hw : F.plane i₀ (τ, w) ∉ closure U) (hw' : F.plane i₀ (τ, w') ∉ closure U)
    (himg : (F.link hσ).image \ cylinderOver U = (F.link hτ).image \ cylinderOver U)
    (hout : ∀ i, ∃ t t', (F.link hσ).shadow i t ∉ U ∧ (F.link hτ).shadow i t' ∉ U ∧
      (F.link hσ).curve i t = (F.link hτ).curve i t') :
    ∃ (D D' : LinkDiagram) (V : D.Drawing (F.link hσ)) (V' : D'.Drawing (F.link hτ))
      (M : ReidemeisterOneData D D'), (ReidemeisterMove.one M).IsDrawnOver V V' U ∧
        V'.IsLoopBetween (M.crossing, M.s) i₀ u v := by
  classical
  obtain ⟨n, ⟨e⟩⟩ : ∃ n, Nonempty (Fin n ≃ C) := ⟨_, ⟨(Fintype.equivFin C).symm⟩⟩
  obtain ⟨m', ⟨τQ⟩⟩ : ∃ m', Nonempty (Fin m' ≃
      {i : Fin (F.link hτ).numComponents // ∀ y, (Q y).1 ≠ i}) :=
    ⟨_, ⟨(Finite.equivFin _).symm⟩⟩
  obtain ⟨D', V', hn', rfl, hV', hfree'⟩ := LinkDiagram.exists_numberedDrawing hgτ hQ
    (finSuccEquivLast.trans (Equiv.optionCongr e)) τQ
  have hB : ∀ i, (∀ y, (Q y).1 ≠ i) ↔ (∀ y, (P y).1 ≠ i) ∧ i ≠ i₀ := fun i => by
    refine ⟨fun h => ⟨fun y => hcomp y ▸ h (Prod.map some id y), fun e' => h (none, b) ?_⟩, ?_⟩
    · rw [hb, e']
    · rintro ⟨h, hi⟩ ⟨_ | c, β⟩
      · rcases Bool.eq_or_eq_not β b with rfl | rfl
        exacts [by rw [hb]; exact hi.symm, by rw [hb']; exact hi.symm]
      · rw [show (Q (some c, β)).1 = (P (c, β)).1 from hcomp (c, β)]
        exact h _
  obtain ⟨m, τP, hτP⟩ := exists_numbering (A := fun i => ∀ y, (P y).1 ≠ i) i₀ hB τQ
  obtain ⟨D, V, rfl, rfl, hV, hfree⟩ := LinkDiagram.exists_numberedDrawing hgσ hP e τP
  -- the numbering of the crossings after the loop is put on
  let eQ : Fin D'.numCrossings ≃ Option C :=
    (finCongr hn').trans (finSuccEquivLast.trans (Equiv.optionCongr e))
  set a : Fin D'.numCrossings := Fin.cast hn'.symm (Fin.last _) with ha
  have ha' : eQ a = none := by simp [eQ, ha]
  have hold : ∀ c : Fin D.numCrossings, eQ (Fin.cast hn'.symm c.castSucc) = some (e c) :=
    fun c => by simp [eQ]
  have hVQ : ∀ y, SameParam (V'.strand y) (Q (eQ y.1, y.2)) := fun y => hV' y
  have hVP : ∀ y, SameParam (V.strand y) (P (e y.1, y.2)) := fun y => hV y
  have hu : SameParam (V'.strand (a, b)) (i₀, u) := by
    have h := hVQ (a, b)
    rw [ha', hb] at h
    exact h
  have hv : SameParam (V'.strand (a, !b)) (i₀, v) := by
    have h := hVQ (a, !b)
    rw [ha', hb'] at h
    exact h
  -- the only double points on the loop are its ends
  have hlisted : ∀ (i : Fin F.numComponents) (t : ℝ), (F.link hτ).IsDoublePoint (i, t) →
      ∃ y, SameParam (Q y) (i, t) := fun i t hd => by
    obtain ⟨y, hy⟩ := V'.exists_sameParam_strand hd
    exact ⟨_, (hVQ y).symm.trans hy⟩
  have hnone : ∀ t ∈ Ioo u v, ¬ (F.link hτ).IsDoublePoint (i₀, t) := fun t ht hd => by
    obtain ⟨⟨_ | c, β⟩, hy₁, k, hk⟩ := hlisted i₀ t hd
    · have hend : ∀ w : ℝ, t = w + k → w = u ∨ w = v → False := fun w hw hw' => by
        have h₁ : ((-1 : ℤ) : ℝ) < k := by
          push_cast
          rcases hw' with rfl | rfl <;> linarith [ht.1, ht.2]
        have h₂ : (k : ℝ) < ((1 : ℤ) : ℝ) := by
          push_cast
          rcases hw' with rfl | rfl <;> linarith [ht.1, ht.2]
        rw [Int.cast_lt] at h₁ h₂
        obtain rfl : k = 0 := by omega
        rcases hw' with rfl | rfl <;> simp at hw <;> linarith [ht.1, ht.2]
      rcases Bool.eq_or_eq_not β b with rfl | rfl
      · exact hend u (by simpa [hb] using hk) (.inl rfl)
      · exact hend v (by simpa [hb'] using hk) (.inr rfl)
    · have h := hgap (c, β) hy₁
      simp only at hk
      rw [circleGap_eq (d := v - u) (by linarith) (by linarith) ⟨0, by simp⟩,
        show circleGap u (Q (Prod.map some id (c, β))).2 = t - u from
          circleGap_eq (by linarith [ht.1]) (by linarith [ht.2]) ⟨k, by
            show u + (t - u) = (Q (some c, β)).2 + k
            linarith⟩] at h
      linarith [ht.2]
  obtain ⟨s, hkink, hbeyond, hloop, hs, hends⟩ := V'.exists_isKink_of_loop hu hv huv hnone
  have hlies : ∀ t ∈ Ioo u v, V'.LiesOn (.inl (a, s)) (i₀, t) := fun t ht => by
    have h₀ : V'.LiesOn (.inl (a, D'.outSlot a b)) (i₀, t) := by
      obtain ⟨hu₁, k, hk⟩ := hu
      simp only at hu₁ hk
      refine V'.liesOn_outSlot.2 ⟨hu₁.symm, t - u, by linarith [ht.1], ⟨k, ?_⟩,
        fun ε hε hd => hnone (u + ε) ⟨by linarith [hε.1], by linarith [hε.2, ht.2]⟩ ?_⟩
      · show t = _
        linarith
      · rw [show u + ε = (V'.strand (a, b)).2 + ε + k by linarith]
        exact ((F.link hτ).isDoublePoint_iff_of_eq_add_int _ _ k).2 hd
    rcases hs with rfl | rfl
    exacts [h₀, hends ▸ V'.liesOn_edge h₀]
  -- erasing the loop
  have hpos : ∀ c, D.isPositive c = D'.isPositive (eQ.symm (some (e c))) := fun c => by
    have h₁ := V.positive c
    have h₂ := V'.positive (eQ.symm (some (e c)))
    rw [← (F.link hσ).deriv_shadow_eq_of_sameParam (hVP (c, true)),
      ← (F.link hσ).deriv_shadow_eq_of_sameParam (hVP (c, false)), deriv_link_shadow,
      deriv_link_shadow] at h₁
    rw [← (F.link hτ).deriv_shadow_eq_of_sameParam (hVQ (_, true)),
      ← (F.link hτ).deriv_shadow_eq_of_sameParam (hVQ (_, false)), deriv_link_shadow,
      deriv_link_shadow, Equiv.apply_symm_apply] at h₂
    rw [Bool.eq_iff_iff, h₁, h₂]
    exact hsign (e c)
  have hsymm : ∀ c, eQ.symm (some (e c)) = Fin.cast hn'.symm c.castSucc := fun c =>
    eQ.symm_apply_eq.2 (hold c).symm
  obtain ⟨-, -, herase⟩ := LinkDiagram.exists_isKink_of_adjacent (Q := Q) (P := P) (e := eQ)
    (e' := e) (V'.followsOrder_numbered hQ eQ hVQ) (V.followsOrder_numbered hP e hVP)
    (fun y z => by rw [hcomp, hcomp]) hfloor hpos
    (by rw [V'.isProjectionOf.numComponents_eq, V.isProjectionOf.numComponents_eq]; rfl)
    (b := b) (by rw [hb, hb']) (fun y hy => by
      rw [hb, hb'] at *
      exact hgap y hy)
  simp only [hsymm, eQ.symm_apply_eq.2 ha'.symm] at herase
  let M : ReidemeisterOneData D D' :=
    ⟨hn'.symm, s, hkink, herase, fun c => by rw [hpos c, hsymm c]⟩
  have hedge : V'.EdgeInside (a, s) U := fun p hp => by
    obtain ⟨hp₁, k, hk⟩ := hloop p hp
    have h := hwin _ hk
    rw [F.plane_add_int] at h
    rw [congrFun (link_shadow hτ p.1) p.2, hp₁]
    exact h
  have hcP : ∀ c, V.crossingPoint c = F.plane (P (e c, true)).1 (σ, (P (e c, true)).2) :=
    fun c => by
      rw [LinkDiagram.Drawing.crossingPoint,
        ← (F.link hσ).shadow_eq_of_sameParam (hVP (c, true)), link_shadow]
  have hcQ : ∀ c, V'.crossingPoint c = F.plane (Q (eQ c, true)).1 (τ, (Q (eQ c, true)).2) :=
    fun c => by
      rw [LinkDiagram.Drawing.crossingPoint,
        ← (F.link hτ).shadow_eq_of_sameParam (hVQ (c, true)), link_shadow]
  refine ⟨D, D', V, V', M, ?_, ⟨b, hu, hv⟩, hlies⟩
  refine ⟨⟨fun c _ => ⟨?_, ?_, ?_⟩, fun c hc => absurd hc (Finset.notMem_empty c),
    fun c hc => ?_, fun k => ?_, himg⟩, fun y hy => absurd hy List.not_mem_nil, ?_,
    fun y hy => absurd (subset_closure hy) (hcP y.1 ▸ (hplace (e y.1)).2), fun y hy hin => ?_⟩
  · simp [ReidemeisterOneData.old, ReidemeisterOneData.crossing, (Fin.castSucc_lt_last c).ne]
  · exact hcP c ▸ (hplace (e c)).2
  · rw [hcP, hcQ, show M.old c = Fin.cast hn'.symm c.castSucc from rfl, hold]
    exact (hplace (e c)).1
  · obtain rfl : c = a := Finset.mem_singleton.1 hc
    rw [hcQ, ha']
    cases b
    · rw [show Q (none, true) = (i₀, v) from hb']
      exact hwin v (right_mem_Icc.2 huv.le)
    · rw [hb]
      exact hwin u (left_mem_Icc.2 huv.le)
  · obtain ⟨t, t', ht, ht', htt'⟩ := hout (V.freeCircle k).1
    refine ⟨((V.freeCircle k).1, t), ((V.freeCircle k).1, t'), rfl, ?_, ht, htt'⟩
    have hτk := hτP (Fin.cast rfl k)
    simp only [kinkPoint]
    split_ifs with hlt
    · rw [dif_pos (show ((Fin.cast rfl k : Fin D.numFreeCircles) : ℕ) < _ from hlt)] at hτk
      exact (hfree k).trans (hτk.trans (hfree' ⟨k, hlt⟩).symm)
    · rw [dif_neg (show ¬((Fin.cast rfl k : Fin D.numFreeCircles) : ℕ) < _ from hlt)] at hτk
      have hk : (V.freeCircle k).1 = i₀ := (hfree k).trans hτk
      have honly : ∀ w, (F.link hτ).IsDoublePoint (i₀, w) → ∃ j : ℤ, w = u + j ∨ w = v + j :=
        fun w hd => by
          obtain ⟨⟨_ | c, β⟩, hy₁, j, hj⟩ := hlisted i₀ w hd
          · rcases Bool.eq_or_eq_not β b with rfl | rfl
            · exact ⟨j, .inl (by simpa [hb] using hj)⟩
            · exact ⟨j, .inr (by simpa [hb'] using hj)⟩
          · refine absurd ?_ ((V.freeCircle k).2 (e.symm c, β))
            rw [(hVP (e.symm c, β)).1, e.apply_symm_apply, ← hcomp (c, β), hk]
            exact hy₁
      have houtside : ∀ j : ℤ, t' + j ∉ Icc u v := fun j hj => by
        have h := hwin _ hj
        rw [F.plane_add_int] at h
        rw [congrFun (link_shadow hτ (V.freeCircle k).1) t', hk] at ht'
        exact ht' h
      obtain ⟨h₁, h₂⟩ := V'.liesOn_beyond hu hv honly houtside huv.le
      rw [hk]
      rcases hbeyond with hs | hs
      · exact (congrArg Sum.inl hs).symm ▸ h₁
      · exact (congrArg Sum.inl hs).symm ▸ h₂
  · intro y hy
    obtain rfl : y = (a, s) := List.mem_singleton.1 hy
    exact hedge
  · -- the other edges at the new crossing leave the disc
    obtain ⟨c, q⟩ := y
    obtain rfl : c = a := by
      by_contra hca
      obtain ⟨c', hc'⟩ : ∃ c', eQ c = some c' :=
        Option.ne_none_iff_exists'.1 fun h => hca (eQ.injective (h.trans ha'.symm))
      refine absurd (subset_closure hy) ?_
      rw [hcQ, hc', (hplace c').1]
      exact (hplace c').2
    have hdouble : ∀ t, (∀ j : ℤ, t ≠ u + j ∧ t ≠ v + j) → (F.link hτ).IsDoublePoint (i₀, t) →
        (F.link hτ).shadow i₀ t ∉ closure U := fun t ht hd => by
      obtain ⟨⟨_ | c', β⟩, hy'⟩ := hlisted i₀ t hd
      · obtain ⟨-, j, hj⟩ := hy'
        rcases Bool.eq_or_eq_not β b with rfl | rfl
        · exact absurd (by simpa [hb] using hj) (ht j).1
        · exact absurd (by simpa [hb'] using hj) (ht j).2
      · have hpl := congrArg (· ∉ closure U)
          ((F.link hτ).shadow_eq_of_sameParam hy')
        refine hpl.mpr ?_
        rw [congrFun (link_shadow hτ _) _]
        cases β
        · rw [← show F.plane (Q (some c', true)).1 (τ, (Q (some c', true)).2) =
            F.plane (Q (some c', false)).1 (τ, (Q (some c', false)).2) from
              (congrFun (link_shadow hτ _) _).symm.trans ((hQ.shadow_eq (some c')).trans
                (congrFun (link_shadow hτ _) _)), (hplace c').1]
          exact (hplace c').2
        · rw [(hplace c').1]
          exact (hplace c').2
    have hnot : ∀ t, v - 1 < t → t < u ∨ v < t → t < u + 1 →
        ∀ j : ℤ, t ≠ u + j ∧ t ≠ v + j := fun t h₁ h₂ h₃ j => by
      have key : ∀ z : ℝ, z = u ∨ z = v → t ≠ z + j := fun z hz htj => by
        have hlo : ((-1 : ℤ) : ℝ) < j := by
          push_cast
          rcases hz with rfl | rfl <;> linarith
        have hhi : (j : ℝ) < ((1 : ℤ) : ℝ) := by
          push_cast
          rcases hz with rfl | rfl <;> linarith
        rw [Int.cast_lt] at hlo hhi
        obtain rfl : j = 0 := by omega
        rcases hz with rfl | rfl <;> rcases h₂ with h₂ | h₂ <;> simp at htj <;> linarith
      exact ⟨key u (.inl rfl), key v (.inr rfl)⟩
    have hbefore : ¬ V'.EdgeInside (a, D'.inSlot a b) (closure U) := by
      have h := V'.not_edgeInside_sideSlot (a, b) hu hwu.ne' isClosed_closure
        ((congrFun (link_shadow hτ i₀) w).symm ▸ hw) fun t ht =>
          hdouble t (by
            rw [uIoo_of_gt hwu] at ht
            exact hnot t (hvw.trans_lt ht.1) (.inl ht.2) (by linarith [ht.2]))
      simpa [LinkDiagram.sideSlot, hwu.not_gt] using h
    have hafter : ¬ V'.EdgeInside (a, D'.outSlot a (!b)) (closure U) := by
      have h := V'.not_edgeInside_sideSlot (a, !b) hv hvw'.ne isClosed_closure
        ((congrFun (link_shadow hτ i₀) w').symm ▸ hw') fun t ht =>
          hdouble t (by
            rw [uIoo_of_lt hvw'] at ht
            exact hnot t (by linarith [ht.1]) (.inr ht.1) (ht.2.trans_le hwu'))
      simpa [LinkDiagram.sideSlot, hvw'] using h
    have hmem : ∀ z, z = (a, D'.outSlot a b) ∨ z = (a, D'.inSlot a (!b)) →
        z ∈ [(a, s)] ∨ D'.edge z ∈ [(a, s)] := by
      simp only [List.mem_singleton]
      rintro z (rfl | rfl) <;> rcases hs with rfl | rfl
      exacts [.inl rfl, .inr hends, .inr (hends ▸ D'.edge_edge _), .inl rfl]
    have hfour : ∀ q : Fin 4, q = D'.outSlot a b ∨ q = D'.inSlot a (!b) ∨
        q = D'.inSlot a b ∨ q = D'.outSlot a (!b) := by
      unfold LinkDiagram.inSlot LinkDiagram.outSlot
      cases b <;> cases D'.isPositive a <;> decide
    rcases hfour q with rfl | rfl | rfl | rfl
    exacts [hmem _ (.inl rfl), hmem _ (.inr rfl), absurd hin hbefore, absurd hin hafter]

/-- A moving link with a cusp over the centre of a disc, whose other crossings then lie outside
and whose links rest outside the disc, makes a first Reidemeister move over the disc, if its
strand is outside at two parameters before and after the cusp, less than half a period away. The
loop lies as close to the cusp as wished. -/
theorem IsCuspAt.exists_drawn_move (hτ₀ : τ₀ ∈ Ioo (0 : ℝ) 1) {x : Fin F.numComponents × ℝ}
    (h : F.IsCuspAt τ₀ x) {U : Set (ℝ × ℝ)} (hU : IsOpen U) (hx : F.plane x.1 (τ₀, x.2) ∈ U)
    (hplaces : ∀ p q, F.IsMeeting τ₀ p q → F.plane p.1 (τ₀, p.2) ∉ closure U)
    (hout : ∀ i, ∃ t, F.plane i (τ₀, t) ∉ closure U)
    {ρ : ℝ} (hρ : 0 < ρ) (hρ4 : ρ ≤ 1 / 4)
    (hends : F.plane x.1 (τ₀, x.2 - ρ) ∉ closure U ∧ F.plane x.1 (τ₀, x.2 + ρ) ∉ closure U)
    (hrest : ∀ᶠ τ in 𝓝 τ₀, ∀ hτ : τ ∈ Icc (0 : ℝ) 1, (F.link hτ).image \ cylinderOver U =
      (F.link (Ioo_subset_Icc_self hτ₀)).image \ cylinderOver U) :
    ∀ δ > 0, ∃ (s s' : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) (hs' : s' ∈ Icc (0 : ℝ) 1)
      (D D' : LinkDiagram) (V : D.Drawing (F.link hs)) (V' : D'.Drawing (F.link hs')),
      τ₀ - δ < s ∧ s < τ₀ ∧ τ₀ < s' ∧ s' < τ₀ + δ ∧
        ((∃ (M : ReidemeisterOneData D D') (u v : ℝ), (ReidemeisterMove.one M).IsDrawnOver V V' U ∧
            x.2 - δ ≤ u ∧ u < v ∧ v ≤ x.2 + δ ∧ V'.IsLoopBetween (M.crossing, M.s) x.1 u v) ∨
          ∃ (M : ReidemeisterOneData D' D) (u v : ℝ), (ReidemeisterMove.one M).IsDrawnOver V' V U ∧
            x.2 - δ ≤ u ∧ u < v ∧ v ≤ x.2 + δ ∧
              V.IsLoopBetween (M.crossing, M.s) x.1 u v) := by
  intro δ hδ
  have hI := Ioo_subset_Icc_self hτ₀
  -- a window round the cusp whose projection stays over `U`
  obtain ⟨ρ₁, hρ₁, hρU⟩ := Metric.eventually_nhds_iff.1
    ((F.contDiff_plane x.1).continuous.continuousAt.eventually (hU.mem_nhds hx))
  obtain ⟨C, _, P, κ, htrack, hκ, hinjP, -, hlists⟩ :=
    h.exists_lists hτ₀ (lt_min (lt_min (half_pos hρ₁) (half_pos hρ)) hδ)
  have hPout : ∀ c, F.plane (P τ₀ (c, true)).1 (τ₀, (P τ₀ (c, true)).2) ∉ closure U := fun c =>
    hplaces _ (P τ₀ (c, false)) ⟨(htrack.meet c).self_of_nhds,
      fun hs => by simpa using hinjP _ _ hs⟩
  choose w hw using hout
  have hP₀ := (hlists.self_of_nhds hI).2.1 (by simp)
  have hendsev : ∀ {t}, F.plane x.1 (τ₀, t) ∉ closure U →
      ∀ᶠ τ in 𝓝 τ₀, F.plane x.1 (τ, t) ∉ closure U := fun {t} ht =>
    ((F.contDiff_plane x.1).continuous.comp (continuous_id.prodMk continuous_const)
      ).continuousAt.eventually (isClosed_closure.isOpen_compl.mem_nhds ht)
  obtain ⟨η, hη, hG⟩ := Metric.eventually_nhds_iff_ball.1 (htrack.eventually_crossing.and
    (htrack.eventually_floor_eq.and (hlists.and (hrest.and
      ((eventually_all.2 fun c => htrack.eventually_plane_eq_of_resting isClosed_closure
          subset_closure hrest (fun p q hm _ => exists_place hI hP₀ hm) (hPout c)).and
        ((eventually_all.2 fun i => eventually_exists_curve_eq_of_resting hrest
            fun hc => hw i (subset_closure hc)).and
          ((isOpen_Ioo.eventually_mem hτ₀ : ∀ᶠ τ in 𝓝 τ₀, τ ∈ Ioo (0 : ℝ) 1).and
            ((show ∀ᶠ τ in 𝓝 τ₀, τ ∈ Metric.ball τ₀ ρ₁ from Metric.ball_mem_nhds τ₀ hρ₁).and
              ((hendsev hends.1).and (hendsev hends.2))))))))))
  set ε := min η δ / 2 with hεdef
  have hεpos : 0 < ε := by positivity
  have hεη : ε < η ∧ ε < δ := by
    have h₀ : 0 < min η δ := by positivity
    have h₁ := min_le_left η δ
    have h₂ := min_le_right η δ
    constructor <;> linarith
  have hball : ∀ t, |t - τ₀| = ε → t ∈ Metric.ball τ₀ η := fun t ht => by
    rw [Metric.mem_ball, Real.dist_eq, ht]
    exact hεη.1
  -- the time without a loop and the time with one
  have key : ∀ σ τ, |σ - τ₀| = ε → |τ - τ₀| = ε → 0 < κ * (σ - τ₀) → κ * (τ - τ₀) < 0 →
      ∃ (hσ : σ ∈ Icc (0 : ℝ) 1) (hτ : τ ∈ Icc (0 : ℝ) 1) (D D' : LinkDiagram)
        (V : D.Drawing (F.link hσ)) (V' : D'.Drawing (F.link hτ))
        (M : ReidemeisterOneData D D') (u v : ℝ), (ReidemeisterMove.one M).IsDrawnOver V V' U ∧
          x.2 - δ ≤ u ∧ u < v ∧ v ≤ x.2 + δ ∧ V'.IsLoopBetween (M.crossing, M.s) x.1 u v := by
    intro σ τ hσε hτε hσside hτside
    obtain ⟨hcrσ, hflσ, hlσ, hreσ, hplσ, houtσ, hσI, -⟩ := hG σ (hball σ hσε)
    obtain ⟨hcrτ, hflτ, hlτ, hreτ, hplτ, houtτ, hτI, hτρ, hlo, hhi⟩ := hG τ (hball τ hτε)
    have hσ' := Ioo_subset_Icc_self hσI
    have hτ' := Ioo_subset_Icc_self hτI
    obtain ⟨hgσ, hPσ, -⟩ := hlσ hσ'
    obtain ⟨hgτ, -, hloop⟩ := hlτ hτ'
    obtain ⟨Q, b, u, v, hQ, hQl, hb, hb', hxu, huv, hvx, hgap⟩ := hloop hτside
    have hρle₁ : min (min (ρ₁ / 2) (ρ / 2)) δ ≤ ρ₁ / 2 := (min_le_left _ _).trans (min_le_left _ _)
    have hρle₂ : min (min (ρ₁ / 2) (ρ / 2)) δ ≤ ρ / 2 := (min_le_left _ _).trans (min_le_right _ _)
    have hρle₃ : min (min (ρ₁ / 2) (ρ / 2)) δ ≤ δ := min_le_right _ _
    suffices hmove : ∃ (D D' : LinkDiagram) (V : D.Drawing (F.link hσ'))
        (V' : D'.Drawing (F.link hτ')) (M : ReidemeisterOneData D D'),
        (ReidemeisterMove.one M).IsDrawnOver V V' U ∧
          V'.IsLoopBetween (M.crossing, M.s) x.1 u v by
      obtain ⟨D, D', V, V', M, hM, hl⟩ := hmove
      exact ⟨hσ', hτ', D, D', V, V', M, u, v, hM, by linarith, huv, by linarith, hl⟩
    refine exists_drawn_move_one hσ' hτ' (hgσ fun e => by simp [e] at hσside)
      (hgτ fun e => by simp [e] at hτside) (hPσ hσside.le) hQl
      (fun y => by rw [show Q (Prod.map some id y) = P τ y from hQ y.1 y.2, htrack.comp τ,
        htrack.comp σ])
      (fun y z hyz hne => by
        rw [show Q (Prod.map some id y) = P τ y from hQ y.1 y.2,
          show Q (Prod.map some id z) = P τ z from hQ z.1 z.2]
        exact htrack.floor_eq hinjP hflσ hflτ hyz hne)
      (fun c => by
        rw [hQ, hQ]
        exact pos_iff_pos_of_mul_pos (hcrσ c).2.2 (hcrτ c).2.2)
      (fun c => by
        rw [hQ, hplσ c hσ', hplτ c hτ']
        exact ⟨rfl, hPout c⟩)
      hb hb' huv (by linarith) (fun y hy => by
        rw [show Q (Prod.map some id y) = P τ y from hQ y.1 y.2] at hy ⊢
        exact hgap y hy)
      (fun t ht => hρU ?_) (w := x.2 - ρ) (w' := x.2 + ρ) (by linarith) (by linarith)
      (by linarith) (by linarith) hlo hhi ((hreσ hσ').trans (hreτ hτ').symm) fun i => ?_
    · rw [Metric.mem_ball, Real.dist_eq] at hτρ
      rw [Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq]
      refine ⟨hτρ, ?_⟩
      rw [abs_lt]
      constructor <;> linarith [ht.1, ht.2]
    · obtain ⟨t, ht⟩ := houtσ i hσ'
      obtain ⟨t', ht'⟩ := houtτ i hτ'
      have hU' : (F.link hI).shadow i (w i) ∉ U := by
        rw [congrFun (link_shadow hI i) (w i)]
        exact fun hc => hw i (subset_closure hc)
      simp only [Link.shadow] at hU' ⊢
      exact ⟨t, t', by rwa [ht], by rwa [ht'], ht.trans ht'.symm⟩
  have hminus : |τ₀ - ε - τ₀| = ε := by rw [sub_sub_cancel_left, abs_neg, abs_of_pos hεpos]
  have hplus : |τ₀ + ε - τ₀| = ε := by rw [add_sub_cancel_left, abs_of_pos hεpos]
  rcases lt_or_gt_of_ne hκ with hκ' | hκ'
  · obtain ⟨hs, hs', D, D', V, V', M, u, v, hM⟩ := key (τ₀ - ε) (τ₀ + ε) hminus hplus
      (by nlinarith) (by nlinarith)
    exact ⟨_, _, hs, hs', D, D', V, V', by linarith, by linarith, by linarith, by linarith,
      .inl ⟨M, u, v, hM⟩⟩
  · obtain ⟨hs', hs, D', D, V', V, M, u, v, hM⟩ := key (τ₀ + ε) (τ₀ - ε) hplus hminus
      (by nlinarith) (by nlinarith)
    exact ⟨_, _, hs, hs', D, D', V, V', by linarith, by linarith, by linarith, by linarith,
      .inr ⟨M, u, v, hM⟩⟩

end CurveFamily

end Canon
