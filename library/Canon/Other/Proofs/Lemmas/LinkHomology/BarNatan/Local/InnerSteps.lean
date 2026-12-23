import Canon.Other.Proofs.Lemmas.Knot.Picture.Cut.RimMirrorExists
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.Local.InnerColumns
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.Local.SmallDecomposition
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.Local.WindowStretches
import Mathlib.Topology.UnitInterval

/-!
# The time of a column in steps inside its disc

The time of a column of a fine surface splits at finitely many times into stretches that each
have an elementary column inside the open disc with generators over its disc: small ones about the
events, and in between small discs that the picture misses.

## Main results

* `LinkCobordism.IsFine.exists_innerSteps`.
-/

noncomputable section

open Set Function Metric

namespace Canon.LinkCobordism

open CategoryTheory BarNatan LinkHomology

variable {L₀ L₁ : Link} (T : LinkCobordism L₀ L₁) (c : ℝ × ℝ) (r : ℝ)

/-- A stretch with an elementary column inside the open disc that has generators over its disc. -/
def IsInnerStep (s t : ℝ) : Prop :=
  ∃ (c' : ℝ × ℝ) (r' : ℝ) (d : ℤ), T.IsElementaryColumn c' r' s t d ∧
    roundDisc c' r' ⊆ openRoundDisc c r ∧
      ∀ {W W' : DrawnDiagram}, T.IsSliceAt s W.link → T.IsSliceAt t W'.link →
        ∀ J : T.ColumnCut c' r' s t W.drawing W'.drawing,
          ∃ g : J.discBracket ⟶ J.discBracket', IsDegreeGenerator (d + J.signShift) g

variable {T c r}

/-- Near a time of general position a small disc inside is missed. -/
theorem exists_missed_disc_near (hr : 0 < r) {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1)
    (hgen : T.IsGenericOver τ univ) :
    ∃ c' r' ε, 0 < r' ∧ 0 < ε ∧ roundDisc c' r' ⊆ openRoundDisc c r ∧
      ∀ p ∈ T.carrier, dist p.2 τ < ε → shadowPoint p ∉ roundDisc c' r' := by
  obtain ⟨W, hW⟩ := exists_drawnDiagram hτ hgen
  obtain ⟨q, hq, hoff⟩ := W.link.exists_notMem_shadow c hr
  let K : Set ((ℝ × ℝ) × ℝ) := (fun p : SpaceTime => (shadowPoint p, p.2)) '' T.carrier
  have hK : IsClosed K :=
    (T.isCompact.image (by unfold shadowPoint; fun_prop)).isClosed
  have hqK : ((q, τ) : (ℝ × ℝ) × ℝ) ∉ K := by
    rintro ⟨p, hp, he⟩
    obtain ⟨hpq, rfl⟩ : shadowPoint p = q ∧ p.2 = τ := Prod.mk.inj he
    obtain ⟨i, u, hu⟩ := mem_iUnion.1 (hW.1.subset (hp : ((p.1, p.2) : SpaceTime) ∈ T.carrier))
    exact hoff i u ((congrArg (fun x => ((x 0, x 1) : ℝ × ℝ)) hu).trans hpq)
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1
    (hK.isOpen_compl.inter ((isOpen_openRoundDisc c r).preimage continuous_fst)) _ ⟨hqK, hq⟩
  have hdisc : ∀ {x}, x ∈ roundDisc q (ε / 2) → dist x q < ε := fun {x} hx => by
    rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
    have hx' : (x.1 - q.1) ^ 2 + (x.2 - q.2) ^ 2 ≤ (ε / 2) ^ 2 := hx
    exact max_lt
      ((abs_le_of_sq_le_sq (le_trans (le_add_of_nonneg_right (sq_nonneg _)) hx')
        (by linarith)).trans_lt (by linarith))
      ((abs_le_of_sq_le_sq (le_trans (le_add_of_nonneg_left (sq_nonneg _)) hx')
        (by linarith)).trans_lt (by linarith))
  refine ⟨q, ε / 2, ε, half_pos hε, hε, fun x hx => (hball (show ((x, τ) : (ℝ × ℝ) × ℝ) ∈ _ from
    max_lt (hdisc hx) (by simpa using hε))).2, fun p hp hpt hx => ?_⟩
  exact (hball (show ((shadowPoint p, p.2) : (ℝ × ℝ) × ℝ) ∈ _ from
    max_lt (hdisc hx) hpt)).1 ⟨p, hp, rfl⟩

/-- A stretch of general position splits into steps with missed discs inside. -/
theorem reflTransGen_isInnerStep_of_generic (hr : 0 < r) {a b : ℝ} (hab : a ≤ b)
    (hsub : Icc a b ⊆ Icc 0 1) (hgen : ∀ τ ∈ Icc a b, T.IsGenericOver τ univ) :
    Relation.ReflTransGen (T.IsInnerStep c r) a b := by
  choose c' r' ε hr' hε hin hmiss using fun τ : Icc a b =>
    exists_missed_disc_near (c := c) hr (hsub τ.2) (hgen τ τ.2)
  obtain ⟨t, ht0, hmono, ⟨N, hN⟩, hcov⟩ := exists_monotone_Icc_subset_open_cover_Icc hab
    (c := fun τ : Icc a b => {u : Icc a b | dist (u : ℝ) τ < ε τ})
    (fun τ => isOpen_lt (by fun_prop) continuous_const)
    fun u _ => mem_iUnion.2 ⟨u, by simpa using hε u⟩
  have key : ∀ n, Relation.ReflTransGen (T.IsInnerStep c r) a (t n) := fun n => by
    induction n with
    | zero => rw [ht0]
    | succ n ih =>
      rcases (hmono n.le_succ).eq_or_lt with h | h
      · rwa [show t (n + 1) = t n from h.symm]
      obtain ⟨τ, hτ⟩ := hcov n
      have hI : Icc (t n : ℝ) (t (n + 1)) ⊆ Icc a b := Icc_subset_Icc (t n).2.1 (t (n + 1)).2.2
      have hout : ∀ p ∈ T.carrier, p.2 ∈ Icc (t n : ℝ) (t (n + 1)) →
          shadowPoint p ∉ roundDisc (c' τ) (r' τ) := fun p hp hpt =>
        hmiss τ p hp (hτ (show (⟨p.2, hI hpt⟩ : Icc a b) ∈ Icc (t n) (t (n + 1)) from hpt))
      have hcol : T.IsColumn (c' τ) (r' τ) (t n) (t (n + 1)) :=
        { radius_pos := hr' τ
          lt := h
          subset := hI.trans hsub
          generic_start := hgen _ (t n).2
          generic_end := hgen _ (t (n + 1)).2
          generic_outside := fun u hu => (hgen u (hI hu)).mono (subset_univ _)
          rim_transverse := fun p hp hpt he => absurd (le_of_eq he) (hout p hp hpt)
          rim_injective := fun p hp q _ hpt he => absurd (le_of_eq he) (hout p hp hpt) }
      refine ih.tail ⟨_, _, 0, isElementaryColumn_of_missed hcol hout, hin τ,
        fun hW hW' J => J.exists_generator_of_missed hW hW' fun p hp hpt => hout p hp ?_⟩
      rcases hpt with e | e <;> simp [show p.2 = _ from e, h.le]
  have := key N
  rwa [hN N le_rfl] at this

/-- **The time of a column of a fine surface splits into steps inside its disc.** -/
theorem IsFine.exists_innerSteps (hT : T.IsFine) (hcol : T.IsColumn c r 0 1) :
    Relation.TransGen (T.IsInnerStep c r) 0 1 := by
  have hr := hcol.radius_pos
  have hmem : ∀ τ ∈ Icc (0 : ℝ) 1, ¬ T.IsGenericOver τ univ → τ ∈ Ioo (0 : ℝ) 1 := fun τ hτ hn =>
    ⟨hτ.1.lt_of_ne fun e => hn (e ▸ hcol.generic_start),
      hτ.2.lt_of_ne fun e => hn (e.symm ▸ hcol.generic_end)⟩
  obtain ⟨δ, hδ, hsmall⟩ := hcol.exists_small_inner hT
  have key : ∀ u v, u < v → 0 ≤ u → v ≤ 1 → T.IsGenericOver u univ → T.IsGenericOver v univ →
      ({τ ∈ Icc (0 : ℝ) 1 | ¬ T.IsGenericOver τ univ} ∩ Icc u v).Subsingleton →
      Relation.ReflTransGen (T.IsInnerStep c r) u v := by
    intro u v huv hu hv hgu hgv hone
    have hsub : Icc u v ⊆ Icc 0 1 := Icc_subset_Icc hu hv
    by_cases hev : ∀ τ ∈ Icc u v, T.IsGenericOver τ univ
    · exact reflTransGen_isInnerStep_of_generic hr huv.le hsub hev
    push Not at hev
    obtain ⟨τ, hτ, hn⟩ := hev
    have hother : ∀ w ∈ Icc u v, w ≠ τ → T.IsGenericOver w univ := fun w hw hne => by
      by_contra hw'
      exact hne (hone ⟨⟨hsub hw, hw'⟩, hw⟩ ⟨⟨hsub hτ, hn⟩, hτ⟩)
    have huτ : u < τ := hτ.1.lt_of_ne fun e => hn (e ▸ hgu)
    have hτv : τ < v := hτ.2.lt_of_ne fun e => hn (e.symm ▸ hgv)
    obtain ⟨δ', hδ', hδu, hδv, hδδ⟩ : ∃ δ' > 0, δ' ≤ τ - u ∧ δ' ≤ v - τ ∧ 2 * δ' ≤ δ :=
      ⟨min (δ / 2) (min (τ - u) (v - τ)),
        lt_min (half_pos hδ) (lt_min (sub_pos.2 huτ) (sub_pos.2 hτv)),
        (min_le_right _ _).trans (min_le_left _ _), (min_le_right _ _).trans (min_le_right _ _),
        by linarith [min_le_left (δ / 2) (min (τ - u) (v - τ))]⟩
    obtain ⟨x, ρ, a, b, d, hρ, ha, haτ, hτb, hb, hx, hel, hgen⟩ :=
      hT.exists_generatorColumn (hsub hτ) hn hδ'
    have hin : roundDisc x ρ ⊆ openRoundDisc c r := by
      rcases hsmall (R := 0) ⟨by linarith, by linarith, .inl ⟨τ, ⟨haτ, hτb⟩, hx⟩⟩ hel.radius_pos
        (hel.subset (left_mem_Icc.2 hel.lt.le)).1 (hel.subset (right_mem_Icc.2 hel.lt.le)).2
        with h | h
      · exact h
      · refine absurd ⟨fun p hp => absurd ?_ (h p hp.1 (hp.2.1 ▸ ⟨haτ.le, hτb.le⟩)),
          fun p hp q _ _ _ => absurd ?_ (h p hp.1 (hp.2.1 ▸ ⟨haτ.le, hτb.le⟩)),
          fun p hp q _ w _ _ _ => absurd ?_ (h p hp.1 (hp.2.1 ▸ ⟨haτ.le, hτb.le⟩))⟩ hx
        all_goals
          rw [mem_singleton_iff.1 hp.2.2]
          show _ ≤ ρ ^ 2
          simp [sq_nonneg]
    refine ((reflTransGen_isInnerStep_of_generic hr (show u ≤ a by linarith)
      ((Icc_subset_Icc le_rfl (by linarith)).trans hsub) fun w hw =>
        hother w ⟨hw.1, by linarith [hw.2]⟩ (by linarith [hw.2] : w < τ).ne).tail
      ⟨x, ρ, d, hel, hin, hgen⟩).trans
      (reflTransGen_isInnerStep_of_generic hr (show b ≤ v by linarith)
        ((Icc_subset_Icc (by linarith) le_rfl).trans hsub) fun w hw =>
          hother w ⟨by linarith [hw.1], hw.2⟩ (by linarith [hw.1] : τ < w).ne')
  have hall := exists_reflTransGen_subsingleton hT.finite.toFinset zero_lt_one
    fun z hz => let h := hT.finite.mem_toFinset.1 hz; hmem z h.1 h.2
  have hsteps : Relation.ReflTransGen (T.IsInnerStep c r) 0 1 :=
    hall.lift' id fun s t ⟨hst, hs, ht, hsZ, htZ, hone⟩ =>
      key s t hst hs ht
        (by_contra fun hn => hsZ (hT.finite.mem_toFinset.2 ⟨⟨hs, hst.le.trans ht⟩, hn⟩))
        (by_contra fun hn => htZ (hT.finite.mem_toFinset.2 ⟨⟨hs.trans hst.le, ht⟩, hn⟩))
        (by rwa [hT.finite.coe_toFinset] at hone)
  exact (Relation.reflTransGen_iff_eq_or_transGen.1 hsteps).resolve_left one_ne_zero

end Canon.LinkCobordism

end
