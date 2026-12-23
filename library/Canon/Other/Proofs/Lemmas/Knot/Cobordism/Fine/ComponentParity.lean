import Canon.Other.Proofs.Lemmas.Knot.Cobordism.Fine.EulerChange
import Canon.Other.Proofs.Lemmas.Knot.Cobordism.Fine.Slices
import Canon.Other.Proofs.Lemmas.Knot.Cobordism.Values.Elementary
import Canon.Other.Proofs.Lemmas.Knot.LinkSameImage
import Canon.Other.Proofs.Lemmas.Knot.ProjectionComponents
import Canon.Other.Proofs.Lemmas.Knot.SaddleComponents

/-!
# The number of components of the slices of a fine surface

Through times without critical points the number of components of the slices stays. Across the
one critical point of a Morse event it changes by one.

## Main results

* `LinkCobordism.numComponents_eq_of_regular`;
* `LinkCobordism.IsFine.natCast_numComponents_of_critical`;
* `LinkCobordism.IsElementaryColumn.natCast_numComponents`: it changes by the degree of the
  column, read modulo two.
-/

noncomputable section

open Set

namespace Canon

/-- Links with the same points have equally many components. -/
theorem Link.numComponents_eq_of_image_eq {L L' : Link} (h : L.image = L'.image) :
    L.numComponents = L'.numComponents := by
  have key : ∀ {A B : Link}, A.image = B.image → A.numComponents ≤ B.numComponents := by
    intro A B h
    choose f hf using fun i => Link.exists_range_subset_of_image_subset h.subset i
    choose g hg using fun j => Link.exists_range_subset_of_image_subset h.superset j
    have hgf : ∀ i, g (f i) = i := fun i => by
      obtain ⟨s, hs⟩ := (hf i).trans (hg (f i)) (mem_range_self (0 : ℝ))
      exact (A.eq_imp _ _ _ _ hs).1
    simpa using Fintype.card_le_of_injective f (Function.LeftInverse.injective hgf)
  exact le_antisymm (key h) (key h.symm)

namespace LinkCobordism

open LinkHomology

variable {L₀ L₁ L L' : Link} {T : LinkCobordism L₀ L₁}

/-- Slices at one time have equally many components. -/
theorem IsSliceAt.numComponents_eq {t : ℝ} (h : T.IsSliceAt t L) (h' : T.IsSliceAt t L') :
    L.numComponents = L'.numComponents :=
  Link.numComponents_eq_of_image_eq (h.1.symm.trans h'.1)

/-- Through times without critical points the number of components of the slices stays. -/
theorem numComponents_eq_of_regular {a b : ℝ} (hab : a ≤ b) (hsub : Icc a b ⊆ Icc 0 1)
    (hreg : ∀ p ∈ T.carrier, p.2 ∈ Icc a b → ¬ T.IsCriticalPoint p) (hL : T.IsSliceAt a L)
    (hL' : T.IsSliceAt b L') : L'.numComponents = L.numComponents := by
  choose δ hδ hF using fun τ : Icc a b => T.exists_isSliceFamily_of_regular (hsub τ.2)
    fun p hp hpt => hreg p hp (hpt ▸ τ.2)
  obtain ⟨u, hu₀, hum, ⟨m, hm⟩, huc⟩ := exists_monotone_Icc_subset_open_cover_Icc hab
    (c := fun τ : Icc a b => Subtype.val ⁻¹' Metric.ball (τ : ℝ) (δ τ))
    (fun τ => Metric.isOpen_ball.preimage continuous_subtype_val)
    fun τ _ => mem_iUnion.2 ⟨τ, Metric.mem_ball_self (hδ τ)⟩
  suffices ∀ n, ∀ L', T.IsSliceAt (u n) L' → L'.numComponents = L.numComponents from
    this m L' ((hm m le_rfl).symm ▸ hL')
  intro n
  induction n with
  | zero => exact fun L' h => IsSliceAt.numComponents_eq (hu₀ ▸ h) hL
  | succ n ih =>
    intro L' h
    rcases eq_or_lt_of_le (Subtype.coe_le_coe.2 (hum n.le_succ)) with he | hlt
    · exact ih L' (he ▸ h)
    obtain ⟨τ, hτ⟩ := huc n
    have hin : ∀ v ∈ Icc (u n : ℝ) (u (n + 1)), v ∈ Icc a b := fun v hv =>
      ⟨(u n).2.1.trans hv.1, hv.2.trans (u (n + 1)).2.2⟩
    obtain ⟨F, -, hFs⟩ := hF τ _ _ hlt fun v hv => by
      have hb : v ∈ Metric.ball (τ : ℝ) (δ τ) :=
        hτ (show (⟨v, hin v hv⟩ : Icc a b) ∈ Icc (u n) (u (n + 1)) from hv)
      rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hb
      exact ⟨⟨by linarith, by linarith⟩, hsub (hin v hv)⟩
    have h₀ := hFs 0 (left_mem_Icc.2 zero_le_one)
    have h₁ := hFs 1 (right_mem_Icc.2 zero_le_one)
    rw [zero_mul, add_zero] at h₀
    rw [one_mul, add_sub_cancel] at h₁
    exact (h.numComponents_eq h₁).trans (ih (F.link (left_mem_Icc.2 zero_le_one)) h₀)

/-- Across the one critical point between two times of a fine surface the number of components of
the slices changes by one. -/
theorem IsFine.natCast_numComponents_of_critical (hT : T.IsFine) {a b : ℝ} {p : SpaceTime}
    (hsub : Icc a b ⊆ Icc 0 1) (hp : T.IsCriticalPoint p) (hpt : p.2 ∈ Ioo a b)
    (honly : ∀ q, T.IsCriticalPoint q → q.2 ∈ Icc a b → q = p) (hL : T.IsSliceAt a L)
    (hL' : T.IsSliceAt b L') : (L'.numComponents : ZMod 2) = L.numComponents + 1 := by
  obtain ⟨d, hd⟩ : ∃ d : ℤ,
      d = 1 ∧ (IsLocalMinOn (fun q : SpaceTime => q.2) T.carrier p ∨
        IsLocalMaxOn (fun q : SpaceTime => q.2) T.carrier p) ∨
      d = -1 ∧ ¬ IsLocalMinOn (fun q : SpaceTime => q.2) T.carrier p ∧
        ¬ IsLocalMaxOn (fun q : SpaceTime => q.2) T.carrier p := by
    by_cases h : IsLocalMinOn (fun q : SpaceTime => q.2) T.carrier p ∨
        IsLocalMaxOn (fun q : SpaceTime => q.2) T.carrier p
    exacts [⟨1, .inl ⟨rfl, h⟩⟩, ⟨-1, .inr ⟨rfl, not_or.1 h⟩⟩]
  have hdne : d ≠ 0 := by rcases hd with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> decide
  obtain ⟨T', e, ε, hε, hae, heb, hT', htime, hfix, hreg, D, D', M, M', V, V', step, hdeg, hM, hM',
    -⟩ := hT.exists_step_of_critical hsub hp hpt honly hd
  have hslice : ∀ {c : ℝ} {N : Link}, c ∉ Ioo a b → T.IsSliceAt c N →
      {x | (x, c) ∈ T'.carrier} = N.image := fun {c N} hc h => by
    rw [← h.1, hT']
    ext x
    refine ⟨?_, fun hx => ⟨_, hx, hfix _ hc⟩⟩
    rintro ⟨z, hz, hzx⟩
    have hzc : z.2 ∉ Ioo a b := by
      rw [← htime z, hzx]; exact hc
    rw [hfix z hzc] at hzx
    rwa [hzx] at hz
  have key : ∀ {c c' : ℝ} {N N' : Link}, c ≤ c' → Icc c c' ⊆ Icc a b →
      (∀ q ∈ Icc c c', q ≠ p.2) → T'.IsSliceAt c N → T'.IsSliceAt c' N' →
      N'.numComponents = N.numComponents := fun hcc hs hne =>
    numComponents_eq_of_regular hcc (hs.trans hsub) fun q hq hqt => hreg q hq (hs hqt) (hne _ hqt)
  have hab : a ≤ b := (hpt.1.trans hpt.2).le
  obtain ⟨A, hA⟩ : ∃ A, T'.IsSliceAt a A := by
    obtain ⟨δ, hδ, hF⟩ := T'.exists_isSliceFamily_of_regular (hsub (left_mem_Icc.2 hab))
      fun q hq hqt => hreg q hq (by rw [hqt]; exact left_mem_Icc.2 hab) (by rw [hqt]; exact hpt.1.ne)
    obtain ⟨c, hc, hcb⟩ := exists_between (lt_min (lt_add_of_pos_right a hδ) (hpt.1.trans hpt.2))
    obtain ⟨F, hF⟩ := hF a c hc fun v hv => ⟨⟨by linarith [hv.1], by
      linarith [hv.2, min_le_left (a + δ) b]⟩, hsub ⟨hv.1, by linarith [hv.2, min_le_right (a + δ) b]⟩⟩
    exact ⟨_, by simpa using hF.2 0 (left_mem_Icc.2 zero_le_one)⟩
  obtain ⟨B, hB⟩ : ∃ B, T'.IsSliceAt b B := by
    obtain ⟨δ, hδ, hF⟩ := T'.exists_isSliceFamily_of_regular (hsub (right_mem_Icc.2 hab))
      fun q hq hqt => hreg q hq (by rw [hqt]; exact right_mem_Icc.2 hab) (by rw [hqt]; exact hpt.2.ne')
    obtain ⟨c, hcb, hc⟩ := exists_between (max_lt (sub_lt_self b hδ) (hpt.1.trans hpt.2))
    obtain ⟨F, hF⟩ := hF c b hc fun v hv => ⟨⟨by
      linarith [hv.1, le_max_left (b - δ) a], by linarith [hv.2]⟩,
      hsub ⟨by linarith [hv.1, le_max_right (b - δ) a], hv.2⟩⟩
    exact ⟨_, by simpa using hF.2 1 (right_mem_Icc.2 zero_le_one)⟩
  rw [Link.numComponents_eq_of_image_eq ((hslice (fun h => h.1.false) hL).symm.trans hA.1),
    Link.numComponents_eq_of_image_eq ((hslice (fun h => h.2.false) hL').symm.trans hB.1),
    key (c' := b) (by linarith) (Icc_subset_Icc (by linarith) le_rfl)
      (fun q hq e => by linarith [hq.1]) hM' hB,
    ← key (c := a) (by linarith) (Icc_subset_Icc le_rfl (by linarith))
      (fun q hq e => by linarith [hq.2]) hA hM,
    ← V.isProjectionOf.numComponents_eq, ← V'.isProjectionOf.numComponents_eq]
  have haddCircle : ∀ E : LinkDiagram, E.addCircle.numComponents = E.numComponents + 1 :=
    fun E => (Nat.add_assoc _ _ _).symm
  have htwo : (1 : ZMod 2) + 1 = 0 := rfl
  cases step with
  | relabel | move | unmove => exact absurd hdeg.symm hdne
  | birth => rw [haddCircle, Nat.cast_add, Nat.cast_one]
  | death => rw [haddCircle, Nat.cast_add, Nat.cast_one, add_assoc, htwo, add_zero]
  | saddle =>
    rename_i band
    rcases LinkDiagram.numComponents_saddle D band with h | h
    · rw [← h, Nat.cast_add, Nat.cast_one, add_assoc, htwo, add_zero]
    · rw [h, Nat.cast_add, Nat.cast_one]

/-- An elementary column of a fine surface changes the number of components of the slices by its
degree, read modulo two. -/
theorem IsElementaryColumn.natCast_numComponents {c : ℝ × ℝ} {r s t : ℝ} {d : ℤ}
    (h : T.IsElementaryColumn c r s t d) (hT : T.IsFine) (hL : T.IsSliceAt s L)
    (hL' : T.IsSliceAt t L') : (L'.numComponents : ZMod 2) = L.numComponents + (d : ZMod 2) := by
  have hin : ∀ q, T.IsCriticalPoint q → q.2 ∈ Icc s t → q ∈ T.columnPiece c r s t :=
    fun _ hq hqt => h.toIsColumn.mem_columnPiece hq hqt
  rcases h.kind with ⟨rfl, hiso⟩ | ⟨hM, hkind⟩
  · rw [numComponents_eq_of_regular h.lt.le h.subset
      (fun q _ hqt hc => hiso.regular q (hin q hc hqt) hc) hL hL', Int.cast_zero, add_zero]
  · obtain ⟨p, hp, hnd, hall, -⟩ := hM.exists_critical
    rw [hT.natCast_numComponents_of_critical h.subset hnd.1 ⟨?_, ?_⟩
      (fun q hq hqt => hall q (hin q hq hqt) hq) hL hL']
    · rcases hkind p hp hnd.1 with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> simp
    · exact hp.2.2.1.lt_of_ne fun e => hM.regular_start p hp.1 e.symm hp.2.1 hnd.1
    · exact hp.2.2.2.lt_of_ne fun e => hM.regular_end p hp.1 e hp.2.1 hnd.1

end LinkCobordism

end Canon

end
