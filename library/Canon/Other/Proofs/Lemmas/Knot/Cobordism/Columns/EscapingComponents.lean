import Canon.Other.Proofs.Lemmas.Knot.Cobordism.Columns.RestingColumn
import Canon.Other.Proofs.Lemmas.Knot.Cobordism.Fine.RegularTimes
import Canon.Other.Proofs.Lemmas.Knot.LinkSameImage
import Canon.Other.Proofs.Lemmas.Knot.Picture.Trivial.Straighten.Arcs

/-!
# Components leave the disc of a column through regular times

The slices cross the rim of a column transversally, so where no critical point is passed a
component cannot retire into the disc: if every component of the slice at one time leaves the
disc, so does every component at the other.

## Main results

* `LinkCobordism.IsColumn.exists_notMem_of_regular`.
-/

noncomputable section

open Set Filter Topology

namespace Canon.LinkCobordism

variable {L₀ L₁ L L' : Link} {T : LinkCobordism L₀ L₁} {c : ℝ × ℝ} {r a b : ℝ}

/-- Where a slice has a component that keeps to the closed disc, so has any other slice at the
same time. -/
private theorem exists_notMem_congr {t : ℝ} (hL : T.IsSliceAt t L) (hL' : T.IsSliceAt t L')
    (h : ∀ i, ∃ w, L.shadow i w ∉ roundDisc c r) (i : Fin L'.numComponents) :
    ∃ w, L'.shadow i w ∉ roundDisc c r := by
  obtain ⟨j, hj⟩ := Link.exists_range_subset_of_image_subset (hL'.1.symm.trans hL.1).subset i
  obtain ⟨k, hk⟩ := Link.exists_range_subset_of_image_subset (hL.1.symm.trans hL'.1).subset j
  obtain rfl : k = i := by
    obtain ⟨s, hs⟩ := (hj.trans hk) (mem_range_self (0 : ℝ))
    exact (L'.eq_imp _ _ _ _ hs).1
  obtain ⟨w, hw⟩ := h j
  obtain ⟨w', hw'⟩ := hk (mem_range_self w)
  exact ⟨w', by rwa [Link.shadow, hw', ← Link.shadow]⟩

/-- In a moving link that crosses the rim transversally a component that keeps to the disc at one
time keeps to it at every time. -/
private theorem forall_mem_iff {u v : ℝ} (hcol : T.IsColumn c r a b) {F : CurveFamily}
    (hF : T.IsSliceFamily u v F) (hsub : Icc u v ⊆ Icc a b) (i : Fin F.numComponents) :
    (∀ s, F.plane i (0, s) ∈ roundDisc c r) ↔ ∀ s, F.plane i (1, s) ∈ roundDisc c r := by
  let A : Set (Icc (0 : ℝ) 1) := {τ | ∀ s, F.plane i (τ, s) ∈ roundDisc c r}
  have hcont : Continuous fun z : Icc (0 : ℝ) 1 × ℝ => F.plane i (z.1, z.2) :=
    (F.contDiff_plane i).continuous.comp (by fun_prop)
  have hclosed : IsClosed A := by
    simp only [A, setOf_forall]
    exact isClosed_iInter fun s => (isCompact_roundDisc c r).isClosed.preimage
      (hcont.comp (continuous_id.prodMk continuous_const))
  have hopen' : ∀ τ ∈ A, ∀ s, F.plane i (τ, s) ∈ openRoundDisc c r := by
    intro τ hτ s
    let M := F.link τ.2
    have hsl : T.IsSliceAt (u + τ * (v - u)) M := hF.2 τ τ.2
    have hsh : ∀ s, M.shadow i s = F.plane i (τ, s) := fun s => by
      simp [M, CurveFamily.link, Link.shadow]
    refine lt_of_le_of_ne (α := ℝ) (hτ s) fun he => ?_
    refine hcol.radialSpeed_ne_zero (hsub ⟨?_, ?_⟩) hsl i s (by rw [hsh]; exact he) ?_
    · nlinarith [τ.2.1, hF.1.le]
    · nlinarith [τ.2.2, hF.1.le]
    have hmax : IsLocalMax (M.sqDist c i) s := Eventually.of_forall fun x => by
      simp only [Link.sqDist, hsh]
      exact (hτ x).trans he.ge
    linarith [hmax.hasDerivAt_eq_zero (M.hasDerivAt_sqDist_self c i s)]
  have hopen : IsOpen A := isOpen_iff_mem_nhds.2 fun τ hτ => by
    have hev := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).eventually_forall_of_forall_eventually
      (x₀ := τ) (P := fun (τ' : Icc (0 : ℝ) 1) s => F.plane i (τ', s) ∈ openRoundDisc c r)
      fun s _ => ((isOpen_openRoundDisc c r).preimage hcont).mem_nhds
        (x := (τ, s)) (hopen' τ hτ s)
    filter_upwards [hev] with τ' h' s
    have h := le_of_lt (α := ℝ) (h' (Int.fract s) ⟨Int.fract_nonneg s, (Int.fract_lt_one s).le⟩)
    rw [← Int.fract_add_floor s, F.plane_add_int]
    exact h
  rcases (isClopen_iff.1 ⟨hclosed, hopen⟩) with h | h
  · exact iff_of_false
      (fun h' => eq_empty_iff_forall_notMem.1 h ⟨0, left_mem_Icc.2 zero_le_one⟩ h')
      fun h' => eq_empty_iff_forall_notMem.1 h ⟨1, right_mem_Icc.2 zero_le_one⟩ h'
  · exact iff_of_true (eq_univ_iff_forall.1 h ⟨0, left_mem_Icc.2 zero_le_one⟩)
      (eq_univ_iff_forall.1 h ⟨1, right_mem_Icc.2 zero_le_one⟩)

/-- **Components go on leaving the disc**: between two times of a column without critical points
between them, if every component of one slice leaves the disc, so does every component of the
other. -/
theorem IsColumn.exists_notMem_of_regular (hcol : T.IsColumn c r a b) {u v : ℝ}
    (hu : u ∈ Icc a b) (hv : v ∈ Icc a b)
    (hreg : ∀ p ∈ T.carrier, p.2 ∈ uIcc u v → ¬ T.IsCriticalPoint p) (hL : T.IsSliceAt u L)
    (hL' : T.IsSliceAt v L') (h : ∀ i, ∃ w, L.shadow i w ∉ roundDisc c r) :
    ∀ i, ∃ w, L'.shadow i w ∉ roundDisc c r := by
  suffices key : ∀ (p q : ℝ) (P Q : Link), p ≤ q → Icc p q ⊆ Icc a b →
      (∀ x ∈ T.carrier, x.2 ∈ Icc p q → ¬ T.IsCriticalPoint x) → T.IsSliceAt p P →
      T.IsSliceAt q Q →
      ((∀ i, ∃ w, P.shadow i w ∉ roundDisc c r) ↔ ∀ i, ∃ w, Q.shadow i w ∉ roundDisc c r) by
    rcases le_total u v with huv | hvu
    · exact (key u v L L' huv (Icc_subset_Icc hu.1 hv.2) (by rwa [uIcc_of_le huv] at hreg)
        hL hL').1 h
    · exact (key v u L' L hvu (Icc_subset_Icc hv.1 hu.2) (by rwa [uIcc_of_ge hvu] at hreg)
        hL' hL).2 h
  intro p q P Q hpq hsub hreg hP hQ
  choose δ hδ hF using fun τ : Icc p q => T.exists_isSliceFamily_of_regular
    (hcol.subset (hsub τ.2)) fun x hx hxt => hreg x hx (hxt ▸ τ.2)
  obtain ⟨w, hw₀, hwm, ⟨m, hm⟩, hwc⟩ := exists_monotone_Icc_subset_open_cover_Icc hpq
    (c := fun τ : Icc p q => Subtype.val ⁻¹' Metric.ball (τ : ℝ) (δ τ))
    (fun τ => Metric.isOpen_ball.preimage continuous_subtype_val)
    fun τ _ => mem_iUnion.2 ⟨τ, Metric.mem_ball_self (hδ τ)⟩
  suffices ∀ k, ∀ R, T.IsSliceAt (w k) R →
      ((∀ i, ∃ s, P.shadow i s ∉ roundDisc c r) ↔ ∀ i, ∃ s, R.shadow i s ∉ roundDisc c r) from
    this m Q ((hm m le_rfl).symm ▸ hQ)
  intro k
  induction k with
  | zero =>
    intro R hR
    exact ⟨exists_notMem_congr hP (hw₀ ▸ hR), exists_notMem_congr (hw₀ ▸ hR) hP⟩
  | succ k ih =>
    intro R hR
    rcases eq_or_lt_of_le (Subtype.coe_le_coe.2 (hwm k.le_succ)) with he | hlt
    · exact ih R (he ▸ hR)
    obtain ⟨τ, hτ⟩ := hwc k
    have hin : ∀ x ∈ Icc (w k : ℝ) (w (k + 1)), x ∈ Icc p q := fun x hx =>
      ⟨(w k).2.1.trans hx.1, hx.2.trans (w (k + 1)).2.2⟩
    obtain ⟨F, hFs⟩ := hF τ _ _ hlt fun x hx => by
      have hb : x ∈ Metric.ball (τ : ℝ) (δ τ) :=
        hτ (show (⟨x, hin x hx⟩ : Icc p q) ∈ Icc (w k) (w (k + 1)) from hx)
      rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hb
      exact ⟨⟨by linarith, by linarith⟩, hcol.subset (hsub (hin x hx))⟩
    have hmove := forall_mem_iff hcol hFs ((fun x hx => hsub (hin x hx)) : Icc (w k : ℝ) _ ⊆ _)
    have h₀ := hFs.2 0 (left_mem_Icc.2 zero_le_one)
    have h₁ := hFs.2 1 (right_mem_Icc.2 zero_le_one)
    rw [zero_mul, add_zero] at h₀
    rw [one_mul, add_sub_cancel] at h₁
    rw [ih _ h₀]
    have hends : (∀ i, ∃ s, (F.link (left_mem_Icc.2 zero_le_one)).shadow i s ∉ roundDisc c r) ↔
        ∀ i, ∃ s, (F.link (right_mem_Icc.2 zero_le_one)).shadow i s ∉ roundDisc c r :=
      forall_congr' fun i => by
        simpa [CurveFamily.link, Link.shadow] using not_congr (hmove i)
    exact hends.trans ⟨exists_notMem_congr h₁ hR, exists_notMem_congr hR h₁⟩

end Canon.LinkCobordism

end
