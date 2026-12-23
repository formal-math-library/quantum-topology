import Canon.Other.Proofs.Lemmas.Braid.Dehornoy.Basic
import Canon.Other.Proofs.Lemmas.FiniteType.ShortCircuit.PairPermutations
import Canon.Other.Proofs.Lemmas.FiniteType.ShortCircuit.Splice
import Canon.Other.Proofs.Lemmas.Knot.Tangle.StrandCable

/-!
# Shifting a braid inside a short-circuit closure

A strand of a pure braid may be replaced by `2 * l + 1` parallel strands of alternating directions.
When the strands at the two neighbouring places of a maximum are so replaced, the maxima retract
both results to the same diagram, and so for minima. Hence a braid of `γₙ` moved to the right by
`2 * l` places is the braid with straight strands added on the right, up to braids of `γₙ` absorbed
by the maxima on its left and by the minima on its right.

## Main results

* `Canon.SlicedTangle.exists_isGammaTwist_shift`
-/

namespace Canon.SlicedTangle

open CodeValue (Word)
open scoped commutatorElement
open BraidGroup (ofWord ofWord_invRev pureBraidGroup pureGamma toPerm shift_mem_pureBraidGroup
  shift_mem_pureGamma)

/-! ### Cabling respects the lower central series -/

section Cable

variable {N : ℕ}

/-- Every braid of `γₙ` has a word whose cablings are in `γₙ`. -/
theorem exists_word_cableWord_mem_pureGamma (n : ℕ) {β : BraidGroup N} (hβ : β ∈ pureGamma n N) :
    ∃ w : BraidWord N, ofWord w = β ∧ ∀ (M c : ℕ) (h : M + 1 = N + c) (p : Fin N),
      ofWord (cableWord h p w) ∈ pureGamma n M := by
  obtain ⟨γ, hγ, rfl⟩ := hβ
  have perm : ∀ {w : BraidWord N} {x : pureBraidGroup N}, ofWord w = (x : BraidGroup N) →
      ∀ p, toPerm (ofWord w) p = p := fun {w x} e p => by
    rw [e, MonoidHom.mem_ker.1 x.2]
    rfl
  let S : ℕ → Subgroup (pureBraidGroup N) := fun m =>
    { carrier := {x | ∃ w : BraidWord N, ofWord w = (x : BraidGroup N) ∧
        ∀ (M c : ℕ) (h : M + 1 = N + c) (p : Fin N),
          ofWord (cableWord h p w) ∈ pureGamma (m + 1) M}
      one_mem' := ⟨[], by simp, fun M c h p => by simp [cableWord, one_mem]⟩
      mul_mem' := by
        rintro x y ⟨v, hv, gv⟩ ⟨w, hw, gw⟩
        refine ⟨v ++ w, by simp [hv, hw], fun M c h p => ?_⟩
        rw [cableWord_append, perm hw, BraidGroup.ofWord_append]
        exact mul_mem (gv M c h p) (gw M c h p)
      inv_mem' := by
        rintro x ⟨w, hw, gw⟩
        refine ⟨FreeGroup.invRev w, by simp [ofWord_invRev, hw], fun M c h p => ?_⟩
        have := ofWord_cableWord_invRev h p w
        rw [perm hw] at this
        rw [this]
        exact inv_mem (gw M c h p) }
  suffices H : ∀ m, (⊤ : Subgroup (pureBraidGroup N)).lowerCentralSeries m ≤ S m by
    obtain ⟨w, hw, gw⟩ := H (n - 1) hγ
    exact ⟨w, hw, fun M c h p => by simpa [pureGamma] using gw M c h p⟩
  intro m
  induction m with
  | zero =>
    intro x _
    obtain ⟨w, hw⟩ := BraidGroup.ofWord_surjective (x : BraidGroup N)
    refine ⟨w, hw, fun M c h p => ?_⟩
    exact ⟨⟨_, cableWord_mem_pure h p (hw ▸ x.2)⟩, by simp, rfl⟩
  | succ m ih =>
    rw [Subgroup.lowerCentralSeries_succ, Subgroup.commutator_le]
    intro x hx y _
    obtain ⟨v, hv, gv⟩ := ih hx
    obtain ⟨w, hw⟩ := BraidGroup.ofWord_surjective (y : BraidGroup N)
    refine ⟨v ++ (w ++ (FreeGroup.invRev v ++ FreeGroup.invRev w)), ?_, fun M c h p => ?_⟩
    · simp [commutatorElement_def, ofWord_invRev, hv, hw, mul_assoc]
    have ev := ofWord_cableWord_invRev h p v
    have ew := ofWord_cableWord_invRev h p w
    rw [perm hv] at ev
    rw [perm hw] at ew
    have pv : toPerm (ofWord (FreeGroup.invRev v)) p = p :=
      perm (x := x⁻¹) (by simp [ofWord_invRev, hv]) p
    have pw : toPerm (ofWord (FreeGroup.invRev w)) p = p :=
      perm (x := y⁻¹) (by simp [ofWord_invRev, hw]) p
    simp only [cableWord_append, BraidGroup.ofWord_append, map_mul, Equiv.Perm.mul_apply, pw, pv,
      perm hw, ev, ew]
    obtain ⟨a, ha, ha'⟩ := gv M c h p
    simp only [Nat.add_sub_cancel] at ha ⊢
    let b : pureBraidGroup M := ⟨_, cableWord_mem_pure h p (hw ▸ y.2)⟩
    refine ⟨⁅a, b⁆, SetLike.mem_coe.2 ?_, ?_⟩
    · rw [Nat.add_sub_cancel, Subgroup.lowerCentralSeries_succ]
      exact Subgroup.commutator_mem_commutator ha (Subgroup.mem_top b)
    · simp only [map_commutatorElement, Subgroup.coe_subtype] at ha' ⊢
      simp [commutatorElement_def, ha', b, mul_assoc]

end Cable

/-! ### Braids absorbed by the maxima and by the minima -/

variable {k : ℕ}

/-- Pure words for one braid draw isotopic slices on the line. -/
theorem plainIsotopic_braidSlices_line {v w : BraidWord (2 * k + 1)}
    (hv : ofWord v ∈ pureBraidGroup _) (h : ofWord v = ofWord w) :
    PlainIsotopic (shortCircuitLine k) (shortCircuitLine k)
      (braidSlices (shortCircuitLine k) v) (braidSlices (shortCircuitLine k) w) := by
  have := (wordIsotopic_braidSlices (Coupon := NoCoupon Unit) (s := shortCircuitLine k)
    (length_shortCircuitLine k) h).plain
  rwa [braidEnds_of_pure (length_shortCircuitLine k) hv] at this

/-- Pure words for one braid have isotopic closures. -/
theorem plainIsotopic_shortCircuitWord_congr {v w : BraidWord (2 * k + 1)}
    (hv : ofWord v ∈ pureBraidGroup _) (h : ofWord v = ofWord w) :
    PlainIsotopic [downEnd] [downEnd] (shortCircuitWord v) (shortCircuitWord w) :=
  (PlainIsotopic.refl (isPath_shortCircuitBottom k)).append
    ((plainIsotopic_braidSlices_line hv h).append (.refl (isPath_shortCircuitTop k)))

/-- A braid absorbed by the maxima does not change the closure. -/
theorem plainIsotopic_shortCircuitWord_topFree {t y : BraidWord (2 * k + 1)} (ht : TopFree k t)
    (hy : ofWord y ∈ pureBraidGroup _) :
    PlainIsotopic [downEnd] [downEnd] (shortCircuitWord (t ++ y)) (shortCircuitWord y) := by
  have ey := braidEnds_of_pure (length_shortCircuitLine k) hy (s := shortCircuitLine k)
  have h := (PlainIsotopic.refl ((isPath_shortCircuitBottom k).append
    ((isPath_braidSlices (Coupon := NoCoupon Unit) _ y).trans_eq ey))).append ht.2
  simpa [shortCircuitWord, ey, List.append_assoc] using h

/-- A braid absorbed by the minima does not change the closure. -/
theorem plainIsotopic_shortCircuitWord_bottomFree {y b : BraidWord (2 * k + 1)}
    (hb : BottomFree k b) (hy : ofWord y ∈ pureBraidGroup _) :
    PlainIsotopic [downEnd] [downEnd] (shortCircuitWord (y ++ b)) (shortCircuitWord y) := by
  have ey := braidEnds_of_pure (length_shortCircuitLine k) hy (s := shortCircuitLine k)
  have h := hb.2.append ((PlainIsotopic.refl
    ((isPath_braidSlices (Coupon := NoCoupon Unit) _ y).trans_eq ey)).append
      (.refl (isPath_shortCircuitTop k)))
  simpa [shortCircuitWord, hb.1, List.append_assoc] using h

/-- `y` is `z` between a braid of `γₙ` absorbed by the maxima and one absorbed by the minima. -/
def IsGammaTwist (n k : ℕ) (y z : BraidGroup (2 * k + 1)) : Prop :=
  ∃ t b : BraidWord (2 * k + 1), TopFree k t ∧ BottomFree k b ∧ ofWord t ∈ pureGamma n _ ∧
    ofWord b ∈ pureGamma n _ ∧ y = ofWord t * z * ofWord b

theorem IsGammaTwist.trans {n : ℕ} {x y z : BraidGroup (2 * k + 1)} (h : IsGammaTwist n k x y)
    (h' : IsGammaTwist n k y z) : IsGammaTwist n k x z := by
  obtain ⟨t, b, ht, hb, gt, gb, rfl⟩ := h
  obtain ⟨t', b', ht', hb', gt', gb', rfl⟩ := h'
  refine ⟨t ++ t', b' ++ b, ht.append ht', hb'.append hb, ?_, ?_, by simp [mul_assoc]⟩
  · simpa using mul_mem gt gt'
  · simpa using mul_mem gb' gb

/-- Braids of `γₙ` that agree under the maxima differ by a twist. -/
theorem isGammaTwist_of_top {n : ℕ} {y z : BraidWord (2 * k + 1)}
    (hy : ofWord y ∈ pureGamma n _) (hz : ofWord z ∈ pureGamma n _)
    (e : PlainIsotopic (shortCircuitLine k) [downEnd]
      (braidSlices (shortCircuitLine k) y ++ shortCircuitTop k)
      (braidSlices (shortCircuitLine k) z ++ shortCircuitTop k)) :
    IsGammaTwist n k (ofWord y) (ofWord z) := by
  have pz := pureGamma_le_pure n _ hz
  have ey := braidEnds_of_pure (length_shortCircuitLine k) (pureGamma_le_pure n _ hy)
    (s := shortCircuitLine k)
  have hi : ofWord (FreeGroup.invRev z) ∈ pureGamma n (2 * k + 1) := by
    rw [ofWord_invRev]; exact inv_mem hz
  have ei := braidEnds_of_pure (length_shortCircuitLine k) (pureGamma_le_pure n _ hi)
    (s := shortCircuitLine k)
  refine ⟨y ++ FreeGroup.invRev z, [], ⟨by rw [braidEnds_append, ei, ey], ?_⟩, bottomFree_nil,
    ?_, by rw [BraidGroup.ofWord_nil]; exact one_mem _,
    by rw [BraidGroup.ofWord_append, ofWord_invRev, BraidGroup.ofWord_nil,
      inv_mul_cancel_right, mul_one]⟩
  · have p := (isPath_braidSlices (Coupon := NoCoupon Unit) (shortCircuitLine k)
      (FreeGroup.invRev z)).trans_eq ei
    have e₀ : ofWord (z ++ FreeGroup.invRev z) = ofWord ([] : BraidWord (2 * k + 1)) := by
      rw [BraidGroup.ofWord_append, ofWord_invRev, mul_inv_cancel, BraidGroup.ofWord_nil]
    have h₀ := (plainIsotopic_braidSlices_line (v := z ++ FreeGroup.invRev z) (w := [])
      (by rw [e₀, BraidGroup.ofWord_nil]; exact one_mem _) e₀).append
        (.refl (isPath_shortCircuitTop k))
    have h₁ := (PlainIsotopic.refl p).append e
    simp only [braidSlices_append, ei, braidSlices, List.nil_append, List.append_assoc] at h₀ h₁ ⊢
    exact h₁.trans h₀
  · rw [BraidGroup.ofWord_append]; exact mul_mem hy hi

/-- Braids of `γₙ` that agree over the minima differ by a twist. -/
theorem isGammaTwist_of_bottom {n : ℕ} {y z : BraidWord (2 * k + 1)}
    (hy : ofWord y ∈ pureGamma n _) (hz : ofWord z ∈ pureGamma n _)
    (e : PlainIsotopic [downEnd] (shortCircuitLine k)
      (shortCircuitBottom k ++ braidSlices (shortCircuitLine k) y)
      (shortCircuitBottom k ++ braidSlices (shortCircuitLine k) z)) :
    IsGammaTwist n k (ofWord y) (ofWord z) := by
  have ey := braidEnds_of_pure (length_shortCircuitLine k) (pureGamma_le_pure n _ hy)
    (s := shortCircuitLine k)
  have hi : ofWord (FreeGroup.invRev z) ∈ pureGamma n (2 * k + 1) := by
    rw [ofWord_invRev]; exact inv_mem hz
  have ei := braidEnds_of_pure (length_shortCircuitLine k) (pureGamma_le_pure n _ hi)
    (s := shortCircuitLine k)
  refine ⟨[], FreeGroup.invRev z ++ y, topFree_nil, ⟨by rw [braidEnds_append, ey, ei], ?_⟩,
    by rw [BraidGroup.ofWord_nil]; exact one_mem _, ?_,
    by rw [BraidGroup.ofWord_append, ofWord_invRev, BraidGroup.ofWord_nil, one_mul,
      mul_inv_cancel_left]⟩
  · have p := (isPath_braidSlices (Coupon := NoCoupon Unit) (shortCircuitLine k)
      (FreeGroup.invRev z)).trans_eq ei
    have ez := braidEnds_of_pure (length_shortCircuitLine k) (pureGamma_le_pure n _ hz)
      (s := shortCircuitLine k)
    have e₀ : ofWord (FreeGroup.invRev z ++ z) = ofWord ([] : BraidWord (2 * k + 1)) := by
      rw [BraidGroup.ofWord_append, ofWord_invRev, inv_mul_cancel, BraidGroup.ofWord_nil]
    have h₀ := (PlainIsotopic.refl (isPath_shortCircuitBottom k)).append
      (plainIsotopic_braidSlices_line (v := FreeGroup.invRev z ++ z) (w := [])
        (by rw [e₀, BraidGroup.ofWord_nil]; exact one_mem _) e₀)
    have h₁ := e.append (PlainIsotopic.refl p)
    simp only [braidSlices_append, ey, ez, braidSlices, List.append_nil, List.append_assoc]
      at h₀ h₁ ⊢
    exact h₁.trans h₀
  · rw [BraidGroup.ofWord_append]; exact mul_mem hi hy

/-! ### Retraction of bundles -/

/-- A run of pairs and one end, read from either side. -/
theorem cons_pairEnds_replicate (a : TangleEnd Unit) : ∀ l,
    a :: pairEnds (List.replicate l a) = pairEnds (List.replicate l a.flip) ++ [a]
  | 0 => rfl
  | l + 1 => by simp [List.replicate_succ, pairEnds, cons_pairEnds_replicate a l]

variable (i l j : ℕ)

/-- The group of `l` maxima between `i` and `j` others. -/
abbrev capsBetween : Word :=
  (pairCaps (List.replicate l downEnd)).map
    (Slice.whisker · (shortCircuitLine i) (pairEnds (List.replicate j downEnd)))

/-- The group of `l` minima between `i` and `j` others. -/
abbrev cupsBetween : Word :=
  (pairCups (List.replicate l upEnd)).map
    (Slice.whisker · (pairEnds (List.replicate i upEnd)) (shortCircuitLine j))

/-- The maxima may be reached through any group of them. -/
theorem plainIsotopic_shortCircuitTop_between :
    PlainIsotopic (shortCircuitLine (i + (l + j))) [downEnd] (shortCircuitTop (i + (l + j)))
      (capsBetween i l j ++ shortCircuitTop (i + j)) := by
  have c := ((wordIsotopic_comm (isPath_pairCaps (List.replicate l downEnd))
    (isPath_pairCaps (List.replicate j downEnd)) []).plain).whisker (shortCircuitLine i) []
  have h := ((c.cast (s' := shortCircuitLine (i + (l + j))) (t' := shortCircuitLine i)
    (by simp [shortCircuitLine_add_top, List.replicate_add, pairEnds_append,
      -List.replicate_append_replicate]) (by simp)).append
    (.refl (isPath_shortCircuitTop i))).symm
  simp only [shortCircuitTop_add, List.replicate_add, pairCaps_append, List.map_append,
    map_whisker_map_whisker, List.nil_append, List.append_nil, List.append_assoc,
    map_whisker_nil] at h ⊢
  simpa [capsBetween, Function.comp_def, Slice.whisker_whisker] using h

/-- The minima may be reached through any group of them. -/
theorem plainIsotopic_shortCircuitBottom_between :
    PlainIsotopic [downEnd] (shortCircuitLine (i + (l + j))) (shortCircuitBottom (i + (l + j)))
      (shortCircuitBottom (i + j) ++ cupsBetween i l j) := by
  have hl := ((plainIsotopic_shortCircuitBottom l).symm.cast rfl
    (shortCircuitLine_eq_bottom l)).append
      ((PlainIsotopic.refl ((isPath_shortCircuitBottom j).whisker
        (pairEnds (List.replicate l upEnd)) [])).cast
          (s' := pairEnds (List.replicate l upEnd) ++ [downEnd])
          (t' := shortCircuitLine (l + j)) (by simp) (by simp [shortCircuitLine_add_bottom]))
  have c := ((wordIsotopic_comm (isPath_pairCups (List.replicate l upEnd))
    (isPath_shortCircuitBottom j) []).plain).cast (s' := [downEnd])
      (t' := shortCircuitLine (l + j)) rfl (by simp [shortCircuitLine_add_bottom])
  simp only [List.nil_append, List.append_nil, map_whisker_nil] at hl c
  have e := ((plainIsotopic_shortCircuitBottom_add l j).symm.trans (hl.trans c)).whisker
    (pairEnds (List.replicate i upEnd)) []
  have h := (plainIsotopic_shortCircuitBottom_add i (l + j)).symm.trans
    (((PlainIsotopic.refl (isPath_shortCircuitBottom i)).cast rfl
      (shortCircuitLine_eq_bottom i)).append (e.cast
        (s' := pairEnds (List.replicate i upEnd) ++ [downEnd])
        (t' := shortCircuitLine (i + (l + j))) (by simp)
        (by simp [shortCircuitLine_add_bottom])))
  have pC : IsPath (shortCircuitLine (i + j)) (cupsBetween i l j)
      (shortCircuitLine (i + (l + j))) := by
    have := (isPath_pairCups (List.replicate l upEnd)).whisker
      (pairEnds (List.replicate i upEnd)) (shortCircuitLine j)
    simpa [cupsBetween, shortCircuitLine_add_bottom] using this
  have k := (plainIsotopic_shortCircuitBottom_add i j).append (PlainIsotopic.refl pC)
  simp only [cupsBetween, List.map_append, map_whisker_map_whisker, List.append_nil,
    List.append_assoc] at h k ⊢
  exact h.trans k

variable {i l j}

/-- Words that retract to one word at a group of maxima agree under all of them. -/
theorem plainIsotopic_top_of_retract {m K : ℕ} (hm : i + j = m) (hK : i + (l + j) = K)
    {w : BraidWord (2 * m + 1)} {y z : BraidWord (2 * K + 1)}
    (hy : PlainIsotopic (shortCircuitLine K) (shortCircuitLine m)
      (braidSlices (shortCircuitLine K) y ++ capsBetween i l j)
      (capsBetween i l j ++ braidSlices (shortCircuitLine m) w))
    (hz : PlainIsotopic (shortCircuitLine K) (shortCircuitLine m)
      (braidSlices (shortCircuitLine K) z ++ capsBetween i l j)
      (capsBetween i l j ++ braidSlices (shortCircuitLine m) w))
    (ey : ofWord y ∈ pureBraidGroup _) (ez : ofWord z ∈ pureBraidGroup _) :
    PlainIsotopic (shortCircuitLine K) [downEnd]
      (braidSlices (shortCircuitLine K) y ++ shortCircuitTop K)
      (braidSlices (shortCircuitLine K) z ++ shortCircuitTop K) := by
  subst hm hK
  have hp := plainIsotopic_shortCircuitTop_between i l j
  have h : ∀ {u : BraidWord (2 * (i + (l + j)) + 1)}, ofWord u ∈ pureBraidGroup _ →
      PlainIsotopic (shortCircuitLine (i + (l + j))) (shortCircuitLine (i + j))
        (braidSlices (shortCircuitLine (i + (l + j))) u ++ capsBetween i l j)
        (capsBetween i l j ++ braidSlices (shortCircuitLine (i + j)) w) →
      PlainIsotopic (shortCircuitLine (i + (l + j))) [downEnd]
        (braidSlices (shortCircuitLine (i + (l + j))) u ++ shortCircuitTop (i + (l + j)))
        (capsBetween i l j ++ braidSlices (shortCircuitLine (i + j)) w ++
          shortCircuitTop (i + j)) := fun {u} eu hu => by
    have h₁ := (PlainIsotopic.refl ((isPath_braidSlices (Coupon := NoCoupon Unit)
      (shortCircuitLine (i + (l + j))) u).trans_eq
        (braidEnds_of_pure (length_shortCircuitLine _) eu))).append hp
    have h₂ := hu.append (PlainIsotopic.refl (isPath_shortCircuitTop (i + j)))
    simp only [List.append_assoc] at h₁ h₂ ⊢
    exact h₁.trans h₂
  exact (h ey hy).trans (h ez hz).symm

/-- Words that retract to one word at a group of minima agree over all of them. -/
theorem plainIsotopic_bottom_of_retract {m K : ℕ} (hm : i + j = m) (hK : i + (l + j) = K)
    {w : BraidWord (2 * m + 1)} {y z : BraidWord (2 * K + 1)}
    (hy : PlainIsotopic (shortCircuitLine m) (shortCircuitLine K)
      (braidSlices (shortCircuitLine m) w ++ cupsBetween i l j)
      (cupsBetween i l j ++ braidSlices (shortCircuitLine K) y))
    (hz : PlainIsotopic (shortCircuitLine m) (shortCircuitLine K)
      (braidSlices (shortCircuitLine m) w ++ cupsBetween i l j)
      (cupsBetween i l j ++ braidSlices (shortCircuitLine K) z))
    (ey : ofWord y ∈ pureBraidGroup _) (ez : ofWord z ∈ pureBraidGroup _) :
    PlainIsotopic [downEnd] (shortCircuitLine K)
      (shortCircuitBottom K ++ braidSlices (shortCircuitLine K) y)
      (shortCircuitBottom K ++ braidSlices (shortCircuitLine K) z) := by
  subst hm hK
  have hp := plainIsotopic_shortCircuitBottom_between i l j
  have h : ∀ {u : BraidWord (2 * (i + (l + j)) + 1)}, ofWord u ∈ pureBraidGroup _ →
      PlainIsotopic (shortCircuitLine (i + j)) (shortCircuitLine (i + (l + j)))
        (braidSlices (shortCircuitLine (i + j)) w ++ cupsBetween i l j)
        (cupsBetween i l j ++ braidSlices (shortCircuitLine (i + (l + j))) u) →
      PlainIsotopic [downEnd] (shortCircuitLine (i + (l + j)))
        (shortCircuitBottom (i + (l + j)) ++ braidSlices (shortCircuitLine (i + (l + j))) u)
        (shortCircuitBottom (i + j) ++
          (braidSlices (shortCircuitLine (i + j)) w ++ cupsBetween i l j)) := fun {u} eu hu => by
    have h₁ := hp.append (PlainIsotopic.refl ((isPath_braidSlices (Coupon := NoCoupon Unit)
      (shortCircuitLine (i + (l + j))) u).trans_eq
        (braidEnds_of_pure (length_shortCircuitLine _) eu)))
    have h₂ := (PlainIsotopic.refl (isPath_shortCircuitBottom (i + j))).append hu.symm
    simp only [List.append_assoc] at h₁ h₂ ⊢
    exact h₁.trans h₂
  exact (h ey hy).trans (h ez hz).symm

section Retract

variable {m K : ℕ} {w : BraidWord (2 * m + 1)} (hw : ofWord w ∈ pureBraidGroup (2 * m + 1))
  (h : 2 * K + 1 + 1 = 2 * m + 1 + (2 * l + 1))
include hw

/-- The strand at an even place retracts at the maxima and at the minima on its sides. -/
theorem retract_even (hm : i + j = m) (hi : 2 * i < 2 * m + 1) :
    PlainIsotopic (shortCircuitLine K) (shortCircuitLine m)
        (braidSlices (shortCircuitLine K) (cableWord h ⟨2 * i, hi⟩ w) ++ capsBetween i l j)
        (capsBetween i l j ++ braidSlices (shortCircuitLine m) w) ∧
      PlainIsotopic (shortCircuitLine m) (shortCircuitLine K)
        (braidSlices (shortCircuitLine m) w ++ cupsBetween i l j)
        (cupsBetween i l j ++ braidSlices (shortCircuitLine K) (cableWord h ⟨2 * i, hi⟩ w)) := by
  obtain rfl : K = l + m := by omega
  subst hm
  let L := pairEnds (List.replicate i upEnd)
  let R := pairEnds (List.replicate j downEnd)
  have hR : downEnd :: R = shortCircuitLine j := by simp [R, shortCircuitLine_eq_top]
  have hK : L ++ (shortCircuitLine l ++ R) = shortCircuitLine (l + (i + j)) := by
    rw [show l + (i + j) = i + (l + j) by omega, shortCircuitLine_add_bottom,
      shortCircuitLine_add_top]
  have hm : L ++ ([downEnd] ++ R) = shortCircuitLine (i + j) := by
    rw [shortCircuitLine_add_bottom, List.singleton_append, hR]
  have hs : (L ++ downEnd :: R).length = 2 * (i + j) + 1 := by simp [L, R]; omega
  have hp : L.length = (⟨2 * i, hi⟩ : Fin (2 * (i + j) + 1)).1 := by simp [L]
  have hv : IsPath (shortCircuitLine l)
      ((pairCaps (List.replicate l downEnd)).map (Slice.whisker · [downEnd] [])) [downEnd] := by
    simpa [shortCircuitLine_eq_top] using
      (isPath_pairCaps (List.replicate l downEnd)).whisker [downEnd] []
  have hu : IsPath [downEnd]
      ((pairCups (List.replicate l upEnd)).map (Slice.whisker · [] [downEnd]))
      (shortCircuitLine l) := by
    simpa [shortCircuitLine_eq_bottom] using
      (isPath_pairCups (List.replicate l upEnd)).whisker [] [downEnd]
  have hc : ∀ (d : ℕ) (hd : 2 * (l + (i + j)) + 1 + 1 = 2 * (i + j) + 1 + d),
      cableWord hd ⟨2 * i, hi⟩ w = cableWord h ⟨2 * i, hi⟩ w := fun d hd => by
    obtain rfl : d = 2 * l + 1 := by omega
    rfl
  have e₁ := ((wordIsotopic_cableWord_of_pure (Coupon := NoCoupon Unit) hs hp hw
    (shortCircuitLine l) (M := 2 * (l + (i + j)) + 1) (by simp; omega)).2 [downEnd]
      (M' := 2 * (i + j) + 1) (by simp) _ hv).plain
  have e₂ := ((wordIsotopic_cableWord_of_pure (Coupon := NoCoupon Unit) hs hp hw
    [downEnd] (M := 2 * (i + j) + 1) (by simp)).2 (shortCircuitLine l)
      (M' := 2 * (l + (i + j)) + 1) (by simp; omega) _ hu).plain
  simp only [hK, hm, hc, List.length_singleton, cableWord_one, map_whisker_map_whisker,
    List.append_nil, List.nil_append] at e₁ e₂
  refine ⟨?_, ?_⟩
  · simpa [capsBetween, L, R, shortCircuitLine_eq_bottom] using e₁
  · simpa [cupsBetween, L, hR] using e₂

/-- The strand at an odd place retracts at the maxima on its left and at the minima on its
right. -/
theorem retract_odd (hm : i + (1 + j) = m) (hi : 2 * i + 1 < 2 * m + 1) :
    PlainIsotopic (shortCircuitLine K) (shortCircuitLine m)
        (braidSlices (shortCircuitLine K) (cableWord h ⟨2 * i + 1, hi⟩ w) ++
          capsBetween i l (1 + j))
        (capsBetween i l (1 + j) ++ braidSlices (shortCircuitLine m) w) ∧
      PlainIsotopic (shortCircuitLine m) (shortCircuitLine K)
        (braidSlices (shortCircuitLine m) w ++ cupsBetween (i + 1) l j)
        (cupsBetween (i + 1) l j ++
          braidSlices (shortCircuitLine K) (cableWord h ⟨2 * i + 1, hi⟩ w)) := by
  obtain rfl : K = l + m := by omega
  subst hm
  let L := shortCircuitLine i
  let R := shortCircuitLine j
  let t := pairEnds (List.replicate l downEnd) ++ [upEnd]
  have hR : upEnd :: R = pairEnds (List.replicate (1 + j) downEnd) := by
    simp [R, Nat.add_comm 1 j, List.replicate_succ, pairEnds, TangleEnd.flip,
      shortCircuitLine_eq_top]
  have hL : L ++ [upEnd] = pairEnds (List.replicate (i + 1) upEnd) := by
    simp [L, List.replicate_add, pairEnds_append, pairEnds, TangleEnd.flip,
      shortCircuitLine_eq_bottom, -List.replicate_append_replicate]
  have hm : L ++ ([upEnd] ++ R) = shortCircuitLine (i + (1 + j)) := by
    rw [shortCircuitLine_add_top, List.singleton_append, hR]
  have hK : L ++ (t ++ R) = shortCircuitLine (l + (i + (1 + j))) := by
    rw [show l + (i + (1 + j)) = i + (l + (1 + j)) by omega, shortCircuitLine_add_top]
    simp only [t, L, List.append_assoc, List.singleton_append, hR]
    simp [List.replicate_add, pairEnds_append, -List.replicate_append_replicate]
  have hs : (L ++ upEnd :: R).length = 2 * (i + (1 + j)) + 1 := by simp [L, R]; omega
  have hp : L.length = (⟨2 * i + 1, hi⟩ : Fin (2 * (i + (1 + j)) + 1)).1 := by simp [L]
  have hv : IsPath t ((pairCaps (List.replicate l downEnd)).map (Slice.whisker · [] [upEnd]))
      [upEnd] := by
    simpa [t] using (isPath_pairCaps (List.replicate l downEnd)).whisker [] [upEnd]
  have hu : IsPath [upEnd] ((pairCups (List.replicate l upEnd)).map (Slice.whisker · [upEnd] []))
      t := by
    have := (isPath_pairCups (List.replicate l upEnd)).whisker [upEnd] []
    simp only [List.append_nil, List.singleton_append, cons_pairEnds_replicate upEnd l] at this
    simpa [t, TangleEnd.flip] using this
  have hc : ∀ (d : ℕ) (hd : 2 * (l + (i + (1 + j))) + 1 + 1 = 2 * (i + (1 + j)) + 1 + d),
      cableWord hd ⟨2 * i + 1, hi⟩ w = cableWord h ⟨2 * i + 1, hi⟩ w := fun d hd => by
    obtain rfl : d = 2 * l + 1 := by omega
    rfl
  have e₁ := ((wordIsotopic_cableWord_of_pure (Coupon := NoCoupon Unit) hs hp hw
    t (M := 2 * (l + (i + (1 + j))) + 1) (by simp [t]; omega)).2 [upEnd]
      (M' := 2 * (i + (1 + j)) + 1) (by simp) _ hv).plain
  have e₂ := ((wordIsotopic_cableWord_of_pure (Coupon := NoCoupon Unit) hs hp hw
    [upEnd] (M := 2 * (i + (1 + j)) + 1) (by simp)).2 t
      (M' := 2 * (l + (i + (1 + j))) + 1) (by simp [t]; omega) _ hu).plain
  simp only [hK, hm, hc, List.length_singleton, cableWord_one, map_whisker_map_whisker,
    List.append_nil, List.nil_append] at e₁ e₂
  refine ⟨?_, ?_⟩
  · simpa [capsBetween, L, hR] using e₁
  · simpa [cupsBetween, R, hL] using e₂

/-- The word moved to the right retracts at the minima on its left. -/
theorem retract_shift (hK : 2 * l + (2 * m + 1) ≤ 2 * (l + m) + 1) :
    PlainIsotopic (shortCircuitLine m) (shortCircuitLine (l + m))
      (braidSlices (shortCircuitLine m) w ++ cupsBetween 0 l m)
      (cupsBetween 0 l m ++ braidSlices (shortCircuitLine (l + m)) (shiftWord (2 * l) hK w)) := by
  have ew := braidEnds_of_pure (s := shortCircuitLine m) (length_shortCircuitLine m) hw
  obtain ⟨-, e⟩ := braidSlices_shiftWord_of_eq (Coupon := NoCoupon Unit) (i := 2 * l)
    (L := pairEnds (List.replicate l upEnd)) (R := []) (by simp) (by simp) hK ew
  have c := (wordIsotopic_comm (isPath_pairCups (List.replicate l upEnd))
    ((isPath_braidSlices (Coupon := NoCoupon Unit) (shortCircuitLine m) w).trans_eq ew) []).plain
  simp only [List.append_nil, List.nil_append, map_whisker_nil, ← shortCircuitLine_add_bottom]
    at c e
  simpa [cupsBetween, pairEnds, e] using c.symm

/-- The word with straight strands on its right retracts at the maxima on its right. -/
theorem retract_inclusion (e : m + l = K) (hK : 0 + (2 * m + 1) ≤ 2 * K + 1) :
    PlainIsotopic (shortCircuitLine K) (shortCircuitLine m)
      (braidSlices (shortCircuitLine K) (shiftWord 0 hK w) ++ capsBetween m l 0)
      (capsBetween m l 0 ++ braidSlices (shortCircuitLine m) w) := by
  subst e
  have ew := braidEnds_of_pure (s := shortCircuitLine m) (length_shortCircuitLine m) hw
  obtain ⟨-, e⟩ := braidSlices_shiftWord_of_eq (Coupon := NoCoupon Unit) (i := 0)
    (L := []) (R := pairEnds (List.replicate l downEnd)) rfl (by simp) hK ew
  have c := (wordIsotopic_comm ((isPath_braidSlices (Coupon := NoCoupon Unit)
    (shortCircuitLine m) w).trans_eq ew) (isPath_pairCaps (List.replicate l downEnd)) []).plain
  simp only [List.append_nil, List.nil_append, map_whisker_nil, ← shortCircuitLine_add_top] at c e
  simpa [capsBetween, pairEnds, e] using c

end Retract

/-- **Shifting.** A braid of `γₙ` moved to the right is a twist of the same braid with straight
strands added on the right. -/
theorem exists_isGammaTwist_shift {n k : ℕ} (l : ℕ) {β : BraidGroup (2 * k + 1)}
    (hβ : β ∈ pureGamma n (2 * k + 1)) :
    IsGammaTwist n (l + k) (BraidGroup.shift (2 * l) (by omega) β)
      (BraidGroup.shift 0 (by omega) β) := by
  obtain ⟨w, rfl, hw⟩ := exists_word_cableWord_mem_pureGamma n hβ
  have hp := pureGamma_le_pure n _ hβ
  have h : 2 * (l + k) + 1 + 1 = 2 * k + 1 + (2 * l + 1) := by omega
  have key : ∀ i (hi : i ≤ k), IsGammaTwist n (l + k)
      (BraidGroup.shift (2 * l) (by omega) (ofWord w))
      (ofWord (cableWord h ⟨2 * i, by omega⟩ w)) := by
    intro i
    induction i with
    | zero =>
      intro _
      have hg := shift_mem_pureGamma (k := 2 * l) (N := 2 * (l + k) + 1) (by omega) hβ
      rw [← ofWord_shiftWord (2 * l) (by omega) w] at hg ⊢
      exact isGammaTwist_of_bottom hg (hw _ _ h _)
        (plainIsotopic_bottom_of_retract (zero_add k) (zero_add (l + k))
          (retract_shift hp (by omega)) (retract_even (i := 0) hp h (zero_add k) (by omega)).2
          (pureGamma_le_pure n _ hg) (cableWord_mem_pure h _ hp))
    | succ i ih =>
      intro hi
      obtain ⟨j, rfl⟩ : ∃ j, k = i + (1 + j) := ⟨k - i - 1, by omega⟩
      have pe := fun p => cableWord_mem_pure h p hp
      exact ((ih (by omega)).trans (isGammaTwist_of_top (hw _ _ h _) (hw _ _ h _)
        (plainIsotopic_top_of_retract (j := 1 + j) rfl (by omega)
          (retract_even (i := i) hp h rfl (by omega)).1
          (retract_odd (i := i) hp h rfl (by omega)).1 (pe _) (pe _)))).trans
        (isGammaTwist_of_bottom (hw _ _ h _) (hw _ _ h _)
          (plainIsotopic_bottom_of_retract (i := i + 1) (j := j) (by omega) (by omega)
            (retract_odd (i := i) hp h rfl (by omega)).2
            (retract_even (i := i + 1) hp h (by omega) (by omega)).2 (pe _) (pe _)))
  refine (key k le_rfl).trans ?_
  have hg := shift_mem_pureGamma (k := 0) (N := 2 * (l + k) + 1) (by omega) hβ
  rw [← ofWord_shiftWord 0 (by omega) w] at hg ⊢
  refine isGammaTwist_of_top (hw _ _ h _) hg
    (plainIsotopic_top_of_retract (i := k) (j := 0) rfl (by omega)
      (retract_even hp h rfl (by omega)).1 (retract_inclusion hp (by omega) (by omega))
      (cableWord_mem_pure h _ hp) (pureGamma_le_pure n _ hg))

end Canon.SlicedTangle
