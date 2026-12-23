import Canon.Other.Proofs.Lemmas.FiniteType.Circle.SeriesAction
import Canon.Other.Proofs.Lemmas.FiniteType.Completion.DegreeCongruence
import Canon.Other.Proofs.Lemmas.FiniteType.Gluing.ChordRealisation
import Canon.Other.Proofs.Lemmas.FiniteType.Gluing.GluedDeframing

/-!
# Deframed series of chords and kinks, glued

The deframing of a glued combination of words in chords between strands is the glued value of the
same combination at the deframed chords. An exponential of kinks on strands glues to framing
factors at their circles.

## Main definitions

* `Canon.FiniteType.ChordSeries.kinkSum`: half-integral multiples of the kinks.

## Main results

* `Canon.FiniteType.FramedChordSpace.deframeOnComponents_glue_chordLift`
* `Canon.FiniteType.FramedChordSpace.glue_component_exp_kinkSum_mul`
-/

noncomputable section

namespace Canon.FiniteType

open Gluing

variable {N k : ℕ} {p : Fin k → List (Fin N × Bool)} {c : Fin N → Fin k} {ε : Fin N → Bool}

namespace ChordSeries

/-- A product of series of order one has only its part in that many chords. -/
theorem component_prod_eq_zero {R : Type*} [CommRing R] {n : ℕ} (x : Fin n → ChordSeries R N)
    (hx : ∀ j l, l ≠ 1 → component R N l (x j) = 0) {m : ℕ} (hm : m ≠ n) :
    component R N m (List.ofFn x).prod = 0 := by
  induction n generalizing m with
  | zero =>
    rw [List.ofFn_zero, List.prod_nil, component, LinearMap.comp_apply,
      GradedCompletion.component_one, if_neg hm, map_zero]
  | succ n ih =>
    rw [List.ofFn_succ, List.prod_cons, component_mul_eq_sum]
    refine Finset.sum_eq_zero fun ⟨⟨a, b⟩, hab⟩ _ => ?_
    rw [Finset.mem_antidiagonal] at hab
    by_cases ha : a = 1
    · rw [ih _ (fun j => hx j.succ) (by omega : b ≠ n), map_zero, map_zero]
    · rw [hx 0 a ha, map_zero, LinearMap.zero_apply, map_zero]

/-- Half-integral multiples of the kinks on the strands. -/
def kinkSum (w : Fin N → ℤ) : ChordSeries ℂ N :=
  ∑ s, ((w s : ℂ) / 2) • singleChord s s

/-- A combination of kinks has no constant part. -/
theorem component_zero_kinkSum (w : Fin N → ℤ) :
    GradedCompletion.component 0 (kinkSum w) = 0 := by
  simp [kinkSum, component_zero_singleChord]

/-- A combination of kinks is central. -/
theorem commute_kinkSum (w : Fin N → ℤ) (x : ChordSeries ℂ N) : Commute (kinkSum w) x :=
  Commute.sum_left _ _ _ fun s _ => (commute_singleChord_self s x).smul_left _

/-- The exponential of a combination of kinks is central. -/
theorem commute_exp_kinkSum (w : Fin N → ℤ) (x : ChordSeries ℂ N) :
    Commute (GradedCompletion.exp (kinkSum w) (component_zero_kinkSum w)) x :=
  commute_evalSeries _ (commute_kinkSum w x) _

/-- Exponentials of combinations of kinks multiply by adding. -/
theorem exp_kinkSum_add (v w : Fin N → ℤ) :
    GradedCompletion.exp (kinkSum (v + w)) (component_zero_kinkSum _) =
      GradedCompletion.exp (kinkSum v) (component_zero_kinkSum v) *
        GradedCompletion.exp (kinkSum w) (component_zero_kinkSum w) := by
  rw [← GradedCompletion.exp_add_of_commute _ _ (commute_kinkSum v _)]
  refine GradedCompletion.exp_congr ?_ _
  simp [kinkSum, ← Finset.sum_add_distrib, add_div, add_smul]

end ChordSeries

/-- Framing factors multiply by adding the framings. -/
theorem framingFactor_add (a b : ℤ) :
    framingFactor (a + b) = framingFactor a * framingFactor b := by
  rw [framingFactor, framingFactor, framingFactor,
    ← GradedCompletion.exp_add_of_commute _ _ (Commute.all _ _)]
  refine GradedCompletion.exp_congr ?_ _
  rw [← add_smul]
  congr 1
  push_cast
  ring

/-- The framing factor of zero is one. -/
theorem framingFactor_zero : framingFactor 0 = 1 := by
  rw [framingFactor, GradedCompletion.exp_congr (y := 0) (by simp) _]
  exact GradedCompletion.exp_zero

namespace FramedChordSpace

open ChordSeries

/-- Deframing a glued combination of words evaluates it at the deframed chords. -/
theorem deframeOnComponents_glue_chordLift (hc : RunsThrough p c ε) (hp : IsGluing p)
    (u : FreeAlgebra ℂ (StrandPair N)) (m : ℕ) :
    ChordSpace.deframeOnComponents (ChordSpace.ofFramed ℂ
        (glue hp (ChordSeries.component ℂ N m (chordLift u)))) =
      glue hp (ChordSeries.component ℂ N m (familyLift (deframedChord c ε) u)) := by
  have htop : u ∈ Subalgebra.toSubmodule
      (Algebra.adjoin ℂ (Set.range (FreeAlgebra.ι ℂ (X := StrandPair N)))) := by
    rw [FreeAlgebra.adjoin_range_ι]; trivial
  rw [Algebra.adjoin_eq_span] at htop
  induction htop using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨l, hl, rfl⟩ := Submonoid.exists_list_of_mem_closure hx
    obtain ⟨u, rfl⟩ : ∃ u : List (StrandPair N), u.map (FreeAlgebra.ι ℂ) = l :=
      (Set.range_list_map (FreeAlgebra.ι ℂ)).ge hl
    obtain ⟨n, q, rfl⟩ : ∃ n, ∃ q : Fin n → StrandPair N, List.ofFn q = u :=
      ⟨_, u.get, List.ofFn_get u⟩
    simp only [familyLift, chordLift, map_list_prod, List.map_ofFn, Function.comp_def,
      FreeAlgebra.lift_ι_apply]
    rcases eq_or_ne m n with rfl | hm
    · rw [(component_prod_singleChord fun j => ((q j).1.1, (q j).1.2)).1]
      exact deframeOnComponents_glue_stackedChords hc hp _
    · rw [component_prod_eq_zero _ (fun j l hl => component_singleChord_of_ne _ _ hl) hm,
        component_prod_eq_zero _ (fun j l hl => ?_) hm]
      · simp
      · rw [deframedChord, map_sub, component_singleChord_of_ne _ _ hl]
        split_ifs <;> simp [component_singleChord_of_ne _ _ hl]
  | zero => simp
  | add x y _ _ hx hy => simp only [map_add, hx, hy]
  | smul r x _ hx => simp only [map_smul, hx]

/-- A power of a kink glues to the connected sum with that power of `Θ`. -/
theorem glue_component_kink_pow_mul (hc : RunsThrough p c ε) (hp : IsGluing p) (a : Fin N)
    (x : ChordSeries ℂ N) {l j n : ℕ} (h : j + l = n) :
    glue hp (ChordSeries.component ℂ N n (singleChord a a ^ l * x)) =
      connectSumAt (.inl (c a)) h (glue hp (ChordSeries.component ℂ N j x))
        (CircleChordSeries.component ℂ l (thetaSeries ^ l)) := by
  subst h
  induction l with
  | zero =>
    rw [pow_zero, pow_zero, one_mul, CircleChordSeries.component, LinearMap.comp_apply,
      GradedCompletion.component_one, if_pos rfl,
      show DirectSum.component ℂ ℕ (CircleChordSpace ℂ) 0 1 = circleOne from
        DirectSum.component.lof_self ℂ (M := CircleChordSpace ℂ) 0 _, connectSumAt_circleOne]
    rfl
  | succ l ih =>
    rw [pow_succ' (singleChord a a), mul_assoc]
    refine (glue_component_kink_mul hc hp a _ (j + l)).trans ?_
    rw [ih, pow_succ thetaSeries,
      CircleChordSeries.component_mul',
      Finset.sum_eq_single ⟨(l, 1), by simp⟩ (fun q _ hq => ?_)
        (fun h => absurd (Finset.mem_attach _ _) h)]
    · refine (connectSumAt_connectSumAt (X := Skeleton.circles k) _ _ _ rfl rfl _ _ _).trans ?_
      simp [thetaSeries]
    · obtain ⟨⟨i, i'⟩, hii⟩ := q
      have hi : i' ≠ 1 := fun h => hq (Subtype.ext (Prod.ext
        (by have := Finset.mem_antidiagonal.1 hii; dsimp only at h this ⊢; omega) h))
      rw [thetaSeries, CircleChordSeries.component_mk, Pi.single_eq_of_ne hi]
      simp

/-- An exponential of one kink glues to the framing factor at its circle. -/
theorem glue_component_exp_kink_mul (hc : RunsThrough p c ε) (hp : IsGluing p) (a : Fin N)
    (w : ℤ) (x : ChordSeries ℂ N) (m : ℕ)
    (h0 : GradedCompletion.component 0 (((w : ℂ) / 2) • singleChord (R := ℂ) a a) = 0) :
    glue hp (ChordSeries.component ℂ N m
        (GradedCompletion.exp (((w : ℂ) / 2) • singleChord a a) h0 * x)) =
      CircleChordSeries.connectSumAt (.inl (c a)) (framingFactor w)
        (fun i => glue hp (ChordSeries.component ℂ N i x)) m := by
  set E := ∑ l ∈ Finset.range (m + 1),
    ((l.factorial : ℂ)⁻¹ * ((w : ℂ) / 2) ^ l) • singleChord (R := ℂ) a a ^ l
  have hE := exp_sub_sum_mem_degreeGE ((w : ℂ) / 2) (singleChord a a) h0 m
  have hEx : ChordSeries.component ℂ N m
      (GradedCompletion.exp (((w : ℂ) / 2) • singleChord a a) h0 * x) =
        ChordSeries.component ℂ N m (E * x) := by
    rw [← sub_eq_zero, ← map_sub, ← sub_mul]
    exact ChordSeries.mem_degreeGE_iff.1 (GradedCompletion.mul_mem_degreeGE_right hE) m
      m.lt_succ_self
  rw [hEx, Finset.sum_mul, map_sum, map_sum, CircleChordSeries.connectSumAt,
    ← Finset.sum_attach (Finset.range (m + 1))]
  refine Finset.sum_bij' (fun l _ => ⟨(m - l.1, l.1), Finset.mem_antidiagonal.2
      (Nat.sub_add_cancel (Nat.lt_succ_iff.1 (Finset.mem_range.1 l.2)))⟩)
    (fun q _ => ⟨q.1.2, Finset.mem_range.2 (by
      have := Finset.mem_antidiagonal.1 q.2; omega)⟩)
    (fun _ _ => Finset.mem_attach _ _) (fun _ _ => Finset.mem_attach _ _) (fun _ _ => rfl)
    (fun q _ => Subtype.ext (Prod.ext (by
      have := Finset.mem_antidiagonal.1 q.2; dsimp only; omega) rfl)) fun l _ => ?_
  obtain ⟨l, hl⟩ := l
  rw [smul_mul_assoc, map_smul, map_smul, glue_component_kink_pow_mul hc hp a x
    (Nat.sub_add_cancel (Nat.lt_succ_iff.1 (Finset.mem_range.1 hl))), component_framingFactor,
    map_smul, div_eq_inv_mul (_ ^ l)]

/-- An exponential of kinks glues to the framing factors of the totals on the circles. -/
theorem glue_component_exp_kinkSum_mul (hc : RunsThrough p c ε) (hp : IsGluing p) (w : Fin N → ℤ)
    (x : ChordSeries ℂ N) :
    (fun m => glue hp (ChordSeries.component ℂ N m
        (GradedCompletion.exp (kinkSum w) (component_zero_kinkSum w) * x))) =
      (List.finRange k).foldr (fun i => CircleChordSeries.connectSumAt (.inl i)
        (framingFactor (∑ s with c s = i, w s)))
        fun m => glue hp (ChordSeries.component ℂ N m x) := by
  suffices key : ∀ S : Finset (Fin N), (fun m => glue hp (ChordSeries.component ℂ N m
      (GradedCompletion.exp (kinkSum fun s => if s ∈ S then w s else 0)
        (component_zero_kinkSum _) * x))) =
      (List.finRange k).foldr (fun i => CircleChordSeries.connectSumAt (.inl i)
        (framingFactor (∑ s ∈ S with c s = i, w s)))
        fun m => glue hp (ChordSeries.component ℂ N m x) by
    simpa using key Finset.univ
  intro S
  induction S using Finset.induction_on with
  | empty =>
    have h : GradedCompletion.exp (kinkSum fun s : Fin N => if s ∈ (∅ : Finset (Fin N)) then w s
        else 0) (component_zero_kinkSum _) = 1 := by
      rw [GradedCompletion.exp_congr (y := 0) (by simp [kinkSum]) _]
      exact GradedCompletion.exp_zero
    simp only [h, one_mul, Finset.filter_empty, Finset.sum_empty, framingFactor_zero]
    induction List.finRange k with
    | nil => rfl
    | cons i l ih => rw [List.foldr_cons, ← ih, CircleChordSeries.connectSumAt_one]
  | @insert a S ha ih =>
    have hsplit : (fun s => if s ∈ insert a S then w s else 0) =
        (fun s => if s = a then w a else 0) + fun s => if s ∈ S then w s else 0 :=
      funext fun s => by
      by_cases hs : s = a
      · subst hs; simp [ha]
      · simp [hs]
    have hone : GradedCompletion.exp (kinkSum fun s => if s = a then w a else 0)
        (component_zero_kinkSum _) = GradedCompletion.exp (((w a : ℂ) / 2) • singleChord a a)
          (by simp [component_zero_singleChord]) := by
      refine GradedCompletion.exp_congr ?_ _
      rw [kinkSum, Finset.sum_eq_single a (fun s _ hs => by simp [hs]) (by simp), if_pos rfl]
    have hstep : (fun m => glue hp (ChordSeries.component ℂ N m (GradedCompletion.exp
        (kinkSum fun s => if s ∈ insert a S then w s else 0) (component_zero_kinkSum _) * x))) =
        CircleChordSeries.connectSumAt (.inl (c a)) (framingFactor (w a))
          fun m => glue hp (ChordSeries.component ℂ N m (GradedCompletion.exp
            (kinkSum fun s => if s ∈ S then w s else 0) (component_zero_kinkSum _) * x)) := by
      funext m
      simp only [hsplit, exp_kinkSum_add, hone, mul_assoc]
      exact glue_component_exp_kink_mul hc hp a (w a) _ m _
    rw [hstep, ih, CircleChordSeries.connectSumAt_foldr (X := Skeleton.circles k) (ι := Fin k)
      (fun i => Sum.inl i) Sum.inl_injective (c a) _ _ (List.nodup_finRange _)
      (List.mem_finRange _)]
    refine List.foldr_ext _ _ _ fun i _ W => ?_
    congr 1
    rw [← framingFactor_add, Finset.filter_insert]
    by_cases hi : i = c a
    · rw [if_pos hi, if_pos hi.symm, Finset.sum_insert (by simp [ha]), add_comm]
    · rw [if_neg hi, if_neg (Ne.symm hi)]

end FramedChordSpace

end Canon.FiniteType
