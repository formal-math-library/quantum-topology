/-
Closed paths reduced cyclically, and connected thickenings.
-/
import Canon.Lemmas.Surface.FatGraph.BesideLoop
import Canon.Lemmas.Surface.FatGraph.Faithful

/-!
# Cyclic reduction of closed paths

* `Surface.FatGraph.exists_isReduced_loopHomotopic`: every closed path has a cyclically reduced
  one with a freely homotopic loop, made of some of its darts.
* `Surface.FatGraph.eq_univ_of_preconnectedSpace`: a graph with connected thickening is connected.
-/

noncomputable section

open unitInterval Set Function
open scoped NNReal

namespace Surface

namespace FatGraph

variable {G : FatGraph} {u v : G.Dart} {l l' : List G.Dart}

/-- Paths homotopic relative to their ends have freely homotopic loops. -/
theorem loopHomotopic_walkLoop_of_homotopicRel (h : G.IsWalk u l u) (h' : G.IsWalk u l' u)
    (hh : h.toMap.HomotopicRel h'.toMap {0, 1}) :
    LoopHomotopic (G.walkLoop u l) (G.walkLoop u l') := by
  obtain ⟨K⟩ := hh
  let c : ℝ → I := projIcc 0 1 zero_le_one
  have hval : ∀ {m : List G.Dart} (hm : G.IsWalk u m u) (t : ℝ),
      hm.toMap (c (Int.fract t)) = G.pathPoint u m (m.length * Int.fract t) := fun hm t => by
    rw [IsWalk.toMap_apply, show c (Int.fract t) = _ from projIcc_of_mem zero_le_one
      ⟨Int.fract_nonneg t, (Int.fract_lt_one t).le⟩]
  refine ⟨fun q => G.toThickening (K (c q.1, c (Int.fract q.2))), ?_, fun t => ?_, fun t => ?_,
    fun s t => by simp [Int.fract_add_one]⟩
  · refine ContinuousOn.comp_fract' (f := fun s t : ℝ => G.toThickening (K (c s, c t)))
      (G.toThickening.continuous.comp (K.continuous.comp
        ((continuous_projIcc.comp continuous_fst).prodMk
          (continuous_projIcc.comp continuous_snd)))).continuousOn fun s => ?_
    refine congrArg G.toThickening ?_
    simp only [c, projIcc_left, projIcc_right]
    refine (K.eq_fst _ (mem_insert 0 _)).trans
      (Eq.trans ?_ (K.eq_fst _ (mem_insert_of_mem _ rfl)).symm)
    rw [h.toMap_zero, h.toMap_one]
  · simp only [c, projIcc_left]
    exact congrArg G.toThickening ((K.map_zero_left _).trans (hval h t))
  · simp only [c, projIcc_right]
    exact congrArg G.toThickening ((K.map_one_left _).trans (hval h' t))

/-- Every closed path has a cyclically reduced one with a freely homotopic loop, made of some of
its darts. -/
theorem exists_isReduced_loopHomotopic (h : G.IsWalk u l u) :
    ∃ v m, G.IsWalk v m v ∧ G.IsReduced (m ++ m) ∧ (∀ x ∈ m, x ∈ l) ∧
      LoopHomotopic (G.walkLoop u l) (G.walkLoop v m) := by
  induction hn : l.length using Nat.strong_induction_on generalizing u l with
  | _ n ih =>
  subst hn
  by_cases hr : G.IsReduced l
  swap
  · obtain ⟨x, hx, hx'⟩ : ∃ x, G.Cancels l x ∧ Relation.ReflTransGen G.Cancels x (G.reduce l) := by
      rcases (reflTransGen_cancels_reduce l).cases_head with he | hxy
      · exact absurd (he ▸ isReduced_reduce l) hr
      · exact hxy
    obtain ⟨p, q, a⟩ := hx
    have hw := h.of_cancels (Cancels.intro p q a)
    obtain ⟨v, m, hv, hm, hsub, hh⟩ := ih (p ++ q).length (by simp) hw rfl
    refine ⟨v, m, hv, hm, fun y hy => ?_, (loopHomotopic_walkLoop_of_homotopicRel h hw
      (h.homotopicRel_of_pathEquiv hw (Cancels.intro p q a).pathEquiv)).trans hh⟩
    have := hsub y hy
    simp only [List.mem_append, List.mem_cons] at this ⊢
    tauto
  by_cases hd : G.IsReduced (l ++ l)
  · exact ⟨u, l, h, hd, fun y hy => hy,
      LoopHomotopic.refl (continuous_walkLoop h) (periodic_walkLoop u l)⟩
  -- the path ends by running back along its first dart
  obtain ⟨a, m, b, rfl, hb⟩ : ∃ a m b, l = a :: (m ++ [b]) ∧ a = G.τ b := by
    rw [isReduced_append_iff] at hd
    push Not at hd
    obtain ⟨x, hx, y, hy, hxy⟩ := hd hr hr
    match l, hx, hy with
    | [_], hx, hy =>
      obtain rfl : x = y := (Option.some.inj hx).symm.trans (Option.some.inj hy)
      exact absurd hxy.symm (G.τ_ne _)
    | a :: b :: t, hx, hy =>
      obtain rfl : a = y := Option.some.inj hy
      refine ⟨a, (b :: t).dropLast, x, ?_, hxy⟩
      rw [Option.mem_def, List.getLast?_cons_cons,
        List.getLast?_eq_some_getLast (List.cons_ne_nil b t), Option.some.injEq] at hx
      rw [← hx, List.dropLast_append_getLast]
  obtain rfl : b = G.τ a := by rw [hb, G.τ_τ]
  obtain ⟨w, hm, hbw⟩ := isWalk_append.1 h.2
  have hmw : G.IsWalk (G.τ a) m (G.τ a) := hm.congr_end hbw.1
  obtain ⟨v, m', hv, hm', hsub, hh⟩ := ih m.length (by simp) hmw rfl
  refine ⟨v, m', hv, hm', fun y hy => ?_, LoopHomotopic.trans ?_ hh⟩
  · exact List.mem_cons_of_mem a (List.mem_append_left _ (hsub y hy))
  set L : ℝ := ((a :: (m ++ [G.τ a])).length : ℝ) with hL
  have hLm : L = (m.length : ℝ) + 2 := by simp [hL]; ring
  let c : ℝ → ℝ := fun s => (projIcc 0 1 zero_le_one s : ℝ)
  have hend : ∀ s ∈ Icc (0 : ℝ) 1, G.pathPoint u (a :: (m ++ [G.τ a])) (L - s) =
      G.pathPoint u (a :: (m ++ [G.τ a])) s := fun s hs => by
    have hs' : 1 - s ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hs.2], by linarith [hs.1]⟩
    rw [h.pathPoint_cons_of_le hs.2,
      h.pathPoint_cons_of_ge (by linarith [hs.2, (Nat.cast_nonneg m.length : (0 : ℝ) ≤ _)]),
      hm.pathPoint_append_of_ge hbw (by linarith [hs.2]),
      hbw.pathPoint_cons_of_le (by linarith [hs.1]),
      show L - s - 1 - (m.length : ℝ) = 1 - s by rw [hLm]; ring, ← mk_τ a,
      projIcc_of_mem zero_le_one hs, projIcc_of_mem zero_le_one hs']
    congr 1
  refine ⟨fun q => G.toThickening (G.pathPoint u (a :: (m ++ [G.τ a]))
      (c q.1 + (L - 2 * c q.1) * Int.fract q.2)), ?_, fun t => ?_, fun t => ?_,
    fun s t => by simp [Int.fract_add_one]⟩
  · refine ContinuousOn.comp_fract' (f := fun s t : ℝ => G.toThickening
      (G.pathPoint u (a :: (m ++ [G.τ a])) (c s + (L - 2 * c s) * t))) ?_ fun s => ?_
    · refine (G.toThickening.continuous.comp ((continuous_pathPoint h).comp ?_)).continuousOn
      have hc : Continuous fun p : ℝ × ℝ => c p.1 :=
        continuous_subtype_val.comp (continuous_projIcc.comp continuous_fst)
      exact hc.add ((continuous_const.sub (hc.const_mul 2)).mul continuous_snd)
    · rw [mul_zero, add_zero, mul_one, show c s + (L - 2 * c s) = L - c s by ring,
        hend _ (projIcc (0 : ℝ) 1 zero_le_one s).2]
  · simp [c, walkLoop, hL]
  · simp only [c, projIcc_right, mul_one]
    have hm0 : (0 : ℝ) ≤ m.length := Nat.cast_nonneg _
    have hx : (L - 2) * Int.fract t ≤ m.length := by
      rw [hLm, add_sub_cancel_right]
      exact mul_le_of_le_one_right hm0 (Int.fract_lt_one t).le
    have hx0 : 0 ≤ (L - 2) * Int.fract t := by
      rw [hLm, add_sub_cancel_right]
      exact mul_nonneg hm0 (Int.fract_nonneg t)
    rw [h.pathPoint_cons_of_ge (by linarith), add_sub_cancel_left,
      hm.pathPoint_append_of_le hbw hx, walkLoop, hLm, add_sub_cancel_right]

/-- A graph with connected thickening is connected. -/
theorem eq_univ_of_preconnectedSpace [PreconnectedSpace G.Thickening] {Q : Set G.Dart}
    (hQ : ∀ d ∈ Q, G.σ d ∈ Q ∧ G.τ d ∈ Q) (hne : Q.Nonempty) : Q = univ := by
  have hτ : ∀ d, G.τ d ∈ Q ↔ d ∈ Q := fun d =>
    ⟨fun h => G.τ_τ d ▸ (hQ _ h).2, fun h => (hQ _ h).2⟩
  have hσ : ∀ d, G.σ d ∈ Q ↔ d ∈ Q := fun d => by
    refine ⟨fun h => ?_, fun h => (hQ _ h).1⟩
    have hs : ∀ n, (G.σ ^ n) (G.σ d) ∈ Q := fun n => by
      induction n with
      | zero => exact h
      | succ n ih =>
        rw [pow_succ', Equiv.Perm.mul_apply]
        exact (hQ _ ih).1
    obtain ⟨n, hn⟩ := (SameVertex.symm (sameVertex_σ (G := G) d)).exists_nat_pow_eq
    exact hn ▸ hs n
  let T : Set G.Thickening := {z | Quot.lift (fun p => p.1 ∈ Q) (by
    rintro _ _ (⟨d, t⟩ | ⟨d, y⟩)
    · exact propext (hτ d).symm
    · exact propext (((hσ (G.τ d)).trans (hτ d)).symm)) z}
  have hT : IsClopen T := by
    have h : IsClopen (Quot.mk G.StripGlue ⁻¹' T) :=
      (isClopen_discrete Q).preimage continuous_fst
    exact ⟨isQuotientMap_quot_mk.isClosed_preimage.1 h.1,
      isQuotientMap_quot_mk.isOpen_preimage.1 h.2⟩
  obtain ⟨d, hd⟩ := hne
  exact eq_univ_of_forall fun x =>
    ((hT.eq_univ ⟨Thickening.mk d 0 0, hd⟩).symm.subset (mem_univ (Thickening.mk x 0 0)) : x ∈ Q)

end FatGraph

end Surface

end
