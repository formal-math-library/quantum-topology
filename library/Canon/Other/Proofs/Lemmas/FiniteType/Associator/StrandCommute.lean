import Canon.Other.Proofs.FiniteType.Associator
import Canon.Other.Proofs.Lemmas.FiniteType.Associator.Substitution

/-!
# Chord series on a fibre of a map of strands commute with pull-backs

By the four-term relation a single chord end slides past a block of chords that lies on the
strands to which that end can be lifted. So for a map `f` of strands the image of `pullStrands f`
commutes with every series that lives on the strands over one point.

## Main results

* `Canon.FiniteType.ChordSeries.commute_extendStrands_pullStrands`
* `Canon.FiniteType.ChordSeries.commute_extendStrands_of_disjoint`
* `Canon.FiniteType.ChordSeries.commute_singleChord_two`
* `Canon.FiniteType.ChordSeries.commute_expHalfChord_two`
-/

noncomputable section

namespace Canon.FiniteType

variable {R : Type*} [CommRing R] {m m' k n i j : ℕ}

namespace ChordWord

variable {γ : Type*} [DecidableEq γ] [Fintype γ]

/-- The four-term relations with all chords of a block as the fixed chord telescope: the end `a`
may be moved from above the block to below it, summed over all strands. -/
theorem sum_slide_eq_zero (v Y w : Fin m → List γ) (a : γ) (hn : Fintype.card γ = n)
    (haY : ∀ c, a ∉ Y c) (hv : ∀ c d, ∀ b ∈ Y c, b ∉ v d) (hw : ∀ c d, ∀ b ∈ Y c, b ∉ w d)
    (hcount : ∀ b, ∑ c, (v c ++ Y c ++ w c).count b = if b = a then 1 else 2) :
    ∑ c, (classOf R n (Sum.elim Fin.elim0
          (Function.update (fun c => v c ++ Y c ++ w c) c (v c ++ (Y c ++ [a]) ++ w c)) :
            (Skeleton.strands m).Component → List γ) -
        classOf R n (Sum.elim Fin.elim0
          (Function.update (fun c => v c ++ Y c ++ w c) c (v c ++ (a :: Y c) ++ w c)) :
            (Skeleton.strands m).Component → List γ)) = 0 := by
  classical
  let g : Fin m → List γ → FramedChordSpace R (Skeleton.strands m) n := fun c r =>
    classOf R n (Sum.elim Fin.elim0
      (Function.update (fun c => v c ++ Y c ++ w c) c (v c ++ r ++ w c)) :
        (Skeleton.strands m).Component → List γ)
  show ∑ c, (g c (Y c ++ [a]) - g c (a :: Y c)) = 0
  simp only [← sum_travel a _ (g _)]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun b _ => ?_
  by_cases hb : ∃ c, b ∈ Y c
  · obtain ⟨c₀, hc₀⟩ := hb
    have hba : b ≠ a := fun h => haY c₀ (h ▸ hc₀)
    have h4 := sum_travel_classOf_eq_zero (R := R) (n := n)
      (Sum.elim Fin.elim0 fun c => v c ++ Y c ++ w c :
        (Skeleton.strands m).Component → List γ) b a hba hn fun x => by
          rw [Fintype.sum_sum_type]
          simpa using hcount x
    rw [Fintype.sum_sum_type] at h4
    simp only [Finset.univ_eq_empty, Finset.sum_empty, zero_add, Sum.elim_inr] at h4
    refine Eq.trans (Finset.sum_congr rfl fun c _ => ?_) h4
    rw [travel_append, travel_append, travel_eq_zero (l := v c) (hv c₀ c b hc₀),
      travel_eq_zero (l := w c) (hw c₀ c b hc₀), zero_add, add_zero]
    refine congrArg _ (funext fun r => ?_)
    show classOf R n _ = classOf R n _
    refine congrArg _ (funext fun d => ?_)
    rcases d with d | d
    · exact d.elim0
    · by_cases hd : d = c <;> simp [hd]
  · exact Finset.sum_eq_zero fun c _ => travel_eq_zero (fun h => hb ⟨c, h⟩) _

/-- The sum of the classes over all lifts of `L₁` and `L₂` of the words with the lift of `L₁`
below and that of `L₂` above the block `Y`. -/
private def blockSum (f : Fin m' → Fin m) (Y : Fin m' → List γ) (n : ℕ)
    (L₁ L₂ : List (Fin m × γ)) : FramedChordSpace R (Skeleton.strands m') n :=
  ((liftEnds f L₁).bind fun v => (liftEnds f L₂).map fun w =>
    classOf R n (Sum.elim Fin.elim0 fun c => v c ++ Y c ++ w c :
      (Skeleton.strands m').Component → List γ)).sum

/-- A block on the strands over one point slides through all lifts of a list of chord ends. -/
private theorem blockSum_slide (f : Fin m' → Fin m) (s : Fin m) (Y : Fin m' → List γ)
    (hn : Fintype.card γ = n) (hY : ∀ c, Y c ≠ [] → f c = s) :
    ∀ L₁ L₂ : List (Fin m × γ), (∀ c, ∀ b ∈ Y c, b ∉ (L₁ ++ L₂).map Prod.snd) →
      (∀ b, ((L₁ ++ L₂).map Prod.snd).count b + ∑ c, (Y c).count b = 2) →
      blockSum (R := R) f Y n L₁ L₂ = blockSum f Y n [] (L₁ ++ L₂) := by
  intro L₁
  induction L₁ using List.reverseRecOn with
  | nil => simp
  | append_singleton L p ih =>
    intro L₂ hsep hcount
    obtain ⟨t, a⟩ := p
    rw [List.append_assoc, List.singleton_append] at hsep hcount ⊢
    refine Eq.trans ?_ (ih ((t, a) :: L₂) hsep hcount)
    rw [blockSum, blockSum, liftEnds_append, ← List.singleton_append (x := (t, a)) (l := L₂),
      liftEnds_append]
    simp only [liftEnds, Multiset.singleton_bind, Multiset.bind_map, Multiset.map_map,
      Multiset.bind_assoc, Multiset.map_bind, Function.comp_def, Multiset.sum_bind,
      Finset.sum_map_val]
    simp only [← Multiset.sum_map_sum]
    refine congrArg Multiset.sum (Multiset.map_congr rfl fun v hv =>
      congrArg Multiset.sum (Multiset.map_congr rfl fun w hw => ?_))
    refine sub_eq_zero.1 ?_
    rw [← Finset.sum_sub_distrib]
    rcases em (t = s) with rfl | ht
    · have key := sum_slide_eq_zero (R := R) v Y w a hn (fun c h => hsep c a h (by simp))
        (fun c d b hb hbv => hsep c b hb ?_) (fun c d b hb hbw => hsep c b hb ?_) fun b => ?_
      · rw [← neg_eq_zero]
        refine Eq.trans ?_ key
        rw [← Finset.sum_neg_distrib]
        refine (Finset.sum_congr rfl fun c _ => ?_).trans
          (Finset.sum_subset (Finset.subset_univ _) fun c _ hc => ?_)
        · rw [neg_sub]
          congr 1 <;> refine congrArg _ (congrArg _ (funext fun d => ?_)) <;>
            by_cases hd : d = c <;> simp [hd]
        · have : Y c = [] := by
            by_contra h
            exact hc (by simp [hY c h])
          simp only [this, List.nil_append, sub_self]
      · obtain ⟨x, hx, rfl⟩ : ∃ x ∈ L, x.2 = b := by
          have := List.count_pos_iff.2 hbv
          have h2 := count_liftEnds hv b
          have : 0 < (L.map Prod.snd).count b := h2 ▸ lt_of_lt_of_le this
            (Finset.single_le_sum (f := fun j => (v j).count b) (fun _ _ => Nat.zero_le _)
              (Finset.mem_univ d))
          simpa using List.count_pos_iff.1 this
        exact List.mem_map.2 ⟨x, by simp [hx], rfl⟩
      · obtain ⟨x, hx, rfl⟩ : ∃ x ∈ L₂, x.2 = b := by
          have := List.count_pos_iff.2 hbw
          have h2 := count_liftEnds hw b
          have : 0 < (L₂.map Prod.snd).count b := h2 ▸ lt_of_lt_of_le this
            (Finset.single_le_sum (f := fun j => (w j).count b) (fun _ _ => Nat.zero_le _)
              (Finset.mem_univ d))
          simpa using List.count_pos_iff.1 this
        exact List.mem_map.2 ⟨x, by simp [hx], rfl⟩
      · have h1 := hcount b
        simp only [List.count_append, Finset.sum_add_distrib, count_liftEnds hv,
          count_liftEnds hw]
        simp only [List.map_append, List.map_cons, List.count_append, List.count_cons] at h1
        split_ifs with hb
        · subst hb; simp at h1; omega
        · rw [if_neg (by simpa using Ne.symm hb)] at h1; omega
    · refine Finset.sum_eq_zero fun c hc => ?_
      have : Y c = [] := by
        by_contra h
        exact ht ((Finset.mem_filter.1 hc).2.symm.trans (hY c h))
      refine sub_eq_zero.2 (congrArg _ (congrArg _ (funext fun d => ?_)))
      by_cases hd : d = c <;> simp [hd, this]

end ChordWord

namespace FramedChordSpace

open ChordWord

theorem degreeCast_classOf {X : Skeleton} {γ : Type*} [DecidableEq γ] [Fintype γ] (h : i = j)
    (w : X.Component → List γ) : degreeCast h (classOf R i w) = classOf R j w := by
  subst h
  rfl

/-- A diagram on the strands over one point commutes with every pull-back along the map. -/
theorem stack_extendStrands_pullStrands (f : Fin m' → Fin m) (ι : Fin k ↪ Fin m') (s : Fin m)
    (hι : ∀ a, f (ι a) = s) (y : FramedChordSpace R (Skeleton.strands k) i)
    (x : FramedChordSpace R (Skeleton.strands m) j) :
    degreeCast (add_comm i j) (stack (extendStrands ι y) (pullStrands f x)) =
      stack (pullStrands f x) (extendStrands ι y) := by
  induction y using induction_on with
  | diagram D =>
    induction x using induction_on with
    | diagram D' =>
      obtain ⟨u, rfl⟩ := ChordDiagram.mk_surjective D
      obtain ⟨v, rfl⟩ := ChordDiagram.mk_surjective D'
      rw [extendStrands_ofDiagram, pullStrands_ofDiagram, ChordDiagram.pullSum_mk,
        ChordDiagram.extendStrands_mk]
      let Y : Fin m' → List (Fin (i + j)) := fun c =>
        ((u.extendStrands ι).word (.inr c)).map (Fin.castAdd j)
      let L : List (Fin m × Fin (i + j)) := (ends v.word).map fun p => (p.1, Fin.natAdd i p.2)
      have hY : ∀ c, Y c ≠ [] → f c = s := fun c hc => by
        by_contra hne
        have : ¬∃ a, ι a = c := fun ⟨a, ha⟩ => hne (ha ▸ hι a)
        simp [Y, ChordWord.extendStrands, extendWord, Function.extend_apply' _ _ _ this] at hc
      have hsep : ∀ c, ∀ b ∈ Y c, b ∉ L.map Prod.snd := fun c b hb hb' => by
        simp only [Y, List.mem_map] at hb
        obtain ⟨a, -, rfl⟩ := hb
        simp [L, Fin.ext_iff] at hb'
        omega
      have hends : ∀ a, ((ends v.word).map Prod.snd).count a = 2 := fun a => by
        rw [← v.count_eq_two a, Fintype.sum_sum_type]
        simp [ends, List.map_flatMap, List.count_flatMap, Function.comp_def, Fin.sum_univ_def,
          List.map_map]
      have hY2 : ∀ a, ∑ c, (((u.extendStrands ι).word (.inr c))).count a = 2 := fun a => by
        rw [← (u.extendStrands ι).count_eq_two a, Fintype.sum_sum_type]
        simp
      have hcount : ∀ b, (L.map Prod.snd).count b + ∑ c, (Y c).count b = 2 := by
        have hL : L.map Prod.snd = ((ends v.word).map Prod.snd).map (Fin.natAdd i) := by
          simp [L, List.map_map, Function.comp_def]
        intro b
        induction b using Fin.addCases with
        | left a =>
          rw [hL, List.count_eq_zero.2 (by simp [Fin.ext_iff]; omega), zero_add]
          simpa [Y, count_map (Fin.castAdd_injective i j)] using hY2 a
        | right a =>
          rw [hL, count_map (Fin.natAdd_injective j i), hends, Finset.sum_eq_zero fun c _ =>
            List.count_eq_zero.2 (by simp [Y, Fin.ext_iff]; omega), add_zero]
      have key := blockSum_slide (R := R) (n := i + j) f s Y (by simp) hY L []
        (by simpa using hsep) (by simpa using hcount)
      simp only [blockSum, List.append_nil, liftEnds, Multiset.map_singleton,
        Multiset.bind_singleton, Multiset.singleton_bind, List.nil_append] at key
      rw [← classOf_word_fin (u.extendStrands ι),
        map_multiset_sum (stack (classOf R i (u.extendStrands ι).word)),
        ← LinearMap.flip_apply (stack (i := j) (j := i)),
        map_multiset_sum (LinearMap.flip (stack (i := j) (j := i))
          (classOf R i (u.extendStrands ι).word)),
        Multiset.map_map, Multiset.map_map]
      simp only [Function.comp_def, LinearMap.flip_apply]
      have hv : ∀ e ∈ lifts f v.word, ∀ a, ∑ c, (e c).count a = 2 := fun e he a =>
        (count_lifts he a).trans (v.count_eq_two a)
      refine Eq.trans ?_ ((congrArg (degreeCast (add_comm i j)) key).trans ?_)
      · simp only [map_multiset_sum, L, liftEnds_map, lifts, Multiset.map_map, Function.comp_def]
        refine congrArg Multiset.sum (Multiset.map_congr rfl fun e he => congrArg _ ?_)
        rw [stack_classOf (u.extendStrands ι).count_eq_two
          (hv _ (Multiset.mem_map_of_mem _ he))]
        refine classOf_congr finSumFinEquiv fun c => .of_eq ?_
        rcases c with c | c
        · exact c.elim0
        · simp [Y, List.map_map, Function.comp_def]
      · simp only [map_multiset_sum, L, liftEnds_map, lifts, Multiset.map_map, Function.comp_def]
        refine congrArg Multiset.sum (Multiset.map_congr rfl fun e he => ?_)
        rw [degreeCast_classOf,
          stack_classOf (hv _ (Multiset.mem_map_of_mem _ he))
            (u.extendStrands ι).count_eq_two]
        refine classOf_congr (finSumFinEquiv.symm.trans (Equiv.sumComm _ _)) fun c => .of_eq ?_
        rcases c with c | c
        · exact c.elim0
        · simp [Y, List.map_map, Function.comp_def]
    | zero => simp
    | add x y hx hy => simp only [map_add, LinearMap.add_apply, hx, hy]
    | smul r x hx => simp only [map_smul, LinearMap.smul_apply, hx]
  | zero => simp
  | add x y hx hy => simp only [map_add, LinearMap.add_apply, hx, hy]
  | smul r x hx => simp only [map_smul, LinearMap.smul_apply, hx]

/-- Diagrams on disjoint sets of strands commute. -/
theorem stack_extendStrands_of_disjoint (ι : Fin k ↪ Fin m') (κ : Fin m ↪ Fin m')
    (h : ∀ a b, ι a ≠ κ b) (y : FramedChordSpace R (Skeleton.strands k) i)
    (x : FramedChordSpace R (Skeleton.strands m) j) :
    degreeCast (add_comm i j) (stack (extendStrands ι y) (extendStrands κ x)) =
      stack (extendStrands κ x) (extendStrands ι y) := by
  induction y using induction_on with
  | diagram D =>
    induction x using induction_on with
    | diagram D' =>
      obtain ⟨u, rfl⟩ := ChordDiagram.mk_surjective D
      obtain ⟨v, rfl⟩ := ChordDiagram.mk_surjective D'
      rw [extendStrands_ofDiagram, extendStrands_ofDiagram, ChordDiagram.extendStrands_mk,
        ChordDiagram.extendStrands_mk, stack_ofDiagram, stack_ofDiagram, ChordDiagram.stack_mk,
        ChordDiagram.stack_mk]
      refine degreeCast_ofDiagram _ _ _ _ _ ⟨Equiv.sumComm _ _, fun c => .of_eq ?_⟩
      rcases c with c | c
      · exact c.elim0
      by_cases hc : ∃ a, ι a = c
      · obtain ⟨a, rfl⟩ := hc
        have : ¬∃ b, κ b = ι a := fun ⟨b, hb⟩ => h a b hb.symm
        simp [ChordWord.stack, ChordWord.extendStrands, extendWord,
          Function.extend_apply' _ _ _ this, List.map_map, Function.comp_def]
      · simp [ChordWord.stack, ChordWord.extendStrands, extendWord,
          Function.extend_apply' _ _ _ hc, List.map_map, Function.comp_def]
    | zero => simp
    | add x y hx hy => simp only [map_add, LinearMap.add_apply, hx, hy]
    | smul r x hx => simp only [map_smul, LinearMap.smul_apply, hx]
  | zero => simp
  | add x y hx hy => simp only [map_add, LinearMap.add_apply, hx, hy]
  | smul r x hx => simp only [map_smul, LinearMap.smul_apply, hx]

/-- The pull-back along the identity changes nothing. -/
theorem pullStrands_id (x : FramedChordSpace R (Skeleton.strands m) n) : pullStrands id x = x := by
  rw [pullStrands_eq_subst]
  exact substStrands_id x

/-- Doubling the only strand of its chord gives both doubled ends and the chord between the
copies twice. -/
theorem pullStrands_const_singleChord :
    pullStrands (fun _ => 0) (ofDiagram R (.mk (ChordWord.singleChord (0 : Fin 1) 0))) =
      ofDiagram R (.mk (ChordWord.singleChord (0 : Fin 2) 0)) +
        ofDiagram R (.mk (ChordWord.singleChord (1 : Fin 2) 1)) +
        (2 : R) • ofDiagram R (.mk (ChordWord.singleChord (0 : Fin 2) 1)) := by
  rw [pullStrands_ofDiagram, ChordDiagram.pullSum_mk,
    show ChordWord.lifts (fun _ : Fin 2 => (0 : Fin 1)) (ChordWord.singleChord (0 : Fin 1) 0).word =
      (ChordWord.singleChord (0 : Fin 2) 0).word ::ₘ (ChordWord.singleChord (0 : Fin 2) 1).word ::ₘ
        (ChordWord.singleChord (0 : Fin 2) 1).word ::ₘ
          {(ChordWord.singleChord (1 : Fin 2) 1).word} by decide]
  simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.map_singleton, Multiset.sum_singleton,
    classOf_word_fin, two_smul]
  abel

end FramedChordSpace

namespace ChordSeries

open FramedChordSpace

/-- Series commute when their homogeneous parts do. -/
theorem commute_of_stack {x y : ChordSeries R m}
    (h : ∀ i j, degreeCast (add_comm i j) (stack (component R m i x) (component R m j y)) =
      stack (component R m j y) (component R m i x)) : Commute x y := by
  refine GradedCompletion.ext fun n => ?_
  rw [GradedCompletion.component_mul, GradedCompletion.component_mul,
    ← Finset.Nat.sum_antidiagonal_swap]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [← lof_component, ← lof_component, ← lof_component, ← lof_component]
  exact (DirectSum.of_mul_of _ _).trans
    ((DirectSum.of_eq_of_gradedMonoid_eq (gradedMk_eq (add_comm _ _) (h _ _))).trans
      (DirectSum.of_mul_of _ _).symm)

/-- The image of `pullStrands f` commutes with every series on strands over one point. -/
theorem commute_extendStrands_pullStrands (f : Fin m' → Fin m) (ι : Fin k ↪ Fin m') (s : Fin m)
    (hι : ∀ a, f (ι a) = s) (y : ChordSeries R k) (x : ChordSeries R m) :
    Commute (extendStrands ι y) (pullStrands f x) :=
  commute_of_stack fun i j => by
    simpa using stack_extendStrands_pullStrands f ι s hι (component R k i y) (component R m j x)

/-- Series on disjoint sets of strands commute. -/
theorem commute_extendStrands_of_disjoint (ι : Fin k ↪ Fin m') (κ : Fin m ↪ Fin m')
    (h : ∀ a b, ι a ≠ κ b) (y : ChordSeries R k) (x : ChordSeries R m) :
    Commute (extendStrands ι y) (extendStrands κ x) :=
  commute_of_stack fun i j => by
    simpa using stack_extendStrands_of_disjoint ι κ h (component R k i y) (component R m j x)

/-- The pull-back along the identity changes nothing. -/
theorem pullStrands_id (x : ChordSeries R m) : pullStrands id x = x :=
  ext fun n => by simpa using FramedChordSpace.pullStrands_id (component R m n x)

/-- A chord with both ends on one strand is central. -/
theorem commute_singleChord_self (a : Fin m) (x : ChordSeries R m) :
    Commute (singleChord a a) x := by
  let ι : Fin 1 ↪ Fin m := ⟨fun _ => a, Function.injective_of_subsingleton _⟩
  have h1 : extendStrands ι (singleChord (R := R) 0 0) = singleChord a a := by
    refine ext fun n => ?_
    rcases eq_or_ne n 1 with rfl | hn
    · rw [component_extendStrands, component_singleChord, component_singleChord,
        FramedChordSpace.extendStrands_ofDiagram, ChordDiagram.extendStrands_mk]
      refine congrArg _ (congrArg _ (ChordWord.ext (funext fun c => ?_)))
      rcases c with c | c
      · exact c.elim0
      by_cases hc : ∃ b, ι b = c
      · obtain ⟨b, rfl⟩ := hc
        simp [ChordWord.extendStrands, ChordWord.extendWord, ChordWord.singleChord,
          ι.injective.extend_apply, Subsingleton.elim b 0]
        simp [ι]
      · have : c ≠ a := fun e => hc ⟨0, e.symm⟩
        simp [ChordWord.extendStrands, ChordWord.extendWord, ChordWord.singleChord,
          Function.extend_apply' _ _ _ hc, this]
    · simp [component_singleChord_of_ne _ _ hn]
  rw [← h1, ← pullStrands_id x]
  exact commute_extendStrands_pullStrands id ι a (fun _ => rfl) _ _

theorem extendStrands_refl (x : ChordSeries R m) :
    extendStrands (Function.Embedding.refl (Fin m)) x = x := by
  refine ext fun n => ?_
  rw [component_extendStrands]
  induction component R m n x using FramedChordSpace.induction_on with
  | diagram D =>
    obtain ⟨w, rfl⟩ := ChordDiagram.mk_surjective D
    rw [FramedChordSpace.extendStrands_ofDiagram, ChordDiagram.extendStrands_mk]
    refine congrArg _ (congrArg _ (ChordWord.ext (funext fun c => ?_)))
    rcases c with c | c
    · exact c.elim0
    · simp [ChordWord.extendStrands, ChordWord.extendWord,
        show (Function.Embedding.refl (Fin m) : Fin m → Fin m) = id from rfl]
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | smul r x hx => simp only [map_smul, hx]

/-- The chord between two strands is central among the series on these two strands. -/
theorem commute_singleChord_two [Algebra ℚ R] (x : ChordSeries R 2) :
    Commute (singleChord 0 1) x := by
  have h1 : pullStrands (fun _ => 0) (singleChord (R := R) (0 : Fin 1) 0) =
      singleChord (0 : Fin 2) 0 + singleChord 1 1 + (2 : R) • singleChord 0 1 := by
    refine ext fun n => ?_
    rcases eq_or_ne n 1 with rfl | hn
    · simp only [component_pullStrands, map_add, map_smul, component_singleChord,
        pullStrands_const_singleChord]
    · simp [component_singleChord_of_ne _ _ hn]
  have h2 : Commute (pullStrands (fun _ => 0) (singleChord (R := R) (0 : Fin 1) 0)) x := by
    have := commute_extendStrands_pullStrands (fun _ : Fin 2 => (0 : Fin 1))
      (Function.Embedding.refl (Fin 2)) 0 (fun _ => rfl) x (singleChord 0 0)
    have h3 : extendStrands (Function.Embedding.refl (Fin 2)) x = x := extendStrands_refl x
    rw [h3] at this
    exact this.symm
  rw [h1] at h2
  have h3 : Commute ((2 : R) • singleChord (0 : Fin 2) 1) x := by
    have h := h2.sub_left ((commute_singleChord_self 0 x).add_left (commute_singleChord_self 1 x))
    rwa [add_sub_cancel_left] at h
  have h4 := h3.smul_left (algebraMap ℚ R (1 / 2))
  rwa [smul_smul, show algebraMap ℚ R (1 / 2) * 2 = 1 by
    rw [← map_ofNat (algebraMap ℚ R) 2, ← map_mul]; norm_num, one_smul] at h4

/-- A value of a power series at `u` commutes with what commutes with `u`. -/
theorem commute_evalSeries {u x : ChordSeries R m} (hu : GradedCompletion.component 0 u = 0)
    (h : Commute u x) (f : PowerSeries R) :
    Commute (GradedCompletion.evalSeries u hu f) x := by
  refine GradedCompletion.ext fun n => ?_
  let P := ∑ k ∈ Finset.range (n + 1), PowerSeries.coeff k f • u ^ k
  have hP : Commute P x := Commute.sum_left _ _ _ fun k _ => (h.pow_left k).smul_left _
  have hlow : ∀ l ≤ n, GradedCompletion.component l (GradedCompletion.evalSeries u hu f) =
      GradedCompletion.component l P := fun l hl => by
    rw [GradedCompletion.component_evalSeries, map_sum]
    refine (Finset.sum_subset (Finset.range_subset_range.2 (by omega)) fun k _ hk => ?_).trans
      (Finset.sum_congr rfl fun k _ => (map_smul _ _ _).symm)
    rw [GradedCompletion.pow_mem_degreeGE hu k l (by simpa [Nat.lt_succ_iff] using hk), smul_zero]
  have key := congrArg (GradedCompletion.component n) hP.eq
  simp only [GradedCompletion.component_mul] at key ⊢
  refine (Finset.sum_congr rfl fun p hp => ?_).trans
    (key.trans (Finset.sum_congr rfl fun p hp => ?_))
  · rw [hlow _ (by have := Finset.mem_antidiagonal.1 hp; omega)]
  · rw [hlow _ (by have := Finset.mem_antidiagonal.1 hp; omega)]

/-- The exponential of half the chord between two strands is central among the series on these
two strands. -/
theorem commute_expHalfChord_two [Algebra ℚ R] (x : ChordSeries R 2) :
    Commute (expHalfChord 0 1) x :=
  commute_evalSeries _ ((commute_singleChord_two x).smul_left _) _

end ChordSeries

end Canon.FiniteType
