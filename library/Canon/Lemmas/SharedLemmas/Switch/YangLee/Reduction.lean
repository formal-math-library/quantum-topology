import Canon.Lemmas.SharedLemmas.Switch.YangLee.Merge

/-!
# Removing a column of a honeycomb torus

On a torus of `a × (m + 1)` cells whose loops commute, the string nets fixed by the faces of the
last column are determined by their values on lifted labellings, and these are arbitrary. So the
loops of the torus of `a × m` cells commute as well, and its space of ground states has the same
rank.
-/

namespace SharedLemmas.GoldenNet

open YangLee.StringNet YangLeeNet

variable {K : Type*} [CommRing K] (p : Param K) {a m : ℕ} [NeZero a] [NeZero m] (ha : a ≠ 1)
  (hm : 2 ≤ m)

/-- The string nets of the torus with `a × (m + 1)` cells that every face of the last column
fixes. -/
def IsMergedNet (φ : (TorusEdge a (m + 1) → Bool) → K) : Prop :=
  φ ∈ stringNets a (m + 1) K ∧
    ∀ i, (face ha (fun h => NeZero.ne m (Nat.succ_injective h)) (i, -1)).IsFixed p φ

omit [NeZero a] [NeZero m] in
/-- The erased edges meet the faces of the last column only at their sides `4`. -/
theorem eq_four_of_faceSide_eq_erased {i l : ZMod a} {k : Fin 6}
    (hm1 : (1 : ZMod (m + 1)) ≠ 0) (h : faceSide (i, (-1 : ZMod (m + 1))) k = (1, l, -2)) :
    k = 4 ∧ l = i + 1 := by
  fin_cases k <;> simp [faceSide] at h
  · exact absurd (by linear_combination -h.2) hm1
  · exact ⟨rfl, h.1.symm⟩

include hm in
omit [NeZero a] [NeZero m] in
/-- The side `4` of a face of the last column is the erased edge of its pair. -/
theorem side_four (i : ZMod a) :
    (face (b := m + 1) ha (by omega) (i, -1)).side 4 = (1, i + 1, -2) := by
  change faceSide (i, -1) 4 = _
  rw [(faceSide_neg_two (m := m) i).2]
  rfl

include hm in
/-- A merged string net is determined by its values on lifted labellings. -/
theorem eq_zero_of_lift_eq_zero (h0 : IsUnit (1 + p.d ^ 2)) {φ : (TorusEdge a (m + 1) → Bool) → K}
    (hφ : IsMergedNet p ha φ) (h : ∀ c : TorusEdge a m → Bool, φ (liftLabel c) = 0) : φ = 0 := by
  have hm1 : (1 : ZMod (m + 1)) ≠ 0 := fun e => neg_one_ne_neg_two (by linear_combination e)
  suffices ∀ S : Finset (ZMod a), ∀ c, (∀ l, c (1, l, -2) = true → l ∈ S) → φ c = 0 by
    funext c
    exact this Finset.univ c fun l _ => Finset.mem_univ l
  intro S
  induction S using Finset.induction with
  | empty =>
    intro c hc
    by_cases hadm : IsAdmissible (unroll c)
    · rw [← exists_liftLabel_eq c hadm fun l => Bool.eq_false_iff.2 fun e => by simpa using hc l e]
      exact h _
    · exact hφ.1 c hadm
  | insert l S hl IH =>
    intro c hc
    by_cases hcl : c (1, l, -2) = true
    · have hside := side_four ha hm (l - 1)
      rw [sub_add_cancel] at hside
      rw [eq_loop_of_isFixed_side p _ 4 (hφ.2 (l - 1)) h0 (by rw [hside, hcl]),
        Finset.sum_eq_zero, mul_zero]
      intro x hx
      rw [IH, mul_zero]
      intro l' hl'
      have hne : l' ≠ l := by
        rintro rfl
        rw [← hside, Hexagon.relabel_side] at hl'
        simp only [Finset.mem_filter] at hx
        simp [hx.2] at hl'
      rw [Hexagon.relabel_of_forall_ne _ _ _ fun k hk => ?_] at hl'
      · exact (Finset.mem_insert.1 (hc l' hl')).resolve_left hne
      · exact hne (by simpa using (eq_four_of_faceSide_eq_erased hm1 hk).2)
    · exact IH c fun l' hl' => (Finset.mem_insert.1 (hc l' hl')).resolve_left
        fun e => hcl (e ▸ hl')

variable (hcomm : LoopsCommute p (a := a) (b := m + 1) ha
  (fun h => NeZero.ne m (Nat.succ_injective h)))

include hm hcomm in
/-- Every string net of the small torus is the restriction of a merged string net. -/
theorem exists_merged_lift_eq {g : (TorusEdge a m → Bool) → K} (hg : g ∈ stringNets a m K) :
    ∃ φ, IsMergedNet p ha φ ∧ ∀ c, φ (liftLabel c) = g c := by
  classical
  have hm1 : (1 : ZMod (m + 1)) ≠ 0 := fun e => neg_one_ne_neg_two (by linear_combination e)
  let ext : (TorusEdge a (m + 1) → Bool) → K := fun c =>
    if IsAdmissible (unroll c) ∧ ∀ l, c (1, l, -2) = false then g (c ∘ expandEdge) else 0
  suffices ∀ S : Finset (ZMod a), ∃ F ∈ stringNets a (m + 1) K,
      (∀ i ∈ S, (face ha (by omega) (i, -1)).IsFixed p F) ∧
        (∀ c, (∃ i ∉ S, c (1, i + 1, -2) = true) → F c = 0) ∧
        ∀ c, (∀ l, c (1, l, -2) = false) → F c = ext c by
    obtain ⟨F, hF, hfix, -, hval⟩ := this Finset.univ
    refine ⟨F, ⟨hF, fun i => hfix i (Finset.mem_univ i)⟩, fun c => ?_⟩
    rw [hval _ (liftLabel_erased c)]
    have hc : liftLabel c ∘ expandEdge = c := funext fun e => by
      rw [Function.comp_apply, liftLabel_of_squashEdge (squashEdge_expandEdge hm e)]
    simp only [ext]
    by_cases h : IsAdmissible (unroll c)
    · rw [if_pos ⟨(isAdmissible_liftLabel hm c).2 h, liftLabel_erased c⟩, hc]
    · rw [if_neg fun h' => h ((isAdmissible_liftLabel hm c).1 h'.1), hg c h]
  intro S
  induction S using Finset.induction with
  | empty =>
    refine ⟨ext, fun c hc => if_neg fun h => hc h.1, by simp, ?_, fun c _ => rfl⟩
    rintro c ⟨i, -, hi⟩
    exact if_neg fun h => by simp [h.2] at hi
  | insert i S hi IH =>
    obtain ⟨F, hF, hfix, hzero, hval⟩ := IH
    set q := face (b := m + 1) ha (by omega) (i, -1) with hq
    have hq4 : q.side 4 = (1, i + 1, -2) := side_four ha hm i
    have hne : ∀ l, l ≠ i + 1 → ∀ k, q.side k ≠ (1, l, -2) := fun l hl k hk =>
      hl (eq_four_of_faceSide_eq_erased hm1 hk).2
    refine ⟨fixing p q F, (isFixed_fixing p ha _ _ hF).1, ?_, ?_, ?_⟩
    · intro j hj
      rcases Finset.mem_insert.1 hj with rfl | hj
      · exact (isFixed_fixing p ha _ _ hF).2
      · have h := hfix j hj
        rw [Hexagon.IsFixed] at h ⊢
        rw [fixing_apply, map_add, map_smul, hcomm _ _ F hF, h, map_smul, smul_add,
          smul_comm]
    · rintro c ⟨j, hj, hjc⟩
      obtain ⟨hji, hjS⟩ : j ≠ i ∧ j ∉ S := by simpa using hj
      rw [fixing_apply, Pi.add_apply, hzero c ⟨j, hjS, hjc⟩, zero_add, Pi.smul_apply,
        Hexagon.loop_apply, Finset.sum_eq_zero, smul_zero]
      intro x _
      rw [hzero _ ⟨j, hjS, ?_⟩, mul_zero]
      rw [q.relabel_of_forall_ne _ _ (hne _ fun e => hji (add_right_cancel e)), hjc]
    · intro c hc
      rw [fixing_apply, Pi.add_apply, hval c hc, Pi.smul_apply, Hexagon.loop_apply,
        Finset.sum_eq_zero, smul_zero, add_zero]
      intro x _
      rcases hx : x 4 with _ | _
      · refine mul_eq_zero_of_left ?_ _
        rw [Hexagon.weightAt, weight]
        refine Finset.prod_eq_zero (Finset.mem_univ 3) ?_
        simp [corner, hq4, hc, hx]
      · rw [hzero _ ⟨i, hi, by rw [← hq4, q.relabel_side, hx]⟩, mul_zero]

include hm in
omit [NeZero a] in
/-- The loop of a face outside the last column becomes the loop of the face it merges into. -/
theorem loop_lift_eq (h0 : IsUnit (1 + p.d ^ 2)) {φ : (TorusEdge a (m + 1) → Bool) → K}
    (hφ : IsMergedNet p ha φ) (i : ZMod a) {J : ZMod (m + 1)} (hJ : J ≠ -1)
    (c : TorusEdge a m → Bool) :
    (face ha (by omega) (i, J)).loop p φ (liftLabel c) =
      (face (b := m) ha (by omega) (i, squashIndex J)).loop p (fun d => φ (liftLabel d)) c := by
  by_cases h2 : J = -2
  · subst h2
    rw [squashIndex_neg_two]
    exact loop_liftLabel_merged p ha hm i h0 (hφ.2 i) c
  · exact loop_liftLabel_of_ne p ha hm i hJ h2 φ c

include hm hcomm in
omit [NeZero a] in
/-- Loops keep merged string nets. -/
theorem isMergedNet_loop (f : ZMod a × ZMod (m + 1)) {φ : (TorusEdge a (m + 1) → Bool) → K}
    (hφ : IsMergedNet p ha φ) : IsMergedNet p ha ((face ha (by omega) f).loop p φ) := by
  refine ⟨loop_mem_stringNets p ha _ f hφ.1, fun i => ?_⟩
  rw [Hexagon.IsFixed, hcomm _ f φ hφ.1, hφ.2 i, map_smul]

omit [NeZero a] in
/-- Every column of the small torus comes from one that is not the last. -/
theorem exists_squashIndex_eq (J : ZMod m) :
    ∃ J' : ZMod (m + 1), J' ≠ -1 ∧ squashIndex J' = J := by
  by_cases h : J = -1
  · exact ⟨-2, neg_one_ne_neg_two.symm, by rw [squashIndex_neg_two, h]⟩
  · refine ⟨expandIndex J, fun e => h ?_, squashIndex_expandIndex J⟩
    rw [← squashIndex_expandIndex J, e, squashIndex_neg_one]

include hm hcomm in
/-- The loops of the smaller torus commute. -/
theorem loopsCommute_small (h0 : IsUnit (1 + p.d ^ 2)) :
    LoopsCommute p (a := a) (b := m) ha (by omega) := by
  intro f g ψ hψ
  obtain ⟨F, hF, hres⟩ := exists_merged_lift_eq p ha hm hcomm hψ
  obtain ⟨J, hJ, hJf⟩ := exists_squashIndex_eq f.2
  obtain ⟨J', hJ', hJg⟩ := exists_squashIndex_eq g.2
  have key : ∀ (i i' : ZMod a) (J J' : ZMod (m + 1)), J ≠ -1 → J' ≠ -1 → ∀ c,
      (face (b := m) ha (by omega) (i, squashIndex J)).loop p
          ((face (b := m) ha (by omega) (i', squashIndex J')).loop p ψ) c =
        (face ha (by omega) (i, J)).loop p
          ((face ha (by omega) (i', J')).loop p F) (liftLabel c) := by
    intro i i' J J' hJ hJ' c
    rw [loop_lift_eq p ha hm h0 (isMergedNet_loop p ha hm hcomm _ hF) i hJ c]
    simp only [loop_lift_eq p ha hm h0 hF i' hJ']
    rw [show (fun d => F (liftLabel d)) = ψ from funext hres]
  funext c
  obtain ⟨i, jf⟩ := f
  obtain ⟨i', jg⟩ := g
  simp only at hJf hJg
  subst hJf hJg
  rw [key i i' J J' hJ hJ' c, key i' i J' J hJ' hJ c, hcomm _ _ F hF.1]

include hm hcomm in
/-- The ground states of the smaller torus form a space of the same rank. -/
theorem finrank_groundStates_small (h0 : IsUnit (1 + p.d ^ 2)) :
    Module.finrank K (groundStates p (a := a) (b := m + 1) ha (by omega)) =
      Module.finrank K (groundStates p (a := a) (b := m) ha (by omega)) := by
  let res : ((TorusEdge a (m + 1) → Bool) → K) →ₗ[K] ((TorusEdge a m → Bool) → K) :=
    LinearMap.funLeft K K liftLabel
  have merged : ∀ φ ∈ groundStates p (a := a) (b := m + 1) ha (by omega), IsMergedNet p ha φ :=
    fun φ hφ => ⟨((mem_groundStates p).1 hφ).1, fun i => ((mem_groundStates p).1 hφ).2 _⟩
  have maps : ∀ φ ∈ groundStates p (a := a) (b := m + 1) ha (by omega),
      res φ ∈ groundStates p (a := a) (b := m) ha (by omega) := by
    intro φ hφ
    have hW := merged φ hφ
    rw [mem_groundStates]
    refine ⟨fun c hc => hW.1 _ fun h => hc ((isAdmissible_liftLabel hm c).1 h), fun f => ?_⟩
    obtain ⟨i, j⟩ := f
    obtain ⟨J, hJ, rfl⟩ := exists_squashIndex_eq j
    funext c
    rw [show res φ = fun d => φ (liftLabel d) from rfl, ← loop_lift_eq p ha hm h0 hW i hJ c,
      ((mem_groundStates p).1 hφ).2 (i, J)]
    rfl
  refine (LinearEquiv.ofBijective (res.restrict maps) ⟨?_, ?_⟩).finrank_eq
  · rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    rintro ⟨φ, hφ⟩ h
    exact Subtype.ext (eq_zero_of_lift_eq_zero p ha hm h0 (merged φ hφ)
      fun c => congrFun (congrArg Subtype.val h) c)
  · rintro ⟨g, hg⟩
    obtain ⟨hg1, hg2⟩ := (mem_groundStates p).1 hg
    obtain ⟨F, hF, hres⟩ := exists_merged_lift_eq p ha hm hcomm hg1
    refine ⟨⟨F, (mem_groundStates p).2 ⟨hF.1, fun f => ?_⟩⟩, Subtype.ext (funext hres)⟩
    obtain ⟨i, J⟩ := f
    by_cases hJ : J = -1
    · exact hJ ▸ hF.2 i
    · have hL := isMergedNet_loop p ha hm hcomm (i, J) hF
      have hz : IsMergedNet p ha ((face ha (by omega) (i, J)).loop p F - p.d • F) := by
        refine ⟨sub_mem hL.1 (Submodule.smul_mem _ _ hF.1), fun i' => ?_⟩
        rw [Hexagon.IsFixed, map_sub, map_smul, hL.2 i', hF.2 i', smul_sub, smul_comm]
      refine sub_eq_zero.1 (eq_zero_of_lift_eq_zero p ha hm h0 hz fun c => ?_)
      rw [Pi.sub_apply, Pi.smul_apply, loop_lift_eq p ha hm h0 hF i hJ c,
        show (fun d => F (liftLabel d)) = g from funext hres, hres, hg2 (i, squashIndex J)]
      exact sub_self _

end SharedLemmas.GoldenNet
