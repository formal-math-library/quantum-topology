import Canon.Other.Proofs.Lemmas.FiniteType.BandCalculus.Slide
import Canon.Other.Proofs.Lemmas.FiniteType.BandCalculus.Soundness
import Canon.Other.Proofs.Lemmas.FiniteType.BandCalculus.TreeDoubling

/-!
# The braids of trees are removable

The backward slide carries the removable Brunnian braid of degree `n` up to a clasp absorbed over
all patterns of level `n`; the forward slide then carries this down through the subgroups of trees
to the braids of degree `n` absorbed over the straight strand, which are removable.

## Main results

* `Canon.SlicedTangle.treeSubgroup_le_removableBraids`
* `Canon.SlicedTangle.inclusion_treeWord_mem_removableBraids`
-/

noncomputable section

namespace Canon.SlicedTangle

open BraidGroup (ofWord toPerm natGen inclusion lastLoop lastLoops shift doubleLast doublingExcess
  insertBeforeLast treeSubgroup loopTerm)
open BraidWord (brunnianWord)
open scoped commutatorElement

variable {κ : Type} [Inhabited κ] {n M : ℕ} {D E : Set (TangleEnd κ)}

/-- A box on the last strands, one of them the straight strand, is absorbed over it. -/
theorem shift_brunnianWord_mem_absorbedBraids_zero (k : ℕ) :
    shift k (le_refl (k + (n + 2))) (ofWord (brunnianWord n)) ∈
      absorbedBraids n D E 0 (k + (n + 1)) := by
  have hb := BraidWord.toPerm_brunnianWord n
  have hp := BraidGroup.shift_mem_pureBraidGroup (le_refl (k + (n + 2))) (MonoidHom.mem_ker.2 hb)
  refine ⟨MonoidHom.mem_ker.1 hp, fun s t W hW L hL hD w hw => ?_⟩
  cases hW with
  | zero a ha ha' =>
    have ht : (L.drop k ++ [a]).length = n + 2 := by simp [hL]
    have hl : (L.take k).length = k := by simp [hL]
    have hs : L ++ [a] = L.take k ++ ((L.drop k ++ [a]) ++ []) := by
      rw [List.append_nil, ← List.append_assoc, List.take_append_drop]
    have hd : (L.take k).length + (n + 2) ≤ k + (n + 2) := by omega
    have hbox : BoxEquivalent n D E (L.drop k ++ [a]) (L.drop k ++ [a])
        (braidSlices (L.drop k ++ [a]) (brunnianWord n)) [] := by
      have hpath := isPath_braidSlices (Coupon := NoCoupon κ) (L.drop k ++ [a]) (brunnianWord n)
      rw [braidEnds_of_pure ht (MonoidHom.mem_ker.2 hb)] at hpath
      refine ⟨hpath, rfl, .rel _ _ ?_⟩
      exact ⟨[], [], _, _, [], [], Or.inr ⟨_, ht, List.forall_mem_append.2
        ⟨fun x hx => hD x (List.mem_of_mem_drop hx), by simpa using ha⟩,
          ⟨a, by simp, ha'⟩, rfl, rfl⟩, by simp, by simp⟩
    have ew : ofWord (shiftWord (L.take k).length hd (brunnianWord n)) = ofWord w := by
      rw [hw, ofWord_shiftWord]
      simp only [hl]
    have i := (wordIsotopic_braidSlices (Coupon := NoCoupon κ) (s := L ++ [a])
      (by simp [hL]; omega) ew).boxEquivalent (n := n) (D := D) (E := E)
    rw [braidEnds_of_pure (by simp [hL]; omega) (ew ▸ hw ▸ hp), hs, braidSlices_shiftWord ht hd,
      ← hs] at i
    have j := i.symm.trans ((hbox.whisker (L.take k) []).cast hs.symm hs.symm)
    simpa [AbsorbedWord, bundleSlices, bundleWord] using j

/-- The braid of `Bₙ₊₁` is the commutator of that of `Bₙ` and a clasp. -/
theorem ofWord_brunnianWord_succ (d : ℕ) :
    ofWord (brunnianWord (d + 1)) =
      ⁅inclusion (d + 2).le_succ (ofWord (brunnianWord d)), natGen (d + 3) (d + 1) ^ 2⁆ := by
  have e : lastLoop (d + 2) (Fin.last (d + 1)) = natGen (d + 3) (d + 1) ^ 2 :=
    BraidGroup.lastLoop_last
  rw [← e, ← BraidWord.ofWord_grow]
  have he : ((List.finRange (d + 2)).filter fun j => decide (Fin.last (d + 1) < j)) = [] :=
    List.filter_eq_nil_iff.2 fun j _ => by simp [Fin.le_last]
  have hl : BraidWord.lastClasp (Fin.last (d + 1)) =
      [(Fin.last (d + 1), true), (Fin.last (d + 1), true)] := by
    simp only [BraidWord.lastClasp, he, List.reverse_nil, List.map_nil, List.nil_append,
      List.append_nil]
  rw [hl]
  rfl

/-- The Brunnian braid of degree `n - j` on the last strands is absorbed over the patterns of
level `j`. -/
theorem shift_brunnianWord_mem_absorbedBraids : ∀ {j d k : ℕ}, d + j = n →
    shift k (le_refl (k + (d + 2))) (ofWord (brunnianWord d)) ∈
      absorbedBraids n D E j (k + (d + 1))
  | 0, d, k, h => by
    subst h
    exact shift_brunnianWord_mem_absorbedBraids_zero k
  | j + 1, d, k, h => by
    have ih := shift_brunnianWord_mem_absorbedBraids (j := j) (d := d + 1) (k := k) (by omega)
    set x := shift k (le_refl (k + (d + 2))) (ofWord (brunnianWord d)) with hx
    have hxp : toPerm x = 1 :=
      MonoidHom.mem_ker.1 (BraidGroup.shift_mem_pureBraidGroup _
        (MonoidHom.mem_ker.2 (BraidWord.toPerm_brunnianWord d)))
    have hincl : shift k (le_refl (k + (d + 3)))
        (inclusion (d + 2).le_succ (ofWord (brunnianWord d))) =
        inclusion (k + (d + 2)).le_succ x := by
      suffices e : (shift k (le_refl (k + (d + 3)))).comp (inclusion (d + 2).le_succ) =
          (inclusion (k + (d + 2)).le_succ).comp (shift k (le_refl (k + (d + 2)))) from
        DFunLike.congr_fun e _
      exact BraidGroup.hom_ext fun i => by simp
    have e : shift k (le_refl (k + (d + 3))) (ofWord (brunnianWord (d + 1))) =
        ⁅inclusion (k + (d + 2)).le_succ x, natGen (k + (d + 3)) (k + (d + 1)) ^ 2⁆ := by
      rw [ofWord_brunnianWord_succ, map_commutatorElement, hincl, map_pow,
        BraidGroup.shift_natGen _ (show d + 1 < d + 3 - 1 by omega)]
    rw [e] at ih
    rcases d with _ | e'
    · -- the clasp
      have hx0 : x = natGen (k + 2) k ^ 2 := by
        rw [hx, show ofWord (brunnianWord 0) = natGen 2 0 ^ 2 by
          simp [brunnianWord, ofWord, BraidGroup.natGen_of_lt, pow_two], map_pow,
          BraidGroup.shift_natGen _ (show 0 < 2 - 1 by omega)]
        rfl
      refine mem_absorbedBraids_succ (w := 1) (v := 1) hxp (map_one _) (map_one _) ?_ ?_ ih
      · have hb : natGen (k + 3) k * natGen (k + 3) (k + 1) * natGen (k + 3) k =
            natGen (k + 3) (k + 1) * natGen (k + 3) k * natGen (k + 3) (k + 1) :=
          BraidGroup.natGen_braid (by omega)
        rw [map_one, one_mul, inv_one, mul_one, hx0,
          BraidGroup.doublingExcess_inv (by rw [BraidGroup.toPerm_natGen_sq]; rfl),
          BraidGroup.doublingExcess_natGen_sq, map_inv, BraidGroup.insertBeforeLast_apply, map_pow,
          BraidGroup.inclusion_natGen (k + 2).le_succ (show k < k + 2 - 1 by omega)]
        set s := natGen (k + 3) k
        set u := natGen (k + 3) (k + 1)
        show (s ^ 2)⁻¹ * (s * u ^ 2 * s⁻¹)⁻¹ * s ^ 2 = (u * s ^ 2 * u⁻¹)⁻¹
        have hu : u * s * u⁻¹ = s⁻¹ * u * s := by
          calc u * s * u⁻¹ = s⁻¹ * (s * u * s) * u⁻¹ := by group
            _ = _ := by rw [hb]; group
        rw [← conj_pow (a := u) (b := s), hu]
        simp [pow_two, mul_assoc]
      · simp [BraidGroup.doubleLast_one]
    · -- a commutator with a clasp
      set y := shift k (le_refl (k + (e' + 2))) (ofWord (brunnianWord e'))
      set K := k + (e' + 1) with hK
      have hy : toPerm y = 1 :=
        MonoidHom.mem_ker.1 (BraidGroup.shift_mem_pureBraidGroup _
          (MonoidHom.mem_ker.2 (BraidWord.toPerm_brunnianWord e')))
      have hxy : x = ⁅inclusion (K + 1).le_succ y, natGen (K + 2) K ^ 2⁆ := by
        have hi : (shift k (le_refl (k + (e' + 3)))).comp (inclusion (e' + 2).le_succ) =
            (inclusion (K + 1).le_succ).comp (shift k (le_refl (k + (e' + 2)))) :=
          BraidGroup.hom_ext fun i => by simp
        rw [hx, ofWord_brunnianWord_succ, map_commutatorElement, map_pow,
          BraidGroup.shift_natGen _ (show e' + 1 < e' + 3 - 1 by omega)]
        exact congrArg (⁅·, _⁆) (DFunLike.congr_fun hi _)
      set a := natGen (K + 2) K ^ 2
      have ha : toPerm a = 1 := BraidGroup.toPerm_natGen_sq _ _
      refine mem_absorbedBraids_succ (M := K + 1) (w := a) (v := a⁻¹) hxp ha
        (by rw [map_inv, ha, inv_one]) ?_ ?_ ih
      all_goals
        have hb : natGen (K + 3) K * natGen (K + 3) (K + 1) * natGen (K + 3) K =
            natGen (K + 3) (K + 1) * natGen (K + 3) K * natGen (K + 3) (K + 1) :=
          BraidGroup.natGen_braid (by omega)
        have hu : natGen (K + 3) (K + 1) * natGen (K + 3) K ^ 2 * (natGen (K + 3) (K + 1))⁻¹ =
            (natGen (K + 3) K)⁻¹ * natGen (K + 3) (K + 1) ^ 2 * natGen (K + 3) K := by
          set s := natGen (K + 3) K
          set u := natGen (K + 3) (K + 1)
          rw [← conj_pow, show u * s * u⁻¹ = s⁻¹ * u * s by
            calc u * s * u⁻¹ = s⁻¹ * (s * u * s) * u⁻¹ := by group
              _ = _ := by rw [hb]; group]
          simp [pow_two, mul_assoc]
        have hA : inclusion (K + 2).le_succ a = natGen (K + 3) K ^ 2 := by
          rw [map_pow, BraidGroup.inclusion_natGen (K + 2).le_succ (show K < K + 2 - 1 by omega)]
      · have keep : ∀ {z : BraidGroup (K + 2)}, toPerm z = 1 →
            toPerm z (Fin.last (K + 1)) = Fin.last (K + 1) := fun hz => by rw [hz]; rfl
        have hY : toPerm (inclusion (K + 1).le_succ y) = 1 :=
          BraidGroup.toPerm_inclusion _ _ hy
        set Y := inclusion (K + 2).le_succ (inclusion (K + 1).le_succ y)
        have hc : Commute Y (natGen (K + 3) (K + 1)) := by
          simp only [Y, BraidGroup.inclusion_inclusion]
          exact BraidGroup.commute_inclusion _
            (fun a ha => BraidGroup.commute_natGen (Or.inl (by omega))) y
        have hDa : doubleLast (K + 1) a =
            natGen (K + 3) K * natGen (K + 3) (K + 1) ^ 2 * natGen (K + 3) K :=
          BraidGroup.doubleLast_natGen_sq K
        have hLHS : doublingExcess (K + 1) x⁻¹ = natGen (K + 3) K * natGen (K + 3) (K + 1) ^ 2 *
            natGen (K + 3) K * Y * (natGen (K + 3) K)⁻¹ * (natGen (K + 3) (K + 1) ^ 2)⁻¹ *
              natGen (K + 3) K * Y⁻¹ * (natGen (K + 3) K ^ 2)⁻¹ := by
          rw [hxy, commutatorElement_inv, doublingExcess, commutatorElement_def,
            BraidGroup.doubleLast_mul _ (keep (by rw [map_inv, hY, inv_one])),
            BraidGroup.doubleLast_mul _ (keep (by rw [map_inv, ha, inv_one])),
            BraidGroup.doubleLast_mul _ (keep hY), BraidGroup.doubleLast_inv (keep hY),
            BraidGroup.doubleLast_inv (keep ha), BraidGroup.doubleLast_inclusion, hDa]
          simp only [map_mul, map_inv, hA, Y]
          group
        rw [hLHS, BraidGroup.insertBeforeLast_apply, map_inv, hxy, map_commutatorElement, hA]
        set s := natGen (K + 3) K
        set u := natGen (K + 3) (K + 1)
        calc s * u ^ 2 * s * Y * s⁻¹ * (u ^ 2)⁻¹ * s * Y⁻¹ * (s ^ 2)⁻¹
            = s ^ 2 * ((u * s ^ 2 * u⁻¹) * Y * (u * s ^ 2 * u⁻¹)⁻¹ * Y⁻¹) * (s ^ 2)⁻¹ := by
              rw [hu]; group
          _ = s ^ 2 * (u * s ^ 2 * (u⁻¹ * Y * u) * (s ^ 2)⁻¹ * (u⁻¹ * Y⁻¹ * u) * u⁻¹) *
              (s ^ 2)⁻¹ := by group
          _ = s ^ 2 * (u * s ^ 2 * Y * (s ^ 2)⁻¹ * Y⁻¹ * u⁻¹) * (s ^ 2)⁻¹ := by
              rw [show u⁻¹ * Y * u = Y by rw [mul_assoc, hc.eq]; group,
                show u⁻¹ * Y⁻¹ * u = Y⁻¹ by rw [mul_assoc, hc.inv_left.eq]; group]
          _ = _ := by simp only [commutatorElement_def, Y]; group
      · rw [BraidGroup.insertBeforeLast_apply, map_inv, hA,
          show doubleLast (K + 1) a =
            natGen (K + 3) K * natGen (K + 3) (K + 1) ^ 2 * natGen (K + 3) K from
            BraidGroup.doubleLast_natGen_sq K]
        set s := natGen (K + 3) K
        set u := natGen (K + 3) (K + 1)
        rw [show u * (s ^ 2)⁻¹ * u⁻¹ = (u * s ^ 2 * u⁻¹)⁻¹ by group, hu]
        group

/-- The loops of the last strand are absorbed over the patterns of level `n`. -/
theorem loopTerm_zero_le (n M : ℕ) : loopTerm 0 M ≤ absorbedBraids n D E n M := by
  rw [show loopTerm 0 M = (lastLoops M).range from rfl, lastLoops,
    FreeGroup.range_lift_eq_closure, Subgroup.closure_le]
  rintro _ ⟨i, rfl⟩
  obtain ⟨k, rfl⟩ : ∃ k, M = k + 1 := ⟨M - 1, by have := i.isLt; omega⟩
  have h := shift_brunnianWord_mem_absorbedBraids
    (n := n) (D := D) (E := E) (j := n) (d := 0) (k := k) (by omega)
  rw [show ofWord (brunnianWord 0) = natGen 2 0 ^ 2 by
      simp [brunnianWord, ofWord, BraidGroup.natGen_of_lt, pow_two], map_pow,
    BraidGroup.shift_natGen _ (show 0 < 2 - 1 by omega)] at h
  replace h : natGen (k + 2) k ^ 2 ∈ absorbedBraids n D E n (k + 1) := h
  obtain ⟨b, hb, -⟩ := BraidGroup.exists_loopAction_of_le (Fin.le_last i)
  have e := BraidGroup.lastLoops_loopAction b (FreeGroup.of i)
  simp only [hb, lastLoops, FreeGroup.lift_apply_of, BraidGroup.lastLoop_last] at e
  have := conj_mem_absorbedBraids h (BraidGroup.toPerm_inclusion_last (k + 1) b⁻¹)
  rw [map_inv, e] at this
  simpa [mul_assoc] using this

/-- The part of each degree on the loops is absorbed over the patterns of the complementary
level. -/
theorem loopTerm_le_absorbedBraids : ∀ {d : ℕ}, d ≤ n → ∀ M,
    loopTerm d M ≤ absorbedBraids n D E (n - d) M
  | 0, _, M => loopTerm_zero_le n M
  | d + 1, hd, M => by
    refine Subgroup.commutator_le.2 fun _ hY g hg => ?_
    obtain ⟨y, hy, rfl⟩ := hY
    rw [lastLoops, FreeGroup.range_lift_eq_closure] at hg
    induction hg using Subgroup.closure_induction with
    | one => simp
    | mem g hg =>
      obtain ⟨i, rfl⟩ := hg
      obtain ⟨K, rfl⟩ : ∃ K, M = K + 1 := ⟨M - 1, by have := i.isLt; omega⟩
      obtain ⟨b, hb, -⟩ := BraidGroup.exists_loopAction_of_le (Fin.le_last i)
      have e := BraidGroup.lastLoops_loopAction b (FreeGroup.of i)
      simp only [hb, lastLoops, FreeGroup.lift_apply_of, BraidGroup.lastLoop_last] at e
      have hy' := (BraidGroup.treeSubgroup_normal d (K + 1)).conj_mem _ hy b
      have hρ := loopTerm_le_absorbedBraids (d := d) (by omega) (K + 1)
        (BraidGroup.doublingExcess_mem_loopTerm hy')
      rw [show n - d = n - (d + 1) + 1 by omega] at hρ
      have h := conj_mem_absorbedBraids
        (commutator_mem_absorbedBraids (BraidGroup.toPerm_of_mem_treeSubgroup hy') hρ)
        (BraidGroup.toPerm_inclusion_last (K + 1) b⁻¹)
      convert h using 1
      rw [e, map_inv, map_mul, map_mul, map_inv]
      simp only [commutatorElement_def]
      group
    | mul a c ha _ iha ihc =>
      rw [show ⁅inclusion M.le_succ y, a * c⁆ = ⁅inclusion M.le_succ y, a⁆ *
          (a * ⁅inclusion M.le_succ y, c⁆ * a⁻¹) by simp only [commutatorElement_def]; group]
      refine mul_mem iha (conj_mem_absorbedBraids ihc ?_)
      rw [MonoidHom.mem_ker.1 (BraidGroup.lastLoops_range_le_pure
        (show a ∈ (lastLoops M).range by rwa [lastLoops, FreeGroup.range_lift_eq_closure]))]
      rfl
    | inv a ha ih =>
      rw [show ⁅inclusion M.le_succ y, a⁻¹⁆ = a⁻¹ * ⁅inclusion M.le_succ y, a⁆⁻¹ * (a⁻¹)⁻¹ by
        simp only [commutatorElement_def]; group]
      refine conj_mem_absorbedBraids (inv_mem ih) ?_
      rw [map_inv, MonoidHom.mem_ker.1 (BraidGroup.lastLoops_range_le_pure
        (show a ∈ (lastLoops M).range by rwa [lastLoops, FreeGroup.range_lift_eq_closure]))]
      rfl

/-- The braids of degree `n` are removable. -/
theorem treeSubgroup_le_removableBraids (hn : 1 ≤ n) : ∀ m,
    treeSubgroup n m ≤ removableBraids n D m
  | 0 => by
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    exact bot_le
  | m + 1 => by
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    refine Subgroup.normalClosure_le_normal fun x hx => absorbedBraids_zero_le ?_
    simpa using loopTerm_le_absorbedBraids (n := k + 1) le_rfl m hx

/-- The braids of the trees with `n + 2` leaves are removable. -/
theorem inclusion_treeWord_mem_removableBraids {m : ℕ} (h : n + 2 ≤ m) {x : BraidWord (n + 2)}
    (hx : BraidWord.IsTreeWord n x) : inclusion h (ofWord x) ∈ removableBraids n D m := by
  refine inclusion_mem_removableBraids h ?_
  rcases n with _ | n
  · cases hx
    exact brunnianWord_mem_removableBraids
      (MonoidHom.mem_ker.2 (BraidWord.toPerm_brunnianWord 0))
  · exact treeSubgroup_le_removableBraids (by omega) _ (BraidGroup.ofWord_mem_treeSubgroup hx)

end Canon.SlicedTangle
