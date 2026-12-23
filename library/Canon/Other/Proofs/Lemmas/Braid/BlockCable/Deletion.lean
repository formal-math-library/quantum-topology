import Canon.Other.Proofs.Knot.Link.Sublink
import Canon.Other.Proofs.Lemmas.Braid.BlockCable.Projection
import Canon.Other.Proofs.Lemmas.Braid.CodeSoundness
import Canon.Other.Proofs.Lemmas.Braid.StrandSystem.Closure
import Canon.Other.Proofs.Lemmas.Knot.Tangle.NumberedClosure
import Canon.Other.Proofs.Lemmas.Knot.Tangle.NumberedDiagram

/-!
# Closed words with strands deleted

Deleting some of the components of a closed word leaves the closure of the word without their
strands. So a word that gives back a word of a link when some strands are deleted closes to a
link with a sublink isotopic to it.

## Main results

* `Canon.BraidWord.exists_numberedDiagram_of_deletion`
-/

noncomputable section

open Set Filter
open scoped Topology

namespace Canon.BraidWord

open BraidGroup CableFormula LinkDiagram SlicedTangle

/-- A function that a permutation keeps is constant on its cycles. -/
theorem apply_eq_of_sameCycle {α β : Type*} {π : Equiv.Perm α} {f : α → β}
    (hf : ∀ x, f (π x) = f x) {x y : α} (h : π.SameCycle x y) : f x = f y := by
  obtain ⟨k, rfl⟩ := h
  induction k using Int.induction_on with
  | zero => simp
  | succ k ih => rw [add_comm, zpow_add, zpow_one, Equiv.Perm.mul_apply, hf, ih]
  | pred k ih =>
    refine ih.trans ?_
    conv_lhs => rw [show (-(k : ℤ)) = 1 + (-(k : ℤ) - 1) by ring, zpow_add, zpow_one,
      Equiv.Perm.mul_apply]
    exact hf _

theorem map_rev_map_rev {n : ℕ} (w : BraidWord n) :
    ((w.map (Prod.map Fin.rev _root_.id) : BraidWord n).map (Prod.map Fin.rev _root_.id) :
      BraidWord n) = w := by
  simp [List.map_map, Function.comp_def, Prod.map]

/-- The start of the block in place of a position counted from the other side. -/
theorem blockStart_rev {n : ℕ} (s : Fin n → ℕ) (p : Fin n) :
    blockStart (s ∘ Fin.rev) p.rev + blockStart s p + s p = ∑ q, s q := by
  have h : blockStart (s ∘ Fin.rev) p.rev = ∑ q ∈ Finset.Ioi p, s q := by
    refine Finset.sum_equiv Fin.revPerm (fun q => ?_) fun q _ => rfl
    simp only [Finset.mem_Iio, Finset.mem_Ioi, Fin.revPerm_apply]
    exact Fin.lt_rev_iff
  rw [h, add_assoc, blockStart, add_comm (∑ q ∈ _, s q) (s p),
    ← Finset.sum_insert (show p ∉ Finset.Iio p by simp), ← Finset.sum_union]
  · refine Finset.sum_congr ?_ fun _ _ => rfl
    ext q
    simp [le_iff_eq_or_lt]
    rcases lt_trichotomy q p with h | h | h <;> simp [h]
  · simp only [Finset.disjoint_left, Finset.mem_Ioi, Finset.mem_insert, Finset.mem_Iio]
    rintro q hq (rfl | h)
    · exact lt_irrefl _ hq
    · exact lt_asymm hq h

/-- With blocks of at most one strand, a cable read from the other side is the cable read from
there. -/
theorem blockLetters_rev {n : ℕ} : ∀ (w : BraidWord (n + 1)) (s : Fin (n + 1) → ℕ),
    (∀ p, s p ≤ 1) →
    blockLetters (w.map (Prod.map Fin.rev _root_.id) : BraidWord (n + 1)) (s ∘ Fin.rev) =
      (blockLetters w s).map (Prod.map ((∑ p, s p) - 2 - ·) _root_.id)
  | [], _, _ => rfl
  | (e, b) :: w, s, hs => by
    have hl : left e.rev = (right e).rev := Fin.ext (by have := e.isLt; simp [left, right])
    have hr : right e.rev = (left e).rev := Fin.ext (by have := e.isLt; simp [left, right]; omega)
    show blockLetters ((e.rev, b) :: w.map _) _ = _
    rw [blockLetters_cons, blockLetters_cons, List.map_append]
    refine congrArg₂ (· ++ ·) ?_ ?_
    · have h := blockStart_rev s (right e)
      rw [blockStart_right] at h
      simp only [blockGrid, hl, hr, Function.comp_apply, Fin.rev_rev]
      rcases Nat.le_one_iff_eq_zero_or_eq_one.1 (hs (left e)) with h₁ | h₁ <;>
        rcases Nat.le_one_iff_eq_zero_or_eq_one.1 (hs (right e)) with h₂ | h₂ <;>
        simp [gridLetters, rowLetters, List.range_succ, h₁, h₂] at h ⊢
      omega
    · have hswap : (s ∘ Fin.rev) ∘ Equiv.swap (left e.rev) (right e.rev) =
          (s ∘ Equiv.swap (left e) (right e)) ∘ Fin.rev := by
        funext q
        simp only [Function.comp_apply, hl, hr, Equiv.swap_apply_def]
        congr 1
        split_ifs <;> simp_all [Fin.rev_eq_iff, eq_comm]
      show blockLetters (w.map _) ((s ∘ Fin.rev) ∘ _) = _
      rw [hswap, blockLetters_rev w (s ∘ Equiv.swap (left e) (right e)) fun p => hs _,
        sum_comp_swap]

/-- **Some components of a closed word deleted.** If deleting the strands of colour `true` leaves
the letters of a word whose closure is `P`, the closed word draws a framed link whose other
components are carried onto `P` by an ambient isotopy. -/
theorem exists_numberedDiagram_of_deletion {n N : ℕ} {P : Link} {w₀ : BraidWord (n + 1)}
    (hP : w₀.closureDiagram.Represents P) {v : BraidWord (N + 1)} {d : Fin (N + 1) → Bool}
    (hd : topColours d v = d) (hn : ∑ p, (bif d p then 0 else 1) = n + 1)
    (hdel : blockLetters v (fun p => bif d p then 0 else 1) =
      natLetters (w₀.map (Prod.map Fin.rev _root_.id) : BraidWord (n + 1))) :
    ∃ (F : SpatialFramedLink) (c : Fin (N + 1) → Fin F.numComponents)
      (ι : Fin P.numComponents → Fin F.numComponents) (hc : topColours c v = c),
      (closeUp (cutClosure (Coupon := NoCoupon (Fin F.numComponents)) c v hc)).IsNumberedDiagram ∧
      Function.Injective ι ∧ (∀ p, d p = false ↔ c p ∈ range ι) ∧
      ∃ (ψ : AmbientIsotopy) (h : Fin P.numComponents → CircleReparam),
        ∀ i t, ψ.toFun 1 (F.curve (ι i) t) = P.curve i ((h i).toFun t) := by
  classical
  obtain ⟨v₀, rfl⟩ : ∃ v₀ : BraidWord (N + 1),
      v = (v₀.map (Prod.map Fin.rev _root_.id) : BraidWord (N + 1)) :=
    ⟨_, (map_rev_map_rev v).symm⟩
  obtain ⟨L, hg, strand, hs⟩ : ∃ L : Link, v₀.closureDiagram.IsProjectionOf L :=
    ⟨_, isProjectionOf_closedLink v₀⟩
  obtain ⟨g, hf⟩ := v₀.exists_labelsPositions hs
  obtain ⟨hinj, hrange, hcr, hedge, hfree⟩ := id hs
  let W : v₀.closureDiagram.Drawing L :=
    ⟨⟨hg, strand, hinj, hrange, fun c => (hcr c).1, fun c => (hcr c).2.1, fun c => (hcr c).2.2,
      hedge, hfree⟩, ((Finite.equivFin _).trans (finCongr hfree.symm)).symm⟩
  have hlab : IsLabelledClosure (ofWord v₀) (L.blackboard hg.immersed) g :=
    ⟨v₀, rfl, L, hg, strand, Equiv.refl _, hs, hf, SpatialFramedLink.isIsotopicVia_refl _⟩
  -- the strands that stay
  set keep : Fin (N + 1) → ℕ := fun p => bif d p.rev then 0 else 1 with hkeep
  have hinv : ∀ p, d (toPerm (ofWord v₀) p).rev = d p.rev := fun p =>
    (topColours_map_rev v₀ d p).symm.trans (congrFun hd _)
  let q : Fin L.numComponents → ℕ := fun i => keep (Function.surjInv (hf.surjective hs) i)
  have hq : ∀ p, q (g p) = keep p := fun p => by
    refine congrArg (fun b => bif b then 0 else 1) ?_
    exact apply_eq_of_sameCycle (f := fun p => d p.rev) hinv
      ((hf.apply_eq_iff hs _ _).1 (Function.surjInv_eq (hf.surjective hs) (g p)))
  have hq1 : ∀ i, q i ≤ 1 := fun i => by
    simp only [q, keep]
    cases d (Function.surjInv (hf.surjective hs) i).rev <;> simp
  let j : v₀.closureDiagram.Component → ℕ := q ∘ W.componentEquiv
  let C : Finset (Fin L.numComponents) := Finset.univ.filter fun i => q i = 1
  have hj : ∀ i, j (W.componentEquiv.symm i) = q i := fun i => by simp [j]
  let toC : W.Parallels j ≃ {i // i ∈ C} :=
    { toFun := fun p => ⟨p.1, by
        have := p.2.isLt.trans_le (hj p.1).le
        have := hq1 p.1
        simp [C]
        omega⟩
      invFun := fun i => ⟨i.1, ⟨0, by
        rw [hj, show q i.1 = 1 from (Finset.mem_filter.1 i.2).2]
        exact Nat.one_pos⟩⟩
      left_inv := fun p => Drawing.parallels_ext rfl (by
        have := p.2.isLt.trans_le (hj p.1).le
        have := hq1 p.1
        show 0 = _
        omega)
      right_inv := fun i => rfl }
  let eM : W.Parallels j ≃ Fin (L.sublink C).numComponents :=
    toC.trans (C.orderIsoOfFin rfl).toEquiv.symm
  have hM : ∀ p, (L.sublink C).curve (eM p) = L.curve p.1 := fun p =>
    congrArg L.curve (congrArg Subtype.val ((C.orderIsoOfFin rfl).apply_symm_apply (toC p)))
  obtain ⟨ε, hvis⟩ := (W.eventually_exists_visits j).exists
  obtain ⟨V, hV⟩ := hvis (L.sublink C) eM fun p => by
    have := p.2.isLt.trans_le (hj p.1).le
    have := hq1 p.1
    have hk : (p.2 : ℕ) = 0 := by omega
    rw [hM]
    funext t
    simp [parallelCurve, hk]
  obtain ⟨strand', hproj, -⟩ := exists_isProjectionVia_blockCable W hf (j := j) (s := keep)
    (fun p => by rw [hj, hq]) eM V hV
  have hletters : blockLetters v₀ keep = natLetters w₀ := by
    have h := blockLetters_rev (v₀.map (Prod.map Fin.rev _root_.id) : BraidWord (N + 1))
      (fun p => bif d p then 0 else 1) fun p => by cases d p <;> simp
    rw [map_rev_map_rev, hdel, hn] at h
    refine h.trans ?_
    simp only [natLetters, List.map_map]
    refine List.map_congr_left fun a _ => Prod.ext ?_ rfl
    have := a.1.isLt
    simp only [Function.comp_apply, Prod.map_fst, Fin.val_rev]
    omega
  have hsum : ∑ p, keep p = n + 1 :=
    (Equiv.sum_comp Fin.revPerm fun p => bif d p then 0 else 1).trans hn
  have hrep : w₀.closureDiagram.Represents (L.sublink C) := by
    have key : ∀ m, m = n + 1 → (toWord m (natLetters w₀)).closureDiagram.IsProjectionOf
        (L.sublink C) → w₀.closureDiagram.IsProjectionOf (L.sublink C) := by
      rintro m rfl h
      have e : toWord (n + 1) (natLetters w₀) = w₀ := by
        refine (List.filterMap_map ..).trans ?_
        simp [Prod.map]
      rwa [e] at h
    refine ⟨L.sublink C, Link.isIsotopic_refl _, key _ hsum ?_⟩
    have h : (v₀.blockCable keep).closureDiagram.IsProjectionOf (L.sublink C) :=
      ⟨V.generic, strand', hproj⟩
    rw [blockCable, hletters] at h
    exact h
  obtain ⟨eP, ψ, h, hψ⟩ := LinkDiagram.Represents.isIsotopic hrep hP
  let ι : Fin P.numComponents → Fin L.numComponents := fun i => (eM.symm (eP.symm i)).1
  refine ⟨L.blackboard hg.immersed, g ∘ Fin.rev, ι, hlab.topColours_rev,
    isNumberedDiagram_closeUp_of_drawn (F := L.blackboard hg.immersed) (f := g)
      (e := Equiv.refl _) hg hs hf
      (SpatialFramedLink.isIsotopicVia_refl _) _,
    fun a b hab => ?_, fun p => ?_, ψ, fun i => h (eP.symm i), fun i t => ?_⟩
  · refine eP.symm.injective (eM.symm.injective (Drawing.parallels_ext hab ?_))
    have := (eM.symm (eP.symm a)).2.isLt.trans_le (hj _).le
    have := hq1 (eM.symm (eP.symm a)).1
    have := (eM.symm (eP.symm b)).2.isLt.trans_le (hj _).le
    have := hq1 (eM.symm (eP.symm b)).1
    omega
  · constructor
    · intro hp
      refine ⟨eP (eM ⟨g p.rev, ⟨0, ?_⟩⟩), ?_⟩
      · rw [hj, hq]
        simp [keep, hp]
      · show (eM.symm (eP.symm (eP (eM _)))).1 = g p.rev
        rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
    · rintro ⟨i, hi⟩
      have hlt := (eM.symm (eP.symm i)).2.isLt.trans_le
        ((hj _).trans ((congrArg q (show _ = g p.rev from hi)).trans (hq _))).le
      cases hp : d p with
      | false => rfl
      | true => simp [keep, hp] at hlt
  · refine (congrArg (ψ.toFun 1) ?_).trans ((hψ (eP.symm i) t).trans ?_)
    · show L.curve (eM.symm (eP.symm i)).1 t = (L.sublink C).curve (eP.symm i) t
      rw [← hM, Equiv.apply_symm_apply]
    · rw [Equiv.apply_symm_apply]

end Canon.BraidWord

end
