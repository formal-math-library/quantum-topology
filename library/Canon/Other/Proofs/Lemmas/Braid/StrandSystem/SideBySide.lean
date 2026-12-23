import Canon.Other.Proofs.Lemmas.Braid.StrandSystem.Words
import Canon.Other.Proofs.Lemmas.FiniteType.YGraph.BlockTrack

/-!
# Closed braids side by side

A strand system whose first points move by one strand system and whose other points by another
sweeps out the two links together. Two words side by side close up so, the second word inside.

## Main results

* `Canon.StrandSystem.exists_isIsotopicMatching_of_blocks`: a system in two blocks.
* `Canon.BraidWord.exists_sideBySide`: two words side by side.
-/

noncomputable section

open Set Function
open scoped ContDiff

namespace Canon

private theorem zpow_apply_of_semiconj {α β : Type*} {σ : Equiv.Perm α} {τ : Equiv.Perm β}
    {f : β → α} (h : ∀ b, σ (f b) = f (τ b)) (i : ℤ) : ∀ b, (σ ^ i) (f b) = f ((τ ^ i) b) := by
  induction i with
  | zero => simp
  | succ i ih =>
    intro b
    rw [zpow_add_one, zpow_add_one, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, h, ih]
  | pred i ih =>
    intro b
    obtain ⟨c, rfl⟩ := τ.surjective b
    rw [← h, ← Equiv.Perm.mul_apply, ← Equiv.Perm.mul_apply, zpow_sub_one, zpow_sub_one,
      inv_mul_cancel_right, inv_mul_cancel_right, ih]

namespace StrandSystem

variable {n m : ℕ}

/-- A system whose two blocks of points move by two systems sweeps out the union of their links,
the component through each point kept. -/
theorem exists_isIsotopicMatching_of_blocks {R : StrandSystem (n + m)} {P : StrandSystem n}
    {Q : StrandSystem m} (hP : ∀ p t, R.point (Fin.castAdd m p) t = P.point p t)
    (hQ : ∀ q t, R.point (Fin.natAdd n q) t = Q.point q t) {J : Link}
    (ε : Fin P.toLink.numComponents ⊕ Fin Q.toLink.numComponents ≃ Fin J.numComponents)
    (hl : ∀ i, J.curve (ε (.inl i)) = P.toLink.curve i)
    (hr : ∀ j, J.curve (ε (.inr j)) = Q.toLink.curve j) :
    J.IsIsotopicMatching R.toLink
      (Fin.append (fun p => ε (.inl (P.componentOf p))) fun q => ε (.inr (Q.componentOf q)))
      R.componentOf := by
  have hperm : ∀ p, R.perm (Fin.castAdd m p) = Fin.castAdd m (P.perm p) := fun p =>
    R.injective 0 <| by simp only [hP, ← R.point_add_one, ← P.point_add_one]
  have hperm' : ∀ q, R.perm (Fin.natAdd n q) = Fin.natAdd n (Q.perm q) := fun q =>
    R.injective 0 <| by simp only [hQ, ← R.point_add_one, ← Q.point_add_one]
  have hz := zpow_apply_of_semiconj hperm
  have hz' := zpow_apply_of_semiconj hperm'
  let g₀ : P.Component ⊕ Q.Component → Fin (n + m) :=
    Sum.elim (fun c => Fin.castAdd m c.out) fun d => Fin.natAdd n d.out
  let g : P.Component ⊕ Q.Component → R.Component := fun c => Quotient.mk _ (g₀ c)
  have hgl : ∀ p, g (.inl (Quotient.mk _ p)) = Quotient.mk _ (Fin.castAdd m p) := fun p => by
    obtain ⟨i, hi⟩ : P.perm.SameCycle (Quotient.mk _ p : P.Component).out p :=
      Quotient.exact (Quotient.out_eq (Quotient.mk _ p : P.Component))
    exact Quotient.sound
      (⟨i, (hz i _).trans (congrArg _ hi)⟩ : R.perm.SameCycle _ _)
  have hgr : ∀ q, g (.inr (Quotient.mk _ q)) = Quotient.mk _ (Fin.natAdd n q) := fun q => by
    obtain ⟨i, hi⟩ : Q.perm.SameCycle (Quotient.mk _ q : Q.Component).out q :=
      Quotient.exact (Quotient.out_eq (Quotient.mk _ q : Q.Component))
    exact Quotient.sound
      (⟨i, (hz' i _).trans (congrArg _ hi)⟩ : R.perm.SameCycle _ _)
  have hg : Bijective g := by
    refine ⟨fun a b hab => ?_, fun d => ?_⟩
    · obtain ⟨i, hi⟩ : R.perm.SameCycle (g₀ a) (g₀ b) := Quotient.exact hab
      rcases a with a | a <;> rcases b with b | b <;> simp only [g₀, Sum.elim_inl, Sum.elim_inr, hz,
        hz', Fin.ext_iff, Fin.val_castAdd, Fin.val_natAdd] at hi
      · exact congrArg _ ((Quotient.out_eq a).symm.trans
          ((Quotient.sound (⟨i, Fin.ext hi⟩ : P.perm.SameCycle a.out b.out)).trans
            (Quotient.out_eq b)))
      · omega
      · omega
      · exact congrArg _ ((Quotient.out_eq a).symm.trans
          ((Quotient.sound (⟨i, Fin.ext (by omega)⟩ : Q.perm.SameCycle a.out b.out)).trans
            (Quotient.out_eq b)))
    · induction d using Quotient.inductionOn with
      | h x =>
        induction x using Fin.addCases with
        | left p => exact ⟨_, hgl p⟩
        | right q => exact ⟨_, hgr q⟩
  let G := Equiv.ofBijective g hg
  let e : R.Component ≃ Fin J.numComponents :=
    G.symm.trans ((Equiv.sumCongr P.componentEquiv Q.componentEquiv).trans ε)
  have hturn : ∀ c, R.turnCount (G c) = Sum.elim P.turnCount Q.turnCount c := fun c => by
    obtain ⟨k, hk⟩ : R.perm.SameCycle (g₀ c) (G c).out :=
      (Quotient.exact (Quotient.out_eq (G c))).symm
    simp only [turnCount, Sum.elim]
    rw [← hk]
    rcases c with c | c <;> refine minimalPeriod_eq_minimalPeriod_iff.2 fun j => ?_ <;>
      simp only [IsPeriodicPt, IsFixedPt, Equiv.Perm.iterate_eq_pow, ← zpow_natCast] <;>
      rw [← Equiv.Perm.mul_apply, ← zpow_add, add_comm (j : ℤ) k, zpow_add, Equiv.Perm.mul_apply,
        (R.perm ^ k).injective.eq_iff] <;>
      simp only [g₀, Sum.elim_inl, Sum.elim_inr, hz, hz', Fin.castAdd_inj, Fin.natAdd_inj]
  have hm := R.isIsotopicMatching_toLink e (fun d => g₀ (G.symm d))
    (fun d => Quotient.exact ((Quotient.out_eq d).trans (G.apply_symm_apply d).symm))
    fun d t => by
      obtain ⟨c, rfl⟩ := G.surjective d
      rw [hturn, show e (G c) = ε (Sum.map P.componentEquiv Q.componentEquiv c) from
        congrArg (fun x => ε (Sum.map P.componentEquiv Q.componentEquiv x))
          (G.symm_apply_apply c), G.symm_apply_apply]
      rcases c with c | c
      · show J.curve (ε (.inl (P.componentEquiv c))) t = _
        simp only [g₀, Sum.elim_inl, hP]
        exact (congrFun (hl (P.componentEquiv c)) t).trans
          (congrFun (curve_componentEquiv P c) t)
      · show J.curve (ε (.inr (Q.componentEquiv c))) t = _
        simp only [g₀, Sum.elim_inr, hQ]
        exact (congrFun (hr (Q.componentEquiv c)) t).trans
          (congrFun (curve_componentEquiv Q c) t)
  refine (show (Fin.append (fun p => ε (.inl (P.componentOf p))) fun q =>
      ε (.inr (Q.componentOf q))) = fun x : Fin (n + m) => e (Quotient.mk _ x) from ?_) ▸
    hm.comp fun x : Fin (n + m) => (Quotient.mk _ x : R.Component)
  funext x
  induction x using Fin.addCases with
  | left p =>
    rw [Fin.append_left, ← hgl p]
    exact congrArg (fun y => ε (Sum.map P.componentEquiv Q.componentEquiv y))
      (G.symm_apply_apply (.inl (Quotient.mk _ p))).symm
  | right q =>
    rw [Fin.append_right, ← hgr q]
    exact congrArg (fun y => ε (Sum.map P.componentEquiv Q.componentEquiv y))
      (G.symm_apply_apply (.inr (Quotient.mk _ q))).symm

end StrandSystem

namespace BraidWord

open StrandSystem BraidGroup
open SlicedTangle (shiftWord ofWord_shiftWord)

variable {n m : ℕ}

private theorem shift_zero_eq_inclusion (h : 0 + n ≤ m) :
    shift 0 h = inclusion (m := n) (n := m) (by omega) := by
  ext i
  simp

/-- Two words side by side: strand systems with the links of the two words, moving in bands of
radii with the second inside, that make up the system of a word of the braid. -/
theorem exists_sideBySide (v : BraidWord n) (w : BraidWord m) :
    ∃ (u : BraidWord (n + m)) (P : StrandSystem n) (Q : StrandSystem m),
      ofWord u = inclusion (Nat.le_add_right n m) (ofWord v) * shift n le_rfl (ofWord w) ∧
      v.closedLink.IsIsotopicMatching P.toLink v.componentAt P.componentOf ∧
      w.closedLink.IsIsotopicMatching Q.toLink w.componentAt Q.componentOf ∧
      (∀ p t, (P.point p t).1 ≤ n) ∧ (∀ q t, (n : ℝ) + 1 ≤ (Q.point q t).1) ∧
      (∀ p t, u.closedSystem.point (Fin.castAdd m p) t = P.point p t) ∧
      ∀ q t, u.closedSystem.point (Fin.natAdd n q) t = Q.point q t := by
  set a := shiftWord 0 (show 0 + n ≤ n + m by omega) v with ha
  set b := shiftWord n (le_refl (n + m)) w with hb
  set u := a ++ b with hu
  set L : ℝ := (u.length : ℝ) + 1 with hLdef
  have hlen : (u.length : ℝ) = v.length + w.length := by simp [u, a, b, shiftWord]
  have hw₀ : (0 : ℝ) ≤ w.length := Nat.cast_nonneg _
  have hv₀ : (0 : ℝ) ≤ v.length := Nat.cast_nonneg _
  have hL : 0 < L := u.succ_length_pos
  have hvL : (track v).len ≤ L := by
    show (v.length : ℝ) ≤ L
    linarith
  have hwL : (track w).len ≤ L := by
    show (w.length : ℝ) ≤ L
    linarith
  have haL : (a.length : ℝ) = v.length := by simp [a, shiftWord]
  -- the two blocks of the track
  set T : Track m := (track ([] : BraidWord m)).appendAt (track w) v.length
    (by show (([] : BraidWord m).length : ℝ) ≤ _; simp) with hT
  have hTp : ∀ q s, T.point q s = (track w).point q (s - v.length) := fun q s => by
    simp [T, Track.appendAt, track, strandX, strandY, base]
  have hTL : T.len ≤ L := by
    show (v.length : ℝ) + w.length ≤ L
    linarith
  have hbase : ∀ (x : Fin (n + m)), (n ≤ (x : ℕ) → False) → ∀ s,
      (track b).point x s = base x := fun x hx s => by
    rw [hb, track_shiftWord_point, dif_neg fun h => hx h.1]
  have hpl : ∀ p s, (track u).point (Fin.castAdd m p) s = (track v).point p s := by
    have hperm : ∀ p, (((track a).perm (Fin.castAdd m p) : Fin (n + m)) : ℕ) < n := fun p => by
      have h := (track a).after (Fin.castAdd m p) (a.length : ℝ) le_rfl
      rw [ha, track_shiftWord_point, dif_pos ⟨Nat.zero_le _, by simp⟩,
        (track v).after _ _ (by rw [← ha, haL]; exact le_rfl)] at h
      have := congrArg Prod.fst h
      simp [toBlock, base, ← ha] at this
      omega
    intro p s
    rw [hu, track_append_point]
    simp only [Track.appendAt, hbase _ (fun h => absurd (hperm p) (not_lt.2 h)), sub_self,
      add_zero]
    rw [ha, track_shiftWord_point, dif_pos ⟨Nat.zero_le _, by simp⟩]
    simp [toBlock]
  have hpr : ∀ q s, (track u).point (Fin.natAdd n q) s = toBlock n (T.point q s) := by
    intro q s
    have ht : ∀ s, (track a).point (Fin.natAdd n q) s = base (Fin.natAdd n q) := fun s => by
      rw [ha, track_shiftWord_point, dif_neg fun h => by simp at h]
    have hperm : (track a).perm (Fin.natAdd n q) = Fin.natAdd n q := base_injective <| by
      rw [← (track a).after _ _ le_rfl, ht]
    rw [hu, track_append_point]
    simp only [Track.appendAt, ht, hperm, add_sub_cancel, haL]
    rw [hb, track_shiftWord_point, dif_pos ⟨by simp, by simp⟩, hTp]
    simp
  have hσ : ∀ p, u.closedSystem.perm (Fin.castAdd m p) = Fin.castAdd m ((track v).perm p) :=
    fun p => base_injective <| by
      show base ((track u).perm _) = _
      rw [← (track u).after _ L (by show (u.length : ℝ) ≤ L; linarith), hpl,
        (track v).after _ L hvL]
      rfl
  have hσ' : ∀ q, u.closedSystem.perm (Fin.natAdd n q) = Fin.natAdd n (T.perm q) :=
    fun q => base_injective <| by
      show base ((track u).perm _) = _
      rw [← (track u).after _ L (by show (u.length : ℝ) ≤ L; linarith), hpr, T.after _ L hTL]
      simp [toBlock, base, add_assoc]
  -- the second block, moved outwards
  set S := T.close L hTL hL with hS
  obtain ⟨Q, hQ⟩ : ∃ Q : StrandSystem m, Q.perm = S.perm ∧
      ∀ q t, Q.point q t = toBlock n (S.point q t) :=
    ⟨⟨S.perm, fun q t => toBlock n (S.point q t),
      fun q => (contDiff_const.add (S.contDiff q).fst).prodMk (S.contDiff q).snd,
      fun q t => by rw [S.point_add_one], fun t x y h => S.injective t
        (Prod.ext (by simpa [toBlock] using congrArg Prod.fst h)
          (congrArg Prod.snd h :))⟩, rfl, fun _ _ => rfl⟩
  refine ⟨u, (track v).close L hvL hL, Q,
    by rw [hu, ofWord_append, ofWord_shiftWord, ofWord_shiftWord, shift_zero_eq_inclusion],
    v.isIsotopicMatching_closedLink_close rfl (fun _ _ => rfl) hvL hvL hL, ?_,
    fun p t => (strand_mem_box v _ _).1.2, fun q t => ?_, fun p t => ?_, fun q t => ?_⟩
  · -- delayed and moved
    refine (w.isIsotopicMatching_closedLink_close rfl (fun _ _ => rfl) hwL hwL hL).trans ?_
    refine (Track.isIsotopicMatching_close_of_family (T := track w) (S := T) (hTL := hwL) (hL :=
        hL) (hSL := hTL) (hL' := hL)
      (fun z q t => (track w).point q (t * L - z * v.length))
      (fun q => ((track w).contDiff q).comp (by fun_prop))
      (fun z hz q t ht => (track w).before q _ (by nlinarith [hz.1]))
      (fun z hz q t ht => (track w).after q _ (by
        show (w.length : ℝ) ≤ _
        nlinarith [hz.2]))
      (fun z _ t => (track w).injective _) (fun q t => by simp)
      (fun q t => by rw [hTp, one_mul])).trans ?_
    refine isIsotopicMatching_of_family
      (H := fun z q t => (z * n + (S.point q t).1, (S.point q t).2))
      (fun q => ((contDiff_fst.mul contDiff_const).add
          ((S.contDiff q).comp contDiff_snd).fst).prodMk
        ((S.contDiff q).comp contDiff_snd).snd)
      (fun z _ q t => by rw [S.point_add_one])
      (fun z _ t x y h => S.injective t (by simpa [Prod.ext_iff] using h))
      (fun q t => by simp [hS]) (fun q t => by simp [hQ.2, toBlock]) hQ.1
  · have := (strand_mem_box w ((T.perm ^ ⌊t⌋) q) (Int.fract t * L - v.length)).1.1
    rw [hQ.2]
    show (n : ℝ) + 1 ≤ n + (T.point ((T.perm ^ ⌊t⌋) q) (Int.fract t * L)).1
    rw [hTp]
    exact add_le_add le_rfl this
  · show (track u).point ((u.closedSystem.perm ^ ⌊t⌋) _) (Int.fract t * L) = _
    rw [zpow_apply_of_semiconj hσ, hpl]
    rfl
  · show (track u).point ((u.closedSystem.perm ^ ⌊t⌋) _) (Int.fract t * L) = _
    rw [zpow_apply_of_semiconj hσ', hpr, hQ.2]
    rfl

end BraidWord

end Canon

end
