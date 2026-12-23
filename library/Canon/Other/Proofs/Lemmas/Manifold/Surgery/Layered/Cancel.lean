import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Layered.Cancel.Meridian
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Layered.Cancel.Placed
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Layered.Linearise
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.MeridianPair.Deletion

/-!
# A letter and its inverse cancel

Two neighbouring layers along one band with opposite signs become, after one slide of the upper
over the lower, a component with a meridian framed zero. Both are deleted by Kirby moves.

## Main results

* `LayerCollar.equivalent_cancel`.
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff

namespace Canon.LayerCollar

open Real (smoothTransition)
open SpatialFramedLink (IsIsotopic IsKirbyEquivalent)

variable {F : Type} [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
  (c : LayerCollar F)

/-- The layers of a link which are left when two neighbouring ones are dropped keep their
class when they are lowered to the levels without a gap. -/
theorem isIsotopic_of_gap (u v : List (SignedBand F)) {G : SpatialFramedLink}
    (e : Fin G.numComponents ≃ Fin (u ++ v).length)
    (hG : ∀ l, G.curve l = (fun t => c.thickBand ((u ++ v)[(e l : ℕ)])
        (if (e l : ℕ) < u.length then (e l : ℕ) else (e l : ℕ) + 2 : ℕ) ((t, 0), 0)) ∧
      G.framing l = fun t => fderiv ℝ (c.thickBand ((u ++ v)[(e l : ℕ)])
        (if (e l : ℕ) < u.length then (e l : ℕ) else (e l : ℕ) + 2 : ℕ)) ((t, 0), 0)
          (turn ((u ++ v)[(e l : ℕ)]).sign t)) :
    G.IsIsotopic (c.layeredLink (u ++ v)) := by
  set z : Fin G.numComponents → ℝ → ℝ := fun l x => (1 - smoothTransition x) *
    ((if (e l : ℕ) < u.length then (e l : ℕ) else (e l : ℕ) + 2 : ℕ) : ℝ) +
      smoothTransition x * ((e l : ℕ) : ℝ) with hz
  have hmono : ∀ x l l', (e l : ℕ) < (e l' : ℕ) → z l x < z l' x := fun x l l' h => by
    have h0 := Real.smoothTransition.nonneg x
    have h1 := Real.smoothTransition.le_one x
    have hle : (((if (e l : ℕ) < u.length then (e l : ℕ) else (e l : ℕ) + 2 : ℕ)) : ℝ) + 1 ≤
        ((if (e l' : ℕ) < u.length then (e l' : ℕ) else (e l' : ℕ) + 2 : ℕ) : ℝ) := by
      norm_cast
      split_ifs <;> omega
    have hle' : ((e l : ℕ) : ℝ) + 1 ≤ (e l' : ℕ) := by exact_mod_cast h
    simp only [hz]
    nlinarith [mul_le_mul_of_nonneg_left hle (sub_nonneg.2 h1),
      mul_le_mul_of_nonneg_left hle' h0]
  refine ⟨e, c.isIsotopicVia_of_bands (L := G) (L' := c.layeredLink (u ++ v)) e
    (fun l _ => (u ++ v)[(e l : ℕ)]) z
    (fun l => ((u ++ v)[(e l : ℕ)]).isAnnularBand.contMDiff.comp contMDiff_snd)
    (fun _ _ => rfl)
    (fun l => ((contDiff_const.sub Real.smoothTransition.contDiff).mul contDiff_const).add
      (Real.smoothTransition.contDiff.mul contDiff_const))
    (fun x l l' s t hll h => ?_) (fun l => ?_) (fun l => ?_) (fun l => ?_) fun l => ?_⟩
  · rcases Nat.lt_trichotomy (e l : ℕ) (e l' : ℕ) with hlt | heq | hlt
    · exact absurd h (hmono x l l' hlt).ne
    · exact absurd (e.injective (Fin.ext heq)) hll
    · exact absurd h.symm (hmono x l' l hlt).ne
  all_goals simp only [hz, Real.smoothTransition.zero, Real.smoothTransition.one, sub_zero,
    sub_self, one_mul, zero_mul, add_zero, zero_add]
  · exact (hG l).1
  · exact (hG l).2
  · rfl
  · rfl

/-- A letter followed by its inverse may be dropped from a word. -/
theorem equivalent_cancel (u v : List (SignedBand F)) (b : SignedBand F) :
    c.Equivalent (u ++ b :: b.inverse :: v) (u ++ v) := by
  set k := u.length
  set w := u ++ b :: b.inverse :: v with hw
  obtain ⟨c', r, hr, hiso, hlin⟩ := c.exists_linearise b k
  have hlen : w.length = (u ++ v).length + 2 := by simp [hw]; omega
  have hk : k + 1 < w.length := by simp [hw, k]
  have hb : w[k] = b := by simp [hw, k]
  have hb' : w[k + 1] = b.inverse := by simp [hw, k, List.getElem_append_right]
  obtain ⟨A, e₀, hA, ⟨P⟩, hsame⟩ := c'.exists_parallelPair b k hr hlin w hk hb hb'
  set i := e₀ ⟨k + 1, hk⟩
  set j := e₀ ⟨k, (Nat.lt_succ_self k).trans hk⟩
  -- the other layers
  let old : Fin (u ++ v).length → Fin w.length := fun l =>
    ⟨if (l : ℕ) < k then (l : ℕ) else (l : ℕ) + 2, by
      have := l.isLt
      split_ifs <;> omega⟩
  have hold : ∀ l, w[(old l : ℕ)] = (u ++ v)[(l : ℕ)] := fun l => by
    by_cases h : (l : ℕ) < k
    · simp only [old, h, if_true, hw]
      rw [List.getElem_append_left (by exact h), List.getElem_append_left (by exact h)]
    · simp only [old, h, if_false, hw]
      have hl : k ≤ (l : ℕ) := not_lt.1 h
      rw [List.getElem_append_right (by omega), List.getElem_append_right hl]
      simp only [show (l : ℕ) + 2 - u.length = ((l : ℕ) - u.length) + 1 + 1 by omega,
        List.getElem_cons_succ]
  have hne : ∀ l, old l ≠ ⟨k + 1, hk⟩ ∧ old l ≠ ⟨k, (Nat.lt_succ_self k).trans hk⟩ := fun l => by
    simp only [old, ne_eq, Fin.mk.injEq]
    split_ifs <;> omega
  let f₀ : Option (Fin (u ++ v).length) → {x : Fin A.numComponents // x ≠ i} := fun o =>
    o.elim ⟨j, P.ne.symm⟩ fun l => ⟨e₀ (old l), e₀.injective.ne (hne l).1⟩
  have hf₀ : Bijective f₀ := by
    refine ⟨fun a b h => ?_, fun ⟨x, hx⟩ => ?_⟩
    · rcases a with _ | a <;> rcases b with _ | b
      · rfl
      · exact absurd (e₀.injective (congrArg Subtype.val h)).symm (hne b).2
      · exact absurd (e₀.injective (congrArg Subtype.val h)) (hne a).2
      · have h' := congrArg Fin.val (e₀.injective (congrArg Subtype.val h))
        simp only [old] at h'
        exact congrArg some (Fin.ext (by split_ifs at h' <;> omega))
    · obtain ⟨⟨y, hy⟩, rfl⟩ := e₀.surjective x
      have hy1 : y ≠ k + 1 := fun e => hx (congrArg e₀ (Fin.ext e))
      have hy' : y < w.length := hy
      rcases lt_trichotomy y k with h | h | h
      · exact ⟨some ⟨y, by omega⟩, Subtype.ext (congrArg e₀ (Fin.ext (by simp [old, h])))⟩
      · exact ⟨none, Subtype.ext (congrArg e₀ (Fin.ext h.symm))⟩
      · refine ⟨some ⟨y - 2, by omega⟩, Subtype.ext (congrArg e₀ (Fin.ext ?_))⟩
        simp only [old]
        split_ifs <;> omega
  let f := Equiv.ofBijective f₀ hf₀
  obtain ⟨L', hL', hring⟩ := P.exists_isRinged f rfl
  set g : Fin (u ++ v).length ↪ Fin A.numComponents :=
    ⟨fun l => (f₀ (some l) : Fin A.numComponents), fun a b h => by
      simpa using hf₀.1 (Subtype.ext h)⟩
  set G := A.selectComponents g
  have hdel : L'.IsKirbyEquivalent G := by
    refine hring.isKirbyEquivalent_of_others finSuccEquivLast.symm finSuccEquivLast_symm_none
      fun l => ⟨?_, ?_⟩
    · show range (A.curve (f (finSuccEquivLast (finSuccEquivLast.symm (some l))) :
        Fin A.numComponents)) = range (A.curve (g l))
      rw [Equiv.apply_symm_apply]
      rfl
    · show A.framingNumber (g l) = A.framingNumber
        (f (finSuccEquivLast (finSuccEquivLast.symm (some l))) : Fin A.numComponents)
      rw [Equiv.apply_symm_apply]
      rfl
  have hG : G.IsIsotopic (c'.layeredLink (u ++ v)) := by
    refine c'.isIsotopic_of_gap u v (G := G) (Equiv.refl _) fun (l : Fin (u ++ v).length) => ?_
    obtain ⟨h1, h2⟩ := hsame (old l) (hne l).1 (hne l).2
    refine ⟨?_, ?_⟩
    · refine h1.trans (funext fun t => ?_)
      show c'.thickBand w[(old l : ℕ)] (old l : ℕ) ((t, 0), 0) = _
      rw [hold]
      rfl
    · refine h2.trans (funext fun t => ?_)
      show fderiv ℝ (c'.thickBand w[(old l : ℕ)] (old l : ℕ)) ((t, 0), 0)
        (turn (w[(old l : ℕ)]).sign t) = _
      rw [hold]
      rfl
  have iso : ∀ {X Y : SpatialFramedLink}, X.IsIsotopic Y → X.IsKirbyEquivalent Y :=
    fun h => .rel _ _ (.inl h.isIsotopicUnoriented)
  exact .trans _ _ _ (iso (hiso w)) <| .trans _ _ _ (iso ⟨e₀, hA⟩) <| .trans _ _ _ hL' <|
    .trans _ _ _ hdel <| .trans _ _ _ (iso hG) (.symm _ _ (iso (hiso (u ++ v))))

end Canon.LayerCollar
