import Canon.Other.Proofs.Lemmas.FiniteType.LMO.BandSlideForm
import Canon.Other.Proofs.Lemmas.FiniteType.LMO.ClosedBraidBeads
import Canon.Other.Proofs.Lemmas.FiniteType.LMO.ClosedBraidValue
import Canon.Other.Proofs.Lemmas.FiniteType.LMO.KirbyInvariance
import Canon.Other.Proofs.Lemmas.FiniteType.LMO.SlideWord

/-!
# Band slides keep `[ι_n Ž]`

A band slide is, up to directions, the passage from a closed braid to the closure of its cable
with a letter on top. Both classes are those of the glued series of the words, and the algebra of
the slide makes them equal.

## Main results

* `Canon.FiniteType.LMO.IsIotaValue.of_isBandSlide`.
-/

noncomputable section

namespace Canon.FiniteType.LMO

open _root_.Canon.FiniteType.Gluing CupTree BraidWord CableFormula BraidGroup Function Kontsevich
  Kontsevich.ClosedBraid

/-- A closed word with two positions on different circles has a numbering of its circles with
starts at these positions on the first two. -/
theorem exists_starts {n : ℕ} (w : BraidWord n) {a b : Fin n}
    (hab : ¬(toPerm (ofWord w)).SameCycle a b) :
    ∃ (k : ℕ) (x : Fin (k + 2) → Fin n),
      IsGluing (closureGluing (toPerm (ofWord w))⁻¹ x) ∧ x 0 = a ∧ x 1 = b := by
  have hne : closedBraidCircle w a ≠ closedBraidCircle w b := fun h =>
    hab ((closedBraidCircle_eq_iff w a b).1 h)
  obtain ⟨k, hk⟩ : ∃ k, ClosedBraid.numCircles w = k + 2 :=
    Nat.exists_eq_add_of_le' (Nat.one_lt_iff_ne_zero_and_ne_one.2 ⟨fun h => by
      have := (closedBraidCircle w a).isLt; omega, fun h => hne (Fin.ext (by
        have := (closedBraidCircle w a).isLt
        have := (closedBraidCircle w b).isLt
        omega))⟩)
  set a' := finCongr hk (closedBraidCircle w a)
  set b' := Equiv.swap 0 a' (finCongr hk (closedBraidCircle w b)) with hb'
  have hb0 : b' ≠ 0 := fun h => hne <| (finCongr hk).injective <| by
    rw [hb', Equiv.swap_apply_eq_iff, Equiv.swap_apply_left] at h
    exact h.symm
  let e : Fin (k + 2) ≃ Fin (ClosedBraid.numCircles w) :=
    ((Equiv.swap 1 b').trans (Equiv.swap 0 a')).trans (finCongr hk).symm
  have he0 : e 0 = closedBraidCircle w a := by
    simp [e, a', Equiv.swap_apply_of_ne_of_ne zero_ne_one hb0.symm]
  have he1 : e 1 = closedBraidCircle w b := by simp [e, b']
  let x : Fin (k + 2) → Fin n := fun j => if j = 0 then a else if j = 1 then b else startPos w (e j)
  have hx : ∀ j, closedBraidCircle w (x j) = e j := fun j => by
    simp only [x]
    split_ifs with h₀ h₁
    · rw [h₀, he0]
    · rw [h₁, he1]
    · exact closedBraidCircle_startPos w _
  refine ⟨k, x, (isGluing_closureGluing w).of_isRotated e.symm fun c => ?_, if_pos rfl, by simp [x]⟩
  refine (closureGluing_isRotated_of_sameCycle ?_).2
  exact Equiv.Perm.sameCycle_inv.2 ((closedBraidCircle_eq_iff w _ _).1 (by
    rw [hx, e.apply_symm_apply, closedBraidCircle_startPos]))

/-- A band slide keeps `[ι_n Ž]`. -/
theorem IsIotaValue.of_isBandSlide {n : ℕ} {A B : SpatialFramedLink}
    {v : TruncatedTrivalentAlgebra ℂ n} (hv : IsIotaValue n A v) (h : A.IsBandSlide B) :
    IsIotaValue n B v := by
  obtain ⟨m, N, w, t, one, W, A', C, f, g, φ, hφ, hAA, hf, h01, ht, hN, hone, rfl, hg, hA, hC,
      hB⟩ :=
    h.exists_closedBraids
  obtain ⟨k, x, hp, hx0, hx1⟩ := exists_starts w h01
  have hs : ∀ q, 1 ≤ t q := fun q => by rw [ht]; split_ifs <;> omega
  choose fc hfc using fun a => exists_cablePlaces (s := t) hN a
  have hp' := isGluing_closureGluing_cable hs hN ht hp hx0 hx1 one hone false hfc
  obtain ⟨H, hH, hν⟩ := SpatialFramedLink.exists_nu.choose_spec.choose_spec |> fun h =>
    (⟨_, h.1, h.2⟩ : ∃ H : ∀ l, ChordSpace ℂ Skeleton.circle l,
      hump.IsKontsevichIntegral H ∧ humpInverse * UnframedCircleSeries.mk H = 1)
  have key := iotaSeries_glue_slide_word (nn := n) hs hN ht hp one hone false hp' hx0 hx1 hH hν
  -- the value of the link slid
  have hvA : v = iotaSeries n ((List.finRange (k + 2)).foldr
      (fun j => CircleChordSeries.connectSumAt (.inl j)
        (humpInverse.deframe ^ (minimalPeriod ((toPerm (ofWord w))⁻¹ :
          Equiv.Perm (Fin (m + 2))) (x j) + 1)))
      fun d => FramedChordSpace.glue hp (ChordSeries.component ℂ ((m + 2) + (m + 2)) d
        (braidValue kzAssociator w))) := by
    rw [(hv.of_isIsotopicUnoriented hAA).unique (hf.isIotaValue n),
      iotaSeries_closedBraidSeries (x := x) hp]
    simp only [sub_self, framingFactor_zero, mul_one]
    rfl
  -- the value of the result
  refine IsIotaValue.of_isIsotopicUnoriented ?_ hB
  have hz := hg.isIotaValue_of_framing n φ hφ
  rw [iotaSeries_closedBraidSeries (x := cableStart hs hN x) hp'] at hz
  convert hz using 1
  rw [hvA, key]
  refine congrArg _ (List.foldr_ext _ _ _ fun j _ Y => ?_)
  have hL : cableStart hs hN x 1 = left one := Fin.ext (by
    have h0 : t 0 = 2 := by rw [ht, if_pos (Equiv.Perm.SameCycle.refl _ _)]
    simp [cableStart, lastPlace, left, blockStart_zero, h0, hone])
  congr 2
  refine congrArg framingFactor ?_
  rw [hC, closedBraidCircle_startPos, add_sub_cancel_left, ← hL]
  have hiff : (closedBraidCircle _ (cableStart hs hN x 1) =
      closedBraidCircle _ (cableStart hs hN x j)) ↔ j = 1 :=
    ((bijective_closedBraidCircle_comp hp').1.eq_iff (a := 1) (b := j)).trans eq_comm
  simp only [hiff]
  split_ifs <;> first | rfl | contradiction

end Canon.FiniteType.LMO

end
