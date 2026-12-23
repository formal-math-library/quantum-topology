import Canon.Other.Proofs.Lemmas.DiagramAlgebra.CategorifiedQuantumGroup.Moves.SlideFormulas
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.KLR.ParameterExponents
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.CategorifiedQuantumGroup.Moves.DottedSpan

/-!
# Circles move across strands

A circle left of a strand is a combination of dots on the strand times products of circles right
of it. For an upward strand the slide formulas give this for the orientation that has no fake
bubbles. The other orientation follows by induction on the number of dots, where the top term of a
slide formula or, for few dots, of the closed braid relation has a unit coefficient. Downward
strands follow by taking mates.

## Main results

* `Canon.CategorifiedQuantumGroup.circle_slide_mem`
-/

noncomputable section

namespace Canon

variable {I X k : Type*} [AddCommGroup X] [CommRing k] {D : CartanDatum I}
  {R : RootDatum D X} {P : KLRParameters D k}

namespace CategorifiedQuantumGroup

open SignedIndex TwoPresentation Generator
open GradedTwoQuiver hiding degree source target

variable {lam : X} {i j : I}

variable {M : Submodule k ((quiver R).DiagramAlgebra k)}

/-- A term with a unit coefficient lies in a submodule with the sum and the other terms. -/
private lemma top_coeff_mem {q : MvPolynomial (Fin 2) k} {e₀ : Fin 2 →₀ ℕ}
    (hu : IsUnit (MvPolynomial.coeff e₀ q)) {g : (Fin 2 →₀ ℕ) → (quiver R).DiagramAlgebra k}
    (hg : ∀ e ∈ q.support, e ≠ e₀ → g e ∈ M)
    (hs : ∑ e ∈ q.support, MvPolynomial.coeff e q • g e ∈ M) : g e₀ ∈ M := by
  classical
  have h : MvPolynomial.coeff e₀ q • g e₀ ∈ M := by
    by_cases he : e₀ ∈ q.support
    · rw [← Finset.add_sum_erase _ _ he] at hs
      refine (add_mem_cancel_right (Submodule.sum_mem _ fun e h' => ?_)).1 hs
      exact Submodule.smul_mem _ _ (hg e (Finset.mem_of_mem_erase h') (Finset.ne_of_mem_erase h'))
    · rw [MvPolynomial.notMem_support_iff.1 he, zero_smul]
      exact zero_mem M
  obtain ⟨u, hu⟩ := hu
  simpa [← hu, smul_smul] using M.smul_mem ((u⁻¹ : kˣ) : k) h

/-- The leading term of a double sum of dots times diagrams. -/
private lemma top_term_mem (hmul : ∀ a ∈ M, ∀ b ∈ M, a * b ∈ M)
    {e : (quiver R).DiagramAlgebra k} (he : ∀ n, e ^ n ∈ M)
    {f : ℕ → (quiver R).DiagramAlgebra k} {b : ℕ} (hlow : ∀ q < b, f q ∈ M)
    (h : ∑ p ∈ Finset.range (b + 2), ∑ a ∈ Finset.range (b + 2 - 1 - p),
      e ^ (a + p) * f (b + 2 - 1 - p - 1 - a) ∈ M) : f b ∈ M := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_range.2 (show 0 < b + 2 by omega))] at h
  have h' := (add_mem_cancel_right (Submodule.sum_mem _ fun p hp => ?_)).1 h
  · rw [← Finset.add_sum_erase _ _ (Finset.mem_range.2 (show 0 < b + 2 - 1 - 0 by omega))] at h'
    have h'' := (add_mem_cancel_right (Submodule.sum_mem _ fun a ha => ?_)).1 h'
    · simpa using h''
    · obtain ⟨hne, ha⟩ := Finset.mem_erase.1 ha
      have := Finset.mem_range.1 ha
      exact hmul _ (he _) _ (hlow _ (by omega))
  · obtain ⟨hne, hp⟩ := Finset.mem_erase.1 hp
    have := Finset.mem_range.1 hp
    refine Submodule.sum_mem _ fun a ha => ?_
    have := Finset.mem_range.1 ha
    exact hmul _ (he _) _ (hlow _ (by omega))

private lemma coroot_pos (lam : X) (i j : I) :
    R.coroot i (lam + R.seqWeight [pos j]) = R.coroot i lam + D.a i j := by
  simp [R.coroot_root]

private lemma mul₃_mem_rightSpan {s : SignedIndex I} {a b c : (quiver R).DiagramAlgebra k}
    (ha : a ∈ rightSpan R P lam s) (hb : b ∈ rightSpan R P lam s) (hc : c ∈ rightSpan R P lam s) :
    a * b * c ∈ rightSpan R P lam s :=
  mul_mem_rightSpan (mul_mem_rightSpan ha hb) hc

private lemma mul₃_mem_leftSpan {s : SignedIndex I} {a b c : (quiver R).DiagramAlgebra k}
    (ha : a ∈ leftSpan R P lam s) (hb : b ∈ leftSpan R P lam s) (hc : c ∈ leftSpan R P lam s) :
    a * b * c ∈ leftSpan R P lam s :=
  mul_mem_leftSpan (mul_mem_leftSpan ha hb) hc

variable [P.IsCyclic]

/-- A clockwise circle left of an upward strand. -/
private lemma left_clockwise_mem (lam : X) (i j : I) (m : ℕ) :
    (quiver R).whisker k [] [pos j] (clockwiseCircle k R i m) ∈ rightSpan R P lam (pos j) := by
  rcases eq_or_ne i j with rfl | hij
  · refine mem_rightSpan_of_congr ?_ (clockwise_slide_self R P lam i m)
    refine add_mem (neg_mem (Submodule.sum_mem _ fun p _ => sub_mem ?_ ?_))
      (Submodule.sum_mem _ fun a _ => Submodule.sum_mem _ fun b _ => ?_)
    · refine mul₃_mem_rightSpan (pow_mem_rightSpan _) ?_ (pow_mem_rightSpan _)
      refine mem_rightSpan_of_congr ?_
        (congr_of_localRelation (LocalRelation.curlRight (R := R) (P := P) lam i))
      exact neg_mem (Submodule.sum_mem _ fun f _ => mul_mem_rightSpan (pow_mem_rightSpan _)
        (whisker_mem_rightSpan (clockwiseBubble_mem_circleSpan i lam _)))
    · exact Submodule.sum_mem _ fun a _ => mul_mem_rightSpan (pow_mem_rightSpan _)
        (whisker_mem_rightSpan (clockwiseCircle_mem_circleSpan i _))
    · exact mul₃_mem_rightSpan (mul_mem_rightSpan (pow_mem_rightSpan _) (pow_mem_rightSpan _))
        (whisker_mem_rightSpan (clockwiseBubble_mem_circleSpan i lam _)) (pow_mem_rightSpan _)
  · refine mem_rightSpan_of_congr ?_ (clockwise_slide R P lam hij m)
    exact Submodule.sum_mem _ fun e _ => Submodule.smul_mem _ _ (mul_mem_rightSpan
      (pow_mem_rightSpan _) (whisker_mem_rightSpan (clockwiseCircle_mem_circleSpan i _)))

/-- A counterclockwise circle right of an upward strand. -/
private lemma right_counterclockwise_mem (lam : X) (i j : I) (m : ℕ) :
    (quiver R).whisker k [pos j] [] (counterclockwiseCircle k R i m) ∈
      leftSpan R P lam (pos j) := by
  rcases eq_or_ne i j with rfl | hij
  · refine mem_leftSpan_of_congr ?_ (counterclockwise_slide_self R P lam i m)
    refine add_mem (Submodule.sum_mem _ fun p _ => add_mem ?_ ?_)
      (Submodule.sum_mem _ fun a _ => Submodule.sum_mem _ fun b _ => ?_)
    · refine mul₃_mem_leftSpan (pow_mem_leftSpan _) ?_ (pow_mem_leftSpan _)
      refine mem_leftSpan_of_congr ?_
        (congr_of_localRelation (LocalRelation.curlLeft (R := R) (P := P) lam i))
      exact Submodule.sum_mem _ fun f _ => mul_mem_leftSpan (pow_mem_leftSpan _)
        (whisker_mem_leftSpan (counterclockwiseBubble_mem_circleSpan i _ _))
    · exact Submodule.sum_mem _ fun a _ => mul_mem_leftSpan (pow_mem_leftSpan _)
        (whisker_mem_leftSpan (counterclockwiseCircle_mem_circleSpan i _))
    · exact mul₃_mem_leftSpan (mul_mem_leftSpan (pow_mem_leftSpan _) (pow_mem_leftSpan _))
        (whisker_mem_leftSpan (counterclockwiseBubble_mem_circleSpan i _ _)) (pow_mem_leftSpan _)
  · refine mem_leftSpan_of_congr ?_ (counterclockwise_slide R P lam hij m)
    exact Submodule.sum_mem _ fun e _ => Submodule.smul_mem _ _ (mul_mem_leftSpan
      (whisker_mem_leftSpan (counterclockwiseCircle_mem_circleSpan i _)) (pow_mem_leftSpan _))

/-- A counterclockwise circle left of an upward strand. -/
private lemma left_counterclockwise_mem (lam : X) (i j : I) (b : ℕ) :
    (quiver R).whisker k [] [pos j] (counterclockwiseCircle k R i b) ∈
      rightSpan R P lam (pos j) := by
  have hμ := coroot_pos (R := R) lam i j
  rcases le_or_gt 0 (R.coroot i (lam + R.seqWeight [pos j])) with hn | hn
  · exact orientedSpan_left_mem_rightSpan (left_clockwise_mem lam i j)
      (counterclockwiseCircle_mem_orientedSpan R P _ i hn b)
  induction b using Nat.strong_induction_on with
  | _ b ih =>
  set L := (quiver R).whisker k [] [pos j] with hL
  rcases le_or_gt (b : ℤ) (-R.coroot i (lam + R.seqWeight [pos j]) - 1) with hb | hb
  · exact orientedSpan_left_mem_rightSpan (left_clockwise_mem lam i j)
      (counterclockwiseCircle_mem_orientedSpan_of_le hb)
  rcases eq_or_ne i j with rfl | hij
  · rw [D.a_self] at hμ
    have h := counterclockwise_slide_self R P lam i (b + 2)
    have hw : R.coroot i (lam + R.root i) = R.coroot i lam + 2 := by simp [R.coroot_root, D.a_self]
    have h0 : (R.coroot i (lam + R.root i)).toNat = 0 := by omega
    have h1 : (R.coroot i (lam + R.root i) + 1).toNat = 0 := by omega
    simp only [h0, Finset.range_zero, Finset.sum_empty, add_zero] at h
    have hcurl := congr_of_localRelation (LocalRelation.curlLeft (R := R) (P := P) lam i)
    simp only [h1, Finset.range_zero, Finset.sum_empty] at hcurl
    refine top_term_mem (M := rightSpan R P lam (pos i)) (fun _ ha _ hb => mul_mem_rightSpan ha hb)
      (e := dotAt k R [] (pos i) []) pow_mem_rightSpan
      (f := fun q => L (counterclockwiseCircle k R i q)) (fun q hq => ih q hq)
      (mem_rightSpan_of_congr
        (whisker_mem_rightSpan (counterclockwiseCircle_mem_circleSpan i (b + 2)))
        (h.trans (Congr.sum_congr fun p _ => ?_)).symm)
    simpa using (((Congr.mul_left (S := presentation R P)
      (pow_dotAt_mem_diagrams [] (pos i) [] _) hcurl).mul_right
        (pow_dotAt_mem_diagrams [] (pos i) [] p)).add (Congr.refl _))
  have ha := D.a_nonpos hij
  set hh := (-D.a i j).toNat with hhh
  rcases le_or_gt hh b with hbh | hbh
  · have hmem := mem_rightSpan_of_congr
      (whisker_mem_rightSpan (counterclockwiseCircle_mem_circleSpan i (b - hh)))
      (counterclockwise_slide R P lam hij (b - hh)).symm
    have htop := top_coeff_mem (P.isUnit_coeff hij) (fun e he hne => ?_) hmem
    · simpa [← hhh, show hh + (b - hh) = b by omega] using htop
    · exact mul_mem_rightSpan (ih _ (by have := (P.exponent_fst_le hij he).2 hne; omega))
        (pow_mem_rightSpan _)
  -- few dots: the closed braid relation
  obtain ⟨n, hn'⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ R.coroot i lam by omega)
  have hn1 : 1 ≤ R.coroot i lam := by omega
  set m := b - (hh - n) with hm
  have hfig : L (figureEight k R i m) ∈ rightSpan R P lam (pos j) := by
    have h := figureEight_congr_left R P (lam + R.seqWeight [pos j]) i m
    rw [show (R.coroot i (lam + R.seqWeight [pos j]) + 1).toNat = 0 by omega,
      Finset.sum_range_zero, zero_add] at h
    refine mem_rightSpan_of_congr ?_ (by simpa using h.whisker [] [pos j])
    refine Submodule.sum_mem _ fun e he => ?_
    have := Finset.mem_range.1 he
    exact mul_mem_rightSpan (left_clockwise_mem lam i j e) (ih _ (by omega))
  have hmem := mem_rightSpan_of_congr (neg_mem hfig) (braid_closure R P lam hij hn1 m).symm
  have hdiag : ∀ q p : ℕ, L (counterclockwiseCircle k R i q) * dotAt k R [] (pos j) [] ^ p ∈
      (quiver R).diagrams k [pos j] [pos j] := fun q p => mul_mem_diagrams
    (by
      simpa using whisker_mem_diagrams [] [pos j]
        (counterclockwiseCircle_mem_diagrams (k := k) (R := R) i q))
    (pow_dotAt_mem_diagrams [] (pos j) [] p)
  have hterm : ∀ e0 e1 r : ℕ, r < e0 → e0 ≤ hh → (e0 < hh ∨ r ≠ hh - n) →
      L (counterclockwiseCircle k R i (r + m)) * dotAt k R [] (pos j) [] ^ e1 *
        (quiver R).whisker k [pos j] [] (clockwiseCircle k R i (e0 - 1 - r)) ∈
      rightSpan R P lam (pos j) := by
    intro e0 e1 r hr he hne
    by_cases hz : ((e0 - 1 - r : ℕ) : ℤ) < R.coroot i lam - 1
    · refine relations_le_rightSpan (mul_mem_relations_left (hdiag _ _) ?_)
      simpa [TwoPresentation.Congr] using (congr_of_localRelation
        (LocalRelation.clockwiseNegative (R := R) (P := P) (lam + R.seqWeight []) i _
          (by simpa using hz))).whisker [pos j] []
    · exact mul₃_mem_rightSpan (ih _ (by omega)) (pow_mem_rightSpan _)
        (whisker_mem_rightSpan (clockwiseCircle_mem_circleSpan i _))
  have htop := top_coeff_mem (g := fun e => ∑ r ∈ Finset.range (e 0),
      L (counterclockwiseCircle k R i (r + m)) * dotAt k R [] (pos j) [] ^ e 1 *
        (quiver R).whisker k [pos j] [] (clockwiseCircle k R i (e 0 - 1 - r)))
    (P.isUnit_coeff hij) (fun e he hne => Submodule.sum_mem _ fun r hr =>
      hterm (e 0) (e 1) r (Finset.mem_range.1 hr) (P.exponent_fst_le hij he).1
        (Or.inl ((P.exponent_fst_le hij he).2 hne))) hmem
  simp only [← hhh, Finsupp.single_eq_same] at htop
  rw [← Finset.add_sum_erase _ _ (Finset.mem_range.2 (show hh - n < hh by omega))] at htop
  have htop' := (add_mem_cancel_right (Submodule.sum_mem _ fun r hr => hterm hh _ r
    (Finset.mem_range.1 (Finset.mem_of_mem_erase hr)) le_rfl
      (Or.inr (Finset.ne_of_mem_erase hr)))).1 htop
  rw [show hh - n + m = b by omega, show hh - 1 - (hh - n) = n - 1 by omega] at htop'
  have hc : (presentation R P).Congr lam [pos j] [pos j]
      ((quiver R).whisker k [pos j] [] (clockwiseCircle k R i (n - 1))) 1 := by
    have hw : lam + R.seqWeight ([] : SignedSequence I) = lam := by simp
    have h := congr_of_localRelation (LocalRelation.clockwiseDegreeZero (R := R) (P := P) lam i hn1)
    rw [show (R.coroot i lam - 1).toNat = n - 1 by omega] at h
    rw [← hw] at h
    have h' := h.whisker [pos j] []
    simp only [map_one, hw] at h'
    simpa using h'
  simpa using
    mem_rightSpan_of_congr htop' (Congr.mul_left (S := presentation R P) (hdiag _ _) hc.symm)

/-- A clockwise circle right of an upward strand. -/
private lemma right_clockwise_mem (lam : X) (i j : I) (r : ℕ) :
    (quiver R).whisker k [pos j] [] (clockwiseCircle k R i r) ∈ leftSpan R P lam (pos j) := by
  have hμ := coroot_pos (R := R) lam i j
  rcases le_or_gt (R.coroot i lam) 0 with hn | hn
  · exact orientedSpan_right_mem_leftSpan (right_counterclockwise_mem lam i j)
      (clockwiseCircle_mem_orientedSpan R P lam i hn r)
  induction r using Nat.strong_induction_on with
  | _ r ih =>
  set Rw := (quiver R).whisker k [pos j] [] with hRw
  rcases le_or_gt (r : ℤ) (R.coroot i lam - 1) with hr | hr
  · exact orientedSpan_right_mem_leftSpan (right_counterclockwise_mem lam i j)
      (clockwiseCircle_mem_orientedSpan_of_le hr)
  rcases eq_or_ne i j with rfl | hij
  · have h := clockwise_slide_self R P lam i (r + 2)
    have h0 : (-R.coroot i lam).toNat = 0 := by omega
    have h1 : (1 - R.coroot i lam).toNat = 0 := by omega
    simp only [h0, Finset.range_zero, Finset.sum_empty, add_zero] at h
    have hcurl := congr_of_localRelation (LocalRelation.curlRight (R := R) (P := P) lam i)
    simp only [h1, Finset.range_zero, Finset.sum_empty, neg_zero] at hcurl
    rw [← Finset.sum_neg_distrib] at h
    refine top_term_mem (M := leftSpan R P lam (pos i)) (fun _ ha _ hb => mul_mem_leftSpan ha hb)
      (e := dotAt k R [] (pos i) []) pow_mem_leftSpan
      (f := fun q => Rw (clockwiseCircle k R i q)) (fun q hq => ih q hq)
      (mem_leftSpan_of_congr
        (whisker_mem_leftSpan (clockwiseCircle_mem_circleSpan i (r + 2)))
        (h.trans (Congr.sum_congr fun p _ => ?_)).symm)
    simpa using (Congr.refl (S := presentation R P) (lam := lam) (x := [pos i]) (y := [pos i])
      (0 : (quiver R).DiagramAlgebra k)).sub (((Congr.mul_left (S := presentation R P)
        (pow_dotAt_mem_diagrams [] (pos i) [] _) hcurl).mul_right
          (pow_dotAt_mem_diagrams [] (pos i) [] p)).sub (Congr.refl _))
  have ha := D.a_nonpos hij
  set hh := (-D.a i j).toNat with hhh
  rcases le_or_gt hh r with hrh | hrh
  · have hmem := mem_leftSpan_of_congr
      (whisker_mem_leftSpan (clockwiseCircle_mem_circleSpan i (r - hh)))
      (clockwise_slide R P lam hij (r - hh)).symm
    have htop := top_coeff_mem (P.coeff_top_swap_eq_t hij ▸ Units.isUnit _)
        (fun e he hne => ?_) hmem
    · simpa [← hhh, show hh + (r - hh) = r by omega] using htop
    · exact mul_mem_leftSpan (pow_mem_leftSpan _)
        (ih _ (by have := (P.exponent_snd_le hij he).2 hne; omega))
  -- few dots: the closed braid relation
  obtain ⟨n, hn'⟩ := Int.eq_ofNat_of_zero_le hn.le
  set m := r - n with hm
  have hfig : (quiver R).whisker k [] [pos j] (figureEight k R i m) ∈ leftSpan R P lam (pos j) := by
    refine whisker_mem_leftSpan (mem_circleSpan_of_congr ?_
      (figureEight_congr_left R P (lam + R.seqWeight [pos j]) i m))
    exact add_mem (Submodule.sum_mem _ fun e _ => mul_mem_circleSpan
      (counterclockwiseBubble_mem_circleSpan i _ _) (clockwiseCircle_mem_circleSpan i _))
      (Submodule.sum_mem _ fun e _ => mul_mem_circleSpan (clockwiseCircle_mem_circleSpan i _)
        (counterclockwiseCircle_mem_circleSpan i _))
  have hmem := mem_leftSpan_of_congr (neg_mem hfig) (braid_closure R P lam hij (by omega) m).symm
  have hdiag : ∀ q p : ℕ, dotAt k R [] (pos j) [] ^ p * Rw (clockwiseCircle k R i q) ∈
      (quiver R).diagrams k [pos j] [pos j] := fun q p => mul_mem_diagrams
    (pow_dotAt_mem_diagrams [] (pos j) [] p) (by
      simpa using whisker_mem_diagrams [pos j] []
        (clockwiseCircle_mem_diagrams (k := k) (R := R) i q))
  have hterm : ∀ e0 e1 q : ℕ, q < e0 → e0 ≤ hh → (e0 < hh ∨ q ≠ hh - 1 - r) →
      (quiver R).whisker k [] [pos j] (counterclockwiseCircle k R i (q + m)) *
        dotAt k R [] (pos j) [] ^ e1 * Rw (clockwiseCircle k R i (e0 - 1 - q)) ∈
      leftSpan R P lam (pos j) := by
    intro e0 e1 q hq he hne
    by_cases hz : ((q + m : ℕ) : ℤ) < -R.coroot i (lam + R.seqWeight [pos j]) - 1
    · rw [mul_assoc]
      refine relations_le_leftSpan (relations_mul_mem ?_ (hdiag _ _))
      simpa [TwoPresentation.Congr] using (congr_of_localRelation
        (LocalRelation.counterclockwiseNegative (R := R) (P := P) (lam + R.seqWeight [pos j]) i _
          hz)).whisker [] [pos j]
    · exact mul₃_mem_leftSpan
        (whisker_mem_leftSpan (counterclockwiseCircle_mem_circleSpan i _)) (pow_mem_leftSpan _)
        (ih _ (by omega))
  have htop := top_coeff_mem (g := fun e => ∑ q ∈ Finset.range (e 0),
      (quiver R).whisker k [] [pos j] (counterclockwiseCircle k R i (q + m)) *
        dotAt k R [] (pos j) [] ^ e 1 * Rw (clockwiseCircle k R i (e 0 - 1 - q)))
    (P.isUnit_coeff hij) (fun e he hne => Submodule.sum_mem _ fun q hq =>
      hterm (e 0) (e 1) q (Finset.mem_range.1 hq) (P.exponent_fst_le hij he).1
        (Or.inl ((P.exponent_fst_le hij he).2 hne))) hmem
  simp only [← hhh, Finsupp.single_eq_same] at htop
  rw [← Finset.add_sum_erase _ _ (Finset.mem_range.2 (show hh - 1 - r < hh by omega))] at htop
  have htop' := (add_mem_cancel_right (Submodule.sum_mem _ fun q hq => hterm hh _ q
    (Finset.mem_range.1 (Finset.mem_of_mem_erase hq)) le_rfl
      (Or.inr (Finset.ne_of_mem_erase hq)))).1 htop
  rw [show hh - 1 - r + m = hh - n - 1 by omega,
    show hh - 1 - (hh - 1 - r) = r by omega, mul_assoc] at htop'
  have hc : (presentation R P).Congr lam [pos j] [pos j]
      ((quiver R).whisker k [] [pos j] (counterclockwiseCircle k R i (hh - n - 1))) 1 := by
    have h := congr_of_localRelation (LocalRelation.counterclockwiseDegreeZero (R := R) (P := P)
      (lam + R.seqWeight [pos j]) i (by omega))
    rw [show (-R.coroot i (lam + R.seqWeight [pos j]) - 1).toNat = hh - n - 1 by omega] at h
    simpa using h.whisker [] [pos j]
  simpa using mem_leftSpan_of_congr htop' ((hc.mul_right (hdiag _ _)).symm)

/-! ### Downward strands -/

variable (k R) in
/-- The mate of an endomorphism of `E_j`, an endomorphism of `F_j`. -/
private def mate (j : I) : (quiver R).DiagramAlgebra k →ₗ[k] (quiver R).DiagramAlgebra k :=
  LinearMap.mulLeft k ((quiver R).slice k [] (cup (neg j)) [neg j]) ∘ₗ
    LinearMap.mulRight k ((quiver R).slice k [neg j] (cap (pos j)) []) ∘ₗ
      ((quiver R).whisker k [neg j] [neg j]).toLinearMap

private lemma mate_apply (j : I) (a : (quiver R).DiagramAlgebra k) :
    mate k R j a = (quiver R).slice k [] (cup (neg j)) [neg j] *
      ((quiver R).whisker k [neg j] [neg j] a *
        (quiver R).slice k [neg j] (cap (pos j)) []) :=
  rfl

omit [P.IsCyclic] in
private lemma cup_mul_cap_congr (lam : X) (j : I) :
    (presentation R P).Congr lam [neg j] [neg j]
      ((quiver R).slice k [] (cup (neg j)) [neg j] *
        (quiver R).slice k [neg j] (cap (pos j)) []) 1 := by
  simpa using congr_of_localRelation (LocalRelation.zigzagLeft (R := R) (P := P) lam (neg j))

omit [P.IsCyclic] in
private lemma mate_right (lam : X) (j : I) {b : (quiver R).DiagramAlgebra k}
    (hb : b ∈ (quiver R).diagrams k [] []) :
    (presentation R P).Congr lam [neg j] [neg j]
      (mate k R j ((quiver R).whisker k [pos j] [] b)) ((quiver R).whisker k [] [neg j] b) := by
  set U := (quiver R).slice k [] (cup (neg j)) [neg j] with hU
  set K := (quiver R).slice k [neg j] (cap (pos j)) [] with hK
  have h₁ : (presentation R P).Congr lam [neg j] [neg j, pos j, neg j]
      (U * (quiver R).whisker k [neg j, pos j] [neg j] b)
      ((quiver R).whisker k [] [neg j] b * U) := by
    simpa [hU, Generator.source, Generator.target] using
      slide_slice_left (R := R) (P := P) (lam := lam) [] [] [neg j] (cup (neg j)) hb
  refine (Congr.of_eq (show _ = U * (quiver R).whisker k [neg j, pos j] [neg j] b * K by
    simp [mate_apply, hU, hK, whisker_whisker, mul_assoc])).trans
    ((h₁.mul_right (generator_mem_diagrams [neg j] (cap (pos j)) [])).trans
      ((Congr.of_eq (mul_assoc _ _ _)).trans ((Congr.mul_left (S := presentation R P) ?_
        (cup_mul_cap_congr lam j)).trans (Congr.of_eq (mul_one _)))))
  simpa using whisker_mem_diagrams [] [neg j] hb

omit [P.IsCyclic] in
private lemma mate_left (lam : X) (j : I) (p : ℕ) {b : (quiver R).DiagramAlgebra k}
    (hb : b ∈ (quiver R).diagrams k [] []) :
    (presentation R P).Congr lam [neg j] [neg j]
      (mate k R j (dotAt k R [] (pos j) [] ^ p * (quiver R).whisker k [] [pos j] b))
      (dotAt k R [] (neg j) [] ^ p * (quiver R).whisker k [neg j] [] b) := by
  set U := (quiver R).slice k [] (cup (neg j)) [neg j] with hU
  set K := (quiver R).slice k [neg j] (cap (pos j)) [] with hK
  set dF := dotAt k R [] (neg j) [pos j, neg j] with hdF
  set dE := dotAt k R [neg j] (pos j) [neg j] with hdE
  have mU : U ∈ (quiver R).diagrams k [neg j] [neg j, pos j, neg j] :=
    generator_mem_diagrams [] (cup (neg j)) [neg j]
  have mK : K ∈ (quiver R).diagrams k [neg j, pos j, neg j] [neg j] :=
    generator_mem_diagrams [neg j] (cap (pos j)) []
  have mdE : dE ^ p ∈ (quiver R).diagrams k [neg j, pos j, neg j] [neg j, pos j, neg j] :=
    pow_dotAt_mem_diagrams [neg j] (pos j) [neg j] p
  have mdF : dF ^ p ∈ (quiver R).diagrams k [neg j, pos j, neg j] [neg j, pos j, neg j] :=
    pow_dotAt_mem_diagrams [] (neg j) [pos j, neg j] p
  have mb : (quiver R).whisker k [neg j] [] b ∈ (quiver R).diagrams k [neg j] [neg j] := by
    simpa using whisker_mem_diagrams [neg j] [] hb
  have h₁ : (presentation R P).Congr lam [neg j, pos j, neg j] [neg j]
      ((quiver R).whisker k [neg j] [pos j, neg j] b * K)
      (K * (quiver R).whisker k [neg j] [] b) := by
    simpa [hK, Generator.source, Generator.target] using
      slide_slice_right (R := R) (P := P) (lam := lam) [neg j] [] [] (cap (pos j)) hb
  have h₂ : (presentation R P).Congr lam [neg j] [neg j, pos j, neg j] (U * dE ^ p) (U * dF ^ p) :=
      by
    simpa [hU, hdE, hdF, map_pow, whisker_slice, dotAt] using
      (cup_mul_dotAt_pow R P (lam + R.seqWeight [neg j]) (neg j) p).whisker [] [neg j]
  have h₃ : (presentation R P).Congr lam [neg j, pos j, neg j] [neg j] (dF ^ p * K)
      (K * dotAt k R [] (neg j) [] ^ p) := by
    simpa [hK, hdF, map_pow, whisker_slice, dotAt, Generator.source, Generator.target] using
      slide_slice_right (R := R) (P := P) (lam := lam) [] [] [] (cap (pos j))
        (pow_dotAt_mem_diagrams (k := k) (R := R) [] (neg j) [] p)
  refine (Congr.of_eq (show _ = U * dE ^ p *
    ((quiver R).whisker k [neg j] [pos j, neg j] b * K) by
    simp [mate_apply, hU, hK, hdE, map_pow, whisker_slice, whisker_whisker, dotAt,
      mul_assoc])).trans ?_
  refine (Congr.mul_left (S := presentation R P) (mul_mem_diagrams mU mdE) h₁).trans
    ((h₂.mul_right (mul_mem_diagrams mK mb)).trans ?_)
  refine (Congr.of_eq (show _ = U * (dF ^ p * K) * (quiver R).whisker k [neg j] [] b by
    simp [mul_assoc])).trans (((Congr.mul_left (S := presentation R P) mU h₃).mul_right mb).trans
        ?_)
  exact (Congr.of_eq (show _ = U * K * (dotAt k R [] (neg j) [] ^ p *
    (quiver R).whisker k [neg j] [] b) by simp [mul_assoc])).trans
    (((cup_mul_cap_congr lam j).mul_right (mul_mem_diagrams
      (pow_dotAt_mem_diagrams [] (neg j) [] p) mb)).trans (Congr.of_eq (one_mul _)))

omit [P.IsCyclic] in
/-- Mates send the left span of an upward strand to the right span of a downward one. -/
private lemma mate_mem {x : (quiver R).DiagramAlgebra k}
    (hx : x ∈ leftSpan R P (lam + R.seqWeight [neg j]) (pos j)) :
    mate k R j x ∈ rightSpan R P lam (neg j) := by
  refine (sup_le (Submodule.span_le.2 ?_) ?_ : leftSpan R P (lam + R.seqWeight [neg j]) (pos j) ≤
    (rightSpan R P lam (neg j)).comap (mate k R j)) hx
  · rintro _ ⟨p, b, hb, rfl⟩
    exact mem_rightSpan_of_congr (mul_mem_rightSpan (pow_mem_rightSpan p)
      (whisker_mem_rightSpan (circles_le_circleSpan hb)))
      (mate_left lam j p (circles_le_diagrams hb))
  · intro r hr
    refine relations_le_rightSpan ?_
    rw [mate_apply]
    refine mul_mem_relations_left (y := [neg j, pos j, neg j])
      (generator_mem_diagrams [] (cup (neg j)) [neg j]) (relations_mul_mem
        (y := [neg j, pos j, neg j]) ?_ (generator_mem_diagrams [neg j] (cap (pos j)) []))
    simpa using whisker_mem_relations (S := presentation R P) [neg j] [neg j] rfl hr

variable (R P) in
/-- A circle left of a strand is a combination of dots times products of circles right of it. -/
theorem circle_slide_mem (lam : X) (s u : SignedIndex I) (m : ℕ) :
    (quiver R).whisker k [] [s] (circle k R u m) ∈
      Submodule.span k {e | ∃ (i : ℕ), ∃ b ∈ circles k R,
          e = dotAt k R [] s [] ^ i * (quiver R).whisker k [s] [] b} ⊔
        (presentation R P).relations lam [s] [s] := by
  show _ ∈ rightSpan R P lam s
  cases s with
  | pos j =>
    cases u with
    | pos i => exact left_clockwise_mem lam i j m
    | neg i =>
      refine mem_rightSpan_of_congr (left_counterclockwise_mem lam i j m) ?_
      simpa using (circle_neg_congr R P (lam + R.seqWeight [pos j]) i m).whisker [] [pos j]
  | neg j =>
    have hr : (quiver R).whisker k [pos j] [] (circle k R u m) ∈
        leftSpan R P (lam + R.seqWeight [neg j]) (pos j) := by
      cases u with
      | pos i => exact right_clockwise_mem _ i j m
      | neg i =>
        refine mem_leftSpan_of_congr (right_counterclockwise_mem _ i j m) ?_
        simpa using (circle_neg_congr R P (lam + R.seqWeight [neg j] + R.seqWeight []) i
          m).whisker [pos j] []
    exact mem_rightSpan_of_congr (mate_mem hr)
      (mate_right lam j (circle_mem_diagrams u m)).symm

end CategorifiedQuantumGroup

end Canon
