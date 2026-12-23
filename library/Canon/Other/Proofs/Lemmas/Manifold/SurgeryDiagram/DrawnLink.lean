import Canon.Other.Proofs.Lemmas.Braid.StrandSystem.Closure
import Canon.Other.Proofs.Lemmas.Braid.StrandSystem.Projection
import Canon.Other.Proofs.Lemmas.Braid.StrandSystem.Words
import Canon.Other.Proofs.Lemmas.Knot.Isotopy.FramedExtension
import Canon.Other.Proofs.Lemmas.Knot.Framing.Shadow
import Canon.Other.Proofs.Lemmas.Manifold.SurgeryDiagram.DrawnBraid

/-!
# The link of the drawn braid

The link swept out by a strand system always has an immersed shadow, and a family of strand
systems deforms the blackboard framings into one another. The drawn braid is joined to the track
of its word by straight segments: two strands meet only in the middle of a letter, where both
tracks lift the same one. So the drawn braid closes up to the framed link of the closed word.

## Main results

* `Canon.StrandSystem.exists_isIsotopicVia_blackboard_of_family`;
* `Canon.SurgeryDiagram.exists_isIsotopicVia_blackboard_drawn`.
-/

noncomputable section

open Set Function
open Real (smoothTransition)
open scoped ContDiff

namespace Canon

namespace StrandSystem

variable {n : ℕ}

/-- The link of a strand system has an immersed shadow. -/
theorem deriv_shadow_toLink_ne_zero (P : StrandSystem n) (i : Fin P.toLink.numComponents)
    (t : ℝ) : deriv (P.toLink.shadow i) t ≠ 0 := fun h => by
  have := P.isBraided_toLink i t
  rw [h] at this
  simp [Link.planeCross] at this

/-- A family of strand systems with one permutation joins the blackboard framed links, the
component through each point going to the component through that point. -/
theorem exists_isIsotopicVia_blackboard_of_family {P Q : StrandSystem n}
    {H : ℝ → Fin n → ℝ → ℝ × ℝ} (hH : ∀ p, ContDiff ℝ ∞ fun x : ℝ × ℝ => H x.1 p x.2)
    (hnext : ∀ u ∈ Icc (0 : ℝ) 1, ∀ p t, H u p (t + 1) = H u (P.perm p) t)
    (hinj : ∀ u ∈ Icc (0 : ℝ) 1, ∀ t, Injective fun p => H u p t)
    (h₀ : ∀ p t, H 0 p t = P.point p t) (h₁ : ∀ p t, H 1 p t = Q.point p t)
    (hperm : Q.perm = P.perm) :
    ∃ e, (P.toLink.blackboard P.deriv_shadow_toLink_ne_zero).IsIsotopicVia
        (Q.toLink.blackboard Q.deriv_shadow_toLink_ne_zero) e ∧
      ∀ p, e (P.componentOf p) = Q.componentOf p := by
  obtain ⟨σ, point, hs, hn, hi⟩ := Q
  obtain rfl : σ = P.perm := hperm
  have hmem : ∀ u, smoothTransition u ∈ Icc (0 : ℝ) 1 := fun u =>
    ⟨smoothTransition.nonneg u, smoothTransition.le_one u⟩
  let R : ℝ → StrandSystem n := fun u =>
    ⟨P.perm, H (smoothTransition u),
      fun p => (hH p).comp (by fun_prop : ContDiff ℝ ∞ fun t : ℝ => (smoothTransition u, t)),
      hnext _ (hmem u), hinj _ (hmem u)⟩
  let c : Fin P.toLink.numComponents → P.Component := P.componentEquiv.symm
  let K : Fin P.toLink.numComponents → ℝ → ℝ → EuclideanSpace ℝ (Fin 3) := fun i u t =>
    sweep (P.turnCount (c i) * t) (H (smoothTransition u) (c i).out (P.turnCount (c i) * t))
  have hK : ∀ i, ContDiff ℝ ∞ (uncurry (K i)) := fun i =>
    contDiff_sweep (by fun_prop : ContDiff ℝ ∞ fun x : ℝ × ℝ => (P.turnCount (c i) : ℝ) * x.2)
      ((hH (c i).out).comp (by fun_prop : ContDiff ℝ ∞ fun x : ℝ × ℝ =>
        (smoothTransition x.1, (P.turnCount (c i) : ℝ) * x.2)))
  have hR : ∀ u, (∀ i, Periodic (K i u) 1) ∧ (∀ i t, deriv (K i u) t ≠ 0) ∧
      (∀ i j s t, K i u s = K j u t → i = j ∧ ∃ k : ℤ, t = s + k) ∧
      ∀ i, IsFraming (K i u) (blackboardField (K i u)) := fun u =>
    ⟨(R u).toLink.periodic, (R u).toLink.deriv_ne_zero, (R u).toLink.eq_imp,
      ((R u).toLink.blackboard (R u).deriv_shadow_toLink_ne_zero).isFraming⟩
  have hW : ∀ i, ContDiff ℝ ∞ (uncurry fun u => blackboardField (K i u)) := fun i => by
    have hd : ContDiff ℝ ∞ fun x : ℝ × ℝ => deriv (K i x.1) x.2 := by
      rw [show (fun x : ℝ × ℝ => deriv (K i x.1) x.2) =
        fun x => fderiv ℝ (uncurry (K i)) x (0, 1) from funext fun x =>
          ((((hK i).differentiable (by simp) x).hasFDerivAt.comp_hasDerivAt x.2
            (f := fun t : ℝ => (x.1, t))
            ((hasDerivAt_const x.2 x.1).prodMk (hasDerivAt_id x.2))).deriv :)]
      exact ((hK i).fderiv_right (by norm_num)).clm_apply contDiff_const
    have hproj : ∀ j : Fin 3, ContDiff ℝ ∞ fun x : ℝ × ℝ => deriv (K i x.1) x.2 j :=
      contDiff_euclidean.1 hd
    refine contDiff_euclidean.2 fun j => ?_
    fin_cases j <;> simp [blackboardField, uncurry]
    exacts [(hproj 1).neg, hproj 0, contDiff_const]
  have hK0 : ∀ i, K i 0 = P.toLink.curve i := fun i => funext fun t => by
    simp only [K, smoothTransition.zero, h₀]
    rfl
  let Q : StrandSystem n := ⟨P.perm, point, hs, hn, hi⟩
  let e : Fin P.toLink.numComponents ≃ Fin Q.toLink.numComponents := Equiv.refl _
  have hK1 : ∀ i, K i 1 = Q.toLink.curve (e i) := fun i => funext fun t => by
    simp only [K, smoothTransition.one, h₁]
    rfl
  refine ⟨e, ?_, fun _ => rfl⟩
  exact SpatialFramedLink.isIsotopicVia_of_family
    (F := P.toLink.blackboard P.deriv_shadow_toLink_ne_zero)
    (G := Q.toLink.blackboard Q.deriv_shadow_toLink_ne_zero) e
    (H := K) (W := fun i u => blackboardField (K i u)) hK hW (fun i u => (hR u).1 i)
    (fun i u => (hR u).2.1 i) (fun u => (hR u).2.2.1) (fun i u => (hR u).2.2.2 i) hK0
    (fun i => congrArg blackboardField (hK0 i)) hK1 fun i => congrArg blackboardField (hK1 i)

namespace Track

/-- Tracks joined by a family close up to isotopic blackboard framed links. -/
theorem exists_isIsotopicVia_blackboard_close_of_family {T S : Track n} {L L' : ℝ}
    (hTL : T.len ≤ L) (hL : 0 < L) (hSL : S.len ≤ L') (hL' : 0 < L') (hperm : S.perm = T.perm)
    (H : ℝ → Fin n → ℝ → ℝ × ℝ) (hH : ∀ p, ContDiff ℝ ∞ fun x : ℝ × ℝ => H x.1 p x.2)
    (hb : ∀ u ∈ Icc (0 : ℝ) 1, ∀ p t, t ≤ 0 → H u p t = base p)
    (ha : ∀ u ∈ Icc (0 : ℝ) 1, ∀ p t, 1 ≤ t → H u p t = base (T.perm p))
    (hinj : ∀ u ∈ Icc (0 : ℝ) 1, ∀ t, Injective fun p => H u p t)
    (h₀ : ∀ p t, H 0 p t = T.point p (t * L)) (h₁ : ∀ p t, H 1 p t = S.point p (t * L')) :
    ∃ e, ((T.close L hTL hL).toLink.blackboard
        (T.close L hTL hL).deriv_shadow_toLink_ne_zero).IsIsotopicVia
        ((S.close L' hSL hL').toLink.blackboard
          (S.close L' hSL hL').deriv_shadow_toLink_ne_zero) e ∧
      ∀ p, e ((T.close L hTL hL).componentOf p) = (S.close L' hSL hL').componentOf p := by
  have hmem : ∀ u, smoothTransition u ∈ Icc (0 : ℝ) 1 := fun u =>
    ⟨smoothTransition.nonneg u, smoothTransition.le_one u⟩
  exact StrandSystem.exists_isIsotopicVia_blackboard_of_family
    (H := fun u => repeatPoint T.perm (H (smoothTransition u)))
    (fun p => contDiff_repeatPoint T.perm (f := fun u => H (smoothTransition u))
      (fun p => (hH p).comp ((smoothTransition.contDiff.comp contDiff_fst).prodMk contDiff_snd))
      (fun u => hb _ (hmem u)) (fun u => ha _ (hmem u)) p)
    (fun _ _ => repeatPoint_add_one _ _)
    (fun u _ t => (hinj _ (hmem u) _).comp (T.perm ^ _).injective)
    (fun p t => by simp [close, repeatPoint, h₀])
    (fun p t => by simp [close, repeatPoint, h₁, hperm]) hperm

end Track

end StrandSystem

namespace SurgeryDiagram

open BraidGroup BraidWord StrandSystem

variable {m : ℕ} {h : ℝ → ℝ} (hh : IsLift h) (w : BraidWord m)

/-- Steps between the straight one and the smooth one are at the middle value in the middle
only. -/
theorem mixedStep_eq_half {s v : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (hv : v ∈ Icc (0 : ℝ) 1)
    (e : (1 - s) * diagStep v + s * smoothTransition v = 1 / 2) : v = 1 / 2 := by
  have hw₀ : 0 ≤ stepWindow v := smoothTransition.nonneg _
  have hw₁ : stepWindow v ≤ 1 := smoothTransition.le_one _
  obtain ⟨c, hc₀, hc₁, hc⟩ : ∃ c : ℝ, 0 ≤ c ∧ c ≤ 1 ∧
      c * smoothTransition v + (1 - c) * v = 1 / 2 := by
    refine ⟨s + (1 - s) * (1 - stepWindow v), add_nonneg hs.1 (mul_nonneg (sub_nonneg.2 hs.2)
      (sub_nonneg.2 hw₁)), ?_, by rw [← e, diagStep]; ring⟩
    nlinarith [mul_nonneg (sub_nonneg.2 hs.2) hw₀]
  rcases lt_trichotomy v (1 / 2) with hu | hu | hu
  · rcases hc₀.eq_or_lt with rfl | h
    · linarith
    · nlinarith [mul_pos h (sub_pos.2 (smoothTransition_lt_half hu)),
        mul_nonneg (sub_nonneg.2 hc₁) (sub_nonneg.2 hu.le)]
  · exact hu
  · have hS : 1 / 2 < smoothTransition v := by
      rw [← smoothTransition_half]
      exact smoothTransition_strictMonoOn (by norm_num) hv hu
    rcases hc₀.eq_or_lt with rfl | h
    · linarith
    · nlinarith [mul_pos h (sub_pos.2 hS), mul_nonneg (sub_nonneg.2 hc₁) (sub_nonneg.2 hu.le)]

/-- Two places moved towards their images under a letter meet only if they are those of the
letter, half way. -/
theorem eq_letter_of_meet {i : Fin (m - 1)} {P Q : Fin m} (hne : P ≠ Q) {a : ℝ}
    (ha : a ∈ Icc (0 : ℝ) 1)
    (e : (P : ℝ) + 1 + ((Equiv.swap (left i) (right i) P : Fin m).1 - (P : ℝ)) * a =
      (Q : ℝ) + 1 + ((Equiv.swap (left i) (right i) Q : Fin m).1 - (Q : ℝ)) * a) :
    a = 1 / 2 ∧ (P = left i ∧ Q = right i ∨ P = right i ∧ Q = left i) := by
  have hlr : ((right i : Fin m) : ℝ) = (left i : Fin m) + 1 := by simp [left, right]
  have hout : ∀ R : Fin m, R ≠ left i → R ≠ right i → ∀ x : ℝ, 0 ≤ x → x ≤ 1 →
      (R : ℝ) ≠ (left i : Fin m) + x := fun R h₁ h₂ x hx₀ hx₁ hx => by
    have h₃ : ((left i : Fin m) : ℕ) ≤ R := by
      exact_mod_cast (show ((left i : Fin m) : ℝ) ≤ R by linarith)
    have h₄ : (R : ℕ) ≤ (left i : Fin m) + 1 := by
      exact_mod_cast (show (R : ℝ) ≤ (left i : Fin m) + 1 by linarith)
    have h₅ := Fin.val_ne_of_ne h₁
    have h₆ := Fin.val_ne_of_ne h₂
    simp only [left, right] at h₃ h₄ h₅ h₆
    omega
  have hcase : ∀ R : Fin m, (R = left i ∧
      ((Equiv.swap (left i) (right i) R : Fin m) : ℝ) = (right i : Fin m)) ∨
      (R = right i ∧ ((Equiv.swap (left i) (right i) R : Fin m) : ℝ) = (left i : Fin m)) ∨
      (R ≠ left i ∧ R ≠ right i ∧ ((Equiv.swap (left i) (right i) R : Fin m) : ℝ) = R) :=
    fun R => by
      by_cases h1 : R = left i
      · exact .inl ⟨h1, by rw [h1, Equiv.swap_apply_left]⟩
      by_cases h2 : R = right i
      · exact .inr (.inl ⟨h2, by rw [h2, Equiv.swap_apply_right]⟩)
      · exact .inr (.inr ⟨h1, h2, by rw [Equiv.swap_apply_of_ne_of_ne h1 h2]⟩)
  rcases hcase P with ⟨hP, eP⟩ | ⟨hP, eP⟩ | ⟨hP, hP', eP⟩ <;>
    rcases hcase Q with ⟨hQ, eQ⟩ | ⟨hQ, eQ⟩ | ⟨hQ, hQ', eQ⟩ <;> rw [eP, eQ] at e
  · exact absurd (hP.trans hQ.symm) hne
  · rw [hP, hQ, hlr] at e
    exact ⟨by linarith, .inl ⟨hP, hQ⟩⟩
  · rw [hP, hlr] at e
    exact absurd (by linarith) (hout Q hQ hQ' a ha.1 ha.2)
  · rw [hP, hQ, hlr] at e
    exact ⟨by linarith, .inr ⟨hP, hQ⟩⟩
  · exact absurd (hP.trans hQ.symm) hne
  · rw [hP, hlr] at e
    exact absurd (by linarith) (hout Q hQ hQ' (1 - a) (by linarith [ha.2]) (by linarith [ha.1]))
  · rw [hQ, hlr] at e
    exact absurd (by linarith) (hout P hP hP' a ha.1 ha.2)
  · rw [hQ, hlr] at e
    exact absurd (by linarith) (hout P hP hP' (1 - a) (by linarith [ha.2]) (by linarith [ha.1]))
  · simp only [sub_self, zero_mul, add_zero, add_left_inj] at e
    exact absurd (Fin.ext (Nat.cast_injective e)) hne

/-- Between the drawn strands and those of the track the strands stay apart. -/
theorem injective_segment {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (u : ℝ) :
    Injective fun p =>
      (1 - s) • (drawnTrack hh w).point p u + s • (BraidWord.track w).point p u := by
  intro p q e
  rcases le_or_gt u 0 with hu | hu
  · simp only [(drawnTrack hh w).before _ u hu, (BraidWord.track w).before _ u hu, ← add_smul,
      sub_add_cancel, one_smul] at e
    exact base_injective e
  rcases le_or_gt (w.length : ℝ) u with hl | hl
  · have hp : (drawnTrack hh w).perm = (BraidWord.track w).perm := Layer.bottom_ofWord w
    simp only [(drawnTrack hh w).after _ u hl, (BraidWord.track w).after _ u hl, hp, ← add_smul,
      sub_add_cancel, one_smul] at e
    exact (BraidWord.track w).perm.injective (base_injective e)
  have hk : ⌊u⌋₊ < w.length := (Nat.floor_lt hu.le).2 hl
  set k : Fin w.length := ⟨⌊u⌋₊, hk⟩
  set v := u - (k : ℕ) with hv
  have hv₀ : 0 ≤ v := sub_nonneg.2 (Nat.floor_le hu.le)
  have hv₁ : v ≤ 1 := by
    have : u < (k : ℕ) + 1 := Nat.lt_floor_add_one u
    linarith
  set l := w.get k
  set a := (1 - s) * diagStep v + s * smoothTransition v with ha
  set b : ℝ := s * (layerBump v / 2) with hb
  set b' : ℝ := (1 - s) * h v with hb'
  let Y : Fin m → ℝ := fun P =>
    (if P = frontPos l then b' else 0) - (if P = left l.1 then (if l.2 then 1 else -1)
      else if P = right l.1 then (if l.2 then -1 else 1) else 0) * b
  have hpt : ∀ p, (1 - s) • (drawnTrack hh w).point p u + s • (BraidWord.track w).point p u =
      ((placeBefore w k p : ℝ) + 1 + ((Equiv.swap (left l.1) (right l.1) (placeBefore w k p) :
        Fin m).1 - (placeBefore w k p : ℝ)) * a, Y (placeBefore w k p)) := fun p => by
    have e₁ := drawnX_layer w k p (u := u) ⟨sub_nonneg.1 hv₀, by linarith⟩
    have e₂ := drawnZ_layer hh w k p (u := u) ⟨sub_nonneg.1 hv₀, by linarith⟩
    obtain ⟨e₃, e₄⟩ := strand_in_layer w k p hv₀ hv₁
    rw [show ((k : ℕ) : ℝ) + v = u by rw [hv]; ring] at e₃ e₄
    refine Prod.ext ?_ ?_
    · show (1 - s) * drawnX w p u + s * strandX w p u = _
      rw [e₁, e₃, strandX_singleton, ha]
      simp only [posAbove, placeBefore]
      ring
    · show (1 - s) * drawnZ h w p u + s * -strandY w p u = _
      rw [e₂, e₄]
      simp only [strandY, posAbove, placeBefore, Y, hb, hb', zero_add]
      have key : ∀ P : Fin m, ((1 - s) * if P = frontPos l then h v else 0) +
          s * -((if P = left l.1 then (if l.2 then 1 else -1)
            else if P = right l.1 then (if l.2 then -1 else 1) else 0) * (layerBump v / 2)) =
          (if P = frontPos l then (1 - s) * h v else 0) -
            (if P = left l.1 then (if l.2 then 1 else -1)
              else if P = right l.1 then (if l.2 then -1 else 1) else 0) *
              (s * (layerBump v / 2)) := fun P => by split_ifs <;> ring
      exact key _
  simp only [hpt, Prod.mk.injEq] at e
  obtain ⟨ex, ey⟩ := e
  refine (placeBefore w k).injective ?_
  set P := placeBefore w k p
  set Q := placeBefore w k q
  by_contra hne
  obtain ⟨hd₀, hd₁⟩ := diagStep_mem v
  have hs₀ := smoothTransition.nonneg v
  have hs₁ := smoothTransition.le_one v
  have ha₀ : 0 ≤ a := add_nonneg (mul_nonneg (sub_nonneg.2 hs.2) hd₀) (mul_nonneg hs.1 hs₀)
  have ha₁ : a ≤ 1 := by
    nlinarith [mul_nonneg (sub_nonneg.2 hs.2) (sub_nonneg.2 hd₁),
      mul_nonneg hs.1 (sub_nonneg.2 hs₁)]
  have hY : v = 1 / 2 → Y (left l.1) ≠ Y (right l.1) := fun hv' => by
    have hB : 0 < layerBump v := layerBump_pos (by linarith) (by linarith)
    have hH : 0 < h v := hv' ▸ hh.pos_half
    have hne' : left l.1 ≠ right l.1 := left_ne_right _
    have hpos : 0 < b' + b + b := by
      rcases hs.1.eq_or_lt with hs' | hs'
      · simp only [hb, hb', ← hs']; linarith
      · have : 0 ≤ b' := mul_nonneg (sub_nonneg.2 hs.2) hH.le
        have : 0 < b := mul_pos hs' (by linarith)
        linarith
    rcases Bool.eq_false_or_eq_true l.2 with hl2 | hl2 <;>
      simp [Y, frontPos, hl2, hne', hne'.symm] <;> intro hh' <;> linarith
  obtain ⟨hmid, hPQ | hPQ⟩ := eq_letter_of_meet hne ⟨ha₀, ha₁⟩ ex
  all_goals refine hY (mixedStep_eq_half hs ⟨hv₀, hv₁⟩ (ha ▸ hmid)) ?_
  · rw [← hPQ.1, ← hPQ.2]; exact ey
  · rw [← hPQ.1, ← hPQ.2]; exact ey.symm

/-- **The drawn braid closes up to the framed link of the closed word**, both framed by the
blackboard, component by component. -/
theorem exists_isIsotopicVia_blackboard_drawn {L : ℝ} (hwL : (w.length : ℝ) ≤ L) (hL : 0 < L)
    (hw : ∀ i t, deriv (w.closedLink.shadow i) t ≠ 0) :
    ∃ e, (((drawnTrack hh w).close L hwL hL).toLink.blackboard
        ((drawnTrack hh w).close L hwL hL).deriv_shadow_toLink_ne_zero).IsIsotopicVia
        (w.closedLink.blackboard hw) e ∧
      ∀ p, e (((drawnTrack hh w).close L hwL hL).componentOf p) = w.componentAt p := by
  have hp : (drawnTrack hh w).perm = (BraidWord.track w).perm := Layer.bottom_ofWord w
  obtain ⟨e₁, h₁, hc₁⟩ := Track.exists_isIsotopicVia_blackboard_close_of_family
    (T := drawnTrack hh w) (S := BraidWord.track w) hwL hL hwL hL hp.symm
    (fun s p t => (1 - s) • (drawnTrack hh w).point p (t * L) +
      s • (BraidWord.track w).point p (t * L))
    (fun p => by
      have hu : ContDiff ℝ ∞ fun x : ℝ × ℝ => x.2 * L := by fun_prop
      exact ((contDiff_const.sub contDiff_fst).smul (((drawnTrack hh w).contDiff p).comp hu)).add
        (contDiff_fst.smul (((BraidWord.track w).contDiff p).comp hu)))
    (fun s _ p t ht => by
      rw [(drawnTrack hh w).before_scale hL p ht, (BraidWord.track w).before_scale hL p ht,
        ← add_smul, sub_add_cancel, one_smul])
    (fun s _ p t ht => by
      rw [(drawnTrack hh w).after_scale hwL hL p ht, (BraidWord.track w).after_scale hwL hL p ht,
        hp, ← add_smul, sub_add_cancel, one_smul])
    (fun s hs t => injective_segment hh w hs (t * L)) (fun p t => by simp) (fun p t => by simp)
  obtain ⟨e₂, h₂, hc₂⟩ := Track.exists_isIsotopicVia_blackboard_close_of_family
    (T := BraidWord.track w) (S := BraidWord.track w) hwL hL w.length_le_succ w.succ_length_pos rfl
    (fun s p t => (BraidWord.track w).point p (t * ((1 - s) * L + s * ((w.length : ℝ) + 1))))
    (fun p => ((BraidWord.track w).contDiff p).comp (by fun_prop))
    (fun s hs p t ht => (BraidWord.track w).before p _ (mul_nonpos_of_nonpos_of_nonneg ht
      (add_nonneg (mul_nonneg (sub_nonneg.2 hs.2) hL.le) (mul_nonneg hs.1 (by positivity)))))
    (fun s hs p t ht => (BraidWord.track w).after p _ (by
      have h0 : (w.length : ℝ) ≤ (1 - s) * L + s * ((w.length : ℝ) + 1) := by
        nlinarith [hs.1, hs.2]
      exact h0.trans (le_mul_of_one_le_left ((Nat.cast_nonneg _).trans h0) ht)))
    (fun s _ t => (BraidWord.track w).injective _) (fun p t => by simp) (fun p t => by simp)
  exact ⟨e₁.trans e₂, h₁.trans h₂, fun p => by
    show e₂ (e₁ _) = _
    rw [hc₁]
    exact hc₂ p⟩

end SurgeryDiagram

end Canon
