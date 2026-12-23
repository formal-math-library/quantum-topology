import Canon.Other.Proofs.Knot.Diagram.Drawing
import Canon.Other.Proofs.Knot.Virtual.GaussDiagram
import Canon.Other.Proofs.Lemmas.Knot.Picture.Cut.RimLink
import Canon.Other.Proofs.Lemmas.Knot.ProjectionCode

/-!
# Codes of links with rims

In a code of a link with rims every listed end on a rim is a seam: a crossing of the rim over the
link, and the edges along a rim join the seams in their order. The crossings over the holes and the
strands through a region free of rims and of other double points appear as crossings and edges.

## Main results

* `Canon.LinkDiagram.Visits.edge_eq_of_gap`: the slot at the other end of an edge;
* `Canon.Link.RimData.exists_seams`, `Canon.Link.RimData.exists_crossing`,
  `Canon.Link.RimData.edge_eq_of_runsThrough`.
-/

noncomputable section

open Set Function Real

namespace Canon

/-- Between angles that increase within one turn there is a step to the next one. -/
lemma exists_next_angle {n : ℕ} (θ : Fin n → ℝ) (hmono : StrictMono θ)
    (hspan : ∀ a b, θ b < θ a + 2 * π) (j : Fin n) :
    ∃ D : ℝ, 0 < D ∧ (∃ m : ℤ, θ j + D = θ (finRotate n j) + m * (2 * π)) ∧
      ∀ b, ∀ m : ℤ, θ b + m * (2 * π) ∉ Ioo (θ j) (θ j + D) := by
  rcases n with _ | n
  · exact j.elim0
  have hpi := two_pi_pos
  have hshift : ∀ m : ℤ, m = 0 ∨ (2 * π : ℝ) ≤ m * (2 * π) ∨ (m * (2 * π) : ℝ) ≤ -(2 * π) := by
    intro m
    rcases lt_trichotomy m 0 with h | h | h
    · refine .inr (.inr ?_)
      have : (m : ℝ) ≤ -1 := by exact_mod_cast (show m ≤ -1 by omega)
      nlinarith
    · exact .inl h
    · refine .inr (.inl ?_)
      have : (1 : ℝ) ≤ m := by exact_mod_cast (show 1 ≤ m by omega)
      nlinarith
  rcases Fin.eq_castSucc_or_eq_last j with ⟨a, rfl⟩ | rfl
  · refine ⟨θ a.succ - θ a.castSucc, sub_pos.2 (hmono (Fin.castSucc_lt_succ)), ⟨0, ?_⟩, ?_⟩
    · rw [finRotate_apply, Fin.coeSucc_eq_succ]
      simp
    · rintro b m ⟨h₁, h₂⟩
      rcases hshift m with rfl | hm | hm
      · simp only [Int.cast_zero, zero_mul, add_zero, add_sub_cancel] at h₁ h₂
        have := hmono.lt_iff_lt.1 h₁
        have := hmono.lt_iff_lt.1 h₂
        simp only [Fin.lt_def, Fin.val_castSucc, Fin.val_succ] at *
        omega
      · linarith [hspan b a.succ]
      · linarith [hspan a.castSucc b]
  · refine ⟨θ 0 + 2 * π - θ (Fin.last n), by linarith [hspan 0 (Fin.last n)], ⟨1, ?_⟩, ?_⟩
    · rw [finRotate_apply, Fin.last_add_one]
      simp
    · rintro b m ⟨h₁, h₂⟩
      rcases hshift m with rfl | hm | hm
      · simp only [Int.cast_zero, zero_mul, add_zero] at h₁
        exact (hmono.monotone (Fin.le_last b)).not_gt h₁
      · linarith [hmono.monotone (Fin.zero_le b)]
      · linarith [hspan (Fin.last n) b]

namespace LinkDiagram

namespace Visits

variable {D : LinkDiagram} {M : Link} (V : D.Visits M)

/-- The parameter of the strand at a slot. -/
def slotParam (x : Fin D.numCrossings × Fin 4) : Fin M.numComponents × ℝ :=
  V.strand (x.1, isUpper x)

/-- Two slots are the ends of one edge when the strand runs between them through no double
point. -/
theorem edge_eq_of_gap {x y : Fin D.numCrossings × Fin 4} (hx : D.isOutgoing x = true)
    (hy : D.isOutgoing y = false) {i : Fin M.numComponents} {s δ : ℝ} (hδ : 0 < δ)
    (hs : SameParam (V.slotParam x) (i, s)) (he : SameParam (V.slotParam y) (i, s + δ))
    (hgap : ∀ u ∈ Ioo s (s + δ), ¬ M.IsDoublePoint (i, u)) : D.edge x = y := by
  obtain ⟨c', b', hedge, hcomp, δ', hδ', -, ⟨k', hk'⟩, hgap'⟩ := V.next x.1 (isUpper x)
  rw [← eq_outSlot_of_isOutgoing hx] at hedge
  obtain ⟨hi, k, hk⟩ := hs
  obtain ⟨hj, m, hm⟩ := he
  simp only [slotParam] at hi hk hj hm
  set p := V.strand (x.1, isUpper x)
  have hdouble : ∀ z, M.IsDoublePoint (V.strand z) := fun z => ((V.mem_range _).1 ⟨z, rfl⟩).2
  have heq : δ' = δ := by
    rcases lt_trichotomy δ' δ with h | h | h
    · refine absurd ?_ (hgap (s + δ') ⟨by linarith, by linarith⟩)
      rw [show s + δ' = (V.strand (c', b')).2 + ((k + k' : ℤ) : ℝ) by push_cast; linarith,
        ← hi.trans rfl, ← hcomp, M.isDoublePoint_iff_of_eq_add_int]
      exact hdouble _
    · exact h
    · refine absurd ?_ (hgap' (p.2 + δ) ⟨by linarith, by linarith⟩)
      rw [show p.2 + δ = (V.strand (y.1, isUpper y)).2 + ((m - k : ℤ) : ℝ) by push_cast; linarith,
        show p.1 = (V.strand (y.1, isUpper y)).1 from hi.trans hj.symm,
        M.isDoublePoint_iff_of_eq_add_int]
      exact hdouble _
  have hsame : SameParam (V.strand (c', b')) (V.strand (y.1, isUpper y)) :=
    ⟨hcomp.trans (hi.trans hj.symm), k' + k - m, by push_cast; linarith⟩
  have hz := V.injective (M.eq_of_sameParam_of_mem ((V.mem_range _).1 ⟨_, rfl⟩).1
    ((V.mem_range _).1 ⟨_, rfl⟩).1 hsame)
  simp only [Prod.mk.injEq] at hz
  rw [hedge, hz.1, hz.2]
  exact ((D.eq_slot_of_isOutgoing y).trans (by rw [hy]; rfl)).symm

end Visits

end LinkDiagram

namespace Link.RimData

variable {L : Link} {ι : Type} [Fintype ι] {C : L.RimData ι} {D : LinkDiagram}
  (V : D.Visits C.link)

include V

/-- The visits of the code list the crossings of the link with rims. -/
theorem isCrossingList_strand : C.link.IsCrossingList V.strand :=
  LinkDiagram.IsProjectionVia.isCrossingList V.generic (D := D) (v := V.strand)
    ⟨V.injective, V.mem_range, fun c => ⟨V.meets c, V.higher c, V.positive c⟩, V.next, V.free⟩

/-- **The seams.** Each end on a rim is one crossing of the rim over the link, positive when the
strand enters, and along each rim these crossings follow one another in the order of the ends. -/
theorem exists_seams : ∃ σ : ∀ a, Fin (C.size a) → Fin D.numCrossings, ∀ a j,
    (V.strand (σ a j, true)).1 = C.rim a ∧
      C.link.curve (V.strand (σ a j, false)).1 (V.strand (σ a j, false)).2 = (C.ends a j).1 ∧
      D.isPositive (σ a j) = !(C.ends a j).2 ∧
      D.edge (σ a j, if (C.ends a j).2 then 3 else 1) =
        (σ a (finRotate _ j), if (C.ends a (finRotate _ j)).2 then 1 else 3) := by
  have hlist := isCrossingList_strand V
  have hseamEx : ∀ a j, ∀ t : ℝ,
      C.link.shadow (C.rim a) t = ((C.ends a j).1 0, (C.ends a j).1 1) →
      ∃ c, SameParam (V.strand (c, true)) (C.rim a, t) ∧
        C.link.curve (V.strand (c, false)).1 (V.strand (c, false)).2 = (C.ends a j).1 ∧
        D.isPositive c = !(C.ends a j).2 := fun a j t ht => by
    obtain ⟨i, s, hs, -, -⟩ := (C.isRimList a).1 j
    have hsh : C.link.shadow (C.rim a) t = L.shadow i s := by rw [ht, ← hs]; rfl
    have hz : C.link.curve (C.inner i) s 2 < C.link.curve (C.rim a) t 2 := by
      simp only [Link.RimData.curve_inner, Link.RimData.curve_rim, hs]
      simpa [Link.RimData.rimCurve] using C.height_lt a j
    obtain ⟨c, hct, hcf⟩ := hlist.exists_of_meet (C.rim a, t) (C.inner i, s)
      (by simpa using hsh) hz
    refine ⟨c, hct, ?_, ?_⟩
    · rw [← C.link.curve_eq_of_sameParam hcf]
      simpa using hs
    · rw [Bool.eq_iff_iff, V.positive c, ← C.link.deriv_shadow_eq_of_sameParam hct,
        ← C.link.deriv_shadow_eq_of_sameParam hcf]
      simp only [Link.RimData.shadow_inner]
      obtain ⟨hne, hflag⟩ := C.radialSpeed_of_eq hs.symm
      rw [C.planeCross_rim hsh]
      have hπ := two_pi_pos
      simp only [Bool.not_eq_true', ← Bool.not_eq_true, hflag, not_lt]
      constructor
      · intro hp; nlinarith
      · intro hp
        have := lt_of_le_of_ne hp hne
        nlinarith
  have hangle : ∀ a, ∃ θ : Fin (C.size a) → ℝ, StrictMono θ ∧
      (∀ x y, θ y < θ x + 2 * π) ∧ ∀ j, ((C.ends a j).1 0, (C.ends a j).1 1) =
        ((C.centre a).1 + C.radius a * cos (θ j), (C.centre a).2 + C.radius a * sin (θ j)) :=
    fun a => (C.isRimList a).2.2
  choose θ hmono hspan hθ using hangle
  have hrimθ : ∀ a j, C.link.shadow (C.rim a) (θ a j / (2 * π)) =
      ((C.ends a j).1 0, (C.ends a j).1 1) := fun a j => by
    rw [C.shadow_rim, hθ]
    simp [Link.RimData.rimCurve, mul_div_cancel₀ _ two_pi_pos.ne']
  choose σ hσT hσF hσpos using fun a j => hseamEx a j _ (hrimθ a j)
  have hside : ∀ a j, D.edge (σ a j, D.outSlot (σ a j) true) =
      (σ a (finRotate _ j), D.inSlot (σ a (finRotate _ j)) true) := fun a j => by
    obtain ⟨Δ, hΔ, ⟨m, hm⟩, hfree⟩ := exists_next_angle (θ a) (hmono a) (hspan a) j
    refine V.edge_eq_of_gap (D.isOutgoing_outSlot _ _)
      (D.isOutgoing_inSlot _ _) (i := C.rim a) (s := θ a j / (2 * π))
      (δ := Δ / (2 * π)) (div_pos hΔ two_pi_pos) ?_ ?_ ?_
    · simpa [LinkDiagram.Visits.slotParam, LinkDiagram.isUpper_outSlot] using hσT a j
    · refine SameParam.trans (q := (C.rim a, θ a (finRotate _ j) / (2 * π))) ?_ ⟨rfl, m, ?_⟩
      · simpa [LinkDiagram.Visits.slotParam, LinkDiagram.isUpper_inSlot] using hσT a (finRotate _ j)
      · show θ a j / (2 * π) + Δ / (2 * π) = θ a (finRotate _ j) / (2 * π) + m
        rw [← add_div, hm, add_div, mul_div_cancel_right₀ _ two_pi_pos.ne']
    · intro u hu hd
      obtain ⟨b, m', hb⟩ := C.exists_angle_of_isDoublePoint hd (hθ a)
      refine hfree b m' ?_
      rw [← hb]
      obtain ⟨h₁, h₂⟩ := hu
      rw [← add_div] at h₂
      rw [div_lt_iff₀ two_pi_pos] at h₁
      rw [lt_div_iff₀ two_pi_pos] at h₂
      exact ⟨by linarith, by linarith⟩
  have hslot : ∀ a j,
      D.outSlot (σ a j) true = (if (C.ends a j).2 then 3 else 1) ∧
        D.inSlot (σ a j) true = (if (C.ends a j).2 then 1 else 3) := fun a j => by
    simp only [LinkDiagram.outSlot, LinkDiagram.inSlot, hσpos, if_true]
    cases (C.ends a j).2 <;> exact ⟨rfl, rfl⟩
  have hside' : ∀ a j, D.edge (σ a j, if (C.ends a j).2 then 3 else 1) =
      (σ a (finRotate _ j), if (C.ends a (finRotate _ j)).2 then 1 else 3) := fun a j => by
    rw [← (hslot a j).1, ← (hslot _ _).2]
    exact hside a j
  refine ⟨σ, fun a j => ⟨(hσT a j).1, hσF a j, hσpos a j, hside' a j⟩⟩

/-- **The crossings.** A crossing of the link is one crossing of the code, with the same slots. -/
theorem exists_crossing {P : ℝ × ℝ} {k : ℕ} {e : Fin k → PictureEnd} (h : L.IsSlotList P e) :
    ∃ (hk : k = 4) (c : Fin D.numCrossings), ∀ j,
      C.link.curve (V.slotParam (c, Fin.cast hk j)).1 (V.slotParam (c, Fin.cast hk j)).2 =
          (e j).1 ∧ D.isOutgoing (c, Fin.cast hk j) = (e j).2 := by
  have hlist := isCrossingList_strand V
  obtain ⟨hk, u, w, positive, hu, hw, hz, -, hpos, -, he⟩ := h
  obtain ⟨c, hcu, hcw⟩ := hlist.exists_of_meet (C.inner u.1, u.2) (C.inner w.1, w.2)
    (by simpa using hu.trans hw.symm) (by simpa using hz)
  have hp : D.isPositive c = positive := by
    rw [Bool.eq_iff_iff, V.positive c, ← C.link.deriv_shadow_eq_of_sameParam hcu,
      ← C.link.deriv_shadow_eq_of_sameParam hcw, hpos]
    simp
  refine ⟨hk, c, fun j => ?_⟩
  rw [he j]
  have hT : C.link.curve (V.strand (c, true)).1 (V.strand (c, true)).2 = L.curve u.1 u.2 := by
    rw [← C.link.curve_eq_of_sameParam hcu]; simp
  have hF : C.link.curve (V.strand (c, false)).1 (V.strand (c, false)).2 = L.curve w.1 w.2 := by
    rw [← C.link.curve_eq_of_sameParam hcw]; simp
  generalize Fin.cast hk j = s
  fin_cases s <;> simp [LinkDiagram.Visits.slotParam, LinkDiagram.isUpper,
    LinkDiagram.isOutgoing, hp, hT, hF]

/-- **The strands.** A strand through a set of places off the rims in which the link has no
double point is one edge. -/
theorem edge_eq_of_runsThrough {U : Set (ℝ × ℝ)} {p q : EuclideanSpace ℝ (Fin 3)}
    (hrun : L.RunsThrough U p q)
    (hsimple : ∀ i j s t, L.shadow i s ∈ U → L.shadow i s = L.shadow j t →
      L.curve i s = L.curve j t)
    (hrims : ∀ a, ∀ P ∈ U,
      (P.1 - (C.centre a).1) ^ 2 + (P.2 - (C.centre a).2) ^ 2 ≠ C.radius a ^ 2)
    {x y : Fin D.numCrossings × Fin 4}
    (hx : C.link.curve (V.slotParam x).1 (V.slotParam x).2 = p) (hxo : D.isOutgoing x = true)
    (hy : C.link.curve (V.slotParam y).1 (V.slotParam y).2 = q) (hyo : D.isOutgoing y = false) :
    D.edge x = y := by
  obtain ⟨i, s, δ, hδ, hs, he, -, -, hin⟩ := hrun
  refine V.edge_eq_of_gap hxo hyo hδ (i := C.inner i) (s := s)
    (C.link.eq_imp _ _ _ _ (hx.trans (by simpa using hs.symm)))
    (C.link.eq_imp _ _ _ _ (hy.trans (by simpa using he.symm))) ?_
  rintro u hu ⟨⟨c, t⟩, -, hne, hq⟩
  rw [C.shadow_inner] at hq
  rcases C.cases_component c with ⟨i', rfl⟩ | ⟨a, rfl⟩
  · rw [C.shadow_inner] at hq
    exact hne (C.sameParam_inner_iff.2
      (L.eq_imp _ _ _ _ (hsimple i i' u t (hin u hu) hq.symm).symm))
  · refine hrims a _ (hin u hu) ?_
    rw [← hq, C.shadow_rim]
    exact C.rimCurve_on_circle a t

end Link.RimData

end Canon

end
