/-
Merging two blocks and splitting one.
-/
import Canon.Lemmas.SkeinStructure.Guts.Arcs.Halves

/-!
# Moves on blocks

Two blocks glued along a pair of arcs are one block, and a block is cut in two along the chord
between two points of its rim that are off the arcs.

## Main results

* `SkeinStructure.Guts.Blocks.exists_merge`: two blocks glued into one.
* `SkeinStructure.Guts.Blocks.exists_split`: a block cut along a chord.
-/

open Set Topology Metric
open scoped unitInterval Real

noncomputable section

namespace SkeinStructure.Guts

namespace Blocks

variable {X : Type*} [TopologicalSpace X] {P W : Set X} {b k : ℕ}

/-- **Two blocks glued into one.**  The rest of the rim of the first block goes to the upper half
of the rim, that of the second to the lower. -/
theorem exists_merge (F : Blocks P W (b + 1) (k + 1)) (e : Fin (k + 1))
    (hne : F.owner (e, false) ≠ F.owner (e, true)) :
    ∃ (C : Blocks P W b k) (M : ChordModel (fun o => F.owner (e, o)) (fun o => F.first (e, o))
        fun o => F.last (e, o)), Refines C F e M ∧
      ∀ o : Bool, ∀ θ ∈ Icc (max (F.first (e, o)) (F.last (e, o)))
          (min (F.first (e, o)) (F.last (e, o)) + 2 * π),
        M.map (F.owner (e, o)) (anglePoint θ) = anglePoint ((if o then π else 0) + π *
          sideShare (F.flip e) o ((θ - max (F.first (e, o)) (F.last (e, o))) /
            (min (F.first (e, o)) (F.last (e, o)) + 2 * π -
              max (F.first (e, o)) (F.last (e, o))))) := by
  classical
  choose pre hpre using fun (r : Fin (b + 1)) (h : r ≠ F.owner (e, true)) =>
    Fin.exists_succAbove_eq h
  let index : Fin (b + 1) → Fin b := fun r =>
    if h : r = F.owner (e, true) then pre _ hne else pre r h
  have hi : ∀ r, r ≠ F.owner (e, true) → (F.owner (e, true)).succAbove (index r) = r :=
    fun r h => by simp [index, h, hpre]
  have hit : index (F.owner (e, true)) = index (F.owner (e, false)) := by simp [index, hne]
  have hindexi : ∀ r r', index r = index r' →
      r = r' ∨ ∃ o, r = F.owner (e, o) ∧ r' = F.owner (e, !o) := by
    intro r r' h
    by_cases hr : r = F.owner (e, true) <;> by_cases hr' : r' = F.owner (e, true)
    · exact Or.inl (hr.trans hr'.symm)
    · refine Or.inr ⟨true, hr, ?_⟩
      rw [← hi r' hr', ← h, hr, hit, hi _ hne]
      rfl
    · refine Or.inr ⟨false, ?_, hr'⟩
      rw [← hi r hr, h, hr', hit, hi _ hne]
    · exact Or.inl ((hi r hr).symm.trans (h ▸ hi r' hr'))
  obtain ⟨M, -, hturn, -, -, hang⟩ := exists_chordModel (side := fun o => F.owner (e, o))
    (f := fun o => F.first (e, o)) (l := fun o => F.last (e, o)) hne
    (fun o => ⟨F.first_ne_last _, F.abs_sub_lt _⟩) (F.flip e) (F.orient e) index hit.symm hindexi
    (fun r' => ⟨(F.owner (e, true)).succAbove r', Fin.succAbove_right_injective
      (hi _ (Fin.succAbove_ne _ _))⟩) (Homeomorph.refl _) (fun _ => Iff.rfl)
    (fun o => if o then π else 0) (fun _ => 1) (fun _ => ⟨one_pos, one_le_two⟩)
    (fun o x _ => by simp)
  obtain ⟨C, hC⟩ := exists_coarse F e M (by simp [hturn, hne])
  exact ⟨C, M, hC, fun o θ hθ => by simpa using hang o θ hθ⟩

/-- An angle off the chord from `π` to `2 * π`. -/
theorem disjoint_chord_angles {a a' : ℝ} (ha : a ∈ Ioo 0 π) (ha' : a' ∈ Ioo 0 π) (o : Bool) :
    Disjoint (range (rimArc a a'))
      (range (rimArc (if o then 2 * π else π) (if o then π else 2 * π))) := by
  have h : uIcc (if o then 2 * π else π) (if o then π else 2 * π) ⊆ Icc π (2 * π) := by
    cases o <;> simp [uIcc_of_le, uIcc_of_ge, (by linarith [Real.pi_pos] : π ≤ 2 * π)]
  rw [disjoint_left, range_rimArc, range_rimArc]
  rintro _ ⟨α, hα, rfl⟩ ⟨β, hβ, he⟩
  have hα' : α ∈ Ioo 0 π :=
    ⟨(lt_min ha.1 ha'.1).trans_le hα.1, hα.2.trans_lt (max_lt ha.2 ha'.2)⟩
  have hβ' := h hβ
  obtain ⟨n, hn⟩ := anglePoint_eq_iff.1 he
  have h1 : (n : ℝ) < 1 := by nlinarith [Real.pi_pos, hα'.1, hβ'.2]
  have h2 : (0 : ℝ) < n := by nlinarith [Real.pi_pos, hα'.2, hβ'.1]
  have h1' : n < 1 := by exact_mod_cast h1
  have h2' : 0 < n := by exact_mod_cast h2
  omega

/-- A block cut along the preimage of the horizontal diameter under a map `H` of its disc, which
is affine in the angle from `φ` to `ψ` and from `ψ` on, onto the two half circles. -/
theorem exists_split_of_model (C : Blocks P W b k) (r : Fin b) {φ ψ : ℝ} (h1 : φ < ψ)
    (h2 : ψ < φ + 2 * π) (H : closedBall (0 : ℂ) 1 ≃ₜ closedBall (0 : ℂ) 1)
    (hHd : ∀ θ ∈ Icc φ ψ, H (anglePoint θ) = anglePoint (π * (θ - φ) / (ψ - φ)))
    (hHc : ∀ θ ∈ Icc ψ (φ + 2 * π),
      H (anglePoint θ) = anglePoint (π + π * (θ - ψ) / (φ + 2 * π - ψ)))
    (hHn : ∀ z : closedBall (0 : ℂ) 1, ‖(H z : ℂ)‖ = 1 ↔ ‖(z : ℂ)‖ = 1)
    (hφ : ∀ j, C.owner j = r → anglePoint φ ∉ range (C.arc j))
    (hψ : ∀ j, C.owner j = r → anglePoint ψ ∉ range (C.arc j)) :
    ∃ (F : Blocks P W (b + 1) (k + 1))
      (M : ChordModel (fun o => if o then Fin.last b else r.castSucc)
        (fun o => if o then 2 * π else π) fun o => if o then π else 2 * π),
      Refines C F (Fin.last k) M ∧ M.index r.castSucc = r ∧ M.index (Fin.last b) = r ∧
      (∀ r', r' ≠ r → M.index r'.castSucc = r') ∧
      (∀ θ ∈ Icc φ ψ,
        M.map r.castSucc (anglePoint (π * ((θ - φ) / (ψ - φ)))) = anglePoint θ) ∧
      (∀ θ ∈ Icc ψ (φ + 2 * π),
        M.map (Fin.last b) (anglePoint (π * ((θ - ψ) / (φ + 2 * π - ψ)))) = anglePoint θ) ∧
      range (fun t => M.map r.castSucc (rimArc π (2 * π) t)) =
        H ⁻¹' {w : closedBall (0 : ℂ) 1 | (w : ℂ).im = 0} := by
  classical
  have hπ := Real.pi_pos
  have hd : (0 : ℝ) < ψ - φ := sub_pos.2 h1
  have hd' : (0 : ℝ) < φ + 2 * π - ψ := sub_pos.2 h2
  let side : Bool → Fin (b + 1) := fun o => if o then Fin.last b else r.castSucc
  let index : Fin (b + 1) → Fin b := fun r' => Fin.lastCases r id r'
  have hindexi : ∀ r₁ r₂, index r₁ = index r₂ →
      r₁ = r₂ ∨ ∃ o, r₁ = side o ∧ r₂ = side !o := by
    intro r₁ r₂ h
    induction r₁ using Fin.lastCases <;> induction r₂ using Fin.lastCases <;>
      simp only [index, Fin.lastCases_last, Fin.lastCases_castSucc, id] at h
    · exact Or.inl rfl
    · exact Or.inr ⟨true, rfl, by simp [side, ← h]⟩
    · exact Or.inr ⟨false, by simp [side, h], by simp [side]⟩
    · exact Or.inl (by rw [h])
  have hK : ∀ o : Bool, ∀ x ∈ Icc (0 : ℝ) 1,
      H.symm (anglePoint ((if o then π else 0) + π * x)) = anglePoint ((if o then ψ else φ) +
        π * ((if o then φ + 2 * π - ψ else ψ - φ) / π) * x) := by
    intro o x hx
    rw [H.symm_apply_eq]
    cases o <;> simp only [Bool.false_eq_true, if_false, if_true]
    · rw [hHd _ ⟨?_, ?_⟩]
      · congr 1
        field_simp
        ring
      all_goals (field_simp; nlinarith [hx.1, hx.2])
    · rw [hHc _ ⟨?_, ?_⟩]
      · congr 1
        rw [show ψ + π * ((φ + 2 * π - ψ) / π) * x - ψ = (φ + 2 * π - ψ) * x by
          field_simp; ring, mul_div_assoc, mul_div_cancel_left₀ x hd'.ne']
      all_goals (field_simp; nlinarith [hx.1, hx.2])
  obtain ⟨M, hidx, hturn, hid, hchord, hang⟩ := exists_chordModel (side := side)
    (f := fun o => if o then 2 * π else π) (l := fun o => if o then π else 2 * π)
    (show r.castSucc ≠ Fin.last b from (Fin.castSucc_lt_last r).ne) (fun o => by
      cases o <;> simp [abs_of_pos, abs_of_neg, hπ, hπ.ne'])
    false (by simp; constructor <;> intro <;> linarith) index (by simp [index, side]) hindexi
    (fun r' => ⟨r'.castSucc, by simp [index]⟩) H.symm
    (fun z => by rw [← hHn (H.symm z), H.apply_symm_apply])
    (fun o => if o then ψ else φ) (fun o => (if o then φ + 2 * π - ψ else ψ - φ) / π)
    (fun o => by
      cases o <;> simp only [Bool.false_eq_true, if_false, if_true] <;>
        exact ⟨div_pos (by linarith) hπ, by rw [div_le_iff₀ hπ]; linarith⟩) hK
  have hmap : ∀ (o : Bool) (a d : ℝ), a < a + d →
      ((if o then ψ else φ) = a) → ((if o then φ + 2 * π - ψ else ψ - φ) = d) →
      ∀ θ ∈ Icc a (a + d), M.map (side o) (anglePoint (π * ((θ - a) / d))) = anglePoint θ := by
    intro o a d had hA hB θ hθ
    have hd0 : 0 < d := by linarith
    have hx : 0 ≤ π * ((θ - a) / d) ∧ π * ((θ - a) / d) ≤ π :=
      ⟨mul_nonneg hπ.le (div_nonneg (by linarith [hθ.1]) hd0.le),
        mul_le_of_le_one_right hπ.le ((div_le_one hd0).2 (by linarith [hθ.2]))⟩
    rw [← anglePoint_add_two_pi, hang o _ ?_, hA, hB]
    · congr 1
      cases o <;> simp [sideShare, (by linarith : π ≤ 2 * π)] <;> field_simp <;> ring
    · cases o <;> simp [(by linarith : π ≤ 2 * π)] <;> constructor <;> linarith [hx.1, hx.2]
  have hsideA : ∀ θ ∈ Icc φ ψ,
      M.map r.castSucc (anglePoint (π * ((θ - φ) / (ψ - φ)))) = anglePoint θ := fun θ hθ =>
    hmap false φ (ψ - φ) (by linarith) rfl rfl θ ⟨hθ.1, by linarith [hθ.2]⟩
  have hsideB : ∀ θ ∈ Icc ψ (φ + 2 * π), M.map (Fin.last b)
      (anglePoint (π * ((θ - ψ) / (φ + 2 * π - ψ)))) = anglePoint θ := fun θ hθ =>
    hmap true ψ (φ + 2 * π - ψ) (by linarith) rfl rfl θ ⟨hθ.1, by linarith [hθ.2]⟩
  have hlift : ∀ j, ∃ r' a a', M.index r' = C.owner j ∧ a ≠ a' ∧ |a' - a| < 2 * π ∧
      (∀ t, M.map r' (rimArc a a' t) = C.arc j t) ∧
      (a < a' ↔ (C.first j < C.last j ↔ M.turn r' = false)) ∧
      ∀ o, r' = side o → Disjoint (range (rimArc a a'))
        (range (rimArc (if o then 2 * π else π) (if o then π else 2 * π))) := by
    intro j
    have hturn' : ∀ r', M.turn r' = false := fun r' => by simp [hturn]
    by_cases hj : C.owner j = r
    · obtain ⟨n, hn⟩ := exists_shift (le_refl φ) (a := C.first j) (b := C.last j) (by
        rw [← range_rimArc, Icc_self, image_singleton, disjoint_singleton_right]
        exact hφ j hj)
      have hψ' : ψ ∉ uIcc (C.first j + n * (2 * π)) (C.last j + n * (2 * π)) := fun h => by
        refine hψ j hj ?_
        show anglePoint ψ ∈ range (rimArc (C.first j) (C.last j))
        rw [← rimArc_add_int _ _ n, range_rimArc]
        exact mem_image_of_mem _ h
      -- the side of the chord and its affine rule
      have hside : ∀ (o : Bool) (a d : ℝ), 0 < d →
          (∀ θ ∈ Icc a (a + d),
            M.map (side o) (anglePoint (π * ((θ - a) / d))) = anglePoint θ) →
          uIcc (C.first j + n * (2 * π)) (C.last j + n * (2 * π)) ⊆ Ioo a (a + d) →
          ∃ a₁ a₂, a₁ ≠ a₂ ∧ |a₂ - a₁| < 2 * π ∧
            (∀ t, M.map (side o) (rimArc a₁ a₂ t) = C.arc j t) ∧
            (a₁ < a₂ ↔ C.first j < C.last j) ∧ a₁ ∈ Ioo 0 π ∧ a₂ ∈ Ioo 0 π := by
        intro o a d hd hrule hsub
        let T : ℝ → ℝ := fun θ => π * ((θ - a) / d)
        have hT : ∀ θ ∈ Ioo a (a + d), T θ ∈ Ioo 0 π := fun θ hθ =>
          ⟨mul_pos hπ (div_pos (by linarith [hθ.1]) hd),
            mul_lt_of_lt_one_right hπ ((div_lt_one hd).2 (by linarith [hθ.2]))⟩
        have hTd : T (C.last j + n * (2 * π)) - T (C.first j + n * (2 * π)) =
            π / d * (C.last j - C.first j) := by
          simp only [T]
          field_simp
          ring
        have hm1 := hT _ (hsub left_mem_uIcc)
        have hm2 := hT _ (hsub right_mem_uIcc)
        refine ⟨_, _, fun he => ?_, ?_, fun t => ?_, ?_, hm1, hm2⟩
        · rw [he, sub_self, eq_comm, mul_eq_zero] at hTd
          exact hTd.elim (div_ne_zero hπ.ne' hd.ne') (sub_ne_zero.2 (C.first_ne_last j).symm)
        · rw [abs_lt]
          constructor <;> linarith [hm1.1, hm1.2, hm2.1, hm2.2]
        · rw [Blocks.arc, ← rimArc_add_int (C.first j) _ n]
          have hθ : C.first j + n * (2 * π) + (t : ℝ) *
              (C.last j + n * (2 * π) - (C.first j + n * (2 * π))) ∈ Icc a (a + d) := by
            refine Ioo_subset_Icc_self (hsub ?_)
            rw [← segment_eq_uIcc, segment_eq_image']
            exact ⟨t, t.2, by simp [mul_comm]⟩
          refine Eq.trans ?_ (hrule _ hθ)
          refine congrArg (M.map (side o)) (congrArg anglePoint ?_)
          simp only [T]
          field_simp
          ring
        · rw [← sub_pos, hTd, mul_pos_iff_of_pos_left (div_pos hπ hd), sub_pos]
      rcases lt_or_gt_of_ne (fun h : C.first j + n * (2 * π) = ψ =>
        hψ' (h ▸ left_mem_uIcc)) with hlt | hgt
      · have hsub : uIcc (C.first j + n * (2 * π)) (C.last j + n * (2 * π)) ⊆ Ioo φ ψ :=
          fun θ hθ => ⟨(hn hθ).1, by
            by_contra h
            exact hψ' (uIcc_subset_uIcc_left hθ (mem_uIcc.2 (Or.inl ⟨hlt.le, not_lt.1 h⟩)))⟩
        obtain ⟨a₁, a₂, p1, p2, p3, p4, p5, p6⟩ := hside false φ (ψ - φ) hd
          (fun θ hθ => hsideA θ ⟨hθ.1, by linarith [hθ.2]⟩) (by simpa using hsub)
        exact ⟨side false, a₁, a₂, by simp [hidx, index, side, hj], p1, p2, p3,
          by simp [hturn', p4], fun o _ => disjoint_chord_angles p5 p6 o⟩
      · have hsub : uIcc (C.first j + n * (2 * π)) (C.last j + n * (2 * π)) ⊆
            Ioo ψ (φ + 2 * π) :=
          fun θ hθ => ⟨by
            by_contra h
            exact hψ' (uIcc_subset_uIcc_left hθ (mem_uIcc.2 (Or.inr ⟨not_lt.1 h, hgt.le⟩))),
            (hn hθ).2⟩
        obtain ⟨a₁, a₂, p1, p2, p3, p4, p5, p6⟩ := hside true ψ (φ + 2 * π - ψ) hd'
          (fun θ hθ => hsideB θ ⟨hθ.1, by linarith [hθ.2]⟩) (by simpa using hsub)
        exact ⟨side true, a₁, a₂, by simp [hidx, index, side, hj], p1, p2, p3,
          by simp [hturn', p4], fun o _ => disjoint_chord_angles p5 p6 o⟩
    · have hne : ∀ o, (C.owner j).castSucc ≠ side o := fun o => by
        cases o
        · simpa [side] using hj
        · exact (Fin.castSucc_lt_last _).ne
      refine ⟨(C.owner j).castSucc, C.first j, C.last j, by simp [hidx, index], C.first_ne_last j,
        C.abs_sub_lt j, fun t => by rw [hid _ hne]; rfl, by simp [hturn'],
        fun o ho => absurd ho (hne o)⟩
  obtain ⟨F, hF⟩ := exists_fine C M (fun o => by
      cases o <;> simp [abs_of_pos, abs_of_neg, hπ, hπ.ne'])
    (by simp [hturn]; constructor <;> intro <;> linarith) hlift
  refine ⟨F, M, hF, by simp [hidx, index], by simp [hidx, index],
    fun r' _ => by simp [hidx, index], hsideA, hsideB, ?_⟩
  ext z
  rw [mem_preimage, ← hchord, mem_range, mem_range]
  exact exists_congr fun t => H.injective.eq_iff.symm

/-- **A block cut along the chord between the angles `φ` and `ψ`.**  The old block keeps the side
from `φ` to `ψ`, the new one gets the side from `ψ` on; the new pair is the last one. -/
theorem exists_split (C : Blocks P W b k) (r : Fin b) {φ ψ : ℝ} (h1 : φ < ψ) (h2 : ψ < φ + 2 * π)
    (hφ : ∀ j, C.owner j = r → anglePoint φ ∉ range (C.arc j))
    (hψ : ∀ j, C.owner j = r → anglePoint ψ ∉ range (C.arc j)) :
    ∃ (F : Blocks P W (b + 1) (k + 1))
      (M : ChordModel (fun o => if o then Fin.last b else r.castSucc)
        (fun o => if o then 2 * π else π) fun o => if o then π else 2 * π),
      Refines C F (Fin.last k) M ∧ M.index r.castSucc = r ∧ M.index (Fin.last b) = r ∧
      (∀ r', r' ≠ r → M.index r'.castSucc = r') ∧
      (∀ θ ∈ Icc φ ψ,
        M.map r.castSucc (anglePoint (π * ((θ - φ) / (ψ - φ)))) = anglePoint θ) ∧
      ∀ θ ∈ Icc ψ (φ + 2 * π),
        M.map (Fin.last b) (anglePoint (π * ((θ - ψ) / (φ + 2 * π - ψ)))) = anglePoint θ := by
  obtain ⟨H, hHd, hHc, hHn⟩ := exists_chord_model h1 h2
  obtain ⟨F, M, h, a, c, d, g, g', -⟩ :=
    C.exists_split_of_model r h1 h2 H hHd hHc hHn hφ hψ
  exact ⟨F, M, h, a, c, d, g, g'⟩

end Blocks

end SkeinStructure.Guts

end
