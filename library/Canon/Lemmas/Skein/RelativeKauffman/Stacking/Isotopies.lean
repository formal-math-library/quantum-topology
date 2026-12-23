/-
The relative Kauffman skein module of the cylinder: stacking is associative and unital up to
isotopy.
-/
import Canon.Lemmas.Skein.RelativeKauffman.Stacking.Layers
import Canon.Lemmas.Skein.RelativeKauffman.Stacking.Monotone

/-!
# Stacking is associative and unital up to isotopy

The two ways of stacking three straight links differ by a reparametrisation of the levels of the
cylinder, and so do a straight link and its stack with the straight link of the framed points,
on either side.  The reparametrisation is affine on the levels of the parts of the links away
from the two lines, and anything increasing in between, where the links consist of chords.  By
`relBandIsotopic_levelMap` the links are isotopic, once they are known to be relative links.

## Main results

* `Skein.RelKauffmanCylinder.relBandIsotopic_of_levelMap_image`: two relative links one of which
  is the image of the other under a reparametrisation of the levels are isotopic.
* `Skein.RelKauffmanCylinder.relBandIsotopic_stackSet_assoc`: associativity.
* `Skein.RelKauffmanCylinder.relBandIsotopic_stackSet_straightSet_left`,
  `Skein.RelKauffmanCylinder.relBandIsotopic_stackSet_straightSet_right`: the straight link is a
  unit on both sides.
-/

open scoped Manifold ContDiff Topology

open Set

noncomputable section

namespace Skein

namespace RelKauffmanCylinder

variable {k : ℕ} {ξ : Fin k → ℝ → E3}

/-- **Relative links that differ by a reparametrisation of the levels are isotopic.**  Let `A`
and `B` be relative links of the cylinder, for framed points that can be stacked, and `β` a
smooth function with everywhere positive derivative, `β (-1) = -1` and `β 1 = 1`, whose
reparametrisation of the levels carries `A` onto `B`.  Then `A` and `B` are isotopic. -/
theorem relBandIsotopic_of_levelMap_image (hξ : IsStackPts ξ) {A B : Set E3}
    (hA : Directed.IsRelLink 𝓘(ℝ, E3) cyl ξ A)
    (hB : Directed.IsRelLink 𝓘(ℝ, E3) cyl ξ B) {β : ℝ → ℝ}
    (hβ : ContDiff ℝ ∞ β) (hβ' : ∀ w, 0 < deriv β w) (hm : β (-1) = -1) (hp : β 1 = 1)
    (h : levelMap β '' A = B) : Directed.RelBandIsotopic 𝓘(ℝ, E3) cyl ξ A B := by
  have hline : ∀ {L : Set E3}, Directed.IsRelLink 𝓘(ℝ, E3) cyl ξ L → ∀ p ∈ L, p ∈ frontier cyl →
      p 0 = 0 ∧ (p 1 = 1 ∨ p 1 = -1) := by
    intro L hL p hpL hpf
    obtain ⟨i, t, ht, rfl⟩ := hL.exists_eq_of_mem_frontier hpL hpf
    exact ⟨hξ.line i t ht, hξ.eq_one_or i ht⟩
  have hinj := (strictMono_of_deriv_pos hβ').injective
  rw [← h]
  refine relBandIsotopic_levelMap hA (hline hA) hβ hβ' hm hp fun p hpA hpi => ?_
  have hq : levelMap β p ∈ B := h ▸ mem_image_of_mem _ hpA
  by_contra hni
  have hqf : levelMap β p ∈ frontier cyl := ⟨subset_closure (hB.subset_region hq), hni⟩
  obtain ⟨h0, h1⟩ := hline hB _ hq hqf
  obtain ⟨a0, a1, -⟩ := levelMap_apply β p
  rw [a0] at h0
  rw [a1] at h1
  have hp0 : p 0 = 0 := (mul_eq_zero.1 h0).resolve_right (hβ' _).ne'
  have hp1 : p 1 = 1 ∨ p 1 = -1 := h1.imp (fun h => hinj (h.trans hp.symm))
    fun h => hinj (h.trans hm.symm)
  have := sq_add_sq_lt_one_of_mem_interior_cyl hpi
  rcases hp1 with h | h <;> rw [hp0, h] at this <;> norm_num at this

/-- The value of a reparametrisation of the levels at a point near whose level the function is
affine. -/
theorem levelMap_eq_of_eventually {β : ℝ → ℝ} {m q : ℝ} {p : E3}
    (h : ∀ᶠ v in 𝓝 (p 1), β v = m * v + q) :
    levelMap β p = !₂[p 0 * m, m * p 1 + q, p 2] := by
  have h1 : β =ᶠ[𝓝 (p 1)] fun v => m * v + q := h
  have hd : deriv β (p 1) = m := by
    rw [h1.deriv_eq]
    have : HasDerivAt (fun v : ℝ => m * v + q) (m * 1) (p 1) :=
      ((hasDerivAt_id (p 1)).const_mul m).add_const q
    rw [this.deriv, mul_one]
  simp only [levelMap, hd, h1.self_of_nhds]

/-- The two copies of sets of levels that avoid `-1` and `1` avoid `-1` and `1`. -/
theorem image_union_image_subset_Ioo {Z₁ Z₂ : Set ℝ} (h₁ : Z₁ ⊆ Ioo (-1 : ℝ) 1)
    (h₂ : Z₂ ⊆ Ioo (-1 : ℝ) 1) :
    (fun v : ℝ => (v + 1) / 2) '' Z₁ ∪ (fun v : ℝ => (v - 1) / 2) '' Z₂ ⊆ Ioo (-1 : ℝ) 1 := by
  rintro w (⟨v, hv, rfl⟩ | ⟨v, hv, rfl⟩)
  · have := h₁ hv
    exact ⟨by simp only; linarith [this.1], by simp only; linarith [this.2]⟩
  · have := h₂ hv
    exact ⟨by simp only; linarith [this.1], by simp only; linarith [this.2]⟩

/-- A common level for finitely many straight links: each of them consists of its points at the
levels between `-e` and `e` and of the chords at the other levels. -/
theorem exists_layered_of_forall {ι : Type*} [Finite ι] (hξ : IsStackPts ξ) (L : ι → Set E3)
    (hL : ∀ i, ∃ d : ℝ, 0 < d ∧ IsStraightLink ξ d (L i)) :
    ∃ e : ℝ, 0 < e ∧ e < 1 ∧ ∀ i, ∃ C : Set E3, (∀ p ∈ C, |p 1| < e) ∧
      L i = C ∪ lineSet ξ (Icc (-1) 1 \ Ioo (-e) e) := by
  classical
  cases nonempty_fintype ι
  have hex : ∀ i, ∃ e₀ : ℝ, 0 < e₀ ∧ e₀ < 1 ∧ ∀ e, e₀ ≤ e → e < 1 →
      L i = {p | p ∈ L i ∧ |p 1| < e} ∪ lineSet ξ (Icc (-1) 1 \ Ioo (-e) e) := fun i => by
    obtain ⟨d, hd, hi⟩ := hL i
    exact hi.exists_layered hξ hd
  choose e₀ he₀ he₁ hdec using hex
  obtain ⟨e, hee, he1⟩ : ∃ e : ℝ, (∀ i, e₀ i ≤ e) ∧ (1 / 2 : ℝ) ≤ e ∧ e < 1 := by
    rcases isEmpty_or_nonempty ι with hι | hι
    · exact ⟨1 / 2, fun i => isEmptyElim i, le_rfl, by norm_num⟩
    · obtain ⟨i₀, -, hi₀⟩ := Finset.exists_max_image Finset.univ e₀ Finset.univ_nonempty
      exact ⟨max (e₀ i₀) (1 / 2), fun i => (hi₀ i (Finset.mem_univ i)).trans (le_max_left _ _),
        le_max_right _ _, max_lt (he₁ i₀) (by norm_num)⟩
  exact ⟨e, by linarith, he1.2, fun i => ⟨_, fun p hp => hp.2, hdec i e (hee i) he1.2⟩⟩

/-! ## The reparametrisations -/

/-- The reparametrisation of the levels for associativity: `2 w + 1` on the levels of the third
link, `w + 1 / 2` on those of the second and `(w + 1) / 2` on those of the first. -/
theorem exists_assocLevel {e : ℝ} (he0 : 0 < e) (he1 : e < 1) :
    ∃ β : ℝ → ℝ, ContDiff ℝ ∞ β ∧ (∀ w, 0 < deriv β w) ∧
      (∀ w, w ≤ (e - 3) / 4 → β w = 2 * w + 1) ∧
      (∀ w, (-e - 1) / 4 ≤ w → w ≤ (e - 1) / 4 → β w = 1 * w + 1 / 2) ∧
      ∀ w, (1 - e) / 2 ≤ w → β w = 1 / 2 * w + 1 / 2 := by
  have h0 : ContDiff ℝ ∞ fun w : ℝ => 2 * w + 1 :=
    (contDiff_const.mul contDiff_id).add contDiff_const
  have h0' : ∀ w : ℝ, 0 < deriv (fun w : ℝ => 2 * w + 1) w := fun w => by
    have : HasDerivAt (fun w : ℝ => 2 * w + 1) (2 * 1) w :=
      ((hasDerivAt_id w).const_mul 2).add_const 1
    rw [this.deriv]
    norm_num
  obtain ⟨g₁, hg₁, hg₁', hl₁, hr₁⟩ := exists_smooth_extend h0 h0' (m := 2) (q := 1) (c := -2)
    (by norm_num) (fun w _ => rfl) (m' := 1) (q' := 1 / 2) (a := (e - 3) / 4)
    (b := (-e - 1) / 4) (by norm_num) (by linarith) (by linarith) (by linarith)
  obtain ⟨g₂, hg₂, hg₂', hl₂, hr₂⟩ := exists_smooth_extend hg₁ hg₁' (m := 1) (q := 1 / 2)
    (c := (-e - 1) / 4) (by norm_num) hr₁ (m' := 1 / 2) (q' := 1 / 2) (a := (e - 1) / 4)
    (b := (1 - e) / 2) (by norm_num) (by linarith) (by linarith) (by linarith)
  refine ⟨g₂, hg₂, hg₂', fun w hw => ?_, fun w hw hw' => ?_, hr₂⟩
  · rw [hl₂ w (by linarith), hl₁ w hw]
  · rw [hl₂ w hw', hr₁ w hw]

/-- The reparametrisation of the levels that undoes `stackDown`: `2 w + 1` on the lower half. -/
theorem exists_unitLevel_left {e : ℝ} (he0 : 0 < e) (he1 : e < 1) :
    ∃ β : ℝ → ℝ, ContDiff ℝ ∞ β ∧ (∀ w, 0 < deriv β w) ∧
      (∀ w, w ≤ (e - 1) / 2 → β w = 2 * w + 1) ∧ ∀ w, (1 + e) / 2 ≤ w → β w = 1 * w + 0 := by
  have h0 : ContDiff ℝ ∞ fun w : ℝ => 2 * w + 1 :=
    (contDiff_const.mul contDiff_id).add contDiff_const
  have h0' : ∀ w : ℝ, 0 < deriv (fun w : ℝ => 2 * w + 1) w := fun w => by
    have : HasDerivAt (fun w : ℝ => 2 * w + 1) (2 * 1) w :=
      ((hasDerivAt_id w).const_mul 2).add_const 1
    rw [this.deriv]
    norm_num
  exact exists_smooth_extend h0 h0' (m := 2) (q := 1) (c := -2)
    (by norm_num) (fun w _ => rfl) (m' := 1) (q' := 0) (a := (e - 1) / 2)
    (b := (1 + e) / 2) (by norm_num) (by linarith) (by linarith) (by linarith)

/-- The reparametrisation of the levels that undoes `stackUp`: `2 w - 1` on the upper half. -/
theorem exists_unitLevel_right {e : ℝ} (he1 : e < 1) :
    ∃ β : ℝ → ℝ, ContDiff ℝ ∞ β ∧ (∀ w, 0 < deriv β w) ∧
      (∀ w, w ≤ -(1 + e) / 2 → β w = w) ∧ ∀ w, (1 - e) / 2 ≤ w → β w = 2 * w + -1 := by
  have h0' : ∀ w : ℝ, 0 < deriv (fun w : ℝ => w) w := fun w => by simp
  exact exists_smooth_extend contDiff_id h0' (m := 1) (q := 0) (c := -2)
    (by norm_num) (fun w _ => by simp) (m' := 2) (q' := -1) (a := -(1 + e) / 2)
    (b := (1 - e) / 2) (by norm_num) (by linarith) (by linarith) (by linarith)

/-! ## Associativity -/

/-- **Stacking is associative up to isotopy.**  For straight links `L₁`, `L₂`, `L₃` of framed
points that can be stacked, the two stacks of the three are isotopic, if they are relative
links. -/
theorem relBandIsotopic_stackSet_assoc (hξ : IsStackPts ξ) {L₁ L₂ L₃ : Set E3}
    (h₁ : ∃ d : ℝ, 0 < d ∧ IsStraightLink ξ d L₁) (h₂ : ∃ d : ℝ, 0 < d ∧ IsStraightLink ξ d L₂)
    (h₃ : ∃ d : ℝ, 0 < d ∧ IsStraightLink ξ d L₃)
    (hA : Directed.IsRelLink 𝓘(ℝ, E3) cyl ξ (stackSet L₁ (stackSet L₂ L₃)))
    (hB : Directed.IsRelLink 𝓘(ℝ, E3) cyl ξ (stackSet (stackSet L₁ L₂) L₃)) :
    Directed.RelBandIsotopic 𝓘(ℝ, E3) cyl ξ (stackSet L₁ (stackSet L₂ L₃))
      (stackSet (stackSet L₁ L₂) L₃) := by
  obtain ⟨e, he0, he1, hdec⟩ := exists_layered_of_forall hξ ![L₁, L₂, L₃]
    (fun i => by fin_cases i <;> assumption)
  obtain ⟨C₁, hC₁, e₁⟩ := hdec 0
  obtain ⟨C₂, hC₂, e₂⟩ := hdec 1
  obtain ⟨C₃, hC₃, e₃⟩ := hdec 2
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons] at e₁ e₂ e₃
  have hI : Ioo (-e) e ⊆ Ioo (-1 : ℝ) 1 := Ioo_subset_Ioo (by linarith) he1.le
  obtain ⟨β, hβ, hβ', z₃, z₂, z₁⟩ := exists_assocLevel he0 he1
  have hm : β (-1) = -1 := by
    rw [z₃ (-1) (by linarith)]
    norm_num
  have hp : β 1 = 1 := by
    rw [z₁ 1 (by linarith)]
    norm_num
  refine relBandIsotopic_of_levelMap_image hξ hA hB hβ hβ' hm hp ?_
  -- the shape of the two stacks
  have hAeq : stackSet L₁ (stackSet L₂ L₃) = stackSet C₁ (stackSet C₂ C₃) ∪
      lineSet ξ (Icc (-1) 1 \ ((fun v : ℝ => (v + 1) / 2) '' Ioo (-e) e ∪
        (fun v : ℝ => (v - 1) / 2) '' ((fun v : ℝ => (v + 1) / 2) '' Ioo (-e) e ∪
          (fun v : ℝ => (v - 1) / 2) '' Ioo (-e) e))) := by
    rw [e₁, e₂, e₃, stackSet_layered C₂ C₃ hI hI,
      stackSet_layered C₁ _ hI (image_union_image_subset_Ioo hI hI)]
  have hBeq : stackSet (stackSet L₁ L₂) L₃ = stackSet (stackSet C₁ C₂) C₃ ∪
      lineSet ξ (Icc (-1) 1 \ ((fun v : ℝ => (v + 1) / 2) ''
        ((fun v : ℝ => (v + 1) / 2) '' Ioo (-e) e ∪ (fun v : ℝ => (v - 1) / 2) '' Ioo (-e) e) ∪
          (fun v : ℝ => (v - 1) / 2) '' Ioo (-e) e)) := by
    rw [e₁, e₂, e₃, stackSet_layered C₁ C₂ hI hI,
      stackSet_layered _ C₃ (image_union_image_subset_Ioo hI hI) hI]
  rw [hAeq, hBeq]
  refine levelMap_image_layered hβ.continuous (strictMono_of_deriv_pos hβ') hm hp ?_ ?_
  · -- the parts away from the lines
    have k1 : ∀ p ∈ C₁, levelMap β (stackUp p) = stackUp (stackUp p) := by
      intro p hp
      have hlt := abs_lt.1 (hC₁ p hp)
      have hev : ∀ᶠ v in 𝓝 (stackUp p 1), β v = 1 / 2 * v + 1 / 2 := by
        have : (1 - e) / 2 < stackUp p 1 := by
          rw [(stackUp_apply p).2.1]
          linarith
        filter_upwards [eventually_gt_nhds this] with v hv using z₁ v hv.le
      rw [levelMap_eq_of_eventually hev]
      ext i
      fin_cases i <;> simp [stackUp] <;> ring
    have k2 : ∀ p ∈ C₂, levelMap β (stackDown (stackUp p)) = stackUp (stackDown p) := by
      intro p hp
      have hlt := abs_lt.1 (hC₂ p hp)
      have hev : ∀ᶠ v in 𝓝 (stackDown (stackUp p) 1), β v = 1 * v + 1 / 2 := by
        have h1 : (-e - 1) / 4 < stackDown (stackUp p) 1 := by
          rw [(stackDown_apply _).2.1, (stackUp_apply p).2.1]
          linarith
        have h2 : stackDown (stackUp p) 1 < (e - 1) / 4 := by
          rw [(stackDown_apply _).2.1, (stackUp_apply p).2.1]
          linarith
        filter_upwards [eventually_gt_nhds h1, eventually_lt_nhds h2] with v hv hv'
          using z₂ v hv.le hv'.le
      rw [levelMap_eq_of_eventually hev]
      ext i
      fin_cases i <;> simp [stackUp, stackDown]
      ring
    have k3 : ∀ p ∈ C₃, levelMap β (stackDown (stackDown p)) = stackDown p := by
      intro p hp
      have hlt := abs_lt.1 (hC₃ p hp)
      have hev : ∀ᶠ v in 𝓝 (stackDown (stackDown p) 1), β v = 2 * v + 1 := by
        have : stackDown (stackDown p) 1 < (e - 3) / 4 := by
          rw [(stackDown_apply _).2.1, (stackDown_apply p).2.1]
          linarith
        filter_upwards [eventually_lt_nhds this] with v hv using z₃ v hv.le
      rw [levelMap_eq_of_eventually hev]
      ext i
      fin_cases i <;> simp [stackDown]
      ring
    simp only [stackSet, image_union, image_image]
    rw [image_congr k1, image_congr k2, image_congr k3, union_assoc]
  · -- the levels of these parts
    have k1 : ∀ v ∈ Ioo (-e) e, β ((v + 1) / 2) = ((v + 1) / 2 + 1) / 2 := by
      intro v hv
      rw [z₁ _ (by linarith [hv.1])]
      ring
    have k2 : ∀ v ∈ Ioo (-e) e, β (((v + 1) / 2 - 1) / 2) = ((v - 1) / 2 + 1) / 2 := by
      intro v hv
      rw [z₂ _ (by linarith [hv.1]) (by linarith [hv.2])]
      ring
    have k3 : ∀ v ∈ Ioo (-e) e, β (((v - 1) / 2 - 1) / 2) = (v - 1) / 2 := by
      intro v hv
      rw [z₃ _ (by linarith [hv.2])]
      ring
    simp only [image_union, image_image]
    rw [image_congr k1, image_congr k2, image_congr k3, union_assoc]

/-! ## The unit -/

/-- **The straight link is a left unit up to isotopy.**  For a straight link `L` of framed points
that can be stacked, the stack of the straight link of the framed points on `L` is isotopic to
`L`, if it is a relative link. -/
theorem relBandIsotopic_stackSet_straightSet_left (hξ : IsStackPts ξ) {L : Set E3}
    (hL : ∃ d : ℝ, 0 < d ∧ IsStraightLink ξ d L)
    (hA : Directed.IsRelLink 𝓘(ℝ, E3) cyl ξ (stackSet (straightSet ξ) L)) :
    Directed.RelBandIsotopic 𝓘(ℝ, E3) cyl ξ (stackSet (straightSet ξ) L) L := by
  have hB : Directed.IsRelLink 𝓘(ℝ, E3) cyl ξ L := by
    obtain ⟨d, -, n, m, b, a, hpar, -, rfl⟩ := hL
    exact ⟨n, m, b, a, hpar, rfl⟩
  obtain ⟨e, he0, he1, hdec⟩ := exists_layered_of_forall hξ (fun _ : Unit => L) (fun _ => hL)
  obtain ⟨C, hC, eL⟩ := hdec ()
  have hI : Ioo (-e) e ⊆ Ioo (-1 : ℝ) 1 := Ioo_subset_Ioo (by linarith) he1.le
  obtain ⟨β, hβ, hβ', z₁, z₂⟩ := exists_unitLevel_left he0 he1
  have hm : β (-1) = -1 := by
    rw [z₁ (-1) (by linarith)]
    norm_num
  have hp : β 1 = 1 := by
    rw [z₂ 1 (by linarith)]
    norm_num
  refine relBandIsotopic_of_levelMap_image hξ hA hB hβ hβ' hm hp ?_
  have hE : straightSet ξ = ∅ ∪ lineSet ξ (Icc (-1) 1 \ ∅) := by
    rw [straightSet_eq_lineSet hξ, empty_union, sdiff_empty]
  have hAeq : stackSet (straightSet ξ) L = stackSet ∅ C ∪
      lineSet ξ (Icc (-1) 1 \ ((fun v : ℝ => (v + 1) / 2) '' ∅ ∪
        (fun v : ℝ => (v - 1) / 2) '' Ioo (-e) e)) := by
    rw [hE, eL, stackSet_layered ∅ C (empty_subset _) hI]
  rw [hAeq]
  conv_rhs => rw [eL]
  refine levelMap_image_layered hβ.continuous (strictMono_of_deriv_pos hβ') hm hp ?_ ?_
  · have k : ∀ p ∈ C, levelMap β (stackDown p) = p := by
      intro p hp
      have hlt := abs_lt.1 (hC p hp)
      have hev : ∀ᶠ v in 𝓝 (stackDown p 1), β v = 2 * v + 1 := by
        have : stackDown p 1 < (e - 1) / 2 := by
          rw [(stackDown_apply p).2.1]
          linarith
        filter_upwards [eventually_lt_nhds this] with v hv using z₁ v hv.le
      rw [levelMap_eq_of_eventually hev]
      ext i
      fin_cases i <;> simp [stackDown]
      ring
    simp only [stackSet, image_empty, empty_union, image_image]
    rw [image_congr k, image_id']
  · have k : ∀ v ∈ Ioo (-e) e, β ((v - 1) / 2) = v := by
      intro v hv
      rw [z₁ _ (by linarith [hv.2])]
      ring
    simp only [image_empty, empty_union, image_image]
    rw [image_congr k, image_id']

/-- **The straight link is a right unit up to isotopy.**  For a straight link `L` of framed
points that can be stacked, the stack of `L` on the straight link of the framed points is
isotopic to `L`, if it is a relative link. -/
theorem relBandIsotopic_stackSet_straightSet_right (hξ : IsStackPts ξ) {L : Set E3}
    (hL : ∃ d : ℝ, 0 < d ∧ IsStraightLink ξ d L)
    (hA : Directed.IsRelLink 𝓘(ℝ, E3) cyl ξ (stackSet L (straightSet ξ))) :
    Directed.RelBandIsotopic 𝓘(ℝ, E3) cyl ξ (stackSet L (straightSet ξ)) L := by
  have hB : Directed.IsRelLink 𝓘(ℝ, E3) cyl ξ L := by
    obtain ⟨d, -, n, m, b, a, hpar, -, rfl⟩ := hL
    exact ⟨n, m, b, a, hpar, rfl⟩
  obtain ⟨e, he0, he1, hdec⟩ := exists_layered_of_forall hξ (fun _ : Unit => L) (fun _ => hL)
  obtain ⟨C, hC, eL⟩ := hdec ()
  have hI : Ioo (-e) e ⊆ Ioo (-1 : ℝ) 1 := Ioo_subset_Ioo (by linarith) he1.le
  obtain ⟨β, hβ, hβ', z₁, z₂⟩ := exists_unitLevel_right he1
  have hm : β (-1) = -1 := z₁ (-1) (by linarith)
  have hp : β 1 = 1 := by
    rw [z₂ 1 (by linarith)]
    norm_num
  refine relBandIsotopic_of_levelMap_image hξ hA hB hβ hβ' hm hp ?_
  have hE : straightSet ξ = ∅ ∪ lineSet ξ (Icc (-1) 1 \ ∅) := by
    rw [straightSet_eq_lineSet hξ, empty_union, sdiff_empty]
  have hAeq : stackSet L (straightSet ξ) = stackSet C ∅ ∪
      lineSet ξ (Icc (-1) 1 \ ((fun v : ℝ => (v + 1) / 2) '' Ioo (-e) e ∪
        (fun v : ℝ => (v - 1) / 2) '' ∅)) := by
    rw [hE, eL, stackSet_layered C ∅ hI (empty_subset _)]
  rw [hAeq]
  conv_rhs => rw [eL]
  refine levelMap_image_layered hβ.continuous (strictMono_of_deriv_pos hβ') hm hp ?_ ?_
  · have k : ∀ p ∈ C, levelMap β (stackUp p) = p := by
      intro p hp
      have hlt := abs_lt.1 (hC p hp)
      have hev : ∀ᶠ v in 𝓝 (stackUp p 1), β v = 2 * v + -1 := by
        have : (1 - e) / 2 < stackUp p 1 := by
          rw [(stackUp_apply p).2.1]
          linarith
        filter_upwards [eventually_gt_nhds this] with v hv using z₂ v hv.le
      rw [levelMap_eq_of_eventually hev]
      ext i
      fin_cases i <;> simp [stackUp]
      ring
    simp only [stackSet, image_empty, union_empty, image_image]
    rw [image_congr k, image_id']
  · have k : ∀ v ∈ Ioo (-e) e, β ((v + 1) / 2) = v := by
      intro v hv
      rw [z₂ _ (by linarith [hv.1])]
      ring
    simp only [image_empty, union_empty, image_image]
    rw [image_congr k, image_id']

end RelKauffmanCylinder

end Skein
