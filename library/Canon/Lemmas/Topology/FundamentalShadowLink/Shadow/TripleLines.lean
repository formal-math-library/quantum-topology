/-
The triple lines of the polyhedron of a fundamental shadow link.
-/
import Canon.Lemmas.Topology.FundamentalShadowLink.Shadow.Cells
import Canon.Lemmas.Topology.FundamentalShadowLink.Shadow.CommonQuotient

/-!
# The triple lines of the polyhedron

On the segment from the centre of a tetrahedron to a corner three coordinates are equal and least.
The segments at the two ends of an edge of the graph form one triple line, an open interval.

## Main results

* `FundamentalShadowLink.exists_triple`: the triple lines and the edges of the graph.
-/

noncomputable section

open Set Topology Filter SimplePolyhedron

namespace FundamentalShadowLink

/-- The point with the coordinate `T` at the corner `i` and three equal ones. -/
def axisPoint (i : Fin 4) (T : ℝ) (k : Fin 4) : ℝ := if k = i then T else (1 - T) / 3

/-- The coordinate at the corner. -/
theorem axisPoint_same (i : Fin 4) (T : ℝ) : axisPoint i T i = T := if_pos rfl

/-- The other coordinates. -/
theorem axisPoint_of_ne {i k : Fin 4} (h : k ≠ i) (T : ℝ) : axisPoint i T k = (1 - T) / 3 :=
  if_neg h

/-- The points depend continuously on the coordinate. -/
theorem continuous_axisPoint (i : Fin 4) : Continuous (axisPoint i) := by
  refine continuous_pi fun k => ?_
  simp only [axisPoint]
  split_ifs
  exacts [continuous_id, (continuous_const.sub continuous_id).div_const 3]

/-- The segment from the centre to the corner lies in the polyhedron. -/
theorem axisPoint_mem {i : Fin 4} {T : ℝ} (h : 1 / 4 ≤ T) (h' : T ≤ 2 / 3) :
    axisPoint i T ∈ spread := by
  obtain ⟨j, k, hji, hki, hjk⟩ : ∃ j k, j ≠ i ∧ k ≠ i ∧ j ≠ k := by revert i; decide
  refine ⟨⟨fun l => ?_, ?_⟩, j, k, hjk, by rw [axisPoint_of_ne hji, axisPoint_of_ne hki],
    fun l => ?_⟩
  · rcases eq_or_ne l i with rfl | hl
    · rw [axisPoint_same]
      exact ⟨by linarith, h'⟩
    · rw [axisPoint_of_ne hl]
      constructor <;> linarith
  · rw [Fin.sum_univ_succAbove _ i, axisPoint_same,
      Finset.sum_congr rfl fun l _ => axisPoint_of_ne (i.succAbove_ne l) T]
    simp
    ring
  · rw [axisPoint_of_ne hji]
    rcases eq_or_ne l i with rfl | hl
    · rw [axisPoint_same]
      linarith
    · rw [axisPoint_of_ne hl]

/-- Away from the centre the corner and the coordinate are determined. -/
theorem axisPoint_inj {i j : Fin 4} {T T' : ℝ} (hT : 1 / 4 < T) (hT' : 1 / 4 < T')
    (h : axisPoint i T = axisPoint j T') : i = j ∧ T = T' := by
  have hi := congrFun h i
  rw [axisPoint_same] at hi
  rcases eq_or_ne i j with rfl | hij
  · exact ⟨rfl, hi.trans (axisPoint_same i T')⟩
  · rw [axisPoint_of_ne hij] at hi
    linarith

/-- Permuting the corners. -/
theorem axisPoint_comp_symm (i : Fin 4) (T : ℝ) (σ : Equiv.Perm (Fin 4)) :
    axisPoint i T ∘ σ.symm = axisPoint (σ i) T := by
  ext k
  simp only [axisPoint, Function.comp_apply, Equiv.symm_apply_eq]

variable {g : ℕ} {D : FundamentalShadowLink g}

/-- **Equal points of triple lines.** -/
theorem cell_axisPoint_eq_iff {v w : Fin g} {i j : Fin 4} {T T' : ℝ} (hT : 1 / 4 < T)
    (h : T ≤ 2 / 3) (hT' : 1 / 4 < T') (h' : T' ≤ 2 / 3) :
    D.cell v (axisPoint i T) = D.cell w (axisPoint j T') ↔
      ((v, i) = (w, j) ∧ T = T') ∨ (D.partner (v, i) = (w, j) ∧ T = 2 / 3 ∧ T' = 2 / 3) := by
  rw [cell_eq_cell_iff (axisPoint_mem hT.le h) (axisPoint_mem hT'.le h')]
  refine or_congr ⟨?_, ?_⟩ ⟨?_, ?_⟩
  · rintro ⟨rfl, h⟩
    obtain ⟨rfl, rfl⟩ := axisPoint_inj hT hT' h
    exact ⟨rfl, rfl⟩
  · rintro ⟨h, rfl⟩
    obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 h
    exact ⟨rfl, rfl⟩
  · rintro ⟨k, hk, hw, h⟩
    obtain rfl : k = i := by
      by_contra hki
      rw [axisPoint_of_ne hki] at hk
      linarith
    rw [axisPoint_same] at hk
    rw [axisPoint_comp_symm] at h
    obtain ⟨rfl, rfl⟩ := axisPoint_inj hT hT' h
    exact ⟨Prod.ext hw (D.gluing_apply (v, k)).symm, hk, hk⟩
  · rintro ⟨he, rfl, rfl⟩
    obtain ⟨h1, h2⟩ := Prod.ext_iff.1 he
    refine ⟨i, axisPoint_same i _, h1, ?_⟩
    rw [axisPoint_comp_symm, D.gluing_apply (v, i), h2]

/-- The points of the triple lines. -/
def triple (D : FundamentalShadowLink g) : Set D.polyhedron :=
  {x | ∃ v i T, 1 / 4 < T ∧ T ≤ 2 / 3 ∧ D.cell v (axisPoint i T) = x}

/-- The point at the place `t` of the triple line over an edge of the graph. -/
def triplePoint (e : D.ShadowEdge) (t : ℝ) : D.polyhedron :=
  if t ≤ 0 then D.cell e.1.1 (axisPoint e.1.2 (2 / 3 + 5 * t / 12))
  else D.cell (D.partner e.1).1 (axisPoint (D.partner e.1).2 (2 / 3 - 5 * t / 12))

/-- The point on the side of the second end. -/
theorem triplePoint_of_nonneg (e : D.ShadowEdge) {t : ℝ} (ht : 0 ≤ t) : triplePoint e t =
    D.cell (D.partner e.1).1 (axisPoint (D.partner e.1).2 (2 / 3 - 5 * t / 12)) := by
  rcases ht.eq_or_lt with rfl | ht
  · rw [triplePoint, if_pos le_rfl]
    exact (cell_axisPoint_eq_iff (by norm_num) (by norm_num) (by norm_num) (by norm_num)).2
      (Or.inr ⟨rfl, by norm_num, by norm_num⟩)
  · exact if_neg (not_le.2 ht)

/-- The point depends continuously on the place. -/
theorem continuousOn_triplePoint (e : D.ShadowEdge) :
    ContinuousOn (triplePoint e) (Icc (-1) 1) := by
  have h : Icc (-1 : ℝ) 1 = Icc (-1) 0 ∪ Icc 0 1 :=
    (Icc_union_Icc_eq_Icc (by norm_num) zero_le_one).symm
  rw [h]
  refine ContinuousOn.union_of_isClosed ?_ ?_ isClosed_Icc isClosed_Icc
  · refine ContinuousOn.congr (continuousOn_cell.comp (f := fun t : ℝ =>
      axisPoint e.1.2 (2 / 3 + 5 * t / 12)) ((continuous_axisPoint _).comp (by fun_prop)).continuousOn
        fun t ht => axisPoint_mem ?_ ?_) fun t ht => if_pos ht.2
    · linarith [ht.1]
    · linarith [ht.2]
  · refine ContinuousOn.congr (continuousOn_cell.comp (f := fun t : ℝ =>
      axisPoint (D.partner e.1).2 (2 / 3 - 5 * t / 12))
        ((continuous_axisPoint _).comp (by fun_prop)).continuousOn
          fun t ht => axisPoint_mem ?_ ?_) fun t ht => triplePoint_of_nonneg e ht.1
    · linarith [ht.2]
    · linarith [ht.1]

/-- Different places and edges have different points. -/
theorem triplePoint_inj {e f : D.ShadowEdge} {t u : ℝ} (ht : t ∈ Ioo (-1 : ℝ) 1)
    (hu : u ∈ Ioo (-1 : ℝ) 1) (h : triplePoint e t = triplePoint f u) : e = f ∧ t = u := by
  obtain ⟨ht1, ht2⟩ := ht
  obtain ⟨hu1, hu2⟩ := hu
  have hne (h' : D.partner e.1 = f.1) : False := by
    have h1 := e.2
    have h2 := f.2
    rw [h'] at h1
    rw [← h', D.partner_partner, h'] at h2
    exact lt_asymm h1 h2
  have hne' (h' : e.1 = D.partner f.1) : False := hne (by rw [h', D.partner_partner])
  rcases le_or_gt t 0 with ht | ht <;> rcases le_or_gt u 0 with hu | hu
  · rw [triplePoint, triplePoint, if_pos ht, if_pos hu] at h
    rcases (cell_axisPoint_eq_iff (by linarith) (by linarith) (by linarith) (by linarith)).1 h with
      ⟨h1, h2⟩ | ⟨h1, -⟩
    exacts [⟨Subtype.ext h1, by linarith⟩, (hne h1).elim]
  · rw [triplePoint, if_pos ht, triplePoint_of_nonneg f hu.le] at h
    rcases (cell_axisPoint_eq_iff (by linarith) (by linarith) (by linarith) (by linarith)).1 h with
      ⟨h1, -⟩ | ⟨-, -, h2⟩
    exacts [(hne' h1).elim, by linarith]
  · rw [triplePoint_of_nonneg e ht.le, triplePoint, if_pos hu] at h
    rcases (cell_axisPoint_eq_iff (by linarith) (by linarith) (by linarith) (by linarith)).1 h with
      ⟨h1, -⟩ | ⟨-, h2, -⟩
    exacts [(hne h1).elim, by linarith]
  · rw [triplePoint_of_nonneg e ht.le, triplePoint_of_nonneg f hu.le] at h
    rcases (cell_axisPoint_eq_iff (by linarith) (by linarith) (by linarith) (by linarith)).1 h with
      ⟨h1, h2⟩ | ⟨h1, -⟩
    · have h3 := congrArg D.partner h1
      rw [Prod.mk.eta, Prod.mk.eta, D.partner_partner, D.partner_partner] at h3
      exact ⟨Subtype.ext h3, by linarith⟩
    · rw [Prod.mk.eta, Prod.mk.eta, D.partner_partner] at h1
      exact (hne' h1).elim

variable (D)

/-- **The triple lines**, one over each edge of the graph. -/
theorem exists_triple : ∃ h : D.ShadowEdge × Ioo (-1 : ℝ) 1 ≃ₜ D.triple,
    ∀ e t, (h (e, t) : D.polyhedron) = triplePoint e t := by
  let π : D.ShadowEdge × Icc (-1 : ℝ) 1 → D.ShadowEdge × ℝ := fun k => (k.1, k.2)
  let ρ : D.ShadowEdge × Icc (-1 : ℝ) 1 → D.polyhedron := fun k => triplePoint k.1 k.2
  have hπ : Continuous π := continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)
  have hρ : Continuous ρ := continuous_prod_of_discrete_left.2 fun e =>
    continuousOn_iff_continuous_domRestrict.1 (continuousOn_triplePoint e)
  have key := exists_homeomorph_of_fibres (A' := univ ×ˢ Ioo (-1 : ℝ) 1) (B' := D.triple) hπ hρ
    ?_ ?_ ?_ ?_
  · obtain ⟨h, hh⟩ := key
    refine ⟨((Homeomorph.Set.prod univ (Ioo (-1 : ℝ) 1)).trans
      ((Homeomorph.Set.univ _).prodCongr (Homeomorph.refl _))).symm.trans h, fun e t => ?_⟩
    exact hh (e, ⟨t, t.2.1.le, t.2.2.le⟩) ⟨mem_univ _, t.2⟩
  · rintro ⟨e, t⟩ ⟨-, ht⟩
    exact ⟨(e, ⟨t, ht.1.le, ht.2.le⟩), rfl⟩
  · rintro _ ⟨v, i, T, hT, hT', rfl⟩
    rcases lt_trichotomy (toLex (v, i)) (toLex (D.partner (v, i))) with h | h | h
    · refine ⟨(⟨(v, i), h⟩, ⟨(T - 2 / 3) * 12 / 5, by constructor <;> linarith⟩), ?_⟩
      refine (if_pos (by linarith)).trans (congrArg (fun x => D.cell v (axisPoint i x)) ?_)
      ring
    · exact (D.partner_ne (v, i) (toLex.injective h).symm).elim
    · refine ⟨(⟨D.partner (v, i), by rwa [D.partner_partner]⟩,
        ⟨(2 / 3 - T) * 12 / 5, by constructor <;> linarith⟩), ?_⟩
      refine (triplePoint_of_nonneg _ (by linarith)).trans ?_
      simp only [D.partner_partner]
      refine congrArg (fun x => D.cell v (axisPoint i x)) ?_
      ring
  · rintro ⟨e, t, ht⟩
    constructor
    · rintro ⟨-, h1, h2⟩
      rcases le_or_gt t 0 with h | h
      · exact ⟨_, _, _, by linarith, by linarith, (if_pos h).symm⟩
      · exact ⟨_, _, _, by linarith, by linarith, (triplePoint_of_nonneg e h.le).symm⟩
    · rintro ⟨v, i, T, hT, hT', h⟩
      have hend (w : Fin g) (j : Fin 4) : D.cell v (axisPoint i T) ≠ D.cell w (axisPoint j (1 / 4)) :=
        fun h' => by
          have h1 (k : Fin 4) : axisPoint j (1 / 4) k = 1 / 4 := by
            simp only [axisPoint]
            split_ifs <;> norm_num
          rcases (cell_eq_cell_iff (axisPoint_mem hT.le hT')
            (axisPoint_mem le_rfl (by norm_num))).1 h' with ⟨-, h2⟩ | ⟨k, hk, -, h2⟩
          · have h3 := congrFun h2 i
            rw [h1, axisPoint_same] at h3
            linarith
          · have h3 := congrFun h2 (D.gluing (v, k) k)
            rw [h1, Function.comp_apply, Equiv.symm_apply_apply, hk] at h3
            norm_num at h3
      refine ⟨mem_univ _, lt_of_le_of_ne ht.1 fun h0 => ?_, lt_of_le_of_ne ht.2 fun h0 => ?_⟩
      · refine hend _ _ (h.trans ((if_pos (h0.symm.trans_le (by norm_num))).trans
          (congrArg (fun x => D.cell e.1.1 (axisPoint e.1.2 x)) ?_)))
        replace h0 : -1 = t := h0
        show 2 / 3 + 5 * t / 12 = 1 / 4
        linarith
      · refine hend _ _ (h.trans ((triplePoint_of_nonneg e (zero_le_one.trans_eq h0.symm)).trans
          (congrArg (fun x => D.cell (D.partner e.1).1 (axisPoint (D.partner e.1).2 x)) ?_)))
        replace h0 : t = 1 := h0
        show 2 / 3 - 5 * t / 12 = 1 / 4
        linarith
  · rintro ⟨e, t⟩ ⟨f, u⟩ ⟨-, ht⟩ ⟨-, hu⟩
    constructor
    · intro h
      obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h
      exact congrArg₂ triplePoint h1 h2
    · intro h
      obtain ⟨h1, h2⟩ := triplePoint_inj ht hu h
      exact Prod.ext h1 h2

end FundamentalShadowLink
