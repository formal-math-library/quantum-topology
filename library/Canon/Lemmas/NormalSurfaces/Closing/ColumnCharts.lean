/-
The columns of a gluing as images of prisms.
-/
import Canon.Lemmas.NormalSurfaces.Closing.Cells
import Canon.Lemmas.NormalSurfaces.Closing.SignCover

/-!
# Charts of columns

In a finite gluing that reverses no edge the column along an edge is the image of finitely many
prisms, two parameters giving one point exactly when they give one point of the cylinder.  The
end of the column at the tail of the directed edge is one end of the cylinder, and its side is the
side of the cylinder.

## Main definitions and results

* `NormalSurfaces.columnEnd`, `NormalSurfaces.columnSide`: the ends and the sides.
* `NormalSurfaces.exists_columnChart`: the chart.

This file contains lemmas and auxiliary definitions only.
-/

open Equiv Function Set TetrahedralGluing
open scoped unitInterval

namespace NormalSurfaces

variable {τ : Type} (g : TetrahedralGluing τ)

/-- The points of the tetrahedra in the end of a column at the tail of a directed edge. -/
def columnEndPart (C : g.EndPair) : Set (Σ _ : τ, stdSimplex ℝ (Fin 4)) :=
  {q | ∃ i j, i ≠ j ∧ g.endPair (q.1, i, j) = C ∧ (q.2 : Fin 4 → ℝ) i = 3 / 4 ∧
    15 / 16 ≤ (q.2 : Fin 4 → ℝ) i + (q.2 : Fin 4 → ℝ) j}

/-- The end of a column at the tail. -/
def columnEnd (C : g.EndPair) : Set g.space :=
  glueImage g (columnEndPart g C)

/-- The points of the tetrahedra on the sides of the columns. -/
def columnSidePart : Set (Σ _ : τ, stdSimplex ℝ (Fin 4)) :=
  {q | ∃ i j, i ≠ j ∧ (q.2 : Fin 4 → ℝ) i + (q.2 : Fin 4 → ℝ) j = 15 / 16}

/-- The sides of the columns. -/
def columnSide : Set g.space :=
  glueImage g columnSidePart

/-- Glued points share the ends. -/
theorem glued_mem_columnEndPart {C : g.EndPair} :
    ∀ p ∈ columnEndPart g C, ∀ q, g.Glued p q → q ∈ columnEndPart g C := by
  rintro p ⟨i, j, hij, hC, hi, hs⟩ q h
  obtain ⟨a, ha, hq, -, hc⟩ := exists_face_of_glued g h
  have hj : (p.2 : Fin 4 → ℝ) j ≤ 3 / 4 := by
    obtain ⟨c, d, hic, hid, hjc, hjd, hcd, -⟩ := exists_others i j hij
    have hc0 : (0 : ℝ) ≤ (p.2 : Fin 4 → ℝ) c := p.2.2.1 c
    have hd0 : (0 : ℝ) ≤ (p.2 : Fin 4 → ℝ) d := p.2.2.1 d
    linarith [add_four_eq_one p.2 hij hic hid hjc hjd hcd]
  obtain ⟨hai, haj⟩ := ne_of_column hi.le hj hs ha
  refine ⟨g.vertexMap (p.1, a) i, g.vertexMap (p.1, a) j, fun e => hij ((Equiv.injective _) e),
    ?_, by rwa [hc], by rwa [hc, hc]⟩
  rw [← hq, g.endPair_map hai haj, hC]

/-- Glued points share the sides. -/
theorem glued_mem_columnSidePart :
    ∀ p ∈ (columnSidePart : Set (Σ _ : τ, stdSimplex ℝ (Fin 4))), ∀ q, g.Glued p q →
      q ∈ (columnSidePart : Set (Σ _ : τ, stdSimplex ℝ (Fin 4))) := by
  rintro p ⟨i, j, hij, hs⟩ q h
  obtain ⟨a, -, -, -, hc⟩ := exists_face_of_glued g h
  exact ⟨g.vertexMap (p.1, a) i, g.vertexMap (p.1, a) j, fun e => hij ((Equiv.injective _) e),
    by rwa [hc, hc]⟩

variable {g}

/-- Two corners with large coordinates in a prism are the ends of its edge. -/
theorem ends_of_wedgePoint {e : Perm (Fin 4)} {p : Wedge} {a b : Fin 4} (hab : a ≠ b)
    (ha : 1 / 16 < (wedgePoint e p : Fin 4 → ℝ) a) (hb : 1 / 16 < (wedgePoint e p : Fin 4 → ℝ) b) :
    a = e 1 ∧ b = e 3 ∨ a = e 3 ∧ b = e 1 := by
  obtain ⟨h0, h2, -, -, -⟩ := wedgePoint_bounds e p
  have key : ∀ {a}, 1 / 16 < (wedgePoint e p : Fin 4 → ℝ) a → a = e 1 ∨ a = e 3 := fun {a} ha => by
    obtain ⟨c, rfl⟩ := e.surjective a
    rcases (by decide : ∀ c : Fin 4, c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3) c with rfl | rfl | rfl | rfl
    · linarith
    · exact .inl rfl
    · linarith
    · exact .inr rfl
  rcases key ha with rfl | rfl <;> rcases key hb with rfl | rfl
  · exact absurd rfl hab
  · exact .inl ⟨rfl, rfl⟩
  · exact .inr ⟨rfl, rfl⟩
  · exact absurd rfl hab

/-- The directed edge of the labels of a column is the same. -/
theorem endPair_edgeEnds_label {μ : τ → ZMod 2} {hμ : IsSigning g μ} (c : EdgeColumn hμ) (j : ℕ) :
    g.endPair (edgeEnds (c.label j).1) = g.endPair (edgeEnds c.start.1) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [← ih, c.label_succ, edgeEnds, edgeEnds, coe_edgeWalk]
    simp only [Perm.mul_apply,
      swap_apply_of_ne_of_ne (show (1 : Fin 4) ≠ 0 by decide) (show (1 : Fin 4) ≠ 2 by decide),
      swap_apply_of_ne_of_ne (show (3 : Fin 4) ≠ 0 by decide) (show (3 : Fin 4) ≠ 2 by decide)]
    exact g.endPair_map ((c.label j).1.2.injective.ne (by decide))
      ((c.label j).1.2.injective.ne (by decide))

/-- The points of a column lie over the prisms of its labels. -/
private theorem exists_point_eq_of_mem_edgeColumn [Finite τ] {hμ : IsSigning (signCover g) Prod.snd}
    (c : EdgeColumn hμ) {L₀ : PositiveLabel (Prod.snd : τ × ZMod 2 → ZMod 2)}
    (hc : c = Quotient.mk _ L₀) {t : τ} {i j : Fin 4} (hL₀ : edgeEnds L₀.1 = ((t, 0), i, j))
    {x : g.space} (hx : x ∈ edgeColumn g (g.endPair (t, i, j))) :
    ∃ p : Fin c.length × Wedge, coverMap g (c.point p.1 p.2) = x := by
  obtain ⟨⟨u, y⟩, ⟨a, b, hab, hC, ha, hb, hs⟩, rfl⟩ := hx
  dsimp only at hC ha hb hs
  obtain ⟨d, hd⟩ := exists_lift_endPair (x := (t, i, j)) hC.symm 0
  obtain ⟨c', m, hm, p, hp⟩ := exists_columnPoint hμ (u, d) y hab ha hb (by linarith)
  obtain ⟨L₁, hcyc, hL₁⟩ := exists_sameCycle_of_endPair_eq hμ (L := L₀)
    (b := ((u, d), a, b)) (by rw [hL₀]; exact hd.symm)
  obtain ⟨hu, hy⟩ := Sigma.mk.inj_iff.1 hp
  have hy' := eq_of_heq hy
  have hends : edgeEnds (c'.label m).1 = edgeEnds L₁.1 ∨
      edgeEnds (rimFlip (fun _ => none) (c'.label m)).1 = edgeEnds L₁.1 := by
    rw [edgeEnds_rimFlip, hL₁]
    simp only [edgeEnds, hu, Prod.mk.injEq, true_and]
    rcases ends_of_wedgePoint (e := (c'.label m).1.2) (p := p) hab
      (by rw [hy']; linarith) (by rw [hy']; linarith) with ⟨e1, e2⟩ | ⟨e1, e2⟩
    · exact .inl ⟨e1.symm, e2.symm⟩
    · exact .inr ⟨e1.symm, e2.symm⟩
  have hcm : (edgeWalk hμ).SameCycle c'.start (c'.label m) :=
    ⟨m, by rw [zpow_natCast, Perm.coe_pow]; rfl⟩
  obtain rfl : c' = c := by
    rw [← Quotient.out_eq c', hc]
    refine Quotient.sound ?_
    rcases hends with h | h
    · exact .inl (hcm.trans (eq_of_edgeEnds_eq h ▸ hcyc.symm))
    · exact .inr ((sameCycle_rimFlip hμ hcm).trans (eq_of_edgeEnds_eq h ▸ hcyc.symm))
  exact ⟨(⟨m, hm⟩, p), congrArg (fun z => coverMap g (Quot.mk _ z)) hp⟩

/-- The prisms of the labels of a column overlap in the glued space only as they do in the
cylinder. -/
private theorem sectorPoint_eq_of_coverMap_eq [Finite τ] (hrev : g.HasNoReversedEdge)
    {hμ : IsSigning (signCover g) Prod.snd} (c : EdgeColumn hμ) {p q : Fin c.length × Wedge}
    (h : coverMap g (c.point p.1 p.2) = coverMap g (c.point q.1 q.2)) :
    sectorPoint c.length p.1 p.2 = sectorPoint c.length q.1 q.2 := by
  change _ = Quot.mk g.Glued ⟨(c.label q.1).1.1.1, wedgePoint (c.label q.1).1.2 q.2⟩ at h
  obtain ⟨b, hb⟩ := exists_lift_of_coverMap_eq h
  obtain ⟨m, hm, s, hs, heq⟩ := c.exists_labelPoint_of_mk_eq p.1.2 p.2 hb.symm
  obtain ⟨ht, hy⟩ := Sigma.mk.inj_iff.1 heq
  replace hy := eq_of_heq hy
  have hcyc : ∀ a, (edgeWalk hμ).SameCycle c.start (c.label a) := fun a =>
    ⟨a, by rw [zpow_natCast, Perm.coe_pow]; rfl⟩
  have hb' := wedgePoint_bounds (c.label q.1).1.2 q.2
  have hLM : c.label m = c.label q.1 := by
    refine eq_of_sameCycle_signCover hrev ((hcyc m).symm.trans (hcyc q.1))
      (congrArg Prod.fst ht :) ?_
    rcases ends_of_wedgePoint (e := (c.label m).1.2) (p := s)
      (a := (c.label q.1).1.2 1) (b := (c.label q.1).1.2 3)
      ((c.label q.1).1.2.injective.ne (by decide))
      (by rw [hy]; linarith [hb'.2.2.1.1]) (by rw [hy]; linarith [hb'.2.2.2.1.1])
      with ⟨e1, e2⟩ | ⟨e1, e2⟩
    · exact .inl ⟨e1.symm, e2.symm⟩
    · exact .inr ⟨e2.symm, e1.symm⟩
  obtain rfl : m = q.1 := iterate_injOn_Iio_minimalPeriod hm q.1.2 hLM
  obtain ⟨h1, h2, h3⟩ := eq_of_wedgePoint_eq hy
  rw [← hs]
  refine Prod.ext ?_ (congrArg Subtype.val h2)
  simp only [sectorPoint, h1]
  rcases h3 with h3 | h3
  · rw [h1] at h3; simp [h3]
  · rw [h3]

/-- The side of a column in the coordinates of a prism. -/
private theorem wedgePoint_mem_columnSidePart_iff (t : τ) (e : Perm (Fin 4)) (p : Wedge) :
    (⟨t, wedgePoint e p⟩ : Σ _ : τ, stdSimplex ℝ (Fin 4)) ∈ columnSidePart ↔ (p.1 : ℝ) = 1 := by
  obtain ⟨h0, h2, ⟨h1', h1⟩, ⟨h3', h3⟩, hsum⟩ := wedgePoint_bounds e p
  have htot := Equiv.sum_comp e (wedgePoint e p : Fin 4 → ℝ)
  rw [Fin.sum_univ_four, stdSimplex.sum_eq_one] at htot
  have hne : e 1 ≠ e 3 :=
    e.injective.ne (by decide)
  refine ⟨fun ⟨a, b, hab, hs⟩ => ?_, fun hr => ⟨_, _, hne, by linarith⟩⟩
  dsimp only at hs
  have hle : ∀ a, (wedgePoint e p : Fin 4 → ℝ) a ≤ 3 / 4 := fun a => by
    obtain ⟨d, rfl⟩ := e.surjective a
    rcases (by decide : ∀ d : Fin 4, d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3) d with
      rfl | rfl | rfl | rfl <;> linarith
  rcases ends_of_wedgePoint (e := e) (p := p) hab
    (by linarith [hle b]) (by linarith [hle a]) with
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> linarith

open Classical in
/-- The ends of a column in the coordinates of a prism. -/
private theorem wedgePoint_mem_columnEndPart_iff {t : τ} {e : Perm (Fin 4)} {C₀ C : g.EndPair}
    (hlab : g.endPair (t, e 1, e 3) = C₀) (hrev' : C₀ ≠ g.reverse C₀)
    (hC₀ : C = C₀ ∨ C = g.reverse C₀) (p : Wedge) :
    (⟨t, wedgePoint e p⟩ : Σ _ : τ, stdSimplex ℝ (Fin 4)) ∈ columnEndPart g C ↔
      p.2.2 = if C = C₀ then ⟨-1, by norm_num⟩ else ⟨1, by norm_num⟩ := by
  have hlab' : g.endPair (t, e 3, e 1) = g.reverse C₀ := congrArg g.reverse hlab
  obtain ⟨h0, h2, ⟨h1', h1⟩, ⟨h3', h3⟩, hsum⟩ := wedgePoint_bounds e p
  have htot := Equiv.sum_comp e (wedgePoint e p : Fin 4 → ℝ)
  rw [Fin.sum_univ_four, stdSimplex.sum_eq_one] at htot
  have hne : e 1 ≠ e 3 :=
    e.injective.ne (by decide)
  have hlr : (0 : ℝ) < 1 / 4 + (p.1 : ℝ) / 32 := by linarith [p.1.2.1]
  have e1 : (wedgePoint e p : Fin 4 → ℝ) (e 1) = 3 / 4 ↔
      (p.2.2 : ℝ) = -1 := by
    rw [wedgePoint_apply_one]
    constructor <;> intro h <;> nlinarith
  have e3 : (wedgePoint e p : Fin 4 → ℝ) (e 3) = 3 / 4 ↔
      (p.2.2 : ℝ) = 1 := by
    rw [wedgePoint_apply_three]
    constructor <;> intro h <;> nlinarith
  constructor
  · rintro ⟨a, b, hab, hC, ha, hs⟩
    dsimp only at hC ha hs
    have hbig : 1 / 16 < (wedgePoint e p : Fin 4 → ℝ) b := by linarith
    rcases ends_of_wedgePoint (e := e) (p := p) hab (by linarith) hbig with
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [if_pos (hC.symm.trans hlab)]
      exact Subtype.ext (e1.1 ha)
    · rw [if_neg fun h => hrev' ((hC.trans h).symm.trans hlab')]
      exact Subtype.ext (e3.1 ha)
  · intro h
    rcases hC₀ with hC | hC
    · rw [if_pos hC] at h
      exact ⟨_, _, hne, hlab.trans hC.symm, e1.2 (congrArg Subtype.val h), by linarith
        [p.1.2.2]⟩
    · rw [if_neg fun e => hrev' (e.symm.trans hC)] at h
      exact ⟨_, _, hne.symm, hlab'.trans hC.symm,
        e3.2 (congrArg Subtype.val h), by linarith [p.1.2.2]⟩

/-- **The chart of a column.** -/
theorem exists_columnChart [Finite τ] (hrev : g.HasNoReversedEdge) (t : τ) {i j : Fin 4}
    (hij : i ≠ j) :
    ∃ (k : ℕ) (G : Fin k × Wedge → g.space) (l₀ : Icc (-1 : ℝ) 1), 0 < k ∧
      ((l₀ : ℝ) = -1 ∨ (l₀ : ℝ) = 1) ∧ Continuous G ∧
      range G = edgeColumn g (g.endPair (t, i, j)) ∧
      (∀ p q, G p = G q ↔ sectorPoint k p.1 p.2 = sectorPoint k q.1 q.2) ∧
      (∀ p, G p ∈ columnSide g ↔ (p.2.1 : ℝ) = 1) ∧
      (∀ p, G p ∈ columnEnd g (g.endPair (t, i, j)) ↔ p.2.2.2 = l₀) ∧
      ∀ p, G p ∈ columnEnd g (g.endPair (t, i, j)) ∪
          columnEnd g (g.reverse (g.endPair (t, i, j))) ↔
        ((p.2.2.2 : ℝ) = -1 ∨ (p.2.2.2 : ℝ) = 1) := by
  classical
  set hμ := isSigning_signCover g with hμdef
  obtain ⟨L₀, hL₀⟩ := exists_positiveLabel (μ := (Prod.snd : τ × ZMod 2 → ZMod 2)) (t, 0) hij
  set c : EdgeColumn hμ := Quotient.mk _ L₀ with hc
  let G : Fin c.length × Wedge → g.space := fun p => coverMap g (c.point p.1 p.2)
  -- the directed edge read below
  let C₀ : g.EndPair :=
    g.endPair (c.start.1.1.1, c.start.1.2 1, c.start.1.2 3)
  have hlab : ∀ m, g.endPair ((c.label m).1.1.1, (c.label m).1.2 1, (c.label m).1.2 3) = C₀ :=
    fun m => endPair_eq_of_signCover (endPair_edgeEnds_label c m)
  have hC₀ : g.endPair (t, i, j) = C₀ ∨ g.endPair (t, i, j) = g.reverse C₀ := by
    simp only [edgeEnds, Prod.mk.injEq] at hL₀
    rcases Quotient.exact (s := rimSetoid (fun _ => none) hμ)
        ((Quotient.out_eq c).trans hc) with h | h
    · obtain ⟨m, hm⟩ := h.exists_nat_pow_eq
      refine .inl (Eq.trans ?_ (hlab m))
      rw [EdgeColumn.label, ← Perm.coe_pow]
      simp only [EdgeColumn.start] at hm ⊢
      rw [hm, hL₀.1, hL₀.2.1, hL₀.2.2]
    · obtain ⟨m, hm⟩ := (sameCycle_rimFlip hμ h).exists_nat_pow_eq
      rw [rimFlip_rimFlip] at hm
      have := hlab m
      rw [EdgeColumn.label, ← Perm.coe_pow] at this
      simp only [EdgeColumn.start] at hm this ⊢
      rw [hm] at this
      simp [coe_rimFlip_none, swap_apply_of_ne_of_ne, hL₀.1, hL₀.2.1, hL₀.2.2] at this
      exact .inr (congrArg g.reverse this)
  have hlab' : ∀ m, g.endPair ((c.label m).1.1.1, (c.label m).1.2 3, (c.label m).1.2 1) =
      g.reverse C₀ := fun m => congrArg g.reverse (hlab m)
  have hG : ∀ p, G p = Quot.mk g.Glued
      ⟨(c.label p.1).1.1.1, wedgePoint (c.label p.1).1.2 p.2⟩ := fun p => rfl
  refine ⟨c.length, G, if g.endPair (t, i, j) = C₀ then ⟨-1, by norm_num⟩ else ⟨1, by norm_num⟩,
    c.length_pos, by split_ifs <;> simp, ?_, ?_, fun p q => ?_, fun p => ?_, fun p => ?_,
    fun p => ?_⟩
  · refine continuous_prod_of_discrete_left.2 fun m => (continuous_coverMap g).comp ?_
    exact continuous_quot_mk.comp
      ((@continuous_sigmaMk (τ × ZMod 2) (fun _ => stdSimplex ℝ (Fin 4)) _
        (c.label m).1.1).comp (continuous_wedgePoint (c.label m).1.2))
  · refine Subset.antisymm ?_ ?_
    · rintro _ ⟨p, rfl⟩
      obtain ⟨h0, h2, ⟨-, h1⟩, ⟨-, h3⟩, hsum⟩ := wedgePoint_bounds (c.label p.1).1.2 p.2
      have htot := Equiv.sum_comp (c.label p.1).1.2 (wedgePoint (c.label p.1).1.2 p.2 : Fin 4 → ℝ)
      rw [Fin.sum_univ_four, stdSimplex.sum_eq_one] at htot
      have hne : (c.label p.1).1.2 1 ≠ (c.label p.1).1.2 3 :=
        (c.label p.1).1.2.injective.ne (by decide)
      rw [hG]
      rcases hC₀ with h | h
      · exact ⟨_, ⟨_, _, hne, (hlab p.1).trans h.symm, h1, h3,
          by linarith [p.2.1.2.2]⟩, rfl⟩
      · exact ⟨_, ⟨_, _, hne.symm, (hlab' p.1).trans h.symm, h3, h1,
          by linarith [p.2.1.2.2]⟩, rfl⟩
    · exact fun x hx => exists_point_eq_of_mem_edgeColumn c hc hL₀ hx
  · exact ⟨sectorPoint_eq_of_coverMap_eq hrev c, fun h =>
      congrArg (coverMap g) (c.point_eq_of_sectorPoint_eq p.1.2 q.1.2 h)⟩
  · rw [hG, columnSide, mk_mem_glueImage_iff g (glued_mem_columnSidePart g)]
    exact wedgePoint_mem_columnSidePart_iff _ _ _
  all_goals have hrev' : C₀ ≠ g.reverse C₀ := hrev _ _ _ (c.start.1.2.injective.ne (by decide))
  · rw [hG, columnEnd, mk_mem_glueImage_iff g (glued_mem_columnEndPart g)]
    exact wedgePoint_mem_columnEndPart_iff (hlab p.1) hrev' hC₀ p.2
  · have hC₁ : g.reverse (g.endPair (t, i, j)) = C₀ ∨
        g.reverse (g.endPair (t, i, j)) = g.reverse C₀ :=
      hC₀.symm.imp (fun h => (congrArg g.reverse h).trans rfl) (congrArg g.reverse)
    rw [hG, mem_union, columnEnd, columnEnd, mk_mem_glueImage_iff g (glued_mem_columnEndPart g),
      mk_mem_glueImage_iff g (glued_mem_columnEndPart g),
      wedgePoint_mem_columnEndPart_iff (hlab p.1) hrev' hC₀,
      wedgePoint_mem_columnEndPart_iff (hlab p.1) hrev' hC₁]
    rcases hC₀ with h | h
    · rw [if_pos h, if_neg (by rw [h]; exact hrev'.symm), Subtype.ext_iff, Subtype.ext_iff]
    · rw [if_neg (by rw [h]; exact hrev'.symm), if_pos (by rw [h]; rfl), Subtype.ext_iff,
        Subtype.ext_iff, or_comm]

end NormalSurfaces
