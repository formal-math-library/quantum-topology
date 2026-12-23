/-
Link diagrams on a surface: the second Reidemeister move inside a graph picture.
-/
import Canon.Lemmas.Analysis.SteepInverse
import Canon.Lemmas.SurfaceDiagram.GraphSurgery
import Canon.Lemmas.SurfaceDiagram.GraphBigon

/-!
# The second Reidemeister move inside a graph picture

In a window of smooth plane coordinates let a link diagram be a graph picture of finitely many
graphs, two of which form a bigon in a box of the window that the other graphs avoid, the same
strand being over at both crossings.  Then the diagram has the class, in
`Skein.LoopSkein T R A B`, of a diagram with the same graph picture except that the second of
the two graphs is replaced in the box by a graph which does not meet the first:
`Skein.LoopSkein.exists_mk_eq_of_bigon`.

The new diagram is given by graph surgery
(`Skein.SurfaceDiagram.IsGraphPicture.exists_of_forall_ne`); in the box both diagrams are
pictures of two graphs, to which the second Reidemeister move for two graphs in a window
(`Skein.LoopSkein.mk_eq_of_graphs`) applies.

A form without a box, for a strand which crosses an arc twice on one side of the first axis of
the window: `Skein.LoopSkein.exists_mk_eq_of_strand_of_arc` pulls the strand off the arc, into
the strip between the arc and the axis.
-/

open scoped Manifold ContDiff Topology
open Set

noncomputable section

namespace Skein

open SurfaceDiagram

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]
  [IsManifold (𝓡∂ 2) ∞ F] {B : Set F} {T : Set F → Prop} (R : Type*) [CommRing R] (A : Rˣ)

/-- **The second Reidemeister move inside a graph picture.**  Let `D` be a graph picture of the
graphs `f l` in a window of a smooth chart.  Let a closed box of the open window be such that
over its range the graphs `f i` and `f j`, `i < j`, run strictly inside the heights of the box
and all other graphs outside these heights; over the range of the box the two graphs meet
exactly over `x₁ < x₂`, transversally, with opposite signs `d` and `-d` (the same strand is
over at both crossings).  Let `g` be a smooth function which over the range of the box runs
strictly inside its heights and does not meet `f i`, and which is `f j` outside a smaller range.
Then there is a link diagram with the class of `D` which is the graph picture of the graphs
`f l`, `l ≠ j`, and `g` in the place of `f j`, with the same signs, and agrees with `D` outside
the open box. -/
theorem LoopSkein.exists_mk_eq_of_bigon [T2Space F] (hB : B ⊆ (𝓡∂ 2).boundary F)
    (hT : ∀ C, Surface.BoundsSmoothDisk C → T C)
    {e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2))} (he : IsSmoothChart (𝓡 2) e)
    {z₀ : EuclideanSpace ℝ (Fin 2)} {r₁ r₂ : ℝ}
    (hW : {z | |z 0 - z₀ 0| ≤ r₁ ∧ |z 1 - z₀ 1| ≤ r₂} ⊆ e.target) {n : ℕ}
    {f : Fin n → ℝ → ℝ} {δ : Fin n → Fin n → ℝ → ℝ} {D : SurfaceDiagram B}
    (hD : IsGraphPicture e z₀ r₁ r₂ f δ D) {i j : Fin n} (hij : i < j)
    {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g)
    {w₀ : EuclideanSpace ℝ (Fin 2)} {ρ₁ ρ₂ ρ₁' : ℝ} (hρ₁ : ρ₁' < ρ₁)
    (hsub : ∀ z : EuclideanSpace ℝ (Fin 2), |z 0 - w₀ 0| ≤ ρ₁ → |z 1 - w₀ 1| ≤ ρ₂ →
      |z 0 - z₀ 0| < r₁ ∧ |z 1 - z₀ 1| < r₂)
    (hin : ∀ x, |x - w₀ 0| ≤ ρ₁ →
      |f i x - w₀ 1| < ρ₂ ∧ |f j x - w₀ 1| < ρ₂ ∧ |g x - w₀ 1| < ρ₂)
    (hout : ∀ l, l ≠ i → l ≠ j → ∀ x, |x - w₀ 0| ≤ ρ₁ → ρ₂ < |f l x - w₀ 1|)
    {x₁ x₂ : ℝ} (hx₁ : w₀ 0 - ρ₁ < x₁) (hx : x₁ < x₂) (hx₂ : x₂ < w₀ 0 + ρ₁)
    (hzero : ∀ x, |x - w₀ 0| ≤ ρ₁ → (f i x = f j x ↔ x = x₁ ∨ x = x₂))
    (hd₁ : deriv (f i) x₁ ≠ deriv (f j) x₁) (hd₂ : deriv (f i) x₂ ≠ deriv (f j) x₂)
    {d : ℝ} (hd : d = 1 ∨ d = -1) (hδ₁ : δ i j x₁ = d) (hδ₂ : δ i j x₂ = -d)
    (hgf : ∀ x, ρ₁' ≤ |x - w₀ 0| → g x = f j x)
    (hgi : ∀ x, |x - w₀ 0| ≤ ρ₁ → g x ≠ f i x) :
    ∃ D₁ : SurfaceDiagram B, LoopSkein.mk T R A D = LoopSkein.mk T R A D₁ ∧
      IsGraphPicture e z₀ r₁ r₂ (Function.update f j g) δ D₁ ∧ AgreeOff e w₀ ρ₁ ρ₂ D D₁ := by
  have hne : i ≠ j := ne_of_lt hij
  have hui : Function.update f j g i = f i := Function.update_of_ne hne g f
  have huj : Function.update f j g j = g := Function.update_self j g f
  have hul : ∀ l, l ≠ j → Function.update f j g l = f l := fun l hl =>
    Function.update_of_ne hl g f
  -- a uniform bound for the heights of the moving graph over the range of the box
  obtain ⟨w₁, hw₁, hw₁J⟩ := GraphField.exists_pos_le_of_isCompact
    (J := Icc (w₀ 0 - ρ₁) (w₀ 0 + ρ₁)) isCompact_Icc (a := fun x => ρ₂ - |f j x - w₀ 1|)
    (continuous_const.sub (((hD.contDiff j).continuous.sub continuous_const).abs)).continuousOn
    (fun x hx' => sub_pos.2 (hin x (abs_le.2 ⟨by linarith [hx'.1], by linarith [hx'.2]⟩)).2.1)
  obtain ⟨w₂, hw₂, hw₂J⟩ := GraphField.exists_pos_le_of_isCompact
    (J := Icc (w₀ 0 - ρ₁) (w₀ 0 + ρ₁)) isCompact_Icc (a := fun x => ρ₂ - |g x - w₀ 1|)
    (continuous_const.sub ((hg.continuous.sub continuous_const).abs)).continuousOn
    (fun x hx' => sub_pos.2 (hin x (abs_le.2 ⟨by linarith [hx'.1], by linarith [hx'.2]⟩)).2.2)
  have hbound : ∀ x, |x - w₀ 0| ≤ ρ₁ →
      |f j x - w₀ 1| ≤ ρ₂ - min w₁ w₂ ∧ |g x - w₀ 1| ≤ ρ₂ - min w₁ w₂ := by
    intro x hx'
    have hxJ : x ∈ Icc (w₀ 0 - ρ₁) (w₀ 0 + ρ₁) :=
      ⟨by linarith [(abs_le.1 hx').1], by linarith [(abs_le.1 hx').2]⟩
    have h1 : w₁ ≤ ρ₂ - |f j x - w₀ 1| := hw₁J x hxJ
    have h2 : w₂ ≤ ρ₂ - |g x - w₀ 1| := hw₂J x hxJ
    have h3 : min w₁ w₂ ≤ w₁ := min_le_left _ _
    have h4 : min w₁ w₂ ≤ w₂ := min_le_right _ _
    exact ⟨by linarith, by linarith⟩
  -- the new diagram
  obtain ⟨D₁, hP₁, hoff⟩ := hD.exists_of_forall_ne he hW (g := Function.update f j g)
    (w₀ := w₀) (ρ₁ := ρ₁) (ρ₂ := ρ₂) (ρ₁' := ρ₁') (ρ₂' := ρ₂ - min w₁ w₂)
    (fun l => by
      by_cases hl : l = j
      · subst hl
        rw [huj]
        exact hg
      · rw [hul l hl]
        exact hD.contDiff l)
    (fun l x hx' => by
      by_cases hl : l = j
      · subst hl
        rw [huj]
        by_cases hxb : |x - w₀ 0| ≤ ρ₁
        · have h1 := hsub !₂[x, g x] (by simpa using hxb) (by simpa using (hin x hxb).2.2.le)
          simpa using h1.2
        · rw [hgf x (hρ₁.le.trans (not_le.1 hxb).le)]
          exact hD.abs_sub_lt l x hx'
      · rw [hul l hl]
        exact hD.abs_sub_lt l x hx')
    hρ₁ (sub_lt_self _ (lt_min hw₁ hw₂)) hsub
    (fun l x _ => by
      by_cases hl : l = j
      · subst hl
        rw [huj]
        by_cases hxb : ρ₁' ≤ |x - w₀ 0|
        · exact Or.inl (hgf x hxb)
        · have hxb' : |x - w₀ 0| ≤ ρ₁ := (not_le.1 hxb).le.trans hρ₁.le
          exact Or.inr ⟨(not_le.1 hxb).le, (hbound x hxb').1, (hbound x hxb').2⟩
      · exact Or.inl (by rw [hul l hl]))
    (fun l l' hll' x hxb hlx => by
      by_cases hl : l = j
      · subst hl
        rw [huj] at hlx ⊢
        rw [hul l' (Ne.symm hll')]
        by_cases hl' : l' = i
        · subst hl'
          exact hgi x hxb
        · intro h
          have h1 := hout l' hl' (Ne.symm hll') x hxb
          rw [← h] at h1
          exact absurd hlx (not_le.2 h1)
      · rw [hul l hl] at hlx ⊢
        have hli : l = i := by
          by_contra hli
          exact absurd hlx (not_le.2 (hout l hli hl x hxb))
        subst hli
        by_cases hl' : l' = j
        · subst hl'
          rw [huj]
          exact (hgi x hxb).symm
        · rw [hul l' hl']
          intro h
          have h1 := hout l' (Ne.symm hll') hl' x hxb
          rw [← h] at h1
          exact absurd (hin x hxb).1 (not_lt.2 h1.le))
  refine ⟨D₁, ?_, hP₁, hoff⟩
  -- in the box both diagrams are pictures of two graphs
  have hι : StrictMono ![i, j] := by
    intro k l hkl
    fin_cases k <;> fin_cases l <;> simp at hkl ⊢
    exact hij
  have hk : ∀ l, (∀ k : Fin 2, ![i, j] k ≠ l) → l ≠ i ∧ l ≠ j := fun l h =>
    ⟨fun hl => h 0 hl.symm, fun hl => h 1 hl.symm⟩
  have hR := hD.restrict hsub hι
    (Fin.forall_fin_two.2 ⟨fun x hx' => (hin x hx').1, fun x hx' => (hin x hx').2.1⟩)
    (fun l h x hx' => hout l (hk l h).1 (hk l h).2 x hx')
  have hR₁ := hP₁.restrict hsub hι
    (Fin.forall_fin_two.2 ⟨fun x hx' => by
        show |Function.update f j g i x - w₀ 1| < ρ₂
        rw [hui]
        exact (hin x hx').1, fun x hx' => by
        show |Function.update f j g j x - w₀ 1| < ρ₂
        rw [huj]
        exact (hin x hx').2.2⟩)
    (fun l h x hx' => by
      rw [hul l (hk l h).2]
      exact hout l (hk l h).1 (hk l h).2 x hx')
  have hx₁b : |x₁ - w₀ 0| ≤ ρ₁ := abs_le.2 ⟨by linarith, by linarith⟩
  have hx₂b : |x₂ - w₀ 0| ≤ ρ₁ := abs_le.2 ⟨by linarith, by linarith⟩
  have hx₁W : |x₁ - z₀ 0| < r₁ := by
    have h1 := hsub !₂[x₁, f i x₁] (by simpa using hx₁b) (by simpa using (hin x₁ hx₁b).1.le)
    simpa using h1.1
  have hx₂W : |x₂ - z₀ 0| < r₁ := by
    have h1 := hsub !₂[x₂, f i x₂] (by simpa using hx₂b) (by simpa using (hin x₂ hx₂b).1.le)
    simpa using h1.1
  refine LoopSkein.mk_eq_of_graphs R A hB hT he
    (fun z hz => hW ⟨(hsub z hz.1 hz.2).1.le, (hsub z hz.1 hz.2).2.le⟩) (hD.contDiff i)
    (hD.contDiff j) (hD.contDiff i) hg (fun x hx' => ⟨(hin x hx').1, (hin x hx').2.1⟩)
    (fun x hx' => ⟨(hin x hx').1, (hin x hx').2.2⟩)
    (fun q hq h0 h1 => by
      rw [hR.mem_iff q hq h0 h1, Fin.exists_fin_two]
      rfl)
    (fun q hq h0 h1 => by
      rw [hR₁.mem_iff q hq h0 h1, Fin.exists_fin_two]
      show e q 1 = Function.update f j g i (e q 0) ∨ e q 1 = Function.update f j g j (e q 0) ↔ _
      rw [hui, huj])
    hx₁ hx hx₂ hzero hd₁ hd₂ (fun x hx' => (hgi x hx').symm) hρ₁
    (fun x h1 _ => ⟨rfl, (hgf x h1).symm⟩) hd ?_ ?_ (fun q hq => hoff.symm q hq)
  · have h1 := hD.mark_eq i j hij x₁ hx₁W ((hzero x₁ hx₁b).2 (Or.inl rfl))
    rw [hδ₁] at h1
    exact h1
  · have h1 := hD.mark_eq i j hij x₂ hx₂W ((hzero x₂ hx₂b).2 (Or.inr rfl))
    rw [hδ₂] at h1
    refine h1.trans (congrArg _ (funext fun q => propext ?_))
    rw [neg_mul, neg_pos]

/-- **A strand pulled off an arc on one side of the axis.**  In a window centred at the origin
let `D` be a graph picture in which, over `[xl, xh]` strictly inside the window, the `i`-th and
the `j`-th graph lie on the side `σ` of the axis (`0 < σ * y`) and all other graphs strictly on
the other side, the two meet exactly over `x₁ < x₂` (transversally, with opposite signs), and
the `j`-th graph is between the axis and the `i`-th one over the rest of `[xl, xh]`.  Then the
`j`-th graph can be replaced by a graph `g` which agrees with it outside `(xl, xh)` and lies
strictly between the axis and the `i`-th graph over `[xl, xh]`, without changing the class, nor
the diagram outside the window. -/
theorem LoopSkein.exists_mk_eq_of_strand_of_arc [T2Space F] (hB : B ⊆ (𝓡∂ 2).boundary F)
    (hT : ∀ C, Surface.BoundsSmoothDisk C → T C)
    {e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2))} (he : IsSmoothChart (𝓡 2) e)
    {r₁ r₂ : ℝ}
    (hW : {z | |z 0 - (0 : EuclideanSpace ℝ (Fin 2)) 0| ≤ r₁ ∧
      |z 1 - (0 : EuclideanSpace ℝ (Fin 2)) 1| ≤ r₂} ⊆ e.target) {n : ℕ}
    {f : Fin n → ℝ → ℝ} {δ : Fin n → Fin n → ℝ → ℝ} {D : SurfaceDiagram B}
    (hD : IsGraphPicture e 0 r₁ r₂ f δ D) {i j : Fin n} (hij : i < j)
    {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) {xl x₁ x₂ xh : ℝ} (hxl : -r₁ < xl) (hx₁ : xl < x₁)
    (hx : x₁ < x₂) (hx₂ : x₂ < xh) (hxh : xh < r₁)
    (hpos : ∀ x ∈ Icc xl xh, 0 < σ * f i x ∧ 0 < σ * f j x)
    (hout : ∀ l, l ≠ i → l ≠ j → ∀ x ∈ Icc xl xh, σ * f l x < 0)
    (hzero : ∀ x ∈ Icc xl xh, (f i x = f j x ↔ x = x₁ ∨ x = x₂))
    (hend : ∀ x ∈ Icc xl xh, x < x₁ ∨ x₂ < x → σ * f j x < σ * f i x)
    (hd₁ : deriv (f i) x₁ ≠ deriv (f j) x₁) (hd₂ : deriv (f i) x₂ ≠ deriv (f j) x₂)
    {d : ℝ} (hd : d = 1 ∨ d = -1) (hδ₁ : δ i j x₁ = d) (hδ₂ : δ i j x₂ = -d) :
    ∃ (g : ℝ → ℝ) (E : SurfaceDiagram B), ContDiff ℝ ∞ g ∧ (∀ x, x ≤ xl → g x = f j x) ∧
      (∀ x, xh ≤ x → g x = f j x) ∧
      (∀ x ∈ Icc xl xh, 0 < σ * g x ∧ σ * g x < σ * f i x) ∧
      LoopSkein.mk T R A D = LoopSkein.mk T R A E ∧
      IsGraphPicture e 0 r₁ r₂ (Function.update f j g) δ E ∧ AgreeOff e 0 r₁ r₂ D E := by
  have hσσ : σ * σ = 1 := by rcases hσ with rfl | rfl <;> norm_num
  have habsσ : ∀ y : ℝ, |σ * y| = |y| := fun y => by
    rcases hσ with rfl | rfl <;> simp
  have hsubσ : ∀ y c : ℝ, |y - σ * c| = |σ * y - c| := fun y c => by
    rw [← habsσ (y - σ * c), mul_sub, ← mul_assoc, hσσ, one_mul]
  -- the margin near the two ends of the range
  obtain ⟨ε, hε0, hε1, hε2⟩ : ∃ ε : ℝ, 0 < ε ∧ 3 * ε ≤ x₁ - xl ∧ 3 * ε ≤ xh - x₂ :=
    ⟨min (x₁ - xl) (xh - x₂) / 3, div_pos (lt_min (sub_pos.2 hx₁) (sub_pos.2 hx₂)) three_pos,
      by linarith [min_le_left (x₁ - xl) (xh - x₂)],
      by linarith [min_le_right (x₁ - xl) (xh - x₂)]⟩
  -- the pulled strand, reflected to the upper side
  obtain ⟨g₀, hg₀, hg₀a, hg₀b, hg₀m⟩ := MonotoneInterpolation.exists_contDiff_between
    (lo := fun _ => 0) (hi := fun x => σ * f i x) (φ := fun x => σ * f j x)
    contDiff_const (contDiff_const.mul (hD.contDiff i)) (contDiff_const.mul (hD.contDiff j))
    (a := xl + ε) (a' := xl + 2 * ε) (b' := xh - 2 * ε) (b := xh - ε) (by linarith)
    (by linarith)
    (fun x hx' => (hpos x ⟨by linarith [hx'.1], by linarith [hx'.2]⟩).1)
    (fun x hx' => ⟨(hpos x ⟨by linarith [hx'.1], by linarith [hx'.2]⟩).2,
      hend x ⟨by linarith [hx'.1], by linarith [hx'.2]⟩ (Or.inl (by linarith [hx'.2]))⟩)
    (fun x hx' => ⟨(hpos x ⟨by linarith [hx'.1], by linarith [hx'.2]⟩).2,
      hend x ⟨by linarith [hx'.1], by linarith [hx'.2]⟩ (Or.inr (by linarith [hx'.1]))⟩)
  have hgσ : ∀ x, σ * (σ * g₀ x) = g₀ x := fun x => by rw [← mul_assoc, hσσ, one_mul]
  have hg : ContDiff ℝ ∞ fun x => σ * g₀ x := contDiff_const.mul hg₀
  have hgl : ∀ x, x ≤ xl + ε → σ * g₀ x = f j x := fun x hx' => by
    rw [hg₀a x hx', ← mul_assoc, hσσ, one_mul]
  have hgh : ∀ x, xh - ε ≤ x → σ * g₀ x = f j x := fun x hx' => by
    rw [hg₀b x hx', ← mul_assoc, hσσ, one_mul]
  have hgm : ∀ x ∈ Icc xl xh, 0 < g₀ x ∧ g₀ x < σ * f i x := by
    intro x hx'
    rcases le_or_gt x (xl + ε) with h1 | h1
    · rw [hg₀a x h1]
      exact ⟨(hpos x hx').2, hend x hx' (Or.inl (by linarith))⟩
    · rcases le_or_gt (xh - ε) x with h2 | h2
      · rw [hg₀b x h2]
        exact ⟨(hpos x hx').2, hend x hx' (Or.inr (by linarith))⟩
      · exact hg₀m x ⟨h1.le, h2.le⟩
  -- a height below that of the window which bounds the two graphs over the range
  have hwin : ∀ x ∈ Icc xl xh, |x - (0 : EuclideanSpace ℝ (Fin 2)) 0| ≤ r₁ := fun x hx' => by
    rw [PiLp.zero_apply, sub_zero]
    exact abs_le.2 ⟨by linarith [hx'.1], by linarith [hx'.2]⟩
  obtain ⟨w, hw, hwJ⟩ := GraphField.exists_pos_le_of_isCompact (J := Icc xl xh) isCompact_Icc
    (a := fun x => r₂ - |f i x|)
    (continuous_const.sub (hD.contDiff i).continuous.abs).continuousOn
    (fun x hx' => sub_pos.2 (by simpa using hD.abs_sub_lt i x (hwin x hx')))
  obtain ⟨w', hw', hwJ'⟩ := GraphField.exists_pos_le_of_isCompact (J := Icc xl xh) isCompact_Icc
    (a := fun x => r₂ - |f j x|)
    (continuous_const.sub (hD.contDiff j).continuous.abs).continuousOn
    (fun x hx' => sub_pos.2 (by simpa using hD.abs_sub_lt j x (hwin x hx')))
  obtain ⟨Rb, hRb, hRi, hRj⟩ : ∃ Rb : ℝ, Rb < r₂ ∧ (∀ x ∈ Icc xl xh, σ * f i x < Rb) ∧
      ∀ x ∈ Icc xl xh, σ * f j x < Rb := by
    refine ⟨r₂ - min w w' / 2, by linarith [lt_min hw hw'], fun x hx' => ?_, fun x hx' => ?_⟩
    · have h1 : w ≤ r₂ - |f i x| := hwJ x hx'
      have h2 := le_abs_self (σ * f i x)
      rw [habsσ] at h2
      linarith [min_le_left w w', lt_min hw hw']
    · have h1 : w' ≤ r₂ - |f j x| := hwJ' x hx'
      have h2 := le_abs_self (σ * f j x)
      rw [habsσ] at h2
      linarith [min_le_right w w', lt_min hw hw']
  have hRb0 : 0 < Rb :=
    (hpos xl ⟨le_rfl, by linarith⟩).1.trans (hRi xl ⟨le_rfl, by linarith⟩)
  have hmem : ∀ x : ℝ, |x - (xl + xh) / 2| ≤ (xh - xl) / 2 → x ∈ Icc xl xh := fun x hx' =>
    ⟨by linarith [(abs_le.1 hx').1], by linarith [(abs_le.1 hx').2]⟩
  have hbox : ∀ y : ℝ, 0 < σ * y → σ * y < Rb → |y - σ * (Rb / 2)| < Rb / 2 := fun y h1 h2 => by
    rw [hsubσ]
    exact abs_lt.2 ⟨by linarith, by linarith⟩
  have hsub : ∀ z : EuclideanSpace ℝ (Fin 2),
      |z 0 - (!₂[(xl + xh) / 2, σ * (Rb / 2)] : EuclideanSpace ℝ (Fin 2)) 0| ≤ (xh - xl) / 2 →
      |z 1 - (!₂[(xl + xh) / 2, σ * (Rb / 2)] : EuclideanSpace ℝ (Fin 2)) 1| ≤ Rb / 2 →
      |z 0 - (0 : EuclideanSpace ℝ (Fin 2)) 0| < r₁ ∧
        |z 1 - (0 : EuclideanSpace ℝ (Fin 2)) 1| < r₂ := by
    intro z h0 h1
    have h0' : |z 0 - (xl + xh) / 2| ≤ (xh - xl) / 2 := by simpa using h0
    have h1' : |z 1 - σ * (Rb / 2)| ≤ Rb / 2 := by simpa using h1
    rw [hsubσ] at h1'
    have h2 := hmem _ h0'
    refine ⟨?_, ?_⟩
    · rw [PiLp.zero_apply, sub_zero]
      exact abs_lt.2 ⟨by linarith [h2.1], by linarith [h2.2]⟩
    · rw [PiLp.zero_apply, sub_zero, ← habsσ]
      exact abs_lt.2 ⟨by linarith [(abs_le.1 h1').1], by linarith [(abs_le.1 h1').2]⟩
  obtain ⟨E, hmk, hE, hoff⟩ := LoopSkein.exists_mk_eq_of_bigon (T := T) R A hB hT he hW hD hij hg
    (w₀ := !₂[(xl + xh) / 2, σ * (Rb / 2)]) (ρ₁ := (xh - xl) / 2) (ρ₂ := Rb / 2)
    (ρ₁' := (xh - xl) / 2 - ε) (by linarith) hsub
    (fun x hx' => by
      have hx'' := hmem x (by simpa using hx')
      simp only [Matrix.cons_val_one, Matrix.cons_val_zero]
      refine ⟨hbox _ (hpos x hx'').1 (hRi x hx''), hbox _ (hpos x hx'').2 (hRj x hx''),
        hbox _ ?_ ?_⟩
      · rw [hgσ]
        exact (hgm x hx'').1
      · rw [hgσ]
        exact (hgm x hx'').2.trans (hRi x hx''))
    (fun l hli hlj x hx' => by
      have hx'' := hmem x (by simpa using hx')
      simp only [Matrix.cons_val_one, Matrix.cons_val_zero]
      rw [hsubσ]
      have h1 := hout l hli hlj x hx''
      have h2 : 0 < Rb := (hpos x hx'').1.trans (hRi x hx'')
      rw [abs_of_neg (by linarith)]
      linarith)
    (x₁ := x₁) (x₂ := x₂) (by simp; linarith) hx (by simp; linarith)
    (fun x hx' => hzero x (hmem x (by simpa using hx'))) hd₁ hd₂ hd hδ₁ hδ₂
    (fun x hx' => by
      have hx'' : (xh - xl) / 2 - ε ≤ |x - (xl + xh) / 2| := by simpa using hx'
      rcases le_abs'.1 hx'' with h | h
      · exact hgl x (by linarith)
      · exact hgh x (by linarith))
    (fun x hx' => by
      have hx'' := hmem x (by simpa using hx')
      intro h
      have h1 := (hgm x hx'').2
      rw [← h, hgσ] at h1
      exact lt_irrefl _ h1)
  refine ⟨fun x => σ * g₀ x, E, hg, fun x hx' => hgl x (by linarith), fun x hx' =>
    hgh x (by linarith), fun x hx' => ?_, hmk, hE, fun q hq => hoff q fun hqs hq' =>
      hq hqs (hsub (e q) hq'.1.le hq'.2.le)⟩
  rw [hgσ]
  exact hgm x hx'

end Skein
