/-
The two smoothings of a crossing in column position present the two resolutions of the code.
-/
import Canon.Lemmas.Diagram.ColumnSurgery
import Canon.Lemmas.Skein.Kauffman.ColumnArcs
import Canon.Lemmas.Skein.Kauffman.ColumnBranches

/-!
# The smoothings of a crossing in column position

Let a link `K` of `ℝ³` have a regular projection `D` that is marked by a code `P`, and let `K` be
the standard cross over a square about a crossing `c` of `D`: in the chart `boxChart q₀ ε η` the
part of `K` over the square of half side `5/2` is the cross `crossArcs`.  Replacing the cross by
one of its two smoothings, `zeroArcs` or `inftyArcs`, gives a link `K'` whose projection presents
the resolution `P.resolve c β` of the code: `β = false`, the `A`-smoothing, for `zeroArcs`, and
`β = true`, the `B`-smoothing, for `inftyArcs`.

The proof assembles the packages of the column surgery: the four half branches of the crossing
over the open square of half side `9/4` (`exists_branches`), the two arcs of the smoothing over
that square (`exists_arcs`), the agreement of the two links outside the closed square of half side
`2` (`carrier_iff_of_column`) and the regular projection of the smoothed link
(`exists_isProjectionOf_of_column`) are the data of a `Diagram.PD.IsColumnSurgery`, and
`Diagram.PD.IsColumnSurgery.exists_presents` marks the projection of the smoothed link.  The
over strand of the cross is the first axis of the chart, so that the end `j` of the cross,
counted counterclockwise from an end of the over strand, is joined to the end `3 - j` by
`zeroArcs` and to the end `1 - j` by `inftyArcs`, as the `A`- and the `B`-smoothing of the code
join the darts.

## Main results

* `Diagram.PD.smooth_add_of_isOver`: the two smoothings of a crossing of a code, numbered from a
  dart of the overcrossing strand.
* `Skein.KauffmanSphere.exists_presents_resolve_of_column_aux`: one smoothing, with the
  resolution named.
* `Skein.KauffmanSphere.exists_presents_resolve_of_column_of_tan`: one smoothing that keeps the
  direction of the link, with the directions of the darts.
* `Skein.KauffmanSphere.exists_presents_resolve_of_column`: the two smoothings.
-/

open scoped Manifold ContDiff

open Set

namespace Diagram

namespace PD

/-- Around a crossing the labels alternate: if the dart `i₀` is on the overcrossing strand, then
the dart `i₀ + j` is on it exactly when `j` is even. -/
theorem isOver_add_of_isOver (P : PD) (c : P.Crossing) {i₀ : ZMod 4}
    (h : P.isOver (c, i₀) = true) (j : ZMod 4) :
    P.isOver (c, i₀ + j) = decide (j = 0 ∨ j = 2) := by
  have key : ∀ f : ZMod 4 → Bool, (∀ j, f (j + 1) = !f j) →
      ∀ i j, f i = true → f (i + j) = decide (j = 0 ∨ j = 2) := by decide
  exact key (fun j => P.isOver (c, j)) (P.isOver_rot c) i₀ j h

/-- The smoothing of a crossing in terms of a dart `i₀` of its overcrossing strand: the
`A`-smoothing joins the dart `i₀ + j` to the dart `i₀ + (3 - j)`, and the `B`-smoothing joins it
to the dart `i₀ + (1 - j)`. -/
theorem smooth_add_of_isOver (P : PD) (c : P.Crossing) {i₀ : ZMod 4}
    (h : P.isOver (c, i₀) = true) (β : Bool) (j : ZMod 4) :
    P.smooth (fun _ => β) (c, i₀ + j) = (c, i₀ + if β then 1 - j else 3 - j) := by
  have key : ∀ (β : Bool) (i j : ZMod 4),
      (if decide (j = 0 ∨ j = 2) = β then i + j + 1 else i + j - 1) =
        i + if β then 1 - j else 3 - j := by decide
  rw [smooth, P.isOver_add_of_isOver c h j, ← key β i₀ j]
  show (if decide (j = 0 ∨ j = 2) = β then (c, i₀ + j + 1) else (c, i₀ + j - 1)) = _
  split_ifs <;> rfl

end PD

end Diagram

namespace Skein

namespace KauffmanSphere

open Diagram

variable {n n' : ℕ} {K : Knot.Link 𝓘(ℝ, E3) E3 n} {K' : Knot.Link 𝓘(ℝ, E3) E3 n'}
  {D : PlaneDiagram n} {P : PD} {o : P.Orientation} {comp : P.Dart → Fin n} {par : P.Dart → ℝ}
  {q₀ : E3} {ε η : ℝ}

/-- The end `0` of the standard cross. -/
theorem portPt_zero : portPt 0 = !₂[9 / 4, 0, 0] := if_pos rfl

/-- The end `1` of the standard cross. -/
theorem portPt_one : portPt 1 = !₂[0, 9 / 4, 0] := by
  rw [portPt, if_neg (by decide), if_pos rfl]

/-- The end `2` of the standard cross. -/
theorem portPt_two : portPt 2 = !₂[-(9 / 4), 0, 0] := by
  rw [portPt, if_neg (by decide), if_neg (by decide), if_pos rfl]

/-- The end `3` of the standard cross. -/
theorem portPt_three : portPt 3 = !₂[0, -(9 / 4), 0] := by
  rw [portPt, if_neg (by decide), if_neg (by decide), if_neg (by decide)]

/-- Opposite ends of the standard cross are opposite points. -/
theorem portPt_add_two (j : ZMod 4) : portPt (j + 2) = -portPt j := by
  have h4 : ∀ j : ZMod 4, j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by decide
  have e2 : (2 : ZMod 4) + 2 = 0 := by decide
  have e3 : (3 : ZMod 4) + 2 = 1 := by decide
  have e1 : (1 : ZMod 4) + 2 = 3 := by decide
  rcases h4 j with rfl | rfl | rfl | rfl
  · rw [zero_add, portPt_two, portPt_zero]
    exact ext3 (by simp) (by simp) (by simp)
  · rw [e1, portPt_three, portPt_one]
    exact ext3 (by simp) (by simp) (by simp)
  · rw [e2, portPt_two, portPt_zero]
    exact ext3 (by simp) (by simp) (by simp)
  · rw [e3, portPt_three, portPt_one]
    exact ext3 (by simp) (by simp) (by simp)

/-- The first two coordinates of an end of the standard cross: one of them is `0` and the other
one is `9/4` or `-(9/4)`. -/
theorem portPt_apply (j : ZMod 4) :
    (portPt j 0 = 9 / 4 ∧ portPt j 1 = 0) ∨ (portPt j 0 = 0 ∧ portPt j 1 = 9 / 4) ∨
      (portPt j 0 = -(9 / 4) ∧ portPt j 1 = 0) ∨ (portPt j 0 = 0 ∧ portPt j 1 = -(9 / 4)) := by
  have h4 : ∀ j : ZMod 4, j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by decide
  rcases h4 j with rfl | rfl | rfl | rfl
  · exact Or.inl (by rw [portPt_zero]; simp)
  · exact Or.inr (Or.inl (by rw [portPt_one]; simp))
  · exact Or.inr (Or.inr (Or.inl (by rw [portPt_two]; simp)))
  · exact Or.inr (Or.inr (Or.inr (by rw [portPt_three]; simp)))

/-- The ends of the standard cross are determined by their first two coordinates. -/
theorem portPt_eq_of_apply_eq {j j' : ZMod 4} (h0 : portPt j 0 = portPt j' 0)
    (h1 : portPt j 1 = portPt j' 1) : j = j' := by
  have h4 : ∀ j : ZMod 4, j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by decide
  rcases h4 j with rfl | rfl | rfl | rfl <;> rcases h4 j' with rfl | rfl | rfl | rfl <;>
    first
    | rfl
    | (exfalso
       revert h0 h1
       norm_num [portPt_zero, portPt_one, portPt_two, portPt_three])

/-- The ends of the cross in the chart of a crossing, and their opposites, do not project into
the open square of half side `(9/4) ε`. -/
theorem vertProj_boxChart_smul_portPt_notMem (hε : 0 < ε) {s : ℝ} (hs : s = 1 ∨ s = -1)
    (j : ZMod 4) : vertProj (boxChart q₀ ε η (s • portPt j)) ∉ portSquare q₀ ε := by
  rintro ⟨h0, h1⟩
  simp only [vertProj_boxChart, Fin.isValue, PiLp.toLp_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, add_sub_cancel_left, abs_mul, abs_of_pos hε, PiLp.smul_apply,
    smul_eq_mul] at h0 h1
  have hs1 : |s| = 1 := by rcases hs with rfl | rfl <;> simp
  rw [hs1, one_mul] at h0 h1
  rcases portPt_apply j with ⟨e0, e1⟩ | ⟨e0, e1⟩ | ⟨e0, e1⟩ | ⟨e0, e1⟩
  · rw [e0, abs_of_pos (by norm_num)] at h0
    linarith
  · rw [e1, abs_of_pos (by norm_num)] at h1
    linarith
  · rw [e0, abs_neg, abs_of_pos (by norm_num)] at h0
    linarith
  · rw [e1, abs_neg, abs_of_pos (by norm_num)] at h1
    linarith

/-- The ends of the cross in the chart of a crossing have different projections. -/
theorem eq_of_vertProj_boxChart_smul_portPt_eq (hε : 0 < ε) {s : ℝ} (hs : s = 1 ∨ s = -1)
    {j j' : ZMod 4} (h : vertProj (boxChart q₀ ε η (s • portPt j)) =
      vertProj (boxChart q₀ ε η (s • portPt j'))) : j = j' := by
  have hs0 : s ≠ 0 := by rcases hs with rfl | rfl <;> norm_num
  have h0 := congrFun (congrArg (fun p : EuclideanSpace ℝ (Fin 2) => p.ofLp) h) 0
  have h1 := congrFun (congrArg (fun p : EuclideanSpace ℝ (Fin 2) => p.ofLp) h) 1
  simp only [vertProj_boxChart, Fin.isValue, PiLp.toLp_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, PiLp.smul_apply, smul_eq_mul, add_right_inj] at h0 h1
  exact portPt_eq_of_apply_eq (mul_left_cancel₀ hs0 (mul_left_cancel₀ hε.ne' h0))
    (mul_left_cancel₀ hs0 (mul_left_cancel₀ hε.ne' h1))

/-- The inner square lies in the open square of the ports. -/
theorem innerSquare_subset_portSquare (q₀ : E3) (hε : 0 < ε) :
    innerSquare q₀ ε ⊆ portSquare q₀ ε := fun _ hp =>
  ⟨lt_of_le_of_lt hp.1 (by linarith), lt_of_le_of_lt hp.2 (by linarith)⟩

/-- **One smoothing of a crossing in column position, with the directions of the darts.**  Let the
link `K`, with the marked projection `D` of the code `P`, be the standard cross over the square
about the crossing `c`, and let `K'` be `K` with the cross replaced by one of its two smoothings.
Then `K'` has a regular projection that presents the code `P.resolve c β`, where `β = false` (the
`A`-smoothing) for the arcs `zeroArcs` and `β = true` (the `B`-smoothing) for the arcs
`inftyArcs`; and if `K'` runs along `K` in the direction of `K` wherever the two links meet
outside the column over the inner square, the darts of the smoothed code are directed as the same
darts of `(P, o)`. -/
theorem exists_presents_resolve_of_column_out (hD : D.IsProjectionOf K)
    (hm : P.IsMarking o D comp par) (c : P.Crossing) (hε : 0 < ε) (hη : 0 < η)
    (hc : D (comp (c, 0)) (par (c, 0)) = vertProj q₀)
    (hcol : K.carrier ∩ {q | |q 0 - q₀ 0| ≤ 5 / 2 * ε ∧ |q 1 - q₀ 1| ≤ 5 / 2 * ε} =
      boxChart q₀ ε η '' (crossArcs ∩ crossBox)) {S : Set E3} {β : Bool}
    (hS : (S = zeroArcs ∧ β = false) ∨ (S = inftyArcs ∧ β = true))
    (h' : K'.carrier = (K.carrier \ boxChart q₀ ε η '' crossBox) ∪
      boxChart q₀ ε η '' (S ∩ crossBox)) :
    ∃ (E : PlaneDiagram n') (o' : (P.resolve c β).Orientation),
      E.IsProjectionOf K' ∧ (P.resolve c β).Presents o' E ∧
      ((∀ (x : Fin n × ℝ) (y : Fin n' × ℝ), K' y.1 y.2 = K x.1 x.2 →
        vertProj (K x.1 x.2) ∉ innerSquare q₀ ε → Diagram.Tan K K' 1 x y) →
        ∀ x, o'.out x = o.out (P.resolveDart c β x)) := by
  have hS' : S = zeroArcs ∨ S = inftyArcs := hS.imp And.left And.left
  obtain ⟨E, hE⟩ := exists_isProjectionOf_of_column hD hε hη hS' hcol h'
  obtain ⟨i₀, s₀, len, hover, hs₀, hlen, hbr, hbc, hcov, hport⟩ :=
    exists_branches hD hm c hε hη hc hcol
  -- the pairing of the ports by the smoothing
  obtain ⟨τ, hτ, hSτ⟩ : ∃ τ : ZMod 4 → ZMod 4, (τ = fun j => if β then 1 - j else 3 - j) ∧
      ((S = zeroArcs ∧ τ = fun j => 3 - j) ∨ (S = inftyArcs ∧ τ = fun j => 1 - j)) := by
    rcases hS with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨_, rfl, Or.inl ⟨rfl, by simp⟩⟩
    · exact ⟨_, rfl, Or.inr ⟨rfl, by simp⟩⟩
  obtain ⟨q, ν, m, hq, hν, hmpos, hend, hmem, hcov', hinj'⟩ := exists_arcs hε hη hSτ hcol h'
  -- the half turn between the two numberings of the ports
  obtain ⟨h₀, hh₀, hpt⟩ : ∃ h₀ : ZMod 4, -h₀ = h₀ ∧ ∀ j, portPt (j + h₀) = s₀ • portPt j := by
    rcases hs₀ with rfl | rfl
    · exact ⟨0, neg_zero, fun j => by rw [add_zero, one_smul]⟩
    · exact ⟨2, by decide, fun j => by rw [portPt_add_two, neg_one_smul]⟩
  have hτh : ∀ j, τ (j + h₀) = τ j + h₀ := by
    intro j
    rw [hτ]
    cases β
    · show 3 - (j + h₀) = 3 - j + h₀
      rw [sub_add_eq_sub_sub, sub_eq_add_neg (3 - j), hh₀]
    · show 1 - (j + h₀) = 1 - j + h₀
      rw [sub_add_eq_sub_sub, sub_eq_add_neg (1 - j), hh₀]
  have hportK : ∀ i, K (comp (c, i)) (par (c, i) + dirSign (o.out (c, i)) * len i) =
      boxChart q₀ ε η (s₀ • portPt (i - i₀)) := by
    intro i
    have h := hport (i - i₀)
    rwa [add_sub_cancel] at h
  have hsurg : P.IsColumnSurgery o K K' D comp par c β (innerSquare q₀ ε) (portSquare q₀ ε) len
      (fun i => q (i - i₀ + h₀)) (fun i => ν (i - i₀ + h₀)) (fun i => m (i - i₀ + h₀)) :=
    { isClosed := isClosed_innerSquare q₀ ε
      subset := innerSquare_subset_portSquare q₀ hε
      carrier_iff := carrier_iff_of_column hε hη hS' hcol h'
      len_pos := hlen
      branch_mem := hbr
      port_notMem := fun i => by
        rw [hD.1, hportK]
        exact vertProj_boxChart_smul_portPt_notMem hε hs₀ _
      branch_notMem_crossings := hbc
      cover := hcov
      port_ne := fun i i' hne hsame => by
        have h := D.apply_eq_of_sameParam hsame
        rw [hD.1, hD.1, hportK, hportK] at h
        exact hne (sub_left_injective (eq_of_vertProj_boxChart_smul_portPt_eq hε hs₀ h))
      port_eq := fun i => by rw [hq, hpt, hportK]
      sign := fun i => hν _
      arc_pos := fun i => hmpos _
      arc_end := fun i => by
        have e : P.smooth (fun _ => β) (c, i) = (c, i₀ + τ (i - i₀)) := by
          have h := P.smooth_add_of_isOver c hover β (i - i₀)
          rw [add_sub_cancel] at h
          rw [h, hτ]
        have h := hend (i - i₀ + h₀)
        rw [hτh] at h
        rw [e]
        show SameParam (q (i₀ + τ (i - i₀) - i₀ + h₀)).1 _ (q (i₀ + τ (i - i₀) - i₀ + h₀)).2 _
        rwa [add_sub_cancel_left]
      arc_mem := fun i θ h0 h1 => hmem _ θ h0 h1
      cover' := fun j θ hj => by
        obtain ⟨i, hi⟩ := hcov' j θ hj
        exact ⟨i - h₀ + i₀, by
          show (q (i - h₀ + i₀ - i₀ + h₀)).1 = j
          rwa [add_sub_cancel_right, sub_add_cancel]⟩
      inj' := hinj' }
  obtain ⟨o', ho', hout⟩ := hsurg.exists_presents hD hE hm
  exact ⟨E, o', hE, ho', hout⟩

/-- (FIN) **One smoothing of a crossing in column position.**  Let the link `K`, with the marked
projection `D` of the code `P`, be the standard cross over the square about the crossing `c`, and
let `K'` be `K` with the cross replaced by one of its two smoothings.  Then `K'` has a regular
projection that presents the code `P.resolve c β`, where `β = false` (the `A`-smoothing) for the
arcs `zeroArcs` and `β = true` (the `B`-smoothing) for the arcs `inftyArcs`. -/
theorem exists_presents_resolve_of_column_aux (hD : D.IsProjectionOf K)
    (hm : P.IsMarking o D comp par) (c : P.Crossing) (hε : 0 < ε) (hη : 0 < η)
    (hc : D (comp (c, 0)) (par (c, 0)) = vertProj q₀)
    (hcol : K.carrier ∩ {q | |q 0 - q₀ 0| ≤ 5 / 2 * ε ∧ |q 1 - q₀ 1| ≤ 5 / 2 * ε} =
      boxChart q₀ ε η '' (crossArcs ∩ crossBox)) {S : Set E3} {β : Bool}
    (hS : (S = zeroArcs ∧ β = false) ∨ (S = inftyArcs ∧ β = true))
    (h' : K'.carrier = (K.carrier \ boxChart q₀ ε η '' crossBox) ∪
      boxChart q₀ ε η '' (S ∩ crossBox)) :
    ∃ (E : PlaneDiagram n') (o' : (P.resolve c β).Orientation),
      E.IsProjectionOf K' ∧ (P.resolve c β).Presents o' E := by
  obtain ⟨E, o', hE, ho', -⟩ := exists_presents_resolve_of_column_out hD hm c hε hη hc hcol hS h'
  exact ⟨E, o', hE, ho'⟩

/-- **The oriented smoothing of a crossing in column position.**  Let the link `K`, with the
marked projection `D` of the code `(P, o)`, be the standard cross over the square about the
crossing `c`, and let `K'` be `K` with the cross replaced by one of its two smoothings, such that
`K'` runs along `K` in the direction of `K` wherever the two links meet outside the column over
the inner square.  Then `K'` has a regular projection that presents the code `P.resolve c β`
with the directions of the darts of `(P, o)`. -/
theorem exists_presents_resolve_of_column_of_tan (hD : D.IsProjectionOf K)
    (hm : P.IsMarking o D comp par) (c : P.Crossing) (hε : 0 < ε) (hη : 0 < η)
    (hc : D (comp (c, 0)) (par (c, 0)) = vertProj q₀)
    (hcol : K.carrier ∩ {q | |q 0 - q₀ 0| ≤ 5 / 2 * ε ∧ |q 1 - q₀ 1| ≤ 5 / 2 * ε} =
      boxChart q₀ ε η '' (crossArcs ∩ crossBox)) {S : Set E3} {β : Bool}
    (hS : (S = zeroArcs ∧ β = false) ∨ (S = inftyArcs ∧ β = true))
    (h' : K'.carrier = (K.carrier \ boxChart q₀ ε η '' crossBox) ∪
      boxChart q₀ ε η '' (S ∩ crossBox))
    (hdir : ∀ (x : Fin n × ℝ) (y : Fin n' × ℝ), K' y.1 y.2 = K x.1 x.2 →
      vertProj (K x.1 x.2) ∉ innerSquare q₀ ε → Diagram.Tan K K' 1 x y) :
    ∃ (E : PlaneDiagram n') (o' : (P.resolve c β).Orientation),
      E.IsProjectionOf K' ∧ (P.resolve c β).Presents o' E ∧
      ∀ x, o'.out x = o.out (P.resolveDart c β x) := by
  obtain ⟨E, o', hE, ho', hout⟩ :=
    exists_presents_resolve_of_column_out hD hm c hε hη hc hcol hS h'
  exact ⟨E, o', hE, ho', hout hdir⟩

/-- (P2c) **The two smoothings of a crossing in column position.**  Let the link `K`, with the
marked projection `D` of the code `P`, be the standard cross over the square about the crossing
`c`, and let `K₀` and `K₁` be `K` with the cross replaced by its two smoothings.  Then `K₀` and
`K₁` have regular projections that present the two resolutions of the code `P` at `c`. -/
theorem exists_presents_resolve_of_column {n n₀ n₁ : ℕ} {K : Knot.Link 𝓘(ℝ, E3) E3 n}
    {D : PlaneDiagram n} (hD : D.IsProjectionOf K) {P : PD} {o : P.Orientation}
    {comp : P.Dart → Fin n} {par : P.Dart → ℝ} (hm : P.IsMarking o D comp par) (c : P.Crossing)
    {q₀ : E3} {ε η : ℝ} (hε : 0 < ε) (hη : 0 < η)
    (hc : D (comp (c, 0)) (par (c, 0)) = vertProj q₀)
    (hcol : K.carrier ∩ {q | |q 0 - q₀ 0| ≤ 5 / 2 * ε ∧ |q 1 - q₀ 1| ≤ 5 / 2 * ε} =
      boxChart q₀ ε η '' (crossArcs ∩ crossBox))
    {K₀ : Knot.Link 𝓘(ℝ, E3) E3 n₀} {K₁ : Knot.Link 𝓘(ℝ, E3) E3 n₁}
    (h₀ : K₀.carrier = (K.carrier \ boxChart q₀ ε η '' crossBox) ∪
      boxChart q₀ ε η '' (zeroArcs ∩ crossBox))
    (h₁ : K₁.carrier = (K.carrier \ boxChart q₀ ε η '' crossBox) ∪
      boxChart q₀ ε η '' (inftyArcs ∩ crossBox)) :
    ∃ (β : Bool) (D₀ : PlaneDiagram n₀) (D₁ : PlaneDiagram n₁)
      (o₀ : (P.resolve c β).Orientation) (o₁ : (P.resolve c !β).Orientation),
      D₀.IsProjectionOf K₀ ∧ (P.resolve c β).Presents o₀ D₀ ∧
      D₁.IsProjectionOf K₁ ∧ (P.resolve c !β).Presents o₁ D₁ := by
  obtain ⟨D₀, o₀, hp₀, hq₀⟩ := exists_presents_resolve_of_column_aux hD hm c hε hη hc hcol
    (Or.inl ⟨rfl, rfl⟩) h₀
  obtain ⟨D₁, o₁, hp₁, hq₁⟩ := exists_presents_resolve_of_column_aux hD hm c hε hη hc hcol
    (Or.inr ⟨rfl, rfl⟩) h₁
  exact ⟨false, D₀, D₁, o₀, o₁, hp₀, hq₀, hp₁, hq₁⟩

end KauffmanSphere

end Skein
