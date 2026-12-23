/-
Closing a family of tangles with all end points on the bottom face by cups below the box.
-/
import Canon.Lemmas.Tangle.CupArc
import Canon.Lemmas.Tangle.CupClosureDiagram
import Canon.Lemmas.Tangle.Ext
import Canon.Lemmas.Knot.CurveFamily
import Canon.Tangle.Isotopy

/-!
# The cup closure of a family of tangles

A smooth family of tangles with fixed end points, all on the bottom face and collared there,
whose arcs join the places `2 j + 1` and `2 j + 2`, is closed up to a jointly smooth family of
links: every arc is closed by a cup below the box, and the closed components are kept.

## Main result

* `TangleB.exists_cupClosure_family`: the family of links, with `TangleB.IsCupClosure` at every
  time.
-/

open Set
open scoped ContDiff Manifold

namespace TangleB

variable {N l : ℕ}

/-! ### Curves in the space of the diagram -/

/-- A smooth family of curves stays smooth in the space of the diagram. -/
theorem contDiff_toDiagramSpace_comp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ × ℝ × ℝ} (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ fun p => toDiagramSpace (f p) :=
  toDiagramSpaceL.contDiff.comp hf

/-- A curve with nowhere vanishing velocity, run at a constant speed, has nowhere vanishing
velocity in the space of the diagram. -/
theorem deriv_toDiagramSpace_comp_div_ne_zero {γ : ℝ → ℝ × ℝ × ℝ} (hγ : Differentiable ℝ γ)
    {c : ℝ} (hc : c ≠ 0) {t : ℝ} (h : deriv γ (t / c) ≠ 0) :
    deriv (fun s => toDiagramSpace (γ (s / c))) t ≠ 0 := by
  have hd : HasDerivAt (fun s : ℝ => s / c) (1 / c) t := by
    simpa using (hasDerivAt_id t).div_const c
  have hg : HasDerivAt γ (deriv γ (t / c)) (t / c) := (hγ (t / c)).hasDerivAt
  have h1 : HasDerivAt (fun s => γ (s / c)) ((1 / c) • deriv γ (t / c)) t := hg.scomp t hd
  have h2 : HasDerivAt (fun s => toDiagramSpace (γ (s / c)))
      (toDiagramSpace ((1 / c) • deriv γ (t / c))) t :=
    toDiagramSpaceL.hasFDerivAt.comp_hasDerivAt t h1
  rw [h2.deriv]
  intro h0
  have h3 : (1 / c) • deriv γ (t / c) = 0 :=
    toDiagramSpace_injective (h0.trans (map_zero toDiagramSpaceL).symm)
  exact smul_ne_zero (one_div_ne_zero hc) h h3

/-! ### The arcs of a collared family -/

/-- The arcs of a smooth family of tangles with fixed end points, all collared on the bottom
face and sorted, satisfy the hypotheses under which arcs are closed up; the collar height is
taken to be three quarters of that of the tangles, so that the closed-up arc keeps the points of
the arc from half the collar height of the tangles on. -/
theorem isCupArc_of_isBottomCollared {G : ℝ → TangleB N l} (hG : IsSmoothFamily G)
    (hE : HasFixedEnds G) {η ζ : ℝ} (hc : ∀ u, (G u).IsBottomCollared η ζ) (hs : (G 0).IsSorted)
    (i : Fin N) :
    IsCupArc (fun p : ℝ × ℝ => (G p.1).arc i p.2) ((G 0).arc i 0).1 ((G 0).arc i 1).1 η
      (3 * ζ / 4) := by
  obtain ⟨hη0, hη1, hζ, -, -, -, -, -, -⟩ := hc 0
  refine
    { contDiff := hG.2.2.1 i
      eta_pos := hη0
      eta_lt := hη1
      zeta_pos := by positivity
      ne := ?_
      left := fun u t ht hz => ?_
      right := fun u t ht hz => ?_
      zero := fun u => ?_
      one := fun u => ?_
      pos := fun u t ht => ((G u).arc_mem_openBox i t ht).2.2.2.2.1
      mid := fun u t ht => ?_
      deriv_ne := fun u t ht => (G u).arc_deriv_ne_zero i t ht
      injOn := fun u t ht t' ht' he => ((G u).arc_injective i i t ht t' ht' he).2 }
  · obtain ⟨j, ⟨ha, hb⟩ | ⟨ha, hb⟩⟩ := hs i
    · rw [ha, hb]; intro h; linarith
    · rw [ha, hb]; intro h; linarith
  · obtain ⟨-, -, -, -, -, -, -, hleft, -⟩ := hc u
    have h := hleft i t ht (by linarith)
    exact ⟨h.1.trans (congrArg Prod.fst (hE u i).1), h.2.1, h.2.2⟩
  · obtain ⟨-, -, -, -, -, -, -, -, hright⟩ := hc u
    have h := hright i t ht (by linarith)
    exact ⟨h.1.trans (congrArg Prod.fst (hE u i).2), h.2.1, h.2.2⟩
  · obtain ⟨-, -, -, -, hends, -, -, -, -⟩ := hc u
    obtain ⟨p, q, -, -, h0, -⟩ := hends i
    show ((G u).arc i 0).2.2 = 0
    rw [h0]
  · obtain ⟨-, -, -, -, hends, -, -, -, -⟩ := hc u
    obtain ⟨p, q, -, -, -, h1⟩ := hends i
    show ((G u).arc i 1).2.2 = 0
    rw [h1]
  · obtain ⟨-, -, -, -, -, hmid, -, -, -⟩ := hc u
    have := hmid i t ht
    show 3 * ζ / 4 ≤ ((G u).arc i t).2.2
    linarith

/-- In a sorted tangle with all end points on the bottom face, the intervals between the two end
points of distinct arcs are disjoint. -/
theorem IsSorted.disjoint_uIcc {T : TangleB N l} (hs : T.IsSorted) {η ζ : ℝ}
    (hT : T.IsBottomCollared η ζ) {i i' : Fin N} (hne : i ≠ i') :
    Disjoint (uIcc (T.arc i 0).1 (T.arc i 1).1) (uIcc (T.arc i' 0).1 (T.arc i' 1).1) := by
  obtain ⟨-, -, -, -, hends, -, -, -, -⟩ := hT
  -- the end points lie on the line `y = 0`, `z = 0`
  have e0 : ∀ k, (T.arc k 0).2 = (0, 0) := fun k => by
    obtain ⟨p, q, -, -, h0, -⟩ := hends k
    rw [h0]
  have e1 : ∀ k, (T.arc k 1).2 = (0, 0) := fun k => by
    obtain ⟨p, q, -, -, -, h1⟩ := hends k
    rw [h1]
  -- every arc has an end at an odd place, and its interval is the unit interval after it
  have key : ∀ k, ∃ j : ℕ,
      (∀ x ∈ uIcc (T.arc k 0).1 (T.arc k 1).1, 2 * (j : ℝ) + 1 ≤ x ∧ x ≤ 2 * (j : ℝ) + 2) ∧
        ((T.arc k 0).1 = 2 * (j : ℝ) + 1 ∨ (T.arc k 1).1 = 2 * (j : ℝ) + 1) := by
    intro k
    obtain ⟨j, ⟨ha, hb⟩ | ⟨ha, hb⟩⟩ := hs k
    · refine ⟨j, fun x hx => ?_, Or.inl ha⟩
      rw [ha, hb, uIcc_of_le (by linarith)] at hx
      exact hx
    · refine ⟨j, fun x hx => ?_, Or.inr hb⟩
      rw [ha, hb, uIcc_of_ge (by linarith)] at hx
      exact hx
  obtain ⟨j, hj, hjend⟩ := key i
  obtain ⟨j', hj', hjend'⟩ := key i'
  have hjj : j ≠ j' := by
    rintro rfl
    have h01 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
    have h11 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
    rcases hjend with h | h <;> rcases hjend' with h' | h'
    · exact hne (T.arc_injective i i' 0 h01 0 h01
        (Prod.ext (h.trans h'.symm) ((e0 i).trans (e0 i').symm))).1
    · exact hne (T.arc_injective i i' 0 h01 1 h11
        (Prod.ext (h.trans h'.symm) ((e0 i).trans (e1 i').symm))).1
    · exact hne (T.arc_injective i i' 1 h11 0 h01
        (Prod.ext (h.trans h'.symm) ((e1 i).trans (e0 i').symm))).1
    · exact hne (T.arc_injective i i' 1 h11 1 h11
        (Prod.ext (h.trans h'.symm) ((e1 i).trans (e1 i').symm))).1
  rw [Set.disjoint_left]
  intro x hx hx'
  have h1 := hj x hx
  have h2 := hj' x hx'
  have a1 : (j : ℝ) < (j' : ℝ) + 1 := by linarith
  have a2 : (j' : ℝ) < (j : ℝ) + 1 := by linarith
  have b1 : j < j' + 1 := by exact_mod_cast a1
  have b2 : j' < j + 1 := by exact_mod_cast a2
  exact hjj (by omega)

/-! ### The closed curves -/

/-- The components of the cup closure of the tangle at the time `u` of a family, as curves of
period `2 π` in the space of the diagram: first the closed-up arcs, then the closed components
of the tangle. -/
noncomputable def cupClosureCurve (G : ℝ → TangleB N l) (ζ u : ℝ) :
    Fin (N + l) → ℝ → EuclideanSpace ℝ (Fin 3) :=
  Fin.addCases
    (fun i s => toDiagramSpace (cupCurve (fun p : ℝ × ℝ => (G p.1).arc i p.2)
      ((G 0).arc i 0).1 ((G 0).arc i 1).1 (3 * ζ / 4) (u, s / Real.pi)))
    (fun j s => toDiagramSpace ((G u).circle j (s / (2 * Real.pi))))

/-- The first components are the closed-up arcs. -/
theorem cupClosureCurve_castAdd (G : ℝ → TangleB N l) (ζ u : ℝ) (i : Fin N) (s : ℝ) :
    cupClosureCurve G ζ u (Fin.castAdd l i) s =
      toDiagramSpace (cupCurve (fun p : ℝ × ℝ => (G p.1).arc i p.2)
        ((G 0).arc i 0).1 ((G 0).arc i 1).1 (3 * ζ / 4) (u, s / Real.pi)) := by
  simp [cupClosureCurve]

/-- The last components are the closed components of the tangle. -/
theorem cupClosureCurve_natAdd (G : ℝ → TangleB N l) (ζ u : ℝ) (j : Fin l) (s : ℝ) :
    cupClosureCurve G ζ u (Fin.natAdd N j) s =
      toDiagramSpace ((G u).circle j (s / (2 * Real.pi))) := by
  simp [cupClosureCurve]

/-- The components of the cup closures are jointly smooth in the time of the family and the
parameter of the curve. -/
theorem contDiff_cupClosureCurve {G : ℝ → TangleB N l} (hG : IsSmoothFamily G)
    (hE : HasFixedEnds G) {η ζ : ℝ} (hc : ∀ u, (G u).IsBottomCollared η ζ) (hs : (G 0).IsSorted)
    (κ : Fin (N + l)) : ContDiff ℝ ∞ fun p : ℝ × ℝ => cupClosureCurve G ζ p.1 κ p.2 := by
  induction κ using Fin.addCases with
  | left i =>
    simp only [cupClosureCurve_castAdd]
    exact contDiff_toDiagramSpace_comp
      ((isCupArc_of_isBottomCollared hG hE hc hs i).cupCurve_contDiff.comp
        (contDiff_fst.prodMk (contDiff_snd.div_const _)))
  | right j =>
    simp only [cupClosureCurve_natAdd]
    exact contDiff_toDiagramSpace_comp
      ((hG.2.2.2 j).comp (contDiff_fst.prodMk (contDiff_snd.div_const _)))

/-- The components of the cup closure have period `2 π`. -/
theorem cupClosureCurve_periodic (G : ℝ → TangleB N l) (ζ u : ℝ) (κ : Fin (N + l)) :
    Function.Periodic (cupClosureCurve G ζ u κ) (2 * Real.pi) := by
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  intro s
  induction κ using Fin.addCases with
  | left i =>
    simp only [cupClosureCurve_castAdd]
    have e : (s + 2 * Real.pi) / Real.pi = s / Real.pi + 2 := by field_simp
    rw [e, cupCurve_periodic]
  | right j =>
    simp only [cupClosureCurve_natAdd]
    have e : (s + 2 * Real.pi) / (2 * Real.pi) = s / (2 * Real.pi) + 1 := by field_simp
    rw [e, (G u).circle_periodic j]

/-- The velocity of the components of the cup closure vanishes nowhere. -/
theorem deriv_cupClosureCurve_ne_zero {G : ℝ → TangleB N l} (hG : IsSmoothFamily G)
    (hE : HasFixedEnds G) {η ζ : ℝ} (hc : ∀ u, (G u).IsBottomCollared η ζ) (hs : (G 0).IsSorted)
    (u : ℝ) (κ : Fin (N + l)) (t : ℝ) : deriv (cupClosureCurve G ζ u κ) t ≠ 0 := by
  induction κ using Fin.addCases with
  | left i =>
    have h := isCupArc_of_isBottomCollared hG hE hc hs i
    have hfun : cupClosureCurve G ζ u (Fin.castAdd l i) = fun s => toDiagramSpace
        ((fun s => cupCurve (fun p : ℝ × ℝ => (G p.1).arc i p.2) ((G 0).arc i 0).1
          ((G 0).arc i 1).1 (3 * ζ / 4) (u, s)) (s / Real.pi)) := by
      funext s
      rw [cupClosureCurve_castAdd]
    rw [hfun]
    exact deriv_toDiagramSpace_comp_div_ne_zero
      ((h.cupCurve_contDiff.comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp))
      Real.pi_ne_zero (h.deriv_cupCurve_ne_zero u _)
  | right j =>
    have hfun : cupClosureCurve G ζ u (Fin.natAdd N j) = fun s => toDiagramSpace
        ((G u).circle j (s / (2 * Real.pi))) := by
      funext s
      rw [cupClosureCurve_natAdd]
    rw [hfun]
    exact deriv_toDiagramSpace_comp_div_ne_zero
      (((G u).circle_contDiff j).differentiable (by simp))
      (mul_ne_zero two_ne_zero Real.pi_ne_zero) ((G u).circle_deriv_ne_zero j _)

/-- The components of the cup closure are disjoint closed curves without double points. -/
theorem cupClosureCurve_injective {G : ℝ → TangleB N l} (hG : IsSmoothFamily G)
    (hE : HasFixedEnds G) {η ζ : ℝ} (hc : ∀ u, (G u).IsBottomCollared η ζ) (hs : (G 0).IsSorted)
    (u : ℝ) (κ κ' : Fin (N + l)) (s t : ℝ)
    (heq : cupClosureCurve G ζ u κ s = cupClosureCurve G ζ u κ' t) :
    κ = κ' ∧ ∃ k : ℤ, s - t = k * (2 * Real.pi) := by
  have hpi := Real.pi_pos
  obtain ⟨-, -, hζ, -, -, -, hcirc, -, -⟩ := hc u
  induction κ using Fin.addCases with
  | left i =>
    have h := isCupArc_of_isBottomCollared hG hE hc hs i
    induction κ' using Fin.addCases with
    | left i' =>
      have h' := isCupArc_of_isBottomCollared hG hE hc hs i'
      simp only [cupClosureCurve_castAdd] at heq
      have heq' := toDiagramSpace_injective heq
      by_cases hii : i = i'
      · subst hii
        obtain ⟨k, hk⟩ := h.cupCurve_eq_imp u heq'
        refine ⟨rfl, k, ?_⟩
        field_simp at hk
        linarith
      · exact absurd heq' (h.cupCurve_ne h' u (hs.disjoint_uIcc (hc 0) hii)
          (fun w hw w' hw' he => hii ((G u).arc_injective i i' w hw w' hw' he).1) _ _)
    | right j =>
      simp only [cupClosureCurve_castAdd, cupClosureCurve_natAdd] at heq
      have heq' := toDiagramSpace_injective heq
      have hz := hcirc j (t / (2 * Real.pi))
      exact absurd heq' (h.cupCurve_ne_of_high u (by linarith)
        (fun w hw => (G u).arc_ne_circle i j w hw _) _)
  | right j =>
    induction κ' using Fin.addCases with
    | left i' =>
      have h' := isCupArc_of_isBottomCollared hG hE hc hs i'
      simp only [cupClosureCurve_castAdd, cupClosureCurve_natAdd] at heq
      have heq' := toDiagramSpace_injective heq
      have hz := hcirc j (s / (2 * Real.pi))
      exact absurd heq'.symm (h'.cupCurve_ne_of_high u (by linarith)
        (fun w hw => (G u).arc_ne_circle i' j w hw _) _)
    | right j' =>
      simp only [cupClosureCurve_natAdd] at heq
      obtain ⟨hj, k, hk⟩ := (G u).circle_eq_imp (toDiagramSpace_injective heq)
      refine ⟨by rw [hj], k, ?_⟩
      field_simp at hk
      linarith

/-! ### The family of links -/

/-- Every component of the cup closure at a fixed time is a smooth curve. -/
theorem contDiff_cupClosureCurve_apply {G : ℝ → TangleB N l} (hG : IsSmoothFamily G)
    (hE : HasFixedEnds G) {η ζ : ℝ} (hc : ∀ u, (G u).IsBottomCollared η ζ) (hs : (G 0).IsSorted)
    (u : ℝ) (κ : Fin (N + l)) : ContDiff ℝ ∞ (cupClosureCurve G ζ u κ) := by
  have h : ContDiff ℝ ∞ fun s : ℝ => cupClosureCurve G ζ u κ s :=
    (contDiff_cupClosureCurve hG hE hc hs κ).comp (contDiff_const.prodMk contDiff_id)
  exact h

/-- The cup closure of the tangle at the time `u` of a family: the link whose components are
the closed-up arcs and the closed components of the tangle. -/
noncomputable def cupClosureLink {G : ℝ → TangleB N l} (hG : IsSmoothFamily G)
    (hE : HasFixedEnds G) {η ζ : ℝ} (hc : ∀ u, (G u).IsBottomCollared η ζ) (hs : (G 0).IsSorted)
    (u : ℝ) : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) (N + l) :=
  Knot.Link.ofContDiff (cupClosureCurve G ζ u) (contDiff_cupClosureCurve_apply hG hE hc hs u)
    (cupClosureCurve_periodic G ζ u) (deriv_cupClosureCurve_ne_zero hG hE hc hs u)
    (cupClosureCurve_injective hG hE hc hs u)

/-- The components of the cup closure. -/
theorem cupClosureLink_apply {G : ℝ → TangleB N l} (hG : IsSmoothFamily G)
    (hE : HasFixedEnds G) {η ζ : ℝ} (hc : ∀ u, (G u).IsBottomCollared η ζ) (hs : (G 0).IsSorted)
    (u : ℝ) (κ : Fin (N + l)) (s : ℝ) :
    cupClosureLink hG hE hc hs u κ s = cupClosureCurve G ζ u κ s := rfl

/-- The link `cupClosureLink` is a cup closure of the tangle. -/
theorem isCupClosure_cupClosureLink {G : ℝ → TangleB N l} (hG : IsSmoothFamily G)
    (hE : HasFixedEnds G) {η ζ : ℝ} (hc : ∀ u, (G u).IsBottomCollared η ζ) (hs : (G 0).IsSorted)
    (u : ℝ) : (G u).IsCupClosure ζ (cupClosureLink hG hE hc hs u) := by
  obtain ⟨-, -, hζ, -, -, -, -, -, -⟩ := hc u
  have hpi := Real.pi_pos
  refine ⟨fun i t ht hz => ?_, fun i s hs' hz => ?_, fun i s hz => ?_, fun j s => ?_⟩
  · have h := isCupArc_of_isBottomCollared hG hE hc hs i
    rw [cupClosureLink_apply, cupClosureCurve_castAdd, mul_div_cancel_left₀ t hpi.ne',
      h.cupCurve_of_high u ht (by linarith)]
  · have h := isCupArc_of_isBottomCollared hG hE hc hs i
    rw [cupClosureLink_apply, cupClosureCurve_castAdd, toDiagramSpace_apply_one] at hz
    have hs2 : s / Real.pi ∈ Ico (0 : ℝ) 2 :=
      ⟨div_nonneg hs'.1 hpi.le, by rw [div_lt_iff₀ hpi]; linarith [hs'.2]⟩
    obtain ⟨h1, e⟩ := h.cupCurve_of_height_ge u hs2 (by linarith)
    refine ⟨by rwa [div_le_one hpi] at h1, ?_⟩
    rw [cupClosureLink_apply, cupClosureCurve_castAdd, e]
  · have h := isCupArc_of_isBottomCollared hG hE hc hs i
    rw [cupClosureLink_apply, cupClosureCurve_castAdd, toDiagramSpace_apply_one] at hz
    rw [cupClosureLink_apply, cupClosureCurve_castAdd, toDiagramSpace_apply_two,
      h.cupCurve_planar u _ (by linarith), neg_zero]
  · rw [cupClosureLink_apply, cupClosureCurve_natAdd]

/-- **The cup closure of a family of tangles.**  Let `G` be a smooth family of tangles with
fixed end points such that every `G u` has all its end points on the bottom face and is
collared there, and every arc joins the places `2 j + 1` and `2 j + 2` for some `j`.  Then
there are links `L u`, jointly smooth in `u` and the parameter of the components, such that
`L u` is a cup closure of `G u` for every `u`. -/
theorem exists_cupClosure_family {G : ℝ → TangleB N l} (hG : IsSmoothFamily G)
    (hE : HasFixedEnds G) {η ζ : ℝ} (hc : ∀ u, (G u).IsBottomCollared η ζ) (hs : (G 0).IsSorted) :
    ∃ L : ℝ → Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) (N + l),
      (∀ κ, ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞
        fun p : ℝ × ℝ => L p.1 κ p.2) ∧
      ∀ u, (G u).IsCupClosure ζ (L u) :=
  ⟨cupClosureLink hG hE hc hs,
    fun κ => Knot.Link.contMDiff_prod_iff_contDiff.2 (contDiff_cupClosureCurve hG hE hc hs κ),
    isCupClosure_cupClosureLink hG hE hc hs⟩

end TangleB
