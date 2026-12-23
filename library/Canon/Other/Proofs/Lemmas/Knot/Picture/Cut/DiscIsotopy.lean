import Canon.Other.Proofs.Lemmas.Knot.Picture.Cut.DiscWindows
import Canon.Other.Proofs.Lemmas.Knot.Picture.Cut.Sublink

/-!
# Codes over a disc of links moved inside it

A motion that rests outside a disc leaves the numbered rim of every larger disc alone, and the
codes of the tangles over the larger disc at its two ends are equivalent by moves: the motion is
put in general position with windows round the ends, and the parameters are marked by the windows
and, outside them, by their sides at the start.

## Main results

* `Canon.CurveFamily.moveEquiv_of_rest`.
-/

noncomputable section

open Set

namespace Canon.CurveFamily

private theorem curve_eq_of_link_eq {L M : Link} (h : L = M) {i : Fin L.numComponents}
    {j : Fin M.numComponents} (hij : (i : ℕ) = j) : L.curve i = M.curve j := by
  subst h
  rw [Fin.ext hij]

variable {c : ℝ × ℝ} {r : ℝ} {k : ℕ}

/-- A motion resting outside a disc, all of whose components reach a larger one at the start,
joins the codes over the larger one at its ends by moves. -/
private theorem moveEquiv_of_reach (F : CurveFamily) {h₀ : (0 : ℝ) ∈ Icc (0 : ℝ) 1}
    {h₁ : (1 : ℝ) ∈ Icc (0 : ℝ) 1} (hg₀ : (F.link h₀).IsGeneric) (hg₁ : (F.link h₁).IsGeneric)
    {r₁ : ℝ} (hr₁ : 0 ≤ r₁) (hlt : r₁ < r)
    (hrest : ∀ τ ∈ Icc (0 : ℝ) 1, ∀ i s, F.plane i (0, s) ∉ openRoundDisc c r₁ →
      F.plane i (τ, s) = F.plane i (0, s) ∧ F.height i (τ, s) = F.height i (0, s))
    (hin : ∀ τ ∈ Icc (0 : ℝ) 1, ∀ i s, F.plane i (0, s) ∈ openRoundDisc c r₁ →
      F.plane i (τ, s) ∈ openRoundDisc c r₁)
    (hreach : ∀ i, ∃ s, F.sqDist c i (0, s) ≤ r ^ 2)
    {e : Fin k → PictureEnd} {T T' : VirtualTangleDiagram k} {point ends circle}
    (hT : (F.link h₀).IsTangleIn c r T point ends e circle) {point' ends' circle'}
    (hT' : (F.link h₁).IsTangleIn c r T' point' ends' e circle') : T.MoveEquiv T' := by
  classical
  obtain ⟨G, hGP, hl₀, hl₁, comp, t, η, hw, hcurve, hlists⟩ := exists_hasRimWindows F hg₀ hg₁ hr₁
    hlt (fun τ hτ i s h => (hrest τ hτ i s h).1) hin hT.isPiece.isRimList
  have hn : G.numComponents = F.numComponents := congrArg Link.numComponents hl₀
  have hcast₀ : ∀ i, (G.link h₀).curve i = (F.link h₀).curve (Fin.cast hn i) :=
    fun i => curve_eq_of_link_eq hl₀ rfl
  have hcast₁ : ∀ i, (G.link h₁).curve i = (F.link h₁).curve (Fin.cast hn i) :=
    fun i => curve_eq_of_link_eq hl₁ rfl
  have hsq : ∀ i s, G.sqDist c i (0, s) = F.sqDist c (Fin.cast hn i) (0, s) := fun i s => by
    have h : (G.link h₀).shadow i s = (F.link h₀).shadow (Fin.cast hn i) s :=
      congrArg (fun f : ℝ → EuclideanSpace ℝ (Fin 3) => (f s 0, f s 1)) (hcast₀ i)
    rw [sqDist, sqDist, ((congrFun (link_shadow h₀ i) s).symm.trans h).trans
      (congrFun (link_shadow h₀ (Fin.cast hn i)) s)]
  -- the crossings in the windows
  have hex : ∀ τ, ∀ j, ∃ s, τ ∈ Icc (0 : ℝ) 1 →
      s ∈ Ioo (t j - η) (t j + η) ∧ G.sqDist c (comp j) (τ, s) = r ^ 2 := fun τ j => by
    by_cases hτ : τ ∈ Icc (0 : ℝ) 1
    · obtain ⟨s, hs, -⟩ := hw.existsUnique_crossing hτ j
      exact ⟨s, fun _ => hs⟩
    · exact ⟨0, fun h => absurd h hτ⟩
  choose S hS using hex
  have hη := hw.pos
  have hmid : ∀ j, t j ∈ Ioo (t j - η) (t j + η) := fun j => ⟨by linarith, by linarith⟩
  let e' : ℝ → Fin k → PictureEnd := fun τ j =>
    (!₂[(G.plane (comp j) (τ, S τ j)).1, (G.plane (comp j) (τ, S τ j)).2,
      G.height (comp j) (τ, S τ j)], (e j).2)
  have he₀ : e' 0 = e := funext fun j => by
    have hS₀ : S 0 j = t j :=
      (hw.existsUnique_crossing h₀ j).unique (hS 0 j h₀) ⟨hmid j, hw.on_rim j⟩
    refine Prod.ext ?_ rfl
    rw [← hcurve j]
    simp only [e', hS₀]
    rfl
  have he₁ : e' 1 = e := funext fun j => by
    set i := Fin.cast hn (comp j)
    have hon : F.sqDist c i (0, t j) = r ^ 2 := (hsq _ _).symm.trans (hw.on_rim j)
    have hout : F.plane i (0, t j) ∉ openRoundDisc c r₁ := fun h =>
      ((show F.sqDist c i (0, t j) < _ from h).trans (pow_lt_pow_left₀ hlt hr₁ two_ne_zero)).ne hon
    obtain ⟨hp, hz⟩ := hrest 1 h₁ i (t j) hout
    have hc : (G.link h₁).curve (comp j) (t j) = (e j).1 := by
      refine (congrFun (hcast₁ (comp j)) (t j)).trans (Eq.trans ?_
        ((congrFun (hcast₀ (comp j)) (t j)).symm.trans (hcurve j)))
      exact congrArg₂ (fun (P : ℝ × ℝ) (z : ℝ) => !₂[P.1, P.2, z]) hp hz
    have hS₁ : S 1 j = t j := by
      refine (hw.existsUnique_crossing h₁ j).unique (hS 1 j h₁) ⟨hmid j, ?_⟩
      have h := congrArg (fun v : EuclideanSpace ℝ (Fin 3) =>
        (v 0 - c.1) ^ 2 + (v 1 - c.2) ^ 2) (hc.trans (hcurve j).symm)
      refine Eq.trans ?_ (hw.on_rim j)
      exact h
    refine Prod.ext ?_ rfl
    simp only [e', hS₁]
    exact hc
  refine moveEquiv_of_hasRimWindows (G := G) hGP hw (hr₁.trans_lt hlt) (e := e')
    (fun τ hτ => hlists τ hτ (S τ) fun j => ⟨Ioo_subset_Icc_self (hS τ j hτ).1, (hS τ j hτ).2⟩)
    (fun _ _ _ => rfl) (fun τ hτ j => ⟨S τ j, (hS τ j hτ).1, rfl⟩) (fun i => ?_) (h₀ := h₀)
    (h₁ := h₁) (point := point) (ends := ends) (circle := circle) ?_ (point' := point')
    (ends' := ends') (circle' := circle') ?_
  · obtain ⟨s, hs⟩ := hreach (Fin.cast hn i)
    exact ⟨s, (hsq i s).trans_le hs⟩
  · rw [he₀, hl₀]
    exact hT
  · rw [he₁, hl₁]
    exact hT'

/-- **Codes over a disc of links moved inside it.** A motion that rests outside a disc, generic at
both ends, joins the codes of the tangles over any larger disc at its ends by moves. -/
theorem moveEquiv_of_rest (F : CurveFamily) {h₀ : (0 : ℝ) ∈ Icc (0 : ℝ) 1}
    {h₁ : (1 : ℝ) ∈ Icc (0 : ℝ) 1} (hg₀ : (F.link h₀).IsGeneric) (hg₁ : (F.link h₁).IsGeneric)
    {r₁ : ℝ} (hr₁ : 0 ≤ r₁) (hlt : r₁ < r)
    (hrest : ∀ τ ∈ Icc (0 : ℝ) 1, ∀ i s, F.plane i (0, s) ∉ openRoundDisc c r₁ →
      F.plane i (τ, s) = F.plane i (0, s) ∧ F.height i (τ, s) = F.height i (0, s))
    (hin : ∀ τ ∈ Icc (0 : ℝ) 1, ∀ i s, F.plane i (0, s) ∈ openRoundDisc c r₁ →
      F.plane i (τ, s) ∈ openRoundDisc c r₁)
    {e : Fin k → PictureEnd} {T T' : VirtualTangleDiagram k} {point ends circle}
    (hT : (F.link h₀).IsTangleIn c r T point ends e circle) {point' ends' circle'}
    (hT' : (F.link h₁).IsTangleIn c r T' point' ends' e circle') : T.MoveEquiv T' := by
  classical
  let C := Finset.univ.filter fun i => ∃ s, F.sqDist c i (0, s) ≤ r ^ 2
  have hC₀ : ∀ i s, (F.link h₀).shadow i s ∈ roundDisc c r → i ∈ C := fun i s h =>
    Finset.mem_filter.2 ⟨Finset.mem_univ _, s, by
      rw [congrFun (link_shadow h₀ i) s] at h
      exact h⟩
  have hC₁ : ∀ i s, (F.link h₁).shadow i s ∈ roundDisc c r → i ∈ C := fun i s h => by
    rw [congrFun (link_shadow h₁ i) s] at h
    refine Finset.mem_filter.2 ⟨Finset.mem_univ _, s, ?_⟩
    by_cases hm : F.plane i (0, s) ∈ openRoundDisc c r₁
    · exact ((show F.sqDist c i (0, s) < _ from hm).trans
        (pow_lt_pow_left₀ hlt hr₁ two_ne_zero)).le
    · rw [(hrest 1 h₁ i s hm).1] at h
      exact h
  refine moveEquiv_of_reach (F.restrict C) (h₀ := h₀) (h₁ := h₁)
    (F.restrict_link C h₀ ▸ hg₀.sublink) (F.restrict_link C h₁ ▸ hg₁.sublink) hr₁ hlt
    (fun τ hτ i => hrest τ hτ (C.orderEmbOfFin rfl i))
    (fun τ hτ i => hin τ hτ (C.orderEmbOfFin rfl i)) (fun i => ?_) (hT.sublink hC₀)
    (hT'.sublink hC₁)
  exact (Finset.mem_filter.1 (C.orderEmbOfFin_mem rfl i)).2

end Canon.CurveFamily

end
