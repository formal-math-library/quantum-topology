import Canon.Other.Proofs.Lemmas.Knot.Framing
import Canon.Other.Proofs.Lemmas.Knot.MoveFramed
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Slide.CrossingAxes

/-!
# Moves of crossing sites

Moves that carry a framed link to another one and translate the box of a crossing can be composed,
and moving by an isotopy that translates the box is such a move.

## Main results

* `Canon.SpatialFramedLink.IsSiteMove.trans`
* `Canon.SpatialFramedLink.isSiteMove_move`
* `Canon.SpatialFramedLink.IsSiteMove.isIsotopic`
-/

noncomputable section

open scoped ContDiff

namespace Canon.SpatialFramedLink

variable {L M N : SpatialFramedLink} {p p' p'' : ℝ × ℝ}

/-- An isotopy that translates a box over `p` to the box over `p'` moves the site. -/
lemma isSiteMove_move (L : SpatialFramedLink) (ψ : AmbientIsotopy) {r : ℝ} (hr : 0 < r)
    (h : ∀ q : EuclideanSpace ℝ (Fin 3), ‖(q 0, q 1) - p‖ ≤ r → |q 2| ≤ 2 →
      ψ.toFun 1 q = q + !₂[p'.1 - p.1, p'.2 - p.2, 0]) :
    L.IsSiteMove (L.move ψ) (Equiv.refl _) p p' :=
  ⟨ψ, r, hr, fun _ _ => rfl, fun k => ((L.move ψ).isFraming k).homotopic_refl, h⟩

/-- **Site moves compose.** -/
theorem IsSiteMove.trans {e : Fin L.numComponents ≃ Fin M.numComponents}
    {e' : Fin M.numComponents ≃ Fin N.numComponents} (h : L.IsSiteMove M e p p')
    (h' : M.IsSiteMove N e' p' p'') : L.IsSiteMove N (e.trans e') p p'' := by
  obtain ⟨ψ, r, hr, hc, hf, hbox⟩ := h
  obtain ⟨φ, r', hr', hc', hf', hbox'⟩ := h'
  refine ⟨ψ.trans φ, min r r', lt_min hr hr', fun k t => ?_, fun k => ?_, fun q hq hz => ?_⟩
  · show φ.toFun 1 (ψ.toFun 1 (L.curve k t)) = _
    rw [hc, hc']
    rfl
  · have h1 := (hf k).map (φ.smooth_at 1) (φ.smooth_inv_at 1) (φ.left_inv 1) (M.smooth (e k))
      (M.periodic (e k))
    rw [show (fun t => φ.toFun 1 (M.curve (e k) t)) = N.curve (e' (e k)) from
      funext fun t => hc' (e k) t] at h1
    have hd : (fun t => fderiv ℝ ((ψ.trans φ).toFun 1) (L.curve k t) (L.framing k t)) =
        fun t => fderiv ℝ (φ.toFun 1) (M.curve (e k) t)
          (fderiv ℝ (ψ.toFun 1) (L.curve k t) (L.framing k t)) := funext fun t => by
      show fderiv ℝ (fun x => φ.toFun 1 (ψ.toFun 1 x)) _ _ = _
      rw [fderiv_fun_comp (L.curve k t) ((φ.smooth_at 1).differentiable (by simp) _)
        ((ψ.smooth_at 1).differentiable (by simp) _), hc]
      rfl
    show AreFramingsHomotopic (N.curve (e' (e k))) _ (N.framing (e' (e k)))
    rw [hd]
    exact h1.trans (hf' (e k))
  · show φ.toFun 1 (ψ.toFun 1 q) = _
    rw [hbox q (hq.trans (min_le_left _ _)) hz, hbox' _ ?_ (by simpa using hz)]
    · ext l
      fin_cases l <;> simp <;> ring
    · refine le_trans (le_of_eq ?_) (hq.trans (min_le_right _ _))
      congr 1
      ext <;> simp <;> ring

/-- A moved site belongs to an isotopic framed link. -/
theorem IsSiteMove.isIsotopic {e : Fin L.numComponents ≃ Fin M.numComponents}
    (h : L.IsSiteMove M e p p') : L.IsIsotopic M :=
  let ⟨ψ, _, _, hc, hf, _⟩ := h
  ⟨e, ψ, fun _ => .id, hc, hf⟩

end Canon.SpatialFramedLink

end
