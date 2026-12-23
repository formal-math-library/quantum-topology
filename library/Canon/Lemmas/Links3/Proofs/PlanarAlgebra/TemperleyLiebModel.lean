import Canon.Lemmas.PlanarAlgebra.ShadedTemperleyLieb.PathGraph
import Canon.Published3.PlanarAlgebra.ShadedIso

/-!
# Temperley–Lieb planar algebras as models in boxes

A shaded planar algebra that is computed in the calculus of Temperley–Lieb boxes, through embeddings
onto all boxes, is the same as one with an official isomorphism with the Temperley–Lieb planar
algebra.  Both identify the elements with `2 n` marked points with the Temperley–Lieb algebra on `n`
strands, in the same way.

## Main results

* `Published3.Links.TemperleyLiebModel.boxModel_iff`: the models in boxes are the isomorphisms.
* `Published3.Links.TemperleyLiebModel.toTL_eq`: the elements of the Temperley–Lieb algebra.
-/

noncomputable section

open ShadedPlanar TemperleyLiebB

namespace Published3.Links.TemperleyLiebModel

universe u

variable {P : Colour → Type u} [∀ c, AddCommGroup (P c)] [∀ c, Module ℂ (P c)]
  {O : Operations P} {δ : ℝ} {e : ∀ c, P c →ₗ[ℂ] Boxes}

/-- An isomorphism with the Temperley–Lieb planar algebra computes a planar algebra in boxes. -/
theorem boxModel_of_iso (Φ : ShadedPlanarIso O (temperleyLieb δ))
    (h : ∀ c, e c = boxEmb (2 * c.2) ∘ₗ (Φ.toEquiv c).toLinearMap) : BoxModel O δ e := by
  obtain rfl : e = _ := funext h
  exact
    { injective := fun c => (boxEmb_injective _).comp (Φ.toEquiv c).injective
      range_eq := fun _ => LinearMap.range_comp_of_range_eq_top _ (LinearEquiv.range _)
      act_eq := fun T z => (congrArg (boxEmb _) (Φ.map_act T z)).trans
        ((boxModel_temperleyLieb δ).act_eq T fun i => Φ.toEquiv _ (z i)) }

/-- The pairings of which the elements of a model in boxes are the combinations. -/
def toPairings (M : BoxModel O δ e) (c : Colour) : P c ≃ₗ[ℂ] (Diagram 0 (2 * c.2) →₀ ℂ) :=
  (LinearEquiv.ofInjective (e c) (M.injective c)).trans
    ((LinearEquiv.ofEq _ _ (M.range_eq c)).trans
      (LinearEquiv.ofInjective (boxEmb (2 * c.2)) (boxEmb_injective _)).symm)

theorem boxEmb_toPairings (M : BoxModel O δ e) (c : Colour) (x : P c) :
    boxEmb (2 * c.2) (toPairings M c x) = e c x :=
  congrArg Subtype.val ((LinearEquiv.ofInjective (boxEmb (2 * c.2))
    (boxEmb_injective _)).apply_symm_apply _)

/-- **Temperley–Lieb planar algebras.** A planar algebra is computed in the calculus of boxes,
through embeddings `e` onto all boxes, exactly when `e` comes from an official isomorphism with the
Temperley–Lieb planar algebra, which is then unique. -/
theorem boxModel_iff : BoxModel O δ e ↔ ∃! Φ : ShadedPlanarIso O (temperleyLieb δ),
    ∀ c, e c = boxEmb (2 * c.2) ∘ₗ (Φ.toEquiv c).toLinearMap := by
  refine ⟨fun M => ⟨⟨toPairings M, fun {_ X Y} T x => boxEmb_injective _ ?_⟩, fun c =>
    LinearMap.ext fun x => (boxEmb_toPairings M c x).symm, fun ⟨Φ, _⟩ h => ?_⟩,
    fun ⟨Φ, h, _⟩ => boxModel_of_iso Φ h⟩
  · rw [boxEmb_toPairings, M.act_eq, (boxModel_temperleyLieb δ).act_eq]
    simp only [boxEmb_toPairings]
  · obtain rfl : Φ = toPairings M := funext fun c => LinearEquiv.ext fun x =>
      boxEmb_injective _ ((DFunLike.congr_fun (h c) x).symm.trans (boxEmb_toPairings M c x).symm)
    rfl

/-- A pairing of `2 n` points on one edge is the box of the pairing with the last `n` points bent to
the other edge. -/
theorem boxEmb_eq_bendBox {n : ℕ} (h : 0 + 2 * n = n + n) (v : Diagram 0 (2 * n) →₀ ℂ) :
    boxEmb (2 * n) v = bendBox n (Finsupp.domLCongr (R := ℂ) (TemperleyLieb.bend h) v) := by
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add v w hv hw => rw [map_add, map_add, map_add, hv, hw]
  | single D r =>
    rw [Finsupp.domLCongr_single, ← Finsupp.smul_single_one D, ← Finsupp.smul_single_one _ r,
      map_smul, map_smul, bendBox_single]
    refine congrArg (r • ·) (boxEmb_congr (two_mul n) (isRel_single D) (isRel_bendAll _)
      fun X Y => ?_)
    have hY : Sum.elim (colRestr 0 X) (colRestr (2 * n) Y) =
        Sum.elim (colRestr n fun t => Y (n + n - 1 - t)) (colRestr n Y) ∘
          TemperleyLieb.bendPoints h := by
      have key : ∀ z : Fin n ⊕ Fin n, Sum.elim (colRestr n fun t => Y (n + n - 1 - t))
          (colRestr n Y) z = Y (n + n - 1 - boundaryPos z) := by
        rintro (i | i)
        · rfl
        · exact congrArg Y (by simp only [boundaryPos]; omega)
      funext x
      rw [Function.comp_apply, key, TemperleyLieb.boundaryPos_bendPoints]
      rcases x with i | i
      · exact i.elim0
      · exact congrArg Y (by simp only [boundaryPos]; omega)
    rw [hY]
    change _ ↔ Compat ((TemperleyLieb.bendPoints h).conj D.1) _
    simp only [Compat, ← (TemperleyLieb.bendPoints h).forall_congr_right, Equiv.conj_apply,
      Equiv.symm_apply_apply, Function.comp_apply]

/-- **The Temperley–Lieb algebras.** The element of the Temperley–Lieb algebra on `n` strands that a
model in boxes gives to an element with `2 n` marked points is the official one. -/
theorem toTL_eq (M : BoxModel O δ e) (Φ : ShadedPlanarIso O (temperleyLieb δ))
    (h : ∀ c, e c = boxEmb (2 * c.2) ∘ₗ (Φ.toEquiv c).toLinearMap) (n : ℕ) :
    M.toTL n = Φ.toTL n :=
  LinearEquiv.ext fun x => M.toTL_eq
    ((DFunLike.congr_fun (h _) x).trans (boxEmb_eq_bendBox _ (Φ.toEquiv (false, n) x)))

end Published3.Links.TemperleyLiebModel

end
