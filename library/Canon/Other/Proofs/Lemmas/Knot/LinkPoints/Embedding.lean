import Canon.Other.Proofs.Lemmas.Knot.LinkIsotopyExtension

/-!
# Links carried by an embedding of space

A smooth injective map of space into itself with injective derivatives carries links to links. An
isotopy becomes a smooth family of links, so isotopic links have isotopic images.

## Main definitions

* `Canon.Link.embedded`

## Main results

* `Canon.Link.IsIsotopic.embedded`, `Canon.Link.IsIsotopicUnoriented.embedded`
-/

noncomputable section

open Set Function
open scoped ContDiff

namespace Canon.Link

private abbrev Space := EuclideanSpace ℝ (Fin 3)

/-- The link carried by an embedding of space. -/
def embedded (L : Link) {Ψ : Space → Space} (hΨ : ContDiff ℝ ∞ Ψ) (hinj : Injective Ψ)
    (hd : ∀ x, Injective (fderiv ℝ Ψ x)) : Link where
  numComponents := L.numComponents
  curve i := Ψ ∘ L.curve i
  smooth i := hΨ.comp (L.smooth i)
  periodic i := (L.periodic i).comp _
  deriv_ne_zero i t := by
    rw [fderiv_comp_deriv t (hΨ.differentiable (by simp) _)
      ((L.smooth i).differentiable (by simp) t)]
    exact fun h => L.deriv_ne_zero i t (hd _ (h.trans (map_zero _).symm))
  eq_imp i j s t h := L.eq_imp i j s t (hinj h)

variable {Ψ : Space → Space} (hΨ : ContDiff ℝ ∞ Ψ) (hinj : Injective Ψ)
  (hd : ∀ x, Injective (fderiv ℝ Ψ x))

/-- Isotopic links have isotopic images. -/
theorem IsIsotopic.embedded {L L' : Link} (h : L.IsIsotopic L') :
    (L.embedded hΨ hinj hd).IsIsotopic (L'.embedded hΨ hinj hd) := by
  obtain ⟨e, ψ, g, H⟩ := h
  have hsm : ∀ u, ContDiff ℝ ∞ (ψ.toFun u) := fun u =>
    ψ.smooth.comp (contDiff_const.prodMk contDiff_id)
  have hleft : ∀ u, LeftInverse (ψ.invFun u) (ψ.toFun u) := ψ.left_inv
  have hdu : ∀ u x, Injective (fderiv ℝ (Ψ ∘ ψ.toFun u) x) := fun u x => by
    have hinv : Differentiable ℝ (ψ.invFun u) :=
      (ψ.smooth_inv.comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp)
    have hid := fderiv_comp x (hinv _) ((hsm u).differentiable (by simp) x)
    rw [(hleft u).comp_eq_id, fderiv_id] at hid
    rw [fderiv_comp x (hΨ.differentiable (by simp) _) ((hsm u).differentiable (by simp) x)]
    refine (hd _).comp fun a b hab => ?_
    have ha := congr($hid a)
    have hb := congr($hid b)
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at ha hb
    exact ha.trans ((congrArg _ hab).trans hb.symm)
  let M : ℝ → Link := fun u => L.embedded (hΨ.comp (hsm u)) (hinj.comp (hleft u).injective) (hdu u)
  have h1 : (L.embedded hΨ hinj hd).IsIsotopic (M 1) :=
    isIsotopic_of_family (n := L.numComponents) (a := 0) (b := 1)
      (H := fun i u t => Ψ (ψ.toFun u (L.curve i t)))
      (fun i => hΨ.comp (ψ.smooth.comp
        (contDiff_fst.prodMk ((L.smooth i).comp contDiff_snd))))
      (fun u _ => ⟨M u, Equiv.refl _, fun i => rfl⟩) (Equiv.refl _)
      (fun i => funext fun t => congrArg Ψ (ψ.map_zero _).symm) (Equiv.refl _) fun i => rfl
  refine h1.trans ⟨e, .refl, g, fun i t => ?_⟩
  exact congrArg Ψ (H i t)

/-- Links isotopic up to direction have images isotopic up to direction. -/
theorem IsIsotopicUnoriented.embedded {L L' : Link} (h : L.IsIsotopicUnoriented L') :
    (L.embedded hΨ hinj hd).IsIsotopicUnoriented (L'.embedded hΨ hinj hd) := by
  obtain ⟨r, hr⟩ := h
  have h' : ((L.embedded hΨ hinj hd).reverseComponents r).IsIsotopic
      ((L.reverseComponents r).embedded hΨ hinj hd) := by
    refine ⟨Equiv.refl _, .refl, fun _ => .id, fun i t => ?_⟩
    exact (apply_ite Ψ (r i = true) (L.curve i (-t)) (L.curve i t)).symm
  exact ⟨r, h'.trans (hr.embedded hΨ hinj hd)⟩

end Canon.Link

end
