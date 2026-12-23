/-
Isotopies of tangles and of the links of their closed components: changes of parametrisation and
smooth families of tangles induce equivalences of the links formed by the closed components.
-/
import Canon.Tangle.Isotopy
import Canon.Lemmas.Tangle.ClosedLink
import Canon.Lemmas.Knot.CurveFamily
import Canon.Lemmas.Knot.Reparam
import Canon.Lemmas.Tangle.Reparam

/-!
# The links of closed components under isotopy of tangles

The closed components of a tangle form a link of `Canon.Knot.Basic` (`TangleB.circleLink`). This
file compares the relations on tangles with those on links:

* `TangleB.IsReparam.equivalent_circleLink`: an orientation-preserving change of parametrisation
  of a tangle gives an equivalence of oriented links with unnumbered components;
* `TangleB.IsSmoothFamily.isotopic_circleLink`: the links of the members of a smooth family of
  tangles form an isotopy of links;
* `TangleB.FixedEndIsotopic.equivalent_circleLink`: fixed-end isotopic tangles have equivalent
  links of closed components;
* `TangleB.fixedEndIsotopic_ofLink_of_family`: conversely, an isotopy of links that stays in the
  open box is a fixed-end isotopy of the corresponding tangles without arcs.
-/

open Set
open scoped ContDiff Manifold

namespace TangleB

variable {a c : ℕ}

/-- A change of parametrisation of a tangle changes the link of its closed components by a
relabelling of the components and an isotopy: the two links are equivalent as oriented links
with unnumbered components. -/
theorem IsReparam.equivalent_circleLink {T T' : TangleB a c} (h : T.IsReparam T') :
    T.circleLink.Equivalent T'.circleLink := by
  obtain ⟨σ, τ, φ, ψ, -, -, -, hcirc⟩ := h
  have hpi : (0 : ℝ) < 2 * Real.pi := by positivity
  refine ⟨τ.symm, Knot.Link.isotopic_of_reparam
    (fun i t => 2 * Real.pi * ψ (τ.symm i) (t / (2 * Real.pi))) (fun i => ?_) (fun i t => ?_)
    (fun i t => ?_) (fun i t => ?_)⟩
  · exact contDiff_const.mul ((hcirc (τ.symm i)).1.1.comp (contDiff_id.div_const _))
  · have hd : HasDerivAt (fun s : ℝ => s / (2 * Real.pi)) (1 / (2 * Real.pi)) t := by
      simpa using (hasDerivAt_id t).div_const (2 * Real.pi)
    have hψ : HasDerivAt (ψ (τ.symm i)) (deriv (ψ (τ.symm i)) (t / (2 * Real.pi)))
        (t / (2 * Real.pi)) :=
      ((hcirc (τ.symm i)).1.1.differentiable (by simp)).differentiableAt.hasDerivAt
    have h1 : HasDerivAt (fun t : ℝ => 2 * Real.pi * ψ (τ.symm i) (t / (2 * Real.pi)))
        (2 * Real.pi * (deriv (ψ (τ.symm i)) (t / (2 * Real.pi)) * (1 / (2 * Real.pi)))) t :=
      (hψ.comp t hd).const_mul _
    rw [h1.deriv]
    have := (hcirc (τ.symm i)).1.2.1 (t / (2 * Real.pi))
    positivity
  · have h1 : (t + 2 * Real.pi) / (2 * Real.pi) = t / (2 * Real.pi) + 1 := by
      field_simp
    show 2 * Real.pi * ψ (τ.symm i) ((t + 2 * Real.pi) / (2 * Real.pi)) = _
    rw [h1, (hcirc (τ.symm i)).2.1]
    ring
  · show T'.circle i (t / (2 * Real.pi)) =
      T.circle (τ.symm i) (2 * Real.pi * ψ (τ.symm i) (t / (2 * Real.pi)) / (2 * Real.pi))
    have h1 := (hcirc (τ.symm i)).2.2 (t / (2 * Real.pi))
    rw [Equiv.apply_symm_apply] at h1
    rw [h1]
    congr 1
    field_simp

/-- The links of closed components of the members of a smooth family of tangles form an isotopy
of links. -/
theorem IsSmoothFamily.isotopic_circleLink {F : ℝ → TangleB a c} (hF : IsSmoothFamily F) :
    (F 0).circleLink.IsotopicB (F 1).circleLink := by
  refine ⟨fun u => (F u).circleLink, fun j => ?_, rfl, rfl⟩
  rw [Knot.Link.contMDiff_prod_iff_contDiff]
  have h : ContDiff ℝ ∞ fun p : ℝ × ℝ => (p.1, p.2 / (2 * Real.pi)) :=
    contDiff_fst.prodMk (contDiff_snd.div_const _)
  exact (hF.2.2.2 j).comp h

/-- Fixed-end isotopic tangles have equivalent links of closed components: the isotopy of the
tangles restricts to an isotopy of these links, up to the numbering and the parametrisation of
the components. -/
theorem FixedEndIsotopic.equivalent_circleLink {T T' : TangleB a c} (h : T.FixedEndIsotopic T') :
    T.circleLink.Equivalent T'.circleLink := by
  obtain ⟨F, hF, -, h0, h1⟩ := h
  exact h0.equivalent_circleLink.trans
    (hF.isotopic_circleLink.equivalent.trans h1.equivalent_circleLink)

/-- An isotopy of links all of whose stages lie in the open box of width `w` and height `h` is a
fixed-end isotopy between the tangles without arcs of its first and last stage. -/
theorem fixedEndIsotopic_ofLink_of_family {w h : ℝ} (hw : 0 < w) (hh : 0 < h)
    (F : ℝ → Knot.Link 𝓘(ℝ, ℝ × ℝ × ℝ) (ℝ × ℝ × ℝ) c)
    (hF : ∀ j, ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ × ℝ × ℝ) ∞
      fun p : ℝ × ℝ => F p.1 j p.2)
    (hbox : ∀ u j t, F u j t ∈ openBox w h) :
    (ofLink w h hw hh (F 0) (hbox 0)).FixedEndIsotopic (ofLink w h hw hh (F 1) (hbox 1)) := by
  refine ⟨fun u => ofLink w h hw hh (F u) (hbox u), ⟨fun _ => rfl, fun _ => rfl,
    fun i => i.elim0, fun j => ?_⟩, fun _ i => i.elim0, IsReparam.refl _, IsReparam.refl _⟩
  have h1 := Knot.Link.contMDiff_prod_iff_contDiff.1 (hF j)
  have h2 : ContDiff ℝ ∞ fun p : ℝ × ℝ => (p.1, 2 * Real.pi * p.2) :=
    contDiff_fst.prodMk (contDiff_const.mul contDiff_snd)
  exact h1.comp h2

end TangleB
