/-
Dehn fillings depend on the slope curves only through their slopes: not on the parametrisation or
the direction of the curves, nor on their position within an isotopy class.
-/
import Canon.Lemmas.Manifold3.DehnFillingUnique
import Canon.Lemmas.Topology.SolidTorusIsotopy

/-!
# Dehn fillings and slopes

In `Manifold3.IsDehnFilling N T c M` a slope on the torus `T i` is given by a parametrised closed
curve `c i`. The Dehn fillings only depend on the slope of the curve:

* `Manifold3.IsDehnFilling.comp_homeomorph`: composing the curves with homeomorphisms of the
  circle does not change the Dehn fillings;
* `Manifold3.IsDehnFilling.of_inv_curve`: in particular the curves may be run backwards;
* `Manifold3.IsDehnFilling.of_isotopy`: moving the curves by isotopies of the tori does not
  change the Dehn fillings.

In each case the solid tori are reglued after a homeomorphism of `D² × S¹` that keeps the boundary
torus (`Manifold3.IsDehnFillingGluing.comp_homeomorph`).
-/

open Set Topology Metric

namespace Manifold3

open SolidTorusExtension

variable {ι : Type*} [Finite ι] {N M : Type*} [TopologicalSpace N] [TopologicalSpace M]

/-- Gluing maps of a Dehn filling stay gluing maps when the solid tori are reparametrised by
homeomorphisms of `D² × S¹` that keep the distance to the core; the slope curves become the
images of the new meridians. -/
theorem IsDehnFillingGluing.comp_homeomorph {j : N → M}
    {g : ι → closedBall (0 : ℂ) 1 × Circle → M} {T : ι → Set N} {c c' : ι → Circle → N}
    (h : IsDehnFillingGluing j g T c)
    (σ : ι → closedBall (0 : ℂ) 1 × Circle ≃ₜ closedBall (0 : ℂ) 1 × Circle)
    (hσ : ∀ i x, ‖((σ i x).1 : ℂ)‖ = ‖(x.1 : ℂ)‖)
    (hc : ∀ i u, g i (σ i (solidTorusMeridian u)) = j (c' i u)) :
    IsDehnFillingGluing j (fun i => g i ∘ σ i) T c' := by
  obtain ⟨hj, hg, hdisj, hcov, hint, hbd, -⟩ := h
  have hrange : ∀ i, range (g i ∘ σ i) = range (g i) := fun i => by
    rw [range_comp, (σ i).surjective.range_eq, image_univ]
  refine ⟨hj, fun i => (hg i).comp (σ i).isClosedEmbedding,
    fun i k hik => by rw [hrange, hrange]; exact hdisj i k hik, by simpa only [hrange] using hcov,
    fun i => by rw [hrange]; exact hint i, fun i => ?_, hc⟩
  rw [← hbd i, image_comp]
  congr 1
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact (hσ i y).trans hy
  · intro hx
    refine ⟨(σ i).symm x, ?_, (σ i).apply_symm_apply x⟩
    have := hσ i ((σ i).symm x)
    rw [(σ i).apply_symm_apply] at this
    exact this.symm.trans hx

/-- The circle as the unit sphere of the complex plane. -/
def circleHomeomorphSphere : Circle ≃ₜ sphere (0 : ℂ) 1 where
  toFun u := ⟨(u : ℂ), mem_sphere_zero_iff_norm.2 u.norm_coe⟩
  invFun z := toCircle (z : ℂ) (mem_sphere_zero_iff_norm.1 z.2)
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := continuous_subtype_val.subtype_mk _
  continuous_invFun := continuous_subtype_val.subtype_mk _

/-- A homeomorphism of the circle extends, by coning, to a homeomorphism of the closed unit disc
which keeps the distance to the centre. -/
theorem exists_homeomorph_disc_of_circle (ρ : Circle ≃ₜ Circle) :
    ∃ ρ' : closedBall (0 : ℂ) 1 ≃ₜ closedBall (0 : ℂ) 1,
      (∀ w, ‖((ρ' w : closedBall (0 : ℂ) 1) : ℂ)‖ = ‖(w : ℂ)‖) ∧
      ∀ u : Circle, ρ' (circleToDisc u) = circleToDisc (ρ u) := by
  let f : sphere (0 : ℂ) 1 ≃ₜ sphere (0 : ℂ) 1 :=
    (circleHomeomorphSphere.symm.trans ρ).trans circleHomeomorphSphere
  refine ⟨Homeomorph.radialExtensionClosedBall f, fun w => ?_, fun u => ?_⟩
  · rw [Homeomorph.coe_radialExtensionClosedBall, Homeomorph.norm_radialExtension]
  · apply Subtype.ext
    rw [Homeomorph.coe_radialExtensionClosedBall]
    exact Homeomorph.radialExtension_of_mem_sphere f (circleHomeomorphSphere u)

/-- A Dehn filling does not depend on the parametrisation of the slope curves: composing each
curve `c i` with a homeomorphism `ρ i` of the circle gives the same Dehn fillings. -/
theorem IsDehnFilling.comp_homeomorph {T : ι → Set N} {c : ι → Circle → N}
    (h : IsDehnFilling N T c M) (ρ : ι → Circle ≃ₜ Circle) :
    IsDehnFilling N T (fun i u => c i (ρ i u)) M := by
  obtain ⟨hN, hT, j, g, hg⟩ := h
  choose ρ' hρn hρb using fun i => exists_homeomorph_disc_of_circle (ρ i)
  refine ⟨hN, hT, j, _, hg.comp_homeomorph (fun i => (ρ' i).prodCongr (Homeomorph.refl Circle))
    (fun i x => hρn i x.1) fun i u => ?_⟩
  have h1 : ((ρ' i).prodCongr (Homeomorph.refl Circle)) (solidTorusMeridian u) =
      solidTorusMeridian (ρ i u) := Prod.ext (hρb i u) rfl
  rw [h1]
  exact hg.2.2.2.2.2.2 i (ρ i u)

/-- A slope is a curve without direction: running some of the slope curves backwards does not
change the Dehn fillings. -/
theorem IsDehnFilling.of_inv_curve {T : ι → Set N} {c c' : ι → Circle → N}
    (h : IsDehnFilling N T c M) (hc : ∀ i, c' i = c i ∨ c' i = fun u => c i u⁻¹) :
    IsDehnFilling N T c' M := by
  classical
  have h' := h.comp_homeomorph fun i =>
    if c' i = c i then Homeomorph.refl Circle else Homeomorph.inv Circle
  have e : (fun i u => c i ((if c' i = c i then Homeomorph.refl Circle
      else Homeomorph.inv Circle) u)) = c' := by
    funext i u
    by_cases hi : c' i = c i
    · rw [if_pos hi, hi]
      rfl
    · rw [if_neg hi, (hc i).resolve_left hi]
      rfl
  rwa [e] at h'

/-- A Dehn filling depends on the slope curves only up to isotopy on the tori. If, for each `i`,
`H i` is an isotopy of the subspace `T i` (a continuous family of bijections of `T i`, starting
at the identity) and the curve `c' i` is the image of the curve `c i` under the end of the
isotopy, then every Dehn filling along the curves `c i` is a Dehn filling along the curves
`c' i`. -/
theorem IsDehnFilling.of_isotopy {T : ι → Set N} {c c' : ι → Circle → N}
    (h : IsDehnFilling N T c M)
    (H : ∀ i, unitInterval × T i → T i) (hH : ∀ i, Continuous (H i))
    (hbij : ∀ i t, Function.Bijective fun x => H i (t, x)) (h0 : ∀ i x, H i (0, x) = x)
    (hc : ∀ i u, ∃ y : T i, (y : N) = c i u ∧ (H i (1, y) : N) = c' i u) :
    IsDehnFilling N T c' M := by
  obtain ⟨hN, hT, j, g, hg⟩ := h
  have hj := hg.1
  have hbd := hg.2.2.2.2.2.1
  have hm := hg.2.2.2.2.2.2
  have ha : ∀ i, ∃ a : Circle × Circle ≃ₜ T i, ∀ p, j (a p) = g i (torusToSolidTorus p) :=
    fun i => exists_homeomorph_of_range_eq_image
      ((hg.2.1 i).isEmbedding.comp isEmbedding_torusToSolidTorus) hj.isEmbedding
      (by rw [range_comp, range_torusToSolidTorus, hbd])
  choose a ha using ha
  have hσ : ∀ i, ∃ σ : closedBall (0 : ℂ) 1 × Circle ≃ₜ closedBall (0 : ℂ) 1 × Circle,
      (∀ x, ‖((σ x).1 : ℂ)‖ = ‖(x.1 : ℂ)‖) ∧
      ∀ u v : Circle, σ (circleToDisc u, v) =
        torusToSolidTorus ((a i).symm (H i (1, a i (u, v)))) := by
    intro i
    refine exists_homeomorph_of_isotopy (fun p => (a i).symm (H i (p.1, a i p.2))) ?_ ?_ ?_
    · exact (a i).symm.continuous.comp ((hH i).comp
        (continuous_fst.prodMk ((a i).continuous.comp continuous_snd)))
    · intro t
      exact (a i).symm.bijective.comp ((hbij i t).comp (a i).bijective)
    · intro x
      simp [h0]
  choose σ hσn hσb using hσ
  refine ⟨hN, hT, j, _, hg.comp_homeomorph σ hσn fun i u => ?_⟩
  obtain ⟨y, hy, hy'⟩ := hc i u
  have h1 : a i (u, 1) = y := by
    apply Subtype.ext
    rw [hy]
    exact hj.injective ((ha i (u, 1)).trans (hm i u))
  change g i (σ i (circleToDisc u, 1)) = j (c' i u)
  rw [hσb i u 1, ← ha i, Homeomorph.apply_symm_apply, h1, hy']

end Manifold3
