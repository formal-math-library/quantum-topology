/-
The values of Type P of an equivariant map are those with a fixed point.
-/
import Canon.AlgebraicTopology.StableHomotopy.TypeP
import Canon.Lemmas.StableHomotopy.ExpTorsor
import Canon.Lemmas.StableHomotopy.FiberLift

/-!
# Type P means a fixed point

A `ℤ(1)`-torsor with involution has Type P or Type N, and the involution has a fixed point in the
first case only (Freed–Hopkins, Example B.5).  Here the torsor is the one that an equivariant map of
spectra assigns to a class.

## Main results

* `GSpectrum.Hom.hasTypePAt_iff_exists_fiberAct_eq`
-/

open SequentialSpectrum

namespace GSpectrum.Hom

variable {A Y : GSpectrum.{0} ℤˣ} (p : A ⟶ Y) (m : ℤ)

/-- **Type P means a fixed point.**  Let `π_{m+1} Y` be the group `ℤ(1)` of periods of the
exponential, inverted by the involution.  The value of an equivariant map `p : A ⟶ Y` on a class
`s` has Type P exactly when `p` has no monodromy, that is, vanishes on `π_{m+1} A`, and the
involution fixes one of the classes over `s` in the homotopy fibre. -/
theorem hasTypePAt_iff_exists_fiberAct_eq (s : A.toSequentialSpectrum.homotopyGroup m)
    (κ : Y.toSequentialSpectrum.homotopyGroup (m + 1) →* Multiplicative ℂ)
    (hκ : Function.Injective κ)
    (hκr : Set.range κ = {ζ | Complex.exp (Multiplicative.toAdd ζ) = 1})
    (hinv : ∀ z : Y.toSequentialSpectrum.homotopyGroup (m + 1),
      SequentialSpectrum.Hom.homotopyGroupMap (Y.actMap (-1)) (m + 1) z = z⁻¹) :
    p.HasTypePAt m s ↔ (∀ v, SequentialSpectrum.Hom.homotopyGroupMap p.hom (m + 1) v = 1) ∧
      ∃ x, SequentialSpectrum.Hom.homotopyGroupMap (fiberProj p.hom) m x = s ∧
        SequentialSpectrum.Hom.homotopyGroupMap (p.fiberAct (-1)) m x = x := by
  constructor
  · rintro ⟨r, κ', e, hr, hκ', -, he, h⟩
    obtain ⟨x, hx, hfix⟩ :=
      (Complex.existsUnique_fixed_of_bijOn_exp_fiber hr he fun x hx => (h x hx).1).exists
    refine ⟨fun v => (Y.toSequentialSpectrum.loopHomotopyGroupEquiv m).symm.injective ?_,
      x, hx, hfix⟩
    refine Complex.injective_of_map_mul_eq_add hκ' (fun a => ((h x hx).2 a).2) ?_
    rw [map_one, map_one]
    exact fiberBoundary_homotopyGroupMap p.hom m v
  · rintro ⟨hp, x, rfl, hfix⟩
    let ε := Y.toSequentialSpectrum.loopHomotopyGroupEquiv m
    obtain ⟨e, he, h⟩ := Complex.exists_bijOn_exp_fiber_of_fixed (fiberBoundary p.hom m)
      (SequentialSpectrum.Hom.homotopyGroupMap (p.fiberAct (-1)) m)
      {y | SequentialSpectrum.Hom.homotopyGroupMap (fiberProj p.hom) m y =
        SequentialSpectrum.Hom.homotopyGroupMap (fiberProj p.hom) m x}
      (fiberBoundary_injective_of_forall_eq_one _ m hp) κ hκ hκr x
      (fun y => ⟨fun hy => exists_fiberBoundary_mul_eq _ m hy.symm, fun ⟨a, ha⟩ => ha ▸
        homotopyGroupMap_fiberProj_fiberBoundary_mul _ m a x⟩)
      (fun a => (homotopyGroupMap_fiberMap_fiberBoundary_mul m _ _ _ a x).trans
        (congrArg₂ (fun u v => fiberBoundary _ m u * v) (hinv a) hfix)) one_pos
    refine ⟨1, κ.comp ε.toMonoidHom, e, one_pos, hκ.comp ε.injective, ?_, he,
      fun y hy => ⟨(h y hy).1, fun a => ?_⟩⟩
    · rw [← hκr]
      exact ε.surjective.range_comp κ
    · simpa [fiberBoundary, ε] using (h y hy).2 (ε a)

end GSpectrum.Hom
