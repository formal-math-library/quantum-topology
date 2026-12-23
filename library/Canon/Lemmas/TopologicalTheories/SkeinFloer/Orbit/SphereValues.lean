/-
The values of the cohomology of a sphere.
-/
import Canon.Lemmas.SingularCohomology.SphereClass
import Canon.Lemmas.SingularCohomology.Zero

/-!
# The cohomology modules of a space with a sphere class

Applied to the one-point space, a sphere class of positive degree `d` says that `Hᵈ` is free of
rank one, spanned by the class, and that the other positive degrees vanish.

## Main results

* `FarTopology.SkeinFloer.nonempty_equiv_of_isSphereClass`: `Hᵈ(S; R) ≃ₗ R`.
* `FarTopology.SkeinFloer.subsingleton_of_isSphereClass`: `Hⁿ(S; R) = 0` for `n ≠ 0, d`.
-/

open AlgebraicTopology

universe u w

noncomputable section

namespace FarTopology.SkeinFloer

variable {R : Type w} [CommRing R] {S : Type u} [TopologicalSpace S]

/-- The section of the second projection from the product with a point. -/
abbrev pointProdSection (S : Type u) [TopologicalSpace S] : C(S, PUnit.{u + 1} × S) :=
  (ContinuousMap.const S PUnit.unit).prodMk (ContinuousMap.id S)

/-- The second projection from the product with a point is inverted by its section. -/
theorem map_snd_map_pointProdSection {n : ℕ}
    (a : singularCohomologyB R (PUnit.{u + 1} × S) R n) :
    singularCohomologyB.map R R n (prodProjSnd PUnit.{u + 1} S)
      (singularCohomologyB.map R R n (pointProdSection S) a) = a := by
  rw [singularCohomologyB.map_map]
  exact LinearMap.congr_fun (singularCohomologyB.map_id R R n) a

/-- A space with a sphere class of positive degree `d` has `Hᵈ` free of rank one. -/
theorem nonempty_equiv_of_isSphereClass {d : ℕ} (hd : d ≠ 0) {x : singularCohomologyB R S R d}
    {e : S} (hx : IsSphereClass R d x e) : Nonempty (singularCohomologyB R S R d ≃ₗ[R] R) := by
  let one := constantCocycle R PUnit.{u + 1} (1 : R)
  let L : singularCohomologyB R PUnit.{u + 1} R 0 →ₗ[R] singularCohomologyB R S R (0 + d) :=
    (singularCohomologyB.map R R (0 + d) (pointProdSection S)).comp
      (((cupProductB (LinearMap.mul R R)).flip
        (singularCohomologyB.map R R d (prodProjSnd PUnit.{u + 1} S) x)).comp
          (singularCohomologyB.map R R 0 (prodProjFst PUnit.{u + 1} S)))
  have hsub := subsingleton_singularCohomology_of_subsingleton R PUnit.{u + 1} R
    (n := 0 + d) (by simpa using hd)
  have hL : Function.Bijective L := by
    constructor
    · rw [injective_iff_map_eq_zero]
      intro β hβ
      refine hx.unique PUnit.{u + 1} 0 0 β ?_
      refine (congrArg (· + _) (map_zero _)).trans ((zero_add _).trans ?_)
      refine (map_snd_map_pointProdSection _).symm.trans ?_
      exact (congrArg (singularCohomologyB.map R R (0 + d) (prodProjSnd PUnit.{u + 1} S)) hβ).trans
        (map_zero _)
    · intro c
      obtain ⟨α, β, h⟩ := hx.exists_eq PUnit.{u + 1} 0
        (singularCohomologyB.map R R (0 + d) (prodProjSnd PUnit.{u + 1} S) c)
      refine ⟨β, ?_⟩
      rw [Subsingleton.elim α 0, map_zero] at h
      refine (congrArg (singularCohomologyB.map R R (0 + d) (pointProdSection S))
        ((zero_add _).symm.trans h)).trans ?_
      rw [singularCohomologyB.map_map]
      exact LinearMap.congr_fun (singularCohomologyB.map_id R R (0 + d)) c
  exact Nat.zero_add d ▸ ⟨(LinearEquiv.ofBijective L hL).symm.trans
    (singularCohomologyZeroEquivOfPathConnected R PUnit.{u + 1} R)⟩

/-- A space with a sphere class of degree `d` has no cohomology in the other positive degrees. -/
theorem subsingleton_of_isSphereClass {d n : ℕ} {x : singularCohomologyB R S R d}
    {e : S} (hx : IsSphereClass R d x e) (h0 : n ≠ 0) (hn : n ≠ d) :
    Subsingleton (singularCohomologyB R S R n) := by
  refine subsingleton_of_forall_eq 0 fun c => ?_
  have := subsingleton_singularCohomology_of_subsingleton R PUnit.{u + 1} R (n := n) h0
  have key : singularCohomologyB.map R R n (prodProjSnd PUnit.{u + 1} S) c = 0 := by
    rcases lt_or_gt_of_ne hn with h | h
    · obtain ⟨α, hα⟩ := hx.low PUnit.{u + 1} n h
        (singularCohomologyB.map R R n (prodProjSnd PUnit.{u + 1} S) c)
      rw [← hα, Subsingleton.elim α 0, map_zero]
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' h.le
      have := subsingleton_singularCohomology_of_subsingleton R PUnit.{u + 1} R (n := m)
        (by omega)
      obtain ⟨α, β, hab⟩ := hx.exists_eq PUnit.{u + 1} m
        (singularCohomologyB.map R R (m + d) (prodProjSnd PUnit.{u + 1} S) c)
      rw [← hab, Subsingleton.elim α 0, Subsingleton.elim β 0, map_zero, map_zero, map_zero,
        LinearMap.zero_apply, add_zero]
  have h := congrArg (singularCohomologyB.map R R n (pointProdSection S)) key
  rw [map_zero, singularCohomologyB.map_map] at h
  exact ((LinearMap.congr_fun (singularCohomologyB.map_id R R n) c).symm.trans h)

end FarTopology.SkeinFloer
