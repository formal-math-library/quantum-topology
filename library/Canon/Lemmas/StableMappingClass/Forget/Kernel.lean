/-
A closed surface of genus at least two has a non-trivial push of the point.
-/
import Canon.Lemmas.Surface.PointPush.Centre
import Canon.Lemmas.Surface.PointPush.CentreTrivial
import Canon.Lemmas.Surface.PointPush.Hom
import Canon.Lemmas.Surface.StandardGroup

/-!
# A non-trivial push of the point

For a closed surface of genus at least two the fundamental group is non-trivial with trivial
centre, so some push of the point is a non-trivial class; forgetting the point loses it.

## Main results

* `StableMappingClass.exists_pointPush_ne_one`.
-/

open scoped Manifold ContDiff
open Set

namespace StableMappingClass

open Surface (surfaceRelator)

/-- The group with the surface relator of positive genus is not trivial. -/
private theorem nontrivial_surfaceRelator {g : ℕ} (hg : 0 < g) :
    Nontrivial (PresentedGroup {surfaceRelator g}) := by
  let f : Fin g ⊕ Fin g → Multiplicative ℤ := fun _ => Multiplicative.ofAdd 1
  have h : ∀ r ∈ ({surfaceRelator g} : Set _), FreeGroup.lift f r = 1 := by
    rintro _ rfl
    rw [surfaceRelator, map_list_prod, List.map_ofFn]
    exact List.prod_eq_one fun a ha => by
      obtain ⟨i, rfl⟩ := List.mem_ofFn.1 ha
      simp
  refine ⟨PresentedGroup.of (Sum.inl ⟨0, hg⟩), 1, fun he => ?_⟩
  have := congrArg (PresentedGroup.toGroup h) he
  simp [f] at this

/-- **Some push of the point is not trivial.** -/
theorem exists_pointPush_ne_one {S : Type} [TopologicalSpace S] [T2Space S]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] [IsManifold (𝓡 2) ∞ S]
    (o : Manifold.Orientation (𝓡 2) S) {g : ℕ} (hS : Surface.IsOfType S g 0 0) (hg : 2 ≤ g)
    (x : S) : ∃ γ : FundamentalGroup S x,
      Surface.Mod.pointPush o x BoundarylessManifold.isInteriorPoint γ ≠ 1 := by
  obtain ⟨f⟩ := hS.nonempty_homotopyEquiv (Surface.isOfType_of_homeomorph_standard
    (g := g) (Homeomorph.refl _)) rfl
  obtain ⟨e⟩ := Surface.nonempty_fundamentalGroup_standard_mulEquiv g (f x)
  have := nontrivial_surfaceRelator (g := g) (by omega)
  have : Nontrivial (FundamentalGroup S x) :=
    ((FundamentalGroup.mulEquivOfHomotopyEquiv f x).trans e).toEquiv.nontrivial
  obtain ⟨γ, hγ⟩ := exists_ne (1 : FundamentalGroup S x)
  obtain ⟨F, -, hFs, hF0, _, q, hq, hφ, hc0⟩ :=
    Surface.Mod.isPointPush_pointPush o x BoundarylessManifold.isInteriorPoint γ
  refine ⟨γ, fun hP => hγ ?_⟩
  have hc := Surface.PointPush.fromPath_mem_center_of_isotopy o hFs hF0 hq
    (Surface.Mod.mk_eq_mk_iff.1 ((hφ.trans hP).trans (QuotientGroup.mk_one _).symm))
  rwa [hc0, hS.center_fundamentalGroup_eq_bot (by omega) x, Subgroup.mem_bot] at hc

end StableMappingClass
