/-
A family of germs over a space of parameters descends to the base.
-/
import Canon.Lemmas.TopologicalTheories.SkeinFloer.ConstantSheafCriterion
import Mathlib.Topology.LocallyConstant.Basic

/-!
# Descent of a family of germs along connected fibres

Let `g : Y ⟶ X` have connected fibres (points with a choice of polarisation over points of the
representation variety) and `L` a sheaf on `X`. A germ of `L` at `g z` for each `z`, near each
point the germs of one section, does not depend on the point of the fibre.

## Main results

* `FarTopology.SkeinFloer.fibreGerm_eq_of_connected`: independence of the point of the fibre.
-/

universe u

open CategoryTheory TopologicalSpace Opposite

noncomputable section

namespace FarTopology.SkeinFloer

variable {R : Type u} [Ring R] {X Y : TopCat.{u}} (g : Y ⟶ X)
  (L : TopCat.Sheaf (ModuleCat.{u} R) X) (ι : ∀ z : Y, L.presheaf.stalk (g z))

/-- A family of germs that is near every point given by sections takes one value on each connected
fibre. -/
theorem fibreGerm_eq_of_connected (hg : ∀ x, IsPreconnected (g ⁻¹' {x}))
    (hι : ∀ z, ∃ (W : Opens Y) (_ : z ∈ W) (U : Opens X) (s : L.presheaf.obj (op U)),
      ∀ z', z' ∈ W → ∃ h : g z' ∈ U, L.presheaf.germ U (g z') h s = ι z')
    {z z' : Y} (h : g z' = g z) : h ▸ ι z' = ι z := by
  let φ : g ⁻¹' {g z} → L.presheaf.stalk (g z) := fun p => (p.2 : g p.1 = g z) ▸ ι p.1
  have key : ∀ (y : Y) (x' : X) (e : g y = x') (U : Opens X) (s : L.presheaf.obj (op U))
      (hy : g y ∈ U), L.presheaf.germ U (g y) hy s = ι y →
        (e ▸ ι y : L.presheaf.stalk x') = L.presheaf.germ U x' (e ▸ hy) s := by
    intro y x' e U s hy hs
    subst e
    exact hs.symm
  have hloc : IsLocallyConstant φ := (IsLocallyConstant.iff_exists_open φ).2 fun p => by
    obtain ⟨W, hW, U, s, hs⟩ := hι p.1
    refine ⟨Subtype.val ⁻¹' (W : Set Y), W.isOpen.preimage continuous_subtype_val, hW,
      fun q hq => ?_⟩
    obtain ⟨hqU, hq'⟩ := hs q.1 hq
    obtain ⟨hpU, hp'⟩ := hs p.1 hW
    exact (key q.1 (g z) q.2 U s hqU hq').trans (key p.1 (g z) p.2 U s hpU hp').symm
  have : PreconnectedSpace (g ⁻¹' {g z}) := Subtype.preconnectedSpace (hg _)
  exact hloc.apply_eq_of_preconnectedSpace ⟨z', h⟩ ⟨z, rfl⟩

end FarTopology.SkeinFloer
