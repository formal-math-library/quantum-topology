import Canon.Lemmas.DerivedGeometry.DGModule.BarReplacement.AdaptedCover
import Canon.DerivedGeometry.DG.GroundAlgebra

/-!
# Complexes over a field are semifree

Over a field every complex, as a dg module over the ground algebra, is isomorphic to a semifree
one.

## Main results

* `SatakeTheory.exists_iso_semifree`
-/

universe u

open CategoryTheory DerivedGeometry

namespace SatakeTheory

section Iso

variable {k : Type u} [CommRing k] {R : DGAlgCat.{u} k} {M N : DGModule R}

/-- A map of dg modules from an additive map. -/
def dgModuleHom (f : M.carrier →+ N.carrier)
    (hsmul : ∀ (r : R.carrier) (x : M.carrier), f (r • x) = r • f x)
    (hmem : ∀ {n : ℤ} {x : M.carrier}, x ∈ M.deg n → f x ∈ N.deg n)
    (hd : ∀ x, f (M.d x) = N.d (f x)) : M ⟶ N where
  toLinearMap := { f with map_smul' := hsmul }
  map_mem := hmem
  map_d := hd

/-- A map of dg modules with an inverse function that keeps degrees is an isomorphism. -/
def dgModuleIso (f : M ⟶ N) (g : N.carrier → M.carrier)
    (hg : ∀ x, g (f.toLinearMap x) = x) (hf : ∀ y, f.toLinearMap (g y) = y)
    (hmem : ∀ {n : ℤ} {y : N.carrier}, y ∈ N.deg n → g y ∈ M.deg n) : M ≅ N where
  hom := f
  inv := dgModuleHom
    (AddMonoidHom.mk' g fun x y => by
      rw [← hg (g x + g y), map_add, hf, hf])
    (fun r y => show g (r • y) = r • g y by rw [← hg (r • g y), map_smul, hf])
    hmem
    (fun y => show g (N.d y) = M.d (g y) by rw [← hg (M.d (g y)), f.map_d, hf])
  hom_inv_id := DGModule.hom_ext hg
  inv_hom_id := DGModule.hom_ext hf

end Iso

/-- **Over a field every complex is isomorphic to a semifree one.** -/
theorem exists_iso_semifree {k : Type u} [Field k] (M : DGModule (groundAlgebra k).obj) :
    ∃ L : SemifreeModule (groundAlgebra k).obj, Nonempty (M ≅ L.toDGModule) := by
  obtain ⟨R⟩ := exists_adaptedCover M
  exact ⟨R.L, ⟨(dgModuleIso R.map R.sec (fun x => R.sec_map fun i => ⟨_, rfl⟩) R.map_sec
    R.sec_mem).symm⟩⟩

end SatakeTheory
