import Canon.Lemmas.OpenClosedTFT.Data.Euler
import Canon.Published3.OpenClosed.Invariants

/-!
# The invariants of open-closed surfaces

The proofs about open-closed field theories describe a surface by a combinatorial datum.  For
finitely many circles and intervals the data are the official invariants of an open-closed surface.

## Main definitions and results

* `Published3.Links.surfaceDatumEquiv`: the data are the official invariants.
* `Published3.Links.surfaceDatumIsoEquiv`: their isomorphisms agree.
* `Published3.Links.surfaceDatumEquiv_disjointUnion`: their disjoint unions agree.
* `Published3.Links.boundaryCount_surfaceDatumEquiv`,
  `Published3.Links.eulerChar_surfaceDatumEquiv`: the numbers of boundary circles and the Euler
  characteristics agree.
-/

universe u v

open OpenClosedTFT

namespace Published3.Links

variable {γ γ' : Type u} {α α' : Type v} [Finite γ] [Finite α] [Finite γ'] [Finite α']

/-- **The data of open-closed surfaces** are the official invariants. -/
def surfaceDatumEquiv : SurfaceDatum.{u, v, 0} γ α ≃ OpenClosedInvariants γ α where
  toFun d :=
    { Component := d.Comp
      finite := d.finite
      circleComponent := d.circ
      intervalComponent := d.intv
      next := d.succ
      intervalComponent_next := d.intv_succ
      windows := d.windows
      genus := d.genus }
  invFun S :=
    { Comp := S.Component
      finite := S.finite
      circ := S.circleComponent
      intv := S.intervalComponent
      succ := S.next
      intv_succ := S.intervalComponent_next
      windows := S.windows
      genus := S.genus }
  left_inv _ := rfl
  right_inv _ := rfl

/-- **The isomorphisms of the data** are the official ones. -/
def surfaceDatumIsoEquiv (d e : SurfaceDatum.{u, v, 0} γ α) :
    d.Iso e ≃ (surfaceDatumEquiv d).Iso (surfaceDatumEquiv e) where
  toFun f := ⟨f.compEquiv, f.circ_eq, f.intv_eq, f.succ_eq, f.windows_eq, f.genus_eq⟩
  invFun f := ⟨f.component, f.circleComponent, f.intervalComponent, f.next, f.windows, f.genus⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- **The disjoint unions agree.** -/
theorem surfaceDatumEquiv_disjointUnion (d : SurfaceDatum.{u, v, 0} γ α)
    (e : SurfaceDatum.{u, v, 0} γ' α') :
    surfaceDatumEquiv (d.disjointUnion e) =
      (surfaceDatumEquiv d).disjointUnion (surfaceDatumEquiv e) := rfl

/-- **The numbers of boundary circles agree.** -/
theorem boundaryCount_surfaceDatumEquiv (d : SurfaceDatum.{u, v, 0} γ α) (p : d.Comp) :
    (surfaceDatumEquiv d).boundaryCount p = d.boundaryCount p := rfl

/-- **The Euler characteristics agree.** -/
theorem eulerChar_surfaceDatumEquiv (d : SurfaceDatum.{u, v, 0} γ α) (p : d.Comp) :
    (surfaceDatumEquiv d).eulerChar p = d.eulerChar p := rfl

end Published3.Links
