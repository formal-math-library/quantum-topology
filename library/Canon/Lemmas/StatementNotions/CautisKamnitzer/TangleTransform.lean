/-
The functor of a tangle diagram is the transform of its kernel.
-/
import Canon.Lemmas.StatementNotions.CautisKamnitzer.CompositeTransforms

/-!
# The functor of a tangle diagram

A tangle diagram is scanned from the top to the bottom, and the Fourier–Mukai transforms of its
caps, cups and crossings are composed along the way.  The functor which arises is the transform of
the kernel of the diagram.

## Main definitions

* `FurtherTheory.TangleKernel.tangleFunctor`: the functor.

## Main results

* `FurtherTheory.TangleKernel.nonempty_transform_tangleKernel_iso`: it is the transform.
-/

open CategoryTheory AlgebraicGeometry CautisKamnitzer

noncomputable section

namespace FurtherTheory.TangleKernel

open EquivariantSheaf Diagram.Layered StatementNotions.CautisKamnitzer

variable {N : ℕ} (s : ℤ) (w : Fin 2 → ℤ)

/-- The composite of the transforms of a sequence of layers, from the top down. -/
def pathFunctor : ∀ {u : List Bool} (ls : List TangleLayer) {v : List Bool}, IsTanglePath u ls v →
    (∀ l ∈ ls, (l.cod opposite PEmpty.elim).length ≤ N) → ∀ (hv : v.length ≤ N) (hu : u.length ≤ N),
      BoundedDerived (chartDiagram hv (-2 * s) w) ⥤ BoundedDerived (chartDiagram hu (-2 * s) w)
  | u, [], v, h, _, hv, _ => match v, (h : u = v), hv with
    | _, rfl, hv => 𝟭 _
  | u, l :: ls, v, h, hN, hv, hu => match u, h.1, hu with
    | _, rfl, hu =>
      pathFunctor ls h.2 (fun l hl => hN l (by simp [hl])) hv (hN l (by simp)) ⋙
        transform (layerKernel s w l (hN l (by simp)) hu)

/-- **The functor of a tangle diagram** with `v` on top and `u` at the bottom, from `D(Y_{|v|})` to
`D(Y_{|u|})`: the diagram is scanned from the top to the bottom, and the transforms of the kernels
of its pieces are composed along the way. -/
def tangleFunctor {u v : List Bool} (D : TangleDiagram u v) (hN : D.width ≤ N) :
    BoundedDerived (chartDiagram ((TangleDiagram.length_le_width D).2.trans hN) (-2 * s) w) ⥤
      BoundedDerived (chartDiagram ((TangleDiagram.length_le_width D).1.trans hN) (-2 * s) w) :=
  pathFunctor s w D.1 D.2 (TangleDiagram.width_le_iff.1 hN).2 _ _

/-- The transform of the kernel of a sequence of layers is the composite of the transforms. -/
theorem nonempty_transform_pathKernel_iso {u : List Bool} (ls : List TangleLayer) {v : List Bool}
    (h : IsTanglePath u ls v) (hN : ∀ l ∈ ls, (l.cod opposite PEmpty.elim).length ≤ N)
    (hv : v.length ≤ N) (hu : u.length ≤ N) :
    Nonempty (transform (pathKernel s w ls h hN hv hu) ≅ pathFunctor s w ls h hN hv hu) := by
  induction ls generalizing u with
  | nil =>
    obtain rfl : u = v := h
    exact nonempty_transform_diagonalKernel_iso s w hv
  | cons l ls ih =>
    obtain ⟨rfl, h'⟩ := id h
    obtain ⟨e⟩ := ih h' (fun l hl => hN l (by simp [hl])) (hN l (by simp))
    obtain ⟨-, ⟨e'⟩⟩ := nonempty_convolve_assoc_and_transform_convolve
      (pathKernel s w ls h' (fun l hl => hN l (by simp [hl])) hv (hN l (by simp)))
      (layerKernel s w l (hN l (by simp)) hu) (diagonalKernel s w hu)
    exact ⟨e' ≪≫ Functor.isoWhiskerRight e _⟩

/-- **The functor of a tangle diagram is the transform of its kernel.** -/
theorem nonempty_transform_tangleKernel_iso {u v : List Bool} (D : TangleDiagram u v)
    (hN : D.width ≤ N) :
    Nonempty (transform (tangleKernel s w D hN) ≅ tangleFunctor s w D hN) :=
  nonempty_transform_pathKernel_iso s w D.1 D.2 _ _ _

end FurtherTheory.TangleKernel

end
