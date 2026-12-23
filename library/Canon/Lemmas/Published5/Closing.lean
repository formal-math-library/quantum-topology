/-
Three-manifolds that are closed with balls.
-/
import Canon.Lemmas.Manifold.GluedManifold
import Canon.Lemmas.Published5.CappedClopen
import Canon.Published5.RicciSurgery.Removable

/-!
# Closing a part of a three-manifold with balls

* `Published5.RicciSurgery.IsClosing.isLocalDiffeomorph`,
  `Published5.RicciSurgery.IsClosing.injective`: the closed part is an open part of the new
  manifold.
* `Published5.RicciSurgery.IsClosing.of_isClosed`: a part without boundary needs no balls.
* `Published5.RicciSurgery.IsClosing.top`: in particular the whole manifold needs none.
-/

open scoped Manifold ContDiff
open TopologicalSpace

namespace Published5.RicciSurgery.IsClosing

variable {M N : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [TopologicalSpace N] [T2Space N]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N] {K : Opens M} {φ : K → N}

/-- A part that is closed with balls is mapped to the new manifold by a local diffeomorphism. -/
theorem isLocalDiffeomorph (h : IsClosing φ) : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ φ :=
  let ⟨_, _, _, _, h⟩ := h
  h.isLocalDiffeomorph

/-- A part that is closed with balls is embedded into the new manifold. -/
theorem injective (h : IsClosing φ) : Function.Injective φ :=
  let ⟨_, _, _, _, h⟩ := h
  h.injective

/-- A closed part needs no balls. -/
theorem of_isClosed (hK : IsClosed (K : Set M)) (hφ : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ φ)
    (hφ' : Function.Bijective φ) : IsClosing φ :=
  ⟨0, 2, fun i => i.elim0, fun i => i.elim0, isCapped_of_isClopen one_lt_two _ hK hφ hφ' _⟩

variable (M) in
/-- A three-manifold that is kept as a whole is closed. -/
theorem top : IsClosing (Subtype.val : (⊤ : Opens M) → M) :=
  .of_isClosed isClosed_univ (Manifold.isLocalDiffeomorph_subtype_val ⊤)
    ⟨Subtype.val_injective, fun x => ⟨⟨x, trivial⟩, rfl⟩⟩

end Published5.RicciSurgery.IsClosing
