/-
The filling systems of a surface with open boundaries as cells.
-/
import Canon.Lemmas.StatementNotions.OpenModuli.Filling.Proofs.Parts
import Canon.Lemmas.StatementNotions.OpenModuli.Filling.Purity
import Canon.Lemmas.StatementNotions.OpenModuli.Thick.Fillings
import Mathlib.Data.Set.Card.Arithmetic

/-!
# Filling systems as cells

The filling systems of a surface with open boundaries are families of filling systems of groups that
act on cyclically ordered sets, one for each component. So the poset of the filling systems is
acyclic, and its links are spheres.

## Main results

* `StatementNotions.OpenModuli.SurfaceFamily.exists_orderIso_fillingCell`: the cells.
* `StatementNotions.OpenModuli.SurfaceFamily.isAcyclicSet_fillings`: the poset is acyclic.
* `StatementNotions.OpenModuli.SurfaceFamily.exists_hasSphericalLinks`: the links are spheres.
-/

open Set Function Topology TopologicalSpace Manifold FareySet ChainFactorization
open scoped ContDiff

universe u

noncomputable section

namespace StatementNotions.OpenModuli

variable {L : Type u} {α β : OpenClosedBoundary L} {n : ℕ} (X : SurfaceFamily α β n)

/-- **The filling systems of a surface with open boundaries** are cells. -/
theorem SurfaceFamily.exists_orderIso_fillingCell :
    ∃ (ι : Type) (G C : ι → Type) (_ : ∀ i, Group (G i)) (_ : ∀ i, CircularOrder (C i))
      (_ : ∀ i, MulAction (G i) (C i)) (_ : ∀ i, IsFareyAction (G i) (C i)) (N : ℕ),
      (∀ i (x : C i), IsFreePart (G i) x) ∧ (∀ b : FillingCell G C, (arcs b).encard ≤ N) ∧
        Nonempty (X.Fillings ≃o FillingCell G C) := by
  let b : ExtendedSimplex n := (ExtendedSimplex.chart n).symm 0
  obtain ⟨κ, _, V, hV, hd, hcov, hP⟩ := X.exists_parts b
  obtain ⟨d, l, hl⟩ := X.exists_isCutSystem
  have key := fun a => (hP a).exists_orderIso (by
    obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin {i // range (l i).toFun ⊆ V a}
    exact ⟨n, _, ((isCutSystem_iff_forall hV hd hcov l).1 hl a).comp_equiv e.symm⟩)
  choose G C g c m f N hfree hN e using key
  have := Fintype.ofFinite κ
  refine ⟨_, G, C, g, c, m, f, ∑ a, N a, hfree, fun b => ?_,
    ⟨(OrderIso.setCongr _ _ (ext fun A => SurfaceFamily.isFilling_iff b)).trans
      ((fillingSystemsEquiv hV hd hcov (X.collarStrip b)).trans
        { toFun := fun x => ⟨fun a => ((e a).some (x a)).1, fun a => ((e a).some (x a)).2⟩
          invFun := fun b a => (e a).some.symm ⟨b.1 a, b.2 a⟩
          left_inv := fun x => funext fun a => (e a).some.symm_apply_apply _
          right_inv := fun b => Subtype.ext (funext fun a =>
            congrArg Subtype.val ((e a).some.apply_symm_apply _))
          map_rel_iff' := fun {x y} => ⟨fun h a => (e a).some.le_iff_le.1 (h a),
            fun h a => (e a).some.monotone (h a)⟩ })⟩⟩
  have h1 : arcs b = ⋃ a, Sigma.mk a '' {o | ∃ x y, s(x, y) ∈ b.1 a ∧
      o = translates (G a) x y} := by
    ext o
    simp only [arcs, mem_ofPred_eq, mem_iUnion, mem_image]
    constructor
    · rintro ⟨a, x, y, h, rfl⟩
      exact ⟨a, _, ⟨x, y, h, rfl⟩, rfl⟩
    · rintro ⟨a, _, ⟨x, y, h, rfl⟩, rfl⟩
      exact ⟨a, x, y, h, rfl⟩
  rw [h1]
  refine (encard_iUnion_le_of_fintype _).trans ?_
  push_cast
  exact Finset.sum_le_sum fun a _ => (encard_image_le _ _).trans (hN a _ (b.2 a))

section Poset

variable (K : Type*) [CommRing K] {P : Type*} [PartialOrder P] (e : P ≃o X.Fillings)

include e

/-- **The poset of the filling systems is acyclic.** -/
theorem SurfaceFamily.isAcyclicSet_fillings : IsAcyclicSet K (univ : Set P) := by
  obtain ⟨ι, G, C, _, _, _, _, N, hfree, hN, ⟨Φ⟩⟩ := X.exists_orderIso_fillingCell
  obtain ⟨d, κ, hκ⟩ := X.exists_isCutSystem
  have : Nonempty (FillingCell G C) :=
    ⟨Φ ⟨_, (isFilling_iff ((ExtendedSimplex.chart n).symm 0)).2 (hκ.isFillingSystem _)⟩⟩
  exact (isAcyclicSet_univ hN K hfree).of_orderIso (e.trans Φ) fun _ => Iff.rfl

/-- **The links of the filling systems are spheres.** -/
theorem SurfaceFamily.exists_hasSphericalLinks : ∃ dim : P → ℕ, HasSphericalLinks K dim := by
  obtain ⟨ι, G, C, _, _, _, _, N, hfree, hN, ⟨Φ⟩⟩ := X.exists_orderIso_fillingCell
  obtain ⟨dim, h⟩ := OpenModuli.exists_hasSphericalLinks hN K hfree
  exact ⟨_, h.of_orderIso (e.trans Φ)⟩

end Poset

end StatementNotions.OpenModuli
