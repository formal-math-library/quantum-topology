import Canon.Other.Proofs.Lemmas.Manifold.Surface.BoundingPairTorelli

/-!
# Bounding pair maps fix first homology

A bounding pair map induces the identity on the first homology of the complement of the marked
points and on that of the surface. For the latter the marked points are forgotten: a bounding pair
away from some points is one away from fewer.

## Main results

* `Canon.IsBoundingPair.singularHomologyMap_complMap`,
  `Canon.IsBoundingPair.singularHomologyMap_map`;
* `Canon.IsBoundingPair.of_subset`.
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff

namespace Canon.IsBoundingPair

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace H M] [IsManifold I ∞ M]
  {o : ManifoldOrientation I M} {P : Set M} {h : ℕ} {a b : ℝ × ℝ → M}

omit [I.Boundaryless] [T2Space M] in
/-- A bounding pair away from some points is one away from fewer. -/
theorem of_subset (hab : IsBoundingPair o P h a b) {Q : Set M} (hQ : Q ⊆ P) :
    IsBoundingPair o Q h a b := by
  refine ⟨hab.isBand_left, hab.isBand_right, hab.isPositive_left, hab.isPositive_right,
    hab.disjoint, hab.disjoint_left_marked.mono_right hQ, hab.disjoint_right_marked.mono_right hQ,
    hab.nonseparating_left, hab.nonseparating_right, ?_, hab.bounds⟩
  have e := congrArg (singularHomologyMap 1
    (⟨Set.inclusion (compl_subset_compl.2 hQ), continuous_inclusion _⟩ : C(↥Pᶜ, ↥Qᶜ)))
    (show loopCycleClass (Band.coreLoop hab.isBand_left hab.disjoint_left_marked) =
      loopCycleClass (Band.coreLoop hab.isBand_right hab.disjoint_right_marked) from hab.homologous)
  rw [singularHomologyMap_loopCycleClass, singularHomologyMap_loopCycleClass] at e
  exact e

/-- A bounding pair map induces the identity on the first homology of the complement of the
marked points, when that is path connected. -/
theorem singularHomologyMap_complMap [PathConnectedSpace ↥Pᶜ] (hfin : Module.finrank ℝ E = 2)
    (hab : IsBoundingPair o P h a b) (c : singularHomology 1 ↥Pᶜ) :
    singularHomologyMap 1 hab.complMap c = c := by
  obtain ⟨x⟩ := (inferInstance : Nonempty ↥Pᶜ)
  have hsurj : Surjective (hurewiczHom x) := by
    rw [hurewiczHom_eq_toHomology]
    exact (Hurewicz.hurewiczIso x).toLinearEquiv.surjective
  obtain ⟨c, rfl⟩ := hsurj c
  obtain ⟨q, hq⟩ := QuotientGroup.mk_surjective c.toMul
  obtain rfl : Additive.ofMul (Abelianization.of q) = c := congrArg Additive.ofMul hq
  induction q using Quotient.inductionOn with
  | h p =>
    show singularHomologyMap 1 hab.complMap (loopCycleClass p) = loopCycleClass p
    rw [singularHomologyMap_loopCycleClass]
    refine loopCycleClass_eq_of_conj ⟨(PathConnectedSpace.somePath x _).symm, ?_⟩
    rw [Path.symm_symm]
    exact hab.homologyClass_map hfin p (PathConnectedSpace.somePath x _)

/-- A bounding pair map induces the identity on the first homology of the surface. -/
theorem singularHomologyMap_map [PathConnectedSpace M] (hfin : Module.finrank ℝ E = 2)
    (hab : IsBoundingPair o P h a b) (c : singularHomology 1 M) :
    singularHomologyMap 1 ⟨⇑(hab.map : M ≃ₜ M), (hab.map : M ≃ₜ M).continuous⟩ c = c := by
  have h₀ := hab.of_subset (empty_subset P)
  let i : C(↥(∅ : Set M)ᶜ, M) := ⟨Subtype.val, continuous_subtype_val⟩
  let j : C(M, ↥(∅ : Set M)ᶜ) := ⟨fun x ↦ ⟨x, notMem_empty x⟩, by fun_prop⟩
  have : PathConnectedSpace ↥(∅ : Set M)ᶜ :=
    Surjective.pathConnectedSpace (f := j) (fun x ↦ ⟨x.1, rfl⟩) j.continuous
  rw [show (⟨⇑(hab.map : M ≃ₜ M), (hab.map : M ≃ₜ M).continuous⟩ : C(M, M)) =
    (i.comp h₀.complMap).comp j from rfl, singularHomologyMap_comp, singularHomologyMap_comp,
    h₀.singularHomologyMap_complMap hfin, ← singularHomologyMap_comp]
  exact singularHomologyMap_id c

end Canon.IsBoundingPair

end
