/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.FurtherTheory.GraphHQFT.Gluing
import Canon.Lemmas.FurtherTheory.GraphHQFT.MarkedSurface.Cylinder
import Canon.Lemmas.Supplements.GraphHQFT.Identity.Beads
import Canon.Lemmas.Supplements.GraphHQFT.Identity.Push

/-!
# A coloured cobordism and the cylinder in its collar

The manifold of a coloured cobordism is glued from the cylinder over one of its surfaces, which is
the part below height one of a collar, and from itself, pushed off this part.

## Main results

* `FurtherTheory.GraphHQFT.ColouredCobordism.exists_gluing₀`,
  `FurtherTheory.GraphHQFT.ColouredCobordism.exists_gluing₁`: the gluing along the incoming and
  along the outgoing surface.
-/

open Set Function CategoryTheory TensorCat HQFT Manifold
open scoped Manifold ContDiff

universe w w' v' v u

noncomputable section

namespace FurtherTheory.GraphHQFT

variable {X : Type v'} [TopologicalSpace X] {x : X} {k : Type w} [Field k] {G : Type w'} [Group G]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [RightRigidCategory C] {S : BraidedGCrossed k G C} {φ : FundamentalGroup.Concat X x ≃* G}

namespace ColouredSurface.EndIso

variable {M : ColouredSurface S φ} {P : ColouredXGraph S φ} {o : Bool} {f : M.EndIso P o}
  {T : M.marks → ℝ × ℝ → M.M} {c : f.Collar T}

theorem Collar.Push.toFun_toFun (D : c.Push) (m : M.M) :
    D.toFun (f.toFun m) = c.map (halfLineMk 1, m) := by
  rw [← c.map_zero, D.toFun_map, halfLineCoord_mk_of_nonneg le_rfl, D.shift_zero]

/-- The other surface is not moved. -/
theorem Collar.Push.toFun_endIncl (D : c.Push) (m : (endSurface P.space !o).M) :
    D.toFun (endIncl P.space (!o) m) = endIncl P.space (!o) m := by
  have h : Disjoint (range f.toFun) (range (endIncl P.space !o)) := by
    rw [f.range_toFun]
    cases o
    exacts [P.space.disjoint_range, P.space.disjoint_range.symm]
  refine D.toFun_of_notMem _ (P.bare.notMem_range_collar c.isLocalDiffeomorph c.map_zero ?_ h m)
  rintro _ ⟨m, rfl⟩
  cases o
  exacts [P.space.range_union ▸ .inr ⟨m, rfl⟩, P.space.range_union ▸ .inl ⟨m, rfl⟩]

end ColouredSurface.EndIso

variable {M N : ColouredSurface S φ} (P : ColouredCobordism M N) {r : M.marks → ℝ}
  (hr : M.AreSizes r) {r' : N.marks → ℝ} (hr' : N.AreSizes r') {n : ℕ}

namespace ColouredCobordism

/-- **The cylinder over the incoming surface is glued on** in a collar. -/
theorem exists_gluing₀ (e : M.marks ≃ Fin n) {T : M.marks → ℝ × ℝ → M.M}
    {c : P.source.Collar T} (D : c.Push) :
    ∃ E : XCobordism.Gluing (M.cylinder hr e).bare P.bare P.bare
        ⟨(M.cylinder hr e).target.toDiffeomorph.symm.trans P.source.toDiffeomorph,
          isPreserving_seam _ P, image_basepoints_seam _ P, fun _ => rfl⟩,
      (∀ t m, E.j₀ (M.bare.slice t m) = c.map (halfLineMk t, m)) ∧ E.j₁ = D.toFun ∧
      (∀ m, E.base₀.toDiffeomorph m = P.source.toDiffeomorph m) ∧
      ∀ m, E.base₁.toDiffeomorph m = m := by
  obtain ⟨j, hj, hji, hjp, hjs⟩ := P.source.isEnd.exists_cylinder_map (L := M.bare)
    c.isLocalDiffeomorph c.injective c.map_zero
  replace hjs : ∀ t m, j (M.bare.slice t m) = c.map (halfLineMk t, m) := hjs
  obtain ⟨hinter, hunion⟩ := range_pushOffCollar D.range_toFun
    (fun m => (congrArg D.toFun (c.map_zero m)).trans (D.toFun_toFun m))
    (M.bare.range_cylinder_map (e := id) (fun _ => rfl) (fun _ => id) hjs)
  exact ⟨{
    j₀ := j
    j₁ := D.toFun
    isClosedEmbedding₀ := hj.continuous.isClosedEmbedding hji
    isClosedEmbedding₁ := D.contMDiff.continuous.isClosedEmbedding D.injective
    contMDiff₀ := hj
    contMDiff₁ := D.contMDiff
    isPreserving₀ := hjp
    isPreserving₁ := D.isPreserving
    glue := fun m => (hjs ⊤ m).trans (D.toFun_toFun m).symm
    range_inter := (inter_comm _ _).trans (hinter.trans (congrArg range (funext fun m =>
      ((congrArg D.toFun (c.map_zero m)).trans (D.toFun_toFun m)).trans (hjs ⊤ m).symm)))
    range_union := (union_comm _ _).trans hunion
    base₀ := ⟨P.source.toDiffeomorph, P.source.isPreserving, P.source.image_basepoints,
      fun _ => rfl⟩
    base₁ := .refl _
    incl₀_comp := fun m => (hjs ⊥ m).trans (c.map_zero m)
    incl₁_comp := D.toFun_endIncl
    charMap₀ := fun _ => rfl
    charMap₁ := fun _ => rfl }, hjs, rfl, fun _ => rfl, fun _ => rfl⟩

/-- **The cylinder over the outgoing surface is glued on** in a collar. -/
theorem exists_gluing₁ (e : N.marks ≃ Fin n) {T : N.marks → ℝ × ℝ → N.M}
    {c : P.target.Collar T} (D : c.Push) :
    ∃ E : XCobordism.Gluing P.bare (N.cylinder hr' e).bare P.bare
        ⟨P.target.toDiffeomorph.symm.trans (N.cylinder hr' e).source.toDiffeomorph,
          isPreserving_seam P _, image_basepoints_seam P _, fun _ => rfl⟩,
      E.j₀ = D.toFun ∧ (∀ t m, E.j₁ (N.bare.slice t m) = c.map (halfLineMk (1 - t), m)) ∧
      (∀ m, E.base₀.toDiffeomorph m = m) ∧
      ∀ m, E.base₁.toDiffeomorph m = P.target.toDiffeomorph m := by
  obtain ⟨j, hj, hji, hjp, hjs⟩ := P.target.isEnd.exists_cylinder_map (L := N.bare)
    c.isLocalDiffeomorph c.injective c.map_zero
  replace hjs : ∀ t m, j (N.bare.slice t m) = c.map (halfLineMk (1 - t), m) := hjs
  obtain ⟨hinter, hunion⟩ := range_pushOffCollar D.range_toFun
    (fun m => (congrArg D.toFun (c.map_zero m)).trans (D.toFun_toFun m))
    (N.bare.range_cylinder_map (e := fun t => 1 - t) (fun _ => sub_sub_self _ _)
      (fun t ht => ⟨sub_nonneg.2 ht.2, sub_le_self _ ht.1⟩) hjs)
  have hbot : ∀ m, j (N.bare.slice ⊥ m) = c.map (halfLineMk 1, m) := fun m =>
    (hjs ⊥ m).trans (congrArg (fun t => c.map (halfLineMk t, m)) (sub_zero 1))
  have htop : ∀ m, j (N.bare.slice ⊤ m) = P.target.toFun m := fun m =>
    (hjs ⊤ m).trans
      ((congrArg (fun t => c.map (halfLineMk t, m)) (sub_self 1)).trans (c.map_zero m))
  have hseam : ∀ m, P.target.toFun (P.target.toDiffeomorph.symm m) = P.space.incl₁ m := fun m =>
    congrArg P.space.incl₁ (P.target.toDiffeomorph.apply_symm_apply m)
  exact ⟨{
    j₀ := D.toFun
    j₁ := j
    isClosedEmbedding₀ := D.contMDiff.continuous.isClosedEmbedding D.injective
    isClosedEmbedding₁ := hj.continuous.isClosedEmbedding hji
    contMDiff₀ := D.contMDiff
    contMDiff₁ := hj
    isPreserving₀ := D.isPreserving
    isPreserving₁ := hjp
    glue := fun m => (congrArg D.toFun (hseam m)).symm.trans ((D.toFun_toFun _).trans (hbot _).symm)
    range_inter := by
      refine hinter.trans (Subset.antisymm ?_ ?_)
      · rintro _ ⟨m, rfl⟩
        exact ⟨P.target.toDiffeomorph m, congrArg D.toFun (c.map_zero m).symm⟩
      · rintro _ ⟨m, rfl⟩
        exact ⟨P.target.toDiffeomorph.symm m, congrArg D.toFun ((c.map_zero _).trans (hseam m))⟩
    range_union := hunion
    base₀ := .refl _
    base₁ := ⟨P.target.toDiffeomorph, P.target.isPreserving, P.target.image_basepoints,
      fun _ => rfl⟩
    incl₀_comp := D.toFun_endIncl
    incl₁_comp := htop
    charMap₀ := fun _ => rfl
    charMap₁ := fun _ => rfl }, rfl, hjs, fun _ => rfl, fun _ => rfl⟩

end ColouredCobordism

end FurtherTheory.GraphHQFT

end
