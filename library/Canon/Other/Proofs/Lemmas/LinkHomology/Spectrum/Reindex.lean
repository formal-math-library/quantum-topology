import Canon.Other.Proofs.Lemmas.LinkHomology.Spectrum.HocolimRestriction
import Canon.Other.Proofs.Lemmas.LinkHomology.Spectrum.Pullback
import Canon.Other.Proofs.Lemmas.LinkHomology.Spectrum.StableEquivalence
import Canon.Other.Proofs.LinkHomology.Spectrum.Realization

/-!
# Renumbering the coordinates of a cube functor

A bijection of coordinates carries a cube functor and its spatial refinements to the renumbered
cube. The realisations of a refinement and of its renumbering are based homeomorphic.
-/

noncomputable section

namespace Canon.LinkHomology

open scoped unitInterval

variable {n m : ℕ}

/-- The vertices of two cubes whose coordinates correspond. -/
def reindexVertex (e : Fin n ≃ Fin m) : CubeVertex m ≃o CubeVertex n where
  toFun v := v ∘ e
  invFun v := v ∘ e.symm
  left_inv v := by simp [Function.comp_assoc]
  right_inv v := by simp [Function.comp_assoc]
  map_rel_iff' {v w} := ⟨fun h j => by simpa using h (e.symm j), fun h i => h (e i)⟩

/-- A cube functor with its coordinates renumbered: its set at `v` is that at `v ∘ e`. -/
abbrev BurnsideCubeFunctor.reindex (F : BurnsideCubeFunctor n) (e : Fin n ≃ Fin m) :
    BurnsideCubeFunctor m :=
  F.pullback (reindexVertex e) (reindexVertex e).strictMono

/-- A spatial refinement with the coordinates of its cube renumbered. -/
abbrev SpatialRefinement.reindex {F : BurnsideCubeFunctor n} {k : ℕ} (r : SpatialRefinement F k)
    (e : Fin n ≃ Fin m) : SpatialRefinement (F.reindex e) k :=
  r.pullback (reindexVertex e) (reindexVertex e).strictMono

namespace CubePlus

/-- The map of enlarged cubes that a map of cubes induces. -/
def map (f : CubeVertex m → CubeVertex n) : CubePlus m → CubePlus n
  | some v => vertex (f v)
  | none => star

/-- An isomorphism of cubes as an embedding of the enlarged cubes. -/
def mapEmbedding (f : CubeVertex m ≃o CubeVertex n) : CubePlus m ↪o CubePlus n :=
  OrderEmbedding.ofMapLEIff (map f) fun a b => by
    rcases a with - | v <;> rcases b with - | w
    · exact ⟨fun _ => le_refl (star : CubePlus m), fun _ => le_refl (star : CubePlus n)⟩
    · constructor <;> rintro (⟨x, y, h, -, -⟩ | ⟨-, h⟩)
      · cases h
      · exact .inr ⟨rfl, fun u hu hu0 => h (f w) rfl (by
          cases hu
          exact hu0 ▸ f.map_bot)⟩
      · cases h
      · exact .inr ⟨rfl, fun u hu hu0 => h w rfl (by
          cases hu
          exact f.injective (hu0.trans f.map_bot.symm))⟩
    · constructor <;> rintro (⟨x, y, -, h, -⟩ | ⟨h, -⟩) <;> cases h
    · exact vertex_le_vertex.trans (f.le_iff_le.trans vertex_le_vertex.symm)

theorem surjective_mapEmbedding (f : CubeVertex m ≃o CubeVertex n) :
    Function.Surjective (mapEmbedding f)
  | none => ⟨star, rfl⟩
  | some v => ⟨vertex (f.symm v), congrArg vertex (f.apply_symm_apply v)⟩

theorem toVertex_mapEmbedding (f : CubeVertex m ≃o CubeVertex n) :
    ∀ {a : CubePlus m} (h : a ≠ star) (h' : mapEmbedding f a ≠ star),
      (mapEmbedding f a).toVertex h' = f (a.toVertex h)
  | none, h, _ => absurd rfl h
  | some _, _, _ => rfl

end CubePlus

namespace SpatialRefinement

variable {F : BurnsideCubeFunctor n} {k : ℕ} (r : SpatialRefinement F k)

theorem vertexMap_congr {u w : CubeVertex n} {p : ℕ} {c c' : Fin p → CubeVertex n} (h : c = c')
    (hc : IsChainBetween u c w) (hc' : IsChainBetween u c' w) :
    r.vertexMap hc = r.vertexMap hc' := by
  subst h
  rfl

/-- The spaces of the extended diagrams of a refinement and of its renumbering correspond. -/
def reindexSpace (e : Fin n ≃ Fin m) : ∀ x : CubePlus m,
    (r.reindex e).diagram.space x ≃ₜ r.diagram.space (CubePlus.mapEmbedding (reindexVertex e) x)
  | some v => Homeomorph.refl (SphereWedge k (F.obj (reindexVertex e v)))
  | none => @Homeomorph.refl _ (r.diagram.topologicalSpace none)

/-- Renumbering the coordinates keeps the realisation up to based homeomorphism. -/
theorem exists_reindex_homeomorph (e : Fin n ≃ Fin m) :
    ∃ h : (r.reindex e).Realization ≃ₜ r.Realization,
      h (Realization.basePoint (r.reindex e)) = Realization.basePoint r := by
  refine HomotopyCoherentDiagram.exists_homeomorph_restriction
    (CubePlus.mapEmbedding (reindexVertex e)) (reindexSpace r e) ?_ ?_ ?_ ?_
  · exact fun a b _ _ => CubePlus.surjective_mapEmbedding _ b
  · rintro (- | v) <;> rfl
  · rintro (- | u) (- | w) p c hc t z hc'
    · exact absurd hc.1 CubePlus.not_lt_star
    · exact absurd hc.1 CubePlus.not_lt_star
    · rfl
    · exact DFunLike.congr_fun (r.vertexMap_congr (funext fun i =>
        (CubePlus.toVertex_mapEmbedding (reindexVertex e) _ _).symm)
          ((CubePlus.isChainBetween_toVertex hc).map (reindexVertex e).strictMono)
          (CubePlus.isChainBetween_toVertex hc')) (t, z)
  · exact fun x hx => absurd (CubePlus.surjective_mapEmbedding _ x) hx

/-- The realisations of a refinement and of its renumbering are based homotopy equivalent. -/
theorem areBasedHomotopyEquivalent_reindex (e : Fin n ≃ Fin m) :
    AreBasedHomotopyEquivalent (Realization.basePoint (r.reindex e))
      (Realization.basePoint r) :=
  let ⟨h, hh⟩ := exists_reindex_homeomorph r e
  .of_homeomorph h hh

end SpatialRefinement

end Canon.LinkHomology

end
