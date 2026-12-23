/-
A triangulated cobordism carried along an equivalence of cobordisms.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.Transport.Bordism

/-!
# Triangulated cobordisms under equivalences

An equivalence of cobordisms with corners descends to a homeomorphism of the collapsed
cobordisms, so a triangulation of one gives one of the other between the same triangulated
surfaces, with the same state sum.

## Main definitions

* `ShortProofs.TuraevViroExtended.collapsedHomeomorph`: the homeomorphism of collapsed
  cobordisms.

## Main results

* `ShortProofs.TuraevViroExtended.exists_map_eq_of_equiv`: a triangulation of an equivalent
  cobordism with the same map.
* `ShortProofs.TuraevViroExtended.exists_value_eq_of_equiv`: one with the same state sum.
-/

open scoped Manifold ContDiff
open BordismB

universe w v u

noncomputable section

namespace ShortProofs.TuraevViroExtended

open CategoryTheory MonoidalCategory TensorCat TuraevViro

variable {M N : ClosedOrientedManifold 1} {S S' : BordismB M N} {W W' : TwoBordism S S'}

/-- A map which agrees with the collars of the outgoing sides on the boundary preserves the
collapsed segments. -/
theorem sameSegment_map {f : W.carrier → W'.carrier}
    (hf : ∀ z, f (W.outCollar (⟨0, le_rfl⟩, z)) = W'.outCollar (⟨0, le_rfl⟩, z))
    {a b : W.carrier} (h : W.SameSegment a b) : W'.SameSegment (f a) (f b) := by
  obtain ⟨u, u', y, rfl, rfl⟩ := h
  exact ⟨u, u', y, hf _, hf _⟩

/-- A homeomorphism which agrees with the collars of the outgoing sides on the boundary descends
to the collapsed cobordisms. -/
def collapsedHomeomorph (e : W.carrier ≃ₜ W'.carrier)
    (he : ∀ z, e (W.outCollar (⟨0, le_rfl⟩, z)) = W'.outCollar (⟨0, le_rfl⟩, z)) :
    W.Collapsed ≃ₜ W'.Collapsed where
  toEquiv := Quot.congr e.toEquiv fun a b => ⟨sameSegment_map he, fun h => by
    have h' := sameSegment_map (f := e.symm) (fun z => by rw [← he z, e.symm_apply_apply]) h
    simpa using h'⟩
  continuous_toFun := continuous_quot_lift _ (continuous_quot_mk.comp e.continuous)
  continuous_invFun := continuous_quot_lift _ (continuous_quot_mk.comp e.symm.continuous)

variable {N : ClosedOrientedManifold 1} {reversed : Bool}
  {S S' : BordismB (ClosedOrientedManifold.empty 1) N} {ι : Type} {p : ι → N.carrier}
  {W W' : TwoBordism S S'} {T : SurfaceTriangulation reversed S p}
  {T' : SurfaceTriangulation reversed S' p}
  (k : Type w) [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RigidCategory C] [PivotalCategoryB C] [IsSpherical C] [IsFusion k C]
  (Y : ι → Center C)
  (r : {r : SimpleClass C → k // (∀ i, r i ^ 2 • 𝟙 (𝟙_ C) = PivotalCategoryB.dim i.out) ∧
    (∀ i, r (SimpleClass.dual k i) = r i) ∧ r (SimpleClass.unit k C) = 1})
  (D : {D : k // TensorCat.IsGlobalDimension k C D})

/-- An equivalent cobordism has a triangulation between the same triangulated surfaces with the
same map. -/
theorem exists_map_eq_of_equiv (h : W.Equiv W') (K : CobordismTriangulation W T T') :
    ∃ K' : CobordismTriangulation W' T T', K'.relative.map k Y r D = K.relative.map k Y r D := by
  obtain ⟨ψ, hψ, ε, hε, hs, ht, -, ho⟩ := h
  let e := collapsedHomeomorph ψ.toHomeomorph fun z => ho (⟨0, le_rfl⟩, z) hε
  have hψ' : (orientBy reversed W.orientation).Preserves (orientBy reversed W'.orientation) ψ := by
    cases reversed
    · exact hψ
    · exact preserves_orientBy hψ
  have hQ : {s : Fin 4 → Fin K.triangulation.numVertices |
      K.triangulation.IsPositiveOrderingOver (orientBy reversed W.orientation) (Quot.mk _) s} =
      {s | (K.triangulation.mapHomeomorph e).IsPositiveOrderingOver
        (orientBy reversed W'.orientation) (Quot.mk _) s} :=
    Set.ext fun s => (isPositiveOrderingOver_mapHomeomorph_iff K.triangulation e ψ hψ'
      (fun _ => rfl) s).symm
  refine ⟨{ triangulation := K.triangulation.mapHomeomorph e
            relative := copyRelative rfl rfl hQ K.relative
            source_point := fun x hx hy => ?_
            target_point := fun x hx hy => ?_ }, ?_⟩
  · have key : ∀ f, f = K.relative.source → ∀ hy : (stdSimplex.map f x :
        Fin K.triangulation.numVertices → ℝ) ∈ K.triangulation.complex.stdRealization,
        e (K.triangulation.toHomeomorph ⟨_, hy⟩) =
          Quot.mk _ (W'.sourceCollar (⟨0, le_rfl⟩, T.triangulation.toHomeomorph ⟨_, hx⟩)) := by
      rintro f rfl hy
      rw [K.source_point x hx hy, ← hs (⟨0, le_rfl⟩, _) hε]
      rfl
    exact key _ (source_copyRelative rfl rfl hQ K.relative) hy
  · have key : ∀ f, f = K.relative.target → ∀ hy : (stdSimplex.map f x :
        Fin K.triangulation.numVertices → ℝ) ∈ K.triangulation.complex.stdRealization,
        e (K.triangulation.toHomeomorph ⟨_, hy⟩) =
          Quot.mk _ (W'.targetCollar (⟨0, le_rfl⟩, T'.triangulation.toHomeomorph ⟨_, hx⟩)) := by
      rintro f rfl hy
      rw [K.target_point x hx hy, ← ht (⟨0, le_rfl⟩, _) hε]
      rfl
    exact key _ (target_copyRelative rfl rfl hQ K.relative) hy
  · exact LinearMap.ext fun x => map_copyRelative k rfl rfl hQ K.relative Y r D x

/-- An equivalent cobordism has a triangulation between the same triangulated surfaces with the
same state sum. -/
theorem exists_value_eq_of_equiv (h : W.Equiv W') (K : CobordismTriangulation W T T') :
    ∃ K' : CobordismTriangulation W' T T', K'.value k Y r D = K.value k Y r D := by
  obtain ⟨K', hK'⟩ := exists_map_eq_of_equiv k Y r D h K
  exact ⟨K', LinearMap.ext fun x => congrArg (T'.closure.projector k Y ⟨r.1, r.2.1⟩)
    (LinearMap.congr_fun hK' x)⟩

end ShortProofs.TuraevViroExtended
