/-
The two notions of a Turaev–Viro theory.
-/
import Canon.Bordism.PartitionFunction
import Canon.DefectTQFT.Orbifold.Proofs.Family.States
import Canon.DefectTQFT.TuraevViro
import Canon.Lemmas.DefectTQFT.HQFT.ClosedValue
import Canon.Lemmas.DefectTQFT.Orbifold.EmptyTriangulation
import Canon.Lemmas.FurtherTheory.DefectTQFT.BordismStateSum
import Canon.Lemmas.HQFT.StateSum.Marks
import Canon.Lemmas.Manifold.FundamentalCycleMaps

/-!
# Two notions of a Turaev–Viro theory

A Turaev–Viro theory is a functor on bordisms in one notion and a homotopy quantum field theory in
the other.  A triangulated bordism is a triangulated cobordism with the same state sum, so the two
theories of a category have the same values on closed manifolds.

## Main results

* `SharedLemmasB.TuraevViroTheories.stateSum_cobordismTriangulation`: one state sum.
* `SharedLemmasB.TuraevViroTheories.partitionFunction_eq`: one value on a closed manifold.
-/

open AlgebraicTopology CategoryTheory MonoidalCategory DefectTQFT HQFT Functor.LaxMonoidal
open scoped Manifold ContDiff

universe u v₁ u₁ v'

noncomputable section

namespace SharedLemmasB.TuraevViroTheories

variable {X : Type v'} [TopologicalSpace X] {x : X} {W : XCobordism.{0} X x 2}
  {M N : BordismB.ClosedOrientedManifold 2} {V : BordismB M N} {τ₁ : OrderedTriangulation M}
  {τ₂ : OrderedTriangulation N}

/-- The chain of the signs of a triangulation carried along by a homeomorphism. -/
theorem signedChain_mapHomeomorph {Y Z : Type} [TopologicalSpace Y] [TopologicalSpace Z]
    (T : TriangulationB Y) (e : Y ≃ₜ Z) (ε : T.Simplex 3 → ℤˣ) :
    (T.mapHomeomorph e).signedChain ε =
      singularChainPush 3 ⟨e, e.continuous⟩ (T.signedChain ε) := by
  rw [TriangulationB.signedChain, TriangulationB.signedChain, map_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [singularChainPush_single]
  rfl

/-- A triangulated bordism as a triangulated cobordism, along a diffeomorphism that respects the
orientations and the ends. -/
def cobordismTriangulation (t : BordismTriangulation V τ₁ τ₂)
    (Φ : V.carrier ≃ₘ^∞⟮𝓡∂ 3, 𝓡∂ 3⟯ W.W)
    (hΦ : V.orientation.Preserves W.orientation.toOrientation Φ) (e₁ : M.carrier ≃ₜ W.xBase₀.M)
    (e₂ : N.carrier ≃ₜ W.xBase₁.M) (h₁ : ∀ y, Φ (V.inEnd y) = W.incl₀ (e₁ y))
    (h₂ : ∀ y, Φ (V.outEnd y) = W.incl₁ (e₂ y)) :
    CobordismTriangulation W (τ₁.toTriangulation.mapHomeomorph e₁)
      (τ₂.toTriangulation.mapHomeomorph e₂) where
  T := t.toTriangulation.mapHomeomorph Φ.toHomeomorph
  sign := t.sign
  isFundamentalCycle := by
    rw [signedChain_mapHomeomorph]
    exact t.isFundamentalCycle.push_diffeomorph Φ hΦ
  ι₀ := t.inVertex
  ι₁ := t.outVertex
  isSubtriangulation₀ := ⟨t.strictMono_inVertex.injective, fun _ _ h _ => t.strictMono_inVertex h,
    t.inVertex_mem, fun y y' h => (congrArg Φ (t.inVertex_apply y y' (Manifold.halfLineMk 0)
      (by simp [Manifold.halfLineMk]) h)).trans (h₁ _)⟩
  isSubtriangulation₁ := ⟨t.strictMono_outVertex.injective,
    fun _ _ h _ => t.strictMono_outVertex h, t.outVertex_mem,
    fun y y' h => (congrArg Φ (t.outVertex_apply y y' (Manifold.halfLineMk 0)
      (by simp [Manifold.halfLineMk]) h)).trans (h₂ _)⟩

variable {k : Type u} [Field k] {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
  [RightRigidCategory C] [PivotalCategoryB C] [Preadditive C] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] [IsAdditiveSpherical k C]
  {n : ℕ} {S : Fin n → {Y : C // IsSimpleObject k Y}}

/-- **One state sum.**  A triangulated bordism has the same state sum as the triangulated
cobordism. -/
theorem stateSum_cobordismTriangulation (hC : IsFiniteSemisimpleSpherical k C)
    (hd : IsAdditiveSpherical.categoryDim k C ≠ 0)
    (hS : ∀ Y : C, IsSimpleObject k Y → ∃! i, Nonempty (Y ≅ (S i : C)))
    (t : BordismTriangulation V τ₁ τ₂) {Φ : V.carrier ≃ₘ^∞⟮𝓡∂ 3, 𝓡∂ 3⟯ W.W}
    {hΦ : V.orientation.Preserves W.orientation.toOrientation Φ} {e₁ : M.carrier ≃ₜ W.xBase₀.M}
    {e₂ : N.carrier ≃ₜ W.xBase₁.M} {h₁ : ∀ y, Φ (V.inEnd y) = W.incl₀ (e₁ y)}
    {h₂ : ∀ y, Φ (V.outEnd y) = W.incl₁ (e₂ y)} :
    (cobordismTriangulation t Φ hΦ e₁ e₂ h₁ h₂).stateSum S = t.stateSum S := by
  refine Eq.trans ?_
    (FurtherTheory.BordismStateSum.stateSum_eq_relativeStateSum t hC hS hd).symm
  exact (FurtherTheory.stateSum_eq_fusionStateSum ..).trans (funext fun _ => funext fun _ =>
    if_pos (FurtherTheory.isGradedColours_of_existsUnique Unit hC.1 hS))

/-- **One value on a closed manifold.**  The functor and the homotopy quantum field theory of one
category agree on a closed manifold. -/
theorem partitionFunction_eq {T : BordismB.TQFT 2 (ModuleCat.{u} k)} (hT : IsTuraevViroTQFT S T)
    {H : HQFT.{0} X x 2 k} (hH : IsTuraevViroTheory S H) (h₀ : IsEmpty W.xBase₀.M)
    (h₁ : IsEmpty W.xBase₁.M) {V : BordismB (BordismB.ClosedOrientedManifold.empty 2)
      (BordismB.ClosedOrientedManifold.empty 2)} (Φ : V.carrier ≃ₘ^∞⟮𝓡∂ 3, 𝓡∂ 3⟯ W.W)
    (hΦ : V.orientation.Preserves W.orientation.toOrientation Φ) :
    T.partitionFunction V = H.unitIso _ h₁ (H.τ W ((H.unitIso _ h₀).symm 1)) := by
  obtain ⟨hC, hd, hS, ι, -, -, hmap, hunit, -⟩ := hT
  let τ := EmptyModel.triangulation (BordismB.ClosedOrientedManifold.empty 2)
  obtain ⟨t, -⟩ := exists_bordismTriangulation V τ τ
  let c : τ.Colouring k S := ⟨fun e => e.1.1.elim0, fun t => t.1.1.elim0⟩
  have : Subsingleton (τ.Colouring k S) := subsingleton_surfaceColouring τ.toTriangulation
  let F := cobordismTriangulation t Φ hΦ (.empty : _ ≃ₜ W.xBase₀.M) (.empty : _ ≃ₜ W.xBase₁.M)
    (fun y => isEmptyElim y) fun y => isEmptyElim y
  have hF := hH.closed_value W h₀ h₁ ⟨le_rfl, fun s hs => absurd hs (Set.notMem_empty s)⟩
    ⟨le_rfl, fun s hs => absurd hs (Set.notMem_empty s)⟩ F (t.isOfClass.map_diffeomorph Φ) c c
  refine Eq.trans ?_ ((congrFun (congrFun
    (stateSum_cobordismTriangulation hC hd hS t) c) c).symm.trans hF.symm)
  let := T.laxBraided
  let := T.isIso_ε
  let f : BordismB.ClosedOrientedManifold.empty 2 ⟶ BordismB.ClosedOrientedManifold.empty 2 :=
    BordismB.Hom.mk V
  have hs : (T.map f).hom ((ε T.toFunctor).hom 1) =
      T.partitionFunction V • (ε T.toFunctor).hom (1 : k) := by
    have h : ε T.toFunctor ≫ T.map f =
        (ε T.toFunctor ≫ T.map f ≫ Functor.OplaxMonoidal.η T.toFunctor) ≫ ε T.toFunctor := by
      simp only [Category.assoc, Functor.Monoidal.η_ε]
      exact congrArg (ε T.toFunctor ≫ ·) (Category.comp_id _).symm
    refine (congrArg (fun g => g.hom (1 : k)) h).trans ?_
    rw [← map_smul, smul_eq_mul, mul_one]
    rfl
  have key := congrFun (hmap _ _ V τ τ t ((ε T.toFunctor).hom 1)) c
  have h1 : ι τ ((ε T.toFunctor).hom 1) = fun _ => 1 := funext fun c => hunit τ c
  erw [hs, map_smul, h1] at key
  simpa [Matrix.mulVec, dotProduct, Fintype.sum_subsingleton _ c] using key

end SharedLemmasB.TuraevViroTheories

end
