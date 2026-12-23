import Canon.Other.Proofs.Lemmas.HigherCategory.SegalSpace.AllDirections
import Canon.Other.Proofs.Lemmas.HigherCategory.TensorMorita.Model.Classification.Direction
import Canon.Other.Proofs.Lemmas.HigherCategory.TensorMorita.Model.Classification.StagesVertices

/-!
# Classified vertices of a complete space

In a complete Segal space two maps of a simplex into the vertices that are joined by a path in
some Kan complex of maps give points of one component: the path extends to the walking chain of
invertible edges, along whose vertices restriction is bijective on components. So in an injectively
fibrant complete `n`-fold Segal space two points with classified vertices in one component of the
classification lie in one component.
-/

open CategoryTheory MonoidalCategory MonoidalClosed Simplicial Opposite Limits HomotopicalAlgebra
open CartesianMonoidalCategory (fst snd lift)

universe u

namespace Canon

namespace SimplicialSpace

/-- In a Kan complex an edge is the middle edge of a walking chain of invertible edges, whose
first vertex goes to its target. -/
theorem exists_invertibleChain {S : SSet.{u}} [SSet.KanComplex S] (f : (Δ[1] : SSet.{u}) ⟶ S) :
    ∃ g : invertibleChainShape ⟶ S,
      invertibleChainVertex ≫ g = SSet.stdSimplex.δ (0 : Fin 2) ≫ f ∧
        (SSet.stdSimplex.δ (1 : Fin 2) ≫ retractionShapeEdge 0 ≫ pushout.inl _ _) ≫ g =
          SSet.stdSimplex.δ (1 : Fin 2) ≫ f := by
  let σ : (Δ[1] : SSet.{u}) ⟶ Δ[0] := SSet.stdSimplex.map (SimplexCategory.σ (0 : Fin 1))
  have hσ : ∀ (i : Fin 2) (p : (Δ[0] : SSet.{u}) ⟶ S),
      SSet.stdSimplex.δ i ≫ σ ≫ p = p := fun i p ↦ by
    rw [← Category.assoc, show SSet.stdSimplex.δ i ≫ σ = 𝟙 _ from
      SSet.stdSimplex.isTerminalObj₀.hom_ext _ _, Category.id_comp]
  obtain ⟨τ, hτ⟩ := SSet.horn.IsCompatible.exists_lift_of_kanComplex (n := 1) (i := 2)
    (f := fun j _ ↦ if j = 0 then f else σ ≫ SSet.stdSimplex.δ (0 : Fin 2) ≫ f)
    (fun j k hj hk hjk ↦ by
      obtain ⟨rfl, rfl⟩ : j = 0 ∧ k = 1 := by fin_cases j <;> fin_cases k <;> simp_all
      exact (hσ 0 (SSet.stdSimplex.δ (0 : Fin 2) ≫ f)).symm)
  obtain ⟨τ', hτ'⟩ := SSet.horn.IsCompatible.exists_lift_of_kanComplex (n := 1) (i := 0)
    (f := fun j _ ↦ if j = 2 then f else σ ≫ SSet.stdSimplex.δ (1 : Fin 2) ≫ f)
    (fun j k hj hk hjk ↦ by
      obtain ⟨rfl, rfl⟩ : j = 1 ∧ k = 2 := by fin_cases j <;> fin_cases k <;> simp_all
      exact hσ 1 (SSet.stdSimplex.δ (1 : Fin 2) ≫ f))
  let r : retractionShape ⟶ S := pushout.desc τ (SSet.stdSimplex.δ (0 : Fin 2) ≫ f)
    (hτ 1 (by decide))
  let r' : retractionShape ⟶ S := pushout.desc τ' (SSet.stdSimplex.δ (1 : Fin 2) ≫ f)
    (hτ' 1 (by decide))
  have h : retractionShapeEdge 0 ≫ r = f :=
    (Category.assoc _ _ _).trans
      ((congrArg (_ ≫ ·) (pushout.inl_desc _ _ _)).trans (hτ 0 (by decide)))
  have h' : retractionShapeEdge 2 ≫ r' = f :=
    (Category.assoc _ _ _).trans
      ((congrArg (_ ≫ ·) (pushout.inl_desc _ _ _)).trans (hτ' 2 (by decide)))
  refine ⟨pushout.desc r r' (h.trans h'.symm), ?_, ?_⟩
  · exact (Category.assoc _ _ _).trans
      ((congrArg (_ ≫ ·) (pushout.inl_desc _ _ _)).trans (pushout.inr_desc _ _ _))
  · rw [Category.assoc, Category.assoc, pushout.inl_desc, h]

/-- In a complete Segal space maps of a simplex into the vertices which lie in one component of a
Kan complex of maps give points of one component. -/
theorem π₀_mk_mapPoint_eq {L : SimplicialSpace.{u}} (hF : L.IsDiscretelyFibrant)
    (hL : L.IsCompleteSegalSpace) {m : ℕ} {S : SSet.{u}} [SSet.KanComplex S]
    (ι : S ⟶ (ihom (Δ[m] : SSet.{u})).obj L.levelVertices) {z w : S _⦋0⦌}
    {u u' : (Δ[m] : SSet.{u}) ⟶ L.levelVertices} (hz : ι.app _ z = ihomVertex u)
    (hw : ι.app _ w = ihomVertex u') (h : SSet.π₀.mk z = SSet.π₀.mk w) :
    SSet.π₀.mk (mapPoint u) = SSet.π₀.mk (mapPoint u') := by
  obtain ⟨e⟩ := nonempty_edge_of_π₀_mk_eq h
  obtain ⟨g, hv, hb⟩ := exists_invertibleChain (SSet.yonedaEquiv.symm e.edge)
  let b : (Δ[0] : SSet.{u}) ⟶ invertibleChainShape :=
    SSet.stdSimplex.δ (1 : Fin 2) ≫ retractionShapeEdge 0 ≫ pushout.inl _ _
  let U : (Δ[m] : SSet.{u}) ⊗ invertibleChainShape ⟶ L.levelVertices := uncurry (g ≫ ι)
  have key : ∀ (c : (Δ[0] : SSet.{u}) ⟶ invertibleChainShape) (s : S _⦋0⦌)
      (q : (Δ[m] : SSet.{u}) ⟶ L.levelVertices), c ≫ g = SSet.yonedaEquiv.symm s →
      ι.app _ s = ihomVertex q → (Δ[m] : SSet.{u}) ◁ c ≫ U = fst _ _ ≫ q := by
    intro c s q hc hq
    rw [← uncurry_natural_left, ← Category.assoc, hc, SSet.yonedaEquiv_symm_comp, hq, ihomVertex,
      Equiv.symm_apply_apply, uncurry_curry]
  have hv' : (Δ[m] : SSet.{u}) ◁ invertibleChainVertex ≫ U = fst _ _ ≫ u' :=
    key _ w u' (hv.trans (by rw [SSet.stdSimplex.δ_comp_yonedaEquiv_symm, e.tgt_eq])) hw
  have hb' : (Δ[m] : SSet.{u}) ◁ b ≫ U = fst _ _ ≫ u :=
    key _ z u (hb.trans (by rw [SSet.stdSimplex.δ_comp_yonedaEquiv_symm, e.src_eq])) hz
  have hU : SSet.π₀.mk (mapPoint U) =
      SSet.π₀.mk (mapPoint (fst (Δ[m] : SSet.{u}) invertibleChainShape ≫ u')) := by
    refine (IsWeakEquivalence.of_rlp
      (hF.restrictionEquivalences_vertex_tensor hL m)).bijective_mapπ₀.1 ?_
    rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk, precomp_mapPoint, precomp_mapPoint, hv',
      ← Category.assoc, CartesianMonoidalCategory.whiskerLeft_fst]
  let j : (Δ[m] : SSet.{u}) ⟶ (Δ[m] : SSet.{u}) ⊗ invertibleChainShape :=
    lift (𝟙 _) (SSet.stdSimplex.isTerminalObj₀.from _) ≫ (Δ[m] : SSet.{u}) ◁ b
  have := congrArg (SSet.mapπ₀ (mapSpace.precomp (discreteSpaceMap j) L)) hU
  rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk, precomp_mapPoint, precomp_mapPoint] at this
  rw [show j ≫ U = u by
      rw [Category.assoc, hb', ← Category.assoc, CartesianMonoidalCategory.lift_fst,
        Category.id_comp],
    show j ≫ fst _ _ ≫ u' = u' by
      rw [Category.assoc, CartesianMonoidalCategory.whiskerLeft_fst_assoc, ← Category.assoc,
        CartesianMonoidalCategory.lift_fst, Category.id_comp]] at this
  exact this

end SimplicialSpace

namespace MultiSimplicialSpace

variable {n : ℕ} (i : Fin n) {X : MultiSimplicialSpace.{u} n}

/-- In an injectively fibrant complete `n`-fold Segal space two points whose classified vertices
lie in one component of the classification lie in one component. -/
theorem π₀_mk_eq_of_selfSimplex (hX : IsInjectivelyFibrant X)
    (hC : X.IsCompleteNFoldSegalSpace) {k : MultiSimplex n} (x y : (X.obj (op k)) _⦋0⦌)
    (z w : ((classify i X).obj (op k)) _⦋0⦌) (hz : z.1 = ihomVertex (selfSimplex i x))
    (hw : w.1 = ihomVertex (selfSimplex i y)) (h : SSet.π₀.mk z = SSet.π₀.mk w) :
    SSet.π₀.mk x = SSet.π₀.mk y := by
  have hF := isDiscretelyFibrant_direction hX i k
  have hS : IsSegalAlong i X :=
    ⟨isDiscretelyFibrant_direction hX i, fun j ↦ hC.isSegal i j⟩
  have : SSet.KanComplex
      (pinnedMaps (directionObjects i X (op k)) (Δ[(k i).len] : SSet.{u}) : SSet.{u}) :=
    kanComplex_classify hS (op k)
  have := SimplicialSpace.π₀_mk_mapPoint_eq hF (hC.isCompleteSegalSpace_direction hX i k)
    (m := (k i).len) (pinnedMaps (directionObjects i X (op k)) _).ι hz hw h
  have := congrArg (SSet.mapπ₀ (SimplicialSpace.evalStd (k i) (X.direction i k)).hom) this
  rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk] at this
  erw [SimplicialSpace.evalStd_app_mapPoint, SimplicialSpace.evalStd_app_mapPoint] at this
  simp only [selfSimplex] at this
  erw [Equiv.apply_symm_apply, Equiv.apply_symm_apply] at this
  have hi : IsIso (GammaSpace.directionSelf i k) := (isIso_pi_iff _).2 fun j ↦ by
    change IsIso (dite _ _ _)
    split_ifs <;> infer_instance
  exact (IsWeakEquivalence.of_isIso (X.map (GammaSpace.directionSelf i k).op)).bijective_mapπ₀.1
    ((SSet.mapπ₀_mk _ x).trans (this.trans (SSet.mapπ₀_mk _ y).symm))

end MultiSimplicialSpace

end Canon
