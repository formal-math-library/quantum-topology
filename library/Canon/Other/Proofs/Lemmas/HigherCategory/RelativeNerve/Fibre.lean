import Canon.Other.Proofs.HigherCategory.Quasicategory.RelativeNerve
import Canon.Other.Proofs.Lemmas.HigherCategory.EquivalenceEdge

/-!
# The fibre maps of a functor preserving coCartesian edges

The fibre maps of a functor of relative nerves preserving coCartesian edges commute with the
maps of the diagrams up to an equivalence.
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite

namespace Canon.RelativeNerve

universe w v u

variable {C : Type u} [Category.{v} C] {F G : C ⥤ SSet.{max w u v}} {c c' : C}

/-- The simplices in the values of the coCartesian lift of an arrow at a vertex. -/
def pushEdgeFibre (f : c ⟶ c') (v : (F.obj c) _⦋0⦌) :
    ∀ j : Fin 2, (F.obj ((ComposableArrows.mk₁ f).obj j)).obj (op ⦋(j : ℕ)⦌)
  | ⟨0, _⟩ => v
  | ⟨1, _⟩ => (F.obj c').map (SimplexCategory.σ 0).op ((F.map f).app _ v)

/-- The coCartesian lift of an arrow at a vertex, as a simplex of the relative nerve. -/
def pushEdge (f : c ⟶ c') (v : (F.obj c) _⦋0⦌) : (relativeNerve F) _⦋1⦌ where
  base := ComposableArrows.mk₁ f
  fibre := pushEdgeFibre f v
  compat i j h := by
    match i, j, h with
    | ⟨0, _⟩, ⟨0, _⟩, _ =>
      show (F.map (𝟙 c)).app _ v = (F.obj c).map (initialIncl (j := (0 : Fin 2)) le_rfl).op v
      rw [CategoryTheory.Functor.map_id]
      exact ((F.obj c).map_id_apply _ v).symm
    | ⟨0, _⟩, ⟨1, _⟩, _ =>
      show (F.map f).app _ v = (F.obj c').map (initialIncl (Fin.zero_le (1 : Fin 2))).op
        ((F.obj c').map (SimplexCategory.σ 0).op ((F.map f).app _ v))
      rw [← Functor.map_comp_apply, ← op_comp]
      rw [show initialIncl (Fin.zero_le (1 : Fin 2)) ≫ SimplexCategory.σ 0 = 𝟙 ⦋0⦌ from
        SimplexCategory.isTerminalZero.hom_ext _ _]
      exact ((F.obj c').map_id_apply _ _).symm
    | ⟨1, _⟩, ⟨1, _⟩, _ =>
      show (F.map (𝟙 c')).app _ _ = (F.obj c').map (initialIncl (j := (1 : Fin 2)) le_rfl).op _
      rw [CategoryTheory.Functor.map_id]
      exact ((F.obj c').map_id_apply _ _).symm
    | ⟨1, _⟩, ⟨0, _⟩, h => exact (Nat.not_succ_le_zero 0 h).elim

/-- The lift is coCartesian. -/
theorem isCocartesianEdge_pushEdge (f : c ⟶ c') (v : (F.obj c) _⦋0⦌) :
    IsCocartesianEdge (pushEdge f v) :=
  SSet.isEquivalenceEdge_of_edge_eq (e := SSet.Edge.id ((F.map f).app _ v)) rfl
    ⟨SSet.Edge.InvStruct.invStructId _⟩

/-- Simplices over one object of dimension zero are known by their values. -/
theorem ext_toFibre {s t : Simplex G 0} (hs : s.base = (Functor.const _).obj c)
    (ht : t.base = (Functor.const _).obj c) (h : toFibre s hs = toFibre t ht) : s = t := by
  obtain ⟨sb, sf, sc⟩ := s
  obtain ⟨tb, tf, tc⟩ := t
  dsimp at hs ht
  subst hs ht
  refine Simplex.ext rfl (heq_of_eq (funext fun j ↦ ?_))
  obtain rfl : j = Fin.last 0 := Fin.ext (show (j : ℕ) = 0 by omega)
  simpa [toFibre] using h

/-- The source of the lift is the vertex it starts at. -/
theorem pull_pushEdge_source (f : c ⟶ c') (v : (F.obj c) _⦋0⦌) :
    (pushEdge f v).pull (SimplexCategory.δ 1) = (fibreIncl F c).app (op ⦋0⦌) v := by
  refine ext_toFibre (c := c) (ComposableArrows.ext₀ rfl) rfl ?_
  simp only [toFibre, Simplex.pull]
  show (F.map (𝟙 c)).app _ ((F.obj c).map _ v) = (F.map (𝟙 c)).app _ ((F.obj c).map _ v)
  exact congrArg _ (congrArg (fun k ↦ (F.obj c).map k v) (Quiver.Hom.unop_inj
    (SimplexCategory.isTerminalZero.hom_ext _ _)))

/-- The target of the lift is the pushed forward vertex. -/
theorem pull_pushEdge_target (f : c ⟶ c') (v : (F.obj c) _⦋0⦌) :
    (pushEdge f v).pull (SimplexCategory.δ 0) =
      (fibreIncl F c').app (op ⦋0⦌) ((F.map f).app _ v) := by
  refine ext_toFibre (c := c') (ComposableArrows.ext₀ rfl) rfl ?_
  simp only [toFibre, Simplex.pull]
  show (F.map (𝟙 c')).app _ ((F.obj c').map _ ((F.obj c').map _ ((F.map f).app _ v))) =
    (F.map (𝟙 c')).app _ ((F.obj c').map _ ((F.map f).app _ v))
  exact congrArg _ (((F.obj c').map_comp_apply _ _ _).symm.trans
    (congrArg (fun k ↦ (F.obj c').map k _) (Quiver.Hom.unop_inj
      (SimplexCategory.isTerminalZero.hom_ext _ _))))

/-- The component of an edge over an arrow goes from the pushed forward source to the target. -/
theorem edge_of_base_eq {f : c ⟶ c'} (s : (relativeNerve G) _⦋1⦌)
    (hs : s.base = ComposableArrows.mk₁ f) (he : IsCocartesianEdge s) :
    ∀ (h₀ : (s.pull (SimplexCategory.δ 1)).base = (Functor.const _).obj c)
      (h₁ : (s.pull (SimplexCategory.δ 0)).base = (Functor.const _).obj c'),
      ∃ e : SSet.Edge ((G.map f).app _ (toFibre (s.pull (SimplexCategory.δ 1)) h₀))
        (toFibre (s.pull (SimplexCategory.δ 0)) h₁), SSet.IsEquivalenceEdge_o e := by
  obtain ⟨base, fibre, compat⟩ := s
  dsimp at hs
  subst hs
  intro h₀ h₁
  have hc : (G.map f).app _ (fibre 0) =
      (G.obj c').map (initialIncl (Fin.zero_le (1 : Fin 2))).op (fibre 1) :=
    compat 0 1 (Fin.zero_le _)
  have hsrc : (G.obj c').map (SimplexCategory.δ (1 : Fin 2)).op (fibre 1) =
      (G.map f).app _ (toFibre (Simplex.pull (SimplexCategory.δ 1)
        ⟨ComposableArrows.mk₁ f, fibre, compat⟩) h₀) := by
    refine Eq.trans ?_ (Eq.trans hc.symm (congrArg ((G.map f).app _) ?_))
    · refine congrArg (fun k ↦ (G.obj c').map k (fibre 1)) (Quiver.Hom.unop_inj ?_)
      exact SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun i ↦ by
        obtain rfl : i = 0 := Fin.ext (Nat.lt_one_iff.1 i.isLt)
        rfl))
    · show fibre 0 = (G.map (𝟙 c)).app _ ((G.obj c).map _ (fibre 0))
      rw [CategoryTheory.Functor.map_id]
      exact ((G.obj c).map_id_apply _ (fibre 0)).symm.trans (congrArg
        (fun k ↦ (G.obj c).map k (fibre 0)) (Quiver.Hom.unop_inj
          (SimplexCategory.isTerminalZero.hom_ext _ _)))
  have htgt : (G.obj c').map (SimplexCategory.δ (0 : Fin 2)).op (fibre 1) =
      toFibre (Simplex.pull (SimplexCategory.δ 0)
        ⟨ComposableArrows.mk₁ f, fibre, compat⟩) h₁ := by
    show _ = (G.map (𝟙 c')).app _ ((G.obj c').map _ (fibre 1))
    rw [CategoryTheory.Functor.map_id]
    refine congrArg (fun k ↦ (G.obj c').map k (fibre 1)) (Quiver.Hom.unop_inj ?_)
    exact SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun i ↦ by
      obtain rfl : i = 0 := Fin.ext (Nat.lt_one_iff.1 i.isLt)
      rfl))
  exact ⟨SSet.Edge.mk (show (G.obj c') _⦋1⦌ from fibre 1) hsrc htgt,
    SSet.isEquivalenceEdge_of_edge_eq (e := SSet.Edge.mk' _) rfl he⟩

/-- The fibre maps of a functor preserving coCartesian edges commute with the maps of the diagrams
up to equivalence. -/
theorem exists_isEquivalenceEdge_fibreMap (Φ : (functorSpace F G) _⦋0⦌) (f : c ⟶ c')
    (v : (F.obj c) _⦋0⦌) :
    ∃ e : SSet.Edge ((G.map f).app _ ((fibreMap Φ c).app _ v))
      ((fibreMap Φ c').app _ ((F.map f).app _ v)), SSet.IsEquivalenceEdge_o e := by
  let z : (SSet.stdSimplex.obj (op ⦋0⦌).unop : SSet.{max w u v}) _⦋0⦌ :=
    SSet.stdSimplex.objEquiv.symm (SimplexCategory.const _ _ 0)
  let s : (relativeNerve G) _⦋1⦌ := Φ.hom.app _
    (pushEdge f v, (SSet.stdSimplex.obj (op ⦋0⦌).unop).map (SimplexCategory.σ 0).op z)
  have hs : s.base = ComposableArrows.mk₁ f := Φ.base_eq _ _
  have face : ∀ i : Fin 2, s.pull (SimplexCategory.δ i) =
      Φ.hom.app _ ((pushEdge f v).pull (SimplexCategory.δ i), z) := fun i ↦ by
    refine (NatTrans.naturality_apply Φ.hom (SimplexCategory.δ i).op _).symm.trans ?_
    exact congrArg (Φ.hom.app _) (Prod.ext rfl
      (SSet.stdSimplex.objEquiv.injective (SimplexCategory.isTerminalZero.hom_ext _ _)))
  have e₀ : s.pull (SimplexCategory.δ 1) =
      Φ.hom.app _ ((fibreIncl F c).app (op ⦋0⦌) v, z) := by
    rw [face, pull_pushEdge_source]
  have e₁ : s.pull (SimplexCategory.δ 0) =
      Φ.hom.app _ ((fibreIncl F c').app (op ⦋0⦌) ((F.map f).app _ v), z) := by
    rw [face, pull_pushEdge_target]
  obtain ⟨e, he⟩ := edge_of_base_eq s hs (Φ.cocartesian z _ (isCocartesianEdge_pushEdge f v))
    ((congrArg Simplex.base e₀).trans (Φ.base_eq _ _))
    ((congrArg Simplex.base e₁).trans (Φ.base_eq _ _))
  exact ⟨SSet.Edge.mk e.edge
    (e.src_eq.trans (congrArg ((G.map f).app _) (toFibre_congr e₀ _ (Φ.base_eq _ _))))
    (e.tgt_eq.trans (toFibre_congr e₁ _ (Φ.base_eq _ _))),
    SSet.isEquivalenceEdge_of_edge_eq (e := e) rfl he⟩

end Canon.RelativeNerve
