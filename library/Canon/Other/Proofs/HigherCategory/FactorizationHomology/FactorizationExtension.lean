import Canon.Other.Proofs.HigherCategory.FactorizationHomology.ChiralHomology
import Canon.Other.Proofs.HigherCategory.FactorizationHomology.DiscsAndOpens

/-!
# Topological chiral homology of all open subsets

An algebra over little discs extends to the open subsets of a framed manifold: the extension
agrees with the algebra on discs and its value at each open subset is the colimit over the discs in
it. When the tensor product preserves colimits this is operadic left Kan extension.
-/

open CategoryTheory MonoidalCategory Opposite

universe u

namespace Canon

variable {n : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

namespace FramedSubmanifold

variable (M : FramedSubmanifold n E) (U : TopologicalSpace.Opens M.carrier)

/-- The points of an open subset of a framed manifold, in the ambient space. -/
def openPoints : Set E := Subtype.val '' (U : Set M.carrier)

theorem openPoints_subset : M.openPoints U ⊆ M.carrier := fun _ ⟨p, _, hp⟩ ↦ hp ▸ p.2

theorem exists_isOpen_openPoints :
    ∃ W : Set E, IsOpen W ∧ M.openPoints U = M.carrier ∩ W := by
  obtain ⟨W, hW, hWU⟩ := isOpen_induced_iff.1 U.2
  refine ⟨W, hW, Set.ext fun e ↦ ⟨?_, ?_⟩⟩
  · rintro ⟨p, hp, rfl⟩
    exact ⟨p.2, (Set.ext_iff.1 hWU p).2 hp⟩
  · rintro ⟨he, heW⟩
    exact ⟨⟨e, he⟩, (Set.ext_iff.1 hWU ⟨e, he⟩).1 heW, rfl⟩

/-- An open subset of a framed manifold, with the restricted framing.

-/
noncomputable def restrictOpen : FramedSubmanifold n E where
  carrier := M.openPoints U
  isSubmanifold := Bordism.IsFibrewiseSubmanifold.of_local fun p hp ↦ by
    obtain ⟨W, hW, hUW⟩ := M.exists_isOpen_openPoints U
    refine ⟨_, W ×ˢ Set.univ, M.isSubmanifold, ⟨M.openPoints_subset U hp.1, Set.mem_univ _⟩,
      hW.prod isOpen_univ, ⟨?_, Set.mem_univ _⟩, fun q hq ↦ ?_⟩
    · exact (hUW ▸ hp.1 : p.1 ∈ M.carrier ∩ W).2
    · simp only [Set.mem_prod, Set.mem_univ, and_true, hUW, Set.mem_inter_iff]
      exact and_iff_left hq.1
  vec p := M.vec ⟨p.1, M.openPoints_subset U p.2⟩
  continuous_vec := M.continuous_vec.comp (continuous_subtype_val.subtype_mk _)
  linearIndependent p := M.linearIndependent _
  span_eq p := by
    obtain ⟨W, hW, hUW⟩ := M.exists_isOpen_openPoints U
    rw [M.span_eq ⟨p.1, M.openPoints_subset U p.2⟩]
    have hp : p.1 ∈ M.carrier ∩ W := hUW ▸ p.2
    refine congrArg _ (tangentConeAt_congr ?_)
    exact (nhdsWithin_inter_of_mem' (mem_nhdsWithin_of_mem_nhds (hW.mem_nhds hp.2))).symm.trans
      (congrArg (nhdsWithin _) hUW.symm)

end FramedSubmanifold

namespace OpenTuple

/-- The tuple consisting of one open subset. -/
def one {X : Type} [TopologicalSpace X] (U : TopologicalSpace.Opens X) : OpenTuple X where
  index := SegalGamma.mk 1
  member _ := U

end OpenTuple

variable {M : FramedSubmanifold n E} {U : TopologicalSpace.Opens M.carrier}

/-- One disc of a family of framed embeddings into an open subset, as embedded into the
manifold. -/
noncomputable def FramedEmbeddingFamily.includeOne {k l : ℕ}
    (j : FramedEmbeddingFamily (M.restrictOpen U) k l) (i : Fin k) :
    FramedEmbeddingFamily M 1 l where
  toFun _ x s := ⟨(j.toFun i x s).1, M.openPoints_subset U (j.toFun i x s).2⟩
  homotopy := j.homotopy.comp ⟨fun q ↦ (((i, q.1.1.2), q.1.2), q.2), by fun_prop⟩
  smooth _ := j.smooth i
  injective s p q h := by
    have h' : j.toFun i p.2 s = j.toFun i q.2 s := Subtype.ext (congrArg Subtype.val h :)
    have := j.injective s (a₁ := (i, p.2)) (a₂ := (i, q.2)) h'
    exact Prod.ext (Subsingleton.elim (α := Fin 1) _ _) (congrArg Prod.snd this :)
  det_ne_zero q := j.det_ne_zero _
  homotopy_zero p := j.homotopy_zero _
  homotopy_one _ x s a := j.homotopy_one i x s a

namespace DiscsInOpens

/-- A family of framed embeddings into an open subset as a family of discs in the tuple of that
one open subset. -/
noncomputable def ofEmbedding {X : SegalGamma} {l : ℕ}
    (j : FramedEmbeddingFamily (M.restrictOpen U) X.card l) :
    DiscsInOpens M X (OpenTuple.one U) l where
  map := SegalGamma.sumMap X.card
  disc i _ := j.includeOne i
  inside i _ _ _ x s := by
    obtain ⟨p, hp, he⟩ := (j.toFun i x s).2
    have hp' : (j.includeOne i).toFun 0 x s = p := Subtype.ext he.symm
    rw [hp']
    exact hp
  disjoint i i' _ _ hne _ x y s h :=
    hne (congrArg Prod.fst (j.injective s (a₁ := (i, x)) (a₂ := (i', y))
      (Subtype.ext (congrArg Subtype.val h :))))

end DiscsInOpens

namespace DiscsAndOpens

/-- The inclusion of little discs as the disc side of the cylinder (collage) over little discs and
the open subsets of `M`. -/
noncomputable def inclDiscs (M : FramedSubmanifold n E) :
    LittleDiscs.nerve n ⟶ DiscsAndOpens.nerve M where
  app m := ↾fun σ ↦
    { obj := fun x ↦ ForgetEnrichment.of SSet.{0}
        (DiscsAndOpens.of (.inl (LittleDiscs.vertexIndex σ x.as.down)) : DiscsAndOpens M)
      map := fun x y ↦ σ.map x y ≫
        { app := fun L ↦ ↾fun f ↦ DiscsAndOpensHom.discs f
          naturality := fun _ _ _ ↦ ConcreteCategory.hom_ext _ _ fun _ ↦ rfl }
      map_id := fun x ↦ (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (σ.map_id x)).trans
        (NatTrans.ext (funext fun _ ↦ ConcreteCategory.hom_ext _ _ fun _ ↦ rfl)))
      map_comp := fun x y z ↦ (Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ _) (σ.map_comp x y z)).trans
          (NatTrans.ext (funext fun _ ↦ ConcreteCategory.hom_ext _ _ fun _ ↦ rfl))) }
  naturality m m' u := ConcreteCategory.hom_ext _ _ fun σ ↦ rfl

/-- The object of a disc family or, for the new point, of an open subset. -/
def ofConeObj (U : TopologicalSpace.Opens M.carrier) : Option SegalGamma →
    SegalGamma ⊕ OpenTuple M.carrier
  | some X => .inl X
  | none => .inr (OpenTuple.one U)

/-- A simplex of maps in the cone over the discs in an open subset, among discs and opens. -/
noncomputable def ofConeHom : ∀ {X Y : Option SegalGamma} {l : ℕ},
    DiscConeHom (M.restrictOpen U) X Y l →
      DiscsAndOpensHom M (ofConeObj U X) (ofConeObj U Y) l
  | _, _, _, .discs f _ => .discs f
  | _, _, _, .embedding j => .embedding (DiscsInOpens.ofEmbedding j)
  | _, _, _, .apex => .opens (𝟙 _)

theorem ofConeHom_comap {X Y : Option SegalGamma} {l l' : ℕ}
    (u : C(TopologicalSimplex l', TopologicalSimplex l))
    (f : DiscConeHom (M.restrictOpen U) X Y l) :
    ofConeHom (f.comap u) = (ofConeHom f).comap u := by
  cases f <;> rfl

theorem ofConeHom_comp {X Y Z : Option SegalGamma} {l : ℕ}
    (f : DiscConeHom (M.restrictOpen U) X Y l) (g : DiscConeHom (M.restrictOpen U) Y Z l) :
    ofConeHom (f.comp g) = (ofConeHom f).comp (ofConeHom g) := by
  cases f with
  | discs f hf =>
    cases g with
    | discs g hg => rfl
    | embedding j =>
      refine congrArg DiscsAndOpensHom.embedding (DiscsInOpens.ext ?_ fun i h₁ h₂ ↦ ?_)
      · exact (SegalGamma.comp_sumMap f.map fun i ↦ hf i).symm
      · refine FramedEmbeddingFamily.ext (funext fun a ↦ funext fun x ↦ funext fun s ↦ ?_)
          (ContinuousMap.ext fun q ↦ ?_)
        · exact Subtype.ext rfl
        · rfl
  | embedding j =>
    cases g
    exact congrArg DiscsAndOpensHom.embedding (DiscsInOpens.postcomp_id _).symm
  | apex =>
    cases g
    exact congrArg DiscsAndOpensHom.opens (Category.comp_id _).symm

/-- The cone over the discs in an open subset, among discs and opens.

-/
noncomputable def ofCone (M : FramedSubmanifold n E) (U : TopologicalSpace.Opens M.carrier) :
    DiscCone.nerve (M.restrictOpen U) ⟶ DiscsAndOpens.nerve M where
  app m := ↾fun σ ↦
    { obj := fun x ↦ ForgetEnrichment.of SSet.{0}
        (DiscsAndOpens.of (ofConeObj U (DiscCone.vertexObj (m := m.unop.len) σ x.as.down)) :
          DiscsAndOpens M)
      map := fun x y ↦ σ.map x y ≫
        { app := fun L ↦ ↾fun f ↦ ofConeHom f
          naturality := fun _ _ u ↦ ConcreteCategory.hom_ext _ _ fun f ↦
            ofConeHom_comap (TopologicalSimplex.map u.unop) f }
      map_id := fun x ↦ (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (σ.map_id x)).trans
        (NatTrans.ext (funext fun L ↦ ConcreteCategory.hom_ext _ _ fun _ ↦ by
          show ofConeHom (DiscConeHom.id _ (DiscCone.vertexObj (m := m.unop.len) σ x.as.down) _) =
            DiscsAndOpensHom.id M _ _
          cases DiscCone.vertexObj (m := m.unop.len) σ x.as.down <;> rfl)))
      map_comp := fun x y z ↦ (Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ _) (σ.map_comp x y z)).trans
          (NatTrans.ext (funext fun _ ↦ ConcreteCategory.hom_ext _ _ fun _ ↦
            ofConeHom_comp _ _))) }
  naturality m m' u := ConcreteCategory.hom_ext _ _ fun σ ↦ rfl

open Simplicial

/-- The monotone map fixing the vertices at which `u` is `0` and sending the others to the last
vertex. -/
def raise {m : SimplexCategory} (u : Fin (m.len + 1) →o Fin 2) :
    m ⟶ SimplexCategory.mk (m.len + 1) :=
  SimplexCategory.Hom.mk
    { toFun := fun i ↦ if u i = 0 then i.castSucc else Fin.last _
      monotone' := fun i j hij ↦ by
        by_cases hj : u j = 0
        · have hi : u i = 0 := le_antisymm (hj ▸ u.monotone hij) (Fin.zero_le _)
          simp only [hi, hj, if_true]
          exact Fin.castSucc_le_castSucc_iff.2 hij
        · simp only [hj, if_false]
          exact Fin.le_last _ }

/-- The cylinder over the discs in an open subset, ending at that open subset.

-/
noncomputable def coneSimplex (M : FramedSubmanifold n E)
    (U : TopologicalSpace.Opens M.carrier) {m : SimplexCategoryᵒᵖ}
    (σ : (discsOver (M.restrictOpen U)).obj m) (u : (Δ[1] : SSet.{0}).obj m) :
    (DiscsAndOpens.nerve M).obj m :=
  (DiscsAndOpens.nerve M).map (raise (m := m.unop) (SSet.stdSimplex.asOrderHom u)).op
    ((ofCone M U).app _ σ.1)

end DiscsAndOpens

open Simplicial

namespace DiscAlgebra

variable {S : SymmetricMonoidalQuasicategory.{u}}

/-- A section over discs and open subsets of `M` is the topological chiral homology of the
algebra `A` on all open subsets: on discs it is `A`, it sends the inert maps of open subsets to
coCartesian edges, and on each open subset `U` it gives a colimit cocone under the diagram of the
discs in `U`.


-/
structure IsChiralHomologyExtension (A : DiscAlgebra n S) (M : FramedSubmanifold n E)
    (H : NerveSection (DiscsAndOpens.toGamma M).toNerve S.diagram) : Prop where
  /-- On discs it is the algebra. -/
  restrict : ∀ {m : SimplexCategoryᵒᵖ} (σ : (LittleDiscs.nerve n).obj m),
    H.app ((DiscsAndOpens.inclDiscs M).app m σ) = A.toSection.app σ
  /-- Inert maps of open subsets go to coCartesian edges. -/
  inert : ∀ e : ComposableArrows (OpenTuple M.carrier) 1,
    SegalGamma.IsInert e.hom.1 →
      (∀ i j, e.hom.1.toFun i = some j → e.left.member i = e.right.member j) →
        SSet.IsEquivalenceEdge_o (SSet.Edge.mk'
          (H.app (m := op ⦋1⦌) ((DiscsAndOpens.ofOpens M).ofNerve.app _ e)))
  /-- Each open subset gets a colimit cocone under the discs in it. -/
  colimit : ∀ U : TopologicalSpace.Opens M.carrier,
    ∃ η : (SSet.coconeSpace_o (A.discsDiagram (M.restrictOpen U))) _⦋0⦌,
      SSet.IsColimitCocone_o η ∧
      (SSet.coconeSpace_o.apex _).app _ η = H.app (m := op ⦋0⦌)
        ((DiscsAndOpens.ofOpens M).ofNerve.app _ (ComposableArrows.mk₀ (OpenTuple.one U))) ∧
      ∀ {m : SimplexCategoryᵒᵖ} (σ : (discsOver (M.restrictOpen U)).obj m)
        (u : (Δ[1] : SSet.{0}).obj m) (w : (Δ[0] : SSet.{u}).obj m),
        η.hom.app m ((ULift.up σ, w), SSet.stdSimplex.objEquiv.symm
            (SSet.stdSimplex.objEquiv u)) =
          (S.diagram.map (SegalGamma.sumMap _)).app m
            (H.app (DiscsAndOpens.coneSimplex M U σ u))

end DiscAlgebra

end Canon
