import Canon.Lemmas.Supplements.PresentableMorita.Duals.Proofs.BackwardLifting

/-!
# Adjoints along a resolution

Let `N : r → s` be an arrow of a simplicial infinity-category with the Segal condition.  If `κ`, to
`r`, and the composite of `κ` and `N` have right adjoints, so has `N`, provided that composition
with `κ` detects invertible 2-morphisms and keeps geometric realisations, as does composition with
`N`. This is the theorem on coresolutions for the opposite.

## Main results

* `Supplements.hasRightAdjointArrow_of_comp`
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite InfinityCat
open SimplexCategory (rev const)

noncomputable section

namespace Supplements

variable {Φ : SimplicialObject SSet.{u}}

/-- The triangles before an opposite arrow. -/
theorem trianglesBefore_opSimplex (b : Φ _⦋0⦌ _⦋0⦌) (f : Φ _⦋1⦌ _⦋0⦌) :
    trianglesBefore (oppositeFamily Φ) (opSimplex b) (opSimplex f) = (trianglesAfter Φ f b).op :=
  (congrArg₂ (fun p q => fibre (lift p q) ((SSet.opObjEquiv.symm b, SSet.opObjEquiv.symm f) :
    (SSet.opFunctor.obj (Φ _⦋0⦌) ⊗ SSet.opFunctor.obj (Φ _⦋1⦌) : SSet.{u}) _⦋0⦌))
    (congrArg (fun θ => SSet.opFunctor.map (Φ.map (Quiver.Hom.op θ))) (rev_map_const 2).1)
    (oppositeFamily_δ 0)).trans
    (fibre_lift_op (Φ.δ 2) (Φ.map (const ⦋0⦌ ⦋2⦌ 2).op) f b)

/-- Composition of the arrows before an opposite arrow is composition with the arrow. -/
theorem exists_iso_composeBefore_op (b : Φ _⦋0⦌ _⦋0⦌) (f : Φ _⦋1⦌ _⦋0⦌) :
    ∃ (j : (trianglesBefore (oppositeFamily Φ) (opSimplex b) (opSimplex f) : SSet.{u}) ≅
        SSet.opFunctor.obj (trianglesAfter Φ f b : SSet.{u}))
      (k : (arrowsBetween (oppositeFamily Φ) (opSimplex b)
        (((oppositeFamily Φ).δ 0).app _ (opSimplex f)) : SSet.{u}) ≅
          SSet.opFunctor.obj (arrowsBetween Φ ((Φ.δ 1).app _ f) b : SSet.{u})),
      composeBefore (oppositeFamily Φ) (opSimplex b) (opSimplex f) ≫ k.hom =
        j.hom ≫ SSet.opFunctor.map (composeAfter Φ f b) := by
  have : SSet.opFunctor.{u}.IsEquivalence := SSet.opEquivalence.isEquivalence_functor
  obtain ⟨j, hj⟩ := exists_iso_op (trianglesBefore_opSimplex b f)
  obtain ⟨k, hk⟩ := exists_iso_op ((congrArg (arrowsBetween (oppositeFamily Φ) (opSimplex b))
    (δ_opSimplex 0 f)).trans (arrowsBetween_opSimplex ((Φ.δ 1).app _ f) b))
  refine ⟨j, k, ?_⟩
  rw [← cancel_mono (SSet.opFunctor.map (arrowsBetween Φ ((Φ.δ 1).app _ f) b).ι)]
  refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) hk).trans ?_)
  refine Eq.trans ?_ (Category.assoc _ _ _).symm
  refine Eq.trans ?_ (congrArg (j.hom ≫ ·) (SSet.opFunctor.map_comp _ _))
  refine Eq.trans ?_ (congrArg (j.hom ≫ ·) (SSet.opFunctor.map_comp (trianglesAfter Φ f b).ι
    (Φ.δ 1)).symm)
  refine Eq.trans ?_ (Category.assoc _ _ _)
  exact (congrArg ((trianglesBefore _ _ _).ι ≫ ·) (oppositeFamily_δ 1)).trans
    (congrArg (· ≫ SSet.opFunctor.map (Φ.δ 1)) hj.symm)

/-- The opposite of an opposite. -/
def unopIso {A B : SSet.{u}} (j : A ≅ SSet.opFunctor.obj B) : SSet.opFunctor.obj A ≅ B :=
  SSet.opFunctor.mapIso j ≪≫ SSet.opFunctorCompOpFunctorIso.app B

/-- A square with an opposite, turned round. -/
theorem unopIso_square {A A' B B' : SSet.{u}} {G : A ⟶ A'} {H : B ⟶ B'}
    {j : A ≅ SSet.opFunctor.obj B} {k : A' ≅ SSet.opFunctor.obj B'}
    (h : G ≫ k.hom = j.hom ≫ SSet.opFunctor.map H) :
    SSet.opFunctor.map G ≫ (unopIso k).hom = (unopIso j).hom ≫ H := by
  have n := SSet.opFunctorCompOpFunctorIso.hom.naturality H
  simp only [unopIso, Iso.trans_hom, Functor.mapIso_hom, Iso.app_hom, ← Category.assoc,
    ← Functor.map_comp, h]
  rw [Functor.map_comp, Category.assoc, Category.assoc]
  exact congrArg (_ ≫ ·) n

section Squares

variable {K A A' B B' : SSet.{u}} [SSet.Quasicategory A] [SSet.Quasicategory A'] {G : A ⟶ A'}
  {H : B ⟶ B'}

omit [SSet.Quasicategory A'] in
/-- Colimits in the opposite of an opposite. -/
theorem hasColimitsOfShape_op_of_iso (j : A ≅ SSet.opFunctor.obj B) (h : HasColimitsOfShape K B) :
    HasColimitsOfShape K (SSet.opFunctor.obj A) :=
  have : SSet.Quasicategory (SSet.opFunctor.obj A) := SSet.JoyalHorn.quasicategory_op
  h.of_isEquivalence (isEquivalence_of_isIso (unopIso j).hom)

variable {j : A ≅ SSet.opFunctor.obj B} {k : A' ≅ SSet.opFunctor.obj B'}
  (sq : G ≫ k.hom = j.hom ≫ SSet.opFunctor.map H)
include sq

/-- A functor that is the opposite of another one keeps the same colimits. -/
theorem preservesColimitsOfShape_op_of_square (h : PreservesColimitsOfShape K H) :
    PreservesColimitsOfShape K (SSet.opFunctor.map G) :=
  have : SSet.Quasicategory (SSet.opFunctor.obj A) := SSet.JoyalHorn.quasicategory_op
  have : SSet.Quasicategory (SSet.opFunctor.obj A') := SSet.JoyalHorn.quasicategory_op
  h.of_square (isEquivalence_of_isIso (unopIso j).hom) (isEquivalence_of_isIso (unopIso k).hom)
    (unopIso_square sq)

omit [SSet.Quasicategory A] [SSet.Quasicategory A'] in
/-- A functor that is the opposite of another one detects invertible morphisms if that does. -/
theorem isConservative_of_op_square (h : IsConservative H) : IsConservative G := fun x y e he => by
  have h₁ := (isConservative_opFunctor_map_iff H).2 h
  have h₂ : IsInvertibleEdge ((e.map j.hom).map (SSet.opFunctor.map H)) :=
    isInvertibleEdge_of_edge_eq (f := (e.map G).map k.hom)
      (ConcreteCategory.congr_hom (NatTrans.congr_app sq (op ⦋1⦌)) e.edge) (he.map k.hom)
  have h₃ := (h₁ _ h₂).map j.inv
  exact isInvertibleEdge_of_edge_eq (f := (e.map j.hom).map j.inv)
    (ConcreteCategory.congr_hom (NatTrans.congr_app j.hom_inv_id (op ⦋1⦌)) e.edge) h₃

end Squares

/-- **Adjoints along a resolution**: the last edge of a triangle has a right adjoint if the other
edges have, composition with the first one detects invertible 2-morphisms, and it keeps geometric
realisations, as does composition with the last one. -/
theorem hasRightAdjointArrow_of_comp (hΦ : IsSegalFamily Φ)
    (hc : ∀ a b, HasColimitsOfShape (NDelta.{u} 1) (arrowsBetween Φ a b : SSet.{u}))
    (T : Φ _⦋2⦌ _⦋0⦌)
    (hκ : ∀ b, PreservesColimitsOfShape (NDelta.{u} 1) (composeAfter Φ ((Φ.δ 2).app _ T) b))
    (hN : ∀ a, PreservesColimitsOfShape (NDelta.{u} 1) (composeBefore Φ a ((Φ.δ 0).app _ T)))
    (hκ' : ∀ b, IsConservative (composeAfter Φ ((Φ.δ 2).app _ T) b))
    (h₂ : HasRightAdjointArrow ((Φ.δ 2).app _ T)) (h₁ : HasRightAdjointArrow ((Φ.δ 1).app _ T)) :
    HasRightAdjointArrow ((Φ.δ 0).app _ T) := by
  have hΦ' := hΦ.oppositeFamily
  have := hΦ.quasicategory_arrowsBetween
  have := hΦ'.quasicategory_arrowsBetween
  have qa (f b) : SSet.Quasicategory (trianglesAfter Φ f b : SSet.{u}) :=
    quasicategory_of_rlp (hΦ.rlp_lastEdge f b)
  have qb (a f) : SSet.Quasicategory (trianglesBefore Φ a f : SSet.{u}) :=
    quasicategory_of_rlp (hΦ.rlp_firstEdgeBefore a f)
  have qa' (f b) : SSet.Quasicategory (trianglesAfter (oppositeFamily Φ) f b : SSet.{u}) :=
    quasicategory_of_rlp (hΦ'.rlp_lastEdge f b)
  have qb' (a f) : SSet.Quasicategory (trianglesBefore (oppositeFamily Φ) a f : SSet.{u}) :=
    quasicategory_of_rlp (hΦ'.rlp_firstEdgeBefore a f)
  have un (a : (oppositeFamily Φ) _⦋0⦌ _⦋0⦌) : ∃ a₀ : Φ _⦋0⦌ _⦋0⦌, opSimplex a₀ = a :=
    ⟨SSet.opObjEquiv (X := Φ _⦋0⦌) a, rfl⟩
  have e₀ := δ_opSimplex 0 T
  have e₁ := δ_opSimplex 1 T
  have e₂ := δ_opSimplex 2 T
  have c₁ : ∀ a b, HasColimitsOfShape (NDelta.{u} 1)
      (SSet.opFunctor.obj (arrowsBetween (oppositeFamily Φ) a b : SSet.{u})) := by
    intro a b
    obtain ⟨a, rfl⟩ := un a
    obtain ⟨b, rfl⟩ := un b
    obtain ⟨j, -⟩ := exists_iso_op (arrowsBetween_opSimplex b a)
    exact hasColimitsOfShape_op_of_iso j (hc b a)
  have c₂ : ∀ a, PreservesColimitsOfShape (NDelta.{u} 1) (SSet.opFunctor.map
      (composeBefore (oppositeFamily Φ) a (((oppositeFamily Φ).δ 0).app _ (opSimplex T)))) := by
    intro a
    obtain ⟨a, rfl⟩ := un a
    rw [e₀]
    obtain ⟨j, k, h⟩ := exists_iso_composeBefore_op a ((Φ.δ 2).app _ T)
    exact preservesColimitsOfShape_op_of_square h (hκ a)
  have c₃ : ∀ b, PreservesColimitsOfShape (NDelta.{u} 1) (SSet.opFunctor.map
      (composeAfter (oppositeFamily Φ) (((oppositeFamily Φ).δ 2).app _ (opSimplex T)) b)) := by
    intro b
    obtain ⟨b, rfl⟩ := un b
    rw [e₂]
    obtain ⟨j, k, h, -⟩ := exists_iso_composeAfter_op b ((Φ.δ 0).app _ T)
    exact preservesColimitsOfShape_op_of_square h (hN b)
  have c₄ : ∀ a, IsConservative (composeBefore (oppositeFamily Φ) a
      (((oppositeFamily Φ).δ 0).app _ (opSimplex T))) := by
    intro a
    obtain ⟨a, rfl⟩ := un a
    rw [e₀]
    obtain ⟨j, k, h⟩ := exists_iso_composeBefore_op a ((Φ.δ 2).app _ T)
    exact isConservative_of_op_square h (hκ' a)
  have key := hasRightAdjointArrow_of_comp_before hΦ' c₁ (opSimplex T) c₂ c₃ c₄
    (e₀ ▸ (hasRightAdjointArrow_opSimplex_iff hΦ).2 h₂)
    (e₁ ▸ (hasRightAdjointArrow_opSimplex_iff hΦ).2 h₁)
  rw [e₂] at key
  exact (hasRightAdjointArrow_opSimplex_iff hΦ).1 key

end Supplements

end
