/-
The diagrams of the highest morphisms between algebras.
-/
import Canon.Lemmas.PrTensor.Proofs.AlgebraPoints.CellValues
import Canon.Lemmas.PrTensor.Proofs.AlgebraPoints.IteratedMorphisms

/-!
# Morphisms between algebras with fixed ends

Let `X` be a space of algebras with `n` compatible multiplications in the rows of a bicategory, of
their maps and of chains of these.  Let `Z` be an iterated space of morphisms of `X` that keeps the
last two directions.  The objects of `Z` are algebras, the morphisms between two objects are maps of
algebras, and the morphisms between these are modifications.

## Main definitions and results

* `PrTensor.AlgebraPoints.Frame`: names for the entries of the multi-indices.
* `PrTensor.AlgebraPoints.objectDiagram`, `PrTensor.AlgebraPoints.morphismDiagram`: the diagrams of
  the objects and of the morphisms.
* `PrTensor.AlgebraPoints.exists_curry_morphismDiagram_eq`: the morphisms are transformations.
* `PrTensor.AlgebraPoints.π₀_mk_eq_of_curry`: paths of morphisms.
* `PrTensor.AlgebraPoints.CellSpace.exists_eq_const`: the morphisms between two of these form a
  discrete space.
-/

universe u v w w'

noncomputable section

open CategoryTheory Simplicial Opposite MonoidalCategory Bicategory Published2.DuskinNerve
open InfinityCat HigherCat HigherCat.Bridge CobordismLow.DualLink
open Canon.MultiSimplicialSpace
open Canon (MultiSimplex MultiSimplicialSpace)
open ComparisonTheorems.TCPresentation hiding IsUnitCell exists_edge_of_diagram
open ComparisonTheorems.TCPresentation.Diagrams (restrictFunctor restrictMap)

namespace PrTensor.AlgebraPoints

/-- Names for the entries of multi-indices that depend on a double index: those in the directions of
the algebras do not depend on it, and the other two are the entries of the double index. -/
structure Frame {n : ℕ} (E : MultiSimplex 2 ⥤ MultiSimplex (n + 1 + 1))
    (I : Fin n → SimplexCategory) where
  /-- The entries in the directions of the algebras. -/
  algebra : (Functor.const _).obj I ≅ E ⋙ takeFunctor (n + 1) 1 ⋙ initFunctor n
  /-- The entry in the direction of the maps. -/
  map : Pi.eval _ 0 ≅ E ⋙ takeFunctor (n + 1) 1 ⋙ Pi.eval _ (Fin.last n)
  /-- The entry in the direction of the chains. -/
  chain : Pi.eval _ 1 ≅ E ⋙ dropFunctor (n + 1) 1 ⋙ Pi.eval _ 0

/-- The lengths of the chains at the multi-indices of a frame. -/
theorem Frame.chainLength_eq {n : ℕ} {E : MultiSimplex 2 ⥤ MultiSimplex (n + 1 + 1)}
    {I : Fin n → SimplexCategory} (φ : Frame E I) (l : MultiSimplex 2) :
    chainLength (E.obj l) = l 1 :=
  (SimplexCategory.skeletal ⟨φ.chain.app l⟩).symm

/-- Diagrams on a cylinder and on a point that agree over a point agree at this end of the
cylinder. -/
theorem comap_inclAt_eq_of_whiskerLeft {B : Type v} [Bicategory.{w, w'} B] {A : SSet.{u}}
    {D : Diagram (A ⊗ Δ[1]) B} {D' : Diagram (A ⊗ Δ[0]) B} {f : ⦋0⦌ ⟶ ⦋1⦌} {g : ⦋0⦌ ⟶ ⦋0⦌}
    (h : D.comap (A ◁ SSet.stdSimplex.map f) = D'.comap (A ◁ SSet.stdSimplex.map g)) {p : Fin 2}
    (hf : f = SimplexCategory.const ⦋0⦌ ⦋1⦌ p) :
    D.comap (inclAt A (SSet.stdSimplex.obj₀Equiv.symm p)) =
      D'.comap (inclAt A (SSet.stdSimplex.obj₀Equiv.symm 0)) := by
  subst hf
  have h₁ := inclAt_comp_whiskerLeft A (SSet.stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ p))
    (SSet.stdSimplex.obj₀Equiv.symm 0)
  have h₂ := inclAt_comp_whiskerLeft A (SSet.stdSimplex.map g) (SSet.stdSimplex.obj₀Equiv.symm 0)
  refine (congrArg (fun ψ => D.comap ψ) h₁).symm.trans ((congrArg (Diagram.comap (inclAt A _))
    h).trans ((congrArg (fun ψ => D'.comap ψ) h₂).trans ?_))
  exact congrArg (fun v => D'.comap (inclAt A v))
    (SSet.stdSimplex.obj₀Equiv.injective (Subsingleton.elim (α := Fin 1) _ _))

section Diagrams

variable {B : Type v} [Bicategory.{w, w'} B] {n : ℕ}
  {X : NUpleSimplicialSpace.{max v w w'} (n + 1 + 1)}
  (j : X ⟶ (rowsAmbient (rows B) n).obj (1 : ℕ)) {I : Fin n → SimplexCategory}

/-- The diagram of a single algebra is that of a chain of maps of length zero. -/
theorem algebraDiagram_as {K : Fin (n + 1 + 1) → SimplexCategory} (γ : I ≅ algebraIndex K)
    (δ : ⦋0⦌ ≅ mapLength K) (y : (X.obj (op K)) _⦋0⦌) : (algebraDiagram j γ δ y).as =
      (mapDiagram j γ δ y).comap (inclAt _ (SSet.stdSimplex.obj₀Equiv.symm 0)) := by
  have key {S T : SSet.{max v w w'}} {l : SimplexCategory} (D : Diagram S (Chains B l)) (g : T ⟶ S)
      (i : Fin (l.len + 1)) : Chains.eval i (D.comap g) = (Chains.eval i D).comap g := rfl
  exact key _ _ 0

/-- The diagrams of chains of maps are natural in the double index of a frame. -/
theorem Frame.mapDiagram_map {E : MultiSimplex 2 ⥤ MultiSimplex (n + 1 + 1)} (φ : Frame E I)
    {l l' : MultiSimplex 2} (hl : l 1 = ⦋0⦌) (f : l' ⟶ l) (y : (X.obj (op (E.obj l))) _⦋0⦌) :
    mapDiagram j (φ.algebra.app l') (φ.map.app l') ((X.map (E.map f).op).app _ y) =
      (mapDiagram j (φ.algebra.app l) (φ.map.app l) y).comap (_ ◁ SSet.stdSimplex.map (f 0)) := by
  refine (AlgebraPoints.mapDiagram_map j ((φ.chainLength_eq l).trans hl) (f := 𝟙 I)
    ((Category.id_comp _).trans ?_) (φ.map.hom.naturality f) y).trans
      (congrArg (fun ψ => Diagram.comap ψ _) ?_)
  · exact (Category.id_comp _).symm.trans (φ.algebra.hom.naturality f)
  · exact (congrArg (· ⊗ₘ _) ((NDelta.overFunctor n).map_id I)).trans
      (MonoidalCategory.id_tensorHom _ _)

variable {Z : MultiSimplicialSpace.{max v w w'} 2} (c : CellSpace X Z) (φ : Frame c.index I)

/-- The diagram of an object. -/
def objectDiagram (x : Z.Object) : Diagrams (NDelta.over.{max v w w'} I) B :=
  algebraDiagram j (φ.algebra.app (MultiSimplex.zero 2)) (φ.map.app (MultiSimplex.zero 2))
    (c.point x)

/-- The diagram of an object is that of a chain of maps of length zero. -/
theorem objectDiagram_as (x : Z.Object) : (objectDiagram j c φ x).as =
    (mapDiagram j (φ.algebra.app (MultiSimplex.zero 2)) (φ.map.app (MultiSimplex.zero 2))
      (c.point x)).comap (inclAt _ (SSet.stdSimplex.obj₀Equiv.symm 0)) :=
  algebraDiagram_as j _ _ _

variable {x y : Z.Object}

/-- The diagram of a morphism between two objects. -/
def morphismDiagram (z : (Hom x y).Object) : Diagram (NDelta.over.{max v w w'} I ⊗ Δ[1]) B :=
  mapDiagram j (φ.algebra.app _) (φ.map.app ((MultiSimplex.cons 1).obj (⦋1⦌, MultiSimplex.zero 1)))
    ((c.hom x y).point z)

/-- The ends of the diagram of a morphism are the diagrams of its ends. -/
theorem comap_morphismDiagram (z : (Hom x y).Object) (p : Fin 2) :
    (morphismDiagram j c φ z).comap (inclAt _ (SSet.stdSimplex.obj₀Equiv.symm p)) =
      (objectDiagram j c φ (![x, y] p)).as := by
  have h (p : Fin 2) :
      (morphismDiagram j c φ z).comap (_ ◁ SSet.stdSimplex.map (SimplexCategory.δ p)) =
        (mapDiagram j (φ.algebra.app _) (φ.map.app _) (c.point (![y, x] p))).comap
          (_ ◁ SSet.stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0)) := by
    refine (φ.mapDiagram_map j (l := (MultiSimplex.cons 1).obj (⦋1⦌, MultiSimplex.zero 1)) rfl
      ((MultiSimplex.cons 1).map (X := (⦋0⦌, MultiSimplex.zero 1)) (Y := (⦋1⦌, MultiSimplex.zero 1))
        (SimplexCategory.δ p, 𝟙 _)) _).symm.trans ?_
    refine (congrArg (mapDiagram j (φ.algebra.app _) (φ.map.app _)) (c.map_point_hom z p)).trans ?_
    exact φ.mapDiagram_map j (l := MultiSimplex.zero 2) rfl (MultiSimplex.toZero _) _
  fin_cases p
  · exact (comap_inclAt_eq_of_whiskerLeft (h 1) SimplexCategory.δ_one_eq_const).trans
      (objectDiagram_as j c φ x).symm
  · exact (comap_inclAt_eq_of_whiskerLeft (h 0) SimplexCategory.δ_zero_eq_const).trans
      (objectDiagram_as j c φ y).symm

/-- A morphism between two objects is a transformation between their diagrams that is an identity
over the sides. -/
theorem exists_curry_morphismDiagram_eq (z : (Hom x y).Object) :
    ∃ σ : objectDiagram j c φ x ⟶ objectDiagram j c φ y,
      curry (morphismDiagram j c φ z) = arrowDiagram σ ∧ ∀ i, I i ≠ ⦋0⦌ →
        ∀ ⦃I' : Fin n → SimplexCategory⦄ (f : I' ⟶ I), IsSide i f →
          ∃ h, restrictMap (shapeMap f) σ = eqToHom h :=
  exists_curry_mapDiagram_eq j _ (φ.map.app ((MultiSimplex.cons 1).obj (⦋1⦌, MultiSimplex.zero 1)))
    (c.hom x y).isCellInclusion_incl z rfl (comap_morphismDiagram j c φ z 0)
      (comap_morphismDiagram j c φ z 1)

variable {j} in
include φ in
/-- The space of morphisms between two morphisms is discrete: its simplices are constant. -/
theorem CellSpace.exists_eq_const (hj : ∀ K, Mono (j.app K)) (F G : (Hom x y).Object) (p : ℕ)
    (σ : Δ[p] ⟶ (Hom F G).obj (op (MultiSimplex.zero 0))) : ∃ v, σ = SSet.const v :=
  IsCellInclusion.exists_eq_const hj ((c.hom x y).hom F G).isCellInclusion_incl
    (φ.map.app ((MultiSimplex.cons 1).obj
      (⦋1⦌, (MultiSimplex.cons 0).obj (⦋1⦌, MultiSimplex.zero 0))))
    (fun h => absurd (congrArg SimplexCategory.len ((φ.chainLength_eq _).symm.trans h)) one_ne_zero)
    p σ

end Diagrams

section Paths

variable {B : Type v} [Bicategory.{w, w'} B]
  {P : Pseudofunctor B (LocallyDiscrete FinPtd.{max v w w'})}
  (hπ : ∀ l, InfinityCat.IsSymmetricMonoidal ((rowsProj P).app l)) {n : ℕ}
  {Y : SegalGamma ⥤ NUpleSimplicialSpace.{max v w w'} (n + 1 + 1)} {ι : Y ⟶ rowsAmbient (rows B) n}
  (hι : IsAlgRowsEmbedding (rowsProj P) ι) {X : NUpleSimplicialSpace.{max v w w'} (n + 1 + 1)}
  {j : X ⟶ Y.obj (1 : ℕ)} (hj : ∀ K, IsComponentInclusion (j.app K))
  {Z : MultiSimplicialSpace.{max v w w'} 2} (c : CellSpace X Z) {I : Fin n → SimplexCategory}
  (φ : Frame c.index I) {x y : Z.Object}

include hπ hι hj

/-- Two morphisms between two objects are homotopic if an invertible modification joins their
transformations that is an identity over the sides. -/
theorem π₀_mk_eq_of_curry {z z' : (Hom x y).Object}
    {A A' : Diagrams (NDelta.over.{max v w w'} I) B} {σ τ : A ⟶ A'}
    (hσ : curry (morphismDiagram (j ≫ ι.app (1 : ℕ)) c φ z) = arrowDiagram σ)
    (hτ : curry (morphismDiagram (j ≫ ι.app (1 : ℕ)) c φ z') = arrowDiagram τ) (β : σ ≅ τ)
    (hβ : ∀ i, I i ≠ ⦋0⦌ → ∀ ⦃I' : Fin n → SimplexCategory⦄ (f : I' ⟶ I), IsSide i f →
      ∃ h, (restrictFunctor (shapeMap f) A A').map β.hom = eqToHom h) :
    SSet.π₀.mk z = SSet.π₀.mk z' :=
  π₀_mk_eq_of_iso hπ hι hj (c.hom x y).isCellInclusion_incl _
    (φ.map.app ((MultiSimplex.cons 1).obj (⦋1⦌, MultiSimplex.zero 1))) (φ.chainLength_eq _) rfl rfl
      hσ hτ β hβ

end Paths

end PrTensor.AlgebraPoints
