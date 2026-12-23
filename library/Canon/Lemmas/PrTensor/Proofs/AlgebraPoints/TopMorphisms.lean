/-
The morphisms between the highest morphisms between algebras.
-/
import Canon.Lemmas.PrTensor.Proofs.AlgebraPoints.ModificationCells
import Canon.Lemmas.PrTensor.Proofs.AlgebraPoints.MorphismDiagrams

/-!
# Morphisms between morphisms of algebras

Let `Z` be an iterated space of morphisms of a space of algebras whose morphisms are maps of
algebras.  A morphism between two such maps is a modification between their transformations that is
an identity over the sides, and it is determined by its diagram.

## Main definitions and results

* `PrTensor.AlgebraPoints.topDiagram`: the diagram of a morphism between two morphisms.
* `PrTensor.AlgebraPoints.exists_curry_topDiagram_eq`: its modification.
* `PrTensor.AlgebraPoints.eq_of_topDiagram_eq`: it is determined by its diagram.
* `PrTensor.AlgebraPoints.bijective_π₀_mk`: families of these that are the components.
-/

universe u v w w'

noncomputable section

open CategoryTheory Simplicial Opposite MonoidalCategory Bicategory Published2.DuskinNerve
open InfinityCat HigherCat HigherCat.Bridge
open Canon.MultiSimplicialSpace
open Canon (MultiSimplex MultiSimplicialSpace)
open ComparisonTheorems.TCPresentation hiding IsUnitCell exists_edge_of_diagram
open ComparisonTheorems.TCPresentation.Diagrams (restrictFunctor)

namespace PrTensor.AlgebraPoints

/-- An isomorphism of simplices and the places of a map from a point. -/
theorem toOrderHom_eq_of_comp {a a' b b' : SimplexCategory} {e : a ⟶ b} {e' : a' ≅ b'} {f : a ⟶ a'}
    {g : b ⟶ b'} (h : e ≫ g = f ≫ e'.hom) (hb : b = ⦋0⦌) (i : Fin (a.len + 1))
    (k : Fin (b.len + 1)) : e'.hom.toOrderHom (f.toOrderHom i) = g.toOrderHom k := by
  subst hb
  obtain rfl : e.toOrderHom i = k := Subsingleton.elim (α := Fin 1) _ _
  exact (congrArg (fun f => SimplexCategory.Hom.toOrderHom f i) h).symm

/-- The double index of the morphisms between two morphisms. -/
abbrev topIndex : MultiSimplex 2 :=
  (MultiSimplex.cons 1).obj (⦋1⦌, (MultiSimplex.cons 0).obj (⦋1⦌, MultiSimplex.zero 0))

variable {B : Type v} [Bicategory.{w, w'} B]

/-- A diagram of chains is determined by the one along an isomorphism of the lengths. -/
theorem reindex_injective {S : SSet.{max v w w'}} {l l' : SimplexCategory} (e : l' ≅ l) :
    Function.Injective (Chains.reindex (K := S) (B := B) e.hom) := fun D D' h => by
  have key (D : Diagram S (Chains B l)) : Chains.reindex e.inv (Chains.reindex e.hom D) = D :=
    congrArg (fun f => Chains.reindex f D) e.inv_hom_id
  exact (key D).symm.trans ((congrArg (Chains.reindex e.inv) h).trans (key D'))

variable {n : ℕ} {X : NUpleSimplicialSpace.{max v w w'} (n + 1 + 1)}
  (j : X ⟶ (rowsAmbient (rows B) n).obj (1 : ℕ)) {I : Fin n → SimplexCategory}
  {Z : MultiSimplicialSpace.{max v w w'} 2} (c : CellSpace X Z) (φ : Frame c.index I)
  {x y : Z.Object} {F G : (Hom x y).Object}

/-- The diagram of a morphism between two morphisms. -/
def topDiagram (z : (Hom F G).Object) :
    Diagram (NDelta.over.{max v w w'} I ⊗ Δ[1]) (Chains B ⦋1⦌) :=
  chainDiagram j (φ.algebra.app topIndex) (φ.map.app topIndex) (φ.chain.app topIndex)
    (((c.hom x y).hom F G).point z)

/-- The diagrams at the places of a morphism between two morphisms are those of its ends. -/
theorem eval_topDiagram (z : (Hom F G).Object) (p : Fin 2) :
    Chains.eval p (topDiagram j c φ z) = morphismDiagram j c φ (![F, G] p) := by
  let l : MultiSimplex 2 :=
    (MultiSimplex.cons 1).obj (⦋1⦌, (MultiSimplex.cons 0).obj (⦋0⦌, MultiSimplex.zero 0))
  have key {A : SSet.{max v w w'}} {D : Diagram A B} {ψ : A ⟶ A} (h : ψ = 𝟙 A) : D.comap ψ = D := by
    subst h
    rfl
  have h (p q : Fin 2) (hp : (SimplexCategory.δ (n := 0) p).toOrderHom 0 = q) :
      Chains.eval q (topDiagram j c φ z) = morphismDiagram j c φ (![G, F] p) := by
    let f : l ⟶ topIndex := (MultiSimplex.cons 1).map
      (X := (⦋1⦌, (MultiSimplex.cons 0).obj (⦋0⦌, MultiSimplex.zero 0)))
      (Y := (⦋1⦌, (MultiSimplex.cons 0).obj (⦋1⦌, MultiSimplex.zero 0)))
      (𝟙 _, (MultiSimplex.cons 0).map (X := (⦋0⦌, MultiSimplex.zero 0))
        (Y := (⦋1⦌, MultiSimplex.zero 0)) (SimplexCategory.δ p, 𝟙 _))
    have h₁ := mapDiagram_map_eq_eval j (γ := φ.algebra.app topIndex) (δ := φ.map.app topIndex)
      (ε := φ.chain.app topIndex) (γ₀ := φ.algebra.app l) (δ₀ := φ.map.app l) (f := 𝟙 I)
      (u := c.index.map f) (φ.algebra.hom.naturality f) (φ.map.hom.naturality f) (i := q)
      (hp ▸ toOrderHom_eq_of_comp (e' := φ.chain.app topIndex) (φ.chain.hom.naturality f).symm
        (φ.chainLength_eq l) 0 0) (((c.hom x y).hom F G).point z)
    have h₂ := φ.mapDiagram_map j (l := (MultiSimplex.cons 1).obj (⦋1⦌, MultiSimplex.zero 1))
      (l' := l) rfl ((MultiSimplex.cons 1).map
        (X := (⦋1⦌, (MultiSimplex.cons 0).obj (⦋0⦌, MultiSimplex.zero 0)))
        (Y := (⦋1⦌, MultiSimplex.zero 1)) (𝟙 _, MultiSimplex.toZero _))
      ((c.hom x y).point (![G, F] p))
    refine (key ?_).symm.trans (h₁.symm.trans ((congrArg
      (mapDiagram j (φ.algebra.app l) (φ.map.app l)) ((c.hom x y).map_point_hom z p)).trans
        (h₂.trans (key ?_))))
    · exact (congrArg₂ (· ⊗ₘ ·) ((NDelta.overFunctor n).map_id I) (SSet.stdSimplex.map_id _)).trans
        (MonoidalCategory.id_tensorHom_id _ _)
    · exact (congrArg (MonoidalCategoryStruct.whiskerLeft _) (SSet.stdSimplex.map_id _)).trans
        (MonoidalCategory.whiskerLeft_id _ _)
  fin_cases p
  · exact h 1 0 rfl
  · exact h 0 1 rfl

/-- A morphism between two morphisms is a modification between their transformations that is an
identity over the sides. -/
theorem exists_curry_topDiagram_eq (z : (Hom F G).Object)
    {A A' : Diagrams (NDelta.over.{max v w w'} I) B} {σ τ : A ⟶ A'}
    (hσ : curry (morphismDiagram j c φ F) = arrowDiagram σ)
    (hτ : curry (morphismDiagram j c φ G) = arrowDiagram τ) :
    ∃ u : σ ⟶ τ, curry (topDiagram j c φ z) =
      arrowDiagram (Chains.ofChain (ComposableArrows.mk₁ u)) ∧ ∀ i, I i ≠ ⦋0⦌ →
        ∀ ⦃I' : Fin n → SimplexCategory⦄ (f : I' ⟶ I), IsSide i f →
          ∃ h, (restrictFunctor (shapeMap f) A A').map u = eqToHom h :=
  exists_curry_chainDiagram_eq j _ _ _ ((c.hom x y).hom F G).isCellInclusion_incl z rfl
    ((congrArg curry (eval_topDiagram j c φ z 0)).trans hσ)
      ((congrArg curry (eval_topDiagram j c φ z 1)).trans hτ)

variable {P : Pseudofunctor B (LocallyDiscrete FinPtd.{max v w w'})}
  (hP : ∀ (x : B) {m : FinPtd.{max v w w'}} (φ : (P.obj x).as ⟶ m), ∃ (y : B) (e : x ⟶ y),
    ComposableArrows.mk₁ (baseMap P e) = ComposableArrows.mk₁ φ ∧ IsUniversalCell (baseMap P) e)
  {Y : SegalGamma ⥤ NUpleSimplicialSpace.{max v w w'} (n + 1 + 1)} {ι : Y ⟶ rowsAmbient (rows B) n}
  (hι : IsAlgRowsEmbedding (rowsProj P) ι) {j : X ⟶ Y.obj (1 : ℕ)} (hj : ∀ K, Mono (j.app K))

include hP hι hj

/-- A morphism between two morphisms is determined by its diagram. -/
theorem eq_of_topDiagram_eq {z z' : (Hom F G).Object}
    (h : topDiagram (j ≫ ι.app (1 : ℕ)) c φ z = topDiagram (j ≫ ι.app (1 : ℕ)) c φ z') : z = z' :=
  ((c.hom x y).hom F G).isCellInclusion_incl.eq_of_pointDiagram_eq hP hι hj (φ.map.app topIndex)
    (fun h => absurd (congrArg SimplexCategory.len ((φ.chainLength_eq _).symm.trans h)) one_ne_zero)
      (shapeIso (φ.algebra.app topIndex) (φ.map.app topIndex))
        (reindex_injective (φ.chain.app topIndex) h)

/-- A family of morphisms between two morphisms is in bijection with the components if its
modifications are all those that are identities over the sides, each of them once. -/
theorem bijective_π₀_mk {A A' : Diagrams (NDelta.over.{max v w w'} I) B} {σ τ : A ⟶ A'}
    (hσ : curry (morphismDiagram (j ≫ ι.app (1 : ℕ)) c φ F) = arrowDiagram σ)
    (hτ : curry (morphismDiagram (j ≫ ι.app (1 : ℕ)) c φ G) = arrowDiagram τ) {α : Type*}
    {S : α → (Hom F G).Object} {u : α → (σ ⟶ τ)}
    (hS : ∀ a, curry (topDiagram (j ≫ ι.app (1 : ℕ)) c φ (S a)) =
      arrowDiagram (Chains.ofChain (ComposableArrows.mk₁ (u a))))
    (hu : ∀ β : σ ⟶ τ, (∀ i, I i ≠ ⦋0⦌ → ∀ ⦃I' : Fin n → SimplexCategory⦄ (f : I' ⟶ I),
      IsSide i f → ∃ h, (restrictFunctor (shapeMap f) A A').map β = eqToHom h) → ∃! a, u a = β) :
    Function.Bijective fun a => SSet.π₀.mk (S a) := by
  have key (z : (Hom F G).Object) : ∃! a, curry (topDiagram (j ≫ ι.app (1 : ℕ)) c φ z) =
      arrowDiagram (Chains.ofChain (ComposableArrows.mk₁ (u a))) := by
    obtain ⟨β, hβ, h⟩ := exists_curry_topDiagram_eq (j ≫ ι.app (1 : ℕ)) c φ z hσ hτ
    obtain ⟨a, rfl, ha⟩ := hu β h
    refine ⟨a, hβ, fun a' h' => ha a' ?_⟩
    have e := Supplements.eq_of_arrowDiagram_ofChain (h'.symm.trans hβ)
    exact eq_of_heq (congr_arg_heq (fun F : ComposableArrows _ 1 => F.map' 0 1) e)
  have hj' (K) : Mono ((j ≫ ι.app (1 : ℕ)).app K) :=
    @mono_comp _ _ _ _ _ _ (hj K) _ (hι (1 : ℕ) K.unop).1
  refine ⟨fun a a' h => ?_, fun z => ?_⟩
  · have h' : S a = S a' := Supplements.π₀_mk_injective (c.exists_eq_const φ hj' F G) h
    exact (key (S a')).unique (h' ▸ hS a) (hS a')
  · obtain ⟨z, rfl⟩ := z.mk_surjective
    obtain ⟨a, ha, -⟩ := key z
    refine ⟨a, congrArg SSet.π₀.mk (eq_of_topDiagram_eq c φ hP hι hj
      (Chains.ext_of_curry (fun p => ?_) ((hS a).trans ha.symm)))⟩
    exact (eval_topDiagram _ c φ _ p).trans (eval_topDiagram _ c φ _ p).symm

end PrTensor.AlgebraPoints
