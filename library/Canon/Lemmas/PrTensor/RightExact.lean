/-
Lemmas on the linear Hom functor out of a compact object: it preserves all small colimits as
soon as it preserves the finite ones, and it does so when the object is projective.
-/
import Canon.Lemmas.PrTensor.CompactProjective
import Mathlib.Algebra.Homology.ShortComplex.ExactFunctor
import Mathlib.CategoryTheory.Abelian.Projective.Basic
import Mathlib.CategoryTheory.Limits.Constructions.Filtered
import Mathlib.CategoryTheory.Limits.Constructions.LimitsOfProductsAndEqualizers
import Mathlib.CategoryTheory.Limits.Preserves.Finite

/-!
# Right exact Hom functors out of compact objects

## Coproducts as filtered colimits of finite coproducts

A coproduct is the colimit of its finite subcoproducts, taken over the finite subsets of the
index type. So a functor that preserves finite coproducts and these filtered colimits preserves
the coproduct.

## The linear Hom functor

For a finitely presentable object `c` of a cocomplete `k`-linear category, the functor
`Hom(c, -)` with values in `k`-modules preserves filtered colimits. If it also preserves finite
colimits, it preserves coproducts and coequalizers, hence all small colimits. In an abelian
linear category the functor `Hom(c, -)` out of a projective object preserves finite colimits.
-/

universe w v₁ v₂ u₁ u₂ u

namespace PrTensorLemmas

open CategoryTheory CategoryTheory.Limits Opposite CoproductsFromFiniteFiltered

/-! ### Coproducts as filtered colimits of finite coproducts -/

section Coproducts

variable {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]

/-- A functor that preserves finite coproducts and the filtered colimits indexed by the finite
subsets of `α` preserves the coproducts indexed by `α`: such a coproduct is the colimit of
its finite subcoproducts. -/
theorem preservesColimitsOfShape_discrete_of_finite_of_filtered (G : C ⥤ D) (α : Type w)
    [HasFiniteCoproducts C] [HasColimitsOfShape (Finset (Discrete α)) C]
    [PreservesFiniteCoproducts G] [PreservesColimitsOfShape (Finset (Discrete α)) G] :
    PreservesColimitsOfShape (Discrete α) G where
  preservesColimit {K} := by
    refine preservesColimit_of_preserves_colimit_cocone (liftToFinsetColimitCocone K).isColimit ?_
    have hP := isColimitOfPreserves G (colimit.isColimit (liftToFinsetObj K))
    have hS : ∀ S : Finset (Discrete α), IsColimit (G.mapCocone
        (colimit.cocone (Discrete.functor fun x : S => K.obj x))) :=
      fun S => isColimitOfPreserves G (colimit.isColimit _)
    -- the inclusion of a summand into a finite subcoproduct
    let e : ∀ (S : Finset (Discrete α)) (x : S), K.obj x.1 ⟶ (liftToFinsetObj K).obj S :=
      fun S x => Sigma.ι (fun x : S => K.obj x) x
    -- the morphism out of the image of a finite subcoproduct given by a cocone
    let d : ∀ (s : Cocone (K ⋙ G)) (S : Finset (Discrete α)),
        G.obj ((liftToFinsetObj K).obj S) ⟶ s.pt := fun s S =>
      (hS S).desc { pt := s.pt, ι := Discrete.natTrans fun x => s.ι.app x.as.1 }
    have hd : ∀ (s : Cocone (K ⋙ G)) (S : Finset (Discrete α)) (x : S),
        G.map (e S x) ≫ d s S = s.ι.app x.1 :=
      fun s S x => (hS S).fac { pt := s.pt, ι := Discrete.natTrans fun x => s.ι.app x.as.1 } ⟨x⟩
    have hext : ∀ (S : Finset (Discrete α)) {W : D}
        (f g : G.obj ((liftToFinsetObj K).obj S) ⟶ W),
        (∀ x : S, G.map (e S x) ≫ f = G.map (e S x) ≫ g) → f = g :=
      fun S W f g h => (hS S).hom_ext fun ⟨x⟩ => h x
    have he : ∀ (S T : Finset (Discrete α)) (h : S ⟶ T) (x : S),
        e S x ≫ (liftToFinsetObj K).map h = e T ⟨x.1, h.down.down x.2⟩ := by
      intro S T h x
      simp [e, liftToFinsetObj]
    -- the cocone on the diagram of images of the finite subcoproducts given by a cocone
    let t : Cocone (K ⋙ G) → Cocone (liftToFinsetObj K ⋙ G) := fun s =>
      { pt := s.pt
        ι :=
          { app := fun S => d s S
            naturality := fun S T h => by
              show G.map ((liftToFinsetObj K).map h) ≫ d s T = d s S ≫ 𝟙 s.pt
              refine hext S _ _ fun x => ?_
              rw [Category.comp_id, hd, ← Category.assoc, ← G.map_comp, he, hd] } }
    have hc : ∀ (S : Finset (Discrete α)) (x : S),
        e S x ≫ colimit.ι (liftToFinsetObj K) S =
          e {x.1} ⟨x.1, Finset.mem_singleton_self _⟩ ≫ colimit.ι (liftToFinsetObj K) {x.1} := by
      intro S x
      have hle : ({x.1} : Finset (Discrete α)) ≤ S := Finset.singleton_subset_iff.2 x.2
      have h1 := he {x.1} S (homOfLE hle) ⟨x.1, Finset.mem_singleton_self _⟩
      have h2 := colimit.w (liftToFinsetObj K) (homOfLE hle)
      rw [← h2, ← Category.assoc, h1]
    have hPfac : ∀ (s : Cocone (K ⋙ G)) (S : Finset (Discrete α)),
        G.map (colimit.ι (liftToFinsetObj K) S) ≫ hP.desc (t s) = d s S :=
      fun s S => hP.fac (t s) S
    refine
      { desc := fun s => hP.desc (t s)
        fac := fun s j => ?_
        uniq := fun s m hm => ?_ }
    · show G.map (e {j} ⟨j, Finset.mem_singleton_self j⟩ ≫
        colimit.ι (liftToFinsetObj K) {j}) ≫ hP.desc (t s) = s.ι.app j
      rw [G.map_comp, Category.assoc, hPfac, hd]
    · obtain ⟨m', hm'⟩ : ∃ m' : G.obj (colimit (liftToFinsetObj K)) ⟶ s.pt, m' = m := ⟨m, rfl⟩
      have hm'' : ∀ j : Discrete α, G.map (e {j} ⟨j, Finset.mem_singleton_self j⟩ ≫
          colimit.ι (liftToFinsetObj K) {j}) ≫ m' = s.ι.app j := fun j => hm' ▸ hm j
      rw [← hm']
      refine hP.hom_ext fun S => ?_
      show G.map (colimit.ι (liftToFinsetObj K) S) ≫ m' =
        G.map (colimit.ι (liftToFinsetObj K) S) ≫ hP.desc (t s)
      rw [hPfac]
      refine hext S _ _ fun x => ?_
      rw [hd, ← Category.assoc, ← G.map_comp, hc]
      exact hm'' x.1

end Coproducts

/-! ### The linear Hom functor -/

section LinearCoyoneda

variable (k : Type u) [Ring k] {C : Type (u + 1)} [Category.{u} C] [Preadditive C] [Linear k C]

/-- In a cocomplete linear category, the linear Hom functor out of a finitely presentable
object preserves all small colimits as soon as it preserves the finite ones: it preserves
filtered colimits, hence coproducts, and it preserves coequalizers. -/
theorem preservesColimits_linearCoyoneda_of_preservesFiniteColimits
    [HasColimitsOfSize.{u, u} C] (c : C) (hc : IsFinitelyPresentable.{u} c)
    (hfin : PreservesFiniteColimits ((linearCoyoneda k C).obj (op c))) :
    PreservesColimitsOfSize.{u, u} ((linearCoyoneda k C).obj (op c)) := by
  classical
  have hcoprod : ∀ J : Type u,
      PreservesColimitsOfShape (Discrete J) ((linearCoyoneda k C).obj (op c)) := fun J =>
    have := preservesColimitsOfShape_linearCoyoneda_of_isFinitelyPresentable k c hc
      (Finset (Discrete J))
    preservesColimitsOfShape_discrete_of_finite_of_filtered _ J
  exact preservesColimits_of_preservesCoequalizers_and_coproducts _

end LinearCoyoneda

section Abelian

variable (k : Type u) [Ring k] {C : Type (u + 1)} [Category.{u} C] [Abelian C] [Linear k C]

/-- In an abelian linear category the linear Hom functor out of a projective object preserves
finite colimits: it preserves epimorphisms and kernels. -/
theorem preservesFiniteColimits_linearCoyoneda_of_projective (c : C) [Projective c] :
    PreservesFiniteColimits ((linearCoyoneda k C).obj (op c)) := by
  have hepi : ((linearCoyoneda k C).obj (op c)).PreservesEpimorphisms :=
    ⟨fun {X Y} e he => by
      rw [ModuleCat.epi_iff_surjective]
      intro f
      exact ⟨Projective.factorThru f e, Projective.factorThru_comp f e⟩⟩
  have hlim := preservesLimits_linearCoyoneda k c
  have := Functor.preservesHomology_of_preservesEpis_and_kernels
    ((linearCoyoneda k C).obj (op c))
  exact Functor.preservesFiniteColimits_of_preservesHomology _

end Abelian

end PrTensorLemmas
