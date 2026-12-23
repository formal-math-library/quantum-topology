import Canon.Other.Proofs.HigherCategory.Quasicategory.Section
import Canon.Other.Proofs.Lemmas.HigherCategory.NerveSection.Equivalence
import Canon.Other.Proofs.Lemmas.HigherCategory.EquivalenceEdge
import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.ConstantCylinder
import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.FunctorHomotopy

/-!
# Pushing equivalent sections forward

Two equivalent sections over the nerve of `G : D ⥤ I`, pulled back along a functor `C : K ⥤ D`
and pushed forward along a family of arrows `C ⋙ G ⟶ const c`, give maps which are invertibly
homotopic; where `C` is constant the homotopy is one edge.
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Opposite Simplicial

universe u

namespace SSet

/-- The interval of a lifted simplicial set, as the lift of its interval. -/
def uliftInterval (X : SSet.{0}) :
    SSet.uliftFunctor.{u, 0}.obj X ⊗ Δ[1] ⟶ SSet.uliftFunctor.{u, 0}.obj (X ⊗ Δ[1]) where
  app m := ↾fun x ↦ ULift.up
    ((x.1.down, stdSimplex.objEquiv.symm (stdSimplex.objEquiv x.2)) : (X ⊗ Δ[1]).obj m)

end SSet

namespace Canon.NerveSection

variable {I D K : Type} [SmallCategory I] [SmallCategory D] [SmallCategory K] {G : D ⥤ I}
  {F : I ⥤ SSet.{u}}

/-- A section over the interval on the nerve of `G`, pulled back along `C` and pushed forward. -/
def intervalPush (H : NerveSection (fst (nerve D) Δ[1] ≫ nerveMap G) F) (C : K ⥤ D) {c : I}
    (β : C ⋙ G ⟶ (Functor.const K).obj c) :
    SSet.uliftFunctor.{u, 0}.obj (nerve K) ⊗ Δ[1] ⟶ F.obj c :=
  SSet.uliftInterval (nerve K) ≫
    (H.pullback (nerveMap C ▷ Δ[1])).pushforward (fun {_} x ↦ β.app x.1.right)
      fun {_ m'} g x ↦ by
        have h := β.naturality
          (x.1.map (homOfLE (Fin.le_last (g.unop.toOrderHom (Fin.last m'.unop.len)))))
        erw [Category.comp_id] at h
        exact h.symm.trans (congrArg (· ≫ _) (Category.id_comp _).symm)

variable (H : NerveSection (fst (nerve D) Δ[1] ≫ nerveMap G) F)
  {s t : NerveSection (nerveMap G) F}

theorem intervalPush_map {K' : Type} [SmallCategory K'] (C : K ⥤ D) {c : I}
    (β : C ⋙ G ⟶ (Functor.const K).obj c) (P : K' ⥤ K) :
    SSet.uliftFunctor.{u, 0}.map (nerveMap P) ▷ Δ[1] ≫ H.intervalPush C β =
      H.intervalPush (P ⋙ C) (Functor.whiskerLeft P β) :=
  rfl

theorem intervalPush_congr {C C' : K ⥤ D} {c : I} (β : C ⋙ G ⟶ (Functor.const K).obj c)
    (β' : C' ⋙ G ⟶ (Functor.const K).obj c) (hC : C = C')
    (hβ : ∀ x, HEq (β.app x) (β'.app x)) : H.intervalPush C β = H.intervalPush C' β' := by
  subst hC
  rw [show β = β' from NatTrans.ext (funext fun x ↦ eq_of_heq (hβ x))]

/-- The two ends of the pushed interval are the pushed sections. -/
theorem exists_homotopy_intervalPush
    (h₀ : ∀ {m : SimplexCategoryᵒᵖ} (x : (nerve D).obj m),
      H.app (m := m) (x, SSet.stdSimplex.const 1 0 m) = s.app x)
    (h₁ : ∀ {m : SimplexCategoryᵒᵖ} (x : (nerve D).obj m),
      H.app (m := m) (x, SSet.stdSimplex.const 1 1 m) = t.app x)
    (C : K ⥤ D) {c : I} (β : C ⋙ G ⟶ (Functor.const K).obj c) :
    ∃ L : SSet.Homotopy ((s.pullback (nerveMap C)).pushforwardNerve (G := C ⋙ G) β)
        ((t.pullback (nerveMap C)).pushforwardNerve (G := C ⋙ G) β),
      L.h = H.intervalPush C β := by
  refine ⟨SSet.Homotopy.ofCylinder (H.intervalPush C β) ?_ ?_, rfl⟩
  · refine SSet.hom_ext fun m ↦ ConcreteCategory.hom_ext _ _ fun x ↦ ?_
    exact congrArg ((F.map (β.app x.down.right)).app m) (h₀ ((nerveMap C).app m x.down))
  · refine SSet.hom_ext fun m ↦ ConcreteCategory.hom_ext _ _ fun x ↦ ?_
    exact congrArg ((F.map (β.app x.down.right)).app m) (h₁ ((nerveMap C).app m x.down))

/-- If the edges along the interval are equivalences, so are those of the pushed interval. -/
theorem isEquivalenceEdge_intervalPush
    (he : ∀ x : (nerve D) _⦋0⦌, SSet.IsEquivalenceEdge_o (SSet.Edge.mk' (H.app (m := op ⦋1⦌)
      ((nerve D).map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op x,
        SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)))))
    (C : K ⥤ D) {c : I} (β : C ⋙ G ⟶ (Functor.const K).obj c)
    {a b : SSet.uliftFunctor.{u, 0}.obj (nerve K) ⟶ F.obj c}
    (L : SSet.Homotopy a b) (hL : L.h = H.intervalPush C β) : L.IsInvertible := by
  intro x
  let y : (nerve D ⊗ Δ[1]) _⦋1⦌ :=
    ((nerveMap C).app _ ((nerve K).map (SimplexCategory.σ 0).op x.down),
      SSet.stdSimplex.objEquiv.symm (SSet.stdSimplex.objEquiv
        (SSet.stdSimplex.objMk₁ 1 : (Δ[1] : SSet.{u}) _⦋1⦌)))
  have hy : y = ((nerve D).map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op ((nerveMap C).app _ x.down),
      SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)) := by
    refine Prod.ext ((NatTrans.naturality_apply (nerveMap C) _ _).trans (congrArg
      (fun q ↦ (nerve D).map (Quiver.Hom.op q) ((nerveMap C).app _ x.down))
      (SimplexCategory.isTerminalZero.hom_ext _ _))) ?_
    exact congrArg SSet.stdSimplex.objEquiv.symm
      (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun i ↦ by fin_cases i <;> rfl)))
  have key : ∀ y', y = y' → SSet.IsEquivalenceEdge_o (SSet.Edge.mk' (H.app (m := op ⦋1⦌) y')) →
      SSet.IsEquivalenceEdge_o (SSet.Edge.mk' (H.app (m := op ⦋1⦌) y)) := by
    rintro _ rfl h
    exact h
  refine SSet.isEquivalenceEdge_of_edge_eq ?_
    (SSet.isEquivalenceEdge_mk'_app (key _ hy (he ((nerveMap C).app _ x.down)))
      (F.map (β.app ((nerve K).map (SimplexCategory.σ 0).op x.down).right)))
  show _ = L.h.app (op ⦋1⦌) ((SSet.Edge.id x).edge, SSet.stdSimplex.objMk₁ 1)
  rw [hL]
  rfl

/-- Where the pullback and the arrows are constant, the pushed interval is one edge. -/
theorem intervalPush_const (d : D) {c : I} (a : G.obj d ⟶ c)
    (C : K ⥤ D) (β : C ⋙ G ⟶ (Functor.const K).obj c) (hC : C = (Functor.const K).obj d)
    (hβ : ∀ x, HEq (β.app x) a) :
    H.intervalPush C β = snd _ _ ≫ SSet.yonedaEquiv.symm
      ((H.intervalPush ((Functor.const (Discrete PUnit.{1})).obj d)
        { app := fun _ ↦ a, naturality := fun _ _ _ ↦ by simp }).app (op ⦋1⦌)
          ((SSet.Edge.id (X := SSet.uliftFunctor.{u, 0}.obj (nerve (Discrete PUnit.{1})))
            ⟨ComposableArrows.mk₀ ⟨⟨⟩⟩⟩).edge, SSet.stdSimplex.objMk₁ 1)) := by
  let Φ : K ⥤ Discrete PUnit.{1} := (Functor.const K).obj ⟨⟨⟩⟩
  let C₀ : Discrete PUnit.{1} ⥤ D := (Functor.const _).obj d
  let β₀ : C₀ ⋙ G ⟶ (Functor.const (Discrete PUnit.{1})).obj c :=
    { app := fun _ ↦ a, naturality := fun _ _ _ ↦ by simp [C₀] }
  refine ((H.intervalPush_congr β (C' := Φ ⋙ C₀) (Functor.whiskerLeft Φ β₀) (hC.trans rfl)
    hβ).trans (H.intervalPush_map C₀ β₀ Φ).symm).trans ?_
  rw [nerveMap_toPoint_eq_const]
  exact SSet.whiskerRight_const_comp _ _

end Canon.NerveSection
