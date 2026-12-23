import Canon.Other.Proofs.HigherCategory.Morita.Composite
import Canon.Other.Proofs.Lemmas.HigherCategory.CoconeReindex
import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.JoinCylinder

/-!
# Cocones given by a map on the boundary of a join

A map on the boundary of the join of `J` with a simplex gives a boundary of cocones under its
restriction to `J`, hence, if its cone at the first vertex is a colimit cocone, a simplex of
cocones.
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite

universe u

namespace Canon.JoinFill

open JoinCylinder

theorem left_ne_right {A B : Type} [SmallCategory A] [SmallCategory B] (a : A) (b : B) :
    (Join.left a : Join A B) ≠ Join.right b := nofun

variable {J : Type} [SmallCategory J] {n : ℕ} {X : SSet.{u}}

/-- The nerve of `J` on the left in the boundary. -/
def leftIncl : nerve J ⟶ (joinBoundary J (n + 1) : SSet.{0}) where
  app k := ↾fun x ↦ ⟨(show ComposableArrows J k.unop.len from x) ⋙
    Join.inclLeft J (Fin (n + 1 + 1)), 0, fun _ h ↦ left_ne_right _ _ h⟩

/-- A chain in `J`, a chain of values and one of levels, as a chain in the cylinder. -/
def cylChain {k : SimplexCategoryᵒᵖ} (a : (nerve J).obj k)
    (s : (Δ[n + 1] : SSet.{u}).obj k) (e : (Δ[1] : SSet.{u}).obj k) :
    ComposableArrows (Cyl J (n + 1)) k.unop.len :=
  ((show ComposableArrows J k.unop.len from a).prod'
    (SSet.stdSimplex.objEquiv s).toOrderHom.monotone.functor).prod'
      (SSet.stdSimplex.objEquiv e).toOrderHom.monotone.functor ⋙ topIncl

theorem cylChain_mem {k : SimplexCategoryᵒᵖ} (a : (nerve J).obj k)
    (s : (∂Δ[n + 1] : SSet.{u}).obj k) (e : (Δ[1] : SSet.{u}).obj k) :
    (cylChain a s.1 e ⋙ foldFirst : ComposableArrows (Join J (Fin (n + 1 + 1))) k.unop.len) ∈
      (joinBoundary J (n + 1)).obj k := by
  obtain ⟨i, hi⟩ := not_forall.1 s.2
  refine ⟨i, fun l h ↦ hi ⟨l, ?_⟩⟩
  change foldFirst.obj (Sum.inl
    ((((show ComposableArrows J k.unop.len from a).obj l),
      (SSet.stdSimplex.objEquiv s.1).toOrderHom l),
      (SSet.stdSimplex.objEquiv e).toOrderHom l)) = Join.right i at h
  obtain h0 | h0 : (SSet.stdSimplex.objEquiv e).toOrderHom l = 0 ∨
      (SSet.stdSimplex.objEquiv e).toOrderHom l = 1 := Fin.exists_fin_two.1 ⟨_, rfl⟩
  · rw [h0, foldFirst_level₀] at h
    exact (left_ne_right _ _ h).elim
  · rw [h0, foldFirst_level₁] at h
    exact Join.right.inj h

/-- The cylinder on the boundary of a simplex, in the boundary of the join. -/
def cylMap : (SSet.uliftFunctor.{u, 0}.obj (nerve J) ⊗ (∂Δ[n + 1] : SSet.{u})) ⊗ Δ[1] ⟶
    SSet.uliftFunctor.{u, 0}.obj (joinBoundary J (n + 1) : SSet.{0}) where
  app _ := ↾fun p ↦ ⟨⟨_, cylChain_mem p.1.1.down p.1.2 p.2⟩⟩

/-- A chain missing a value as a chain on the right. -/
def rightIncl : (∂Δ[n + 1] : SSet.{u}) ⟶
    SSet.uliftFunctor.{u, 0}.obj (joinBoundary J (n + 1) : SSet.{0}) where
  app k := ↾fun s ↦ ⟨⟨(SSet.stdSimplex.objEquiv s.1).toOrderHom.monotone.functor ⋙
      Join.inclRight J (Fin (n + 1 + 1)), by
    obtain ⟨i, hi⟩ := not_forall.1 s.2
    exact ⟨i, fun l h ↦ hi ⟨l, Join.right.inj h⟩⟩⟩⟩

theorem ι₀_cylMap : SSet.ι₀ ≫ cylMap (J := J) (n := n) =
    fst _ _ ≫ SSet.uliftFunctor.{u, 0}.map leftIncl := by
  refine NatTrans.ext (funext fun k ↦ ConcreteCategory.hom_ext _ _ fun p ↦ ?_)
  refine ULift.down_injective (Subtype.ext (CategoryTheory.Functor.hext (fun l ↦ by rfl) ?_))
  exact fun a b f ↦ HEq.rfl

theorem ι₁_cylMap : SSet.ι₁ ≫ cylMap (J := J) (n := n) = snd _ _ ≫ rightIncl := by
  refine NatTrans.ext (funext fun k ↦ ConcreteCategory.hom_ext _ _ fun p ↦ ?_)
  refine ULift.down_injective (Subtype.ext (CategoryTheory.Functor.hext (fun l ↦ by rfl) ?_))
  exact fun a b f ↦ HEq.rfl

variable (f : SSet.uliftFunctor.{u, 0}.obj (joinBoundary J (n + 1) : SSet.{0}) ⟶ X)

/-- The diagram on the left. -/
noncomputable abbrev diagram : SSet.uliftFunctor.{u, 0}.obj (nerve J) ⟶ X :=
  SSet.uliftFunctor.{u, 0}.map leftIncl ≫ f

/-- The boundary of cocones given by the map. -/
noncomputable def family : (∂Δ[n + 1] : SSet.{u}) ⟶ SSet.coconeSpace_o (diagram f) where
  app k := ↾fun s ↦
    { apex := (rightIncl ≫ f).app k s
      hom := (_ ◁ SSet.yonedaEquiv.symm s) ▷ _ ≫ cylMap ≫ f
      hom_zero := by
        rw [SSet.ι₀_comp_assoc, ← Category.assoc SSet.ι₀, ι₀_cylMap, Category.assoc,
          whiskerLeft_fst_assoc]
      hom_one := by
        rw [SSet.ι₁_comp_assoc, ← Category.assoc SSet.ι₁, ι₁_cylMap, Category.assoc,
          whiskerLeft_snd_assoc]
        exact congrArg (snd _ _ ≫ ·) (SSet.yonedaEquiv_symm_comp s (rightIncl ≫ f)) }
  naturality k k' g := ConcreteCategory.hom_ext _ _ fun s ↦ SSet.CoconeSimplex.ext
    (NatTrans.naturality_apply (rightIncl ≫ f) g s) (by
      show (_ ◁ SSet.yonedaEquiv.symm ((∂Δ[n + 1] : SSet.{u}).map g s)) ▷ _ ≫ cylMap ≫ f =
        (_ ◁ SSet.stdSimplex.map g.unop) ▷ _ ≫ (_ ◁ SSet.yonedaEquiv.symm s) ▷ _ ≫ cylMap ≫ f
      rw [← comp_whiskerRight_assoc, ← MonoidalCategory.whiskerLeft_comp,
        SSet.yonedaEquiv_symm_naturality_left]
      rfl)

/-- The functor giving the cone at the first vertex. -/
def coneFunctor : Fin 2 × J ⥤ Join J (Fin (n + 1 + 1)) :=
  ((CategoryTheory.Prod.snd (Fin 2) J).prod' ((Functor.const _).obj 0)).prod'
    (CategoryTheory.Prod.fst (Fin 2) J) ⋙ topIncl ⋙ foldFirst

/-- The cone at the first vertex, in the boundary. -/
def coneIncl : nerve (Fin 2 × J) ⟶ (joinBoundary J (n + 1) : SSet.{0}) where
  app k := ↾fun x ↦ ⟨(show ComposableArrows (Fin 2 × J) k.unop.len from x) ⋙ coneFunctor,
    Fin.last _, fun l h ↦ by
      change foldFirst.obj (Sum.inl ((_, (0 : Fin (n + 1 + 1))),
        ((show ComposableArrows (Fin 2 × J) k.unop.len from x).obj l).1)) = _ at h
      generalize ((show ComposableArrows (Fin 2 × J) k.unop.len from x).obj l).1 = e at h
      fin_cases e
      · exact left_ne_right _ _ h
      · exact absurd (show (0 : Fin (n + 1 + 1)) = Fin.last _ from Join.right.inj h)
          (by simp [Fin.ext_iff])⟩

/-- The first vertex of the chain on the right. -/
def firstVertex : (SSet.uliftFunctor.{u, 0}.obj (joinBoundary J (n + 1) : SSet.{0})) _⦋0⦌ :=
  rightIncl.app _ (SSet.boundaryVertexZero n)

/-- If the cone at the first vertex is a colimit cocone, the boundary of cocones bounds a simplex
of cocones. -/
theorem exists_simplex (H : SSet.Homotopy
      (SSet.ι₀ ≫ nerveCylinder.{u} J ≫ SSet.uliftFunctor.{u, 0}.map coneIncl ≫ f)
      (SSet.const (f.app _ (firstVertex (J := J) (n := n)))))
    (hH : H.h = nerveCylinder.{u} J ≫ SSet.uliftFunctor.{u, 0}.map coneIncl ≫ f)
    (hcol : SSet.IsColimitCocone_o (SSet.coconeSpace_o.ofHomotopy H)) :
    ∃ σ : Δ[n + 1] ⟶ SSet.coconeSpace_o (diagram f), ∂Δ[n + 1].ι ≫ σ = family f := by
  refine (?_ : SSet.IsColimitCocone_o ((family f).app _ (SSet.boundaryVertexZero n))) n (family f) rfl
  refine (SSet.isColimitCocone_congr ?_ ?_ ?_).1 hcol
  · simp only [← Category.assoc]
    refine congrArg (· ≫ f) ?_
    refine NatTrans.ext (funext fun k ↦ ConcreteCategory.hom_ext _ _ fun p ↦ ?_)
    refine ULift.down_injective (Subtype.ext (CategoryTheory.Functor.hext (fun l ↦ by rfl) ?_))
    exact fun a b f ↦ HEq.rfl
  · rfl
  · show fst _ _ ▷ Δ[1] ≫ H.h = (_ ◁ SSet.yonedaEquiv.symm _) ▷ _ ≫ cylMap ≫ f
    rw [hH]
    simp only [← Category.assoc]
    refine congrArg (· ≫ f) ?_
    refine NatTrans.ext (funext fun k ↦ ConcreteCategory.hom_ext _ _ fun p ↦ ?_)
    refine ULift.down_injective (Subtype.ext (CategoryTheory.Functor.hext (fun l ↦ by rfl) ?_))
    exact fun a b f ↦ HEq.rfl

end Canon.JoinFill
