import Canon.Other.Proofs.HigherCategory.SimplicialSpace.HomotopyPullback
import Canon.Other.Proofs.Lemmas.HigherCategory.WeakEquivalence.Basic
import Mathlib.AlgebraicTopology.SimplicialSet.Homotopy

/-!
# Constant paths

The inclusion of constant paths into the homotopy fibre product of a map with an identity is a
homotopy equivalence, so squares in which two parallel sides are isomorphisms are homotopy
pullbacks.
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite

universe u

namespace Canon

/-- The smaller of two points of the interval. -/
def intervalMin : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ Δ[1] where
  app a := ↾fun x ↦ SSet.stdSimplex.objEquiv.symm (SimplexCategory.Hom.mk
    ⟨fun i ↦ SSet.stdSimplex.asOrderHom x.1 i ⊓ SSet.stdSimplex.asOrderHom x.2 i,
      fun _ _ h ↦ inf_le_inf ((SSet.stdSimplex.asOrderHom x.1).monotone h)
        ((SSet.stdSimplex.asOrderHom x.2).monotone h)⟩)

variable {X Z : SSet.{u}} [SSet.KanComplex Z] (f : X ⟶ Z)

/-- A point of the mapping path space, moved along its path. -/
def pathShrink :
    homotopyFiberProduct f (𝟙 Z) ⊗ Δ[1] ⟶ homotopyFiberProduct f (𝟙 Z) where
  app l := ↾fun x ↦
    { fst := x.1.fst
      snd := SSet.yonedaEquiv (n := l.unop)
        (lift (𝟙 _) (SSet.yonedaEquiv.symm x.2) ≫ x.1.path)
      path := lift (fst _ _) (lift (fst _ _ ≫ SSet.yonedaEquiv.symm x.2) (snd _ _) ≫
        intervalMin) ≫ x.1.path
      path_zero := by
        refine Eq.trans ?_ x.1.path_zero
        rw [← Category.assoc]
        congr 1
        refine hom_ext _ _ (by simp) ?_
        apply SSet.hom_ext
        intro a
        ext z
        refine SSet.stdSimplex.objEquiv.injective (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _
          (funext fun i ↦ ?_)))
        exact inf_bot_eq _
      path_one := by
        refine Eq.trans ?_ (SSet.yonedaEquiv.symm_apply_apply
          (lift (𝟙 _) (SSet.yonedaEquiv.symm x.2) ≫ x.1.path)).symm
        rw [← Category.assoc]
        congr 1
        refine hom_ext _ _ (by simp) ?_
        apply SSet.hom_ext
        intro a
        ext z
        refine SSet.stdSimplex.objEquiv.injective (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _
          (funext fun i ↦ ?_)))
        exact inf_top_eq _ }
  naturality l l' a := by
    ext x
    have hy : SSet.yonedaEquiv.symm ((Δ[1] : SSet.{u}).map a x.2) =
        SSet.stdSimplex.map a.unop ≫ SSet.yonedaEquiv.symm x.2 :=
      (SSet.yonedaEquiv_symm_naturality_left a.unop x.2).symm
    refine HomotopyFiberProductSimplex.ext ?_ ?_ ?_
    · rfl
    · change SSet.yonedaEquiv (lift (𝟙 _) (SSet.yonedaEquiv.symm ((Δ[1] : SSet.{u}).map a x.2)) ≫
        SSet.stdSimplex.map a.unop ▷ Δ[1] ≫ x.1.path) =
        Z.map a (SSet.yonedaEquiv (lift (𝟙 _) (SSet.yonedaEquiv.symm x.2) ≫ x.1.path))
      rw [hy]
      apply SSet.yonedaEquiv.symm.injective
      rw [Equiv.symm_apply_apply]
      refine Eq.trans ?_ (SSet.yonedaEquiv_symm_naturality_left a.unop (X := Z) _)
      rw [Equiv.symm_apply_apply, ← Category.assoc, ← Category.assoc]
      congr 1
    · change lift (fst _ _) (lift (fst _ _ ≫ SSet.yonedaEquiv.symm ((Δ[1] : SSet.{u}).map a x.2))
        (snd _ _) ≫ intervalMin) ≫ SSet.stdSimplex.map a.unop ▷ Δ[1] ≫ x.1.path =
        SSet.stdSimplex.map a.unop ▷ Δ[1] ≫ lift (fst _ _)
          (lift (fst _ _ ≫ SSet.yonedaEquiv.symm x.2) (snd _ _) ≫ intervalMin) ≫ x.1.path
      rw [hy]
      refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ x.1.path) ?_).trans
        (Category.assoc _ _ _))
      refine hom_ext _ _ ?_ ?_ <;> simp [comp_lift_assoc]

/-- The first endpoint of a path. -/
def pathSource : homotopyFiberProduct f (𝟙 Z) ⟶ X where
  app l := ↾fun s ↦ s.fst

/-- The constant paths form a homotopy pullback square of a map with an identity. -/
theorem isHomotopyPullback_graph (w : 𝟙 X ≫ f = f ≫ 𝟙 Z) :
    IsHomotopyPullback (𝟙 X) f w := by
  refine IsWeakEquivalence.of_homotopy_inverse _ (pathSource f)
    { h := fst _ _, h₀ := ?_, h₁ := ?_, rel := ?_ } ?_
  · exact SSet.hom_ext fun _ ↦ rfl
  · exact SSet.hom_ext fun _ ↦ rfl
  · apply SSet.hom_ext
    intro a
    ext ⟨⟨_, h⟩, _⟩
    exact h.elim
  refine { h := pathShrink f, h₀ := ?_, h₁ := ?_, rel := ?_ }
  rotate_left 2
  · apply SSet.hom_ext
    intro a
    ext ⟨⟨_, h⟩, _⟩
    exact h.elim
  · apply SSet.hom_ext
    intro l
    ext s
    refine HomotopyFiberProductSimplex.ext rfl ?_ ?_
    · apply SSet.yonedaEquiv.symm.injective
      refine (SSet.yonedaEquiv.symm_apply_apply _).trans (Eq.trans ?_ s.path_zero)
      congr 1
    · refine Eq.trans ?_ ((Category.assoc _ _ _).trans (congrArg (fst _ Δ[1] ≫ ·) s.path_zero))
      refine congrArg (· ≫ s.path) ?_
      refine hom_ext _ _ (by simp) ?_
      apply SSet.hom_ext
      intro a
      ext z
      refine SSet.stdSimplex.objEquiv.injective (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _
        (funext fun i ↦ ?_)))
      exact bot_inf_eq _
  · apply SSet.hom_ext
    intro l
    ext s
    refine HomotopyFiberProductSimplex.ext rfl ?_ ?_
    · apply SSet.yonedaEquiv.symm.injective
      refine (SSet.yonedaEquiv.symm_apply_apply _).trans (Eq.trans ?_ s.path_one)
      congr 1
    · refine Eq.trans ?_ (Category.id_comp s.path)
      refine congrArg (· ≫ s.path) ?_
      refine hom_ext _ _ (lift_fst _ _) ?_
      apply SSet.hom_ext
      intro a
      ext z
      refine SSet.stdSimplex.objEquiv.injective (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _
        (funext fun i ↦ ?_)))
      exact top_inf_eq _

/-- The constant paths form a homotopy pullback square over an identity. -/
theorem isHomotopyPullback_id (Z : SSet.{u}) [SSet.KanComplex Z] (w : 𝟙 Z ≫ 𝟙 Z = 𝟙 Z ≫ 𝟙 Z) :
    IsHomotopyPullback (𝟙 Z) (𝟙 Z) w :=
  isHomotopyPullback_graph (𝟙 Z) w

/-- A square in which one pair of parallel sides consists of isomorphisms is a homotopy
pullback. -/
theorem isHomotopyPullback_of_isIso {X Y W Z : SSet.{u}} [SSet.KanComplex Z] {f : X ⟶ Z}
    {g : Y ⟶ Z} (p : W ⟶ X) (q : W ⟶ Y) (w : p ≫ f = q ≫ g) [IsIso p] [IsIso g] :
    IsHomotopyPullback p q w := by
  let e : homotopyFiberProduct f g ⟶ homotopyFiberProduct f (𝟙 Z) :=
    { app := fun l ↦ ↾fun s ↦
        { fst := s.fst
          snd := g.app l s.snd
          path := s.path
          path_zero := s.path_zero
          path_one := s.path_one }
      naturality := fun l l' a ↦ by
        ext s
        refine HomotopyFiberProductSimplex.ext rfl ?_ rfl
        exact NatTrans.naturality_apply g a _ }
  have : ∀ l, IsIso (e.app l) := fun l ↦ by
    refine (isIso_iff_bijective _).2 ⟨fun s t h ↦ ?_, fun t ↦ ?_⟩
    · have hg := ((isIso_iff_bijective (g.app l)).1 inferInstance).1
      exact HomotopyFiberProductSimplex.ext (congrArg HomotopyFiberProductSimplex.fst h :)
        (hg (congrArg HomotopyFiberProductSimplex.snd h :))
        (congrArg HomotopyFiberProductSimplex.path h :)
    · obtain ⟨y, hy⟩ := ((isIso_iff_bijective (g.app l)).1 inferInstance).2 t.snd
      exact ⟨{ fst := t.fst, snd := y, path := t.path, path_zero := t.path_zero
               path_one := t.path_one.trans (congrArg SSet.yonedaEquiv.symm hy.symm) },
        HomotopyFiberProductSimplex.ext rfl hy rfl⟩
  have := NatIso.isIso_of_isIso_app e
  have h : homotopyFiberProduct.lift p q w ≫ e =
      p ≫ homotopyFiberProduct.lift (𝟙 X) f (rfl : 𝟙 X ≫ f = f ≫ 𝟙 Z) := by
    ext l x
    refine HomotopyFiberProductSimplex.ext rfl ?_ rfl
    exact ConcreteCategory.congr_hom (NatTrans.congr_app w.symm l) x
  refine (IsWeakEquivalence.comp_iff_left (.of_isIso e)).1 ?_
  rw [h]
  exact (IsWeakEquivalence.of_isIso p).comp (isHomotopyPullback_graph f rfl)

end Canon
