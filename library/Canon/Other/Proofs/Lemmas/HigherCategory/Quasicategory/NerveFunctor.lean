import Canon.Other.Proofs.Lemmas.HigherCategory.EquivalenceEdge
import Mathlib.AlgebraicTopology.SimplicialSet.NerveAdjunction
import Mathlib.CategoryTheory.Limits.Shapes.Terminal

/-!
# Nerves of categories, functors and natural isomorphisms

In a nerve the equivalences are the isomorphisms and an initial object is an initial vertex; an
equivalence of categories gives a categorical equivalence of nerves.
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite Limits

universe u

namespace SSet.NerveFunctor

variable {C D : Type u} [Category.{u} C] [Category.{u} D]

/-- Being an equivalence depends only on the underlying simplex. -/
theorem isEquivalenceEdge_iff_of_edge_eq {X : SSet.{u}} {x y x' y' : X _⦋0⦌} {e : Edge x y}
    {e' : Edge x' y'} (h : e.edge = e'.edge) : IsEquivalenceEdge_o e ↔ IsEquivalenceEdge_o e' :=
  ⟨isEquivalenceEdge_of_edge_eq h, isEquivalenceEdge_of_edge_eq h.symm⟩

/-- In a nerve the equivalences are the isomorphisms. -/
theorem isEquivalenceEdge_nerve_iff {x y : ComposableArrows C 0} (e : (nerve C).Edge x y) :
    IsEquivalenceEdge_o e ↔ IsIso (nerve.homEquiv e) := by
  constructor
  · rintro ⟨I⟩
    exact ⟨nerve.homEquiv I.inv, by rw [nerve.homEquiv_comp I.homInvId, nerve.homEquiv_id],
      by rw [nerve.homEquiv_comp I.invHomId, nerve.homEquiv_id]⟩
  · intro h
    obtain ⟨x, rfl⟩ := nerveEquiv.symm.surjective x
    obtain ⟨y, rfl⟩ := nerveEquiv.symm.surjective y
    obtain ⟨f, rfl⟩ := nerve.edgeMk_surjective e
    rw [nerve.homEquiv_edgeMk] at h
    have : IsIso f := h
    exact ⟨{ inv := nerve.edgeMk (inv f)
             homInvId := ((nerve.nonempty_compStruct_iff f (inv f) (𝟙 x)).2 (by simp)).some.ofEq
               rfl rfl (by simp)
             invHomId := ((nerve.nonempty_compStruct_iff (inv f) f (𝟙 y)).2 (by simp)).some.ofEq
               rfl rfl (by simp) }⟩

/-- The arrow of a simplex of a nerve lying over an edge. -/
theorem isEquivalenceEdge_mk'_iff (s : ComposableArrows C 1) :
    IsEquivalenceEdge_o (X := nerve C) (Edge.mk' s) ↔ IsIso s.hom := by
  obtain ⟨x, y, f, rfl⟩ := ComposableArrows.mk₁_surjective s
  exact (isEquivalenceEdge_iff_of_edge_eq (X := nerve C) (e := Edge.mk' _) (e' := nerve.edgeMk f)
    ((Edge.mk'_edge _).trans (nerve.edgeMk_edge f).symm)).trans
      ((isEquivalenceEdge_nerve_iff _).trans (by rw [nerve.homEquiv_edgeMk]; rfl))

/-- The map of nerves given by a natural transformation. -/
def cylinderMap {F G : C ⥤ D} (τ : F ⟶ G) : nerve C ⊗ Δ[1] ⟶ nerve D where
  app m := ↾fun p ↦
    (show ComposableArrows C m.unop.len from p.1).prod'
      (stdSimplex.asOrderHom p.2).monotone.functor ⋙
      Functor.uncurry.obj (ComposableArrows.mk₁ τ).flip
  naturality _ _ _ := rfl

/-- A natural transformation gives a homotopy of maps of nerves. -/
noncomputable def nerveHomotopy {F G : C ⥤ D} (τ : F ⟶ G) :
    Homotopy (nerveMap F) (nerveMap G) where
  h := cylinderMap τ
  rel := by ext _ ⟨⟨_, h⟩, _⟩; exact h.elim
  h₀ := by
    ext ⟨⟨m⟩⟩ s
    refine ComposableArrows.ext (fun i ↦ rfl) fun i hi ↦ ?_
    change F.map ((show ComposableArrows C m from s).map' i (i + 1)) ≫ (𝟙 F : F ⟶ F).app _ = _
    rw [NatTrans.id_app, Category.comp_id]
    exact ((Category.id_comp _).trans (Category.comp_id _)).symm
  h₁ := by
    ext ⟨⟨m⟩⟩ s
    refine ComposableArrows.ext (fun i ↦ rfl) fun i hi ↦ ?_
    change G.map ((show ComposableArrows C m from s).map' i (i + 1)) ≫ (𝟙 G : G ⟶ G).app _ = _
    rw [NatTrans.id_app, Category.comp_id]
    exact ((Category.id_comp _).trans (Category.comp_id _)).symm

/-- A natural isomorphism gives an invertible homotopy. -/
theorem isInvertible_nerveHomotopy {F G : C ⥤ D} (τ : F ≅ G) :
    (nerveHomotopy τ.hom).IsInvertible := by
  intro x
  refine (isEquivalenceEdge_iff_of_edge_eq (e := Edge.mk' ((nerveHomotopy τ.hom).track x).edge)
    (Edge.mk'_edge _)).1 ((isEquivalenceEdge_mk'_iff _).2 ?_)
  change IsIso ((Functor.uncurry.obj (ComposableArrows.mk₁ τ.hom).flip).map _)
  have : IsIso ((ComposableArrows.mk₁ τ.hom).map (homOfLE (show (0 : Fin 2) ≤ 1 by simp))) :=
    inferInstanceAs (IsIso τ.hom)
  change IsIso (F.map ((Edge.id x).edge.hom) ≫ τ.hom.app _)
  rw [show (Edge.id x).edge.hom = 𝟙 _ from (show ComposableArrows C 0 from x).map_id _]
  erw [F.map_id]
  exact IsIso.comp_isIso' (IsIso.id _) (inferInstanceAs (IsIso (τ.app _).hom))

/-- An equivalence of categories gives a categorical equivalence of nerves. -/
theorem isCategoricalEquivalence_nerveMap (e : C ≌ D) :
    IsCategoricalEquivalence_o (nerveMap e.functor) :=
  ⟨nerveMap e.inverse, ⟨nerveHomotopy e.unitIso.hom, isInvertible_nerveHomotopy e.unitIso⟩,
    nerveHomotopy e.counitIso.hom, isInvertible_nerveHomotopy e.counitIso⟩

/-- Simplices of a nerve with an initial first object are known by their last face. -/
theorem nerve_ext_of_isInitial {n : ℕ} {s t : ComposableArrows C (n + 1)}
    (hs : IsInitial (s.obj' 0)) (h₀ : s.obj' 0 = t.obj' 0) (h : s.δ₀ = t.δ₀) : s = t :=
  ComposableArrows.ext_succ h₀ h (hs.hom_ext _ _)

/-- An initial object is an initial vertex of the nerve. -/
theorem isInitialVertex_of_isInitial {c : C} (hc : IsInitial c) :
    IsInitialVertex_o (X := nerve C) (nerveEquiv.symm c) := by
  intro m φ hφ
  let T : ComposableArrows C m := yonedaEquiv (boundary.ι 0 ≫ φ)
  let S : ComposableArrows C (m + 1) := T.precomp (hc.to T.left)
  refine ⟨(yonedaEquiv (X := nerve C) (n := ⦋m + 1⦌)).symm S, boundary.hom_ext fun i ↦ ?_⟩
  rw [boundary.ι_ι_assoc]
  refine (stdSimplex.δ_comp_yonedaEquiv_symm (X := nerve C) S i).trans
    ((Equiv.symm_apply_eq _).2 ?_)
  induction i using Fin.cases with
  | zero => exact ComposableArrows.precomp_δ₀ _ _
  | succ j =>
    have hv : (show ComposableArrows C m from yonedaEquiv (boundary.ι j.succ ≫ φ)).obj' 0 = c := by
      refine Eq.trans ?_ (congrArg nerveEquiv hφ)
      refine congrArg nerveEquiv ((NatTrans.naturality_apply φ
        (SimplexCategory.const ⦋0⦌ ⦋m⦌ 0).op _).symm.trans ?_)
      refine congrArg (φ.app _) (Subtype.ext (stdSimplex.obj₀Equiv.injective ?_))
      exact Fin.succ_succAbove_zero j
    obtain _ | m := m
    · exact ComposableArrows.ext₀ (Eq.trans rfl hv.symm)
    · have hs : (show ComposableArrows C (m + 1) from (nerve C).δ j.succ S).obj' 0 = c :=
        congrArg S.obj (Fin.succ_succAbove_zero j)
      refine nerve_ext_of_isInitial (hc.ofIso (eqToIso hs.symm)) (hs.trans hv.symm) ?_
      change (nerve C).δ 0 ((nerve C).δ j.succ S) =
        (nerve C).δ 0 (yonedaEquiv (boundary.ι j.succ ≫ φ))
      refine (δ_comp_δ_apply (S := nerve C) (Fin.zero_le j) S).trans ?_
      refine (congrArg ((nerve C).δ j)
        (show (nerve C).δ (Fin.castSucc 0) S = yonedaEquiv (boundary.ι 0 ≫ φ) from
          ComposableArrows.precomp_δ₀ _ _)).trans ?_
      rw [← stdSimplex.yonedaEquiv_δ_comp, ← stdSimplex.yonedaEquiv_δ_comp]
      refine congrArg _ ?_
      rw [← Category.assoc, ← Category.assoc]
      congr 1
      rw [← cancel_mono ∂Δ[m + 1 + 1].ι, Category.assoc, Category.assoc, boundary.ι_ι,
        boundary.ι_ι]
      exact (stdSimplex.δ_comp_δ (Fin.zero_le j)).symm

end SSet.NerveFunctor
