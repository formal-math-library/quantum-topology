import Canon.Other.Proofs.Lemmas.HigherCategory.EquivalenceEdge
import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.FunctorEdge
import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.HomotopyFunctor
import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.NerveEquivalence
import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.PointwiseCore

/-!
# Homotopies as edges of simplicial sets of maps

A homotopy is an edge of the simplicial set of maps, composition with a map being the induced map
of these simplicial sets. A homotopy between maps induces one between the composition maps.
-/

open CategoryTheory MonoidalCategory MonoidalClosed CartesianMonoidalCategory Simplicial Opposite

universe u

namespace SSet

variable {A B K X Y : SSet.{u}}

/-- Every vertex of the simplicial set of maps is given by a map. -/
theorem homVertex_surjective (x : ((ihom K).obj X) _⦋0⦌) : ∃ a : K ⟶ X, homVertex_o a = x := by
  refine ⟨lift (𝟙 K) (stdSimplex.isTerminalObj₀.from K) ≫ uncurry (yonedaEquiv.symm x), ?_⟩
  have h : fst K Δ[0] ≫ lift (𝟙 K) (stdSimplex.isTerminalObj₀.from K) = 𝟙 _ :=
    CartesianMonoidalCategory.hom_ext _ _ (by simp) (stdSimplex.isTerminalObj₀.hom_ext _ _)
  rw [homVertex_o, ← Category.assoc, h, Category.id_comp, curry_uncurry, Equiv.apply_symm_apply]

theorem homVertex_injective : Function.Injective (homVertex_o (S := K) (T := X)) := fun a b h ↦ by
  have := congrArg (lift (𝟙 K) (stdSimplex.isTerminalObj₀.from K) ≫ ·)
    (curry_injective (yonedaEquiv.injective h))
  simpa only [lift_fst_assoc, Category.id_comp] using this

theorem ihom_map_homVertex (f : X ⟶ Y) (a : K ⟶ X) :
    ((ihom K).map f).app _ (homVertex_o a) = homVertex_o (a ≫ f) := by
  rw [homVertex_o, homVertex_o, ← yonedaEquiv_comp, ← curry_natural_right, Category.assoc]

namespace Homotopy

variable {a b : K ⟶ X}

/-- The edge of the simplicial set of maps given by a homotopy. -/
noncomputable abbrev edgeOfMaps (H : Homotopy a b) : Edge (homVertex_o a) (homVertex_o b) :=
  funEdge H.h H.h₀ H.h₁

/-- A cylinder as a homotopy of its ends. -/
noncomputable def ofCylinder (k : K ⊗ Δ[1] ⟶ X) (h₀ : ι₀ ≫ k = a) (h₁ : ι₁ ≫ k = b) :
    Homotopy a b where
  h := k
  rel := by ext _ ⟨⟨_, h⟩, _⟩; exact h.elim
  h₀ := h₀
  h₁ := h₁

/-- Every edge of the simplicial set of maps is given by a homotopy. -/
theorem edgeOfMaps_surjective (e : Edge (homVertex_o a) (homVertex_o b)) :
    ∃ H : Homotopy a b, H.edgeOfMaps = e := by
  let k := uncurry (yonedaEquiv.symm e.edge)
  have hk : yonedaEquiv (curry k) = e.edge := by
    rw [curry_uncurry, Equiv.apply_symm_apply]
  let e' : Edge (homVertex_o (ι₀ ≫ k)) (homVertex_o (ι₁ ≫ k)) := funEdge k rfl rfl
  have he : e'.edge = e.edge := hk
  have h₀ : ι₀ ≫ k = a :=
    homVertex_injective (e'.src_eq.symm.trans ((congrArg _ he).trans e.src_eq))
  have h₁ : ι₁ ≫ k = b :=
    homVertex_injective (e'.tgt_eq.symm.trans ((congrArg _ he).trans e.tgt_eq))
  exact ⟨ofCylinder k h₀ h₁, Edge.ext hk⟩

/-- A homotopy followed by a map. -/
noncomputable abbrev postcomp (H : Homotopy a b) (f : X ⟶ Y) : Homotopy (a ≫ f) (b ≫ f) :=
  ofCylinder (H.h ≫ f) (H.h₀_assoc f) (H.h₁_assoc f)

/-- A homotopy after a map. -/
noncomputable abbrev precomp (H : Homotopy a b) (i : A ⟶ K) : Homotopy (i ≫ a) (i ≫ b) :=
  ofCylinder (i ▷ Δ[1] ≫ H.h) (by rw [ι₀_comp_assoc, H.h₀]) (by rw [ι₁_comp_assoc, H.h₁])

theorem edgeOfMaps_map (H : Homotopy a b) (f : X ⟶ Y) :
    (H.edgeOfMaps.map ((ihom K).map f)).edge = (H.postcomp f).edgeOfMaps.edge := by
  show ((ihom K).map f).app _ (yonedaEquiv (curry H.h)) = yonedaEquiv (curry (H.h ≫ f))
  rw [← yonedaEquiv_comp, ← curry_natural_right]

theorem edgeOfMaps_pre (H : Homotopy a b) (i : A ⟶ K) :
    (H.edgeOfMaps.map ((MonoidalClosed.pre i).app X)).edge = (H.precomp i).edgeOfMaps.edge := by
  show ((MonoidalClosed.pre i).app X).app _ (yonedaEquiv (curry H.h)) =
    yonedaEquiv (curry (i ▷ Δ[1] ≫ H.h))
  rw [← yonedaEquiv_comp, curry_pre_app]

theorem edgeOfMaps_evalVertex (H : Homotopy a b) (x : K _⦋0⦌) :
    (H.edgeOfMaps.map (Canon.evalVertex x X)).edge = (H.track x).edge := by
  show (Canon.evalVertex x X).app _ (yonedaEquiv (curry H.h)) = _
  rw [← yonedaEquiv_comp, comp_lift_assoc, Category.comp_id, comp_const,
    show lift (const x) (curry H.h) = lift (const x) (𝟙 _) ≫ K ◁ curry H.h by simp,
    Category.assoc, ← uncurry_eq, uncurry_curry]
  show H.h.app _ _ = H.h.app _ _
  exact congrArg (H.h.app _) (Prod.ext (congrArg (fun k : ⦋1⦌ ⟶ ⦋0⦌ ↦ K.map k.op x)
    (SimplexCategory.isTerminalZero.hom_ext _ _)) (stdSimplex.ext _ _ fun i ↦ by
      fin_cases i <;> rfl))

/-- An equivalence of the simplicial set of maps is a pointwise invertible homotopy. -/
theorem isInvertible_of_edgeOfMaps {H : Homotopy a b} (h : IsEquivalenceEdge_o H.edgeOfMaps) :
    H.IsInvertible := fun x ↦
  isEquivalenceEdge_of_edge_eq (H.edgeOfMaps_evalVertex x) (h.map fun I ↦
      I.map (Canon.evalVertex x X))

/-- The homotopy of composition maps induced by a homotopy. -/
noncomputable def ihomMap {f g : X ⟶ Y} (H : Homotopy f g) (K : SSet.{u}) :
    Homotopy ((ihom K).map f) ((ihom K).map g) :=
  ofCylinder (curry ((α_ K _ _).inv ≫ (ihom.ev K).app X ▷ Δ[1] ≫ H.h))
    (by
      rw [← curry_natural_left]
      refine (congrArg curry ?_).trans (curry_uncurry _)
      rw [← Category.assoc (K ◁ ι₀), show K ◁ ι₀ ≫ (α_ K ((ihom K).obj X) Δ[1]).inv = ι₀ from rfl,
        ι₀_comp_assoc, H.h₀, uncurry_eq, ihom.ev_naturality])
    (by
      rw [← curry_natural_left]
      refine (congrArg curry ?_).trans (curry_uncurry _)
      rw [← Category.assoc (K ◁ ι₁), show K ◁ ι₁ ≫ (α_ K ((ihom K).obj X) Δ[1]).inv = ι₁ from rfl,
        ι₁_comp_assoc, H.h₁, uncurry_eq, ihom.ev_naturality])

theorem track_ihomMap {f g : X ⟶ Y} (H : Homotopy f g) (a : K ⟶ X) :
    ((H.ihomMap K).track (homVertex_o a)).edge = (H.precomp a).edgeOfMaps.edge := by
  let e : K ⊗ Δ[1] ⟶ (K ⊗ (ihom K).obj X) ⊗ Δ[1] :=
    lift (lift (fst _ _) (const (homVertex_o a))) (snd _ _)
  have he : (curry ((α_ K _ _).inv ≫ (ihom.ev K).app X ▷ Δ[1] ≫ H.h) :
      (ihom K).obj X ⊗ Δ[1] ⟶ (ihom K).obj Y).app _
        ((Edge.id (homVertex_o a)).edge, stdSimplex.objMk₁ 1) =
      yonedaEquiv (lift (const (homVertex_o a)) (𝟙 _) ≫
        curry ((α_ K _ _).inv ≫ (ihom.ev K).app X ▷ Δ[1] ≫ H.h)) := by
    rw [yonedaEquiv_comp]
    exact congrArg _ (Prod.ext rfl (stdSimplex.ext _ _ fun i ↦ by fin_cases i <;> rfl))
  refine he.trans (congrArg yonedaEquiv ?_)
  rw [← curry_natural_left]
  refine congrArg curry ?_
  have ha : lift (fst K Δ[1]) (const (homVertex_o a)) ≫ (ihom.ev K).app X = fst _ _ ≫ a := by
    rw [show lift (fst K Δ[1]) (const (homVertex_o a)) =
      K ◁ const (homVertex_o a) from rfl, ← uncurry_eq]
    apply curry_injective
    rw [curry_uncurry, ← whiskerLeft_fst_assoc K (stdSimplex.isTerminalObj₀.from Δ[1]),
      curry_natural_left, ← yonedaEquiv.symm_apply_apply (curry (fst K Δ[0] ≫ a)),
      yonedaEquiv_symm_zero, comp_const]
    rfl
  show e ≫ (ihom.ev K).app X ▷ Δ[1] ≫ H.h = a ▷ Δ[1] ≫ H.h
  rw [lift_whiskerRight_assoc, ha]
  rfl

end Homotopy

end SSet
