import Canon.Other.Proofs.HigherCategory.SimplicialSpace.MappingSpace
import Canon.Other.Proofs.Lemmas.HigherCategory.WeakEquivalence.Basic

/-!
# Elementary properties of mapping spaces of diagrams of simplicial sets

Maps into a mapping space are natural families of maps out of products, so the mapping space into
an injectively fibrant diagram is a Kan complex.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite HomotopicalAlgebra
open SSet.modelCategoryQuillen

universe u

namespace Canon.mapSpace

variable {J : Type} [SmallCategory J] {X Y : J ⥤ SSet.{u}} {K L : SSet.{u}}

/-- The identity simplex of a standard simplex. -/
abbrev idSimplex (l : SimplexCategoryᵒᵖ) : (SSet.stdSimplex.obj l.unop : SSet.{u}).obj l :=
  SSet.stdSimplex.objEquiv.symm (𝟙 l.unop)

/-- Maps into the mapping space are natural families of maps `X j ⊗ K ⟶ Y j`. -/
noncomputable def homEquiv : (K ⟶ mapSpace X Y) ≃ (X ⋙ tensorRight K ⟶ Y) where
  toFun ψ :=
    { app := fun j ↦
        { app := fun l ↦ ↾fun xk ↦ ((ψ.app l xk.2).app j).app l (xk.1, idSimplex l)
          naturality := fun l l' a ↦ by
            ext ⟨x, k⟩
            change ((ψ.app l' (K.map a k)).app j).app l' ((X.obj j).map a x, idSimplex l') =
              (Y.obj j).map a (((ψ.app l k).app j).app l (x, idSimplex l))
            refine (congrArg (fun φ ↦ (φ.app j).app l' ((X.obj j).map a x, idSimplex l'))
              (NatTrans.naturality_apply ψ a k)).trans ?_
            refine Eq.trans ?_
              (NatTrans.naturality_apply ((ψ.app l k).app j) a
                ((x, idSimplex l) : (X.obj j).obj l × _))
            refine congrArg (fun t ↦ ((ψ.app l k).app j).app l' ((X.obj j).map a x, t))
              (SSet.stdSimplex.objEquiv.injective ?_)
            exact (Category.id_comp a.unop).trans (Category.comp_id a.unop).symm }
      naturality := fun i j a ↦ by
        apply SSet.hom_ext
        intro l
        ext ⟨x, k⟩
        exact ConcreteCategory.congr_hom (NatTrans.congr_app ((ψ.app l k).naturality a) l)
          ((x, idSimplex l) : (X.obj i).obj l × _) }
  invFun φ :=
    { app := fun l ↦ ↾fun k ↦
        Functor.whiskerLeft X ((tensoringRight SSet.{u}).map (SSet.yonedaEquiv.symm k)) ≫ φ
      naturality := fun l l' a ↦ by
        ext k
        refine NatTrans.ext (funext fun j ↦ ?_)
        change X.obj j ◁ SSet.yonedaEquiv.symm (K.map a k) ≫ φ.app j =
          X.obj j ◁ SSet.stdSimplex.map a.unop ≫ X.obj j ◁ SSet.yonedaEquiv.symm k ≫ φ.app j
        rw [← MonoidalCategory.whiskerLeft_comp_assoc]
        exact congrArg (X.obj j ◁ · ≫ φ.app j)
          (SSet.yonedaEquiv_symm_naturality_left a.unop k).symm }
  left_inv ψ := by
    apply SSet.hom_ext
    intro l
    ext k
    refine NatTrans.ext (funext fun j ↦ ?_)
    apply SSet.hom_ext
    intro m
    ext ⟨x, s⟩
    obtain ⟨a, rfl⟩ := SSet.stdSimplex.objEquiv.symm.surjective s
    refine (congrArg (fun φ ↦ (φ.app j).app m (x, idSimplex m))
      (NatTrans.naturality_apply ψ a.op k)).trans ?_
    exact congrArg (fun t ↦ ((ψ.app l k).app j).app m (x, t))
      (SSet.stdSimplex.objEquiv.injective (Category.id_comp a))
  right_inv φ := by
    refine NatTrans.ext (funext fun j ↦ ?_)
    apply SSet.hom_ext
    intro l
    ext ⟨x, k⟩
    exact congrArg (fun t ↦ (φ.app j).app l (x, t))
      (ConcreteCategory.congr_hom (K.map_id l) k)

lemma homEquiv_comp (i : K ⟶ L) (ψ : L ⟶ mapSpace X Y) :
    homEquiv (i ≫ ψ) = Functor.whiskerLeft X ((tensoringRight SSet.{u}).map i) ≫ homEquiv ψ :=
  rfl

lemma kanComplex (hY : IsInjectivelyFibrant Y) : SSet.KanComplex (mapSpace X Y) := by
  rw [SSet.KanComplex.iff]
  intro n i f hf
  obtain ⟨v, hv⟩ := hY
    (Functor.whiskerLeft X ((tensoringRight SSet.{u}).map Λ[n + 1, i].ι))
    (by
      have (j : J) : Mono
          ((Functor.whiskerLeft X ((tensoringRight SSet.{u}).map Λ[n + 1, i].ι)).app j) :=
        ⟨fun g h w ↦ CartesianMonoidalCategory.hom_ext _ _
          (by simpa using w =≫ CartesianMonoidalCategory.fst _ _)
          ((cancel_mono Λ[n + 1, i].ι).1 (by simpa using w =≫ CartesianMonoidalCategory.snd _ _))⟩
      exact NatTrans.mono_of_mono_app _)
    (fun j ↦ IsWeakEquivalence.of_anodyne
      ((SSet.anodyneExtensions.horn_ι i).whiskerLeft (X.obj j)))
    (homEquiv hf.desc)
  refine ⟨homEquiv.symm v, fun j hj ↦ ?_⟩
  have : Λ[n + 1, i].ι ≫ homEquiv.symm v = hf.desc :=
    homEquiv.injective (by rw [homEquiv_comp, Equiv.apply_symm_apply, hv])
  rw [← SSet.horn.ι_ι i j hj, Category.assoc, this]
  simp

end Canon.mapSpace

namespace Canon.IsInjectivelyFibrant

variable {J : Type} [SmallCategory J] {Y : J ⥤ SSet.{u}}

/-- The levels of an injectively fibrant diagram are Kan complexes: a level is a retract of the
mapping space out of the diagram it corepresents. -/
lemma kanComplex_obj (hY : IsInjectivelyFibrant Y) (j : J) : SSet.KanComplex (Y.obj j) := by
  let R : J ⥤ SSet.{u} :=
    coyoneda.obj (op j) ⋙ uliftFunctor.{u, 0} ⋙ Functor.const SimplexCategoryᵒᵖ
  have := mapSpace.kanComplex (X := R) hY
  let ev : R ⋙ tensorRight (Y.obj j) ⟶ Y :=
    { app := fun k ↦
        { app := fun l ↦ ↾fun x ↦ (Y.map x.1.down).app l x.2
          naturality := fun l l' a ↦ by
            ext ⟨⟨φ⟩, y⟩
            exact NatTrans.naturality_apply (Y.map φ) a y }
      naturality := fun k k' b ↦ by
        apply SSet.hom_ext
        intro l
        ext ⟨⟨φ⟩, y⟩
        exact ConcreteCategory.congr_hom (NatTrans.congr_app (Y.map_comp φ b) l) y }
  let r : mapSpace R Y ⟶ Y.obj j :=
    { app := fun l ↦ ↾fun α ↦ (α.app j).app l (⟨𝟙 j⟩, mapSpace.idSimplex l)
      naturality := fun l l' a ↦ by
        ext α
        refine Eq.trans ?_ (NatTrans.naturality_apply (α.app j) a _)
        exact congrArg (fun t ↦ (α.app j).app l' (⟨𝟙 j⟩, t))
          (SSet.stdSimplex.objEquiv.injective
            ((Category.id_comp a.unop).trans (Category.comp_id a.unop).symm)) }
  have hr : mapSpace.homEquiv.symm ev ≫ r = 𝟙 _ := by
    apply SSet.hom_ext
    intro l
    ext y
    refine (ConcreteCategory.congr_hom (NatTrans.congr_app (Y.map_id j) l) _).trans ?_
    exact ConcreteCategory.congr_hom ((Y.obj j).map_id l) y
  rw [SSet.KanComplex.iff]
  intro n i f hf
  obtain ⟨v, hv⟩ := SSet.KanComplex.hornFilling (hf.desc ≫ mapSpace.homEquiv.symm ev)
  refine ⟨v ≫ r, fun k hk ↦ ?_⟩
  rw [← SSet.horn.ι_ι i k hk, Category.assoc, ← Category.assoc Λ[n + 1, i].ι v r, ← hv,
    Category.assoc, hr, Category.comp_id]
  simp

end Canon.IsInjectivelyFibrant
