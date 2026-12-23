import Canon.Other.Proofs.HigherCategory.Quasicategory.Section.Basic

/-!
# Functoriality of sections of relative nerves

Sections push forward along maps of diagrams and pull back along maps over the nerve; along a
compatible family of arrows to one object they give a map into the value at that object.
-/

open CategoryTheory Opposite Simplicial

universe u

namespace Canon

variable {I : Type} [SmallCategory I] {X X' : SSet.{0}}

namespace NerveSection

variable {p : X ⟶ nerve I} {F F' : I ⥤ SSet.{u}}

/-- Sections push forward along maps of diagrams. -/
def push (s : NerveSection p F) (φ : F ⟶ F') : NerveSection p F' where
  app x := (φ.app _).app _ (s.app x)
  compat {m m'} g x := by
    rw [← NatTrans.naturality_apply (φ.app _) g, ← s.compat g x]
    exact ConcreteCategory.congr_hom (NatTrans.congr_app (φ.naturality _).symm m') _

/-- Sections pull back along maps over the nerve of `I`. -/
def pullback (s : NerveSection p F) (φ : X' ⟶ X) : NerveSection (φ ≫ p) F where
  app x := s.app (φ.app _ x)
  compat {m m'} g x := by
    have key : ∀ (y : X.obj m') (hy : y = X.map g (φ.app m x))
        (a : (chain p y).right ⟶ (chain p (φ.app m x)).right)
        (_ : a = eqToHom (congrArg (fun z ↦ (chain p z).right) hy) ≫ lastHom p g (φ.app m x)),
        (F.map a).app m' (s.app y) = (F.obj _).map g (s.app (φ.app m x)) := by
      rintro y rfl a rfl
      simpa using s.compat g (φ.app m x)
    refine key _ (NatTrans.naturality_apply φ g x) _ ?_
    exact ((eqToHom_trans_assoc _ _ _).trans rfl).symm

/-- A family of arrows from the last vertices of the simplices to one object `c`, compatible with
restriction, pushes a section forward to a map into the value at `c`. -/
def pushforward (s : NerveSection p F) {c : I}
    (α : ∀ {m : SimplexCategoryᵒᵖ} (x : X.obj m), (chain p x).right ⟶ c)
    (hα : ∀ {m m' : SimplexCategoryᵒᵖ} (g : m ⟶ m') (x : X.obj m),
      α (X.map g x) = lastHom p g x ≫ α x) :
    SSet.uliftFunctor.{u, 0}.obj X ⟶ F.obj c where
  app m := ↾fun x ↦ (F.map (α x.down)).app m (s.app x.down)
  naturality m m' g := by
    ext ⟨x⟩
    refine Eq.trans ?_ ((congrArg ((F.map (α x)).app m') (s.compat g x)).trans
      (NatTrans.naturality_apply (F.map (α x)) g _))
    exact ConcreteCategory.congr_hom (NatTrans.congr_app
      ((congrArg F.map (hα g x)).trans (F.map_comp _ _)) m') _

/-- For a section over the nerve of a functor `G : D ⥤ I`, a natural family `β : G ⟶ const c`
gives a map from the nerve of `D` into the value at `c`. -/
def pushforwardNerve {D : Type} [SmallCategory D] {G : D ⥤ I}
    (s : NerveSection (nerveMap G) F) {c : I} (β : G ⟶ (Functor.const D).obj c) :
    SSet.uliftFunctor.{u, 0}.obj (nerve D) ⟶ F.obj c :=
  s.pushforward (fun {_} σ ↦ β.app σ.right) fun {_ m'} g σ ↦ by
    have h := β.naturality (σ.map (homOfLE (Fin.le_last (g.unop.toOrderHom (Fin.last m'.unop.len)))))
    erw [Category.comp_id] at h
    exact h.symm.trans (congrArg (· ≫ _) (Category.id_comp _).symm)

end NerveSection

end Canon
