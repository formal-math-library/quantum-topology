import Canon.Other.Proofs.HigherCategory.Quasicategory.Section
import Canon.Other.Proofs.Lemmas.HigherCategory.Morita.Existence.RelativeNerveLifting

/-!
# Lifting sections and changing their base category

Sections lift along maps of diagrams which are trivial fibrations at every object, relative to any
subcomplex. A section over a map through the nerve of a category `J` is the same as a section of
the diagram restricted to `J`.

## Main results

* `Canon.NerveSection.exists_lift_of_rlp`
* `Canon.NerveSection.toComp`, `Canon.NerveSection.ofComp`
-/

open CategoryTheory Opposite Simplicial

universe u

namespace Canon.NerveSection

variable {I : Type} [SmallCategory I] {X : SSet.{0}} {F G : I ⥤ SSet.{u}}

/-- A section lifts along a levelwise trivial fibration, relative to a subcomplex. -/
theorem exists_lift_of_rlp {p : X ⟶ nerve I} (α : F ⟶ G)
    (hα : ∀ c, (MorphismProperty.monomorphisms SSet.{u}).rlp (α.app c)) {S : X.Subcomplex}
    (s : NerveSection (S.ι ≫ p) F) (t : NerveSection p G)
    (h : ∀ {m : SimplexCategoryᵒᵖ} (x : (S : SSet).obj m),
      (α.app _).app m (s.app x) = t.app x.1) :
    ∃ u : NerveSection p F, (∀ {m : SimplexCategoryᵒᵖ} (x : (S : SSet).obj m),
        u.app x.1 = s.app x) ∧
      ∀ {m : SimplexCategoryᵒᵖ} (x : X.obj m), (α.app _).app m (u.app x) = t.app x := by
  let σ := RelativeNerve.sectionEquiv s
  let τ := RelativeNerve.sectionEquiv t
  let i : SSet.uliftFunctor.{u, 0}.obj (S : SSet) ⟶ SSet.uliftFunctor.{u, 0}.obj X :=
    SSet.uliftFunctor.map S.ι
  have : Mono i := by
    have : ∀ m, Mono (i.app m) := fun m ↦ (mono_iff_injective _).2 fun x y e ↦
      ULift.down_injective (Subtype.ext (congrArg ULift.down e))
    exact NatTrans.mono_of_mono_app i
  have := RelativeNerve.rlp_mapNat α hα i ‹_›
  have sq : CommSq σ.1 i (RelativeNerve.mapNat α) τ.1 := ⟨NatTrans.ext (funext fun m ↦
    ConcreteCategory.hom_ext _ _ fun ⟨x⟩ ↦ RelativeNerve.Simplex.ext rfl (heq_of_eq (funext fun j ↦
        by
      show (α.app _).app _ ((F.map _).app _ (s.app _)) = (G.map _).app _ (t.app _)
      refine (ConcreteCategory.congr_hom (NatTrans.congr_app (α.naturality _) _) _).trans ?_
      exact congrArg ((G.map _).app _) (h _))))⟩
  have hb : ∀ m x, (sq.lift.app m x).base = chain p x.down := fun m x ↦
    (congrArg RelativeNerve.Simplex.base
      (ConcreteCategory.congr_hom (NatTrans.congr_app sq.fac_right m) x)).trans (τ.2 m x)
  let u := RelativeNerve.sectionEquiv.symm ⟨sq.lift, hb⟩
  refine ⟨u, fun {m} x ↦ ?_, fun {m} x ↦ ?_⟩
  · have e : sq.lift.app m ⟨x.1⟩ = σ.1.app m ⟨x⟩ :=
      ConcreteCategory.congr_hom (NatTrans.congr_app sq.fac_left m) ⟨x⟩
    exact (RelativeNerve.lastValue_congr e _ (Functor.congr_obj (σ.2 m ⟨x⟩) _)).trans
      (congrArg (fun w : NerveSection (S.ι ≫ p) F ↦ w.app x)
        (RelativeNerve.sectionEquiv.symm_apply_apply s))
  · have e : (RelativeNerve.mapNat α).app m (sq.lift.app m ⟨x⟩) = τ.1.app m ⟨x⟩ :=
      ConcreteCategory.congr_hom (NatTrans.congr_app sq.fac_right m) ⟨x⟩
    refine Eq.trans ?_ (congrArg (fun w : NerveSection p G ↦ w.app x)
      (RelativeNerve.sectionEquiv.symm_apply_apply t))
    refine Eq.trans ?_ (RelativeNerve.lastValue_congr e
      (Functor.congr_obj (hb m ⟨x⟩) _) (Functor.congr_obj (τ.2 m ⟨x⟩) _))
    exact ConcreteCategory.congr_hom (NatTrans.congr_app (α.naturality _) m) _

/-- A section extends when its image in a diagram extends and the map of diagrams is invertible at
the last objects of the simplices outside the subcomplex. -/
theorem exists_of_push {p : X ⟶ nerve I} (ψ : F ⟶ G) {S : X.Subcomplex}
    (hψ : ∀ {m : SimplexCategoryᵒᵖ} (x : X.obj m), x ∉ S.obj m → IsIso (ψ.app (chain p x).right))
    (s : NerveSection (S.ι ≫ p) F) (t : NerveSection p G)
    (h : ∀ {m : SimplexCategoryᵒᵖ} (x : (S : SSet).obj m),
      (ψ.app _).app m (s.app x) = t.app x.1) :
    ∃ u : NerveSection p F, (∀ {m : SimplexCategoryᵒᵖ} (x : (S : SSet).obj m),
        u.app x.1 = s.app x) ∧
      ∀ {m : SimplexCategoryᵒᵖ} (x : X.obj m), (ψ.app _).app m (u.app x) = t.app x := by
  classical
  let v : ∀ {m : SimplexCategoryᵒᵖ} (x : X.obj m), (F.obj (chain p x).right).obj m := fun {m} x ↦
    if hx : x ∈ S.obj m then s.app ⟨x, hx⟩ else
      have := hψ x hx
      (inv (ψ.app (chain p x).right)).app m (t.app x)
  have hv : ∀ {m : SimplexCategoryᵒᵖ} (x : X.obj m), (ψ.app _).app m (v x) = t.app x :=
    fun {m} x ↦ by
      by_cases hx : x ∈ S.obj m
      · rw [show v x = _ from dif_pos hx]
        exact h ⟨x, hx⟩
      · have := hψ x hx
        rw [show v x = _ from dif_neg hx]
        exact ConcreteCategory.congr_hom
          (NatTrans.congr_app (IsIso.inv_hom_id (ψ.app (chain p x).right)) m) _
  refine ⟨⟨fun {m} x ↦ v x, fun {m m'} a x ↦ ?_⟩, fun x ↦ dif_pos x.2, fun x ↦ hv x⟩
  by_cases hx : x ∈ S.obj m
  · rw [show v x = _ from dif_pos hx, show v (X.map a x) = _ from dif_pos (S.map a hx)]
    exact s.compat a ⟨x, hx⟩
  · have := hψ x hx
    refine ((asIso (ψ.app (chain p x).right)).app m').toEquiv.injective ?_
    show (ψ.app _).app m' ((F.map _).app m' (v _)) = (ψ.app _).app m' ((F.obj _).map a (v x))
    rw [NatTrans.naturality_apply (ψ.app _) a (v x), hv, ← t.compat a x, ← hv (X.map a x)]
    exact ConcreteCategory.congr_hom (NatTrans.congr_app (ψ.naturality _) m') _

variable {J : Type} [SmallCategory J] {q : X ⟶ nerve J} {G₀ : J ⥤ I}

/-- Arrows to last vertices over a composite map of nerves are images of those over the first. -/
theorem lastHom_comp_nerveMap {m m' : SimplexCategoryᵒᵖ} (g : m ⟶ m') (x : X.obj m) :
    lastHom (q ≫ nerveMap G₀) g x = G₀.map (lastHom q g x) :=
  ((G₀.map_comp _ _).trans (congrArg (· ≫ _) (eqToHom_map G₀ _))).symm

/-- A section over a map through the nerve of `J` is one of the diagram restricted to `J`. -/
def toComp (s : NerveSection (q ≫ nerveMap G₀) F) : NerveSection q (G₀ ⋙ F) where
  app x := s.app x
  compat {_ m'} g x := (congrArg (fun l ↦ (F.map l).app m' (s.app (X.map g x)))
    (lastHom_comp_nerveMap g x).symm).trans (s.compat g x)

/-- A section of a diagram restricted to `J` is one over the map through the nerve of `J`. -/
def ofComp (s : NerveSection q (G₀ ⋙ F)) : NerveSection (q ≫ nerveMap G₀) F where
  app x := s.app x
  compat {_ m'} g x := (congrArg (fun l ↦ (F.map l).app m' (s.app (X.map g x)))
    (lastHom_comp_nerveMap g x)).trans (s.compat g x)

end Canon.NerveSection
