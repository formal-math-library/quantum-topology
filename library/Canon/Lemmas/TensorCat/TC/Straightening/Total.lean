import Canon.Lemmas.InfinityTwo.SigmaPower
import Canon.Lemmas.SSet.UliftUniverse
import Canon.Lemmas.TensorCat.TC.Straightening.PushForwards
import Canon.Lemmas.TensorCat.TC.Target.Total

/-!
# Push-forwards in total bisimplicial sets

A diagram of bisimplicial sets has a total bisimplicial set, with the total simplicial sets of the
diagrams at every length in the second direction.  If there are push-forwards at every place of a
map of diagrams, then there are push-forwards for the map of their total bisimplicial sets.

## Main definitions and results

* `TensorCat.atPlace`, `TensorCat.totalMap`: the maps at the places and between the totals.
* `TensorCat.HasPushForwards.ulift`: push-forwards in a larger universe.
* `TensorCat.HasPushForwards.total`: push-forwards in the total bisimplicial set.
-/

universe v u

open CategoryTheory Simplicial SSet Opposite HigherCat AdditionalLemmas

namespace TensorCat

/-- Push-forwards in a larger universe. -/
theorem HasPushForwards.ulift {Z W : SimplexCategoryᵒᵖ ⥤ SSet.{u}} {π : W ⟶ Z}
    (h : HasPushForwards π) :
    HasPushForwards (Functor.whiskerRight π SSet.uliftFunctor.{v, u}) where
  quasicategory := (Ulift.quasicategory_iff _).2 h.quasicategory
  hasDiscreteObjects l x y e :=
    ULift.down_injective (h.hasDiscreteObjects l (congrArg ULift.down e))
  exists_lift n k b v z h₁ h₂ h₃ := by
    let e := Ulift.boundaryArrowIso.{v, u} k
    have he : e.hom.left ≫ ∂Δ[k].ι = SSet.uliftFunctor.{v}.map ∂Δ[k].ι ≫ e.hom.right :=
      Arrow.w e.hom
    have he' : e.inv.left ≫ SSet.uliftFunctor.{v}.map ∂Δ[k].ι = ∂Δ[k].ι ≫ e.inv.right :=
      Arrow.w e.inv
    have hl : e.inv.left ≫ e.hom.left = 𝟙 _ := by rw [← Arrow.comp_left, e.inv_hom_id]; rfl
    have hr : e.inv.right ≫ e.hom.right = 𝟙 _ := by rw [← Arrow.comp_right, e.inv_hom_id]; rfl
    obtain ⟨b', hb⟩ := Ulift.fullyFaithful.{v, u}.map_surjective (e.hom.left ≫ b)
    obtain ⟨v', hv⟩ := Ulift.fullyFaithful.{v, u}.map_surjective (e.hom.right ≫ v)
    obtain ⟨z', hz⟩ := Ulift.fullyFaithful.{v, u}.map_surjective (e.hom.right ≫ z)
    obtain ⟨w, e₁, e₂, e₃⟩ := h.exists_lift n k b' v' z'
      (Ulift.fullyFaithful.{v, u}.map_injective (by
        rw [Functor.map_comp, Functor.map_comp, hb, hv, ← reassoc_of% he, ← h₁, Category.assoc]
        rfl))
      (Ulift.fullyFaithful.{v, u}.map_injective (by
        rw [Functor.map_comp, Functor.map_comp, hb, hz, ← reassoc_of% he, ← h₂, Category.assoc]
        rfl))
      (Ulift.fullyFaithful.{v, u}.map_injective (by
        rw [Functor.map_comp, Functor.map_comp, hv, hz, Category.assoc, Category.assoc]
        exact congrArg (e.hom.right ≫ ·) h₃))
    refine ⟨e.inv.right ≫ SSet.uliftFunctor.{v}.map w, ?_, ?_, ?_⟩
    · rw [← reassoc_of% he', ← Functor.map_comp, e₁, hb, reassoc_of% hl]
    · refine (Category.assoc _ _ _).trans ((congrArg (e.inv.right ≫ ·)
        ((SSet.uliftFunctor.{v}.map_comp _ _).symm.trans (congrArg _ e₂))).trans ?_)
      rw [hv, reassoc_of% hr]
    · refine (Category.assoc _ _ _).trans ((congrArg (e.inv.right ≫ ·)
        ((SSet.uliftFunctor.{v}.map_comp _ _).symm.trans (congrArg _ e₃))).trans ?_)
      rw [hz, reassoc_of% hr]

variable {C : Type u} [Category.{0} C] {F E : SimplexCategoryᵒᵖ ⥤ C ⥤ SSet.{u}}

/-- The map between the bisimplicial sets at a place. -/
abbrev atPlace (π : F ⟶ E) (c : C) : (F.flip.obj c).flip ⟶ (E.flip.obj c).flip :=
  (flipFunctor _ _ _).map (((flipFunctor _ _ _).map π).app c)

/-- The map between the total bisimplicial sets. -/
abbrev totalMap (π : F ⟶ E) : (F ⋙ Target.totalFunctor).flip ⟶ (E ⋙ Target.totalFunctor).flip :=
  (flipFunctor _ _ _).map (Functor.whiskerRight π Target.totalFunctor)

variable (F) {n : SimplexCategoryᵒᵖ} (c : (nerve C).obj n)

/-- The simplices at a place as simplices of the total bisimplicial set. -/
abbrev totalInj :
    (F.flip.obj (c.obj 0)).flip.obj n ⟶ (F ⋙ Target.totalFunctor).flip.obj n :=
  sigmaInj (fun c : (nerve C).obj n => (F.flip.obj (c.obj 0)).flip.obj n) c

/-- Simplices at a place are equal when they are as simplices of the total bisimplicial set. -/
theorem totalInj_injective {K : SSet.{u}} {f g : K ⟶ (F.flip.obj (c.obj 0)).flip.obj n}
    (h : f ≫ totalInj F c = g ≫ totalInj F c) : f = g := by
  ext l x
  exact sigmaInj_app_injective (A := fun c : (nerve C).obj n => (F.flip.obj (c.obj 0)).flip.obj n)
    c l (congrArg (fun φ => φ.app l x) h)

/-- The first vertices of the simplices at a place. -/
theorem totalInj_vertexMap {n : ℕ} (c : (nerve C).obj (op ⦋n⦌)) :
    totalInj F c ≫ vertexMap (F ⋙ Target.totalFunctor).flip n 0 =
      vertexMap (F.flip.obj (c.obj 0)).flip n 0 ≫
        totalInj F ((nerve C).map (SimplexCategory.const ⦋0⦌ ⦋n⦌ 0).op c) := by
  ext l x
  refine Sigma.ext rfl (heq_of_eq ?_)
  exact congrArg (fun φ : (F.obj l).obj (c.obj 0) ⟶ (F.obj l).obj (c.obj 0) => φ.app (op ⦋0⦌) _)
    ((congrArg (F.obj l).map (c.map_id 0)).trans ((F.obj l).map_id _))

variable {F}

/-- Push-forwards at every place give push-forwards in the total bisimplicial set. -/
theorem HasPushForwards.total {π : F ⟶ E} (h : ∀ c, HasPushForwards (atPlace π c)) :
    HasPushForwards (totalMap π) where
  quasicategory := quasicategory_sigmaSSet fun c => (h _).quasicategory
  hasDiscreteObjects l := by
    rintro ⟨c, x⟩ ⟨d, y⟩ e
    obtain rfl : c = d := congrArg Sigma.fst e
    exact congrArg (Sigma.mk c) ((h _).hasDiscreteObjects l (eq_of_heq (Sigma.mk.inj e).2))
  exists_lift n k b v z h₁ h₂ h₃ := by
    let A (F : SimplexCategoryᵒᵖ ⥤ C ⥤ SSet.{u}) (n : ℕ) (c : (nerve C).obj (op ⦋n⦌)) : SSet.{u} :=
      (F.flip.obj (c.obj 0)).flip.obj (op ⦋n⦌)
    let p : sigmaSSet (A E n) ⟶ discrete.obj ((nerve C).obj (op ⦋n⦌)) :=
      { app := fun _ => ↾Sigma.fst, naturality := fun _ _ _ => rfl }
    let c := SSet.yonedaEquiv (z ≫ p)
    let first := (nerve C).map (SimplexCategory.const ⦋0⦌ ⦋n⦌ 0).op
    have hc (U) (x : Δ[k].obj U) : (z.app U x).1 = c := discrete_app_stdSimplex (z ≫ p) x
    obtain ⟨b, rfl⟩ := exists_comp_sigmaInj (A := A F n) b c fun U x =>
      (congrArg (fun φ => (φ.app U x).1) h₂).trans (hc U _)
    obtain ⟨v, rfl⟩ := exists_comp_sigmaInj (A := A F 0) v (first c) fun U x =>
      (congrArg (fun φ => (φ.app U x).1) h₃).trans (congrArg first (hc U x))
    clear_value c
    obtain ⟨z, rfl⟩ := exists_comp_sigmaInj (A := A E n) z c hc
    have hF := totalInj_vertexMap F c
    have hE := totalInj_vertexMap E c
    obtain ⟨w, e₁, e₂, e₃⟩ := (h (c.obj 0)).exists_lift n k b v z
      (totalInj_injective F (first c) ((congrArg (b ≫ ·) hF).symm.trans h₁))
      (totalInj_injective E c h₂)
      (totalInj_injective E (first c) (h₃.trans (congrArg (z ≫ ·) hE)))
    exact ⟨w ≫ totalInj F c, congrArg (· ≫ totalInj F c) e₁,
      (congrArg (w ≫ ·) hF).trans (congrArg (· ≫ totalInj F (first c)) e₂),
      congrArg (· ≫ totalInj E c) e₃⟩

end TensorCat
