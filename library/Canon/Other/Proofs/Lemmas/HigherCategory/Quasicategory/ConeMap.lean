import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.Cone

/-!
# Functoriality of cones

A map of simplicial sets gives one of their cones, injective when the map is; the base consists of
the simplices of height zero, and the cone retracts onto its tip.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite

universe u

namespace SSet.cone

variable {L L' : SSet.{u}}

/-- The map of cones given by a map. -/
noncomputable def map (f : L ⟶ L') : cone L ⟶ cone L' where
  app m := ↾fun (x : ConeSimplex L m) ↦ ⟨x.height, fun h ↦ f.app m (x.below h)⟩
  naturality m m' φ := ConcreteCategory.hom_ext _ _ fun _ ↦ by
    refine ConeSimplex.eq_of ?_ fun _ _ ↦ ?_
    · rfl
    · exact NatTrans.naturality_apply f φ _

theorem base_map (f : L ⟶ L') : base L ≫ map f = f ≫ base L' :=
  rfl

theorem map_injective {f : L ⟶ L'} {m : SimplexCategoryᵒᵖ}
    (hf : Function.Injective (f.app m)) : Function.Injective ((map f).app m) := by
  rintro ⟨e, a⟩ ⟨e', a'⟩ h
  have he : e = e' := congrArg ConeSimplex.height h
  subst he
  refine ConeSimplex.eq_of rfl fun h₀ _ ↦ hf ?_
  have key : ∀ {x y : ConeSimplex L' m}, x = y → ∀ hx hy, x.below hx = y.below hy := by
    rintro x _ rfl _ _; rfl
  exact key h h₀ h₀

/-- The base consists of the simplices of height zero. -/
theorem mem_range_base {m : SimplexCategoryᵒᵖ} {x : (cone L).obj m} :
    x ∈ (Subcomplex.range (base L)).obj m ↔
      ∀ i, stdSimplex.asOrderHom (ConeSimplex.height x) i = 0 := by
  refine ⟨?_, fun h ↦ ⟨ConeSimplex.below x (h 0), ?_⟩⟩
  · rintro ⟨y, rfl⟩ i
    rfl
  · refine ConeSimplex.eq_of (stdSimplex.objEquiv.injective ?_) fun _ _ ↦ rfl
    ext i
    exact congrArg Fin.val (h i).symm

theorem ι₁_push (L : SSet.{u}) : ι₁ ≫ push L = const (tip L) :=
  SSet.hom_ext fun _ ↦ ConcreteCategory.hom_ext _ _ fun _ ↦
    (eq_tip_of_mem fun _ ↦ sup_top_eq _).trans rfl

end SSet.cone
