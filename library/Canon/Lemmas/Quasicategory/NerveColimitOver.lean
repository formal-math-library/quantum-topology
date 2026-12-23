import Canon.Lemmas.InfinityCat.ColimitHigher
import Canon.Lemmas.InfinityCat.HomInitialStronglyInitial
import Canon.Lemmas.InfinityCat.NerveSlice
import Canon.Lemmas.Quasicategory.NerveCube

/-!
# Colimits over a set in the nerve of a category

A diagram `q` on the nerve of a preorder exhibits its value at `t` as a colimit of its restriction
to a set `A` below `t` (`SSet.IsColimitOver`) when the relations `a ≤ t` give a colimit cocone.  For
the nerve of a functor `G` to a category this is the ordinary universal property of `G t`: a family
of maps from the objects `G a`, `a` in `A`, that is compatible with the order of `A` factors
uniquely through the maps `G a ⟶ G t`.

## Main results

* `SSet.isColimitOver_iff_isColimitCocone`: colimits over a set as colimit cocones.
* `SSet.isColimitOver_nerveMap_iff`: the universal property in the nerve of a category.
-/

universe u

open CategoryTheory SimplicialCategory MonoidalCategory CartesianMonoidalCategory MonoidalClosed
  Limits Simplicial Opposite InfinityCat

namespace SSet

open InitialVertex NerveCube

/-- The cylinder of a cocone is the map of its legs, with the two factors exchanged. -/
theorem coconeCylinder_eq_legsMap {K X : SSet.{u}} {p : K ⟶ X} (c : (coconeSpace p) _⦋0⦌) :
    coconeCylinder c = lift (snd K Δ[1]) (fst K Δ[1]) ≫ legsMap (coconeLegs c) := by
  have e : yonedaEquiv.symm c ≫ pullback.fst _ _ = yonedaEquiv.symm (coconeLegs c) :=
    yonedaEquiv_symm_comp _ _
  have e' : lift (snd K Δ[1]) (lift (fst K Δ[1]) (const (stdSimplex.obj₀Equiv.symm 0))) =
      lift (snd K Δ[1]) (fst K Δ[1]) ≫
        (Δ[1] : SSet.{u}) ◁ lift (𝟙 K) (stdSimplex.isTerminalObj₀.from K) :=
    CartesianMonoidalCategory.hom_ext _ _ (by simp) (CartesianMonoidalCategory.hom_ext _ _
      (by simp) (stdSimplex.isTerminalObj₀.hom_ext _ _))
  refine (congrArg (fun g ↦ lift (snd K Δ[1]) (lift (fst K Δ[1])
    (const (stdSimplex.obj₀Equiv.symm 0) : K ⊗ Δ[1] ⟶ Δ[0])) ≫ uncurry (uncurry g)) e).trans ?_
  refine (congrArg (· ≫ uncurry (uncurry (yonedaEquiv.symm (coconeLegs c)))) e').trans ?_
  refine (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ?_)
  exact (uncurry_natural_left _ _).symm.trans (uncurry_eq _)

section Over

variable {P : Type u} [Preorder P] (A : Set P) (t : P) (ht : ∀ a ∈ A, a ≤ t)

/-- The cocone that the relations `a ≤ t` give in the nerve of a preorder, for `t` above `A`. -/
noncomputable def overCylinder : nerve A ⊗ Δ[1] ⟶ nerve P :=
  lift (snd _ _) (fst _ _) ≫ prodNerveMap (coconeShape A t ht)

/-- The cocone below `t` starts at the inclusion of `A`. -/
theorem ι₀_overCylinder : ι₀ ≫ overCylinder A t ht = nerveIncl A :=
  nerve_hom_ext_of_vertices fun _ ↦ rfl

/-- The cocone below `t` ends at `t`. -/
theorem ι₁_overCylinder : ι₁ ≫ overCylinder A t ht = const (nerveEquiv.symm t) :=
  nerve_hom_ext_of_vertices fun _ ↦ rfl

/-- In a quasicategory `q t` is a colimit of `q` over `A` exactly when the cylinder that `q` gives
on the relations below `t` is a colimit cocone. -/
theorem isColimitOver_iff_isColimitCocone {X : SSet.{u}} [Quasicategory X] (q : nerve P ⟶ X) :
    IsColimitOver q A t ht ↔ InfinityCat.IsColimitCocone (overCylinder A t ht ≫ q)
      (q.app (op ⦋0⦌) (nerveEquiv.symm t)) := by
  constructor
  · rintro ⟨c, hc, hl, hcol⟩
    have h := isColimitCocone_of_sset hcol
    rw [hc, coconeCylinder_eq_legsMap, hl] at h
    rwa [overCylinder, Category.assoc]
  · intro h
    obtain ⟨c, hc, ha⟩ := exists_coconeCylinder_eq (p := nerveIncl A ≫ q)
      (overCylinder A t ht ≫ q) (q.app (op ⦋0⦌) (nerveEquiv.symm t))
      (by rw [← Category.assoc, ι₀_overCylinder])
      (((Category.assoc _ _ _).symm.trans (congrArg (· ≫ q) (ι₁_overCylinder A t ht))).trans
        (const_comp _ _))
    refine ⟨c, ha, eq_of_lift_snd_fst_comp_eq ?_, IsColimitCocone.sset ?_⟩
    · rw [← coconeCylinder_eq_legsMap, hc, overCylinder, Category.assoc]
    · rwa [hc, ha]

/-- In the nerve of a category `G t` is a colimit of `G` over `A` exactly when every family of
maps from the objects `G a`, `a` in `A`, that is compatible with the order of `A` factors uniquely
through the maps `G a ⟶ G t`. -/
theorem isColimitOver_nerveMap_iff {C : Type u} [SmallCategory C] (G : P ⥤ C) :
    IsColimitOver (nerveMap G) A t ht ↔
      ∀ (b : C) (β : ∀ a : A, G.obj a ⟶ b),
        (∀ (a a' : A) (h : a ≤ a'), G.map (homOfLE h) ≫ β a' = β a) →
          ∃! f : G.obj t ⟶ b, ∀ a : A, G.map (homOfLE (ht a a.2)) ≫ f = β a := by
  have hv : (nerveMap G).app (op ⦋0⦌) (nerveEquiv.symm t) = nerveEquiv.symm (G.obj t) :=
    nerveEquiv.injective rfl
  rw [isColimitOver_iff_isColimitCocone, hv]
  refine (isColimitCocone_nerve_iff_of_legs (p := nerveIncl A ≫ nerveMap G) (a := G.obj t)
    (overCylinder A t ht ≫ nerveMap G)
    (by rw [← Category.assoc, ι₀_overCylinder])
    ((((Category.assoc _ _ _).symm.trans (congrArg (· ≫ nerveMap G) (ι₁_overCylinder A t ht))).trans
      (const_comp _ _)).trans (congrArg const hv))
    (α := fun k ↦ G.map (homOfLE (ht _ (nerveEquiv k).2))) fun k ↦ ?_).trans ?_
  · have h : (overCylinder A t ht).app _ (((nerve A).σ 0 k,
        yonedaEquiv (𝟙 (Δ[1] : SSet.{u}))) : (nerve A ⊗ Δ[1]) _⦋1⦌) =
        ComposableArrows.mk₁ (homOfLE (ht _ (nerveEquiv k).2)) :=
      ComposableArrows.ext₁ rfl rfl (Subsingleton.elim _ _)
    exact (congrArg ((nerveMap G).app _) h).trans (nerveMap_app_mk₁ G _)
  · have he : ∀ {k k' : (nerve A) _⦋0⦌} (e : Edge k k') (h : (nerveEquiv k).1 ≤ (nerveEquiv k').1),
        nerve.homEquiv (e.map (nerveIncl A ≫ nerveMap G)) = G.map (homOfLE h) := fun e h ↦
      (homEquiv_map_comp_nerveMap (nerveIncl A) G e).trans
        (congrArg G.map (Subsingleton.elim _ _))
    refine forall_congr' fun b ↦ ⟨fun H β hβ ↦ ?_, fun H β hβ ↦ ?_⟩
    · obtain ⟨f, hf, hu⟩ := H (fun k ↦ β (nerveEquiv k)) fun {k k'} e ↦
        (congrArg (· ≫ β (nerveEquiv k')) (he e (nerve.homEquiv e).le)).trans
          (hβ _ _ (nerve.homEquiv e).le)
      exact ⟨f, fun a ↦ hf (nerveEquiv.symm a), fun g hg ↦ hu g fun k ↦ hg (nerveEquiv k)⟩
    · obtain ⟨f, hf, hu⟩ := H (fun a ↦ β (nerveEquiv.symm a)) fun a a' h ↦
        (congrArg (· ≫ β (nerveEquiv.symm a')) (he (nerve.edgeMk (homOfLE h)) h)).symm.trans
          (hβ (nerve.edgeMk (homOfLE h)))
      refine ⟨f, fun k ↦ ?_, fun g hg ↦ hu g fun a ↦ hg (nerveEquiv.symm a)⟩
      obtain ⟨a, rfl⟩ := nerveEquiv.symm.surjective k
      exact hf a

end Over

end SSet
