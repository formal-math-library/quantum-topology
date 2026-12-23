/-
Rules for maps into the mapping path space of a map of simplicial sets.
-/
import Canon.Lemmas.InfinityCat.CommaCylinder
import Canon.Published3.SimplicialSet.MappingPathSpace

/-!
# Maps into the mapping path space

A map into the mapping path space of `f : X ⟶ Y` is the same as a map to `X` together with a
cylinder in `Y` that starts at its image.

## Main results

* `Published3.MappingPathSpace.hom_ext`: a map into the mapping path space is determined by its
  starts and its cylinder.
* `Published3.MappingPathSpace.ofCylinder_start`, `Published3.MappingPathSpace.ofCylinder_finish`,
  `Published3.MappingPathSpace.commaCylinder_ofCylinder`: the map given by a cylinder.
* `Published3.MappingPathSpace.constPath`: the map of constant paths.
* `Published3.MappingPathSpace.exists_vertex`: a vertex `x` and an edge out of `f x` are a vertex.
* `Published3.MappingPathSpace.map_id`, `Published3.MappingPathSpace.map_comp`: induced maps form a
  functor.
-/

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonoidalClosed Simplicial SSet
open Opposite Published2

namespace Published3.MappingPathSpace

variable {V W X Y X' Y' X'' Y'' : SSet.{u}} {f : X ⟶ Y}

/-- The cylinder of a map into the mapping path space starts at the image of the starts. -/
theorem ι₀_cylinder (g : W ⟶ comma f (𝟙 Y)) : ι₀ ≫ commaCylinder g = g ≫ start f ≫ f := by
  rw [ι₀_commaCylinder, start, CommaObject.source, Category.assoc]

/-- The cylinder of a map into the mapping path space ends at the ends. -/
theorem ι₁_cylinder (g : W ⟶ comma f (𝟙 Y)) : ι₁ ≫ commaCylinder g = g ≫ finish f := by
  rw [ι₁_commaCylinder, finish, CommaObject.target, Category.comp_id]

/-- A map into the mapping path space is determined by its starts and its cylinder. -/
theorem hom_ext {g h : W ⟶ comma f (𝟙 Y)} (hs : g ≫ start f = h ≫ start f)
    (hc : commaCylinder g = commaCylinder h) : g = h := by
  refine comma_hom_ext hc (CartesianMonoidalCategory.hom_ext _ _ ?_ ?_)
  · exact (Category.assoc _ _ _).trans (hs.trans (Category.assoc _ _ _).symm)
  · have h₁ := congrArg (ι₁ ≫ ·) hc
    simp only [ι₁_cylinder] at h₁
    exact (Category.assoc _ _ _).trans (h₁.trans (Category.assoc _ _ _).symm)

/-- The map given by `x` and a cylinder has `x` as starts. -/
theorem ofCylinder_start (x : W ⟶ X) (h : W ⊗ Δ[1] ⟶ Y) (h₀ : ι₀ ≫ h = x ≫ f) :
    ofCylinder x h h₀ ≫ start f = x :=
  (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ fst X Y) (pullback.lift_snd _ _ _)).trans
    (lift_fst _ _))

/-- The map given by a cylinder has the end of the cylinder as ends. -/
theorem ofCylinder_finish (x : W ⟶ X) (h : W ⊗ Δ[1] ⟶ Y) (h₀ : ι₀ ≫ h = x ≫ f) :
    ofCylinder x h h₀ ≫ finish f = ι₁ ≫ h :=
  (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ snd X Y) (pullback.lift_snd _ _ _)).trans
    (lift_snd _ _))

/-- The map given by a cylinder has this cylinder. -/
theorem commaCylinder_ofCylinder (x : W ⟶ X) (h : W ⊗ Δ[1] ⟶ Y) (h₀ : ι₀ ≫ h = x ≫ f) :
    commaCylinder (ofCylinder x h h₀) = h :=
  (congrArg (lift (snd W Δ[1]) (fst W Δ[1]) ≫ ·)
    ((congrArg uncurry (pullback.lift_fst _ _ _)).trans (uncurry_curry _))).trans
      ((Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ h) (lift_snd_fst_comp_lift_snd_fst_eq_id _ _)).trans (Category.id_comp h)))

/-- Every cylinder of a map is the cylinder of the identity, restricted. -/
theorem commaCylinder_eq (g : W ⟶ comma f (𝟙 Y)) :
    commaCylinder g = g ▷ Δ[1] ≫ commaCylinder (𝟙 (comma f (𝟙 Y))) :=
  (congrArg commaCylinder (Category.comp_id g).symm).trans (commaCylinder_comp _ _)

/-- The map of constant paths into the mapping path space of `f`. -/
noncomputable def constPath (f : X ⟶ Y) : X ⟶ comma f (𝟙 Y) :=
  ofCylinder (𝟙 X) (fst X Δ[1] ≫ f) (by rw [ι₀_fst_assoc, Category.id_comp])

/-- The constant path at `x` starts at `x`. -/
theorem constPath_start (f : X ⟶ Y) : constPath f ≫ start f = 𝟙 X :=
  ofCylinder_start _ _ _

/-- The constant path at `x` ends at `f x`. -/
theorem constPath_finish (f : X ⟶ Y) : constPath f ≫ finish f = f :=
  (ofCylinder_finish _ _ _).trans (by rw [ι₁_fst_assoc])

/-- The cylinder of the constant paths is constant. -/
theorem commaCylinder_constPath (f : X ⟶ Y) : commaCylinder (constPath f) = fst X Δ[1] ≫ f :=
  commaCylinder_ofCylinder _ _ _

/-- The ends of an edge are its values at the vertices of `Δ[1]`. -/
theorem δ_yonedaEquiv (p : Δ[1] ⟶ Y) :
    Y.δ 1 (yonedaEquiv p) = yonedaEquiv (const (stdSimplex.obj₀Equiv.symm 0) ≫ p : Δ[0] ⟶ Y) ∧
      Y.δ 0 (yonedaEquiv p) = yonedaEquiv (const (stdSimplex.obj₀Equiv.symm 1) ≫ p : Δ[0] ⟶ Y) := by
  rw [← stdSimplex.δ_one_eq_const, ← stdSimplex.δ_zero_eq_const]
  exact ⟨yonedaEquiv_naturality _ _, yonedaEquiv_naturality _ _⟩

/-- A vertex `x` and an edge out of `f x` are a vertex of the mapping path space. -/
theorem exists_vertex (f : X ⟶ Y) (x : X _⦋0⦌) (e : Y _⦋1⦌) (hx : Y.δ 1 e = f.app _ x) :
    ∃ v, (start f).app (op ⦋0⦌) v = x ∧ (finish f).app (op ⦋0⦌) v = Y.δ 0 e := by
  obtain ⟨p, rfl⟩ := yonedaEquiv.surjective e
  have hx' : yonedaEquiv ((const x : Δ[0] ⟶ X) ≫ f) = f.app _ x := by
    rw [yonedaEquiv_comp, yonedaEquiv_const]
  have h₀ : ι₀ ≫ snd Δ[0] Δ[1] ≫ p = const x ≫ f := by
    refine yonedaEquiv.injective (Eq.trans ?_ hx'.symm)
    exact (δ_yonedaEquiv p).1.symm.trans hx
  let g : Δ[0] ⟶ comma f (𝟙 Y) := ofCylinder (const x) (snd Δ[0] Δ[1] ≫ p) h₀
  have hs : g ≫ start f = const x := ofCylinder_start _ _ h₀
  have hg : g ≫ finish f = ι₁ ≫ snd Δ[0] Δ[1] ≫ p := ofCylinder_finish _ _ h₀
  refine ⟨yonedaEquiv g, (yonedaEquiv_comp g (start f)).symm.trans ?_,
    (yonedaEquiv_comp g (finish f)).symm.trans ?_⟩
  · rw [hs, yonedaEquiv_const]
  · rw [hg]
    exact (δ_yonedaEquiv p).2.symm

section map

variable {f' : X' ⟶ Y'} {f'' : X'' ⟶ Y''} (a : X ⟶ X') (b : Y ⟶ Y') (h : f ≫ b = a ≫ f')

/-- The induced map respects starts. -/
theorem map_start : map a b h ≫ start f' = start f ≫ a := by
  have e : map a b h ≫ comma.toProd f' (𝟙 Y') = comma.toProd f (𝟙 Y) ≫ (a ⊗ₘ b) :=
    pullback.lift_snd _ _ _
  rw [start, start, CommaObject.source, CommaObject.source, reassoc_of% e, tensorHom_fst,
    Category.assoc]

/-- The induced map sends cylinders to their images. -/
theorem commaCylinder_comp_map (g : W ⟶ comma f (𝟙 Y)) :
    commaCylinder (g ≫ map a b h) = commaCylinder g ≫ b := by
  have e : (g ≫ map a b h) ≫ comma.toArrow f' (𝟙 Y') =
      (g ≫ comma.toArrow f (𝟙 Y)) ≫ (ihom Δ[1]).map b :=
    (Category.assoc _ _ _).trans ((congrArg (g ≫ ·) (pullback.lift_fst _ _ _)).trans
      (Category.assoc _ _ _).symm)
  exact (congrArg (lift (snd W Δ[1]) (fst W Δ[1]) ≫ uncurry ·) e).trans
    ((congrArg (lift (snd W Δ[1]) (fst W Δ[1]) ≫ ·) (uncurry_natural_right _ _)).trans
      (Category.assoc _ _ _).symm)

/-- The induced map respects ends. -/
theorem map_finish : map a b h ≫ finish f' = finish f ≫ b := by
  have e := congrArg (ι₁ ≫ ·) (commaCylinder_comp_map a b h (𝟙 _))
  simp only [ι₁_cylinder, Category.id_comp, ← Category.assoc] at e
  exact e

/-- The identity square induces the identity. -/
theorem map_id (h : f ≫ 𝟙 Y = 𝟙 X ≫ f) : map (𝟙 X) (𝟙 Y) h = 𝟙 _ := by
  refine hom_ext ?_ ?_
  · rw [map_start, Category.comp_id, Category.id_comp]
  · have e := commaCylinder_comp_map (𝟙 X) (𝟙 Y) h (𝟙 _)
    rwa [Category.id_comp, Category.comp_id] at e

/-- Two squares next to each other induce the composite. -/
theorem map_comp (a' : X' ⟶ X'') (b' : Y' ⟶ Y'') (h' : f' ≫ b' = a' ≫ f'')
    (h'' : f ≫ b ≫ b' = (a ≫ a') ≫ f'') :
    map a b h ≫ map a' b' h' = map (a ≫ a') (b ≫ b') h'' := by
  refine hom_ext ?_ ?_
  · rw [Category.assoc, map_start, reassoc_of% (map_start a b h), map_start]
  · have e := commaCylinder_comp_map (a ≫ a') (b ≫ b') h'' (𝟙 _)
    have e' := commaCylinder_comp_map a b h (𝟙 _)
    rw [Category.id_comp] at e e'
    rw [commaCylinder_comp_map, e, e', Category.assoc]

/-- The induced map sends constant paths to constant paths. -/
theorem constPath_map : constPath f ≫ map a b h = a ≫ constPath f' := by
  refine hom_ext ?_ ?_
  · rw [Category.assoc, map_start, reassoc_of% (constPath_start f), Category.assoc,
      constPath_start, Category.comp_id]
  · rw [commaCylinder_comp_map, commaCylinder_constPath, commaCylinder_comp, Category.assoc, h,
      commaCylinder_constPath, whiskerRight_fst_assoc]

end map

end Published3.MappingPathSpace
