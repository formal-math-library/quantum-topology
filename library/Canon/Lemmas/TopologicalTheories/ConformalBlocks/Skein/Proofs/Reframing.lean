/-
Changing the framing vectors of decorated surfaces in a graph functor.
-/
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Skein.Proofs.HandleTransport
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Skein.Proofs.Union

/-!
# Other framing vectors

Turaev's construction decorates a marked surface with tangent vectors which span the rays of its
points, and any vectors will do.  The cylinder of the identity between the decorated surfaces for
two choices acts as an isomorphism which carries the maps of morphisms and the products of
disjoint unions for the one choice to those for the other.

## Main results

* `FarTopology.ConformalBlocks.exists_isReframing`,
  `FarTopology.ConformalBlocks.IsReframing.isIso_map`: the cylinders of the identity and their maps.
* `FarTopology.ConformalBlocks.IsReframing.comp_eq_comp`: morphisms.
* `FarTopology.ConformalBlocks.IsReframing.tensorHom_comp_eq`: disjoint unions.
-/

open AlgebraicTopology BordismB BordismB.MarkedSurface CategoryTheory DGGPR MonoidalCategory Set
open DefectTQFT.MappingCylinder
open scoped Manifold ContDiff

noncomputable section

universe u

namespace DefectTQFT.MappingCylinder

variable {k : Type} [Field k] {C : Type u} [Category.{0} C] [MonoidalCategory C]
  [RightRigidCategory C] {obj : DecoratedSurface C → ModuleCat.{0} k}
  {map : ∀ {S T : DecoratedSurface C}, DecoratedCobordism S T → (obj S ⟶ obj T)}
  {μ : ∀ S T : DecoratedSurface C, obj S ⊗ obj T ≅ obj (S.sum T)}
  {ε : 𝟙_ (ModuleCat.{0} k) ≅ obj DecoratedSurface.empty}
  (hZ : IsGraphFunctor obj map μ ε) {R S T : DecoratedSurface C}
  {f : R.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ S.surface.carrier}
  {h : S.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ T.surface.carrier}
  {A : DecoratedCobordism R S} {B : DecoratedCobordism S T} {Y : DecoratedCobordism R T}

include hZ

/-- Cylinders compose without a correction when the second diffeomorphism carries the Lagrangian
subspace. -/
theorem map_comp_eq_map_of_map_lagrangian
    (hf : R.surface.orientation.Preserves S.surface.orientation f)
    (hh : S.surface.orientation.Preserves T.surface.orientation h)
    (hA : (reweight A 0).IsMappingCylinder f) (hB : (reweight B 0).IsMappingCylinder h)
    (hY : (reweight Y 0).IsMappingCylinder (f.trans h))
    (hL : T.lagrangian.map (singularCohomologyB.map ℝ ℝ 1 ⟨h, h.continuous⟩) = S.lagrangian)
    (hw : Y.weight = A.weight + B.weight) : map A ≫ map B = map Y := by
  obtain ⟨β, hβ, hLag⟩ := S.isLagrangian
  refine map_comp_eq_map_of_weight_eq hZ hf hh hA hB hY hβ ?_
  rw [hL, LinearMap.BilinForm.maslovIndexB_eq_zero_of_isotropic_right β _ hLag.1, hw, sub_zero]

/-- Cylinders compose without a correction when the first diffeomorphism carries the Lagrangian
subspace. -/
theorem map_comp_eq_map_of_comap_lagrangian
    (hf : R.surface.orientation.Preserves S.surface.orientation f)
    (hh : S.surface.orientation.Preserves T.surface.orientation h)
    (hA : (reweight A 0).IsMappingCylinder f) (hB : (reweight B 0).IsMappingCylinder h)
    (hY : (reweight Y 0).IsMappingCylinder (f.trans h))
    (hL : R.lagrangian.comap (singularCohomologyB.map ℝ ℝ 1 ⟨f, f.continuous⟩) = S.lagrangian)
    (hw : Y.weight = A.weight + B.weight) : map A ≫ map B = map Y := by
  obtain ⟨β, hβ, hLag⟩ := S.isLagrangian
  refine map_comp_eq_map_of_weight_eq hZ hf hh hA hB hY hβ ?_
  rw [LinearMap.BilinForm.maslovIndexB_eq_zero_of_forall_mem β hLag.1 fun x hx y _ _ => hL.le hx,
    hw, sub_zero]

end DefectTQFT.MappingCylinder

namespace FarTopology.ConformalBlocks

variable {C : Type u} [Category.{0} C] [MonoidalCategory C] [RightRigidCategory C] {Λ : Type}
  {δ δ' : ∀ S, SurfaceDecoration S} {col : Λ → C} {X Y : Labeled Λ}

/-- `U` is a cylinder of the identity between the decorated surfaces of a labelled marked surface
for the framing vectors `δ` and `δ'`. -/
def IsReframing (U : DecoratedCobordism (decorationOf δ col X) (decorationOf δ' col X)) : Prop :=
  U.IsMappingCylinder (Diffeomorph.refl (𝓡 2) X.toMarkedSurface.surface.carrier ∞)

/-- The decorated surfaces for two choices of framing vectors have the same rays. -/
theorem sameRays_reframe (δ δ' : ∀ S, SurfaceDecoration S) (col : Λ → C) (X : Labeled Λ) :
    SameRays (decorationOf δ col X).marks (decorationOf δ' col X).marks := by
  have h := sameRays_decorate (δ := δ X.toMarkedSurface) (δ₂ := δ' X.toMarkedSurface)
    (col := fun p => col (X.label p)) (col₂ := fun p => col (X.label p)) (K := univ) (K₂ := univ)
    ⟨Diffeomorph.refl _ _ _, Morphism.isMarkedDiffeo_refl _⟩ (fun _ => rfl) fun _ => Iff.rfl
  exact (congrArg (SameRays · _)
    ((image_congr fun p _ => MarkedPoint.map_refl p).trans (image_id' _))).mp h

/-- The framing vectors may be changed. -/
theorem exists_isReframing (δ δ' : ∀ S, SurfaceDecoration S) (col : Λ → C) (X : Labeled Λ) :
    ∃ U : DecoratedCobordism (decorationOf δ col X) (decorationOf δ' col X), IsReframing U :=
  exists_cylinder_of_preserves (S := decorationOf δ col X) (T := decorationOf δ' col X) _
    (Manifold.Orientation.Preserves.id _) (sameRays_reframe δ δ' col X).map_refl

variable {k : Type} [Field k] {obj : DecoratedSurface C → ModuleCat.{0} k}
  {map : ∀ {S T : DecoratedSurface C}, DecoratedCobordism S T → (obj S ⟶ obj T)}
  {μ : ∀ S T : DecoratedSurface C, obj S ⊗ obj T ≅ obj (S.sum T)}
  {ε : 𝟙_ (ModuleCat.{0} k) ≅ obj DecoratedSurface.empty}
  (hZ : IsGraphFunctor obj map μ ε)

include hZ

/-- A change of the framing vectors and the change back cancel. -/
theorem IsReframing.comp_eq_id
    {U : DecoratedCobordism (decorationOf δ col X) (decorationOf δ' col X)}
    {U' : DecoratedCobordism (decorationOf δ' col X) (decorationOf δ col X)}
    (hU : IsReframing U) (hU' : IsReframing U') :
    map U ≫ map U' = 𝟙 (obj (decorationOf δ col X)) := by
  obtain ⟨I, hI, e⟩ := comp_of_sameRays (S := decorationOf δ' col X) (T := decorationOf δ col X)
    (Manifold.Orientation.Preserves.id _) (comap_map_refl _)
    (sameRays_reframe δ' δ col X).map_refl hZ ⟨U, hU, rfl⟩ ⟨U', hU', rfl⟩
  exact e.symm.trans (hZ.map_id _ I hI)

/-- **A change of the framing vectors acts as an isomorphism.** -/
theorem IsReframing.isIso_map
    {U : DecoratedCobordism (decorationOf δ col X) (decorationOf δ' col X)}
    (hU : IsReframing U) : IsIso (map U) :=
  let ⟨_, hU'⟩ := exists_isReframing δ' δ col X
  ⟨_, hU.comp_eq_id hZ hU', hU'.comp_eq_id hZ hU⟩

/-- **Morphisms.**  The cylinders of a morphism commute with changes of the framing vectors. -/
theorem IsReframing.comp_eq_comp {f : X ⟶ Y}
    {M : DecoratedCobordism (decorationOf δ col X) (decorationOf δ col Y)}
    {M' : DecoratedCobordism (decorationOf δ' col X) (decorationOf δ' col Y)}
    (hM : IsMorphismCobordism δ col f M) (hM' : IsMorphismCobordism δ' col f M')
    {U : DecoratedCobordism (decorationOf δ col X) (decorationOf δ' col X)}
    {U' : DecoratedCobordism (decorationOf δ col Y) (decorationOf δ' col Y)}
    (hU : IsReframing U) (hU' : IsReframing U') : map M ≫ map U' = map U ≫ map M' := by
  obtain ⟨hw, h, hh, hcyl⟩ := hM
  obtain ⟨hw', h', hh', hcyl'⟩ := hM'
  replace hcyl' : DecoratedCobordism.IsMappingCylinder h.1 (reweight M' 0) :=
    Skein.isMappingCylinder_of_isotopic (Morphism.mk_eq_mk_iff.1 (hh'.trans hh.symm)) hcyl'
  obtain ⟨Q, hQ⟩ := exists_cylinder_of_preserves (S := decorationOf δ col X)
    (T := decorationOf δ' col Y) h.1 h.2.1
    ((sameRays_of_isMappingCylinder hcyl).trans (sameRays_reframe δ δ' col Y))
  have hQ₀ : DecoratedCobordism.IsMappingCylinder h.1 (reweight (reweight Q M.weight) 0) := by
    obtain ⟨ψ, hψ, hfig, -⟩ := hQ
    exact ⟨ψ, hψ, hfig, rfl⟩
  obtain ⟨ψ, hψ, hfig, hwU⟩ := hU
  obtain ⟨ψ', hψ', hfig', hwU'⟩ := hU'
  have hl : map M ≫ map U' = map (reweight Q M.weight) := by
    refine map_comp_eq_map_of_map_lagrangian hZ (R := decorationOf δ col X)
      (S := decorationOf δ col Y) (T := decorationOf δ' col Y) (f := h.1)
      (h := Diffeomorph.refl _ _ _) h.2.1 (Manifold.Orientation.Preserves.id _) hcyl
      ⟨ψ', hψ', hfig', rfl⟩ hQ₀ ?_ ?_
    · show (decorationOf δ' col Y).lagrangian.map
        (singularCohomologyB.map ℝ ℝ 1 (ContinuousMap.id _)) = _
      rw [singularCohomologyB.map_id, Submodule.map_id]
      rfl
    · exact ((congrArg (M.weight + ·) hwU').trans (add_zero _)).symm
  have hr : map U ≫ map M' = map (reweight Q M.weight) := by
    refine map_comp_eq_map_of_comap_lagrangian hZ (R := decorationOf δ col X)
      (S := decorationOf δ' col X) (T := decorationOf δ' col Y) (f := Diffeomorph.refl _ _ _)
      (h := h.1) (Manifold.Orientation.Preserves.id _) h.2.1 ⟨ψ, hψ, hfig, rfl⟩ hcyl' hQ₀
      (comap_map_refl _) ?_
    exact hw.trans (hw'.symm.trans ((congrArg (· + M'.weight) hwU).trans (zero_add _)).symm)
  rw [hl, hr]

/-- **Disjoint unions.**  The products of disjoint unions commute with changes of the framing
vectors. -/
theorem IsReframing.tensorHom_comp_eq
    {A : DecoratedCobordism (decorationOf δ col X) (decorationOf δ' col X)}
    {B : DecoratedCobordism (decorationOf δ col Y) (decorationOf δ' col Y)}
    {P : DecoratedCobordism (decorationOf δ col (X.sum Y)) (decorationOf δ' col (X.sum Y))}
    (hA : IsReframing A) (hB : IsReframing B) (hP : IsReframing P)
    {U : DecoratedCobordism ((decorationOf δ col X).sum (decorationOf δ col Y))
      (decorationOf δ col (X.sum Y))}
    {U' : DecoratedCobordism ((decorationOf δ' col X).sum (decorationOf δ' col Y))
      (decorationOf δ' col (X.sum Y))}
    (hU : U.IsMappingCylinder (Diffeomorph.refl _ (X.sum Y).toMarkedSurface.surface.carrier _))
    (hU' : U'.IsMappingCylinder
      (Diffeomorph.refl _ (X.sum Y).toMarkedSurface.surface.carrier _)) :
    (map A ⊗ₘ map B) ≫ (μ _ _).hom ≫ map U' = (μ _ _).hom ≫ map U ≫ map P := by
  have r₁ : SameRays ((decorationOf δ col X).sum (decorationOf δ col Y)).marks
      ((decorationOf δ' col X).sum (decorationOf δ' col Y)).marks :=
    (sameRays_reframe δ δ' col X).sum (sameRays_reframe δ δ' col Y)
  have r₂ := sameRays_sum_decorationOf (δ := δ') (col := col) X Y
  have r₃ := sameRays_reframe δ δ' col (X.sum Y)
  have L : ∀ δ : ∀ S, SurfaceDecoration S,
      ((decorationOf δ col X).sum (decorationOf δ col Y)).lagrangian =
        (decorationOf δ col (X.sum Y)).lagrangian := fun δ => (lagrangian_decorationOf_sum X Y).symm
  obtain ⟨V, hV⟩ := exists_cylinder_of_preserves (S := (decorationOf δ col X).sum
    (decorationOf δ col Y)) (T := (decorationOf δ' col X).sum (decorationOf δ' col Y))
    (Diffeomorph.refl _ _ _) (Manifold.Orientation.Preserves.id _) r₁.map_refl
  have hV' : A.IsDisjointUnion B V :=
    DecoratedCobordism.IsMappingCylinder.isDisjointUnion hA hB
      ((sumCongr_refl_refl X.toMarkedSurface.surface Y.toMarkedSurface.surface).symm ▸ hV)
  rw [← Category.assoc, hZ.μ_natural A B V hV', Category.assoc]
  congr 1
  obtain ⟨Q, hQ, hl⟩ := comp_of_sameRays
    (R := (decorationOf δ col X).sum (decorationOf δ col Y))
    (S := (decorationOf δ' col X).sum (decorationOf δ' col Y))
    (T := decorationOf δ' col (X.sum Y)) (Manifold.Orientation.Preserves.id _)
    ((comap_map_refl _).trans (L δ')) r₂.map_refl hZ ⟨V, hV, rfl⟩ ⟨U', hU', rfl⟩
  obtain ⟨Q', hQ', hr⟩ := comp_of_sameRays
    (R := (decorationOf δ col X).sum (decorationOf δ col Y))
    (S := decorationOf δ col (X.sum Y)) (T := decorationOf δ' col (X.sum Y))
    (Manifold.Orientation.Preserves.id _) (comap_map_refl _) r₃.map_refl hZ ⟨U, hU, rfl⟩
    ⟨P, hP, rfl⟩
  rw [← hl, ← hr]
  obtain ⟨ψ, hψ, hfig, hw⟩ := hQ
  obtain ⟨ψ', hψ', hfig', hw'⟩ := hQ'
  exact map_eq_map_of_weight_eq hZ ⟨ψ, hψ, hfig, rfl⟩ ⟨ψ', hψ', hfig', rfl⟩ (hw.trans hw'.symm)

end FarTopology.ConformalBlocks

end
