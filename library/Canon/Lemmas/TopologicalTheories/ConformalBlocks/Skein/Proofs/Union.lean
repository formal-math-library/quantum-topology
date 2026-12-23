/-
The cylinders which identify decorated surfaces of disjoint unions of labelled marked surfaces.
-/
import Canon.Lemmas.DGGPR.LawsHold.UnionCylinder
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Skein.Proofs.MorphismCylinder
import Canon.Lemmas.LinearAlgebra.MaslovVanishing

/-!
# Disjoint unions in a graph functor

The decorated surface of a disjoint union of labelled marked surfaces is the disjoint union of
the decorated surfaces up to positive factors of the framings.  The cylinder of the identity
between the two gives an isomorphism of spaces which is natural in the morphisms and respects the
associativity.

## Main results

* `FarTopology.ConformalBlocks.exists_unionCylinder`: the cylinder of the identity.
* `FarTopology.ConformalBlocks.isIso_map_unionCylinder`: it acts as an isomorphism.
* `FarTopology.ConformalBlocks.map_unionCylinder_natural`: naturality.
* `FarTopology.ConformalBlocks.map_unionCylinder_assoc`: associativity.
-/

open AlgebraicTopology BordismB BordismB.MarkedSurface CategoryTheory DGGPR MonoidalCategory Set
open DefectTQFT.MappingCylinder
open DefectTQFT (IsCylinderOperator)
open scoped Manifold ContDiff

noncomputable section

universe u

namespace DefectTQFT.MappingCylinder

variable {C : Type u} {F F' : ClosedOrientedManifold 2}

/-- Having the same rays is transitive. -/
theorem SameRays.trans {s t r : Set (MarkedPoint C F)} (h : SameRays s t) (h' : SameRays t r) :
    SameRays s r := by
  have key : ∀ {a b c : Set (MarkedPoint C F)}, RaysInto a b → RaysInto b c → RaysInto a c := by
    intro a b c hab hbc p hp
    obtain ⟨q, hq, hpt, hpos, hcol, d, hd, hv⟩ := hab p hp
    obtain ⟨o, ho, hpt', hpos', hcol', e, he, hv'⟩ := hbc q hq
    exact ⟨o, ho, hpt'.trans hpt, hpos'.trans hpos, hcol'.trans hcol, e * d, mul_pos he hd,
      hv'.trans ((congrArg (e • ·) hv).trans (smul_smul e d _))⟩
  exact ⟨key h.1 h'.1, key h'.2 h.2⟩

/-- Having the same rays is reflexive. -/
theorem SameRays.refl (s : Set (MarkedPoint C F)) : SameRays s s :=
  ⟨fun p hp => ⟨p, hp, rfl, rfl, rfl, 1, one_pos, (one_smul ℝ _).symm⟩,
    fun p hp => ⟨p, hp, rfl, rfl, rfl, 1, one_pos, (one_smul ℝ _).symm⟩⟩

/-- The identity carries marked points with the same rays. -/
theorem SameRays.map_refl {s t : Set (MarkedPoint C F)} (h : SameRays s t) :
    SameRays (MarkedPoint.map (Diffeomorph.refl (𝓡 2) F.carrier ∞) '' s) t := by
  rwa [image_congr fun p _ => MarkedPoint.map_refl p, image_id']

/-- Disjoint unions of marked points with the same rays. -/
theorem SameRays.sum {s t : Set (MarkedPoint C F)} {s' t' : Set (MarkedPoint C F')}
    (h : SameRays s t) (h' : SameRays s' t') :
    SameRays (MarkedPoint.inl '' s ∪ MarkedPoint.inr '' s' : Set (MarkedPoint C (F.sum F')))
      (MarkedPoint.inl '' t ∪ MarkedPoint.inr '' t') := by
  have key : ∀ {a b : Set (MarkedPoint C F)} {a' b' : Set (MarkedPoint C F')},
      RaysInto a b → RaysInto a' b' →
        RaysInto (MarkedPoint.inl '' a ∪ MarkedPoint.inr '' a' : Set (MarkedPoint C (F.sum F')))
          (MarkedPoint.inl '' b ∪ MarkedPoint.inr '' b') := by
    rintro a b a' b' hab hab' _ (⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩)
    · obtain ⟨q, hq, hpt, hpos, hcol, hv⟩ := hab p hp
      exact ⟨q.inl, Or.inl ⟨q, hq, rfl⟩, congrArg Sum.inl hpt, hpos, hcol, hv⟩
    · obtain ⟨q, hq, hpt, hpos, hcol, hv⟩ := hab' p hp
      exact ⟨q.inr, Or.inr ⟨q, hq, rfl⟩, congrArg Sum.inr hpt, hpos, hcol, hv⟩
  exact ⟨key h.1 h'.1, key h.2 h'.2⟩

/-- The identity of a disjoint union is the disjoint union of the identities. -/
theorem sumCongr_refl_refl (F F' : ClosedOrientedManifold 2) :
    ClosedOrientedManifold.sumCongr (Diffeomorph.refl (𝓡 2) F.carrier ∞)
      (Diffeomorph.refl (𝓡 2) F'.carrier ∞) = Diffeomorph.refl (𝓡 2) (F.sum F').carrier ∞ :=
  Diffeomorph.ext (by rintro (a | a) <;> rfl)

/-- The pull-back along the identity keeps every subspace. -/
theorem comap_map_refl (L : Submodule ℝ (singularCohomologyB ℝ F.carrier ℝ 1)) :
    L.comap (singularCohomologyB.map ℝ ℝ 1 ⟨Diffeomorph.refl (𝓡 2) F.carrier ∞,
      (Diffeomorph.refl (𝓡 2) F.carrier ∞).continuous⟩) = L := by
  show L.comap (singularCohomologyB.map ℝ ℝ 1 (ContinuousMap.id _)) = L
  rw [singularCohomologyB.map_id, Submodule.comap_id]

end DefectTQFT.MappingCylinder

namespace FarTopology.ConformalBlocks

variable {C : Type u} [Category.{0} C] [MonoidalCategory C] [RightRigidCategory C] {Λ : Type}
  {δ : ∀ S, SurfaceDecoration S} {col : Λ → C} {X X' Y Y' : Labeled Λ}

omit [Category.{0} C] [MonoidalCategory C] [RightRigidCategory C] in
/-- The decorated surface of a disjoint union has the rays of the disjoint union of the decorated
surfaces. -/
theorem sameRays_sum_decorationOf (X Y : Labeled Λ) :
    SameRays ((decorationOf δ col X).sum (decorationOf δ col Y)).marks
      (decorationOf δ col (X.sum Y)).marks := by
  have keyl : ∀ (a : X.toMarkedSurface.surface.carrier) (ha : a ∈ X.toMarkedSurface.points)
      (h : Sum.inl a ∈ (X.sum Y).toMarkedSurface.points), ∃ c : ℝ, 0 < c ∧
      ((δ (X.sum Y).toMarkedSurface ⟨Sum.inl a, h⟩).1 : EuclideanSpace ℝ (Fin 2)) =
        c • (δ X.toMarkedSurface ⟨a, ha⟩).1 := fun a ha h => by
    obtain ⟨hv, e⟩ := (δ (X.sum Y).toMarkedSurface ⟨Sum.inl a, h⟩).2
    obtain ⟨hw, e'⟩ := (δ X.toMarkedSurface ⟨a, ha⟩).2
    exact exists_pos_smul_of_ray_eq hv hw (e.trans e'.symm)
  have keyr : ∀ (b : Y.toMarkedSurface.surface.carrier) (hb : b ∈ Y.toMarkedSurface.points)
      (h : Sum.inr b ∈ (X.sum Y).toMarkedSurface.points), ∃ c : ℝ, 0 < c ∧
      ((δ (X.sum Y).toMarkedSurface ⟨Sum.inr b, h⟩).1 : EuclideanSpace ℝ (Fin 2)) =
        c • (δ Y.toMarkedSurface ⟨b, hb⟩).1 := fun b hb h => by
    obtain ⟨hv, e⟩ := (δ (X.sum Y).toMarkedSurface ⟨Sum.inr b, h⟩).2
    obtain ⟨hw, e'⟩ := (δ Y.toMarkedSurface ⟨b, hb⟩).2
    exact exists_pos_smul_of_ray_eq hv hw (e.trans e'.symm)
  refine ⟨?_, ?_⟩
  · rintro _ (⟨_, ⟨⟨a, ha⟩, -, rfl⟩, rfl⟩ | ⟨_, ⟨⟨b, hb⟩, -, rfl⟩, rfl⟩)
    · obtain ⟨c, hc, e⟩ := keyl a ha (Finset.inl_mem_disjSum.2 ha)
      exact ⟨_, ⟨⟨Sum.inl a, Finset.inl_mem_disjSum.2 ha⟩, mem_univ _, rfl⟩, rfl, rfl, rfl,
        c, hc, e⟩
    · obtain ⟨c, hc, e⟩ := keyr b hb (Finset.inr_mem_disjSum.2 hb)
      exact ⟨_, ⟨⟨Sum.inr b, Finset.inr_mem_disjSum.2 hb⟩, mem_univ _, rfl⟩, rfl, rfl, rfl,
        c, hc, e⟩
  · rintro _ ⟨⟨a | b, h⟩, -, rfl⟩
    · obtain ⟨c, hc, e⟩ := keyl a (Finset.inl_mem_disjSum.1 h) h
      exact ⟨_, Or.inl ⟨_, ⟨⟨a, Finset.inl_mem_disjSum.1 h⟩, mem_univ _, rfl⟩, rfl⟩, rfl, rfl, rfl,
        c⁻¹, inv_pos.2 hc, (inv_smul_smul₀ hc.ne' _).symm.trans (congrArg (c⁻¹ • ·) e.symm)⟩
    · obtain ⟨c, hc, e⟩ := keyr b (Finset.inr_mem_disjSum.1 h) h
      exact ⟨_, Or.inr ⟨_, ⟨⟨b, Finset.inr_mem_disjSum.1 h⟩, mem_univ _, rfl⟩, rfl⟩, rfl, rfl, rfl,
        c⁻¹, inv_pos.2 hc, (inv_smul_smul₀ hc.ne' _).symm.trans (congrArg (c⁻¹ • ·) e.symm)⟩

omit [Category.{0} C] [MonoidalCategory C] [RightRigidCategory C] in
/-- The decorated surface of a disjoint union has the direct sum of the Lagrangian subspaces. -/
theorem lagrangian_decorationOf_sum (X Y : Labeled Λ) :
    (decorationOf δ col (X.sum Y)).lagrangian =
      sumLagrangian (decorationOf δ col X).lagrangian (decorationOf δ col Y).lagrangian :=
  span_intClassMap_union X.toMarkedSurface Y.toMarkedSurface

/-- **The cylinder of the identity** from the disjoint union of the decorated surfaces to the
decorated surface of the disjoint union exists. -/
theorem exists_unionCylinder (X Y : Labeled Λ) :
    ∃ U : DecoratedCobordism ((decorationOf δ col X).sum (decorationOf δ col Y))
        (decorationOf δ col (X.sum Y)),
      U.IsMappingCylinder (Diffeomorph.refl _ (X.sum Y).toMarkedSurface.surface.carrier _) :=
  exists_cylinder_of_preserves (S := (decorationOf δ col X).sum (decorationOf δ col Y))
    (T := decorationOf δ col (X.sum Y)) _ (Manifold.Orientation.Preserves.id _)
    (sameRays_sum_decorationOf X Y).map_refl

variable {k : Type} [Field k] {obj : DecoratedSurface C → ModuleCat.{0} k}
  {map : ∀ {S T : DecoratedSurface C}, DecoratedCobordism S T → (obj S ⟶ obj T)}
  {μ : ∀ S T : DecoratedSurface C, obj S ⊗ obj T ≅ obj (S.sum T)}
  {ε : 𝟙_ (ModuleCat.{0} k) ≅ obj DecoratedSurface.empty}
  (hZ : IsGraphFunctor obj map μ ε)

include hZ

/-- **The cylinder of a disjoint union acts as an isomorphism.** -/
theorem isIso_map_unionCylinder
    {U : DecoratedCobordism ((decorationOf δ col X).sum (decorationOf δ col Y))
      (decorationOf δ col (X.sum Y))}
    (hU : U.IsMappingCylinder (Diffeomorph.refl _ (X.sum Y).toMarkedSurface.surface.carrier _)) :
    IsIso (map U) := by
  have hL : ((decorationOf δ col X).sum (decorationOf δ col Y)).lagrangian =
      (decorationOf δ col (X.sum Y)).lagrangian := (lagrangian_decorationOf_sum X Y).symm
  have hr := sameRays_sum_decorationOf (δ := δ) (col := col) X Y
  obtain ⟨U', hU'⟩ := exists_cylinder_of_preserves (S := decorationOf δ col (X.sum Y))
    (T := (decorationOf δ col X).sum (decorationOf δ col Y)) _
    (Manifold.Orientation.Preserves.id _) hr.symm.map_refl
  have l := comp_of_sameRays (S := decorationOf δ col (X.sum Y))
    (T := (decorationOf δ col X).sum (decorationOf δ col Y))
    (Manifold.Orientation.Preserves.id _) ((comap_map_refl _).trans hL.symm) hr.symm.map_refl hZ
    ⟨U, hU, rfl⟩ ⟨U', hU', rfl⟩
  have r := comp_of_sameRays (S := (decorationOf δ col X).sum (decorationOf δ col Y))
    (T := decorationOf δ col (X.sum Y))
    (Manifold.Orientation.Preserves.id _) ((comap_map_refl _).trans hL) hr.map_refl hZ
    ⟨U', hU', rfl⟩ ⟨U, hU, rfl⟩
  obtain ⟨I, hI, el⟩ := l
  obtain ⟨J, hJ, er⟩ := r
  exact ⟨⟨map U', el.symm.trans (hZ.map_id _ I hI), er.symm.trans (hZ.map_id _ J hJ)⟩⟩

/-- **Naturality.**  The cylinders of disjoint unions carry the product of the maps of two
morphisms to the map of their disjoint union. -/
theorem map_unionCylinder_natural {f : X ⟶ X'} {g : Y ⟶ Y'} {h : X.sum Y ⟶ X'.sum Y'}
    (hh : h.toMorphism = Morphism.sum f.toMorphism g.toMorphism)
    {M : DecoratedCobordism (decorationOf δ col X) (decorationOf δ col X')}
    {N : DecoratedCobordism (decorationOf δ col Y) (decorationOf δ col Y')}
    {P : DecoratedCobordism (decorationOf δ col (X.sum Y)) (decorationOf δ col (X'.sum Y'))}
    (hM : IsMorphismCobordism δ col f M) (hN : IsMorphismCobordism δ col g N)
    (hP : IsMorphismCobordism δ col h P)
    {U : DecoratedCobordism ((decorationOf δ col X).sum (decorationOf δ col Y))
      (decorationOf δ col (X.sum Y))}
    {U' : DecoratedCobordism ((decorationOf δ col X').sum (decorationOf δ col Y'))
      (decorationOf δ col (X'.sum Y'))}
    (hU : U.IsMappingCylinder (Diffeomorph.refl _ (X.sum Y).toMarkedSurface.surface.carrier _))
    (hU' : U'.IsMappingCylinder
      (Diffeomorph.refl _ (X'.sum Y').toMarkedSurface.surface.carrier _)) :
    (map M ⊗ₘ map N) ≫ (μ _ _).hom ≫ map U' = (μ _ _).hom ≫ map U ≫ map P := by
  obtain ⟨hwM, a, ha, hcylM⟩ := hM
  obtain ⟨hwN, b, hb, hcylN⟩ := hN
  obtain ⟨hwP, p, hp, hcylP⟩ := hP
  have hP₀ : DecoratedCobordism.IsMappingCylinder (a.sum b).1 (reweight P 0) := by
    refine Skein.isMappingCylinder_of_isotopic (Morphism.mk_eq_mk_iff.1 (hp.trans ?_)) hcylP
    rw [hh]
    show (Morphism.sum f.toMorphism g.toMorphism).isotopyClass = _
    simp only [Morphism.sum, ← ha, ← hb]
    rfl
  have hwP' : P.weight = M.weight + N.weight := by
    rw [hwP, hh, hwM, hwN]
    simp only [Morphism.sum]
    ring
  -- the disjoint union of the two cobordisms
  let e := (pushIso (S := decorationOf δ col X) (T := rayTarget (S := decorationOf δ col X)
      (decorationOf δ col X') a.1)
    a.1 a.2.1 rfl).sumCongr
      (pushIso (S := decorationOf δ col Y) (T := rayTarget (S := decorationOf δ col Y)
          (decorationOf δ col Y') b.1)
        b.1 b.2.1 rfl)
  have hr : SameRays (MarkedPoint.map (a.sum b).1 ''
      ((decorationOf δ col X).sum (decorationOf δ col Y)).marks)
      ((decorationOf δ col X').sum (decorationOf δ col Y')).marks :=
    (congrArg (SameRays · _) e.image_marks).mpr
      ((sameRays_of_isMappingCylinder hcylM).sum (sameRays_of_isMappingCylinder hcylN))
  obtain ⟨V, hV⟩ := exists_cylinder_of_preserves (S := (decorationOf δ col X).sum
    (decorationOf δ col Y)) (T := (decorationOf δ col X').sum (decorationOf δ col Y'))
    (a.sum b).1 (a.sum b).2.1 hr
  obtain ⟨Ψ, hΨ, hf₁, hf₂, -⟩ := hcylM.isDisjointUnion hcylN hV
  have hV' : M.IsDisjointUnion N (reweight V (M.weight + N.weight)) := ⟨Ψ, hΨ, hf₁, hf₂, rfl⟩
  rw [← Category.assoc, hZ.μ_natural M N _ hV', Category.assoc]
  congr 1
  -- both sides are the cylinder into the decorated surface of the disjoint union
  obtain ⟨Q, hQ⟩ := exists_cylinder_of_preserves
    (S := (decorationOf δ col X).sum (decorationOf δ col Y))
    (T := decorationOf δ col (X'.sum Y')) (a.sum b).1 (a.sum b).2.1
    (hr.trans (sameRays_sum_decorationOf X' Y'))
  obtain ⟨β', hβ', hLag'⟩ := ((decorationOf δ col X').sum (decorationOf δ col Y')).isLagrangian
  obtain ⟨β, hβ, hLag⟩ := (decorationOf δ col (X.sum Y)).isLagrangian
  have hV₀ : DecoratedCobordism.IsMappingCylinder (a.sum b).1
      (reweight (reweight V (M.weight + N.weight)) 0) := by
    obtain ⟨ψ, hψ, hfig, -⟩ := hV
    exact ⟨ψ, hψ, hfig, rfl⟩
  have hU₀ : DecoratedCobordism.IsMappingCylinder
      (Diffeomorph.refl _ (X.sum Y).toMarkedSurface.surface.carrier _) (reweight U 0) := by
    obtain ⟨ψ, hψ, hfig, -⟩ := hU
    exact ⟨ψ, hψ, hfig, rfl⟩
  have hU₀' : DecoratedCobordism.IsMappingCylinder
      (Diffeomorph.refl _ (X'.sum Y').toMarkedSurface.surface.carrier _) (reweight U' 0) := by
    obtain ⟨ψ, hψ, hfig, -⟩ := hU'
    exact ⟨ψ, hψ, hfig, rfl⟩
  have hQ₀ : DecoratedCobordism.IsMappingCylinder (a.sum b).1
      (reweight (reweight Q (M.weight + N.weight)) 0) := by
    obtain ⟨ψ, hψ, hfig, -⟩ := hQ
    exact ⟨ψ, hψ, hfig, rfl⟩
  obtain ⟨-, -, -, hwU⟩ := hU
  obtain ⟨-, -, -, hwU'⟩ := hU'
  have hl : map (reweight V (M.weight + N.weight)) ≫ map U' =
      map (reweight Q (M.weight + N.weight)) := by
    refine map_comp_eq_map_of_weight_eq hZ (R := (decorationOf δ col X).sum (decorationOf δ col Y))
      (S := (decorationOf δ col X').sum (decorationOf δ col Y'))
      (T := decorationOf δ col (X'.sum Y')) (f := (a.sum b).1) (h := Diffeomorph.refl _ _ _)
      (a.sum b).2.1 (Manifold.Orientation.Preserves.id _) hV₀ hU₀' ?_ hβ' ?_
    · exact hQ₀
    · have e1 : (decorationOf δ col (X'.sum Y')).lagrangian.map
          (singularCohomologyB.map ℝ ℝ 1 (ContinuousMap.id _)) =
          ((decorationOf δ col X').sum (decorationOf δ col Y')).lagrangian := by
        rw [singularCohomologyB.map_id, Submodule.map_id]
        exact lagrangian_decorationOf_sum X' Y'
      refine Eq.trans ?_ (congrArg (fun L => _ + _ - β'.maslovIndexB _ _ L) e1.symm)
      rw [LinearMap.BilinForm.maslovIndexB_eq_zero_of_isotropic_right β' _ hLag'.1]
      show M.weight + N.weight = M.weight + N.weight + U'.weight - 0
      rw [hwU']
      ring
  have hr' : map U ≫ map P = map (reweight Q (M.weight + N.weight)) := by
    refine map_comp_eq_map_of_weight_eq hZ (R := (decorationOf δ col X).sum (decorationOf δ col Y))
      (S := decorationOf δ col (X.sum Y))
      (T := decorationOf δ col (X'.sum Y')) (f := Diffeomorph.refl _ _ _) (h := (a.sum b).1)
      (Manifold.Orientation.Preserves.id _) (a.sum b).2.1 hU₀ hP₀ ?_ hβ ?_
    · exact hQ₀
    · refine Eq.trans ?_ (congrArg (fun n => U.weight + P.weight - n)
        (LinearMap.BilinForm.maslovIndexB_eq_zero_of_forall_mem β hLag.1 fun x hx y _ _ =>
          (lagrangian_decorationOf_sum X Y).symm ▸ (comap_map_refl _).le hx).symm)
      show M.weight + N.weight = U.weight + P.weight - 0
      rw [hwU, hwP']
      ring
  rw [hl, hr']

/-- **Associativity.**  The cylinders of disjoint unions respect the moving of brackets. -/
theorem map_unionCylinder_assoc {X Y Z : Labeled Λ}
    {P : DecoratedCobordism (decorationOf δ col ((X.sum Y).sum Z))
      (decorationOf δ col (X.sum (Y.sum Z)))}
    (hP : IsMorphismCobordism δ col (Labeled.sumAssoc X Y Z) P)
    {U₁ : DecoratedCobordism ((decorationOf δ col X).sum (decorationOf δ col Y))
      (decorationOf δ col (X.sum Y))}
    {U₂ : DecoratedCobordism ((decorationOf δ col (X.sum Y)).sum (decorationOf δ col Z))
      (decorationOf δ col ((X.sum Y).sum Z))}
    {U₃ : DecoratedCobordism ((decorationOf δ col Y).sum (decorationOf δ col Z))
      (decorationOf δ col (Y.sum Z))}
    {U₄ : DecoratedCobordism ((decorationOf δ col X).sum (decorationOf δ col (Y.sum Z)))
      (decorationOf δ col (X.sum (Y.sum Z)))}
    (h₁ : U₁.IsMappingCylinder (Diffeomorph.refl _ (X.sum Y).toMarkedSurface.surface.carrier _))
    (h₂ : U₂.IsMappingCylinder
      (Diffeomorph.refl _ ((X.sum Y).sum Z).toMarkedSurface.surface.carrier _))
    (h₃ : U₃.IsMappingCylinder (Diffeomorph.refl _ (Y.sum Z).toMarkedSurface.surface.carrier _))
    (h₄ : U₄.IsMappingCylinder
      (Diffeomorph.refl _ (X.sum (Y.sum Z)).toMarkedSurface.surface.carrier _)) :
    (((μ _ _).hom ≫ map U₁) ▷ obj (decorationOf δ col Z)) ≫ (μ _ _).hom ≫ map U₂ ≫ map P =
      (α_ _ _ _).hom ≫ (obj (decorationOf δ col X) ◁ ((μ _ _).hom ≫ map U₃)) ≫
        (μ _ _).hom ≫ map U₄ := by
  obtain ⟨hwP, p, hp, hcylP⟩ := hP
  have hP₀ : DecoratedCobordism.IsMappingCylinder (ClosedOrientedManifold.sumAssoc
      X.1.surface Y.1.surface Z.1.surface) P := by
    obtain ⟨ψ, hψ, hfig, -⟩ := Skein.isMappingCylinder_of_isotopic
      (X := (X.sum Y).sum Z) (Y := X.sum (Y.sum Z))
      (h' := ⟨_, isMarkedDiffeo_sumAssoc X.1 Y.1 Z.1⟩) (Morphism.mk_eq_mk_iff.1 hp) hcylP
    exact ⟨ψ, hψ, hfig, hwP.trans neg_zero⟩
  -- the cylinders of the disjoint unions with an identity
  obtain ⟨I, -, hI⟩ := DecoratedCobordism.exists_isMappingCylinder_refl (decorationOf δ col Z)
  obtain ⟨J, -, hJ⟩ := DecoratedCobordism.exists_isMappingCylinder_refl (decorationOf δ col X)
  have rxy := sameRays_sum_decorationOf (δ := δ) (col := col) X Y
  have ryz := sameRays_sum_decorationOf (δ := δ) (col := col) Y Z
  obtain ⟨V₁, hV₁⟩ := exists_cylinder_of_preserves (S := ((decorationOf δ col X).sum
      (decorationOf δ col Y)).sum (decorationOf δ col Z))
    (T := (decorationOf δ col (X.sum Y)).sum (decorationOf δ col Z)) _
        (Manifold.Orientation.Preserves.id _)
    (SameRays.map_refl (rxy.sum (SameRays.refl (decorationOf δ col Z).marks)))
  obtain ⟨V₃, hV₃⟩ := exists_cylinder_of_preserves (S := (decorationOf δ col X).sum
      ((decorationOf δ col Y).sum (decorationOf δ col Z)))
    (T := (decorationOf δ col X).sum (decorationOf δ col (Y.sum Z))) _
        (Manifold.Orientation.Preserves.id _)
    (SameRays.map_refl ((SameRays.refl (decorationOf δ col X).marks).sum ryz))
  obtain ⟨A, -, hA⟩ := DecoratedCobordism.exists_isMappingCylinder (SurfaceIso.sumAssoc
      (decorationOf δ col X) (decorationOf δ col Y) (decorationOf δ col Z))
  have hn₁ := hZ.μ_natural U₁ I V₁
    (DecoratedCobordism.IsMappingCylinder.isDisjointUnion (S := (decorationOf δ col X).sum
        (decorationOf δ col Y))
      (T := decorationOf δ col (X.sum Y)) (S' := (decorationOf δ col Z)) (T' :=
          (decorationOf δ col Z)) h₁ hI
      ((sumCongr_refl_refl _ _).symm ▸ hV₁))
  have hn₃ := hZ.μ_natural J U₃ V₃
    (DecoratedCobordism.IsMappingCylinder.isDisjointUnion (S := (decorationOf δ col X)) (T :=
        (decorationOf δ col X)) (S' := (decorationOf δ col Y).sum (decorationOf δ col Z))
      (T' := decorationOf δ col (Y.sum Z)) hJ h₃ ((sumCongr_refl_refl _ _).symm ▸ hV₃))
  rw [hZ.map_id (decorationOf δ col Z) I hI, tensorHom_id] at hn₁
  rw [hZ.map_id (decorationOf δ col X) J hJ, id_tensorHom] at hn₃
  -- the Lagrangian subspaces are carried
  have lag : ∀ {S T : Labeled Λ}, (decorationOf δ col (S.sum T)).lagrangian =
      sumLagrangian (decorationOf δ col S).lagrangian (decorationOf δ col T).lagrangian :=
    fun {S T} => lagrangian_decorationOf_sum S T
  have hl : IsCylinderOperator map (ClosedOrientedManifold.sumAssoc X.1.surface Y.1.surface
      Z.1.surface) ((map V₁ ≫ map U₂) ≫ map P) := by
    have e := comp_of_sameRays (S := (decorationOf δ col (X.sum Y)).sum (decorationOf δ col Z))
      (T := decorationOf δ col ((X.sum Y).sum Z))
      (Manifold.Orientation.Preserves.id _) ((comap_map_refl _).trans lag.symm)
      (sameRays_of_isMappingCylinder h₂) hZ ⟨V₁, hV₁, rfl⟩ ⟨U₂, h₂, rfl⟩
    have e' := comp_of_sameRays (S := decorationOf δ col ((X.sum Y).sum Z))
      (T := decorationOf δ col (X.sum (Y.sum Z)))
      (ClosedOrientedManifold.preserves_sumAssoc _ _ _) ?_
      (sameRays_of_isMappingCylinder hP₀) hZ e ⟨P, hP₀, rfl⟩
    · exact (Diffeomorph.ext fun _ => rfl :
        _ = ClosedOrientedManifold.sumAssoc X.1.surface Y.1.surface Z.1.surface) ▸ e'
    · rw [lag, lag, lag, lag]
      exact sumLagrangian_comap_sumAssoc _ _ _
  have hr : IsCylinderOperator map (ClosedOrientedManifold.sumAssoc X.1.surface Y.1.surface
      Z.1.surface) ((map A ≫ map V₃) ≫ map U₄) := by
    have e := comp_of_sameRays (S := (decorationOf δ col X).sum ((decorationOf δ col Y).sum
        (decorationOf δ col Z))) (T := (decorationOf δ col X).sum (decorationOf δ col (Y.sum Z)))
      (Manifold.Orientation.Preserves.id _) ?_
      (sameRays_of_isMappingCylinder hV₃) hZ ⟨A, hA, rfl⟩ ⟨V₃, hV₃, rfl⟩
    · have e' := comp_of_sameRays (S := (decorationOf δ col X).sum (decorationOf δ col (Y.sum Z)))
        (T := decorationOf δ col (X.sum (Y.sum Z)))
        (Manifold.Orientation.Preserves.id _) ((comap_map_refl _).trans lag.symm)
        (sameRays_of_isMappingCylinder h₄) hZ e ⟨U₄, h₄, rfl⟩
      exact (Diffeomorph.ext fun _ => rfl :
        _ = ClosedOrientedManifold.sumAssoc X.1.surface Y.1.surface Z.1.surface) ▸ e'
    · refine (comap_map_refl _).trans ?_
      show sumLagrangian (decorationOf δ col X).lagrangian (sumLagrangian
          (decorationOf δ col Y).lagrangian (decorationOf δ col Z).lagrangian) = _
      rw [← lag]
      rfl
  obtain ⟨L, hL, eL⟩ := hl
  obtain ⟨R, hR, eR⟩ := hr
  have hLR : (map V₁ ≫ map U₂) ≫ map P = (map A ≫ map V₃) ≫ map U₄ := by
    rw [← eL, ← eR]
    exact DefectTQFT.MappingCylinder.map_eq_of_isMappingCylinder hZ hL hR
  have hassoc := hZ.associativity (decorationOf δ col X) (decorationOf δ col Y)
      (decorationOf δ col Z) A hA
  rw [comp_whiskerRight, Category.assoc, reassoc_of% hn₁, ← Category.assoc (map V₁), hLR,
    Category.assoc, reassoc_of% hassoc, MonoidalCategory.whiskerLeft_comp_assoc,
    reassoc_of% hn₃]

end FarTopology.ConformalBlocks

end
