/-
The bundles of a moving point over families of complex structures.
-/
import Canon.Lemmas.StableMappingClass.Gluing.PointedHom
import Canon.Lemmas.StableMappingClass.Kappa.Proofs.CappingModel
import Canon.Lemmas.StableMappingClass.Recon.Bundle.Morphism
import Canon.Lemmas.StableMappingClass.Recon.Structures.Proofs.Orbits

/-!
# The moving point over families of complex structures

Families of diffeomorphisms of a bordered surface `S` that are the identity near the boundary
move the points of `S`, and, extended over the discs, those of the capped surface `X`, fixing a
point of the boundary respectively a point `p` off `S`.  Both bundles are over the same orbits of
families of metrics and the inclusion is a map between them, which on the groups is the map of
the fundamental groups along a path outside `S`.

## Main definitions

* `StableMappingClass.Recon.cappedPoint`: the motion of the points of `X`.
* `StableMappingClass.Recon.borderedPoint`: the motion of the points of `S`.
* `StableMappingClass.Recon.pointInclusion`: the inclusion as a map of bundles.
-/

open CategoryTheory Opposite Set Filter Topology Function HigherBord
open StableMappingClass.Classifying
open FundamentalGroup (mapOfEq fundamentalGroupMulEquivOfPath)
open scoped Manifold ContDiff Simplicial

noncomputable section

namespace StableMappingClass.Recon

open Classifying (simplexPoint simplexPoint_val)

variable {S : Type} [TopologicalSpace S] [T2Space S] [CompactSpace S]
  [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S]
  {o : Manifold.Orientation (𝓡∂ 2) S}
  {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace Plane X]
  [IsManifold (𝓡 2) ∞ X] {n : ℕ} (κ : QuantumRep.Capping S X n)

omit [T2Space S] [CompactSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] in
/-- A simplex in the extended simplex, compatibly with the operators. -/
theorem ofStdSimplex_simpMap {d d' : SimplexCategoryᵒᵖ} (θ : d ⟶ d') (s : Simp d') :
    ExtSimplex.map θ.unop.toOrderHom (ExtSimplex.ofStdSimplex s) =
      ExtSimplex.ofStdSimplex (simpMap θ s) :=
  ExtSimplex.map_ofStdSimplex _ _

/-- The motion of the capped surface by an extended family. -/
def extendedMotion (d : SimplexCategoryᵒᵖ) (a : diffeoFamilies o d.unop.len) :
    C(Simp d × X, X) :=
  ⟨fun w => extendedFamily κ a (simplexPoint (ExtSimplex.ofStdSimplex w.1).1) w.2,
    (contMDiff_extendedFamily κ a).continuous.comp
      ((continuous_subtype_val.comp (ExtSimplex.continuous_ofStdSimplex.comp continuous_fst)).prodMk
        continuous_snd)⟩

omit [CompactSpace X] in
/-- The value of the motion. -/
theorem extendedMotion_apply (d : SimplexCategoryᵒᵖ) (a : diffeoFamilies o d.unop.len)
    (s : Simp d) (y : X) :
    extendedMotion κ d a (s, y) = extendedFamily κ a (ExtSimplex.ofStdSimplex s) y :=
  congrArg (fun t => extendedFamily κ a t y) (simplexPoint_val _)

variable {g₀ : MetricField X} (hg₀ : ∀ (P : Type) [NormedAddCommGroup P] [NormedSpace ℝ P],
    IsMetricFamilyOn (univ : Set P) fun _ => g₀)
  [PreconnectedSpace X] {o' : Manifold.Orientation (𝓡 2) X} (hκ : o.Preserves o' κ.map)
  (hne : (range κ.map)ᶜ.Nonempty)
  {p : X} (hp : p ∉ range κ.map)
  {cap : Surface.Mod o (∅ : Set S) →* Surface.Mod o' ({p} : Set X)}
  (hcap : IsPointedExtensionHom o o' p cap κ.map)

omit [CompactSpace X] [PreconnectedSpace X] in
include hκ hp hcap in
/-- Capping the class of a member of a family is the class of its extension. -/
theorem cap_familyClassHom {l : ℕ} (a : diffeoFamilies o l) (s : ExtSimplex l) :
    cap (familyClassHom o l a) = QuotientGroup.mk (extendHomPointed κ.contMDiff_map
      κ.injective_map κ.bijective_mfderiv_map hκ hp (a.1 s)) := by
  rw [show familyClassHom o l a = classHom o (a.1 s) from classHom_eq a _ s]
  exact (hcap _ _).2 ⟨⟨a.1 s, nearFixing_le (a.1 s).2⟩, _, rfl, rfl,
    fun q => extendMap_apply κ.injective_map (a.1 s : S ≃ₜ S) q,
    fun _ hq => extendMap_of_notMem _ _ hq⟩

/-- **The moving point of the capped surface.** -/
def cappedPoint : PointAction (metricAction κ hg₀ hκ hne) p where
  move d a := extendedMotion κ d a
  move_one d s y := (extendedMotion_apply κ d 1 s y).trans
    (congrFun (extendedFamily_one κ _) y)
  move_mul d a b s y := by
    show extendedMotion κ d (a * b) (s, y) = extendedMotion κ d a (s, extendedMotion κ d b (s, y))
    exact ((extendedMotion_apply κ d _ s y).trans (extendedFamily_mul κ a b _ y)).trans
      ((extendedMotion_apply κ d a s _).trans
        (congrArg (extendedFamily κ a _) (extendedMotion_apply κ d b s y))).symm
  move_map {d d'} θ a s y := by
    show extendedMotion κ d' (pullbackFamily θ.unop.toOrderHom a) (s, y) =
      extendedMotion κ d a (simpMap θ s, y)
    exact (extendedMotion_apply κ d' _ s y).trans
      ((congrArg (fun t => extendedFamily κ a t y) (ofStdSimplex_simpMap θ s)).trans
        (extendedMotion_apply κ d a _ y).symm)
  move_base d a s := (extendedMotion_apply κ d a s p).trans (extendMap_of_notMem _ _ hp)
  hom := (pointedAction (MulEquiv.refl (FundamentalGroup X p))).comp cap
  hom_component d a s γ := by
    refine (congrArg (fun φ => pointedAction (MulEquiv.refl (FundamentalGroup X p)) φ γ)
      (cap_familyClassHom κ hκ hp hcap a (ExtSimplex.ofStdSimplex s))).trans ?_
    refine (pointedAction_mk_apply (MulEquiv.refl (FundamentalGroup X p)) _ γ).trans ?_
    have key : ∀ (f f' : C(X, X)) (h : f p = p) (h' : f' p = p), f = f' →
        mapOfEq f h γ = mapOfEq f' h' γ := by
      rintro f _ h h' rfl
      rfl
    exact key _ _ (extendMap_of_notMem _ _ hp) _
      (ContinuousMap.ext fun y => (extendedMotion_apply κ d a s y).symm)

variable {x₀ : S} (hx₀ : x₀ ∈ (𝓡∂ 2).boundary S)

/-- **The moving point of the bordered surface.** -/
def borderedPoint : PointAction (metricAction κ hg₀ hκ hne) x₀ where
  move d a :=
    let b : diffeoFamilies o d.unop.len := a
    ⟨fun w => (b.1 (ExtSimplex.ofStdSimplex w.1) : S ≃ₜ S) w.2,
      b.2.continuous.comp (continuous_snd.prodMk
        (ExtSimplex.continuous_ofStdSimplex.comp continuous_fst))⟩
  move_one _ _ _ := rfl
  move_mul _ _ _ _ _ := rfl
  move_map {d d'} θ a s y := by
    let b : diffeoFamilies o d.unop.len := a
    show (b.1 (ExtSimplex.map θ.unop.toOrderHom (ExtSimplex.ofStdSimplex s)) : S ≃ₜ S) y = _
    rw [ofStdSimplex_simpMap]
    rfl
  move_base d a s :=
    let b : diffeoFamilies o d.unop.len := a
    (nearFixing_le (b.1 (ExtSimplex.ofStdSimplex s)).2).1.2 x₀ hx₀
  hom := boundaryAction hx₀
  hom_component d a s γ := by
    let b : diffeoFamilies o d.unop.len := a
    refine (congrArg (fun φ => boundaryAction (o := o) hx₀ φ γ)
      (classHom_eq b (ExtSimplex.vertex 0) (ExtSimplex.ofStdSimplex s))).trans ?_
    exact (boundaryAction_mk_apply hx₀ ⟨_, nearFixing_le (b.1 _).2⟩ γ).trans rfl

variable (δ : Path p (κ.map x₀)) (hδ : ∀ t, δ t ∈ closure (range κ.map)ᶜ)

omit [CompactSpace X] [PreconnectedSpace X] in
include hδ in
/-- Extended families fix the closure of the discs. -/
theorem extendedFamily_path {l : ℕ} (a : diffeoFamilies o l) (s : ExtSimplex l) (t : unitInterval) :
    extendedFamily κ a s (δ t) = δ t :=
  closure_minimal (fun _ hq => extendMap_of_notMem _ _ hq)
    (isClosed_eq (contMDiff_extendedFamily_apply κ a s).continuous continuous_id) (hδ t)

/-- The inclusion on fundamental groups, along the path. -/
def inclusionHom : FundamentalGroup S x₀ →* FundamentalGroup X p :=
  (fundamentalGroupMulEquivOfPath δ.symm).toMonoidHom.comp
    (FundamentalGroup.map ⟨κ.map, κ.contMDiff_map.continuous⟩ x₀)

omit [PreconnectedSpace X] [CompactSpace X] in
include hκ hp hcap hδ hx₀ in
/-- The inclusion of groups commutes with the actions. -/
theorem inclusionHom_equivariant (φ : Surface.Mod o (∅ : Set S)) :
    (inclusionHom κ δ).comp (boundaryAction hx₀ φ).toMonoidHom =
      (pointedAction (MulEquiv.refl (FundamentalGroup X p)) (cap φ)).toMonoidHom.comp
        (inclusionHom κ δ) := by
  obtain ⟨a, rfl⟩ := familyClassHom_surjective (o := o) φ
  let s : ExtSimplex 0 := ExtSimplex.vertex 0
  refine MonoidHom.ext fun γ => ?_
  show inclusionHom κ δ (boundaryAction (o := o) hx₀ (familyClassHom o 0 a) γ) =
    pointedAction (MulEquiv.refl (FundamentalGroup X p)) (cap (familyClassHom o 0 a))
      (inclusionHom κ δ γ)
  rw [cap_familyClassHom κ hκ hp hcap a s]
  refine Eq.trans ?_ (pointedAction_mk_apply (MulEquiv.refl (FundamentalGroup X p)) _ _).symm
  have hf : (a.1 s : S ≃ₜ S) x₀ = x₀ := (nearFixing_le (a.1 s).2).1.2 x₀ hx₀
  have hFe : extendedFamily κ a s (κ.map x₀) = κ.map x₀ :=
    (extendMap_apply κ.injective_map _ x₀).trans (congrArg κ.map hf)
  let F : C(X, X) := ⟨extendedFamily κ a s, (contMDiff_extendedFamily_apply κ a s).continuous⟩
  let i : C(S, X) := ⟨κ.map, κ.contMDiff_map.continuous⟩
  show fundamentalGroupMulEquivOfPath δ.symm
      (FundamentalGroup.map i x₀ (mapOfEq ((a.1 s : S ≃ₜ S) : C(S, S)) hf γ)) =
    mapOfEq F (extendMap_of_notMem _ _ hp)
      (fundamentalGroupMulEquivOfPath δ.symm (FundamentalGroup.map i x₀ γ))
  rw [map_mapOfEq_of_semiconj i _ F (fun q => (extendMap_apply κ.injective_map _ q).symm) hf hFe]
  exact mulEquivOfPath_mapOfEq F δ.symm hFe (extendMap_of_notMem _ _ hp)
    (fun t => extendedFamily_path κ δ hδ a s _) _

include hδ in
/-- **The inclusion of the bordered surface, as a map of the bundles.** -/
def pointInclusion : PointAction.Morphism (borderedPoint κ hg₀ hκ hne hx₀)
    (cappedPoint κ hg₀ hκ hne hp hcap) where
  onBase := 𝟙 _
  onSym _ a := a
  onBase_act _ _ _ := rfl
  map := ⟨κ.map, κ.contMDiff_map.continuous⟩
  map_move d a s y := by
    let b : diffeoFamilies o d.unop.len := a
    exact ((extendedMotion_apply κ d b s _).trans (extendMap_apply κ.injective_map _ y)).symm
  path := δ
  twist _ := 1
  path_moved d a s := by
    show _ = (Path.Homotopic.Quotient.refl p).trans (Path.Homotopic.Quotient.mk δ)
    rw [Path.Homotopic.Quotient.refl_trans]
    refine congrArg Path.Homotopic.Quotient.mk (Path.ext (funext fun t => ?_))
    exact (extendedMotion_apply κ d a s (δ t)).trans (extendedFamily_path κ δ hδ a _ t)
  hom := SemidirectProduct.map (inclusionHom κ δ) (MonoidHom.id _)
    (inclusionHom_equivariant κ hκ hp hcap hx₀ δ hδ)
  hom_inl w := SemidirectProduct.map_inl ..
  hom_inr d a := SemidirectProduct.map_inr ..

end StableMappingClass.Recon
