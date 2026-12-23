/-
The model of the group of two discs in the bundle of a moving point.
-/
import Canon.Lemmas.StableMappingClass.Classifying.Invariance
import Canon.Lemmas.StableMappingClass.EarleEells.Proofs.Fills
import Canon.Lemmas.StableMappingClass.GroupCompletion.Cohomology
import Canon.Lemmas.StableMappingClass.Recon.Bundle.PointSection
import Canon.Lemmas.StableMappingClass.Recon.Bundle.Proofs.DiscFamilies
import Canon.Lemmas.StableMappingClass.Recon.Bundle.Proofs.DiscPairs
import Canon.Lemmas.StableMappingClass.Recon.Bundle.Proofs.Surface
import Canon.Lemmas.StableMappingClass.Recon.Bundle.Proofs.TwoDiscs
import Canon.Lemmas.StableMappingClass.Recon.Euler.DiscClass

/-!
# The model of the group of two discs

Let a bordered surface in a capped surface be, compatibly, a smaller one with a disc filled.  The
orbits of families of metrics under the motions of the smaller surface map to the bundle of the
moving point by the centre of the disc; they have the cohomology of the group of two discs, and
the map is that group's map to the bundle of closed surfaces.  Every capped surface with one
circle of genus at least two has such a smaller surface.

## Main definitions

* `StableMappingClass.Recon.discSection`: the map.

## Main results

* `StableMappingClass.Recon.exists_discModel`: the model.
* `StableMappingClass.Recon.exists_twoDiscs_model`: the model over any capped surface with one
  circle.
-/

open CategoryTheory Opposite Set Filter Topology Function HigherBord
open CartesianMonoidalCategory (toUnit)
open StableMappingClass.Classifying
open FundamentalGroup (circleLoop fromPath toPath)
open Surface (surfaceRelator)
open Surface.Johnson (wordStabilizer)
open StableMappingClass.Kappa (DiscPair formGroup SurfaceBundle pushPart)
open scoped Manifold ContDiff Simplicial

noncomputable section

namespace StableMappingClass.Recon

section Model

variable {S : Type} [TopologicalSpace S] [T2Space S] [CompactSpace S]
  [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S]
  {o : Manifold.Orientation (𝓡∂ 2) S}
  {S₂ : Type} [TopologicalSpace S₂] [T2Space S₂] [CompactSpace S₂]
  [ChartedSpace (EuclideanHalfSpace 2) S₂] [IsManifold (𝓡∂ 2) ∞ S₂]
  {o₂ : Manifold.Orientation (𝓡∂ 2) S₂}
  {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace Plane X]
  [IsManifold (𝓡 2) ∞ X] {n n₂ : ℕ} (κ : QuantumRep.Capping S X n) (Φ : DiscFilling o₂ o)
  (κ₂ : QuantumRep.Capping S₂ X n₂) (hmap : κ₂.map = κ.map ∘ Φ.map)
  {g₀ : MetricField X} (hg₀ : ∀ (P : Type) [NormedAddCommGroup P] [NormedSpace ℝ P],
    IsMetricFamilyOn (univ : Set P) fun _ => g₀)
  [PreconnectedSpace X] {o' : Manifold.Orientation (𝓡 2) X} (hκ : o.Preserves o' κ.map)
  (hne : (range κ.map)ᶜ.Nonempty)
  {p : X} (hp : p ∉ range κ.map)
  {cap : Surface.Mod o (∅ : Set S) →* Surface.Mod o' ({p} : Set X)}
  (hcap : IsPointedExtensionHom o o' p cap κ.map)
  (hκ₂ : o₂.Preserves o' κ₂.map) (hne₂ : (range κ₂.map)ᶜ.Nonempty)

/-- The extension of the members of the acting group. -/
def fillSym (d : SimplexCategoryᵒᵖ) (a : (diffeoSimplicial o₂).obj d) :
    (diffeoSimplicial o).obj d :=
  fillFamily Φ (show diffeoFamilies o₂ d.unop.len from a)

omit [CompactSpace X] [PreconnectedSpace X] in
include hmap in
/-- The centre of the disc is fixed by the extended motions. -/
theorem extendedMotion_centre (d : SimplexCategoryᵒᵖ) (a : diffeoFamilies o₂ d.unop.len)
    (s : Simp d) :
    extendedMotion κ d (fillFamily Φ a) (s, κ.map Φ.centre) = κ.map Φ.centre := by
  rw [extendedMotion_apply, extendedFamily_fillFamily Φ hmap]
  refine extendMap_of_notMem _ _ ?_
  rw [hmap]
  rintro ⟨x, hx⟩
  exact Φ.centre_notMem_range ⟨x, κ.injective_map hx⟩

omit [CompactSpace X] in
include hmap hg₀ hκ hne hκ₂ hne₂ in
/-- The act of a family on metrics is that of its extension. -/
theorem act_fillFamily (d : SimplexCategoryᵒᵖ) (a : (diffeoSimplicial o₂).obj d)
    (g : (metricClass g₀).toSSet.obj d) :
    (metricAction κ₂ hg₀ hκ₂ hne₂).act d a g =
      (metricAction κ hg₀ hκ hne).act d (fillSym Φ d a) g :=
  Subtype.ext (pullFamily_fillFamily Φ hmap g₀ _ _).symm

/-- **The centre of the disc in the bundle of the moving point.** -/
def discSection : metricOrbits o₂ κ₂ hg₀ ⟶ (cappedPoint κ hg₀ hκ hne hp hcap).total :=
  (cappedPoint κ hg₀ hκ hne hp hcap).sectionAt (metricAction κ₂ hg₀ hκ₂ hne₂) (𝟙 _)
    (fillSym Φ)
    (act_fillFamily κ Φ κ₂ hmap hg₀ hκ hne hκ₂ hne₂) (y := κ.map Φ.centre)
    fun d a s => extendedMotion_centre κ Φ κ₂ hmap d a s

omit [CompactSpace X] in
/-- The value on an orbit. -/
theorem discSection_mk (d : SimplexCategoryᵒᵖ) (g : (metricClass g₀).toSSet.obj d) :
    (discSection κ Φ κ₂ hmap hg₀ hκ hne hp hcap hκ₂ hne₂).app d (Quotient.mk _ g) =
      (cappedPoint κ hg₀ hκ hne hp hcap).orbit g (.const _ (κ.map Φ.centre)) :=
  PointAction.sectionAt_proj _ _ _ _ _ _ g

variable {g : ℕ} {c : C(Circle, S)} (hci : Injective c) (hcr : range c = (𝓡∂ 2).boundary S)
  (μ : FundamentalGroup S (c 1) ≃* FreeGroup (Fin g ⊕ Fin g))
  (hμ : μ (fromPath (Path.Homotopic.Quotient.mk (circleLoop c))) = surfaceRelator g)
  (hx₀ : c 1 ∈ (𝓡∂ 2).boundary S) (δ : Path p (κ.map (c 1)))
  (hδ : ∀ t, δ t ∈ closure (range κ.map)ᶜ)
  (E : Surface.Mod o (∅ : Set S) ≃* wordStabilizer g)

include hci hcr hμ hδ in
/-- **The model of the group of two discs.** -/
theorem exists_discModel (k : Type) [Field k] [PathConnectedSpace X] (hg : 2 ≤ g)
    (hS : Surface.IsOfType S g 1 0) (hS₂ : Surface.IsOfType S₂ g 2 0)
    (hE : ∀ φ, (E φ : MulAut _) = markedAction hx₀ μ φ)
    {eC : (cappedPoint κ hg₀ hκ hne hp hcap).bundleGroup ≃*
      SurfaceBundle (Kappa.closedAction (MonoidHom.id (wordStabilizer g)))}
    (heC : ∀ w φ, eC ⟨inclusionHom κ δ w, φ⟩ =
      ⟨PresentedGroup.mk {surfaceRelator g} (μ w), E φ⟩)
    {fC : (cappedPoint κ hg₀ hκ hne hp hcap).total ⟶
      barSSet (cappedPoint κ hg₀ hκ hne hp hcap).bundleGroup}
    (hfC : (cappedPoint κ hg₀ hκ hne hp hcap).lifted.freeQuotient.IsClassifying fC) :
    ∃ fD : metricOrbits o₂ κ₂ hg₀ ⟶ barSSet (formGroup g),
      (∀ i, Bijective (cohomologyMap k fD i)) ∧
      ∀ i, cohomologyMap k (discSection κ Φ κ₂ hmap hg₀ hκ hne hp hcap hκ₂ hne₂ ≫
          fC ≫ barMap eC.toMonoidHom) i =
        cohomologyMap k (fD ≫ barMap (discBundle g)) i := by
  obtain ⟨ρ, P, hP⟩ := exists_discPairEquiv Φ hci hcr μ hμ hx₀ hg hS hS₂
  have hK : SSet.trivialFibrations (toUnit (metricAction κ₂ hg₀ hκ₂ hne₂).kernel) :=
    trivialFibrations_kernel_of_fills
      (EarleEells.fillsDiffeoFamilies_of_isOfType o₂ (by norm_num) hS₂) _ rfl HEq.rfl
  obtain ⟨fQ, hfQ, hfQ'⟩ := (metricAction κ₂ hg₀ hκ₂ hne₂).exists_classifyingMap
    (trivialFibrations_toUnit_metricClass hg₀) hK
  refine ⟨fQ ≫ barMap ρ.toMonoidHom, fun i => bijective_cohomologyMap_comp_barMap
    (IsHomologyIso.bijective_cohomologyMap (isHomologyIso_of_trivialFibrations k hfQ') i) ρ,
    fun i => ?_⟩
  let χ : Surface.Mod o₂ (∅ : Set S₂) →* (cappedPoint κ hg₀ hκ hne hp hcap).bundleGroup :=
    eC.symm.toMonoidHom.comp ((discBundle g).comp ρ.toMonoidHom)
  have hχ : ∀ f : nearFixing o₂, χ (DiscFilling.classHom o₂ f) =
      ⟨inclusionHom κ δ (μ.symm (pushPart (ρ (DiscFilling.classHom o₂ f) : DiscPair g))),
        Φ.fill (DiscFilling.classHom o₂ f)⟩ := fun f => by
    refine eC.symm_apply_eq.2 (Eq.symm ((heC _ _).trans ?_))
    rw [μ.apply_symm_apply]
    exact SemidirectProduct.ext rfl (Subtype.ext ((hE _).trans (hP f).1))
  have hclass : ∀ (d : SimplexCategoryᵒᵖ) (a : diffeoFamilies o₂ d.unop.len) (s : Simp d),
      familyClassHom o₂ d.unop.len a = DiscFilling.classHom o₂ (a.1 (ExtSimplex.ofStdSimplex s)) :=
    fun d a s => classHom_eq a _ _
  refine cohomologyMap_model_natural (φ := χ) (e := ρ.toMonoidHom) ?_ ?_ i
  · exact MonoidHom.ext fun φ => (eC.apply_symm_apply _).symm
  refine (cappedPoint κ hg₀ hκ hne hp hcap).nonempty_homotopy_sectionAt
    (metricAction κ₂ hg₀ hκ₂ hne₂) (𝟙 _) (fillSym Φ) _ _ χ (fun d a => ?_)
    ((Path.Homotopic.Quotient.mk δ).trans (mapClass ⟨κ.map, κ.contMDiff_map.continuous⟩ rfl rfl P))
    (fun d a s => ?_) hfQ hfC
  · show (χ (familyClassHom o₂ d.unop.len a)).right =
      familyClassHom o d.unop.len (fillFamily Φ (show diffeoFamilies o₂ d.unop.len from a))
    rw [hclass d a (Classical.arbitrary _), hχ, familyClassHom_fillFamily,
      hclass d a (Classical.arbitrary _)]
  · let b : diffeoFamilies o₂ d.unop.len := a
    set f := b.1 (ExtSimplex.ofStdSimplex s) with hf
    rw [show χ ((metricAction κ₂ hg₀ hκ₂ hne₂).component d a) =
      χ (DiscFilling.classHom o₂ f) from congrArg χ (hclass d b s), hχ]
    set i : C(S, X) := ⟨κ.map, κ.contMDiff_map.continuous⟩
    set F : C(X, X) := (cappedPoint κ hg₀ hκ hne hp hcap).moveAt d (fillFamily Φ b) s
    have hFi : ∀ y, F (i y) = i ((Φ.extend f : S ≃ₜ S) y) := fun y =>
      (extendedMotion_apply κ d _ s _).trans (extendMap_apply κ.injective_map _ y)
    have hFδ : ∀ t, F (δ t) = δ t := fun t =>
      (extendedMotion_apply κ d _ s _).trans (extendedFamily_path κ δ hδ _ _ t)
    have hc1 : F (i (c 1)) = i (c 1) :=
      (hFi _).trans (congrArg i ((Φ.extend f).2.1.2 _ hx₀))
    have hc : F (i Φ.centre) = i Φ.centre := (hFi _).trans (congrArg i (Φ.extend_centre f))
    have hp' : F p = p := (cappedPoint κ hg₀ hκ hne hp hcap).move_base d _ s
    show mapClass F hp' hc _ = _
    rw [mapClass_trans F hp' hc1 hc, mapClass_eq_self F δ hFδ]
    have hP' : mapClass F hc1 hc (mapClass i rfl rfl P) = mapClass i rfl rfl
        (mapClass ((Φ.extend f : S ≃ₜ S) : C(S, S)) ((Φ.extend f).2.1.2 _ hx₀)
          (Φ.extend_centre f) P) := by
      induction P using Path.Homotopic.Quotient.ind with | mk q => ?_
      exact congrArg Path.Homotopic.Quotient.mk (Path.ext (funext fun t => hFi (q t)))
    rw [hP', (hP f).2, mapClass_trans i rfl rfl rfl]
    generalize μ.symm (pushPart (ρ (DiscFilling.classHom o₂ f) : DiscPair g)) = z
    have hz : toPath (inclusionHom κ δ z) = (Path.Homotopic.Quotient.mk δ.symm.symm).trans
        ((mapClass i rfl rfl (toPath z)).trans (Path.Homotopic.Quotient.mk δ.symm)) := by
      show toPath (FundamentalGroup.fundamentalGroupMulEquivOfPath δ.symm
        (FundamentalGroup.map i _ (fromPath (toPath z)))) = _
      rw [map_fromPath, FundamentalGroup.fundamentalGroupMulEquivOfPath_apply]
    rw [hz, Path.symm_symm, Path.Homotopic.Quotient.trans_assoc,
      Path.Homotopic.Quotient.trans_assoc]
    refine congrArg _ (congrArg _ ?_)
    rw [← Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.mk_symm,
      Path.Homotopic.Quotient.symm_trans, Path.Homotopic.Quotient.refl_trans]

end Model

/-- **The model in a capped surface with one circle**: some surface with two circles in it gives
one, with the orbits sent to their pairs with the centre of the disc. -/
theorem exists_twoDiscs_model {S : Type} [TopologicalSpace S] [T2Space S] [CompactSpace S]
    [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S]
    {o : Manifold.Orientation (𝓡∂ 2) S} {X : Type} [TopologicalSpace X] [T2Space X]
    [CompactSpace X] [ChartedSpace Plane X] [IsManifold (𝓡 2) ∞ X]
    [PathConnectedSpace X] (κ : QuantumRep.Capping S X 1) {g₀ : MetricField X}
    (hg₀ : ∀ (P : Type) [NormedAddCommGroup P] [NormedSpace ℝ P],
      IsMetricFamilyOn (univ : Set P) fun _ => g₀)
    {o' : Manifold.Orientation (𝓡 2) X} (hκ : o.Preserves o' κ.map)
    (hne : (range κ.map)ᶜ.Nonempty) {p : X} (hp : p ∉ range κ.map)
    {cap : Surface.Mod o (∅ : Set S) →* Surface.Mod o' ({p} : Set X)}
    (hcap : IsPointedExtensionHom o o' p cap κ.map) {g : ℕ} (hg : 2 ≤ g)
    (hS : Surface.IsOfType S g 1 0) {c : C(Circle, S)} (hci : Injective c)
    (hcr : range c = (𝓡∂ 2).boundary S)
    (μ : FundamentalGroup S (c 1) ≃* FreeGroup (Fin g ⊕ Fin g))
    (hμ : μ (fromPath (Path.Homotopic.Quotient.mk (circleLoop c))) = surfaceRelator g)
    (hx₀ : c 1 ∈ (𝓡∂ 2).boundary S) (δ : Path p (κ.map (c 1)))
    (hδ : ∀ t, δ t ∈ closure (range κ.map)ᶜ)
    (E : Surface.Mod o (∅ : Set S) ≃* wordStabilizer g) (k : Type) [Field k]
    (hE : ∀ φ, (E φ : MulAut _) = markedAction hx₀ μ φ)
    {eC : (cappedPoint κ hg₀ hκ hne hp hcap).bundleGroup ≃*
      SurfaceBundle (Kappa.closedAction (MonoidHom.id (wordStabilizer g)))}
    (heC : ∀ w φ, eC ⟨inclusionHom κ δ w, φ⟩ =
      ⟨PresentedGroup.mk {surfaceRelator g} (μ w), E φ⟩)
    {fC : (cappedPoint κ hg₀ hκ hne hp hcap).total ⟶
      barSSet (cappedPoint κ hg₀ hκ hne hp hcap).bundleGroup}
    (hfC : (cappedPoint κ hg₀ hκ hne hp hcap).lifted.freeQuotient.IsClassifying fC) :
    ∃ (S₂ : Type) (_ : TopologicalSpace S₂) (_ : T2Space S₂) (_ : CompactSpace S₂)
      (_ : ChartedSpace (EuclideanHalfSpace 2) S₂) (_ : IsManifold (𝓡∂ 2) ∞ S₂)
      (o₂ : Manifold.Orientation (𝓡∂ 2) S₂) (Φ : DiscFilling o₂ o)
      (κ₂ : QuantumRep.Capping S₂ X 2) (_ : κ₂.map = κ.map ∘ Φ.map)
      (_ : o₂.Preserves o' κ₂.map) (_ : (range κ₂.map)ᶜ.Nonempty)
      (d : metricOrbits o₂ κ₂ hg₀ ⟶ (cappedPoint κ hg₀ hκ hne hp hcap).total)
      (fD : metricOrbits o₂ κ₂ hg₀ ⟶ barSSet (formGroup g)),
      (∀ l (m : (metricClass g₀).toSSet.obj l), d.app l (Quotient.mk _ m) =
          (cappedPoint κ hg₀ hκ hne hp hcap).orbit m (.const _ (κ.map Φ.centre))) ∧
      (∀ i, Bijective (cohomologyMap k fD i)) ∧
      ∀ i, cohomologyMap k (d ≫ fC ≫ barMap eC.toMonoidHom) i =
        cohomologyMap k (fD ≫ barMap (discBundle g)) i := by
  obtain ⟨S₂, _, _, _, o₂, Φ, κ₂, hS₂, hmap⟩ := exists_twoDiscs o hS κ
  have := hS₂.compactSpace
  have := hS₂.t2Space
  have hκ₂ : o₂.Preserves o' κ₂.map := fun x => by
    rw [hmap]
    exact (hκ (Φ.map x)).comp (Φ.preserves x) (κ.contMDiff_map.mdifferentiable (by simp) _)
      (Φ.contMDiff_map.mdifferentiable (by simp) x)
  have hne₂ : (range κ₂.map)ᶜ.Nonempty := ⟨p, fun ⟨x, hx⟩ => hp ⟨Φ.map x, by
    rw [← hx, hmap]
    rfl⟩⟩
  obtain ⟨fD, hfD, heq⟩ := exists_discModel κ Φ κ₂ hmap hg₀ hκ hne hp hcap hκ₂ hne₂ hci hcr μ hμ
    hx₀ δ hδ E k hg hS hS₂ hE heC hfC
  exact ⟨S₂, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, o₂, Φ,
    κ₂, hmap, hκ₂, hne₂, _, fD, discSection_mk κ Φ κ₂ hmap hg₀ hκ hne hp hcap hκ₂ hne₂, hfD, heq⟩

end StableMappingClass.Recon
