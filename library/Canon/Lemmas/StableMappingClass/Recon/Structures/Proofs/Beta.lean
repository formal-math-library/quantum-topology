/-
The map from orbits of complex structures to the space of framed curves.
-/
import Canon.Lemmas.HigherCat.ExtendedSingular
import Canon.Lemmas.StableMappingClass.Recon.Framed.MetricCurves
import Canon.Lemmas.StableMappingClass.Recon.Structures.Proofs.Orbits

/-!
# From complex structures to framed curves

A metric on the closed surface, with the centres of the discs of a capping as marks and the
first vectors of their parametrisations, is a framed curve.  An extended diffeomorphism is the
identity near the centres, so the class only depends on the orbit: when it varies continuously
along families the orbits map to the singular simplices of any space receiving the space of framed
curves.

## Main definitions

* `StableMappingClass.Recon.capVector κ`: the vectors at the centres.
* `StableMappingClass.Recon.orbitPoint`: the class at one parameter of a family.
* `StableMappingClass.Recon.orbitsToSing`: the map of simplicial sets.

## Main results

* `StableMappingClass.Recon.isConformal_pullFamily`: acting keeps the complex structure.
* `StableMappingClass.Recon.orbitPoint_pullFamily`: the class is invariant.
-/

open CategoryTheory Opposite Set Filter Topology Function HigherBord
open StableMappingClass.Classifying
open scoped Manifold ContDiff Simplicial

noncomputable section

namespace StableMappingClass.Recon

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  {X : Type} [TopologicalSpace X] [ChartedSpace Plane X] [IsManifold (𝓡 2) ∞ X] {n : ℕ}
  (κ : QuantumRep.Capping S X n)

/-- The centre of a disc. -/
def capMark (j : Fin n) : X :=
  κ.disc j 0

/-- The first vector of the parametrisation at the centre of a disc. -/
def capVector (j : Fin n) : Plane :=
  planeDeriv (κ.disc j) 0 (planeBasis 0)

omit [IsManifold (𝓡 2) ∞ X] in
/-- The centres are distinct. -/
theorem injective_capMark : Injective (capMark κ) :=
  fun _ _ h => (κ.eq_of_disc_eq h).1

omit [IsManifold (𝓡 2) ∞ X] in
/-- The centres lie off the bordered surface. -/
theorem capMark_notMem_range (j : Fin n) : capMark κ j ∉ range κ.map := by
  rw [κ.range_map, mem_compl_iff, not_not, mem_iUnion]
  exact ⟨j, 0, Metric.mem_ball_self one_pos, rfl⟩

omit [IsManifold (𝓡 2) ∞ X] in
/-- The vectors are not zero. -/
theorem capVector_ne_zero (j : Fin n) : capVector κ j ≠ 0 := fun h =>
  planeBasis.ne_zero 0 ((κ.bijective_mfderiv_disc j 0).1 (h.trans (map_zero _).symm))

variable [T2Space S] [CompactSpace S] [IsManifold (𝓡∂ 2) ∞ S]
  {o : Manifold.Orientation (𝓡∂ 2) S} [T2Space X] [CompactSpace X]
  {o' : Manifold.Orientation (𝓡 2) X} {g₀ : MetricField X} {l : ℕ}

omit [T2Space X] [CompactSpace X] [CompactSpace S] [T2Space S] [IsManifold (𝓡∂ 2) ∞ S]
  [IsManifold (𝓡 2) ∞ X] in
/-- The members of families of normalised metrics are metrics. -/
theorem isMetric_of_good {g : X → ExtSimplex l → PlaneForm} (hg : (metricClass g₀).good l g)
    (s : ExtSimplex l) : IsMetric fun x => g x s := by
  have e : ambientFamily g s.1 = fun x => g x s :=
    funext fun x => congrArg (g x) (simplexPoint_val s)
  exact e ▸ hg.1.isMetric (mem_univ s.1)

variable (hg₀ : ∀ (P : Type) [NormedAddCommGroup P] [NormedSpace ℝ P],
  IsMetricFamilyOn (univ : Set P) fun _ => g₀) (hκ : o.Preserves o' κ.map)

omit [CompactSpace X] in
include hg₀ hκ in
/-- **Acting keeps the complex structure**: the extended diffeomorphism is conformal. -/
theorem isConformal_pullFamily (a : diffeoFamilies o l) {g : X → ExtSimplex l → PlaneForm}
    (hg : (metricClass g₀).good l g) (s : ExtSimplex l) :
    IsConformal o' o' (fun x => pullFamily κ g₀ a g x s) (fun x => g x s)
      (extendHomeo κ.contMDiff_map κ.injective_map κ.bijective_mfderiv_map ((a⁻¹).1 s)) := by
  refine ⟨(contMDiff_extendedFamily_apply κ a⁻¹ s).of_le (by simp),
    preserves_extendMap κ.contMDiff_map κ.injective_map κ.bijective_mfderiv_map hκ
      ((a⁻¹).1 s).2.1.1.1.1 ((a⁻¹).1 s).2.1.1.1.2.2 ((a⁻¹).1 s).2.2,
    fun x => ⟨_, Real.sqrt_pos.2 (div_pos
      (formDet_pos ((hg₀ ℝ).symm 0 trivial x) ((hg₀ ℝ).pos 0 trivial x))
      (formDet_pos (b := pullbackField (extendedFamily κ a⁻¹ s) (fun y => g y s) x) ?_ ?_)), rfl⟩⟩
  · exact fun u v => (isMetric_of_good hg s).symm 0 trivial _ _ _
  · exact fun u hu => (isMetric_of_good hg s).pos 0 trivial _ _ fun h0 => hu
      (injective_planeDeriv_extendedFamily κ a⁻¹ s x (h0.trans (map_zero _).symm))

variable {G : ℕ} [ConnectedSpace X] (hgen : Surface.genus X = G) (hst : 3 ≤ 2 * G + n)

variable (o') in
/-- The class of the framed curve at one parameter of a family of normalised metrics. -/
def orbitPoint {g : X → ExtSimplex l → PlaneForm} (hg : (metricClass g₀).good l g)
    (s : ExtSimplex l) : FramedModuli G n :=
  FramedModuli.mk (framedOfMetric o' (isMetric_of_good hg s) hgen (capMark κ)
    (injective_capMark κ) hst (capVector κ) (capVector_ne_zero κ))

include hg₀ hκ in
/-- **The class only depends on the orbit.** -/
theorem orbitPoint_pullFamily (a : diffeoFamilies o l) {g : X → ExtSimplex l → PlaneForm}
    (hg : (metricClass g₀).good l g) (s : ExtSimplex l) :
    orbitPoint κ o' hgen hst (good_pullFamily κ hg₀ a hg) s = orbitPoint κ o' hgen hst hg s := by
  have hid : ∀ j, StableMappingClass.extendMap κ.map ⇑((a⁻¹).1 s : S ≃ₜ S)
      =ᶠ[𝓝 (capMark κ j)] id := fun j =>
    extendMap_eventuallyEq_id_of_notMem κ.contMDiff_map.continuous _ (capMark_notMem_range κ j)
  refine (isConformal_pullFamily κ hg₀ hκ a hg s).mk_framedOfMetric_eq
    (fun j => (hid j).eq_of_nhds) fun j => ?_
  change mfderiv (𝓡 2) (𝓡 2) (StableMappingClass.extendMap κ.map ⇑((a⁻¹).1 s : S ≃ₜ S))
    (capMark κ j) (capVector κ j) = capVector κ j
  rw [(hid j).mfderiv_eq, mfderiv_id]
  rfl

variable {Y : Type} [TopologicalSpace Y] (e : C(FramedModuli G n, Y))
  (hcont : ∀ (l : ℕ) (g : X → ExtSimplex l → PlaneForm) (hg : (metricClass g₀).good l g),
    Continuous (orbitPoint κ o' hgen hst hg))

/-- The singular simplex of a family. -/
def familyToSing {d : SimplexCategoryᵒᵖ} (g : (metricClass g₀).toSSet.obj d) :
    (TopCat.toSSet.obj (TopCat.of Y)).obj d :=
  ((TopCat.of Y).toSSetObjEquiv d).symm
    ((e.comp ⟨orbitPoint κ o' hgen hst g.2, hcont _ g.1 g.2⟩).comp
      (HigherCat.stdSimplexIncl d.unop.len))

omit [T2Space S] [CompactSpace S] [IsManifold (𝓡∂ 2) ∞ S] in
/-- The value of the singular simplex of a family. -/
theorem familyToSing_apply {d : SimplexCategoryᵒᵖ} (g : (metricClass g₀).toSSet.obj d)
    (x : stdSimplex ℝ (Fin (d.unop.len + 1))) :
    (TopCat.of Y).toSSetObjEquiv d (familyToSing κ hgen hst e hcont g) x =
      e (orbitPoint κ o' hgen hst g.2 (ExtSimplex.ofStdSimplex x)) := by
  rw [familyToSing, Equiv.apply_symm_apply]
  rfl

include hκ in
/-- **The map from orbits to singular simplices.** -/
def orbitsToSing : metricOrbits o κ hg₀ ⟶ TopCat.toSSet.obj (TopCat.of Y) where
  app d := ↾(Quotient.lift (familyToSing κ hgen hst e hcont) fun g g' h => by
    obtain ⟨a, ha⟩ := h
    obtain ⟨g', hg'⟩ := g'
    subst ha
    apply ((TopCat.of Y).toSSetObjEquiv d).injective
    ext x
    refine ((familyToSing_apply κ hgen hst e hcont g x).trans ?_).trans
      (familyToSing_apply κ hgen hst e hcont ⟨_, hg'⟩ x).symm
    exact congrArg e (orbitPoint_pullFamily κ hg₀ hκ hgen hst a g.2 _).symm)
  naturality d d' θ := by
    ext q
    induction q using Quotient.inductionOn with
    | h g =>
      apply ((TopCat.of Y).toSSetObjEquiv d').injective
      ext x
      refine (familyToSing_apply κ hgen hst e hcont _ x).trans ?_
      refine Eq.trans ?_ (HigherCat.toSSet_map_apply (TopCat.of Y) θ _ x).symm
      refine Eq.trans ?_ (familyToSing_apply κ hgen hst e hcont g _).symm
      refine congrArg e ?_
      have hx := ExtSimplex.map_ofStdSimplex θ.unop.toOrderHom x
      rw [← hx]
      rfl

end StableMappingClass.Recon
