/-
Maps from the bundles of a moving point over families of complex structures to spaces of moduli.
-/
import Canon.Lemmas.StableMappingClass.Recon.Bundle.Proofs.Surface
import Canon.Lemmas.StableMappingClass.Recon.Isothermal.Invariance
import Canon.Lemmas.StableMappingClass.Recon.Pinching.Continuity

/-!
# The moving point in moduli

A function of a metric of the capped surface and a point that is continuous in families and takes
the same value on metrics and points that correspond under a conformal homeomorphism fixed off
the bordered surface gives a map from the bundle of the moving point to the singular simplices of
its target, and a function of the metric alone one from the orbits of families of metrics.  The
class of the curve with given marks is such a function: with the moving point as mark it gives the
maps of the bundles to the spaces of curves with one and with two marks.

## Main definitions

* `StableMappingClass.Recon.IsModulus`: the functions.
* `StableMappingClass.Recon.moduliMap`: the map of the bundle.
* `StableMappingClass.Recon.orbitModuliMap`: the map of the orbits.

## Main results

* `StableMappingClass.Recon.moduliMap_comp`: compatibility with maps of the targets.
* `StableMappingClass.Recon.isModulus_mk_structCurve`: the classes of curves.
-/

open CategoryTheory Opposite Set Filter Topology Function HigherBord
open StableMappingClass.Classifying
open scoped Manifold ContDiff Simplicial

noncomputable section

namespace StableMappingClass.Recon

variable {S : Type} [TopologicalSpace S] [T2Space S] [CompactSpace S]
  [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S]
  {o : Manifold.Orientation (𝓡∂ 2) S}
  {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace Plane X]
  [IsManifold (𝓡 2) ∞ X] {n : ℕ} (κ : QuantumRep.Capping S X n) {g₀ : MetricField X}
  {o' : Manifold.Orientation (𝓡 2) X}

variable (o') in
/-- A function of a metric and a point, given by a map `ι` to the surface, that is continuous in
families and invariant under conformal homeomorphisms fixed off the bordered surface. -/
structure IsModulus {Y Z : Type} [TopologicalSpace Y] [TopologicalSpace Z] (ι : Y → X)
    (F : ∀ g : MetricField X, IsMetric g → Y → Z) : Prop where
  /-- Continuity along families over the simplices. -/
  continuous : ∀ (d : SimplexCategoryᵒᵖ) (g : Simp d → MetricField X) (hg : ∀ s, IsMetric (g s)),
    (∀ x₀, ContinuousOn (fun w : Simp d × Plane => metricInChart (g w.1) x₀ w.2)
      (univ ×ˢ (extChartAt (𝓡 2) x₀).target)) →
      ∀ σ : C(Simp d, Y), Continuous fun s => F (g s) (hg s) (σ s)
  /-- Invariance under conformal homeomorphisms fixed off the bordered surface. -/
  invariant : ∀ {g g' : MetricField X} (hg : IsMetric g) (hg' : IsMetric g') (f : X ≃ₜ X),
    IsConformal o' o' g g' f → (∀ z ∉ range κ.map, f z = z) →
      ∀ y y', f (ι y) = ι y' → F g hg y = F g' hg' y'

variable {d d' : SimplexCategoryᵒᵖ}

/-- The member at a point of the simplex of a family of metrics. -/
def metricAt (g : (metricClass g₀).toSSet.obj d) (s : Simp d) : MetricField X :=
  fun x => g.1 x (ExtSimplex.ofStdSimplex s)

omit [T2Space X] [CompactSpace X] [IsManifold (𝓡 2) ∞ X] in
/-- The members are those of the family on the ambient space. -/
theorem metricAt_eq_ambientFamily (g : (metricClass g₀).toSSet.obj d) (s : Simp d) :
    metricAt g s = ambientFamily g.1 (ExtSimplex.ofStdSimplex s).1 :=
  funext fun x => (congrArg (g.1 x) (simplexPoint_val _)).symm

omit [T2Space X] [CompactSpace X] [IsManifold (𝓡 2) ∞ X] in
/-- The members are metrics. -/
theorem isMetric_metricAt (g : (metricClass g₀).toSSet.obj d) (s : Simp d) :
    IsMetric (metricAt g s) :=
  metricAt_eq_ambientFamily g s ▸ g.2.1.isMetric (mem_univ _)

omit [T2Space X] [CompactSpace X] [IsManifold (𝓡 2) ∞ X] in
/-- The members depend continuously on the point in each chart. -/
theorem continuousOn_metricAt (g : (metricClass g₀).toSSet.obj d) (x₀ : X) :
    ContinuousOn (fun w : Simp d × Plane => metricInChart (metricAt g w.1) x₀ w.2)
      (univ ×ˢ (extChartAt (𝓡 2) x₀).target) := by
  have hf : Continuous fun w : Simp d × Plane => ((ExtSimplex.ofStdSimplex w.1).1, w.2) :=
    ((continuous_subtype_val.comp ExtSimplex.continuous_ofStdSimplex).comp continuous_fst).prodMk
      continuous_snd
  refine ContinuousOn.congr (f := (fun v : (Fin (d.unop.len + 1) → ℝ) × Plane =>
      metricInChart (ambientFamily g.1 v.1) x₀ v.2) ∘
        fun w : Simp d × Plane => ((ExtSimplex.ofStdSimplex w.1).1, w.2)) ?_ fun w _ => ?_
  · exact ContinuousOn.comp (t := univ ×ˢ (extChartAt (𝓡 2) x₀).target)
      (g.2.1.contDiffOn x₀).continuousOn hf.continuousOn fun w hw => ⟨mem_univ _, hw.2⟩
  · show metricInChart (metricAt g w.1) x₀ w.2 = _
    rw [metricAt_eq_ambientFamily g w.1]
    rfl

omit [T2Space X] [CompactSpace X] [IsManifold (𝓡 2) ∞ X] in
/-- The members of a pulled back family. -/
theorem metricAt_map (θ : d ⟶ d') (g : (metricClass g₀).toSSet.obj d) (s : Simp d') :
    metricAt ((metricClass g₀).toSSet.map θ g) s = metricAt g (simpMap θ s) :=
  funext fun x => congrArg (g.1 x) (ofStdSimplex_simpMap θ s)

variable (hg₀ : ∀ (P : Type) [NormedAddCommGroup P] [NormedSpace ℝ P],
    IsMetricFamilyOn (univ : Set P) fun _ => g₀) [PreconnectedSpace X]
  (hκ : o.Preserves o' κ.map) (hne : (range κ.map)ᶜ.Nonempty)

omit [PreconnectedSpace X] [CompactSpace X] in
include hg₀ hκ in
/-- **An extended diffeomorphism is conformal** from a family of metrics to the family it moves
it to. -/
theorem isConformal_extendHomeo (a : diffeoFamilies o d.unop.len)
    {g : (metricClass g₀).toSSet.obj d} (s : Simp d) :
    IsConformal o' o' (metricAt g s)
      (fun x => pullFamily κ g₀ a g.1 x (ExtSimplex.ofStdSimplex s))
      (extendHomeo κ.contMDiff_map κ.injective_map κ.bijective_mfderiv_map
        (a.1 (ExtSimplex.ofStdSimplex s))) := by
  set t := ExtSimplex.ofStdSimplex s
  have hd : ∀ b : diffeoFamilies o d.unop.len, ContMDiff (𝓡 2) (𝓡 2) ∞ (extendedFamily κ b t) :=
    fun b => contMDiff_extendedFamily_apply κ b t
  have hd' : ∀ b, MDifferentiable (𝓡 2) (𝓡 2) (extendedFamily κ b t) :=
    fun b => (hd b).mdifferentiable (by simp)
  refine ⟨(hd a).of_le (by simp), preserves_extendMap κ.contMDiff_map κ.injective_map
    κ.bijective_mfderiv_map hκ (a.1 t).2.1.1.1.1 (a.1 t).2.1.1.1.2.2 (a.1 t).2.2, fun x => ?_⟩
  set y := extendedFamily κ a t x
  have e : extendedFamily κ a⁻¹ t ∘ extendedFamily κ a t = id := by
    funext z
    rw [comp_apply, ← extendedFamily_mul, inv_mul_cancel, extendedFamily_one]
  have hm : IsMetric (metricAt g s) := isMetric_metricAt g s
  have hpb : pullbackField (extendedFamily κ a t)
      (pullbackField (extendedFamily κ a⁻¹ t) (metricAt g s)) x = metricAt g s x := by
    rw [← pullbackField_comp _ (hd' a x) (hd' a⁻¹ _), e]
    ext u v
    show metricAt g s x ((mfderiv (𝓡 2) (𝓡 2) (id : X → X) x : Plane →L[ℝ] Plane) u)
      ((mfderiv (𝓡 2) (𝓡 2) (id : X → X) x : Plane →L[ℝ] Plane) v) = metricAt g s x u v
    rw [mfderiv_id]
    rfl
  have hpos : 0 < formDet (pullbackField (extendedFamily κ a⁻¹ t) (metricAt g s) y) :=
    formDet_pos (fun u v => hm.symm 0 trivial _ _ _) fun u hu =>
      hm.pos 0 trivial _ _ fun h0 => hu
      (injective_planeDeriv_extendedFamily κ a⁻¹ t y (h0.trans (map_zero _).symm))
  have hr : 0 < √(formDet (g₀ y) /
      formDet (pullbackField (extendedFamily κ a⁻¹ t) (metricAt g s) y)) :=
    Real.sqrt_pos.2 (div_pos (formDet_pos ((hg₀ ℝ).symm 0 trivial y) ((hg₀ ℝ).pos 0 trivial y))
      hpos)
  refine ⟨_, inv_pos.2 hr, ?_⟩
  ext u v
  have h := congrArg (fun B => B u v) hpb
  show metricAt g s x u v = _ * (_ * pullbackField (extendedFamily κ a t)
    (pullbackField (extendedFamily κ a⁻¹ t) (metricAt g s)) x u v)
  rw [h]
  exact (inv_mul_cancel_left₀ hr.ne' _).symm

variable {Y Z : Type} [TopologicalSpace Y] [TopologicalSpace Z] {ι : Y → X}
  {F : ∀ g : MetricField X, IsMetric g → Y → Z}

/-- The simplex of values of a modulus along a family of metrics and a simplex of points. -/
def moduliSimplex (hF : IsModulus κ o' ι F) (g : (metricClass g₀).toSSet.obj d)
    (σ : C(Simp d, Y)) : C(Simp d, Z) :=
  ⟨_, hF.continuous d _ (isMetric_metricAt g) (continuousOn_metricAt g) σ⟩

omit [T2Space S] [CompactSpace S] [IsManifold (𝓡∂ 2) ∞ S] [T2Space X] [CompactSpace X]
  [PreconnectedSpace X] in
/-- Values commute with the operators. -/
theorem moduliSimplex_map (hF : IsModulus κ o' ι F) (θ : d ⟶ d')
    (g : (metricClass g₀).toSSet.obj d) (σ : C(Simp d, Y)) :
    moduliSimplex κ hF ((metricClass g₀).toSSet.map θ g) (σ.comp (simpMap θ)) =
      (moduliSimplex κ hF g σ).comp (simpMap θ) :=
  ContinuousMap.ext fun s => by
    show F _ (isMetric_metricAt _ s) _ = F _ (isMetric_metricAt g (simpMap θ s)) _
    congr 1
    exact metricAt_map θ g s

omit [CompactSpace X] in
/-- Values do not change under the action. -/
theorem moduliSimplex_act (hF : IsModulus κ o' ι F) (a : (diffeoSimplicial o).obj d)
    (g : (metricClass g₀).toSSet.obj d) (σ τ : C(Simp d, Y))
    (hσ : ∀ s, extendedMotion κ d a (s, ι (σ s)) = ι (τ s)) :
    moduliSimplex κ hF ((metricAction κ hg₀ hκ hne).act d a g) τ = moduliSimplex κ hF g σ :=
  ContinuousMap.ext fun s =>
    let b : diffeoFamilies o d.unop.len := a
    (hF.invariant (isMetric_metricAt g s) (isMetric_metricAt _ s)
      (extendHomeo κ.contMDiff_map κ.injective_map κ.bijective_mfderiv_map
        (b.1 (ExtSimplex.ofStdSimplex s)))
      (isConformal_extendHomeo κ hg₀ hκ b s) (fun _ hz => extendMap_of_notMem _ _ hz) _ _
      ((extendedMotion_apply κ d b s _).symm.trans (hσ s))).symm

variable {y₀ : Y} (P : PointAction (metricAction κ hg₀ hκ hne) y₀)
  (hι : ∀ d a s y, ι (P.move d a (s, y)) = extendedMotion κ d a (s, ι y))

include hι in
/-- **The map of the bundle of a moving point given by a modulus.** -/
def moduliMap (hF : IsModulus κ o' ι F) : P.total ⟶ TopCat.toSSet.obj (TopCat.of Z) :=
  P.desc (fun d g σ => ((TopCat.of Z).toSSetObjEquiv d).symm (moduliSimplex κ hF g σ))
    (fun θ g σ => congrArg ((TopCat.of Z).toSSetObjEquiv _).symm
      (moduliSimplex_map κ hF θ g σ).symm)
    fun d a g σ => congrArg ((TopCat.of Z).toSSetObjEquiv _).symm
      (moduliSimplex_act κ hg₀ hκ hne hF a g σ _ fun s => (hι d a s (σ s)).symm)

variable {G : ∀ g : MetricField X, IsMetric g → Z}

include hne in
/-- **The map of the orbits of families of metrics given by a modulus of the metric alone**, the
point being one off the bordered surface. -/
def orbitModuliMap (hG : IsModulus κ o' (fun _ : PUnit => hne.some) fun g hg _ => G g hg) :
    metricOrbits o κ hg₀ ⟶ TopCat.toSSet.obj (TopCat.of Z) where
  app d := ↾(Quotient.lift
    (fun g => ((TopCat.of Z).toSSetObjEquiv d).symm (moduliSimplex κ hG g (.const _ PUnit.unit)))
    fun g g' ⟨a, h⟩ => by
      rw [← show (metricAction κ hg₀ hκ hne).act d a g = g' from Subtype.ext h]
      exact congrArg _ (moduliSimplex_act κ hg₀ hκ hne hG a g _ _ fun s =>
        (extendedMotion_apply κ d a s _).trans
          (extendMap_of_notMem _ _ hne.some_mem)).symm)
  naturality d d' θ := by
    ext g
    induction g using Quotient.inductionOn with
    | h g =>
      exact congrArg ((TopCat.of Z).toSSetObjEquiv d').symm
        (moduliSimplex_map κ hG θ g (.const _ PUnit.unit))

omit [CompactSpace X] in
/-- **Compatibility**: a map of the targets taking a modulus to one of the metric alone takes the
map of the bundle to that of the orbits. -/
theorem moduliMap_comp {Z' : Type} [TopologicalSpace Z']
    {F' : ∀ g : MetricField X, IsMetric g → Y → Z'}
    (hF : IsModulus κ o' ι F')
    (hG : IsModulus κ o' (fun _ : PUnit => hne.some) fun g hg _ => G g hg) (π : C(Z', Z))
    (hπ : ∀ g hg y, π (F' g hg y) = G g hg) :
    moduliMap κ hg₀ hκ hne P hι hF ≫ TopCat.toSSet.map (TopCat.ofHom π) =
      P.proj ≫ orbitModuliMap κ hg₀ hκ hne hG := by
  ext d z
  induction z using Quotient.inductionOn with
  | h z =>
    exact congrArg ((TopCat.of Z).toSSetObjEquiv d).symm
      (show π.comp (moduliSimplex κ hF z.1 z.2) = moduliSimplex κ hG z.1 (.const _ PUnit.unit) from
        ContinuousMap.ext fun s => hπ _ (isMetric_metricAt z.1 s) (z.2 s))

omit [CompactSpace X] in
/-- A map of the targets takes the map of a modulus to that of its image. -/
theorem moduliMap_map {Z' : Type} [TopologicalSpace Z']
    {F' : ∀ g : MetricField X, IsMetric g → Y → Z'} (hF : IsModulus κ o' ι F)
    (hF' : IsModulus κ o' ι F') (π : C(Z, Z')) (hπ : ∀ g hg y, π (F g hg y) = F' g hg y) :
    moduliMap κ hg₀ hκ hne P hι hF ≫ TopCat.toSSet.map (TopCat.ofHom π) =
      moduliMap κ hg₀ hκ hne P hι hF' := by
  ext d z
  induction z using Quotient.inductionOn with
  | h z =>
    exact congrArg ((TopCat.of Z').toSSetObjEquiv d).symm
      (show π.comp (moduliSimplex κ hF z.1 z.2) = moduliSimplex κ hF' z.1 z.2 from
        ContinuousMap.ext fun s => hπ _ (isMetric_metricAt z.1 s) (z.2 s))

omit [CompactSpace X] in
/-- **On the section of the base point** a modulus is one of the metric alone. -/
theorem baseSection_comp_moduliMap (hF : IsModulus κ o' ι F)
    (hG : IsModulus κ o' (fun _ : PUnit => hne.some) fun g hg _ => G g hg)
    (h : ∀ g hg, F g hg y₀ = G g hg) :
    P.baseSection ≫ moduliMap κ hg₀ hκ hne P hι hF = orbitModuliMap κ hg₀ hκ hne hG := by
  ext d q
  induction q using Quotient.inductionOn with
  | h g =>
    show (moduliMap κ hg₀ hκ hne P hι hF).app d
      (P.baseSection.app d ((metricAction κ hg₀ hκ hne).proj.app d g)) = _
    rw [show P.baseSection.app d ((metricAction κ hg₀ hκ hne).proj.app d g) =
        P.orbit g (.const _ y₀) from
      P.orbit_base_eq ((metricAction κ hg₀ hκ hne).surjective d _).choose_spec]
    exact congrArg ((TopCat.of Z).toSSetObjEquiv d).symm
      (ContinuousMap.ext fun s => h _ (isMetric_metricAt g s))

variable [ConnectedSpace X] {k m : ℕ}

omit [PreconnectedSpace X] [T2Space S] [CompactSpace S] [IsManifold (𝓡∂ 2) ∞ S] in
/-- **The class of the curve with given marks is a modulus**, in any space receiving a set that
has the classes of the smooth curves. -/
theorem isModulus_mk_structCurve {marks : Y → Fin m → X} (hmarks : Continuous marks)
    (hinj : ∀ y, Injective (marks y))
    (heq : ∀ (f : X ≃ₜ X), (∀ z ∉ range κ.map, f z = z) → ∀ y y', f (ι y) = ι y' →
      ∀ i, f (marks y i) = marks y' i)
    (hgen : Surface.genus X = k) (hst : 3 ≤ 2 * k + m) {W : Set (StableNodalCurve.Moduli k m)}
    (hW : ∀ C : StableNodalCurve k m, C.nodes = 0 → StableNodalCurve.Moduli.mk C ∈ W)
    (j : C(W, Z)) :
    IsModulus κ o' ι fun _ hg y => j ⟨StableNodalCurve.Moduli.mk
      (structCurve o' hg hgen (marks y) (hinj y) hst), hW _ rfl⟩ where
  continuous _ _ hg hc σ := j.continuous.comp ((continuous_mk_structCurve o' hc hg hgen
    (hmarks.comp σ.continuous) (fun _ => hinj _) hst).subtype_mk _)
  invariant _ _ f hf hfix y y' h :=
    congrArg j (Subtype.ext (hf.mk_structCurve_eq (heq f hfix y y' h)))

end StableMappingClass.Recon
