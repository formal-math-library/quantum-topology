/-
The bundle of a moving point in the moduli spaces of curves with many marks.
-/
import Canon.Lemmas.StableMappingClass.Recon.Bridge.MovingPointMarks
import Canon.Lemmas.StableMappingClass.Recon.Bundle.Proofs.CurveMaps

/-!
# The moving point with many marks

With marks fixed off the bordered surface the class of a metric and a point is a modulus with
values over a set of curves with these marks, which holds all their curves, so the bundle of the
moving point maps to the curves with one more mark over that set, over the orbits of families of
metrics.

## Main definitions

* `StableMappingClass.Recon.markedPointValue`, `StableMappingClass.Recon.markValue`: the values.
* `StableMappingClass.Recon.forgetRestrict`: forgetting the point over the set.

## Main results

* `StableMappingClass.Recon.isModulus_markedPointValue`,
  `StableMappingClass.Recon.isModulus_markValue`.
* `StableMappingClass.Recon.moduliMap_markedPoint_comp_forget`: the square over the orbits.
-/

open CategoryTheory Opposite Set Filter Topology Function HigherBord
open ModuliIntersectionData StableMappingClass.Classifying StableMappingClass.Moduli
open scoped Manifold ContDiff Simplicial

noncomputable section

namespace StableMappingClass.Recon

variable {S : Type} [TopologicalSpace S] [T2Space S] [CompactSpace S]
  [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S]
  {o : Manifold.Orientation (𝓡∂ 2) S}
  {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace Plane X]
  [IsManifold (𝓡 2) ∞ X] [ConnectedSpace X] {n₀ : ℕ} (κ : QuantumRep.Capping S X n₀)
  {g₀ : MetricField X} {o' : Manifold.Orientation (𝓡 2) X}
  (hg₀ : ∀ (P : Type) [NormedAddCommGroup P] [NormedSpace ℝ P],
    IsMetricFamilyOn (univ : Set P) fun _ => g₀)
  (hκ : o.Preserves o' κ.map) (hne : (range κ.map)ᶜ.Nonempty)
  {y₀ : X} (P : PointAction (metricAction κ hg₀ hκ hne) y₀)
  (hι : ∀ d a s y, P.move d a (s, y) = extendedMotion κ d a (s, y))

section Composites

variable {Z Z' : Type} [TopologicalSpace Z] [TopologicalSpace Z']

variable {G : ∀ g : MetricField X, IsMetric g → Z} {G' : ∀ g : MetricField X, IsMetric g → Z'}

omit [CompactSpace X] in
/-- A map of the targets carries the map of the orbits to that of the composite. -/
theorem orbitModuliMap_comp_map
    (hG : IsModulus κ o' (fun _ : PUnit => hne.some) fun g hg _ => G g hg)
    (hG' : IsModulus κ o' (fun _ : PUnit => hne.some) fun g hg _ => G' g hg) (π : C(Z, Z'))
    (hπ : ∀ g hg, π (G g hg) = G' g hg) :
    orbitModuliMap κ hg₀ hκ hne hG ≫ TopCat.toSSet.map (TopCat.ofHom π) =
      orbitModuliMap κ hg₀ hκ hne hG' := by
  ext d z
  induction z using Quotient.inductionOn with
  | h z =>
    exact congrArg ((TopCat.of Z').toSSetObjEquiv d).symm
      (show π.comp (moduliSimplex κ hG z (.const _ PUnit.unit)) =
        moduliSimplex κ hG' z (.const _ PUnit.unit) from
        ContinuousMap.ext fun s => hπ _ (isMetric_metricAt z s))

end Composites

variable {M : ModuliIntersectionData.{1}} (e : ∀ g n, M.space g n ≃ₜ StableNodalCurve.Moduli g n)
  (hr : ∀ (g n : ℕ) (σ : Equiv.Perm (Fin n)) (x : M.space g n),
    e g n (M.relabel σ x) = relabelMap g σ (e g n x))
  (hf : ∀ (g n : ℕ) (h : 2 < 2 * g + n) (x : M.space g (n + 1)),
    e g n (M.forget h x) = forgetClass h (e g (n + 1) x))
  {k n : ℕ} (hgen : Surface.genus X = k) (pt : StableNodalCurve.Moduli 0 3)
  {m : Fin (n + 1) → X} (hm : Injective m) (hst : 3 ≤ 2 * k + (n + 1)) (h : 2 < 2 * k + (n + 1))
  {U : Set (M.space k (n + 1))}
  (hU : ∀ (g : MetricField X) (hg : IsMetric g),
    (e k (n + 1)).symm (StableNodalCurve.Moduli.mk (structCurve o' hg hgen m hm hst)) ∈ U)
  {Z₁ Z₀ : Type} [TopologicalSpace Z₁] [TopologicalSpace Z₀]
  (a₁ : Z₁ ≃ₜ (M.forget h ⁻¹' U : Set (M.space k (n + 2)))) (a₀ : Z₀ ≃ₜ U)

/-- The class of a metric, the marks and a point, over the set. -/
def markedPointValue (g : MetricField X) (hg : IsMetric g) (x : X) : Z₁ :=
  a₁.symm ⟨(e k (n + 2)).symm (pointClass o' hg hgen hm hst pt x), by
    rw [mem_preimage, forget_pointClass hg hgen e hf hm hst pt x h]
    exact hU g hg⟩

/-- The class of a metric and the marks, in the set. -/
def markValue (g : MetricField X) (hg : IsMetric g) : Z₀ :=
  a₀.symm ⟨_, hU g hg⟩

/-- Forgetting the point over the set. -/
def forgetRestrict : C(Z₁, Z₀) :=
  ⟨fun z => a₀.symm ⟨M.forget h (a₁ z).1, (a₁ z).2⟩,
    a₀.symm.continuous.comp (((M.forget h).continuous.comp
      (continuous_subtype_val.comp a₁.continuous)).subtype_mk _)⟩

omit [T2Space S] [CompactSpace S] [IsManifold (𝓡∂ 2) ∞ S] in
include hf in
/-- **The class of the moving point is a modulus.** -/
theorem isModulus_markedPointValue (hmκ : ∀ i, m i ∉ range κ.map) :
    IsModulus κ o' id (markedPointValue e hf hgen pt hm hst h hU a₁) :=
  isModulus_pointClass κ hm hmκ hgen hst pt
    (W := {c | (e k (n + 2)).symm c ∈ M.forget h ⁻¹' U})
    (fun g hg x => by
      rw [mem_ofPred_eq, mem_preimage, forget_pointClass hg hgen e hf hm hst pt x h]
      exact hU g hg)
    ⟨fun c => a₁.symm ⟨(e k (n + 2)).symm c.1, c.2⟩, a₁.symm.continuous.comp
      (((e k (n + 2)).symm.continuous.comp continuous_subtype_val).subtype_mk _)⟩

omit [T2Space S] [CompactSpace S] [IsManifold (𝓡∂ 2) ∞ S] in
/-- **The class of the marks is a modulus of the metric alone.** -/
theorem isModulus_markValue (hmκ : ∀ i, m i ∉ range κ.map) :
    IsModulus κ o' (fun _ : PUnit => hne.some) fun g hg _ =>
      markValue e hgen hm hst hU a₀ g hg where
  continuous _ _ hg hc _ := a₀.symm.continuous.comp (((e k (n + 1)).symm.continuous.comp
    (continuous_mk_structCurve o' hc hg hgen continuous_const (fun _ => hm) hst)).subtype_mk _)
  invariant _ _ _f hfc hfix _ _ _ := congrArg a₀.symm (Subtype.ext (congrArg (e k (n + 1)).symm
    (hfc.mk_structCurve_eq fun i => hfix _ (hmκ i))))

include hι hf in
/-- **The square**: the map of the moving point lies over that of the orbits. -/
theorem moduliMap_markedPoint_comp_forget (hmκ : ∀ i, m i ∉ range κ.map) :
    moduliMap κ hg₀ hκ hne P hι (isModulus_markedPointValue κ e hf hgen pt hm hst h hU a₁ hmκ) ≫
        TopCat.toSSet.map (TopCat.ofHom (forgetRestrict h a₁ a₀)) =
      P.proj ≫ orbitModuliMap κ hg₀ hκ hne
        (isModulus_markValue κ hne e hgen hm hst hU a₀ hmκ) :=
  moduliMap_comp κ hg₀ hκ hne P hι _ _ _ fun g hg x => congrArg a₀.symm <| Subtype.ext <| by
    show M.forget h (a₁ (a₁.symm _)).1 = _
    rw [Homeomorph.apply_symm_apply]
    exact forget_pointClass hg hgen e hf hm hst pt x h

end StableMappingClass.Recon
