/-
The cotangent class of a fixed point off a bordered surface.
-/
import Canon.Lemmas.StableMappingClass.Recon.Bundle.Proofs.CurveMaps
import Canon.Lemmas.StableMappingClass.Recon.Euler.Collision.Proofs.CapPath

/-!
# The cotangent class at a point of the discs

A point of the discs of a capping has a path in the closed discs to another point, and the motion
fixes the closed discs.  So the cotangent class of the curves marked at the point vanishes on the
orbits of families of metrics, and on the section of the bundle of a moving point at that point.

## Main results

* `StableMappingClass.Recon.cohomologyMap_orbitModuliMap_capPoint_eq_zero`: on the orbits.
* `StableMappingClass.Recon.cohomologyMap_baseSection_onePoint_eq_zero`: on the section.
-/

open CategoryTheory Opposite Set Filter Topology Function HigherBord AlgebraicTopology
open ModuliIntersectionData
open StableMappingClass.Classifying StableMappingClass.Moduli
open scoped Manifold ContDiff Simplicial unitInterval

noncomputable section

namespace StableMappingClass.Recon

variable {S : Type} [TopologicalSpace S] [T2Space S] [CompactSpace S]
  [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S]
  {o : Manifold.Orientation (𝓡∂ 2) S}
  {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace Plane X]
  [IsManifold (𝓡 2) ∞ X] [ConnectedSpace X] {n : ℕ} (κ : QuantumRep.Capping S X n)
  {o' : Manifold.Orientation (𝓡 2) X} {k : ℕ} {M : ModuliIntersectionData.{1}}
  {g₀ : MetricField X}
  (hg₀ : ∀ (P : Type) [NormedAddCommGroup P] [NormedSpace ℝ P],
    IsMetricFamilyOn (univ : Set P) fun _ => g₀)
  (hκ : o.Preserves o' κ.map) (hne : (range κ.map)ᶜ.Nonempty) {Z : Type} [TopologicalSpace Z]
  (hgen : Surface.genus X = k) (hst : 3 ≤ 2 * k + 1)
  {W : Set (StableNodalCurve.Moduli k 1)}
  (hW : ∀ C : StableNodalCurve k 1, C.nodes = 0 → StableNodalCurve.Moduli.mk C ∈ W)
  (j : C(W, Z)) {p q : X} (hp : p ∉ range κ.map) (δ : Path p q)
  (hδ : ∀ t, δ t ∈ closure (range κ.map)ᶜ) (hqp : q ≠ p)

omit [T2Space S] [CompactSpace S] [IsManifold (𝓡∂ 2) ∞ S] [CompactSpace X]
  [IsManifold (𝓡 2) ∞ X] [ConnectedSpace X] in
include hp hδ hqp in
/-- The path in the closed discs is fixed by the motion. -/
theorem isEquivariantPath_capPoint :
    IsEquivariantPath κ (fun _ : PUnit => hne.some) (fun _ => ![p]) 0
      ⟨fun w => δ w.2, δ.continuous.comp continuous_snd⟩ where
  start _ := δ.source
  finish _ := by
    rintro ⟨i, hi⟩
    fin_cases i
    exact hqp (δ.target.symm.trans hi.symm)
  continuous_marks := continuous_const
  injective_marks _ := fun i j _ => Fin.ext (by omega)
  marks_eq _ hfix _ _ _ i := by
    fin_cases i
    exact hfix p hp
  path_eq f hfix _ _ _ t :=
    closure_minimal (fun z hz => hfix z hz) (isClosed_eq f.continuous continuous_id) (hδ t)

variable {a : C(Z, M.space k 1)} {e : ∀ g n, M.space g n ≃ₜ StableNodalCurve.Moduli g n}
  (hr : ∀ (g n : ℕ) (τ : Equiv.Perm (Fin n)) (x : M.space g n),
    e g n (M.relabel τ x) = relabelMap g τ (e g n x))
  (hs : ∀ (g₁ n₁ g₂ n₂ g n : ℕ) (h : g₁ + g₂ = g) (h' : n₁ + n₂ = n)
    (x : M.space g₁ (n₁ + 1)) (y : M.space g₂ (n₂ + 1)),
    e g n (M.glueSep h h' (x, y)) = glueSepMap h h' (e g₁ (n₁ + 1) x, e g₂ (n₂ + 1) y))
  (hn : ∀ (g g' n : ℕ) (h : g' + 1 = g) (x : M.space g' (n + 2)),
    e g n (M.glueNonsep h x) = glueNonsepMap h (e g' (n + 2) x))
  (hM : M.IsDeligneMumford) (ha : ∀ x, a (j x) = (e k 1).symm x.1) (pt : M.space 0 3)

include hr hs hn hM ha pt hp δ hδ hqp

/-- **At a point of the discs the cotangent class vanishes on the orbits.** -/
theorem cohomologyMap_orbitModuliMap_capPoint_eq_zero
    (hG : IsModulus κ o' (fun _ : PUnit => hne.some) fun _ hg _ => j ⟨StableNodalCurve.Moduli.mk
      (structCurve o' hg hgen ![p] (injective_of_subsingleton _) hst), hW _ rfl⟩) :
    cohomologyMap ℂ (orbitModuliMap κ hg₀ hκ hne
      (G := fun _ hg => j ⟨StableNodalCurve.Moduli.mk
        (structCurve o' hg hgen ![p] (injective_of_subsingleton _) hst), hW _ rfl⟩) hG) 2
      (simplicialClass 2 (cohomologyRingTransport ℂ a (M.psiClass (0 : Fin 1)))) = 0 :=
  cohomologyMap_orbitModuliMap_psiClass_eq_zero κ hg₀ hκ hne hgen hst hW j hM
    (isEquivariantPath_capPoint κ hne hp δ hδ hqp) hr hs hn ha pt hG

/-- **On the section at a point of the discs the cotangent class of the moving point vanishes.** -/
theorem cohomologyMap_baseSection_onePoint_eq_zero
    (P : PointAction (metricAction κ hg₀ hκ hne) p)
    (hι : ∀ d a s y, P.move d a (s, y) = extendedMotion κ d a (s, y)) :
    cohomologyMap ℂ (P.baseSection ≫
        moduliMap κ hg₀ hκ hne P hι (isModulus_onePoint κ hgen hst hW j)) 2
      (simplicialClass 2 (cohomologyRingTransport ℂ a (M.psiClass (0 : Fin 1)))) = 0 := by
  have hG := isModulus_fixedMarks κ (o' := o') (fun _ : PUnit => hne.some)
    (injective_of_subsingleton ![p]) (fun i => by fin_cases i; exact hp) hgen hst hW j
  rw [baseSection_comp_moduliMap κ hg₀ hκ hne P hι (isModulus_onePoint κ hgen hst hW j)
    (G := fun _ hg => j ⟨StableNodalCurve.Moduli.mk
      (structCurve o' hg hgen ![p] (injective_of_subsingleton _) hst), hW _ rfl⟩) hG
    fun _ _ => rfl]
  exact cohomologyMap_orbitModuliMap_capPoint_eq_zero κ hg₀ hκ hne hgen hst hW j hp δ hδ hqp
    hr hs hn hM ha pt hG

end StableMappingClass.Recon
