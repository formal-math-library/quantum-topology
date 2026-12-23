/-
The surfaces of a rigid current are the components of the current.
-/
import Canon.Lemmas.EmbeddedContact.Regular.Cylinder
import Canon.Lemmas.FloerApplications.Taubes.Signs.TranslationSolution
import Canon.Lemmas.SeibergWitten.VortexSurface.CurrentSurfaces
import Canon.Lemmas.SeibergWitten.VortexSurface.ShortOrbits

/-!
# The components of a rigid current

A rigid current consists of a curve and of cylinders over closed orbits.  The translations move the
curve, so it is no such cylinder.  Hence the components of the current are the curve and the
cylinders over the orbits in a list, each once.

## Main results

* `SeibergWitten.VortexSurface.exists_equiv_support`: **the components** of a rigid current.
-/

universe u

open EmbeddedContact FarFloer.Taubes Function Manifold Manifold3 MeasureTheory Set
open SeibergWitten.LargeField SeibergWitten.VortexLine
open scoped ContDiff

noncomputable section

namespace EmbeddedContact

variable {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [CompactSpace M] [T2Space M]
  {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
  {J : (x : M) → TangentSpace (𝓡 3) x →L[ℝ] TangentSpace (𝓡 3) x}
  {o : Manifold.Orientation (𝓡 3) M} (hα : IsContactForm o α) (hn : IsNondegenerateReeb α)
  (hJ : IsCompatibleStructure α J)
include hα hn hJ

/-- The translations do not move the cylinders over closed orbits. -/
theorem IsOrbitCylinder.normalPart_eq_zero {v : Parametrisation M} (h : IsOrbitCylinder α v)
    (hv : v.IsCurve α J) (hi : ∀ z ∈ v.interior, Injective (curveDeriv v z)) {z : v.Domain}
    (hz : z ∈ v.interior) : normalPart α J v z (1, 0) = 0 := by
  obtain ⟨h1, h2⟩ := translationField_mem_normalSections hα hn hJ (u := fun _ : Unit => v)
    (fun _ => hv) fun _ => hi
  obtain ⟨⟨E, hE, hl⟩, F, hF⟩ := isLinearOn_normalOperator hα hn hJ (u := fun _ : Unit => v)
    (fun _ => hv) (fun _ => hi) 0
  have h3 := (h.existsUnique_normalOperator_eq hα hn hJ hv (hF ▸ F.zero_mem)).unique ⟨h1, h2⟩
    ⟨hE ▸ E.zero_mem, hl.map_zero⟩
  exact (if_neg hz).symm.trans (congrFun (congrFun h3 ()) z)

/-- The curve of a rigid current is no cylinder over a closed orbit. -/
theorem RigidCurrent.not_isOrbitCylinder {d : OrientationData α J}
    {α' : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ} {X : M → ℝ × Space →L[ℝ] ℝ × Space}
    {E : TangentBundle (𝓡 3) M → M} {e : Fin 3 → (x : M) → TangentSpace (𝓡 3) x} {ι : Type*}
    {T : ι → LinearTube e} {B : ι → ℝ × ℝ → ℂ →L[ℝ] ℂ} {η : ℝ} {l : List ℝ} {p m : Set M →₀ ℕ}
    (C : RigidCurrent d α' X E T B η l p m) (hE : IsLocalAddition E) :
    ¬ IsOrbitCylinder α C.curve := fun h => by
  obtain ⟨t, t', ht, -, h1⟩ := C.translation_pos
  refine h1.ne' (mul_eq_zero_of_left ((integral_congr_ae (.of_forall fun z => ?_)).trans
    (integral_zero _ _)) _)
  have h2 : t z = 0 := by
    rw [ht.eq_normalQuotient hα hJ hE z.2, normalQuotient,
      h.normalPart_eq_zero hα hn hJ C.isFramedCurve.isCurve C.isFramedCurve.injective_curveDeriv
        z.2, ← quotientMap_apply, map_zero]
  simp [h2]

end EmbeddedContact

namespace SeibergWitten.VortexSurface

/-- The cylinder over a closed orbit as a set. -/
theorem IsOrbitGraph.curve_image_eq {Y : Type} [TopologicalSpace Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
    {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
    {α : (y : Y) → TangentSpace (𝓡 3) y [⋀^Fin 1]→L[ℝ] ℝ}
    {J : (y : Y) → TangentSpace (𝓡 3) y →L[ℝ] TangentSpace (𝓡 3) y}
    {X : Y → ℝ × Space →L[ℝ] ℝ × Space} {E : TangentBundle (𝓡 3) Y → Y}
    {C : NormalGraph α J X E} {T : LinearTube e} {A : ℝ → ℂ →L[ℝ] ℂ} {p q : C.curve.Domain}
    (h : IsOrbitGraph C T A p q) (hE : IsLocalAddition E) : C.curve.image = univ ×ˢ T.orbit := by
  have h1 : C.map = C.curve.map := by
    rw [NormalGraph.map, h.function_eq]
    exact map_constantMove_zero hE
  rw [← h.image_eq, h1, Parametrisation.image]

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y] {P : FurtherProofs.MonopoleKnot.DataPath Y}
  {o : Manifold.Orientation (𝓡 3) Y} {α α' : (y : Y) → TangentSpace (𝓡 3) y [⋀^Fin 1]→L[ℝ] ℝ}
  {J : (y : Y) → TangentSpace (𝓡 3) y →L[ℝ] TangentSpace (𝓡 3) y} {v : Y → Fin 3 → ℝ} {L L₁ : ℝ}
  {Γ : ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
    (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of Y)} {ι : Type*}
  {T : ι → LinearTube (P.frame 0)} {d : FarFloer.Taubes.OrientationData α J}

/-- **The components** of a rigid current are its curve and the cylinders over the orbits `i`. -/
theorem exists_equiv_support (hP : IsFlatPath P o α α' v L₁ T) (hα : IsContactForm o α)
    (hn : IsNondegenerateReeb α) (hJ : IsCompatibleStructure α J) (hL : L < L₁)
    (R : RigidCurrents d Γ L α' (leftMul (P.isLocalFrameOn 0) v) T) (k : Fin R.card) {n : ℕ}
    {i : Fin n → ι} (hi : Injective i)
    (hi' : ∀ j, j ∈ range i ↔ (R.current k).rest (T j).orbit ≠ 0) :
    ∃ e : Fin (n + 1) ≃ ↥(.single (R.current k).curve.image 1 +
        cylinderCurrent (R.current k).rest : Set (ℝ × Y) →₀ ℕ).support,
      (e 0 : Set (ℝ × Y)) = (R.current k).curve.image ∧
        ∀ j : Fin n, (e j.succ : Set (ℝ × Y)) = univ ×ˢ (T (i j)).orbit := by
  have h0 (j : ι) : (R.current k).curve.image ≠ univ ×ˢ (T j).orbit := fun h =>
    (R.current k).not_isOrbitCylinder hα hn hJ R.isLocalAddition
      ⟨_, ⟨_, _, hP.isReebOrbit j, LinearTube.range_core _⟩, h⟩
  let f : Fin (n + 1) → Set (ℝ × Y) :=
    Fin.cons (R.current k).curve.image fun j => univ ×ˢ (T (i j)).orbit
  have h1 : Injective f := Fin.cons_injective_iff.2 ⟨fun ⟨j, h⟩ => h0 _ h.symm, fun j j' h => hi ?_⟩
  have h2 (S) : S ∈ range f ↔ S ∈ (.single (R.current k).curve.image 1 +
      cylinderCurrent (R.current k).rest : Set (ℝ × Y) →₀ ℕ).support := by
    rw [Finsupp.mem_support_iff, Finsupp.add_apply]
    refine ⟨?_, fun h => ?_⟩
    · rintro ⟨j, rfl⟩
      refine Fin.cases ?_ (fun j => ?_) j
      · simp [f]
      · have h3 := (hi' (i j)).1 (mem_range_self j)
        rw [← cylinderCurrent_apply] at h3
        exact fun h => h3 (Nat.eq_zero_of_add_eq_zero_left h)
    · by_cases h3 : S = (R.current k).curve.image
      · exact ⟨0, h3.symm⟩
      rw [Finsupp.single_eq_of_ne h3, zero_add] at h
      obtain ⟨D, hD, rfl⟩ := Finset.mem_image.1
        (Finsupp.mapDomain_support (Finsupp.mem_support_iff.2 h))
      have hF := hP.isReebFrame
      have h4 := ((R.current k).rest_le hF.isContactForm (isTamedStructure_leftMul hF) D).1
      obtain ⟨j, rfl⟩ := hP.exists_orbit_eq_of_mem hα (R.upper k).1.2.1.1 ((R.upper k).2.trans hL)
        (Finsupp.mem_support_iff.2 fun h5 => Finsupp.mem_support_iff.1 hD (by omega) : D ∈ _)
      obtain ⟨j, rfl⟩ := (hi' j).2 (Finsupp.mem_support_iff.1 hD)
      exact ⟨j.succ, rfl⟩
  · exact ⟨(Equiv.ofInjective f h1).trans (Equiv.setCongr (Set.ext h2)), rfl, fun j => rfl⟩
  · refine injective_orbit hP.isFlatBelow.disjoint (?_ : (T (i j)).orbit = (T (i j')).orbit)
    simpa using congrArg (Prod.mk (0 : ℝ) ⁻¹' ·) h

end SeibergWitten.VortexSurface
