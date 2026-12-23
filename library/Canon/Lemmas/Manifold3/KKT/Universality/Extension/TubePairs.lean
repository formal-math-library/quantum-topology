/-
Pairs of a point of a solid torus and a point of the manifold, covered by the cylinder.
-/
import Canon.Knot.Tube
import Canon.Lemmas.Knot.TubeTopology
import Canon.Lemmas.Manifold.InteriorInverse
import Canon.Lemmas.Manifold3.KKT.Universality.Extension.Descent
import Canon.Lemmas.Manifold3.KKT.Universality.Extension.Periodic
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# Pairs with the first point in a solid torus

The pairs with first point in the solid torus of a component of a tube and second point anywhere
are covered by `(M × ℂ) × ℝ`, a point `((y, w), θ)` going to `(T i (θ, w), y)`.  This map is a
local diffeomorphism, and forms of period `2π` in `θ` descend along it.

## Main definitions and results

* `Knot.Tube.pairMap T i`: the map.
* `Knot.Tube.isLocalDiffeomorphAt_pairMap`.
* `Knot.Tube.isDescending_pairMap`: periodic forms descend.
* `Knot.Tube.image_pairMap`: the image of a product.
-/

open Set Filter Function
open scoped Manifold ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace Knot.Tube

open Manifold


variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {n : ℕ}
    {L : Knot.Link (𝓡 3) M n}
  (T : Tube L) (i : Fin n)

/-- The point `((y, w), θ)` goes to the pair `(T i (θ, w), y)`. -/
def pairMap (p : (M × ℂ) × ℝ) : M × M := (T i (p.2, p.1.2), p.1.1)

/-- The map is smooth. -/
theorem contMDiff_pairMap :
    ContMDiff (((𝓡 3).prod 𝓘(ℝ, ℂ)).prod 𝓘(ℝ)) ((𝓡 3).prod (𝓡 3)) ∞ (T.pairMap i) :=
  ((T.contMDiff i).comp (contMDiff_snd.prodMk (contMDiff_snd.comp contMDiff_fst))).prodMk
    (contMDiff_fst.comp contMDiff_fst)

/-- The differential of the map. -/
theorem mfderiv_pairMap_apply (p : (M × ℂ) × ℝ) (v : ((EuclideanSpace ℝ (Fin 3)) × ℂ) × ℝ) :
    (show ((EuclideanSpace ℝ (Fin 3)) × ℂ) × ℝ →L[ℝ] (EuclideanSpace ℝ (Fin 3)) ×
        (EuclideanSpace ℝ (Fin 3)) from
      mfderiv (((𝓡 3).prod 𝓘(ℝ, ℂ)).prod 𝓘(ℝ)) ((𝓡 3).prod (𝓡 3)) (T.pairMap i) p) v =
      ((show ℝ × ℂ →L[ℝ] (EuclideanSpace ℝ (Fin 3)) from
        mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) (T i) (p.2, p.1.2)) (v.2, v.1.2), v.1.1) := by
  have h1 : MDifferentiableAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) (T i) (p.2, p.1.2) :=
    (T.contMDiff i).mdifferentiableAt (by simp)
  have hw : HasMFDerivAt (((𝓡 3).prod 𝓘(ℝ, ℂ)).prod 𝓘(ℝ)) 𝓘(ℝ, ℂ)
      (fun q : (M × ℂ) × ℝ => q.1.2) p _ :=
    (hasMFDerivAt_snd (I := 𝓡 3) (I' := 𝓘(ℝ, ℂ)) p.1).comp p
      (hasMFDerivAt_fst (I := (𝓡 3).prod 𝓘(ℝ, ℂ)) (I' := 𝓘(ℝ)) p)
  have hy : HasMFDerivAt (((𝓡 3).prod 𝓘(ℝ, ℂ)).prod 𝓘(ℝ)) (𝓡 3)
      (fun q : (M × ℂ) × ℝ => q.1.1) p _ :=
    (hasMFDerivAt_fst (I := 𝓡 3) (I' := 𝓘(ℝ, ℂ)) p.1).comp p
      (hasMFDerivAt_fst (I := (𝓡 3).prod 𝓘(ℝ, ℂ)) (I' := 𝓘(ℝ)) p)
  have h := ((h1.hasMFDerivAt.comp p
    ((hasMFDerivAt_snd (I := (𝓡 3).prod 𝓘(ℝ, ℂ)) (I' := 𝓘(ℝ)) p).prodMk hw)).prodMk hy).mfderiv
  exact congrArg (fun A : ((EuclideanSpace ℝ (Fin 3)) × ℂ) × ℝ →L[ℝ] (EuclideanSpace ℝ (Fin 3)) ×
      (EuclideanSpace ℝ (Fin 3)) => A v) h

variable [IsManifold (𝓡 3) ∞ M]

/-- The map is a local diffeomorphism. -/
theorem isLocalDiffeomorphAt_pairMap (p : (M × ℂ) × ℝ) :
    IsLocalDiffeomorphAt (((𝓡 3).prod 𝓘(ℝ, ℂ)).prod 𝓘(ℝ)) ((𝓡 3).prod (𝓡 3)) ∞
      (T.pairMap i) p := by
  set A : ℝ × ℂ →L[ℝ] (EuclideanSpace ℝ (Fin 3)) := mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) (T i)
      (p.2, p.1.2)
  have hinj : Injective A := T.mfderiv_injective i _
  have hA : Surjective A :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := A.toLinearMap)
      (by simp [Complex.finrank_real_complex])).1 hinj
  refine isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
    BoundarylessManifold.isInteriorPoint (Eventually.of_forall fun q => (T.contMDiff_pairMap i) q) ?_
  set D : ((EuclideanSpace ℝ (Fin 3)) × ℂ) × ℝ →L[ℝ] (EuclideanSpace ℝ (Fin 3)) ×
      (EuclideanSpace ℝ (Fin 3)) :=
    mfderiv (((𝓡 3).prod 𝓘(ℝ, ℂ)).prod 𝓘(ℝ)) ((𝓡 3).prod (𝓡 3)) (T.pairMap i) p
  have hD : ∀ v, D v = (A (v.2, v.1.2), v.1.1) := T.mfderiv_pairMap_apply i p
  show Bijective D
  refine ⟨fun v w e => ?_, fun z => ?_⟩
  · rw [hD, hD] at e
    obtain ⟨e1, e2⟩ := Prod.ext_iff.1 e
    obtain ⟨e3, e4⟩ := Prod.ext_iff.1 (hinj e1)
    exact Prod.ext (Prod.ext e2 e4) e3
  · obtain ⟨u, hu⟩ := hA z.1
    exact ⟨((z.2, u.2), u.1), by rw [hD]; exact Prod.ext hu rfl⟩

omit [IsManifold (𝓡 3) ∞ M] in
/-- The map is invariant under translations of `θ` by whole periods. -/
theorem pairMap_comp_timeShift (k : ℤ) :
    T.pairMap i ∘ timeShift (M := M × ℂ) (k * (2 * Real.pi)) = T.pairMap i := by
  funext p
  exact Prod.ext (T.apply_add_int_mul i p.2 k p.1.2) rfl

omit [IsManifold (𝓡 3) ∞ M] in
/-- Two points with the same image differ by whole periods in `θ`. -/
theorem exists_int_of_pairMap_eq {p q : (M × ℂ) × ℝ} (h : T.pairMap i p = T.pairMap i q) :
    ∃ k : ℤ, q = timeShift (k * (2 * Real.pi)) p := by
  obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h
  obtain ⟨-, hw, k, hk⟩ := T.injective h1
  exact ⟨-k, Prod.ext (Prod.ext h2.symm hw.symm) (by
    show q.2 = p.2 + ((-k : ℤ) : ℝ) * (2 * Real.pi)
    push_cast
    linarith)⟩

/-- **Periodic forms descend** along the map. -/
theorem isDescending_pairMap {k : ℕ} {U : Set (M × ℂ)}
    {α : (p : (M × ℂ) × ℝ) →
      TangentSpace (((𝓡 3).prod 𝓘(ℝ, ℂ)).prod 𝓘(ℝ)) p [⋀^Fin k]→L[ℝ] ℝ}
    (hα : IsTimePeriodic (I := (𝓡 3).prod 𝓘(ℝ, ℂ)) U (2 * Real.pi) α) :
    IsDescending (((𝓡 3).prod 𝓘(ℝ, ℂ)).prod 𝓘(ℝ)) ((𝓡 3).prod (𝓡 3)) (T.pairMap i)
      (U ×ˢ univ) α := by
  intro p hp q _ hpq v w hvw
  obtain ⟨m, rfl⟩ := T.exists_int_of_pairMap_eq i hpq
  have hv : v = w := funext fun j => by
    have hc := congrArg (fun A : ((EuclideanSpace ℝ (Fin 3)) × ℂ) × ℝ →L[ℝ]
        (EuclideanSpace ℝ (Fin 3)) × (EuclideanSpace ℝ (Fin 3)) => A (w j))
      (mfderiv_comp p ((T.contMDiff_pairMap i).mdifferentiableAt (by simp))
        ((contMDiff_timeShift (I := (𝓡 3).prod 𝓘(ℝ, ℂ)) (m * (2 * Real.pi))).mdifferentiableAt
          (x := p) (by simp)))
    rw [T.pairMap_comp_timeShift] at hc
    refine (bijective_mfderiv_of_isLocalDiffeomorphAt (T.isLocalDiffeomorphAt_pairMap i p)).1 ?_
    refine (hvw j).trans (Eq.trans ?_ hc.symm)
    exact congrArg (show ((EuclideanSpace ℝ (Fin 3)) × ℂ) × ℝ →L[ℝ] (EuclideanSpace ℝ (Fin 3)) ×
        (EuclideanSpace ℝ (Fin 3)) from
      mfderiv (((𝓡 3).prod 𝓘(ℝ, ℂ)).prod 𝓘(ℝ)) ((𝓡 3).prod (𝓡 3)) (T.pairMap i)
        (timeShift (m * (2 * Real.pi)) p))
      (congrArg (fun A : ((EuclideanSpace ℝ (Fin 3)) × ℂ) × ℝ →L[ℝ] ((EuclideanSpace ℝ (Fin 3)) × ℂ)
          × ℝ => A (w j))
        (mfderiv_timeShift (I := (𝓡 3).prod 𝓘(ℝ, ℂ)) (m * (2 * Real.pi)) p)).symm
  subst hv
  exact congrArg (fun A : (((EuclideanSpace ℝ (Fin 3)) × ℂ) × ℝ) [⋀^Fin k]→L[ℝ] ℝ => A v)
    (((show Function.Periodic
        (fun t => (show (((EuclideanSpace ℝ (Fin 3)) × ℂ) × ℝ) [⋀^Fin k]→L[ℝ] ℝ from α (p.1, t)))
      (2 * Real.pi) from fun t => hα p.1 hp.1 t).int_mul m) p.2).symm

omit [IsManifold (𝓡 3) ∞ M] in
/-- The image of a product. -/
theorem image_pairMap (U : Set M) (A : Set ℂ) :
    T.pairMap i '' ((U ×ˢ A) ×ˢ univ) = (T i '' (univ ×ˢ A)) ×ˢ U := by
  ext ⟨x, y⟩
  constructor
  · rintro ⟨p, hp, e⟩
    obtain ⟨e1, e2⟩ := Prod.ext_iff.1 e
    exact ⟨⟨(p.2, p.1.2), ⟨mem_univ _, hp.1.2⟩, e1⟩, e2 ▸ hp.1.1⟩
  · rintro ⟨⟨q, hq, rfl⟩, hy⟩
    exact ⟨((y, q.2), q.1), ⟨⟨hy, hq.2⟩, mem_univ _⟩, rfl⟩

end Knot.Tube
