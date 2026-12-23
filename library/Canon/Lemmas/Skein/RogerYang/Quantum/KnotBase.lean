/-
The skein algebra of the punctured surface modulo scalar loops around the punctures.
-/
import Canon.Lemmas.Skein.ChebyshevFrobenius.CurveTransfer
import Canon.Lemmas.Skein.ChebyshevFrobenius.PunctureClass
import Canon.Lemmas.Skein.FiniteGeneration.ModelTransfer
import Canon.Lemmas.Skein.Peripheral.AddLoops
import Canon.Lemmas.Skein.RogerYang.Quantum.PeripheralQuotient
import Canon.Lemmas.Surface.PuncturedType
import Canon.Surface.PeripheralAround

/-!
# The target of the induction on ends

On the surface `U` without the punctures, the classes of the small loops around the punctures do
not depend on the loops and are central.  Setting them equal to a scalar gives the target of the
induction on pairs of ends; it has no torsion by regular scalars, as is seen on a copy of `U`
over the half-plane.

## Main definitions

* `Skein.RogerYang.Quantum.loopSubmodule`: the span of the `(P v - δ) y`.

## Main results

* `Skein.RogerYang.Quantum.exists_peripheralClass`: the classes of the small loops.
* `Skein.RogerYang.Quantum.mem_loopSubmodule_of_smul_mem`: no torsion.
-/

open scoped Manifold ContDiff
open Set Function

noncomputable section

namespace Skein.RogerYang.Quantum

/-- The span of the products of the `P v - δ`. -/
def loopSubmodule {R B V : Type*} [CommRing R] [Ring B] [Algebra R B] (P : V → B) (δ : R) :
    Submodule R B :=
  ⨆ v, LinearMap.range (LinearMap.mulLeft R (P v) - δ • LinearMap.id)

theorem mul_sub_smul_mem_loopSubmodule {R B V : Type*} [CommRing R] [Ring B] [Algebra R B]
    (P : V → B) (δ : R) (v : V) (y : B) : P v * y - δ • y ∈ loopSubmodule P δ :=
  Submodule.mem_iSup_of_mem v ⟨y, rfl⟩

variable {Sbar : Type*} [TopologicalSpace Sbar] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) Sbar]
  [IsManifold (𝓡 2) ∞ Sbar] [T2Space Sbar] {V : Set Sbar} {U : TopologicalSpace.Opens Sbar}

/-- The value at each puncture is the class of every smooth small loop around it. -/
def IsPeripheralClass (o : Manifold.Orientation (𝓡 2) Sbar) (R : Type*) [CommRing R] (A : Rˣ)
    (P : V → Skein.SkeinModule (thickenedOrientation (o.restrictOpens U)) R A) : Prop :=
  ∀ (v : V) (γ : C(Circle, U)), Injective γ →
    ContMDiff 𝓘(ℝ, ℝ) (𝓡 2) ∞ (fun t : ℝ => γ (Circle.exp t)) →
    (∀ t : ℝ, mfderiv 𝓘(ℝ, ℝ) (𝓡 2) (fun t : ℝ => γ (Circle.exp t)) t ≠ 0) →
    Surface.IsPeripheralLoopAround V v.1 (Subtype.val '' range γ) →
      curveClass (o.restrictOpens U) R A (range γ) = P v

variable {g n : ℕ}

/-- **The classes of the small loops around the punctures.** -/
theorem exists_peripheralClass (o : Manifold.Orientation (𝓡 2) Sbar) (R : Type*) [CommRing R]
    (A : Rˣ) (hS : Surface.IsPuncturedSurface (Subtype.val : U → Sbar) g n)
    (hV : (range (Subtype.val : U → Sbar))ᶜ = V) :
    ∃ P : V → Skein.SkeinModule (thickenedOrientation (o.restrictOpens U)) R A,
      IsPeripheralClass o R A P ∧ ∀ v, P v ∈
        Subalgebra.center R (Skein.SkeinModule (thickenedOrientation (o.restrictOpens U)) R A) ∧
        ∃ γ : C(Circle, U), Injective γ ∧
          ContMDiff 𝓘(ℝ, ℝ) (𝓡 2) ∞ (fun t : ℝ => γ (Circle.exp t)) ∧
          (∀ t : ℝ, mfderiv 𝓘(ℝ, ℝ) (𝓡 2) (fun t : ℝ => γ (Circle.exp t)) t ≠ 0) ∧
          Surface.IsPeripheralLoopAround V v.1 (Subtype.val '' range γ) ∧
          P v = curveClass (o.restrictOpens U) R A (range γ) := by
  subst hV
  have h : ∀ v : ↥(range (Subtype.val : U → Sbar))ᶜ, ∃ γ : C(Circle, U), Injective γ ∧
      ContMDiff 𝓘(ℝ, ℝ) (𝓡 2) ∞ (fun t : ℝ => γ (Circle.exp t)) ∧
      (∀ t : ℝ, mfderiv 𝓘(ℝ, ℝ) (𝓡 2) (fun t : ℝ => γ (Circle.exp t)) t ≠ 0) ∧
      Surface.IsPeripheralLoopAround (range (Subtype.val : U → Sbar))ᶜ v.1
        (Subtype.val '' range γ) := fun v => by
    obtain ⟨γ, hinj, hsm, himm, -, f, hf, hfC, hfV, -⟩ :=
      KCF.exists_smooth_isPeripheralLoopAround (o.restrictOpens U) (Subtype.val : U → Sbar) hS v.2
        (U := Set.univ) Filter.univ_mem
    exact ⟨γ, hinj, hsm, himm, Surface.isPeripheralLoopAround_iff.2
      ⟨fun h => v.2 (image_subset_range _ _ h), f, hf, hfC, hfV⟩⟩
  choose γ hinj hsm himm hper using h
  refine ⟨fun v => curveClass (o.restrictOpens U) R A (range (γ v)),
    fun v γ' hinj' hsm' himm' hper' => ?_, fun v => ⟨?_, γ v, hinj v, hsm v, himm v, hper v, rfl⟩⟩
  · exact KCF.curveClass_eq_of_isPeripheralLoopAround (o.restrictOpens U) A _ hS v.2 γ' (γ v) hinj'
      hsm' himm' (fun _ => BoundarylessManifold.isInteriorPoint) hper' (hinj v) (hsm v) (himm v)
      (fun _ => BoundarylessManifold.isInteriorPoint) (hper v)
  · exact KCF.curveClass_mem_center_of_isPeripheralLoopAround (o.restrictOpens U) A _ hS v.2 (γ v)
      (hinj v) (hsm v) (himm v) (fun _ => BoundarylessManifold.isInteriorPoint) (hper v)

/-- **No torsion in the target.**  A regular scalar can be cancelled modulo the span of the
`(P v - δ) y`. -/
theorem mem_loopSubmodule_of_smul_mem (o : Manifold.Orientation (𝓡 2) Sbar) {R : Type*}
    [CommRing R] [Nontrivial R] {A : Rˣ}
    (hS : Surface.IsPuncturedSurface (Subtype.val : U → Sbar) g n)
    (hgs : (range (Subtype.val : U → Sbar))ᶜ.Nonempty → 2 < 2 * g + n)
    (hV : (range (Subtype.val : U → Sbar))ᶜ = V)
    {P : V → Skein.SkeinModule (thickenedOrientation (o.restrictOpens U)) R A}
    (hP : IsPeripheralClass o R A P) (δ : R) {t : R} (ht : IsSMulRegular R t)
    {x : Skein.SkeinModule (thickenedOrientation (o.restrictOpens U)) R A}
    (hx : t • x ∈ loopSubmodule P δ) : x ∈ loopSubmodule P δ := by
  classical
  subst hV
  obtain ⟨F₀, _, _, _, o₀, Φ, hF₀, hΦ⟩ :=
    exists_halfSpace_model (o.restrictOpens U) hS.isOfType
  have := hF₀.t2Space
  have := hF₀.boundarylessManifold (𝓡∂ 2)
  let Ψ : SkeinAlgebra (o.restrictOpens U) R A ≃ₐ[R] SkeinAlgebra o₀ R A :=
    SkeinAlgebra.mapAlgEquiv Φ hΦ
  let ι₀ : F₀ → Sbar := Subtype.val ∘ Φ.symm
  have hr : range ι₀ = range (Subtype.val : U → Sbar) :=
    Φ.symm.surjective.range_comp (Subtype.val : U → Sbar)
  have hS₀ : Surface.IsPuncturedSurface ι₀ g n := hS.comp_homeomorph Φ.symm.toHomeomorph
  let e : ↥(range ι₀)ᶜ ≃ ↥(range (Subtype.val : U → Sbar))ᶜ :=
    Equiv.setCongr (congrArg compl hr)
  let _ : Fintype ↥(range ι₀)ᶜ := hS₀.2.2.1.fintype
  have hgs₀ : (range ι₀)ᶜ.Nonempty → ¬(g = 0 ∧ n ≤ 2) := fun hne => by
    have := hgs (hr ▸ hne)
    omega
  obtain ⟨P', hP', hP's⟩ := exists_peripheralClass o R A hS rfl
  have hPP : P = P' := funext fun v => by
    obtain ⟨-, γ, hinj, hsm, himm, hper, hPv⟩ := hP's v
    rw [hPv, hP v γ hinj hsm himm hper]
  subst hPP
  let P₀ : ↥(range ι₀)ᶜ → Subalgebra.center R (SkeinAlgebra o₀ R A) := fun v =>
    ⟨Ψ (P (e v)), MulEquivClass.apply_mem_center Ψ (hP's (e v)).1⟩
  have hP₀ : ∀ v : ↥(range ι₀)ᶜ, ∃ C : Set F₀, Surface.IsSmoothSimpleClosedCurve C ∧
      Surface.IsPeripheralLoopAround (range ι₀)ᶜ (v : Sbar) (ι₀ '' C) ∧
      (P₀ v : SkeinAlgebra o₀ R A) = curveClass o₀ R A C := fun v => by
    obtain ⟨-, γ, hinj, hsm, himm, hper, hPv⟩ := hP's (e v)
    refine ⟨range fun z => Φ (γ z), Surface.isSmoothSimpleClosedCurve_iff_exists_circle.2
      ⟨(Φ.toHomeomorph : C(U, F₀)).comp γ, Φ.injective.comp hinj,
        KCF.contMDiff_diffeomorph_comp_circle Φ hsm,
        KCF.mfderiv_diffeomorph_comp_circle_ne_zero Φ hsm himm,
        fun _ => BoundarylessManifold.isInteriorPoint, rfl⟩, ?_, ?_⟩
    · have himage : ι₀ '' range (fun z => Φ (γ z)) = Subtype.val '' range γ := by
        rw [← range_comp, ← range_comp]
        exact congrArg range (funext fun z => congrArg Subtype.val (Φ.symm_apply_apply (γ z)))
      rw [himage]
      exact (congrArg
        (fun W => Surface.IsPeripheralLoopAround W (v : Sbar) (Subtype.val '' range γ))
        (congrArg compl hr)).mpr hper
    · change Ψ (P (e v)) = _
      rw [hPv]
      exact KCF.mapAlgEquiv_curveClass_range Φ hΦ γ hinj hsm himm
        fun _ => BoundarylessManifold.isInteriorPoint
  -- the two spans correspond
  have hmap : (loopSubmodule P δ).map Ψ.toLinearMap =
      ⨆ v, LinearMap.range (LinearMap.mulLeft R (P₀ v : SkeinAlgebra o₀ R A) -
        δ • LinearMap.id) := by
    rw [loopSubmodule, Submodule.map_iSup, ← e.iSup_comp]
    refine iSup_congr fun v => ?_
    have hc : Ψ.toLinearMap ∘ₗ (LinearMap.mulLeft R (P (e v)) - δ • LinearMap.id) =
        (LinearMap.mulLeft R (P₀ v : SkeinAlgebra o₀ R A) - δ • LinearMap.id) ∘ₗ
          Ψ.toLinearMap := LinearMap.ext fun y => by
      change Ψ (P (e v) * y - δ • y) = Ψ (P (e v)) * Ψ y - δ • Ψ y
      rw [map_sub, map_mul, map_smul]
    rw [← LinearMap.range_comp, hc, LinearMap.range_comp_of_range_eq_top]
    exact LinearMap.range_eq_top.2 Ψ.surjective
  have h1 : t • Ψ x ∈ (loopSubmodule P δ).map Ψ.toLinearMap := ⟨t • x, hx, map_smul Ψ t x⟩
  rw [hmap] at h1
  have h2 := ThreadedDiagram.mem_iSup_range_of_smul_mem o₀ R A hS₀ hgs₀ P₀ hP₀ δ ht h1
  rw [← hmap] at h2
  obtain ⟨y, hy, hyx⟩ := h2
  exact Ψ.injective hyx ▸ hy

end Skein.RogerYang.Quantum
