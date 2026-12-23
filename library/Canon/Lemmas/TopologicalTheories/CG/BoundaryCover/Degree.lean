/-
The degree of the covering of the zero surgery, and the complement pushed into the exterior.
-/
import Canon.Lemmas.TopologicalTheories.CG.BoundaryCover.Cover
import Canon.Lemmas.Knot.ExteriorRetraction

/-!
# The degree on the boundary cover

When the first homology of the branched cover is finite, a degree on the zero surgery along the
lift is determined by its value on the meridian; so it is, up to sign, the winding of the phase of
the covering of the zero surgery on the knot, and `n` times it is the winding downstairs.  The
complement of the knot, as it sits in the zero surgery, deforms into the exterior.

## Main results

* `FarTopology.CG.eq_of_apply_meridian_eq`: degrees are determined by the meridian.
* `FarTopology.CG.exists_sign_degree_eq`: a degree in terms of the covering.
* `FarTopology.CG.exists_homotopic_toSurgery_comp`: pushing into the exterior.
-/

open Set Metric Function
open scoped Manifold ContDiff
open AlgebraicTopology SingularHomology CassonGordon
open Knot.IsZeroSurgeryOfLift

noncomputable section

namespace FarTopology.CG

open Knot
open Knot.CappedTube (Sphere₃)

variable {K : Link (𝓡 3) Sphere₃ 1} {M N : Type} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] [TopologicalSpace N]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N] {n : ℕ}
  {o : Manifold.Orientation (𝓡 3) M} {p : M → Sphere₃} {oN : Manifold.Orientation (𝓡 3) N}
  {f : C(↥((p ⁻¹' K.carrier)ᶜ), N)} {μ : integralH1 N}

/-- **Degrees are determined by the meridian.** -/
theorem eq_of_apply_meridian_eq (hc : IsSmoothCyclicBranchedCover n K o p)
    (hN : IsLiftMeridian K o p oN f μ) [Finite (integralH1 M)] {d d' : integralH1 N →+ ℤ}
    (h : d μ = d' μ) : d = d' := by
  obtain ⟨Φ, hΦ, -⟩ := hc.exists_addEquiv_zeroSurgery hN
  refine AddMonoidHom.ext fun x => ?_
  have htors : ∀ a : integralH1 M, (d - d') (Φ.symm (a, 0)) = 0 := fun a => by
    set j : integralH1 M →+ ℤ := ((d - d').comp Φ.symm.toAddMonoidHom).comp (AddMonoidHom.inl _ _)
    obtain ⟨k, hk, hka⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.1 (isOfFinAddOrder_of_finite a)
    have e : k • j a = 0 := by rw [← map_nsmul, hka, map_zero]
    exact (smul_eq_zero.1 e).resolve_left hk.ne'
  have hx : Φ.symm ((Φ x).1, 0) + (Φ x).2 • μ = x := Φ.injective (by
    rw [map_add, Φ.apply_symm_apply, map_zsmul, hΦ]
    exact Prod.ext (by simp; exact zsmul_zero _) (by simp))
  have h0 : (d - d') x = 0 := by
    rw [← hx, map_add, htors, map_zsmul, AddMonoidHom.sub_apply, h, sub_self, zero_add]
    exact zsmul_zero _
  exact sub_eq_zero.1 h0

/-- The winding of an `n`-th power is `n` times that of the root. -/
theorem circleHomologyOneEquiv_map_zpowMap (k : ℤ) (c : integralH1 Circle) :
    Hurewicz.circleHomologyOneEquiv (coeffEquiv.{0} ℤ) (integralH1.map (Circle.zpowMap k) c) =
      k * Hurewicz.circleHomologyOneEquiv (coeffEquiv.{0} ℤ) c := by
  obtain ⟨a, rfl⟩ := integralH1.exists_zsmul_circleGenerator c
  rw [map_zsmul, integralH1.map_zpowMap_circleGenerator, map_zsmul, map_zsmul, map_zsmul]
  simp only [zsmul_eq_mul, Int.cast_id]
  ring

/-- **The degree of the covering.**  A degree that is one on the meridian is a sign times the
winding of the phase of the covering; `n` times it is that sign times the winding downstairs. -/
theorem exists_sign_degree_eq (hc : IsSmoothCyclicBranchedCover n K o p)
    (hN : IsLiftMeridian K o p oN f μ) [Finite (integralH1 M)] {X : Type} [TopologicalSpace X]
    {U : C(X, Circle)} {π : C(N, X)} {φ : C(N, Circle)} (hroot : ∀ a, φ a ^ n = U (π a))
    (hunit : IsUnit (Hurewicz.circleHomologyOneEquiv (coeffEquiv.{0} ℤ) (integralH1.map φ μ)))
    {d : integralH1 N →+ ℤ} (hd : d μ = 1) :
    ∃ ε : ℤ, IsUnit ε ∧ ∀ x,
      Hurewicz.circleHomologyOneEquiv (coeffEquiv.{0} ℤ) (integralH1.map φ x) = ε * d x ∧
      Hurewicz.circleHomologyOneEquiv (coeffEquiv.{0} ℤ)
        (integralH1.map U (integralH1.map π x)) = n * (ε * d x) := by
  set ε := Hurewicz.circleHomologyOneEquiv (coeffEquiv.{0} ℤ) (integralH1.map φ μ) with hε
  let w : integralH1 N →+ ℤ :=
    ((Hurewicz.circleHomologyOneEquiv (coeffEquiv.{0} ℤ)).toLinearMap.comp
      (integralH1.map φ)).toAddMonoidHom
  have hw : w = (AddMonoidHom.mulLeft ε).comp d := eq_of_apply_meridian_eq hc hN (by
    show w μ = ε * d μ
    rw [hd, mul_one]
    rfl)
  have h1 : ∀ x,
      Hurewicz.circleHomologyOneEquiv (coeffEquiv.{0} ℤ) (integralH1.map φ x) = ε * d x :=
    fun x => DFunLike.congr_fun hw x
  refine ⟨ε, hunit, fun x => ⟨h1 x, ?_⟩⟩
  have hU : U.comp π = (Circle.zpowMap n).comp φ := ContinuousMap.ext fun a =>
    (hroot a).symm.trans (zpow_natCast _ n).symm
  rw [← integralH1.map_comp_apply, hU, integralH1.map_comp_apply,
    circleHomologyOneEquiv_map_zpowMap, h1]

/-- **The complement in the surgery is the exterior up to homotopy.** -/
theorem exists_homotopic_toSurgery_comp (T : Tube K) (Θ : C(↥(K.carrier)ᶜ, T.ZeroSurgerySpace))
    (hΘ : ∀ (x : T.exterior) (h : (x : Sphere₃) ∈ K.carrierᶜ), Θ ⟨x, h⟩ = T.toSurgery x) :
    ∃ R : C(↥(K.carrier)ᶜ, T.exterior),
      ((⟨Set.inclusion fun _ h => notMem_carrier_of_mem_exterior T h, continuous_inclusion _⟩ :
        C(T.exterior, ↥(K.carrier)ᶜ)).comp R).Homotopic (ContinuousMap.id _) ∧
      Θ.Homotopic (T.toSurgery.comp R) := by
  have hmem : ∀ x : Sphere₃, x ∈ K.complement ↔ x ∈ K.carrierᶜ := fun x => by
    rw [K.mem_complement]
    simp [Link.carrier]
  let a : C(↥(K.carrier)ᶜ, K.complement) :=
    ⟨fun x => ⟨x.1, (hmem _).2 x.2⟩, continuous_subtype_val.subtype_mk _⟩
  let b : C(K.complement, ↥(K.carrier)ᶜ) :=
    ⟨fun x => ⟨x.1, (hmem _).1 x.2⟩, continuous_subtype_val.subtype_mk _⟩
  let incl : C(T.exterior, ↥(K.carrier)ᶜ) :=
    ⟨Set.inclusion fun _ h => notMem_carrier_of_mem_exterior T h, continuous_inclusion _⟩
  have h : (incl.comp (T.exteriorRetraction.comp a)).Homotopic (ContinuousMap.id _) := by
    have h1 := ((ContinuousMap.Homotopic.refl b).comp T.exteriorHomotopyEquiv.right_inv).comp
      (ContinuousMap.Homotopic.refl a)
    convert h1 using 1 <;> exact ContinuousMap.ext fun x => rfl
  refine ⟨T.exteriorRetraction.comp a, h, ?_⟩
  have h2 := ((ContinuousMap.Homotopic.refl Θ).comp h).symm
  convert h2 using 1
  · exact ContinuousMap.ext fun x => rfl
  · exact ContinuousMap.ext fun x => (hΘ (T.exteriorRetraction (a x)) _).symm

end FarTopology.CG
