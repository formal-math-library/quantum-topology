import Canon.Other.Proofs.Skein.FramedLink
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Vector fields along a map

Combinations of smooth fields along one map are smooth, the velocities of a moving curve form a
smooth field, and two independent fields stay independent nearby.
-/

noncomputable section

open Bundle Filter Set
open scoped Manifold ContDiff Topology

namespace Canon

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {J : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

variable (J) in
/-- A vector at a point as a point of the tangent bundle. -/
abbrev atPoint (y : M) (a : E) : TangentBundle J M := TotalSpace.mk' E y a

variable [IsManifold J ∞ M]
  {E'' : Type*} [NormedAddCommGroup E''] [NormedSpace ℝ E''] {H'' : Type*} [TopologicalSpace H'']
  {I : ModelWithCorners ℝ E'' H''} {N : Type*} [TopologicalSpace N] [ChartedSpace H'' N]
  {γ : N → M} {a b : N → E} {x : N}

/-- A combination of two fields along a map that are smooth within a set is smooth there. -/
lemma contMDiffWithinAt_smul_add_smul {c d : N → ℝ} {s : Set N}
    (ha : ContMDiffWithinAt I J.tangent ∞ (fun y => atPoint J (γ y) (a y)) s x)
    (hb : ContMDiffWithinAt I J.tangent ∞ (fun y => atPoint J (γ y) (b y)) s x)
    (hc : ContMDiffWithinAt I 𝓘(ℝ) ∞ c s x) (hd : ContMDiffWithinAt I 𝓘(ℝ) ∞ d s x) :
    ContMDiffWithinAt I J.tangent ∞ (fun y => atPoint J (γ y) (c y • a y + d y • b y)) s x := by
  have ha' := Bundle.contMDiffWithinAt_totalSpace.1 ha
  have hb' := Bundle.contMDiffWithinAt_totalSpace.1 hb
  refine Bundle.contMDiffWithinAt_totalSpace.2 ⟨ha'.1, ?_⟩
  set e := trivializationAt E (TangentSpace J : M → Type _) (γ x)
  have hx : γ x ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt' (γ x)
  have hlin : ∀ y, γ y ∈ e.baseSet → (e ⟨γ y, c y • a y + d y • b y⟩).2 =
      c y • (e ⟨γ y, a y⟩).2 + d y • (e ⟨γ y, b y⟩).2 := fun y hy => by
    have hL : ∀ w : E, (e ⟨γ y, w⟩).2 = e.continuousLinearEquivAt ℝ (γ y) hy w := fun w => rfl
    rw [hL, hL, hL]
    exact ((e.continuousLinearEquivAt ℝ (γ y) hy).map_add _ _).trans
      (congrArg₂ (· + ·) ((e.continuousLinearEquivAt ℝ (γ y) hy).map_smul _ _)
        ((e.continuousLinearEquivAt ℝ (γ y) hy).map_smul _ _))
  refine ((hc.smul ha'.2).add (hd.smul hb'.2)).congr_of_eventuallyEq ?_ (hlin x hx)
  filter_upwards [ha'.1.continuousWithinAt.preimage_mem_nhdsWithin
    (e.open_baseSet.mem_nhds hx)] with y hy
  exact hlin y hy

/-- A combination of two smooth fields along a map is smooth. -/
lemma contMDiffAt_smul_add_smul {c d : N → ℝ}
    (ha : ContMDiffAt I J.tangent ∞ (fun y => atPoint J (γ y) (a y)) x)
    (hb : ContMDiffAt I J.tangent ∞ (fun y => atPoint J (γ y) (b y)) x)
    (hc : ContMDiffAt I 𝓘(ℝ) ∞ c x) (hd : ContMDiffAt I 𝓘(ℝ) ∞ d x) :
    ContMDiffAt I J.tangent ∞ (fun y => atPoint J (γ y) (c y • a y + d y • b y)) x :=
  contMDiffWithinAt_univ.1 (contMDiffWithinAt_smul_add_smul ha.contMDiffWithinAt
    hb.contMDiffWithinAt hc.contMDiffWithinAt hd.contMDiffWithinAt)

/-- A combination of two smooth fields along a map is smooth. -/
lemma contMDiff_smul_add_smul {c d : N → ℝ}
    (ha : ContMDiff I J.tangent ∞ fun y => atPoint J (γ y) (a y))
    (hb : ContMDiff I J.tangent ∞ fun y => atPoint J (γ y) (b y))
    (hc : ContMDiff I 𝓘(ℝ) ∞ c) (hd : ContMDiff I 𝓘(ℝ) ∞ d) :
    ContMDiff I J.tangent ∞ fun y => atPoint J (γ y) (c y • a y + d y • b y) :=
  fun y => contMDiffAt_smul_add_smul (ha y) (hb y) (hc y) (hd y)

/-- Independent continuous fields along a map stay independent near a point within a set. -/
lemma eventually_linearIndependent_fields_within [FiniteDimensional ℝ E] {s : Set N}
    (ha : ContMDiffWithinAt I J.tangent ∞ (fun y => atPoint J (γ y) (a y)) s x)
    (hb : ContMDiffWithinAt I J.tangent ∞ (fun y => atPoint J (γ y) (b y)) s x)
    (h : LinearIndependent ℝ ![a x, b x]) :
    ∀ᶠ y in 𝓝[s] x, LinearIndependent ℝ ![a y, b y] := by
  have ha' := Bundle.contMDiffWithinAt_totalSpace.1 ha
  have hb' := Bundle.contMDiffWithinAt_totalSpace.1 hb
  set e := trivializationAt E (TangentSpace J : M → Type _) (γ x)
  have hx : γ x ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt' (γ x)
  have hev : ∀ᶠ y in 𝓝[s] x, γ y ∈ e.baseSet :=
    ha'.1.continuousWithinAt.preimage_mem_nhdsWithin (e.open_baseSet.mem_nhds hx)
  have key : ∀ y, γ y ∈ e.baseSet → (LinearIndependent ℝ ![(e ⟨γ y, a y⟩).2, (e ⟨γ y, b y⟩).2] ↔
      LinearIndependent ℝ ![a y, b y]) := fun y hy => by
    let L : E ≃ₗ[ℝ] E := (e.continuousLinearEquivAt ℝ (γ y) hy).toLinearEquiv
    have hcomp : ![(e ⟨γ y, a y⟩).2, (e ⟨γ y, b y⟩).2] = L.toLinearMap ∘ ![a y, b y] :=
      funext fun k => by fin_cases k <;> rfl
    rw [hcomp, LinearMap.linearIndependent_iff L.toLinearMap L.ker]
  have hc : ContinuousWithinAt (fun y => ![(e ⟨γ y, a y⟩).2, (e ⟨γ y, b y⟩).2]) s x :=
    continuousWithinAt_pi.2 fun k => by
      fin_cases k
      · exact ha'.2.continuousWithinAt
      · exact hb'.2.continuousWithinAt
  filter_upwards [hev, hc.preimage_mem_nhdsWithin (isOpen_setOfPred_linearIndependent.mem_nhds
    ((key x hx).2 h))] with y hy hy'
  exact (key y hy).1 hy'

/-- Independent continuous fields along a map stay independent near a point. -/
lemma eventually_linearIndependent_fields [FiniteDimensional ℝ E]
    (ha : ContMDiffAt I J.tangent ∞ (fun y => atPoint J (γ y) (a y)) x)
    (hb : ContMDiffAt I J.tangent ∞ (fun y => atPoint J (γ y) (b y)) x)
    (h : LinearIndependent ℝ ![a x, b x]) :
    ∀ᶠ y in 𝓝 x, LinearIndependent ℝ ![a y, b y] := by
  simpa only [nhdsWithin_univ] using
    eventually_linearIndependent_fields_within ha.contMDiffWithinAt (s := univ)
      hb.contMDiffWithinAt h

omit [IsManifold J ∞ M] in
/-- The velocity of one member of a moving curve is the derivative of the family. -/
lemma curveVelocity_slice {G : ℝ × ℝ → M} {τ t : ℝ}
    (hG : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) J G (τ, t)) :
    curveVelocity J (fun u => G (τ, u)) t = mfderiv 𝓘(ℝ, ℝ × ℝ) J G (τ, t) ((0 : ℝ), (1 : ℝ)) := by
  have h : HasMFDerivAt 𝓘(ℝ) 𝓘(ℝ, ℝ × ℝ) (fun u : ℝ => (τ, u)) t
      (ContinuousLinearMap.inr ℝ ℝ ℝ) :=
    (((hasFDerivAt_const τ t).prodMk (hasFDerivAt_id t)).congr_fderiv
      (ContinuousLinearMap.ext_ring rfl)).hasMFDerivAt
  have hc : HasMFDerivAt 𝓘(ℝ) J (fun u : ℝ => G (τ, u)) t
      ((mfderiv 𝓘(ℝ, ℝ × ℝ) J G (τ, t)).comp (ContinuousLinearMap.inr ℝ ℝ ℝ)) :=
    hG.hasMFDerivAt.comp t h
  exact DFunLike.congr_fun hc.mfderiv (1 : ℝ)

/-- The velocities of the members of a moving curve form a smooth field. -/
lemma contMDiff_velocity_slice {G : ℝ × ℝ → M} (hG : ContMDiff 𝓘(ℝ, ℝ × ℝ) J ∞ G) :
    ContMDiff 𝓘(ℝ, ℝ × ℝ) J.tangent ∞
      fun z => atPoint J (G z) (curveVelocity J (fun u => G (z.1, u)) z.2) := by
  have hone : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ).tangent ∞
      fun z : ℝ × ℝ => atPoint 𝓘(ℝ, ℝ × ℝ) z ((0 : ℝ), (1 : ℝ)) := fun z =>
    Bundle.contMDiffAt_totalSpace.2 ⟨contMDiffAt_id, by simpa using contMDiffAt_const⟩
  exact ((hG.contMDiff_tangentMap (by simp)).comp hone).congr fun z =>
    congrArg (atPoint J (G z)) (curveVelocity_slice (hG.mdifferentiableAt (by simp)))

end Canon
