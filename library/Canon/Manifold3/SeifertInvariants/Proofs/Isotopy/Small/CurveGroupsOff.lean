/-
A loop of a level of genus two that is a power of a primitive on a side misses a loop null there.
-/
import Canon.Lemmas.Manifold3.SeifertIsotopy.AnnulusSweep.PrimitiveCurve
import Canon.Lemmas.Manifold3.SeifertIsotopy.AnnulusSweep.Setting

/-!
# The loop off a power of a primitive

An injective loop on a level with sides free of rank two lies in a band of a smooth model of the
level, and its class below is the class of the core of the band up to direction. Outside the band
some loop is not null on the level and dies below.

## Main results

* `Manifold3.SeifertIsotopy.exists_null_loop_off_curve`
-/

open Function Set Topology Surface FundamentalGroup
open DefectTQFT.AGS (outsideBand annulusMap_mem_outsideBand)
open Surface.FiniteOrderSimple (annulusMap)
open scoped Manifold ContDiff

noncomputable section

namespace Manifold3.SeifertIsotopy

variable {M : Type} [TopologicalSpace M]

/-- **A loop off a power of a primitive.** An injective loop of a level of genus two that is a
power, not zero, of a member of a basis below misses a loop of the level that is not null there
and is null below. -/
theorem exists_null_loop_off_curve (h : M → ℝ) (t : ℝ) (hG : GenusTwoSides h t)
    (γ : C(Circle, {x | h x = t})) (k : ℤ) (hγ : Injective γ) (hk : k ≠ 0)
    (hp : IsPrimitivePowerIn {x | h x ≤ t} (fun ζ => γ ζ) k) :
    ∃ d : C(Circle, {x | h x = t}), Disjoint (range d) (range γ) ∧ ¬d.Nullhomotopic ∧
      IsNullIn {x | h x ≤ t} d := by
  obtain ⟨σ, hσ, eT, heT⟩ := hp
  let ι : C({x | h x = t}, {x | h x ≤ t}) :=
    ContinuousMap.inclusion fun x (hx : h x = t) => hx.le
  obtain ⟨S, _, _, _, _, _, _, _, o, hS, ⟨e⟩⟩ := exists_smooth_genus_two hG.isOfType
  let f : C({x | h x = t}, S) := e
  let back : C(S, {x | h x ≤ t}) := ι.comp e.symm
  have hbf : back.comp (f.comp γ) = σ := ContinuousMap.ext fun z => Subtype.ext (by
    show (e.symm (e (γ z)) : M) = σ z
    rw [e.symm_apply_apply, hσ])
  have hemb : IsEmbedding (f.comp γ) :=
    ((f.comp γ).continuous.isClosedEmbedding (e.injective.comp hγ)).isEmbedding
  obtain ⟨U, Ψ, b, ε, -, hb0, hbε, hmid⟩ := exists_collar_band o hemb
  -- the class of the core below
  obtain ⟨δ, q, hq⟩ := exists_zpow_representsLoop
    (homotopic_coreMap_or_inv ε fun z => (hbε _).trans (hb0 z))
    (representsLoop_circleClass (f.comp γ))
  let φ₀ : FundamentalGroup S (f (γ 1)) →* FreeGroup (Fin 2) :=
    eT.toMonoidHom.comp (mapOfEq back (DFunLike.congr_fun hbf 1))
  let φ : FundamentalGroup S (coreMap Ψ 1) →* FreeGroup (Fin 2) :=
    φ₀.comp (fundamentalGroupMulEquivOfPath q).symm.toMonoidHom
  have hφ : φ (circleClass (coreMap Ψ)) = .of 0 ^ (k * δ) := by
    show φ₀ ((fundamentalGroupMulEquivOfPath q).symm _) = _
    rw [show circleClass (coreMap Ψ) = _ from hq.symm, MulEquiv.symm_apply_apply, map_zpow,
      zpow_mul]
    refine congrArg (· ^ (δ : ℤ)) ?_
    subst hbf
    rw [← heT]
    exact congrArg eT (mapOfEq_rfl_apply back _)
  obtain ⟨d', hd', g', hg', hg1, hφg⟩ := exists_loop_outsideBand_kernel Ψ o hS φ
    (mul_ne_zero hk (Units.ne_zero δ)) hφ
  refine ⟨(e.symm : C(S, {x | h x = t})).comp d', disjoint_left.2 ?_, fun hn => hg1 ?_,
    fun ρ hρ => ?_⟩
  · rintro _ ⟨z, rfl⟩ ⟨z', hz'⟩
    have hdz : d' z = annulusMap Ψ (ε (z', 0)) := by
      rw [hbε, hb0]
      show d' z = f (γ z')
      rw [hz']
      exact (e.apply_symm_apply _).symm
    exact (annulusMap_mem_outsideBand Ψ _).1 (hdz ▸ hd' z) (hmid z')
  · refine hg'.eq_one_iff_nullhomotopic.2 ?_
    have h' := hn.comp_right f
    rwa [show f.comp ((e.symm : C(S, {x | h x = t})).comp d') = d' from
      ContinuousMap.ext fun z => e.apply_symm_apply _] at h'
  · obtain rfl : ρ = back.comp d' := ContinuousMap.ext fun ζ => Subtype.ext (hρ ζ)
    exact ((representsLoop_transport q hg').map_of_eq back
      (DFunLike.congr_fun hbf 1)).eq_one_iff_nullhomotopic.1 (eT.map_eq_one_iff.1 hφg)

end Manifold3.SeifertIsotopy

end
