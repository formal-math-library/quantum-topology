/-
General points of the fibre product of two maps of orbifolds.
-/
import Canon.Lemmas.StableMappingClass.Moduli.Basic.OrbifoldChart
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# General points

The weight of an orbifold does not grow near a point, so along any map it is constant near the
points of a dense set.  In a chart at the image of such a point the group fixes the subspace
filled by the map.  Where the fibre product of two maps onto the hyperplanes `A` and `B` of a
chart lies over the intersection, no translate of `B` is `A`.

## Main results

* `exists_mem_eventually_weight_eq`: points with locally constant weight.
* `act_eq_self_of_eventually_weight_eq`: there the group fixes the subspace.
* `sup_map_act_eq_top`: the translates are transversal.
-/

open Filter Topology Set Module
open StableMappingClass.Moduli

universe u

noncomputable section

namespace StableMappingClass.Recon

variable {Y : Type u} [TopologicalSpace Y] {dY : ℕ}

/-- The stabiliser of the centre of a chart is the whole group. -/
theorem stabilizerCard_zero (c : OrbifoldChart dY Y) : c.stabilizerCard 0 = Nat.card c.G :=
  Nat.card_congr (Equiv.subtypeUnivEquiv fun γ => map_zero (c.act γ))

/-- **The weight does not grow near a point.** -/
theorem eventually_weight_le {wY : Y → ℕ} {cY : Y → OrbifoldChart dY Y}
    (hY : IsOrbifoldAtlas wY cY) (y : Y) : ∀ᶠ y' in 𝓝 y, wY y' ≤ wY y := by
  have h0 : wY y = Nat.card (cY y).G := by
    have h := hY.weight_eq y 0 (cY y).zero_mem
    rwa [hY.apply_zero, stabilizerCard_zero] at h
  filter_upwards [(cY y).isOpen_target.mem_nhds ⟨0, (cY y).zero_mem, hY.apply_zero y⟩]
  rintro _ ⟨v, hv, rfl⟩
  rw [h0, hY.weight_eq y v hv]
  exact Finite.card_subtype_le _

/-- **General points are dense**: every nonempty open set has a point near which the weight of the
image is constant. -/
theorem exists_mem_eventually_weight_eq {Z : Type*} [TopologicalSpace Z] {wY : Y → ℕ}
    {cY : Y → OrbifoldChart dY Y} (hY : IsOrbifoldAtlas wY cY) (r : C(Z, Y)) {U : Set Z}
    (hU : IsOpen U) (hne : U.Nonempty) :
    ∃ z ∈ U, ∀ᶠ z' in 𝓝 z, wY (r z') = wY (r z) := by
  obtain ⟨z, hz, hmin⟩ : sInf ((fun z => wY (r z)) '' U) ∈ (fun z => wY (r z)) '' U :=
    Nat.sInf_mem (hne.image _)
  refine ⟨z, hz, ?_⟩
  filter_upwards [hU.mem_nhds hz,
    (r.continuous.tendsto z).eventually (eventually_weight_le hY (r z))] with z' hz' hle
  exact le_antisymm hle (le_of_eq_of_le hmin (Nat.sInf_le ⟨z', hz', rfl⟩))

/-- A property of the small vectors of a subspace stable under cancelling non-zero scalars holds
on the subspace. -/
theorem forall_mem_of_eventually {L : Submodule ℂ (Fin dY → ℂ)} {P : (Fin dY → ℂ) → Prop}
    (h : ∀ᶠ v in 𝓝[(L : Set (Fin dY → ℂ))] 0, P v)
    (hP : ∀ (t : ℂ), t ≠ 0 → ∀ v, P (t • v) → P v) {v : Fin dY → ℂ} (hv : v ∈ L) : P v := by
  have ht : Tendsto (fun t : ℂ => t • v) (𝓝 0) (𝓝[(L : Set (Fin dY → ℂ))] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨(continuous_id.smul continuous_const).tendsto' _ _ (zero_smul ℂ v),
      Eventually.of_forall fun t => L.smul_mem t hv⟩
  obtain ⟨t, htP, ht0⟩ := (((ht.eventually h).filter_mono nhdsWithin_le_nhds).and
    (self_mem_nhdsWithin : ({0}ᶜ : Set ℂ) ∈ 𝓝[≠] (0 : ℂ))).exists
  exact hP t ht0 v htP

/-- **At a general point the group fixes the image.**  If near the centre the subspace `L` is
carried into `Z`, over the chart, and the weight is constant near the image of the centre, every
element of the group fixes `L`. -/
theorem act_eq_self_of_eventually_weight_eq {Z : Type*} [TopologicalSpace Z] {wY : Y → ℕ}
    {c : OrbifoldChart dY Y} (hc : ∀ v ∈ c.source, wY (c.toFun v) = c.stabilizerCard v)
    {L : Submodule ℂ (Fin dY → ℂ)} {r : Z → Y} {ψ : (Fin dY → ℂ) → Z} {z : Z}
    (hψ : ContinuousWithinAt ψ (L : Set (Fin dY → ℂ)) 0) (hψ0 : ψ 0 = z)
    (hr : ∀ᶠ v in 𝓝[(L : Set (Fin dY → ℂ))] 0, r (ψ v) = c.toFun v)
    (hconst : ∀ᶠ z' in 𝓝 z, wY (r z') = wY (r z)) :
    ∀ γ : c.G, ∀ v ∈ L, c.act γ v = v := by
  intro γ
  subst hψ0
  have hev : ∀ᶠ v in 𝓝[(L : Set (Fin dY → ℂ))] 0, c.act γ v = v := by
    have h0 : r (ψ 0) = c.toFun 0 := hr.self_of_nhdsWithin L.zero_mem
    filter_upwards [hr, mem_nhdsWithin_of_mem_nhds (c.isOpen_source.mem_nhds c.zero_mem),
      hψ.tendsto.eventually hconst] with v hv hvs hvc
    by_contra hne
    have hlt : c.stabilizerCard v < Nat.card c.G := Finite.card_subtype_lt hne
    rw [← hc v hvs, ← hv, hvc, h0, hc 0 c.zero_mem, stabilizerCard_zero] at hlt
    exact lt_irrefl _ hlt
  exact fun v hv => forall_mem_of_eventually hev
    (fun t ht v h => smul_right_injective _ ht (((map_smul (c.act γ) t v).symm.trans h))) hv

/-- **The translates are transversal.**  Let `A ≠ B` be hyperplanes on which two maps `f` and `g`
cover the chart.  If the fibre product near the point lies over `T` and the chart meets `T` on
`A` only in `B`, every translate of `B` spans the space with `A`. -/
theorem sup_map_act_eq_top {X P : Type*} [TopologicalSpace X] [TopologicalSpace P]
    {c : OrbifoldChart dY Y} {A B : Submodule ℂ (Fin dY → ℂ)} (hA : finrank ℂ A + 1 = dY)
    (hB : finrank ℂ B + 1 = dY) (hAB : A ≠ B) {f : X → Y} {g : P → Y}
    {φ : (Fin dY → ℂ) → X} {ψ : (Fin dY → ℂ) → P}
    (hφ : ContinuousWithinAt φ (A : Set (Fin dY → ℂ)) 0)
    (hψ : ContinuousWithinAt ψ (B : Set (Fin dY → ℂ)) 0)
    (hf : ∀ᶠ v in 𝓝[(A : Set (Fin dY → ℂ))] 0, f (φ v) = c.toFun v)
    (hg : ∀ᶠ v in 𝓝[(B : Set (Fin dY → ℂ))] 0, g (ψ v) = c.toFun v) {T : Set Y}
    (hT : ∀ᶠ v in 𝓝[(A : Set (Fin dY → ℂ))] 0, c.toFun v ∈ T → v ∈ B)
    (hfib : ∀ᶠ q : X × P in 𝓝 (φ 0, ψ 0), f q.1 = g q.2 → f q.1 ∈ T) (γ : c.G) :
    A ⊔ B.map (c.act γ).toLinearEquiv.toLinearMap = ⊤ := by
  by_contra hne
  set B' := B.map (c.act γ).toLinearEquiv.toLinearMap with hB'
  have hB'r : finrank ℂ B' = finrank ℂ B :=
    (c.act γ).toLinearEquiv.finrank_map_eq B
  have hlt : finrank ℂ ↥(A ⊔ B') < dY :=
    (Submodule.finrank_lt hne).trans_eq (finrank_fin_fun ℂ)
  have hle : B' ≤ A := by
    rw [← sup_eq_left]
    exact (Submodule.eq_of_le_of_finrank_le le_sup_left (by omega)).symm
  have hBA : B' = A := Submodule.eq_of_le_of_finrank_le hle (by omega)
  -- near the centre the points of `A` are translates of points of `B`
  have hinv : ∀ v, c.act γ (c.act γ⁻¹ v) = v := fun v => by
    have h := DFunLike.congr_fun ((map_mul c.act γ γ⁻¹).symm.trans
      (by rw [mul_inv_cancel, map_one])) v
    exact h
  have hback : Tendsto (fun v => c.act γ⁻¹ v) (𝓝[(A : Set (Fin dY → ℂ))] 0)
      (𝓝[(B : Set (Fin dY → ℂ))] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨((c.act γ⁻¹).continuous.tendsto' _ _ (map_zero _)).mono_left
      nhdsWithin_le_nhds, eventually_mem_nhdsWithin.mono fun v (hv : v ∈ A) => ?_⟩
    rw [← hBA] at hv
    obtain ⟨w, hw, rfl⟩ := hv
    have : c.act γ⁻¹ (c.act γ w) = w := by
      have h := DFunLike.congr_fun ((map_mul c.act γ⁻¹ γ).symm.trans
        (by rw [inv_mul_cancel, map_one])) w
      exact h
    exact this.symm ▸ hw
  have hev : ∀ᶠ v in 𝓝[(A : Set (Fin dY → ℂ))] 0, v ∈ B := by
    filter_upwards [hf, hback.eventually hg, hT,
      mem_nhdsWithin_of_mem_nhds (c.isOpen_source.mem_nhds c.zero_mem),
      (hφ.tendsto.prodMk_nhds (hψ.tendsto.comp hback)).eventually hfib]
      with v hv hw hvT hvs hvfib
    refine hvT (hv ▸ hvfib (hv.trans (Eq.trans ?_ hw.symm)))
    exact (c.eq_iff v hvs _ (c.act_mem _ v hvs)).2 ⟨γ⁻¹, rfl⟩
  refine hAB (Submodule.eq_of_le_of_finrank_le (fun v hv => ?_) (by omega))
  exact forall_mem_of_eventually hev (fun t ht v h => (B.smul_mem_iff ht).1 h) hv

end StableMappingClass.Recon
