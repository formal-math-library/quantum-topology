/-
Slices of a local diffeomorphism of a product which preserves the first coordinate.
-/
import Mathlib.Geometry.Manifold.LocalDiffeomorph

/-!
# Slices of a local diffeomorphism which preserves the first coordinate

Let `Ψ : R × P → R × Q` be a map between products of manifolds which is a local diffeomorphism at
a point `(r, p)` and which preserves the first coordinate near this point.  Then the slice
`w ↦ (Ψ (r, w)).2` of `Ψ` over `r` is a local diffeomorphism at `p`.  The manifolds may have
boundary and corners.

## Main results

* `Manifold.isLocalDiffeomorphAt_snd_comp_prodMk_of_eventually`: the statement above.
* `Manifold.isLocalDiffeomorphAt_of_prodMap_id`: if `(r, w) ↦ (r, f w)` is a local diffeomorphism
  at `(r, p)`, then `f` is a local diffeomorphism at `p`.
-/

open scoped Manifold ContDiff Topology
open Set Filter

namespace Manifold

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {ER : Type*} [NormedAddCommGroup ER] [NormedSpace 𝕜 ER]
  {HR : Type*} [TopologicalSpace HR] {IR : ModelWithCorners 𝕜 ER HR}
  {R : Type*} [TopologicalSpace R] [ChartedSpace HR R]
  {EP : Type*} [NormedAddCommGroup EP] [NormedSpace 𝕜 EP]
  {HP : Type*} [TopologicalSpace HP] {IP : ModelWithCorners 𝕜 EP HP}
  {P : Type*} [TopologicalSpace P] [ChartedSpace HP P]
  {EQ : Type*} [NormedAddCommGroup EQ] [NormedSpace 𝕜 EQ]
  {HQ : Type*} [TopologicalSpace HQ] {IQ : ModelWithCorners 𝕜 EQ HQ}
  {Q : Type*} [TopologicalSpace Q] [ChartedSpace HQ Q] {n : WithTop ℕ∞}

/-- **Slices of a local diffeomorphism which preserves the first coordinate.**  If
`Ψ : R × P → R × Q` is a local diffeomorphism at `(r, p)` and `(Ψ z).1 = z.1` for all `z` near
`(r, p)`, then the map `w ↦ (Ψ (r, w)).2` is a local diffeomorphism at `p`. -/
theorem isLocalDiffeomorphAt_snd_comp_prodMk_of_eventually {Ψ : R × P → R × Q} {r : R} {p : P}
    (hΨ : IsLocalDiffeomorphAt (IR.prod IP) (IR.prod IQ) n Ψ (r, p))
    (hfst : ∀ᶠ z in 𝓝 (r, p), (Ψ z).1 = z.1) :
    IsLocalDiffeomorphAt IP IQ n (fun w => (Ψ (r, w)).2) p := by
  obtain ⟨Φ, hmem, heq⟩ := hΨ
  obtain ⟨U, hU, hUo, hrU⟩ := eventually_nhds_iff.mp hfst
  let θ := Φ.toOpenPartialHomeomorph.restrOpen U hUo
  have hsrc : ∀ z, z ∈ θ.source ↔ z ∈ Φ.source ∧ z ∈ U := fun z => Iff.rfl
  have hθΨ : ∀ z ∈ θ.source, θ z = Ψ z := fun z hz => (heq hz.1).symm
  have hθ : ContMDiffOn (IR.prod IP) (IR.prod IQ) n θ θ.source :=
    Φ.contMDiffOn_toFun.mono fun z hz => hz.1
  have hθ' : ContMDiffOn (IR.prod IQ) (IR.prod IP) n θ.symm θ.target :=
    Φ.contMDiffOn_invFun.mono fun z hz => hz.1
  have hfstθ : ∀ z ∈ θ.source, (θ z).1 = z.1 := fun z hz => by
    rw [hθΨ z hz]
    exact hU z hz.2
  have hfstθ' : ∀ z ∈ θ.target, (θ.symm z).1 = z.1 := by
    intro z hz
    have h := hfstθ _ (θ.map_target hz)
    rw [θ.right_inv hz] at h
    exact h.symm
  have hmkP : ContMDiff IP (IR.prod IP) n fun w : P => (r, w) :=
    contMDiff_const.prodMk contMDiff_id
  have hmkQ : ContMDiff IQ (IR.prod IQ) n fun v : Q => (r, v) :=
    contMDiff_const.prodMk contMDiff_id
  have hto : ∀ w, (r, w) ∈ θ.source → θ (r, w) = (r, (θ (r, w)).2) := fun w hw =>
    Prod.ext (hfstθ _ hw) rfl
  have hinv : ∀ v, (r, v) ∈ θ.target → θ.symm (r, v) = (r, (θ.symm (r, v)).2) := fun v hv =>
    Prod.ext (hfstθ' _ hv) rfl
  let Θ : PartialDiffeomorph IP IQ P Q n :=
    { toFun := fun w => (θ (r, w)).2
      invFun := fun v => (θ.symm (r, v)).2
      source := {w | (r, w) ∈ θ.source}
      target := {v | (r, v) ∈ θ.target}
      map_source' := fun w hw => by
        change (r, (θ (r, w)).2) ∈ θ.target
        rw [← hto w hw]
        exact θ.map_source hw
      map_target' := fun v hv => by
        change (r, (θ.symm (r, v)).2) ∈ θ.source
        rw [← hinv v hv]
        exact θ.map_target hv
      left_inv' := fun w hw => by rw [← hto w hw, θ.left_inv hw]
      right_inv' := fun v hv => by rw [← hinv v hv, θ.right_inv hv]
      open_source := θ.open_source.preimage hmkP.continuous
      open_target := θ.open_target.preimage hmkQ.continuous
      contMDiffOn_toFun := contMDiff_snd.comp_contMDiffOn
        (hθ.comp hmkP.contMDiffOn fun _ hw => hw)
      contMDiffOn_invFun := contMDiff_snd.comp_contMDiffOn
        (hθ'.comp hmkQ.contMDiffOn fun _ hv => hv) }
  refine ⟨Θ, (hsrc (r, p)).2 ⟨hmem, hrU⟩, fun w hw => ?_⟩
  change (Ψ (r, w)).2 = (θ (r, w)).2
  rw [hθΨ _ hw]

/-- If the map `(r, w) ↦ (r, f w)` is a local diffeomorphism at `(r, p)`, then `f` is a local
diffeomorphism at `p`. -/
theorem isLocalDiffeomorphAt_of_prodMap_id {f : P → Q} {r : R} {p : P}
    (h : IsLocalDiffeomorphAt (IR.prod IP) (IR.prod IQ) n
      (fun z : R × P => (z.1, f z.2)) (r, p)) : IsLocalDiffeomorphAt IP IQ n f p :=
  isLocalDiffeomorphAt_snd_comp_prodMk_of_eventually h (Eventually.of_forall fun _ => rfl)

end Manifold
