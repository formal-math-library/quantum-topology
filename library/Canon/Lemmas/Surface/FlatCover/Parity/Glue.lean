/-
Gluing local side functions of a closed set to a global one.
-/
import Canon.Lemmas.Covering.Continuation
import Mathlib.Order.Filter.Germ.Basic
import Mathlib.Algebra.Group.Action.Sigma
import Mathlib.Data.Int.Order.Units
import Mathlib.Topology.Connected.TotallyDisconnected

/-!
# Gluing local side functions

A side function of a closed set `L` with dense complement is a function to `ℤˣ` which is locally
constant off `L`; its values on `L` do not matter. Local ones, given on the members of an open
cover and agreeing up to sign near each point, glue to a global one on a simply connected space,
and along any map from a simply connected space to a space which is not.

## Main results

* `Parity.exists_pullback_side`: the continuation along a map from a simply connected space.
* `Parity.exists_side`: the global side function.
* `Parity.exists_forall_eq_mul`: on a preconnected open set it is unique up to sign.
-/

open Set Filter Topology

namespace Parity

/-- The functions `f` and `g` agree up to a sign near `x`, off `L`. -/
def SameSide {X : Type*} [TopologicalSpace X] (L : Set X) (f g : X → ℤˣ) (x : X) : Prop :=
  ∃ σ : ℤˣ, ∀ᶠ y in 𝓝 x, y ∉ L → g y = σ * f y

variable {X : Type*} [TopologicalSpace X] {L : Set X} {f g h : X → ℤˣ} {x : X}

/-- Off a closed set two functions which are locally constant there agree up to a sign. -/
theorem SameSide.of_eventually_eq (hf : ∀ᶠ y in 𝓝 x, f y = f x) (hg : ∀ᶠ y in 𝓝 x, g y = g x) :
    SameSide L f g x := by
  refine ⟨g x * f x, (hf.and hg).mono fun y hy _ => ?_⟩
  rw [hy.1, hy.2, mul_assoc, Int.units_mul_self, mul_one]

variable {ι : Type*} {U : ι → Set X} {s : ι → X → ℤˣ}

/-- **Continuation of a side along a map.** Local sides which agree up to sign near each common
point give, along a map `H` from a simply connected space, a sign which near each point is the
local side at the image up to a constant sign. -/
theorem exists_pullback_side {B : Type*} [TopologicalSpace B] [SimplyConnectedSpace B]
    [LocallyPathConnectedSpace B] (hU : ∀ i, IsOpen (U i))
    (hdense : Dense Lᶜ) (hcompat : ∀ i j, ∀ x ∈ U i ∩ U j, SameSide L (s i) (s j) x)
    (H : C(B, X)) (hcov : ∀ b, ∃ i, H b ∈ U i) :
    ∃ v : B → ℤˣ, ∀ i b, H b ∈ U i →
      ∃ σ : ℤˣ, ∀ᶠ b' in 𝓝 b, H b' ∉ L → v b' = σ * s i (H b') := by
  classical
  -- the germs of the local sides, made zero on `L`
  let F : ι → X → ℤ := fun i y => if y ∈ L then 0 else (s i y : ℤ)
  let f' : ι → B → Σ y : X, Germ (𝓝 y) ℤ := fun i b => ⟨H b, ((F i : X → ℤ) : Germ (𝓝 (H b)) ℤ)⟩
  have hF : ∀ {i : ι} {σ : ℤˣ} {j : ι} {y : X}, y ∉ L →
      F j y = σ • F i y → s j y = σ * s i y := fun {i σ j y} hy h => by
    simp only [F, if_neg hy, Units.smul_def, smul_eq_mul] at h
    exact Units.ext (by simpa using h)
  have hrigid : ∀ i, ∀ b ∈ H ⁻¹' U i, ∀ σ : ℤˣ,
      (∀ᶠ b' in 𝓝 b, σ • f' i b' = f' i b') → σ = 1 := by
    intro i b _ σ hσ
    have h1 := hσ.self_of_nhds
    simp only [f', Sigma.smul_mk, Sigma.mk.injEq, heq_eq_eq, true_and, ← Germ.coe_smul,
      Germ.coe_eq] at h1
    obtain ⟨y, hy, hyL⟩ := hdense.exists_mem_open isOpen_interior
      ⟨H b, mem_interior_iff_mem_nhds.2 h1⟩ |>.imp fun y hy => And.intro hy.2 hy.1
    have h2 : s i y = σ * s i y := hF hyL (interior_subset hy).symm
    exact mul_eq_right.1 h2.symm
  have hcompat' : ∀ i j, ∀ b ∈ H ⁻¹' U i ∩ H ⁻¹' U j,
      ∃ σ : ℤˣ, ∀ᶠ b' in 𝓝 b, f' j b' = σ • f' i b' := by
    intro i j b hb
    obtain ⟨σ, hσ⟩ := hcompat i j (H b) hb
    refine ⟨σ, (H.continuous.continuousAt.eventually (eventually_eventually_nhds.2 hσ)).mono
      fun b' hb' => ?_⟩
    simp only [f', Sigma.smul_mk, Sigma.mk.injEq, heq_eq_eq, true_and, ← Germ.coe_smul,
      Germ.coe_eq]
    refine hb'.mono fun y hy => ?_
    simp only [F, Pi.smul_apply]
    split_ifs with hyL
    · simp
    · simp [hy hyL, Units.smul_def]
  obtain ⟨dev, hdev⟩ := exists_forall_eventually_eq_smul (G := ℤˣ) (f := f')
    (fun i => (hU i).preimage H.continuous) hcov hcompat' hrigid
  choose idx hidx using hcov
  choose c hc using fun b : B => hdev (idx b) b (hidx b)
  refine ⟨fun b => c b * s (idx b) (H b), fun i b hb => ?_⟩
  obtain ⟨σ, hσ⟩ := hdev i b hb
  refine ⟨σ, hσ.mono fun b' hb' hL => ?_⟩
  have h2 : σ • f' i b' = c b' • f' (idx b') b' := hb'.symm.trans (hc b').self_of_nhds
  simp only [f', Sigma.smul_mk, Sigma.mk.injEq, heq_eq_eq, true_and, ← Germ.coe_smul,
    Germ.coe_eq] at h2
  have h3 := h2.self_of_nhds
  simp only [F, Pi.smul_apply, if_neg hL, Units.smul_def, smul_eq_mul] at h3
  exact (Units.ext (by simpa using h3)).symm

/-- **The global side.** Local sides which are locally constant off `L` and agree up to sign near
each common point are, up to sign, one function which is locally constant off `L`. -/
theorem exists_side [SimplyConnectedSpace X] [LocallyPathConnectedSpace X]
    (hU : ∀ i, IsOpen (U i)) (hcov : ∀ x, ∃ i, x ∈ U i) (hL : IsClosed L) (hdense : Dense Lᶜ)
    (hconst : ∀ i, ∀ x ∈ U i \ L, ∀ᶠ y in 𝓝 x, s i y = s i x)
    (hcompat : ∀ i j, ∀ x ∈ U i ∩ U j, SameSide L (s i) (s j) x) :
    ∃ f : X → ℤˣ, (∀ x ∉ L, ∀ᶠ y in 𝓝 x, f y = f x) ∧
      ∀ i, ∀ x ∈ U i, SameSide L (s i) f x := by
  obtain ⟨f, hf⟩ := exists_pullback_side hU hdense hcompat (ContinuousMap.id X) hcov
  refine ⟨f, fun x hx => ?_, fun i x hi => hf i x hi⟩
  obtain ⟨i, hi⟩ := hcov x
  obtain ⟨σ, hσ⟩ := hf i x hi
  filter_upwards [hσ, hL.isOpen_compl.mem_nhds hx, hconst i x ⟨hi, hx⟩] with y hy hyL hs
  simp only [ContinuousMap.id_apply] at hy
  rw [hy hyL, hσ.self_of_nhds hx, hs]
  rfl

/-- **Uniqueness.** On a preconnected open set two functions which agree up to sign near each
point agree up to one sign off `L`. -/
theorem exists_forall_eq_mul {W : Set X} (hW : IsPreconnected W) (hdense : Dense Lᶜ)
    (h : ∀ x ∈ W, SameSide L f g x) : ∃ σ : ℤˣ, ∀ x ∈ W, x ∉ L → g x = σ * f x := by
  classical
  rcases W.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
  · exact ⟨1, fun x hx => absurd hx (notMem_empty x)⟩
  let k : X → ℤˣ := fun x => if hx : x ∈ W then (h x hx).choose else 1
  have hk : ∀ x ∈ W, ∀ᶠ y in 𝓝 x, y ∉ L → g y = k x * f y := fun x hx => by
    simp only [k, dif_pos hx]
    exact (h x hx).choose_spec
  have hc : ContinuousOn k W := by
    intro x hx
    refine tendsto_nhds_of_eventually_eq ?_
    filter_upwards [(eventually_eventually_nhds.2 (hk x hx)).filter_mono nhdsWithin_le_nhds,
      self_mem_nhdsWithin] with y hy hyW
    obtain ⟨V, hV, hVo, hyV⟩ := eventually_nhds_iff.1 (hy.and (hk y hyW))
    obtain ⟨z, hzV, hz⟩ := hdense.inter_open_nonempty V hVo ⟨y, hyV⟩
    exact mul_right_cancel ((hV z hzV).2 hz ▸ (hV z hzV).1 hz : k y * f z = k x * f z)
  exact ⟨k x₀, fun x hx hxL => by
    rw [(hk x hx).self_of_nhds hxL, hW.constant hc hx hx₀]⟩

end Parity
