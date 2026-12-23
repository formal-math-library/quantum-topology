/-
Differentials of two points that satisfy the linear loop equation in each of them.
-/
import Canon.Lemmas.TopologicalRecursion.CoordinateTest
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-!
# The linear loop equation

A differential `u` satisfies the linear loop equation at `a` when `u + σ^* u` extends
holomorphically to `a`; the extension is invariant under `σ`, so it vanishes at `a`.  A
differential of two points given by a finite sum of products satisfies the equation in each point
as soon as its coefficients in a coordinate at the origin are symmetric and give differentials
satisfying it.  Its values at conjugate points are then those on the diagonal with the opposite
sign, up to a term that vanishes at `a`.

## Main results

* `TopologicalRecursion.VanishesAt`, `TopologicalRecursion.loopSubmodule`.
* `TopologicalRecursion.mem_loopSubmodule_of_extends`: holomorphy suffices.
* `TopologicalRecursion.vanishesAt_symmetrised`: products at conjugate points.
* `TopologicalRecursion.exists_symmetric_decomposition`: two points.
-/

noncomputable section

namespace TopologicalRecursion

open Filter
open scoped Topology

/-- The germ `F` extends holomorphically to `a` with the value `0`. -/
def VanishesAt (F : ℂ → ℂ) (a : ℂ) : Prop :=
  ∃ t, AnalyticAt ℂ t a ∧ t a = 0 ∧ F =ᶠ[𝓝[≠] a] t

variable {F G u v : ℂ → ℂ} {a : ℂ} {R : Finset ℂ} {σ : ℂ → ℂ → ℂ}

/-- Only the punctured germ matters. -/
theorem VanishesAt.congr (h : VanishesAt F a) (he : F =ᶠ[𝓝[≠] a] G) : VanishesAt G a :=
  let ⟨t, ht, h0, hF⟩ := h
  ⟨t, ht, h0, he.symm.trans hF⟩

/-- The zero germ. -/
theorem vanishesAt_zero : VanishesAt (fun _ => 0) a :=
  ⟨fun _ => 0, analyticAt_const, rfl, EventuallyEq.rfl⟩

/-- Sums. -/
theorem VanishesAt.add (h : VanishesAt F a) (h' : VanishesAt G a) :
    VanishesAt (fun z => F z + G z) a :=
  let ⟨t, ht, h0, hF⟩ := h
  let ⟨s, hs, h1, hG⟩ := h'
  ⟨fun z => t z + s z, ht.add hs, by simp [h0, h1], hF.fun_add hG⟩

/-- Finite sums. -/
theorem VanishesAt.sum {κ : Type*} (s : Finset κ) {Fs : κ → ℂ → ℂ}
    (h : ∀ i ∈ s, VanishesAt (Fs i) a) : VanishesAt (fun z => ∑ i ∈ s, Fs i z) a := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using vanishesAt_zero
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self i s)).add
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

/-- Multiples by analytic germs. -/
theorem VanishesAt.analytic_mul (h : VanishesAt F a) (hG : AnalyticAt ℂ G a) :
    VanishesAt (fun z => G z * F z) a :=
  let ⟨t, ht, h0, hF⟩ := h
  ⟨fun z => G z * t z, hG.mul ht, by simp [h0],
    (EventuallyEq.refl (𝓝[≠] a) G).fun_mul hF⟩

/-- Constant multiples. -/
theorem VanishesAt.const_mul (h : VanishesAt F a) (c : ℂ) : VanishesAt (fun z => c * F z) a :=
  h.analytic_mul analyticAt_const

/-- Products. -/
theorem VanishesAt.mul (h : VanishesAt F a) (h' : VanishesAt G a) :
    VanishesAt (fun z => F z * G z) a :=
  let ⟨t, ht, h0, hF⟩ := h
  let ⟨s, hs, _, hG⟩ := h'
  ⟨fun z => t z * s z, ht.mul hs, by simp [h0], hF.fun_mul hG⟩

/-- The differentials that satisfy the linear loop equation at every point of `R`. -/
def loopSubmodule (σ : ℂ → ℂ → ℂ) (R : Finset ℂ) : Submodule ℂ (ℂ → ℂ) where
  carrier := {u | ∀ a ∈ R, VanishesAt (fun z => u z + u (σ a z) * deriv (σ a) z) a}
  add_mem' := fun {u v} hu hv a ha => ((hu a ha).add (hv a ha)).congr
    (Eventually.of_forall fun z => by simp only [Pi.add_apply]; ring)
  zero_mem' := fun a _ => vanishesAt_zero.congr (Eventually.of_forall fun z => by simp)
  smul_mem' := fun c u hu a ha => ((hu a ha).const_mul c).congr
    (Eventually.of_forall fun z => by simp only [Pi.smul_apply, smul_eq_mul]; ring)

variable {dx : ℂ → ℂ}

/-- A conjugation keeps the punctured neighbourhoods. -/
theorem IsDeckInvolution.tendsto_nhdsNE {τ : ℂ → ℂ} (hσ : IsDeckInvolution dx a τ) :
    Tendsto τ (𝓝[≠] a) (𝓝[≠] a) := by
  have h := hσ.2.1.continuousAt.tendsto
  rw [hσ.1] at h
  exact tendsto_nhdsWithin_iff.2
    ⟨h.mono_left nhdsWithin_le_nhds, hσ.eventually_ne.mono fun _ hz => hz.2⟩

/-- Only the germs at `R` matter. -/
theorem loopSubmodule_congr (hσ : ∀ a ∈ R, IsDeckInvolution dx a (σ a))
    (hu : u ∈ loopSubmodule σ R) (he : ∀ a ∈ R, u =ᶠ[𝓝[≠] a] v) : v ∈ loopSubmodule σ R :=
  fun a ha => (hu a ha).congr (by
    filter_upwards [he a ha, (hσ a ha).tendsto_nhdsNE.eventually (he a ha)] with z h1 h2
    rw [h1, h2])

/-- A differential with holomorphic `u + σ^* u` satisfies the linear loop equation. -/
theorem mem_loopSubmodule_of_extends (hσ : ∀ a ∈ R, IsDeckInvolution dx a (σ a))
    (hu : ∀ a ∈ R, ∃ h, AnalyticAt ℂ h a ∧
      ∀ᶠ z in 𝓝[≠] a, u z + u (σ a z) * deriv (σ a) z = h z) :
    u ∈ loopSubmodule σ R := by
  intro a ha
  obtain ⟨h, hh, he⟩ := hu a ha
  have hs := hσ a ha
  refine ⟨h, hh, ?_, he⟩
  have hinv := hs.eventually_apply_apply
  have hlim : Tendsto (σ a) (𝓝 a) (𝓝 a) := by
    have := hs.2.1.continuousAt.tendsto
    rwa [hs.1] at this
  have hd : ∀ᶠ z in 𝓝 a, deriv (σ a) (σ a z) * deriv (σ a) z = 1 := by
    filter_upwards [hinv.eventually_nhds, hs.2.1.eventually_analyticAt,
      hlim.eventually hs.2.1.eventually_analyticAt] with z hz hz1 hz2
    exact ((hz2.differentiableAt.hasDerivAt.comp z
      hz1.differentiableAt.hasDerivAt).congr_of_eventuallyEq (EventuallyEq.symm hz)).unique
        (hasDerivAt_id z)
  have hinvh : ∀ᶠ z in 𝓝[≠] a, h (σ a z) * deriv (σ a) z = h z := by
    filter_upwards [he, hs.tendsto_nhdsNE.eventually he, mem_nhdsWithin_of_mem_nhds hd,
      mem_nhdsWithin_of_mem_nhds hinv] with z e1 e2 e3 e4
    rw [← e1, ← e2, e4]
    linear_combination u z * e3
  have hl1 : Tendsto (fun z => h (σ a z) * deriv (σ a) z) (𝓝[≠] a) (𝓝 (-h a)) := by
    have hc : ContinuousAt (fun z => h (σ a z) * deriv (σ a) z) a :=
      (ContinuousAt.comp (by rw [hs.1]; exact hh.continuousAt) hs.2.1.continuousAt).mul
        hs.2.1.deriv.continuousAt
    have := hc.tendsto.mono_left (nhdsWithin_le_nhds (s := ({a}ᶜ : Set ℂ)))
    simpa [hs.1, hs.2.2.1] using this
  have := tendsto_nhds_unique hl1
    ((hh.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr' (EventuallyEq.symm hinvh))
  linear_combination (-1 / 2 : ℂ) * this

/-- **Products at conjugate points**: the symmetric product at `z, σ z` is minus the sum of the
products at the points, up to a term that vanishes at `a`. -/
theorem vanishesAt_symmetrised (hu : u ∈ loopSubmodule σ R) (hv : v ∈ loopSubmodule σ R)
    (ha : a ∈ R) :
    VanishesAt (fun z => (u z * v (σ a z) + u (σ a z) * v z) * deriv (σ a) z +
      (u z * v z + u (σ a z) * v (σ a z) * deriv (σ a) z ^ 2)) a :=
  ((hu a ha).mul (hv a ha)).congr (Eventually.of_forall fun z => by ring)

variable {ρ : ℂ → ℂ} {ι : Type*} [Fintype ι] {U V : ι → ℂ → ℂ}

/-- The coefficient of a finite combination. -/
theorem coordCoeff_sum_mul (hρ : AnalyticAt ℂ ρ 0) (hV : ∀ i, AnalyticAt ℂ (V i) 0) (c : ι → ℂ)
    (m : ℕ) :
    coordCoeff ρ (fun s => ∑ i, c i * V i s) m = ∑ i, c i * coordCoeff ρ (V i) m := by
  simp only [coordCoeff, Finset.sum_div, mul_div_assoc]
  have hm : ∀ i, MeromorphicAt (fun s => V i s / ρ s ^ m) 0 := fun i =>
    (hV i).meromorphicAt.fun_div (hρ.meromorphicAt.fun_pow m)
  rw [residue_sum _ fun i _ => (MeromorphicAt.const _ 0).fun_mul (hm i)]
  exact Finset.sum_congr rfl fun i _ => residue_const_mul (hm i) _

/-- **Two points.**  A finite sum `∑ U i z * V i w`, analytic off `R`, whose coefficients in the
second point satisfy the linear loop equation and whose double coefficients are symmetric, is a
finite sum of products of differentials that satisfy it. -/
theorem exists_symmetric_decomposition (hσ : ∀ a ∈ R, IsDeckInvolution dx a (σ a))
    (hρ : AnalyticAt ℂ ρ 0) (hρ0 : ρ 0 = 0) (hρ1 : deriv ρ 0 ≠ 0) (hR0 : (0 : ℂ) ∉ R)
    (hU : ∀ i, ∀ s ∉ R, AnalyticAt ℂ (U i) s) (hV : ∀ i, ∀ s ∉ R, AnalyticAt ℂ (V i) s)
    (hlin : ∀ m, (fun z => ∑ i, coordCoeff ρ (V i) m * U i z) ∈ loopSubmodule σ R)
    (hsym : ∀ n m, ∑ i, coordCoeff ρ (U i) n * coordCoeff ρ (V i) m =
      ∑ i, coordCoeff ρ (U i) m * coordCoeff ρ (V i) n) :
    ∃ U' V' : ι → ℂ → ℂ, (∀ i, U' i ∈ loopSubmodule σ R) ∧ (∀ i, V' i ∈ loopSubmodule σ R) ∧
      ∀ z ∉ R, ∀ w ∉ R, ∑ i, U i z * V i w = ∑ i, U' i z * V' i w ∧
        ∑ i, U i z * V i w = ∑ i, U i w * V i z := by
  have hfin : (R : Set ℂ).Finite := R.finite_toSet
  obtain ⟨p, hp⟩ := LinearMap.exists_extend (p := loopSubmodule σ R) LinearMap.id
  set π : (ℂ → ℂ) →ₗ[ℂ] (ℂ → ℂ) := (loopSubmodule σ R).subtype.comp p
  have hπ : ∀ x, π x ∈ loopSubmodule σ R := fun x => (p x).2
  have hπid : ∀ x ∈ loopSubmodule σ R, π x = x := fun x hx =>
    congrArg Subtype.val (LinearMap.congr_fun hp ⟨x, hx⟩)
  have hsum : ∀ (c : ι → ℂ) (W : ι → ℂ → ℂ),
      (fun z => ∑ i, c i * W i z) = ∑ i, c i • W i := fun c W => by
    funext z
    simp [Finset.sum_apply]
  have hπsum : ∀ (c : ι → ℂ) (W : ι → ℂ → ℂ),
      π (fun z => ∑ i, c i * W i z) = fun z => ∑ i, c i * π (W i) z := fun c W => by
    rw [hsum, hsum, map_sum]
    exact Finset.sum_congr rfl fun i _ => map_smul π _ _
  have hanV : ∀ (c : ι → ℂ), ∀ s ∉ (R : Set ℂ),
      AnalyticAt ℂ (fun w => ∑ i, c i * V i w) s := fun c s hs =>
    Finset.analyticAt_fun_sum _ fun i _ => analyticAt_const.fun_mul (hV i s hs)
  have hV0 : ∀ i, AnalyticAt ℂ (V i) 0 := fun i => hV i 0 hR0
  have hU0 : ∀ i, AnalyticAt ℂ (U i) 0 := fun i => hU i 0 hR0
  have step1 : ∀ z, ∀ w ∉ R, ∑ i, π (U i) z * V i w = ∑ i, U i z * V i w := by
    intro z w hw
    refine sub_eq_zero.1 ?_
    have h := eq_zero_of_coordSeries_eq_zero hρ hρ0 hρ1 hfin hR0
      (hanV fun i => π (U i) z - U i z) (PowerSeries.ext fun m => ?_) hw
    · simpa [sub_mul, Finset.sum_sub_distrib] using h
    · have h := congrFun ((hπsum (fun i => coordCoeff ρ (V i) m) U).symm.trans
        (hπid _ (hlin m))) z
      simp only [coordSeries, PowerSeries.coeff_mk, map_zero]
      rw [coordCoeff_sum_mul hρ hV0]
      simp only [sub_mul, Finset.sum_sub_distrib, sub_eq_zero]
      simpa [mul_comm] using h
  have hinner : ∀ n, ∀ z ∉ R, ∑ i, coordCoeff ρ (V i) n * U i z =
      ∑ i, coordCoeff ρ (U i) n * V i z := by
    intro n z hz
    refine sub_eq_zero.1 ?_
    have hu : ∀ s ∉ (R : Set ℂ), AnalyticAt ℂ (fun z => ∑ i, coordCoeff ρ (V i) n * U i z -
        ∑ i, coordCoeff ρ (U i) n * V i z) s := fun s hs =>
      (Finset.analyticAt_fun_sum _ fun i _ => analyticAt_const.fun_mul (hU i s hs)).fun_sub
        (hanV _ s hs)
    refine eq_zero_of_coordSeries_eq_zero hρ hρ0 hρ1 hfin hR0 hu (PowerSeries.ext fun m => ?_) hz
    simp only [coordSeries, PowerSeries.coeff_mk, map_zero]
    have hmU := Finset.analyticAt_fun_sum Finset.univ fun i (_ : i ∈ Finset.univ) =>
      (analyticAt_const (v := coordCoeff ρ (V i) n)).fun_mul (hU0 i)
    have hmV := hanV (fun i => coordCoeff ρ (U i) n) 0 hR0
    have h := coordCoeff_add hρ hmU ((analyticAt_const (v := (-1 : ℂ))).fun_mul hmV) m
    simp only [neg_one_mul, ← sub_eq_add_neg] at h
    rw [h]
    have h2 : coordCoeff ρ (fun s => -∑ i, coordCoeff ρ (U i) n * V i s) m =
        -coordCoeff ρ (fun s => ∑ i, coordCoeff ρ (U i) n * V i s) m := by
      simpa using coordCoeff_const_mul hρ hmV (-1) m
    rw [h2, coordCoeff_sum_mul hρ hU0, coordCoeff_sum_mul hρ hV0, ← sub_eq_add_neg, sub_eq_zero]
    rw [hsym n m]
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  have hswap : ∀ z ∉ R, ∀ w ∉ R, ∑ i, U i z * V i w = ∑ i, U i w * V i z := by
    intro z hz w hw
    refine sub_eq_zero.1 ?_
    have h := eq_zero_of_coordSeries_eq_zero hρ hρ0 hρ1 hfin hR0
      (u := fun w => ∑ i, U i z * V i w - ∑ i, V i z * U i w) (fun s hs =>
        (hanV _ s hs).fun_sub (Finset.analyticAt_fun_sum _ fun i _ =>
          analyticAt_const.fun_mul (hU i s hs))) (PowerSeries.ext fun m => ?_) hw
    · simpa [mul_comm] using h
    simp only [coordSeries, PowerSeries.coeff_mk, map_zero]
    have hmV := hanV (fun i => U i z) 0 hR0
    have hmU := Finset.analyticAt_fun_sum Finset.univ fun i (_ : i ∈ Finset.univ) =>
      (analyticAt_const (v := V i z)).fun_mul (hU0 i)
    have h := coordCoeff_add hρ hmV ((analyticAt_const (v := (-1 : ℂ))).fun_mul hmU) m
    rw [coordCoeff_const_mul hρ hmU] at h
    simp only [neg_one_mul, ← sub_eq_add_neg] at h
    rw [h, coordCoeff_sum_mul hρ hU0, coordCoeff_sum_mul hρ hV0, sub_eq_zero]
    simpa [mul_comm] using hinner m z hz
  refine ⟨fun i => π (U i), fun i => π (V i), fun i => hπ _, fun i => hπ _,
    fun z hz w hw => ⟨?_, hswap z hz w hw⟩⟩
  have hg : (fun w => ∑ i, π (U i) z * V i w) ∈ loopSubmodule σ R := by
    refine loopSubmodule_congr hσ (hπ (fun w => ∑ i, V i z * U i w)) fun a _ => ?_
    have hev : ∀ᶠ w in 𝓝[≠] a, w ∉ R := by
      filter_upwards [nhdsWithin_le_nhds
        ((R.finite_toSet.subset Set.sdiff_subset).isClosed.isOpen_compl.mem_nhds
          (show a ∉ (R : Set ℂ) \ {a} from fun h => h.2 rfl)), self_mem_nhdsWithin] with w h1 h2 h3
      exact h1 ⟨h3, h2⟩
    filter_upwards [hev] with w hw'
    rw [hπsum, step1 z w hw', hswap z hz w hw']
    simp only [mul_comm (V _ z)]
    exact step1 w z hz
  rw [← step1 z w hw]
  exact (congrFun ((hπsum (fun i => π (U i) z) V).symm.trans (hπid _ hg)) w).symm

end TopologicalRecursion
