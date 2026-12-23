/-
Functions with a prescribed derivative along a submanifold.
-/
import Canon.Lemmas.Manifold.ImmersionCriterion
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# Functions with a prescribed derivative along a submanifold

Let a family of points `Θ x` of a vector space and of linear maps `A x` into it be given.  We look
for a function that vanishes at all points `Θ x` and whose derivative there is prescribed on the
image of `A x`.

## Main results

* `Supplements.exists_local_jet`: near a point such a function exists if the images of the
  derivative of `Θ` and of `A` meet only in zero.
* `Supplements.exists_global_jet`: functions that do this near the points of a compact set are put
  together to one function.
-/

open Set Filter
open scoped ContDiff Manifold Topology

namespace Supplements

section Local

variable {P E F : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [FiniteDimensional ℝ F] {O : Set P} {Θ : P → F} {A : P → E →L[ℝ] F}
  {α : P → E →L[ℝ] ℝ} {x₀ : P}

/-- Near a point there is a function that vanishes at the points of an immersed family and has a
prescribed derivative in the directions of a complement. -/
theorem exists_local_jet (hO : IsOpen O) (hx : x₀ ∈ O) (hΘ : ContDiffOn ℝ ∞ Θ O)
    (hA : ContDiffOn ℝ ∞ A O) (hα : ContDiffOn ℝ ∞ α O)
    (hinj : ∀ b a, fderiv ℝ Θ x₀ b + A x₀ a = 0 → b = 0 ∧ a = 0) :
    ∃ (U : Set F) (V : Set P) (h : F → ℝ), IsOpen U ∧ Θ x₀ ∈ U ∧ IsOpen V ∧ x₀ ∈ V ∧
      ContDiffOn ℝ ∞ h U ∧
        ∀ x ∈ V, Θ x ∈ U → h (Θ x) = 0 ∧ ∀ a, fderiv ℝ h (Θ x) (A x a) = α x a := by
  let G : P × E → F := fun p => Θ p.1 + A p.1 p.2
  have hOE : IsOpen (O ×ˢ (univ : Set E)) := hO.prod isOpen_univ
  have hG : ContDiffOn ℝ ∞ G (O ×ˢ (univ : Set E)) :=
    (hΘ.comp contDiff_fst.contDiffOn fun p hp => hp.1).add
      ((hA.comp contDiff_fst.contDiffOn fun p hp => hp.1).clm_apply contDiff_snd.contDiffOn)
  have hd : ∀ x ∈ O, ∀ b a, fderiv ℝ G (x, 0) (b, a) = fderiv ℝ Θ x b + A x a := fun x hx b a => by
    have h1 : HasFDerivAt (fun p : P × E => Θ p.1) _ (x, 0) := HasFDerivAt.comp (x, (0 : E))
      ((hΘ.contDiffAt (hO.mem_nhds hx)).differentiableAt (by simp)).hasFDerivAt hasFDerivAt_fst
    have h2 : HasFDerivAt (fun p : P × E => A p.1) _ (x, 0) := HasFDerivAt.comp (x, (0 : E))
      ((hA.contDiffAt (hO.mem_nhds hx)).differentiableAt (by simp)).hasFDerivAt hasFDerivAt_fst
    have h3 := h1.add (h2.clm_apply hasFDerivAt_snd)
    refine (DFunLike.congr_fun h3.fderiv (b, a)).trans ?_
    simp
  obtain ⟨q, -, L, Φ, V, hV, haV, hVO, hΦ, -, hΦG⟩ := Manifold.exists_straightening (by simp) hOE
    ⟨hx, mem_univ 0⟩ hG ((injective_iff_map_eq_zero _).2 fun p hp => by
      obtain ⟨h1, h2⟩ := hinj p.1 p.2 ((hd x₀ hx p.1 p.2).symm.trans hp)
      exact Prod.ext h1 h2)
  let ξ : F → P × E := fun z => (L.symm (Φ z)).1
  have hξ : ContDiffOn ℝ ∞ ξ Φ.source := (L.symm.contDiff.comp_contDiffOn hΦ).fst
  have hξG : ∀ p ∈ V, ξ (G p) = p := fun p hp => by simp [ξ, (hΦG p hp).2]
  have hG0 : ∀ x, G (x, 0) = Θ x := fun x => by simp [G]
  have hU : IsOpen (Φ.source ∩ ξ ⁻¹' (O ×ˢ univ)) :=
    hξ.continuousOn.isOpen_inter_preimage Φ.open_source hOE
  have hVx : IsOpen ((fun x : P => (x, (0 : E))) ⁻¹' V) := hV.preimage (by fun_prop)
  refine ⟨Φ.source ∩ ξ ⁻¹' (O ×ˢ univ), (fun x : P => (x, (0 : E))) ⁻¹' V,
    fun z => α (ξ z).1 (ξ z).2, hU, ?_, hVx, haV, ?_, fun x hxV hxU => ?_⟩
  · rw [← hG0]
    refine ⟨(hΦG _ haV).1, ?_⟩
    rw [mem_preimage, hξG _ haV]
    exact ⟨hx, mem_univ _⟩
  · exact (hα.comp (hξ.mono inter_subset_left).fst fun z hz => hz.2.1).clm_apply
      (hξ.mono inter_subset_left).snd
  · have h0 : ξ (Θ x) = (x, 0) := by rw [← hG0, hξG _ hxV]
    refine ⟨by simp [h0], fun a => ?_⟩
    have hxO : x ∈ O := (hVO hxV).1
    have h1 : HasDerivAt (fun u : ℝ => Θ x + A x (u • a)) (A x a) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (A x a)).const_add (Θ x)
    have h2 : DifferentiableAt ℝ (fun z => α (ξ z).1 (ξ z).2) (Θ x) :=
      (((hα.comp (hξ.mono inter_subset_left).fst fun z hz => hz.2.1).clm_apply
        (hξ.mono inter_subset_left).snd).contDiffAt (hU.mem_nhds hxU)).differentiableAt (by simp)
    have h3 := h2.hasFDerivAt.comp_hasDerivAt_of_eq 0 h1 (by simp)
    have h4 : (fun u : ℝ => α x (u • a)) =ᶠ[𝓝 0]
        (fun z => α (ξ z).1 (ξ z).2) ∘ fun u : ℝ => Θ x + A x (u • a) := by
      have h5 : ContinuousAt (fun u : ℝ => (x, u • a)) 0 := by fun_prop
      filter_upwards [h5 (hV.mem_nhds (by simpa using hxV))] with u hu
      rw [Function.comp_apply, show Θ x + A x (u • a) = G (x, u • a) from rfl, hξG _ hu]
    refine (h3.congr_of_eventuallyEq h4).unique ?_
    simpa using (hasDerivAt_id (0 : ℝ)).smul_const (α x a)

end Local

section Global

variable {X E F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {Θ : X → F} {A : X → E → F} {α : X → E → ℝ} {S : Set F}

/-- Functions with a prescribed derivative near the points of a compact set are put together by a
partition of unity. -/
theorem exists_global_jet (hS : IsCompact S)
    (h : ∀ z ∈ S, ∃ (U : Set F) (f : F → ℝ), IsOpen U ∧ z ∈ U ∧ ContDiffOn ℝ ∞ f U ∧
      ∀ x, Θ x ∈ U → f (Θ x) = 0 ∧ ∀ a, fderiv ℝ f (Θ x) (A x a) = α x a) :
    ∃ f : F → ℝ, ContDiff ℝ ∞ f ∧ (∀ x, f (Θ x) = 0) ∧
      ∀ x, Θ x ∈ S → ∀ a, fderiv ℝ f (Θ x) (A x a) = α x a := by
  choose! U f hU hz hf hx using h
  obtain ⟨t, htS, ht⟩ := hS.elim_nhds_subcover U fun z hz' => (hU z hz').mem_nhds (hz z hz')
  obtain ⟨ρ, hρ⟩ := SmoothPartitionOfUnity.exists_isSubordinate 𝓘(ℝ, F) hS.isClosed
    (fun z : t => U z) (fun z => hU _ (htS _ z.2)) (by rwa [iUnion_subtype])
  have hρ' : ∀ i, ContDiff ℝ ∞ (ρ i) := fun i => (ρ i).contMDiff.contDiff
  have h0 : ∀ i : t, ∀ z ∉ U i, (fun z => ρ i z * f i z) =ᶠ[𝓝 z] 0 := fun i z hz' => by
    filter_upwards [(isClosed_tsupport (ρ i)).isOpen_compl.mem_nhds fun h => hz' (hρ i h)] with y hy
    simp [image_eq_zero_of_notMem_tsupport hy]
  refine ⟨fun z => ∑ i, ρ i z * f i z, ContDiff.sum fun i _ => contDiff_iff_contDiffAt.2
    fun z => ?_, fun x => Finset.sum_eq_zero fun i _ => ?_, fun x hxS a => ?_⟩
  · by_cases hz' : z ∈ U i
    · exact (hρ' i).contDiffAt.mul
        ((hf _ (htS _ i.2)).contDiffAt ((hU _ (htS _ i.2)).mem_nhds hz'))
    · exact contDiffAt_const.congr_of_eventuallyEq (h0 i z hz')
  · by_cases hz' : Θ x ∈ U i
    · rw [(hx _ (htS _ i.2) x hz').1, mul_zero]
    · exact (h0 i _ hz').eq_of_nhds
  · have h1 : ∀ i : t, ∃ D, HasFDerivAt (fun z => ρ i z * f i z) D (Θ x) ∧
        D (A x a) = ρ i (Θ x) * α x a := fun i => by
      by_cases hz' : Θ x ∈ U i
      · refine ⟨_, ((hρ' i).differentiable (by simp) (Θ x)).hasFDerivAt.mul
          (((hf _ (htS _ i.2)).contDiffAt ((hU _ (htS _ i.2)).mem_nhds hz')).differentiableAt
            (by simp)).hasFDerivAt, ?_⟩
        simp [(hx _ (htS _ i.2) x hz').1, (hx _ (htS _ i.2) x hz').2]
      · refine ⟨_, (hasFDerivAt_const (0 : ℝ) (Θ x)).congr_of_eventuallyEq (h0 i _ hz'), ?_⟩
        simp [image_eq_zero_of_notMem_tsupport fun h => hz' (hρ i h)]
    choose D hD hD' using h1
    have h2 := ρ.sum_eq_one hxS
    rw [finsum_eq_sum_of_fintype] at h2
    rw [(HasFDerivAt.fun_sum fun i _ => hD i).fderiv, sum_apply,
      Finset.sum_congr rfl fun i _ => hD' i, ← Finset.sum_mul, h2, one_mul]

end Global

end Supplements
