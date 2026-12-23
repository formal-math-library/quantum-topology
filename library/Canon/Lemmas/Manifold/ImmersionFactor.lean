import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions

/-!
# Maps that factor through an injective immersion

A smooth map `j'` from a manifold, possibly with boundary, into a finite-dimensional vector space
whose differentials are injective detects smoothness: a continuous map `Φ` into the manifold is
smooth as soon as `j' ∘ Φ` is smooth.  For a compact manifold and an injective `j'`, no
continuity has to be assumed.

At a boundary point there is no inverse function theorem to apply, so the proof differentiates
directly: in charts, and after composing `j'` with a linear left inverse of its differential, the
map `Φ` becomes a continuous map `h` between subsets of vector spaces, with `G ∘ h` smooth for a
smooth `G` with invertible derivatives.  Such an `h` is differentiable with derivative
`(DG ∘ h)⁻¹ ∘ D(G ∘ h)`, and by induction it is smooth.

## Main results

* `Manifold.hasFDerivWithinAt_of_comp_left`, `Manifold.contDiffOn_of_comp_left`: left
  cancellation of a map with invertible derivative, for derivatives within sets and for
  smoothness on sets with unique derivatives.
* `Manifold.contMDiffAt_of_comp_eq_of_injective_mfderiv`: the statement for manifolds, at a
  point.
* `Manifold.contMDiff_of_comp_eq_of_injective_mfderiv`: the statement for a compact manifold.
-/

open Set Filter Topology Function Asymptotics
open scoped Manifold ContDiff

namespace Manifold

section VectorSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Left cancellation of a map with invertible derivative, within sets: if `G` has the
invertible derivative `A` at `h u₀` within `s'`, the composite `G ∘ h` has the derivative `B` at
`u₀` within `s`, and `h` tends to `h u₀` within `s'` along `s`, then `h` has the derivative
`A⁻¹ ∘ B` at `u₀` within `s`. -/
theorem hasFDerivWithinAt_of_comp_left {G : E' → F} {A : E' ≃L[ℝ] F} {h : E → E'}
    {B : E →L[ℝ] F} {s : Set E} {s' : Set E'} {u₀ : E}
    (hh : Tendsto h (𝓝[s] u₀) (𝓝[s'] (h u₀)))
    (hG : HasFDerivWithinAt G (A : E' →L[ℝ] F) s' (h u₀))
    (hg : HasFDerivWithinAt (G ∘ h) B s u₀) :
    HasFDerivWithinAt h ((A.symm : F →L[ℝ] E').comp B) s u₀ := by
  have e1 : (fun u => G (h u) - G (h u₀) - A (h u - h u₀)) =o[𝓝[s] u₀] fun u => h u - h u₀ :=
    hG.isLittleO.comp_tendsto hh
  have e2 : (fun u => G (h u) - G (h u₀) - B (u - u₀)) =o[𝓝[s] u₀] fun u => u - u₀ :=
    hg.isLittleO
  -- `A X = O(X)` and `X = O(A X)`
  have hAX : (fun u => h u - h u₀) =O[𝓝[s] u₀] fun u => A (h u - h u₀) :=
    ((A.symm : F →L[ℝ] E').isBigO_comp _ _).congr_left fun u => by simp
  have e1' : (fun u => G (h u) - G (h u₀) - A (h u - h u₀)) =o[𝓝[s] u₀]
      fun u => A (h u - h u₀) := e1.trans_isBigO hAX
  -- `A X - r = B δ + e2 = O(δ)`
  have hO : (fun u => A (h u - h u₀) - -(G (h u) - G (h u₀) - A (h u - h u₀))) =O[𝓝[s] u₀]
      fun u => u - u₀ := by
    have h3 : (fun u => B (u - u₀) + (G (h u) - G (h u₀) - B (u - u₀))) =O[𝓝[s] u₀]
        fun u => u - u₀ := (B.isBigO_comp _ _).add e2.isBigO
    refine h3.congr_left fun u => ?_
    abel
  have hAX' : (fun u => A (h u - h u₀)) =O[𝓝[s] u₀] fun u => u - u₀ :=
    (e1'.neg_left.right_isBigO_sub).trans hO
  have hX : (fun u => h u - h u₀) =O[𝓝[s] u₀] fun u => u - u₀ := hAX.trans hAX'
  have e1'' : (fun u => G (h u) - G (h u₀) - A (h u - h u₀)) =o[𝓝[s] u₀] fun u => u - u₀ :=
    e1.trans_isBigO hX
  have key : (fun u => A (h u - h u₀) - B (u - u₀)) =o[𝓝[s] u₀] fun u => u - u₀ := by
    refine (e2.sub e1'').congr_left fun u => ?_
    abel
  refine .of_isLittleO ?_
  refine (((A.symm : F →L[ℝ] E').isBigO_comp _ _).trans_isLittleO key).congr_left fun u => ?_
  simp [map_sub]

/-- Left cancellation of a smooth map with invertible derivatives, on sets with unique
derivatives: if `G` is smooth on `s'` with invertible derivative at every point of `s'`, and `h`
is a continuous map from `s` to `s'` such that `G ∘ h` is smooth on `s`, then `h` is smooth on
`s`. -/
theorem contDiffOn_of_comp_left [CompleteSpace E'] {G : E' → F} {h : E → E'} {s : Set E}
    {s' : Set E'} (hs : UniqueDiffOn ℝ s) (hs' : UniqueDiffOn ℝ s') (hG : ContDiffOn ℝ ∞ G s')
    (hinv : ∀ y ∈ s', (fderivWithin ℝ G s' y).IsInvertible) (hmaps : MapsTo h s s')
    (hc : ContinuousOn h s) (hg : ContDiffOn ℝ ∞ (G ∘ h) s) : ContDiffOn ℝ ∞ h s := by
  have hder : ∀ u ∈ s, HasFDerivWithinAt h
      ((ContinuousLinearMap.inverse (fderivWithin ℝ G s' (h u))).comp
        (fderivWithin ℝ (G ∘ h) s u)) s u := by
    intro u hu
    obtain ⟨A, hA⟩ := hinv (h u) (hmaps hu)
    have h1 : HasFDerivWithinAt G (A : E' →L[ℝ] F) s' (h u) := by
      rw [hA]
      exact ((hG.differentiableOn (by simp)) (h u) (hmaps hu)).hasFDerivWithinAt
    have h2 : HasFDerivWithinAt (G ∘ h) (fderivWithin ℝ (G ∘ h) s u) s u :=
      ((hg.differentiableOn (by simp)) u hu).hasFDerivWithinAt
    have h3 : Tendsto h (𝓝[s] u) (𝓝[s'] (h u)) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ (hc u hu)
        (eventually_mem_nhdsWithin.mono fun x hx => hmaps hx)
    have h4 := hasFDerivWithinAt_of_comp_left h3 h1 h2
    rwa [← hA, ContinuousLinearMap.inverse_equiv]
  have hfd : ∀ u ∈ s, fderivWithin ℝ h s u =
      (ContinuousLinearMap.inverse (fderivWithin ℝ G s' (h u))).comp
        (fderivWithin ℝ (G ∘ h) s u) := fun u hu => (hder u hu).fderivWithin (hs u hu)
  have hdiff : DifferentiableOn ℝ h s := fun u hu => (hder u hu).differentiableWithinAt
  have key : ∀ n : ℕ, ContDiffOn ℝ n h s := by
    intro n
    induction n with
    | zero => exact contDiffOn_zero.2 hc
    | succ n ih =>
      have hn : ((n + 1 : ℕ) : WithTop ℕ∞) = (n : WithTop ℕ∞) + 1 := by norm_cast
      rw [hn, contDiffOn_succ_iff_fderivWithin hs]
      refine ⟨hdiff, fun h' => absurd h' (by simp), ?_⟩
      have h5 : ContDiffOn ℝ n (fun u => fderivWithin ℝ G s' (h u)) s :=
        (hG.fderivWithin hs' (m := n) (mod_cast le_top)).comp ih hmaps
      have h6 : ContDiffOn ℝ n
          (fun u => ContinuousLinearMap.inverse (fderivWithin ℝ G s' (h u))) s := by
        intro u hu
        obtain ⟨A, hA⟩ := hinv (h u) (hmaps hu)
        have h7 : ContDiffAt ℝ n (ContinuousLinearMap.inverse : (E' →L[ℝ] F) → F →L[ℝ] E')
            (fderivWithin ℝ G s' (h u)) := hA ▸ contDiffAt_map_inverse A
        exact h7.comp_contDiffWithinAt u (h5 u hu)
      have h8 : ContDiffOn ℝ n (fderivWithin ℝ (G ∘ h) s) s :=
        hg.fderivWithin hs (m := n) (mod_cast le_top)
      exact (h6.clm_comp h8).congr hfd
  exact contDiffOn_infty.2 key

end VectorSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {M' : Type*} [TopologicalSpace M'] [ChartedSpace H' M'] [IsManifold I' ∞ M']
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

/-- Let `j'` be a smooth map from a manifold, possibly with boundary, to a finite-dimensional
vector space.  A continuous map `Φ` into the manifold for which `j' ∘ Φ` is a smooth map `g` is
smooth at every point `m` such that the differential of `j'` at `Φ m` is injective; `Φ m` may be
a boundary point. -/
theorem contMDiffAt_of_comp_eq_of_injective_mfderiv {j' : M' → V} {g : M → V} {Φ : M → M'}
    (hj' : ContMDiff I' 𝓘(ℝ, V) ∞ j') (hg : ContMDiff I 𝓘(ℝ, V) ∞ g) (hΦc : Continuous Φ)
    (hΦ : ∀ m, j' (Φ m) = g m) {m : M} (hd : Injective (mfderiv I' 𝓘(ℝ, V) j' (Φ m))) :
    ContMDiffAt I I' ∞ Φ m := by
  have : CompleteSpace E' := FiniteDimensional.complete ℝ E'
  obtain ⟨ρ, hρ⟩ := (mfderiv I' 𝓘(ℝ, V) j' (Φ m)).toLinearMap.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.2 hd)
  let ρc : V →L[ℝ] E' := LinearMap.toContinuousLinearMap ρ
  set ψ := extChartAt I m with hψ
  set ψ' := extChartAt I' (Φ m) with hψ'
  let G : E' → E' := ρc ∘ j' ∘ ψ'.symm
  have hG : ContDiffOn ℝ ∞ G ψ'.target :=
    contMDiffOn_iff_contDiffOn.1
      ((ρc.contMDiff.comp hj').comp_contMDiffOn (contMDiffOn_extChartAt_symm (Φ m)))
  have hu' : UniqueDiffOn ℝ ψ'.target := uniqueDiffOn_extChartAt_target (Φ m)
  -- the derivative of `G` at the base point is the identity
  have hG0 : HasFDerivWithinAt G (ContinuousLinearMap.id ℝ E') ψ'.target (ψ' (Φ m)) := by
    have h1 : HasMFDerivAt I' 𝓘(ℝ, V) j' (Φ m) (mfderiv I' 𝓘(ℝ, V) j' (Φ m)) :=
      ((hj' (Φ m)).mdifferentiableAt (by simp)).hasMFDerivAt
    have h2 : HasFDerivWithinAt (j' ∘ ψ'.symm) (mfderiv I' 𝓘(ℝ, V) j' (Φ m)) (range I')
        (ψ' (Φ m)) := h1.2
    have h3 := ρc.hasFDerivAt.comp_hasFDerivWithinAt (ψ' (Φ m))
      (h2.mono (extChartAt_target_subset_range (Φ m)))
    have h4 : ρc.comp (mfderiv I' 𝓘(ℝ, V) j' (Φ m)) = ContinuousLinearMap.id ℝ E' := by
      ext v
      exact LinearMap.congr_fun hρ v
    exact h3.congr_fderiv h4
  -- the points of the chart where the derivative of `G` is invertible
  have hcd : ContinuousOn (fderivWithin ℝ G ψ'.target) ψ'.target :=
    hG.continuousOn_fderivWithin hu' (by simp)
  obtain ⟨U', hU'o, hU'⟩ := continuousOn_iff'.1 hcd _
    (ContinuousLinearEquiv.isOpen (𝕜 := ℝ) (E := E') (F := E'))
  have hs' : UniqueDiffOn ℝ (ψ'.target ∩ U') := hu'.inter hU'o
  have hinv : ∀ y ∈ ψ'.target ∩ U', (fderivWithin ℝ G (ψ'.target ∩ U') y).IsInvertible := by
    intro y hy
    rw [fderivWithin_inter (hU'o.mem_nhds hy.2)]
    have h1 : y ∈ U' ∩ ψ'.target := ⟨hy.2, hy.1⟩
    rw [← hU'] at h1
    exact h1.1
  have hbase' : ψ' (Φ m) ∈ U' := by
    have h1 : ψ' (Φ m) ∈ fderivWithin ℝ G ψ'.target ⁻¹'
        range ((↑) : (E' ≃L[ℝ] E') → E' →L[ℝ] E') ∩ ψ'.target := by
      refine ⟨?_, mem_extChartAt_target (Φ m)⟩
      rw [mem_preimage, hG0.fderivWithin (hu' _ (mem_extChartAt_target (Φ m)))]
      exact ⟨ContinuousLinearEquiv.refl ℝ E', rfl⟩
    rw [hU'] at h1
    exact h1.1
  -- the part of the chart of `m` that `Φ` maps into these points
  have hWo : IsOpen (Φ ⁻¹' (ψ'.source ∩ ψ' ⁻¹' U')) :=
    ((continuousOn_extChartAt (Φ m)).isOpen_inter_preimage (isOpen_extChartAt_source (Φ m))
      hU'o).preimage hΦc
  obtain ⟨U, hUo, hU⟩ := continuousOn_iff'.1 (continuousOn_extChartAt_symm (I := I) m) _ hWo
  have hs : UniqueDiffOn ℝ (ψ.target ∩ U) := (uniqueDiffOn_extChartAt_target m).inter hUo
  have hmem : ∀ u ∈ ψ.target ∩ U, Φ (ψ.symm u) ∈ ψ'.source ∧ ψ' (Φ (ψ.symm u)) ∈ U' := by
    intro u hu
    have h1 : u ∈ U ∩ ψ.target := ⟨hu.2, hu.1⟩
    rw [← hU] at h1
    exact h1.1
  have hmaps : MapsTo (ψ' ∘ Φ ∘ ψ.symm) (ψ.target ∩ U) (ψ'.target ∩ U') :=
    fun u hu => ⟨ψ'.map_source (hmem u hu).1, (hmem u hu).2⟩
  have hc : ContinuousOn (ψ' ∘ Φ ∘ ψ.symm) (ψ.target ∩ U) :=
    (continuousOn_extChartAt (Φ m)).comp
      ((hΦc.comp_continuousOn (continuousOn_extChartAt_symm m)).mono inter_subset_left)
      fun u hu => (hmem u hu).1
  have hcomp : ContDiffOn ℝ ∞ (G ∘ (ψ' ∘ Φ ∘ ψ.symm)) (ψ.target ∩ U) := by
    have h1 : ContDiffOn ℝ ∞ (ρc ∘ g ∘ ψ.symm) ψ.target :=
      contMDiffOn_iff_contDiffOn.1
        ((ρc.contMDiff.comp hg).comp_contMDiffOn (contMDiffOn_extChartAt_symm m))
    refine (h1.mono inter_subset_left).congr fun u hu => ?_
    change ρc (j' (ψ'.symm (ψ' (Φ (ψ.symm u))))) = ρc (g (ψ.symm u))
    rw [ψ'.left_inv (hmem u hu).1, hΦ]
  have hsm : ContDiffOn ℝ ∞ (ψ' ∘ Φ ∘ ψ.symm) (ψ.target ∩ U) :=
    contDiffOn_of_comp_left hs hs' (hG.mono inter_subset_left) hinv hmaps hc hcomp
  have hbase : ψ m ∈ ψ.target ∩ U := by
    refine ⟨mem_extChartAt_target m, ?_⟩
    have h1 : ψ m ∈ ψ.symm ⁻¹' (Φ ⁻¹' (ψ'.source ∩ ψ' ⁻¹' U')) ∩ ψ.target := by
      refine ⟨?_, mem_extChartAt_target m⟩
      rw [mem_preimage, ψ.left_inv (mem_extChartAt_source m)]
      exact ⟨mem_extChartAt_source (Φ m), hbase'⟩
    rw [hU] at h1
    exact h1.1
  rw [contMDiffAt_iff]
  refine ⟨hΦc.continuousAt, (hsm (ψ m) hbase).mono_of_mem_nhdsWithin ?_⟩
  exact Filter.inter_mem (extChartAt_target_mem_nhdsWithin m)
    (mem_nhdsWithin_of_mem_nhds (hUo.mem_nhds hbase.2))

/-- A map `Φ` into a compact manifold, possibly with boundary, is smooth as soon as its composite
with a smooth injective map `j'` with injective differentials into a finite-dimensional vector
space is smooth. -/
theorem contMDiff_of_comp_eq_of_injective_mfderiv [CompactSpace M'] {j' : M' → V}
    (hj' : ContMDiff I' 𝓘(ℝ, V) ∞ j') (hinj : Injective j')
    (hd : ∀ m', Injective (mfderiv I' 𝓘(ℝ, V) j' m'))
    {g : M → V} (hg : ContMDiff I 𝓘(ℝ, V) ∞ g) {Φ : M → M'}
    (hΦ : ∀ m, j' (Φ m) = g m) : ContMDiff I I' ∞ Φ := by
  have hemb : Topology.IsClosedEmbedding j' := hj'.continuous.isClosedEmbedding hinj
  have hcomp : j' ∘ Φ = g := funext hΦ
  have hΦc : Continuous Φ :=
    hemb.isEmbedding.continuous_iff.2 (hcomp ▸ hg.continuous)
  exact fun m => contMDiffAt_of_comp_eq_of_injective_mfderiv hj' hg hΦc hΦ (hd (Φ m))

end Manifold
