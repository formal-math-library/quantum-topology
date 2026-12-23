/-
Left cancellation of a smooth map with invertible derivatives, on manifolds with boundary.
-/
import Canon.Lemmas.Manifold.ImmersionFactor

/-!
# Left cancellation of a local diffeomorphism

On a manifold with boundary there is no inverse function theorem, but a continuous inverse of a
smooth map with invertible derivatives is smooth.

## Main results

* `Manifold.isInvertible_of_injective_of_finrank_eq`: injective maps between vector spaces of the
  same dimension are invertible.
* `Manifold.contMDiffOn_of_comp_left`: if `f` is smooth with invertible derivatives and `f ∘ h` is
  smooth, then the continuous map `h` is smooth.
-/

open Filter Set Topology
open scoped ContDiff Manifold

namespace Manifold

variable {E E' E'' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup E']
  [NormedSpace ℝ E'] [CompleteSpace E'] [NormedAddCommGroup E''] [NormedSpace ℝ E'']
  {H H' H'' : Type*} [TopologicalSpace H] [TopologicalSpace H'] [TopologicalSpace H'']
  {I : ModelWithCorners ℝ E H} {I' : ModelWithCorners ℝ E' H'} {I'' : ModelWithCorners ℝ E'' H''}
  {M M' M'' : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [TopologicalSpace M'] [ChartedSpace H' M'] [IsManifold I' ∞ M'] [TopologicalSpace M'']
  [ChartedSpace H'' M''] [IsManifold I'' ∞ M'']

omit [CompleteSpace E'] in
/-- Injective maps between vector spaces of the same finite dimension are invertible. -/
theorem isInvertible_of_injective_of_finrank_eq [FiniteDimensional ℝ E] [FiniteDimensional ℝ E']
    {D : E →L[ℝ] E'} (hD : Function.Injective D) (h : Module.finrank ℝ E = Module.finrank ℝ E') :
    D.IsInvertible :=
  ⟨(D.toLinearMap.linearEquivOfInjective hD h).toContinuousLinearEquiv, rfl⟩

/-- **Left cancellation**: a continuous map `h` is smooth if `f ∘ h` is, for a smooth map `f` with
invertible derivatives. -/
theorem contMDiffOn_of_comp_left {f : M' → M''} {h : M → M'} {O : Set M} {O' : Set M'}
    (hO : IsOpen O) (hO' : IsOpen O') (hf : ContMDiffOn I' I'' ∞ f O')
    (hd : ∀ y ∈ O', (mfderiv I' I'' f y).IsInvertible) (hc : ContinuousOn h O)
    (hm : MapsTo h O O') (hfh : ContMDiffOn I I'' ∞ (f ∘ h) O) : ContMDiffOn I I' ∞ h O := by
  intro m hmO
  set ψ := extChartAt I m
  set ψ' := extChartAt I' (h m)
  set ψ'' := extChartAt I'' (f (h m))
  -- the part of the chart of `h m` where `f` has values in the chart of `f (h m)`
  let V' : Set M' := ψ'.source ∩ (O' ∩ f ⁻¹' ψ''.source)
  have hV' : IsOpen V' := (isOpen_extChartAt_source _).inter
    (hf.continuousOn.isOpen_inter_preimage hO' (isOpen_extChartAt_source _))
  have hmV' : h m ∈ V' := ⟨mem_extChartAt_source _, hm hmO, mem_extChartAt_source _⟩
  have hV : IsOpen (O ∩ h ⁻¹' V') := hc.isOpen_inter_preimage hO hV'
  obtain ⟨U', hU', hU''⟩ := continuousOn_iff'.1 (continuousOn_extChartAt_symm (I := I') (h m)) _ hV'
  obtain ⟨U, hU, hU2⟩ := continuousOn_iff'.1 (continuousOn_extChartAt_symm (I := I) m) _ hV
  have hs' {y : E'} (hy : y ∈ ψ'.target ∩ U') : ψ'.symm y ∈ V' := by
    have h1 : y ∈ U' ∩ ψ'.target := ⟨hy.2, hy.1⟩
    rw [← hU''] at h1
    exact h1.1
  have hs {x : E} (hx : x ∈ ψ.target ∩ U) : ψ.symm x ∈ O ∩ h ⁻¹' V' := by
    have h1 : x ∈ U ∩ ψ.target := ⟨hx.2, hx.1⟩
    rw [← hU2] at h1
    exact h1.1
  have hmU : ψ m ∈ U := by
    have h1 : ψ m ∈ ψ.symm ⁻¹' (O ∩ h ⁻¹' V') ∩ ψ.target := by
      refine ⟨?_, mem_extChartAt_target m⟩
      rw [mem_preimage, extChartAt_to_inv]
      exact ⟨hmO, hmV'⟩
    rw [hU2] at h1
    exact h1.1
  let G : E' → E'' := ψ'' ∘ f ∘ ψ'.symm
  have hG : ContDiffOn ℝ ∞ G (ψ'.target ∩ U') := contMDiffOn_iff_contDiffOn.1 <|
    contMDiffOn_extChartAt.comp (hf.comp ((contMDiffOn_extChartAt_symm _).mono inter_subset_left)
      fun y hy => (hs' hy).2.1) fun y hy => by simpa [ψ''] using (hs' hy).2.2
  have hinv (y : E') (hy : y ∈ ψ'.target ∩ U') :
      (fderivWithin ℝ G (ψ'.target ∩ U') y).IsInvertible := by
    have hf' := (hs' hy).2
    let D : E' →L[ℝ] E'' := (mfderiv I'' 𝓘(ℝ, E'') ψ'' (f (ψ'.symm y))).comp
      ((mfderiv I' I'' f (ψ'.symm y)).comp (mfderivWithin 𝓘(ℝ, E') I' ψ'.symm (range I') y))
    have hD : D.IsInvertible := (isInvertible_mfderiv_extChartAt hf'.2).comp
      ((hd _ hf'.1).comp (isInvertible_mfderivWithin_extChartAt_symm hy.1))
    have h1 : HasMFDerivWithinAt 𝓘(ℝ, E') 𝓘(ℝ, E'') G (range I') y D :=
      (mdifferentiableAt_extChartAt (by simpa [ψ''] using hf'.2)).hasMFDerivAt
        |>.comp_hasMFDerivWithinAt y <| ((hf.contMDiffAt (hO'.mem_nhds hf'.1)).mdifferentiableAt
          (by simp)).hasMFDerivAt.comp_hasMFDerivWithinAt y
            (mdifferentiableWithinAt_extChartAt_symm hy.1).hasMFDerivWithinAt
    have h2 : HasFDerivWithinAt G D (ψ'.target ∩ U') y :=
      (hasMFDerivWithinAt_iff_hasFDerivWithinAt.1 h1).mono
        (inter_subset_left.trans (extChartAt_target_subset_range (h m)))
    rwa [h2.fderivWithin (((uniqueDiffOn_extChartAt_target (h m)).inter hU') y hy)]
  have hc' : ContinuousOn (h ∘ ψ.symm) (ψ.target ∩ U) :=
    hc.comp ((continuousOn_extChartAt_symm m).mono inter_subset_left) fun x hx => (hs hx).1
  have h1 : ContDiffOn ℝ ∞ (G ∘ (ψ' ∘ h ∘ ψ.symm)) (ψ.target ∩ U) := by
    refine (contMDiffOn_iff_contDiffOn.1 ((contMDiffOn_extChartAt (x := f (h m))).comp (hfh.comp
      ((contMDiffOn_extChartAt_symm m).mono inter_subset_left) fun x hx => (hs hx).1)
        fun x hx => ?_)).congr fun x hx => ?_
    · rw [← extChartAt_source I'']
      exact (hs hx).2.2.2
    · change ψ'' (f (ψ'.symm (ψ' (h (ψ.symm x))))) = ψ'' (f (h (ψ.symm x)))
      rw [ψ'.left_inv (hs hx).2.1]
  have h2 : ContDiffOn ℝ ∞ (ψ' ∘ h ∘ ψ.symm) (ψ.target ∩ U) := by
    refine contDiffOn_of_comp_left ((uniqueDiffOn_extChartAt_target m).inter hU)
      ((uniqueDiffOn_extChartAt_target (h m)).inter hU') hG hinv (fun x hx => ?_)
      ((continuousOn_extChartAt _).comp hc' fun x hx => (hs hx).2.1) h1
    have h3 := (hs hx).2
    have h4 : ψ' (h (ψ.symm x)) ∈ ψ'.symm ⁻¹' V' ∩ ψ'.target :=
      ⟨by rwa [mem_preimage, ψ'.left_inv h3.1], ψ'.map_source h3.1⟩
    rw [hU''] at h4
    exact ⟨h4.2, h4.1⟩
  refine (contMDiffAt_iff.2 ⟨hc.continuousAt (hO.mem_nhds hmO), ?_⟩).contMDiffWithinAt
  exact (h2 (ψ m) ⟨mem_extChartAt_target m, hmU⟩).mono_of_mem_nhdsWithin (inter_mem
    (extChartAt_target_mem_nhdsWithin m) (mem_nhdsWithin_of_mem_nhds (hU.mem_nhds hmU)))

end Manifold
