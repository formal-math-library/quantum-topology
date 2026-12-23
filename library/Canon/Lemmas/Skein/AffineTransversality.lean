import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Topology.MetricSpace.HausdorffDimension

/-!
# Affine equations with parameters

Let `L p a = b p` be a system of affine equations for the unknown `a` of a vector space `A`,
whose coefficients depend smoothly on a parameter `p` with fewer dimensions than there are
equations. If the equations are independent for every `p`, then the set of all `a` which solve
the system for some `p` has smaller dimension than `A`; in particular `a` can be moved out of
this set by an arbitrarily small change.
-/

open Set Module Topology
open scoped ContDiff

namespace Skein.AffineTransversality

variable {E A F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

/-- The solutions, for some parameter, of a system of affine equations with fewer parameters
than equations form a set of smaller dimension. -/
theorem dimH_solutions_le {P : Set E} (hP : IsOpen P) {L : E → A →L[ℝ] F} {b : E → F}
    (hL : ContDiffOn ℝ 1 L P) (hb : ContDiffOn ℝ 1 b P)
    (hsurj : ∀ p ∈ P, Function.Surjective (L p)) (hdim : finrank ℝ E < finrank ℝ F) :
    dimH {a : A | ∃ p ∈ P, L p a = b p} ≤ (finrank ℝ A - 1 : ℕ) := by
  have hloc : ∀ p₀ ∈ P, ∃ U ∈ 𝓝[P] p₀, dimH {a : A | ∃ p ∈ U, L p a = b p} ≤
      (finrank ℝ A - 1 : ℕ) := by
    intro p₀ hp₀
    obtain ⟨R, hR⟩ := (L p₀).exists_rightInverse_of_surjective
      (LinearMap.range_eq_top.2 (hsurj p₀ hp₀))
    have hR' : ∀ f, L p₀ (R f) = f := fun f => congrArg (fun g : F →L[ℝ] F => g f) hR
    let K : Submodule ℝ A := LinearMap.ker (L p₀).toLinearMap
    have hK : finrank ℝ F + finrank ℝ K = finrank ℝ A := by
      rw [← LinearMap.finrank_range_add_finrank_ker (L p₀).toLinearMap,
        LinearMap.range_eq_top.2 (hsurj p₀ hp₀), finrank_top]
    let G : E × K → A := fun q =>
      q.2 + R (Ring.inverse ((L q.1).comp R) (b q.1 - L q.1 q.2))
    let U : Set E := {p | p ∈ P ∧ IsUnit ((L p).comp R)}
    have hcont : ContinuousOn (fun p => (L p).comp R) P :=
      hL.continuousOn.clm_comp continuousOn_const
    refine ⟨U, ?_, ?_⟩
    · have h1 : {T : F →L[ℝ] F | IsUnit T} ∈ 𝓝 ((L p₀).comp R) := by
        rw [hR]
        exact Units.isOpen.mem_nhds isUnit_one
      exact Filter.inter_mem self_mem_nhdsWithin (hcont p₀ hp₀ h1)
    have hG : ∀ q ∈ U ×ˢ (univ : Set K), ContDiffAt ℝ 1 G q := by
      rintro ⟨p, k⟩ ⟨⟨hp, u, hu⟩, -⟩
      have hLp : ContDiffAt ℝ 1 (fun q : E × K => L q.1) (p, k) :=
        (hL.contDiffAt (hP.mem_nhds hp)).comp (p, k) contDiffAt_fst
      have hbp : ContDiffAt ℝ 1 (fun q : E × K => b q.1) (p, k) :=
        (hb.contDiffAt (hP.mem_nhds hp)).comp (p, k) contDiffAt_fst
      have hk : ContDiffAt ℝ 1 (fun q : E × K => (q.2 : A)) (p, k) :=
        (K.subtypeL.contDiff.comp contDiff_snd).contDiffAt
      have hinv : ContDiffAt ℝ 1 (fun q : E × K => Ring.inverse ((L q.1).comp R)) (p, k) := by
        refine ContDiffAt.comp (p, k) (g := Ring.inverse) ?_ (hLp.clm_comp contDiffAt_const)
        show ContDiffAt ℝ 1 Ring.inverse ((L p).comp R)
        rw [← hu]
        exact contDiffAt_ringInverse ℝ u
      exact hk.add (R.contDiff.contDiffAt.comp (p, k) (hinv.clm_apply (hbp.sub (hLp.clm_apply hk))))
    have hsub : {a : A | ∃ p ∈ U, L p a = b p} ⊆ G '' (U ×ˢ univ) := by
      rintro a ⟨p, ⟨hp, u, hu⟩, hpa⟩
      have hk : a - R (L p₀ a) ∈ K := by
        rw [LinearMap.mem_ker]
        show L p₀ (a - R (L p₀ a)) = 0
        rw [map_sub, hR', sub_self]
      refine ⟨(p, ⟨_, hk⟩), ⟨⟨hp, u, hu⟩, mem_univ _⟩, ?_⟩
      have h1 : b p - L p (a - R (L p₀ a)) = ((L p).comp R) (L p₀ a) := by
        rw [← hpa, map_sub, sub_sub_cancel]
        rfl
      show a - R (L p₀ a) + R (Ring.inverse ((L p).comp R) (b p - L p (a - R (L p₀ a)))) = a
      rw [h1, ← hu, Ring.inverse_unit]
      have h2 : ((u⁻¹ : (F →L[ℝ] F)ˣ) : F →L[ℝ] F) ((u : F →L[ℝ] F) (L p₀ a)) = L p₀ a :=
        congrArg (fun g : F →L[ℝ] F => g (L p₀ a)) u.inv_mul
      rw [h2, sub_add_cancel]
    calc dimH {a : A | ∃ p ∈ U, L p a = b p} ≤ dimH (G '' (U ×ˢ univ)) := dimH_mono hsub
      _ ≤ dimH (U ×ˢ (univ : Set K)) := dimH_image_le_of_locally_lipschitzOn fun q hq => by
          obtain ⟨C, t, ht, hC⟩ := (hG q hq).exists_lipschitzOnWith
          exact ⟨C, t, mem_nhdsWithin_of_mem_nhds ht, hC⟩
      _ ≤ dimH (univ : Set (E × K)) := dimH_mono (subset_univ _)
      _ = (finrank ℝ E + finrank ℝ K : ℕ) := by
          rw [Real.dimH_univ_eq_finrank, finrank_prod]
      _ ≤ (finrank ℝ A - 1 : ℕ) := by exact_mod_cast (show _ ≤ _ by omega)
  choose! U hU hdimU using hloc
  obtain ⟨t, htP, ht, hcov⟩ := TopologicalSpace.countable_cover_nhdsWithin hU
  refine (dimH_mono (t := ⋃ p ∈ t, {a : A | ∃ q ∈ U p, L q a = b q}) ?_).trans ?_
  · rintro a ⟨p, hp, hpa⟩
    obtain ⟨q, hq, hpq⟩ := mem_iUnion₂.1 (hcov hp)
    exact mem_iUnion₂.2 ⟨q, hq, p, hpq, hpa⟩
  · rw [dimH_bUnion ht]
    exact iSup₂_le fun p hp => hdimU p (htP hp)

/-- A vector can be moved out of countably many sets of smaller dimension by an arbitrarily small
change. -/
theorem exists_notMem {ι : Type*} [Countable ι] {Z : ι → Set A}
    (hZ : ∀ i, dimH (Z i) ≤ (finrank ℝ A - 1 : ℕ)) (hA : 0 < finrank ℝ A) {V : Set A} {a : A}
    (hV : V ∈ 𝓝 a) : ∃ a' ∈ V, ∀ i, a' ∉ Z i := by
  have h : dimH (⋃ i, Z i) < finrank ℝ A := by
    rw [dimH_iUnion]
    exact (iSup_le hZ).trans_lt (by exact_mod_cast (show finrank ℝ A - 1 < finrank ℝ A by omega))
  obtain ⟨a', ha', haV⟩ := (dense_compl_of_dimH_lt_finrank h).inter_nhds_nonempty hV
  exact ⟨a', haV, fun i hi => ha' (mem_iUnion.2 ⟨i, hi⟩)⟩

end Skein.AffineTransversality
