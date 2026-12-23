/-
Changing the germ of a continuous map at a closed set by a small homotopy.
-/
import Canon.Lemmas.Manifold.OpenRetraction
import Mathlib.Topology.UrysohnsLemma

/-!
# Changing the germ of a map

A continuous map to a manifold without boundary has a small homotopy, relative to a closed set,
after which it is near the set any given map with the same values on the set.

## Main results

* `Manifold.exists_homotopy_eventuallyEq`: the homotopy.
-/

open Set Topology
open scoped ContDiff Manifold unitInterval

namespace Manifold

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {X : Type} [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X] [T2Space X]
  [SigmaCompactSpace X]

include E in
/-- **Changing the germ of a map**: a small homotopy relative to a closed set `C` makes a continuous
map equal near `C` to any map `f` that is continuous near `C` and has the same values on `C`. -/
theorem exists_homotopy_eventuallyEq {A : Type*} [TopologicalSpace A] [NormalSpace A] (F : C(A, X))
    {C : Set A} (hC : IsClosed C) {f : A → X} (hf : ∀ᶠ a in 𝓝ˢ C, ContinuousAt f a)
    (hfF : EqOn f F C) {O : Set (A × X)} (hO : IsOpen O) (hFO : ∀ a, (a, F a) ∈ O) :
    ∃ G : C(I × A, X), (∀ a, G (0, a) = F a) ∧ (∀ᶠ a in 𝓝ˢ C, G (1, a) = f a) ∧
      (∀ p, (p.2, G p) ∈ O) ∧ ∀ t, ∀ a ∈ C, G (t, a) = F a := by
  rcases isEmpty_or_nonempty A with hA | ⟨⟨a₀⟩⟩
  · exact ⟨F.comp .snd, isEmptyElim, .of_forall isEmptyElim, fun p => isEmptyElim p.2,
      fun _ => isEmptyElim⟩
  have : Nonempty X := ⟨F a₀⟩
  obtain ⟨N, e, O', ρ, -, he, -, hO', hρ, heO, hρe⟩ := exists_retraction_of_sigmaCompact (E := E) X
  have heF : Continuous fun a => e (F a) := he.continuous.comp F.continuous
  -- the pairs of a point of `A` and a point that is retracted to a point near its image
  obtain ⟨S, hS, hSF, hS', hSO⟩ : ∃ S : Set (A × EuclideanSpace ℝ (Fin N)), IsOpen S ∧
      (∀ a, (a, e (F a)) ∈ S) ∧ (∀ p ∈ S, p.2 ∈ O') ∧ ∀ p ∈ S, (p.1, ρ p.2) ∈ O := by
    refine ⟨(univ ×ˢ O') ∩ (fun p => (p.1, ρ p.2)) ⁻¹' O, ?_, fun a => ⟨⟨mem_univ _, heO _⟩, ?_⟩,
      fun p hp => hp.1.2, fun p hp => hp.2⟩
    · exact (continuousOn_fst.prodMk (hρ.continuousOn.comp continuousOn_snd fun p hp =>
        hp.2)).isOpen_inter_preimage (isOpen_univ.prod hO') hO
    · rw [mem_preimage, hρe]
      exact hFO a
  -- near `C` the segments from `F` to `f` stay there
  let D (a : A) : EuclideanSpace ℝ (Fin N) := e (f a) - e (F a)
  have hD : ∀ᶠ a in 𝓝ˢ C, ContinuousAt D a :=
    hf.mono fun a ha => (he.continuous.continuousAt.comp ha).sub heF.continuousAt
  have h1 : ∀ᶠ a in 𝓝ˢ C, ContinuousAt D a ∧ ∀ t ∈ Icc (0 : ℝ) 1, (a, e (F a) + t • D a) ∈ S := by
    refine hD.and (eventually_nhdsSet_iff_forall.2 fun a ha => ?_)
    refine isCompact_Icc.eventually_forall_of_forall_eventually
      (P := fun a t => (a, e (F a) + t • D a) ∈ S) fun t _ => ?_
    have h2 : ContinuousAt (fun p : A × ℝ => D p.1) (a, t) :=
      ContinuousAt.comp (g := D) (f := Prod.fst) (hD.self_of_nhdsSet a ha) continuousAt_fst
    have h3 : ContinuousAt (fun p : A × ℝ => (p.1, e (F p.1) + p.2 • D p.1)) (a, t) :=
      continuousAt_fst.prodMk
        ((heF.comp continuous_fst).continuousAt.add (continuousAt_snd.smul h2))
    exact h3.eventually_mem (hS.mem_nhds (by simpa [D, hfF ha] using hSF a))
  obtain ⟨v, hv, hCv, hv'⟩ := normal_exists_closure_subset hC isOpen_interior
    (subset_interior_iff_mem_nhdsSet.2 h1)
  obtain ⟨u, hu, hCu, huv⟩ := normal_exists_closure_subset hC hv hCv
  obtain ⟨χ, hχ0, hχ1, hχ⟩ := exists_continuous_zero_one_of_isClosed hv.isClosed_compl
    (isClosed_closure (s := u)) (disjoint_compl_left_iff_subset.2 huv)
  have hK : Continuous fun a => χ a • D a := by
    refine continuous_iff_continuousAt.2 fun a => ?_
    by_cases ha : a ∈ closure v
    · exact χ.continuous.continuousAt.smul (interior_subset (hv' ha)).1
    · refine (continuousAt_const (y := 0)).congr ?_
      filter_upwards [isClosed_closure.isOpen_compl.mem_nhds ha] with b hb
      simp [hχ0 fun h => hb (subset_closure h)]
  have hGS (p : I × A) : (p.2, e (F p.2) + (p.1 : ℝ) • χ p.2 • D p.2) ∈ S := by
    by_cases hp : p.2 ∈ v
    · rw [smul_smul]
      exact (interior_subset (hv' (subset_closure hp))).2 _ (p.1 * ⟨χ p.2, hχ p.2⟩ : I).2
    · simpa [hχ0 hp] using hSF p.2
  refine ⟨⟨fun p => ρ (e (F p.2) + (p.1 : ℝ) • χ p.2 • D p.2), hρ.continuousOn.comp_continuous
    ((heF.comp continuous_snd).add ((continuous_subtype_val.comp continuous_fst).smul
      (hK.comp continuous_snd))) fun p => hS' _ (hGS p)⟩, fun a => by simp [hρe],
    Filter.mem_of_superset (hu.mem_nhdsSet.2 hCu) fun a ha => ?_, fun p => hSO _ (hGS p),
    fun t a ha => by simp [D, hfF ha, hρe]⟩
  simp [hχ1 (subset_closure ha), D, hρe]

end Manifold
