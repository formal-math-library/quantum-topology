/-
Homotopies that change a map near finitely many points.
-/
import Canon.Lemmas.Manifold.SmoothRetraction
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# Changing a map near finitely many points

A map to a closed manifold that is defined off finitely many points can be changed near these points
by a homotopy, if the new map is close to the old one there.

## Main results

* `Manifold.exists_segments`: short paths between near points of a closed manifold.
* `Manifold.exists_homotopy_near_points`: the homotopy.
* `Manifold.exists_function_near_points`: functions with given germs.
-/

open Filter Set Topology
open scoped ContDiff Manifold

noncomputable section

namespace Manifold

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M] [CompactSpace M] [T2Space M]

variable (n M) in
/-- **Short paths** `Γ (s, x, y)` from `x` to `y`, for near points of a closed manifold. -/
theorem exists_segments : ∃ (A : Set (ℝ × M × M)) (Γ : ℝ × M × M → M), IsOpen A ∧
    ContMDiffOn (𝓘(ℝ, ℝ).prod ((𝓡 n).prod (𝓡 n))) (𝓡 n) ∞ Γ A ∧
    (∀ s x, (s, x, x) ∈ A ∧ Γ (s, x, x) = x) ∧ ∀ x y, Γ (0, x, y) = x ∧ Γ (1, x, y) = y := by
  rcases isEmpty_or_nonempty M with hM | hM
  · exact ⟨∅, fun q => q.2.1, isOpen_empty, fun _ h => h.elim, fun _ x => isEmptyElim x,
      fun x => isEmptyElim x⟩
  obtain ⟨k, ι, U, ρ, hι, hU, hρ, hιU, hρι⟩ := exists_smooth_retraction (n := n) (M := M)
  have hs : ContMDiff (𝓘(ℝ, ℝ).prod ((𝓡 n).prod (𝓡 n))) (𝓡 k) ∞
      fun q : ℝ × M × M => ι q.2.1 + q.1 • (ι q.2.2 - ι q.2.1) :=
    (hι.comp (contMDiff_fst.comp contMDiff_snd)).add (contMDiff_fst.smul
      ((hι.comp (contMDiff_snd.comp contMDiff_snd)).sub (hι.comp (contMDiff_fst.comp
        contMDiff_snd))))
  exact ⟨_, fun q => ρ (ι q.2.1 + q.1 • (ι q.2.2 - ι q.2.1)), hU.preimage hs.continuous,
    hρ.comp hs.contMDiffOn fun _ h => h, fun s x => by simp [hιU, hρι], fun x y => by simp [hρι]⟩

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {D : Type*} [TopologicalSpace D]
  [ChartedSpace H D] [IsManifold I ∞ D] [T4Space D] [SigmaCompactSpace D] {P : Set D}

variable (I) in
/-- A map that is one of the maps `g p` near each of finitely many points, and a function that is
one near these points and vanishes near all points where the map is not of this kind. -/
theorem exists_cutoff_near_points {X : Type*} [Nonempty X] (hP : P.Finite) (g : D → D → X)
    {Q : D → D → Prop} (hQ : ∀ p ∈ P, ∀ᶠ z in 𝓝[≠] p, Q p z) :
    ∃ (N : D → X) (β : C^∞⟮I, D; 𝓘(ℝ, ℝ), ℝ⟯), (∀ z, β z ∈ Icc 0 1) ∧
      (∀ p ∈ P, ∀ᶠ z in 𝓝[≠] p, N z = g p z ∧ β z = 1) ∧
      ∀ z ∉ P, (∀ᶠ y in 𝓝 z, β y = 0) ∨ ∃ p ∈ P, Q p z ∧ N =ᶠ[𝓝 z] g p := by
  have hdisc : ∀ p ∈ P, ∃ B : Set D, IsOpen B ∧ p ∈ B ∧ ∀ z ∈ B, z ≠ p → Q p z := fun p hp => by
    obtain ⟨B, hB, hBo, hpB⟩ := eventually_nhds_iff.1 (eventually_nhdsWithin_iff.1 (hQ p hp))
    exact ⟨B, hBo, hpB, hB⟩
  choose! B hBo hpB hB using hdisc
  obtain ⟨C, hC, hCd⟩ := hP.t2_separation
  have hN : ∀ z, ∃ x : X, ∀ p ∈ P, z ∈ B p ∩ C p → x = g p z := fun z => by
    by_cases hz : ∃ p ∈ P, z ∈ B p ∩ C p
    · obtain ⟨p, hp, hz⟩ := hz
      exact ⟨g p z, fun p' hp' hz' => by rw [hCd.elim_set hp hp' z hz.2 hz'.2]⟩
    · exact ⟨Classical.arbitrary X, fun p hp hz' => absurd ⟨p, hp, hz'⟩ hz⟩
  choose N hN using hN
  obtain ⟨β, hβ0, hβ1, hβ⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed I (n := ⊤)
    (isOpen_biUnion fun p hp => (hBo p hp).inter (hC p).2).isClosed_compl hP.isClosed
    (disjoint_left.2 fun z hz hp => hz (mem_biUnion hp ⟨hpB z hp, (hC z).1⟩))
  have hNg {p z : D} (hp : p ∈ P) (hz : z ∈ B p ∩ C p) : N =ᶠ[𝓝 z] g p :=
    (((hBo p hp).inter (hC p).2).eventually_mem hz).mono fun z hz => hN z p hp hz
  refine ⟨N, β, hβ, fun p hp => eventually_nhdsWithin_of_eventually_nhds
    ((hNg hp ⟨hpB p hp, (hC p).1⟩).and (hβ1.filter_mono (nhds_le_nhdsSet hp))), fun z hzP => ?_⟩
  by_cases hz : z ∈ ⋃ p ∈ P, B p ∩ C p
  · obtain ⟨p, hp, hz⟩ := mem_iUnion₂.1 hz
    exact .inr ⟨p, hp, hB p hp z hz.1 fun e => hzP (e ▸ hp), hNg hp hz⟩
  · exact .inl (hβ0.filter_mono (nhds_le_nhdsSet hz))

/-- **A map is changed near finitely many points** to the maps `g p`, by a homotopy that stays close
to it there. -/
theorem exists_homotopy_near_points (hP : P.Finite) {f : D → M} {g : D → D → M}
    (hf : ContMDiffOn I (𝓡 n) ∞ f Pᶜ)
    (hg : ∀ p ∈ P, ∀ᶠ z in 𝓝[≠] p, ContMDiffAt I (𝓡 n) ∞ (g p) z)
    (hfg : ∀ p ∈ P, ∀ W ∈ 𝓝ˢ (diagonal M), ∀ᶠ z in 𝓝[≠] p, (f z, g p z) ∈ W) :
    ∃ F : ℝ × D → M, ContMDiffOn (𝓘(ℝ, ℝ).prod I) (𝓡 n) ∞ F (univ ×ˢ Pᶜ) ∧
      (∀ z, F (0, z) = f z) ∧ ∀ p ∈ P, (∀ᶠ z in 𝓝[≠] p, F (1, z) = g p z) ∧
        ∀ W ∈ 𝓝ˢ (diagonal M), ∀ᶠ z in 𝓝[≠] p, ∀ t ∈ Icc (0 : ℝ) 1, (f z, F (t, z)) ∈ W := by
  rcases isEmpty_or_nonempty M with hM | hM
  · have : IsEmpty D := ⟨fun z => isEmptyElim (f z)⟩
    exact ⟨fun q => isEmptyElim q.2, fun q => isEmptyElim q.2, fun z => isEmptyElim z,
      fun p => isEmptyElim p⟩
  obtain ⟨A, Γ, hA, hΓ, hd, hΓ01⟩ := exists_segments n M
  -- pairs of points all of whose short paths stay in a given open set
  have htube {B : Set (ℝ × M × M)} (hB : IsOpen B) (h : ∀ s x, (s, x, x) ∈ B) :
      {q : M × M | ∀ s ∈ Icc (0 : ℝ) 1, (s, q) ∈ B} ∈ 𝓝ˢ (diagonal M) :=
    mem_nhdsSet_iff_forall.2 fun q (hq : q.1 = q.2) =>
      isCompact_Icc.eventually_forall_of_forall_eventually (P := fun q s => (s, q) ∈ B)
        fun s _ => continuous_swap.continuousAt.preimage_mem_nhds
          (hB.mem_nhds (show (s, q.1, q.2) ∈ B from hq ▸ h s q.1))
  obtain ⟨N, β, hβ, hN, hz⟩ := exists_cutoff_near_points I hP g fun p hp =>
    (hg p hp).and (hfg p hp _ (htube hA fun s x => (hd s x).1))
  have hs (t : ℝ) (z : D) : Real.smoothTransition t * β z ∈ Icc (0 : ℝ) 1 :=
    ⟨mul_nonneg (Real.smoothTransition.nonneg t) (hβ z).1,
      mul_le_one₀ (Real.smoothTransition.le_one t) (hβ z).1 (hβ z).2⟩
  refine ⟨fun q => Γ (Real.smoothTransition q.1 * β q.2, f q.2, N q.2), fun q hq =>
    ContMDiffAt.contMDiffWithinAt ?_, fun z => by simp [Real.smoothTransition.zero, hΓ01],
    fun p hp => ⟨(hN p hp).mono fun z hz => ?_, fun W hW => ?_⟩⟩
  · have hf' : ContMDiffAt (𝓘(ℝ, ℝ).prod I) (𝓡 n) ∞ (fun q => f q.2) q :=
      (hf.contMDiffAt (hP.isClosed.isOpen_compl.mem_nhds hq.2)).comp q contMDiffAt_snd
    rcases hz q.2 hq.2 with h | ⟨p, hp, ⟨h1, h2⟩, h3⟩
    · refine hf'.congr_of_eventuallyEq ((continuousAt_snd.eventually h).mono fun r hr => ?_)
      beta_reduce
      rw [hr, mul_zero]
      exact (hΓ01 _ _).1
    · refine ContMDiffAt.comp q (hΓ.contMDiffAt (hA.mem_nhds ?_))
        (((Real.smoothTransition.contDiff.contMDiff.contMDiffAt.comp q contMDiffAt_fst).mul
          (β.contMDiff.contMDiffAt.comp q contMDiffAt_snd)).prodMk (hf'.prodMk
            ((h1.congr_of_eventuallyEq h3).comp q contMDiffAt_snd)))
      rw [h3.self_of_nhds]
      exact h2 _ (hs q.1 q.2)
  · simp only [hz, Real.smoothTransition.one, mul_one]
    exact (hΓ01 _ _).2
  · have h1 : IsOpen (A ∩ (fun q : ℝ × M × M => (q.2.1, Γ q)) ⁻¹' interior W) :=
      ((continuousOn_fst.comp continuousOn_snd fun _ _ => mem_univ _).prodMk
        hΓ.continuousOn).isOpen_inter_preimage hA isOpen_interior
    have h2 := hfg p hp _ (htube h1 fun s x => ⟨(hd s x).1, by
      rw [mem_preimage, (hd s x).2]
      exact subset_interior_iff_mem_nhdsSet.2 hW rfl⟩)
    filter_upwards [hN p hp, h2] with z hz h2 t _
    have h3 := (h2 _ (hs t z)).2
    rw [← hz.1] at h3
    exact interior_subset h3

/-- **Functions with given germs** at finitely many punctures, of absolute value less than one. -/
theorem exists_function_near_points (hP : P.Finite) {k : D → D → ℝ}
    (hk : ∀ p ∈ P, ∀ᶠ z in 𝓝[≠] p, ContMDiffAt I 𝓘(ℝ, ℝ) ∞ (k p) z ∧ |k p z| < 1) :
    ∃ h : D → ℝ, ContMDiffOn I 𝓘(ℝ, ℝ) ∞ h Pᶜ ∧ (∀ z ∉ P, |h z| < 1) ∧
      ∀ p ∈ P, ∀ᶠ z in 𝓝[≠] p, h z = k p z := by
  obtain ⟨N, β, hβ, hN, hz⟩ := exists_cutoff_near_points I hP k hk
  refine ⟨fun z => β z * N z, fun z hzP => ContMDiffAt.contMDiffWithinAt ?_, fun z hzP => ?_,
    fun p hp => (hN p hp).mono fun z hz => by simp [hz]⟩
  · rcases hz z hzP with h | ⟨p, hp, h1, h3⟩
    · exact (contMDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
        (h.mono fun y hy => by simp [hy])
    · exact β.contMDiff.contMDiffAt.mul (h1.1.congr_of_eventuallyEq h3)
  · rcases hz z hzP with h | ⟨p, hp, h1, h3⟩
    · simp [h.self_of_nhds]
    · rw [abs_mul, abs_of_nonneg (hβ z).1, h3.self_of_nhds]
      exact (mul_le_of_le_one_left (abs_nonneg _) (hβ z).2).trans_lt h1.2

end Manifold
