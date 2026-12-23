/-
The complement of the cores of a framed link in a connected three-manifold is connected.
-/
import Canon.Lemmas.Skein.BandAnnulus
import Canon.Lemmas.Skein.TwoCores.Isotopy
import Mathlib.Analysis.Normed.Module.Connected

/-!
# The complement of the cores of a framed link is connected

A circle does not separate a three-manifold.  Let `c` be a tubed circle
(`Skein.IsTubedCircle`) of a Hausdorff three-manifold `M` and `U` a preconnected open set which
contains it.  A tube around `c` inside `U` has a connected complement of `c`, the image of the
complement of a line in `ℝ³`, and every point of `c` is inside the tube; so a separation of
`U \ c` would give a separation of `U`.

## Main results

* `IsPreconnected.diff_of_isPreconnected_diff`: the general step: if a closed set `c` has an open
  neighbourhood `T` in the preconnected set `U` with `T \ c` preconnected, then `U \ c` is
  preconnected.
* `Skein.IsTubedCircle.isPreconnected_diff`: a tubed circle does not separate a preconnected
  open set which contains it.
* `Skein.IsBandFamily.isPreconnected_compl_cores`, `Skein.IsBandFamily.isConnected_compl_cores`:
  the complement of the cores `s ↦ b i (s, 0)` of a family of bands in an oriented
  three-manifold `M` is preconnected when `M` is, and connected when `M` is connected.
-/

open Set
open scoped Manifold ContDiff

/-- Let `U` be a preconnected set, `c` a closed set and `T` an open set with `c ⊆ T ⊆ U`.  If
`T \ c` is preconnected, then so is `U \ c`: the points of `c` cannot be used to separate `U`,
since near them `U \ c` is the connected set `T \ c`. -/
theorem IsPreconnected.diff_of_isPreconnected_diff {X : Type*} [TopologicalSpace X]
    {U T c : Set X} (hU : IsPreconnected U) (hc : IsClosed c) (hT : IsOpen T) (hcT : c ⊆ T)
    (hTU : T ⊆ U) (hTc : IsPreconnected (T \ c)) : IsPreconnected (U \ c) := by
  -- it is enough to treat a separation in which `T \ c` lies on the first side
  have main : ∀ A B : Set X, IsOpen A → IsOpen B → U \ c ⊆ A ∪ B → T \ c ⊆ A →
      (U \ c ∩ A).Nonempty → (U \ c ∩ B).Nonempty → (U \ c ∩ (A ∩ B)).Nonempty := by
    rintro A B hA hB hAB hTA ⟨x, hx, hxA⟩ ⟨y, hy, hyB⟩
    obtain ⟨z, hzU, hzA, hzB, hzc⟩ := hU (A ∪ T) (B ∩ cᶜ) (hA.union hT) (hB.inter hc.isOpen_compl)
      (fun w hw => by
        by_cases hwc : w ∈ c
        · exact Or.inl (Or.inr (hcT hwc))
        · rcases hAB ⟨hw, hwc⟩ with h | h
          · exact Or.inl (Or.inl h)
          · exact Or.inr ⟨h, hwc⟩)
      ⟨x, hx.1, Or.inl hxA⟩ ⟨y, hy.1, hyB, hy.2⟩
    refine ⟨z, ⟨hzU, hzc⟩, ?_, hzB⟩
    rcases hzA with h | h
    · exact h
    · exact hTA ⟨h, hzc⟩
  intro A B hA hB hAB hneA hneB
  have hTAB : T \ c ⊆ A ∪ B := fun w hw => hAB ⟨hTU hw.1, hw.2⟩
  by_cases h1 : (T \ c ∩ B).Nonempty
  · by_cases h2 : (T \ c ∩ A).Nonempty
    · obtain ⟨z, hz, hzAB⟩ := hTc A B hA hB hTAB h2 h1
      exact ⟨z, ⟨hTU hz.1, hz.2⟩, hzAB⟩
    · have hTB : T \ c ⊆ B := fun w hw => (hTAB hw).resolve_left fun hwA => h2 ⟨w, hw, hwA⟩
      obtain ⟨z, hz, hzB, hzA⟩ := main B A hB hA (by rwa [union_comm]) hTB hneB hneA
      exact ⟨z, hz, hzA, hzB⟩
  · have hTA : T \ c ⊆ A := fun w hw => (hTAB hw).resolve_right fun hwB => h1 ⟨w, hw, hwB⟩
    exact main A B hA hB hAB hTA hneA hneB

namespace Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- The complement of the first axis of `ℝ³` is preconnected: it is the image of the product of
the line and the punctured plane. -/
theorem isPreconnected_compl_axis :
    IsPreconnected {p : EuclideanSpace ℝ (Fin 3) | ¬(p 1 = 0 ∧ p 2 = 0)} := by
  have h1 : IsPreconnected ((univ : Set ℝ) ×ˢ ({0}ᶜ : Set ℂ)) :=
    isPreconnected_univ.prod
      (isConnected_compl_singleton_of_one_lt_rank
        (by rw [Complex.rank_real_complex]; norm_num) (0 : ℂ)).isPreconnected
  have hcont : Continuous fun q : ℝ × ℂ => (!₂[q.1, q.2.re, q.2.im] : EuclideanSpace ℝ (Fin 3)) :=
    (EuclideanSpace.equiv (Fin 3) ℝ).symm.continuous.comp <| continuous_pi fun j => by
      fin_cases j
      · exact continuous_fst
      · exact Complex.continuous_re.comp continuous_snd
      · exact Complex.continuous_im.comp continuous_snd
  have himage : (fun q : ℝ × ℂ => (!₂[q.1, q.2.re, q.2.im] : EuclideanSpace ℝ (Fin 3))) ''
      ((univ : Set ℝ) ×ˢ ({0}ᶜ : Set ℂ)) =
        {p : EuclideanSpace ℝ (Fin 3) | ¬(p 1 = 0 ∧ p 2 = 0)} := by
    ext p
    constructor
    · rintro ⟨q, ⟨-, hq⟩, rfl⟩
      intro h
      exact hq (Complex.ext (by simpa using h.1) (by simpa using h.2))
    · intro hp
      refine ⟨(p 0, ⟨p 1, p 2⟩), ⟨mem_univ _, fun h => hp ?_⟩, ?_⟩
      · exact ⟨congrArg Complex.re h, congrArg Complex.im h⟩
      · ext j
        fin_cases j <;> simp
  rw [← himage]
  exact h1.image _ hcont.continuousOn

/-- **A tubed circle does not separate.**  Let `c` be a tubed circle of a Hausdorff
three-manifold and `U` a preconnected open set which contains `c`.  Then `U \ c` is
preconnected. -/
theorem IsTubedCircle.isPreconnected_diff [T2Space M] [IsManifold I ∞ M]
    (hE : Module.finrank ℝ E = 3) {c : Set M} (hc : IsTubedCircle I c) {U : Set M}
    (hU : IsOpen U) (hcU : c ⊆ U) (hUc : IsPreconnected U) : IsPreconnected (U \ c) := by
  obtain ⟨π, hπ, hπc, hπU⟩ := hc U hU hcU
  have hloc : IsLocalDiffeomorph (𝓡 3) I ∞ π := fun z => hπ.isLocalDiffeomorphAt hE z
  have hdiff : range π \ c = π '' {p : EuclideanSpace ℝ (Fin 3) | ¬(p 1 = 0 ∧ p 2 = 0)} := by
    ext x
    constructor
    · rintro ⟨⟨p, rfl⟩, hx⟩
      exact ⟨p, fun hp => hx (hπc ▸ mem_image_of_mem π hp), rfl⟩
    · rintro ⟨p, hp, rfl⟩
      refine ⟨mem_range_self p, fun hx => hp ?_⟩
      rw [← hπc] at hx
      obtain ⟨a, ha, hap⟩ := hx
      have h1 := apply_add_of_mem_zmultiples_single ((hπ.2.2.2 a p).1 hap) p (j := 1)
        (by decide)
      have h2 := apply_add_of_mem_zmultiples_single ((hπ.2.2.2 a p).1 hap) p (j := 2)
        (by decide)
      rw [add_sub_cancel] at h1 h2
      exact ⟨h1 ▸ ha.1, h2 ▸ ha.2⟩
  refine hUc.diff_of_isPreconnected_diff hc.isCompact.isClosed hloc.isOpen_range
    (hπc ▸ image_subset_range π _) hπU ?_
  rw [hdiff]
  exact isPreconnected_compl_axis.image _ hπ.1.continuous.continuousOn

variable [T2Space M] [IsManifold I ∞ M]

/-- The complement of some of the cores of a family of bands in an oriented three-manifold is
open, and preconnected when the manifold is. -/
theorem IsBandFamily.isOpen_and_isPreconnected_compl_cores [PreconnectedSpace M]
    (o : Manifold.Orientation I M) (hE : Module.finrank ℝ E = 3) {n : ℕ}
    {b : Fin n → ℝ × ℝ → M} (hb : IsBandFamily I b) (S : Finset (Fin n)) :
    IsOpen (⋃ i ∈ S, range fun s : ℝ => b i (s, 0))ᶜ ∧
      IsPreconnected (⋃ i ∈ S, range fun s : ℝ => b i (s, 0))ᶜ := by
  classical
  have h0 : |(0 : ℝ)| ≤ 1 := by simp
  have htub : ∀ i, IsTubedCircle I (range fun s : ℝ => b i (s, 0)) := fun i =>
    isTubedCircle_of_isBandFamily o hE
      (hb.reindex (σ := fun _ : Fin 1 => i) fun j j' _ => Subsingleton.elim j j')
  induction S using Finset.induction_on with
  | empty => simpa using isPreconnected_univ
  | insert j S hj ih =>
    have hset : (⋃ i ∈ insert j S, range fun s : ℝ => b i (s, 0))ᶜ =
        (⋃ i ∈ S, range fun s : ℝ => b i (s, 0))ᶜ \ range fun s : ℝ => b j (s, 0) := by
      rw [Finset.set_biUnion_insert, compl_union, inter_comm, sdiff_eq]
    have hsub : (range fun s : ℝ => b j (s, 0)) ⊆
        (⋃ i ∈ S, range fun s : ℝ => b i (s, 0))ᶜ := by
      rintro _ ⟨s, rfl⟩ hx
      simp only [mem_iUnion, mem_range, exists_prop] at hx
      obtain ⟨i, hi, s', hs'⟩ := hx
      exact hj ((hb.2.2.2.1 i j s' 0 s 0 h0 h0 hs').1 ▸ hi)
    rw [hset]
    exact ⟨ih.1.sdiff (htub j).isCompact.isClosed, (htub j).isPreconnected_diff hE ih.1 hsub ih.2⟩

/-- **The complement of the cores of a framed link is preconnected.**  For a family of bands
`b` in a preconnected oriented three-manifold, the complement of the union of the core circles
`s ↦ b i (s, 0)` is preconnected. -/
theorem IsBandFamily.isPreconnected_compl_cores [PreconnectedSpace M]
    (o : Manifold.Orientation I M) (hE : Module.finrank ℝ E = 3) {n : ℕ}
    {b : Fin n → ℝ × ℝ → M} (hb : IsBandFamily I b) :
    IsPreconnected (⋃ i, range fun s : ℝ => b i (s, 0))ᶜ := by
  simpa using (hb.isOpen_and_isPreconnected_compl_cores o hE Finset.univ).2

/-- **The complement of the cores of a framed link is connected.**  For a family of bands `b`
in a connected oriented three-manifold, the complement of the union of the core circles
`s ↦ b i (s, 0)` is connected. -/
theorem IsBandFamily.isConnected_compl_cores [ConnectedSpace M]
    (o : Manifold.Orientation I M) (hE : Module.finrank ℝ E = 3) {n : ℕ}
    {b : Fin n → ℝ × ℝ → M} (hb : IsBandFamily I b) :
    IsConnected (⋃ i, range fun s : ℝ => b i (s, 0))ᶜ := by
  refine ⟨?_, hb.isPreconnected_compl_cores o hE⟩
  have h0 : |(0 : ℝ)| ≤ 1 := by simp
  have h1 : |(1 : ℝ)| ≤ 1 := by simp
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · obtain ⟨x⟩ := (inferInstance : Nonempty M)
    exact ⟨x, by simp⟩
  · refine ⟨b ⟨0, hn⟩ (0, 1), ?_⟩
    simp only [mem_compl_iff, mem_iUnion, mem_range, not_exists]
    intro i s hs
    exact one_ne_zero ((hb.2.2.2.1 i ⟨0, hn⟩ s 0 0 1 h0 h1 hs).2.1).symm

end Skein
