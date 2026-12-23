/-
The labels along a chain of holomorphic discs.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.LevelChain

/-!
# The labels of a chain

The numbers in the labels of a chain of discs grow from disc to disc, at least by the multiplicity
of the disc. If the times of all discs leave each bounded interval, the solutions are near one of
the labels at bounded times.

## Main results

* `FloerAnalysis.IsLevel.add_le`: the numbers grow by the multiplicity of the disc.
* `SeibergWitten.HeegaardPlug.IsLevelChain.monotone_label`: they grow along the chain.
* `SeibergWitten.HeegaardPlug.IsLevelChain.exists_isNearLabel_of_tendsto`: one label at bounded
  times.
-/

open Complex Filter FloerAnalysis HeegaardFloer Metric Set Topology
open Complex.HadamardThreeLines (verticalStrip)
open scoped ContDiff Manifold

noncomputable section

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {g : ℕ} {a b : Fin g → Circle → S}

/-- **The numbers of a level** differ at least by the multiplicity of its disc. If this is the
difference, there are no copies of the surface. -/
theorem FloerAnalysis.IsLevel.add_le {z : S} {N : ℂ → S → ℕ∞}
    {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S g)}
    {y x y' x' : SymmetricProductSpace S g} {l k : ℕ} (h : IsLevel z a b N u y x l k)
    (hza : ∀ j, z ∉ range (a j)) (hzb : ∀ j, z ∉ range (b j))
    (hu : IsWhitneyDisk (torus fun j => range (a j)) (torus fun j => range (b j)) y' x' u) {n : ℤ}
    (hn : HasClassMultiplicity SymmetricProductSpace.mk (fun j => range (a j))
      (fun j => range (b j)) z (Quot.mk _ ⟨u, hu⟩) n) :
    l + n ≤ k ∧ (l + n = k → ∀ ζ ∈ verticalStrip 0 1, ∀ p, N ζ p ≠ ⊤) := by
  obtain ⟨m, hm, h1, h2⟩ := h.exists_multiplicity
  have h3 := h.isWhitneyDisk
  obtain rfl : y = y' := (h3.1 ⟨-I, by simp⟩ rfl).symm.trans (hu.1 ⟨-I, by simp⟩ rfl)
  obtain rfl : x = x' := (h3.2.1 ⟨I, by simp⟩ rfl).symm.trans (hu.2.1 ⟨I, by simp⟩ rfl)
  obtain rfl := DiagramClasses.hasClassMultiplicity_unique hza hzb hn hm
  exact ⟨by exact_mod_cast h1, fun h => h2 (by exact_mod_cast h)⟩

namespace SeibergWitten.HeegaardPlug.IsLevelChain

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {ι : S → M}
  {c : OpenPartialHomeomorph S ℂ} {thin : Set (S × ℝ)} {T L : ℝ} {F : PlugField o ι a b c thin T L}
  {P : PathSequence o} {ε : ℝ} {m : ℕ} {s : ℕ → Fin m → ℝ}
  {q : Fin (m + 1) → SymmetricProductSpace S g × ℕ} {N : Fin m → ℂ → S → ℕ∞}
  {v : Fin m → C(closedBall (0 : ℂ) 1, SymmetricProductSpace S g)}
  (h : IsLevelChain P F ε s q N v)
include h

/-- The numbers of a chain grow. -/
theorem monotone_label : Monotone fun i => (q i).2 :=
  Fin.monotone_iff_le_succ.2 fun j => by
    obtain ⟨n, -, h1, -⟩ := (h.isLevel j).exists_multiplicity
    exact (Nat.le_add_right _ n).trans h1

/-- A chain joins crossings of the tori if it begins at one. -/
theorem mem_torus (h0 : (q 0).1 ∈ (torus fun j => range (a j)) ∩ torus fun j => range (b j))
    (i : Fin (m + 1)) : (q i).1 ∈ (torus fun j => range (a j)) ∩ torus fun j => range (b j) :=
  Fin.cases h0 (fun j => by
    have h2 := (h.isLevel j).isWhitneyDisk
    rw [← h2.2.1 ⟨I, by simp⟩ rfl]
    exact ⟨h2.2.2.1 _ (by simp) (by simp), h2.2.2.2 _ (by simp) (by simp)⟩) i

/-- **Between the discs**: if the times of all discs tend to infinities, the paths are near one
generator of the chain at bounded times. -/
theorem exists_isNearLabel_of_tendsto {σ : Fin m → EReal}
    (hs : ∀ j, Tendsto (fun n => (s n j : EReal)) atTop (𝓝 (σ j)))
    (hσ : ∀ j, σ j = ⊥ ∨ σ j = ⊤) : ∃ i, ∀ r : ℝ, ∀ᶠ n in atTop, ∀ t ∈ Ioo (-r) r,
      IsNearLabel P F ε (q i).1 (q i).2 n t := by
  obtain ⟨i, hi⟩ : ∃ i : Fin (m + 1), ∀ j : Fin m,
      if j.castSucc < i then σ j = ⊥ else σ j = ⊤ := by
    by_cases h1 : ∃ j, σ j = ⊤
    · obtain ⟨i, hi, h2⟩ := wellFounded_lt.has_min {j | σ j = ⊤} h1
      refine ⟨i.castSucc, fun j => ?_⟩
      split_ifs with hj
      · exact (hσ j).resolve_right fun h => h2 j h hj
      obtain rfl | hj : i = j ∨ i < j := (Fin.castSucc_le_castSucc_iff.1 (not_lt.1 hj)).eq_or_lt
      · exact hi
      have h3 : Tendsto (fun n => s n j) atTop atTop := ((h.tendsto_sub i j hj).atTop_add_atTop
        (EReal.tendsto_coe_nhds_top_iff.1 (hi ▸ hs i))).congr fun n => sub_add_cancel _ _
      exact tendsto_nhds_unique (hs j) (EReal.tendsto_coe_nhds_top_iff.2 h3)
    · exact ⟨Fin.last m, fun j => by
        rw [if_pos (Fin.castSucc_lt_last j)]
        exact (hσ j).resolve_right fun h' => h1 ⟨j, h'⟩⟩
  obtain ⟨R, hR⟩ := h.exists_isNearLabel
  refine ⟨i, fun r => ?_⟩
  have h3 : ∀ᶠ l in atTop, ∀ j : Fin m,
      if j.castSucc < i then s l j < -r - R else r + R < s l j := eventually_all.2 fun j => by
    have h4 := hi j
    have h5 := hs j
    split_ifs with hj
    · rw [if_pos hj] at h4
      exact (EReal.tendsto_coe_nhds_bot_iff.1 (h4 ▸ h5)).eventually_lt_atBot _
    · rw [if_neg hj] at h4
      exact (EReal.tendsto_coe_nhds_top_iff.1 (h4 ▸ h5)).eventually_gt_atTop _
  filter_upwards [hR, h3] with l hl h3 t ht
  refine hl i t (fun j hj => ?_) fun j hj => ?_
  · have := h3 j
    rw [if_pos hj] at this
    linarith [ht.1]
  · have := h3 j
    rw [if_neg hj.not_gt] at this
    linarith [ht.2]

end SeibergWitten.HeegaardPlug.IsLevelChain
