/-
Small spinors outside a plug cost a point of the short orbit.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.ClosedPages
import Canon.Lemmas.SeibergWitten.HeegaardPlug.LevelChain
import Canon.Lemmas.SeibergWitten.HeegaardPlug.MovedMass
import Canon.Lemmas.SeibergWitten.HeegaardPlug.SequenceBounds
import Canon.Lemmas.SeibergWitten.HeegaardPlug.Subsequences
import Canon.Lemmas.SeibergWitten.HeegaardPlug.UniqueLabel

/-!
# Whole pages along a chain of discs

A sequence of solutions on a manifold with a plug follows a chain of holomorphic discs and of whole
pages. If the spinor of each path is at some time small outside the plug, the chain contains a whole
page.

## Main result

* `SeibergWitten.HeegaardPlug.IsLevelChain.exists_lt_of_mem_smallSet`
-/

open Complex EmbeddedContact Filter FloerAnalysis HeegaardFloer Manifold Metric Set
open SymmetricProductSpace Topology
open scoped ContDiff Manifold Real

namespace SeibergWitten.HeegaardPlug

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [TopologicalSpace S] [ChartedSpace ℂ S] {g : ℕ}
  {o : Manifold.Orientation (𝓡 3) M} {ι : S → M} {a b : Fin g → Circle → S}
  {c : OpenPartialHomeomorph S ℂ} {T L : ℝ} {P : PathSequence o} {ε : ℝ}

/-- Near a generator there are no small spinors outside the plug, off the short orbit. -/
theorem IsNearLabel.slab_notMem {thin : Set (S × ℝ)} {F : PlugField o ι a b c thin T L}
    (hT : 6 < T) (hε : F.IsFine ε) {x : SymmetricProductSpace S g}
    (hx : x ∈ (torus fun j => range (a j)) ∩ torus fun j => range (b j)) {k n : ℕ} {t : ℝ}
    (h : IsNearLabel P F ε x k n t) {y : M} (hy : y ∈ F.slab (11 / 4) (13 / 4))
    (hy0 : ε ≤ ‖F.winding y‖) : (t, y) ∉ P.smallSet n := by
  refine h.notMem t (by simp) _ (.inl (.inr hy)) hy0 fun p hp q hq t' ht' he => ?_
  obtain ⟨h', s, hs, h1⟩ := F.exists_winding_eq (by linarith) hy
    (norm_pos_iff.1 (hε.pos.trans_le hy0))
  have h2 := hε.notMem_basepoint (mem_circleSet_of_mem_points hx hp)
    (image_mono (ball_subset_ball (by linarith [hε.pos])) hq)
  have h3 := F.winding_page _ (F.mk_mem_source (fun h => h2 ⟨0, by simp, h.symm⟩) ht')
  rw [← he, h1] at h3
  linarith [ht'.2, hs.1, eq_of_exp_eq (by linarith) (abs_lt.2 ⟨by linarith [ht'.2, hs.1], by
    linarith [ht'.1, hs.2]⟩) h3]

variable [T2Space M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M] {thin : ℕ → Set (S × ℝ)}
  {F : ∀ n, PlugField o ι a b c (thin n) T L} {A : ℕ → Set M} {D : ℝ}

/-- About the times `r n` there are no small spinors over a compact set outside the plug that does
not meet the limit. -/
theorem HasLimit.eventually_forall_notMem (h : IsPlugSequence F A D P) {r : ℕ → ℝ}
    {N : ℂ → S → ℕ∞} {B E : ℂ → ℂ → ℕ∞} (hL : HasLimit (P.shift r) (F 0) N B E) {K : Set M}
    (hK : IsCompact K) (hKF : K ⊆ (F 0).back.target) (hB : ∀ ζ w,
      (w, 2 - ζ.re) ∈ (F 0).back.source → (F 0).back (w, 2 - ζ.re) ∈ K → B ζ w = 0) (R : ℝ) :
    ∀ᶠ n in atTop, ∀ s ∈ closedBall (r n) R, ∀ y ∈ K, (s, y) ∉ P.smallSet n := by
  obtain ⟨m, hm⟩ := eventually_atTop.1 (P.tendsto_strength.eventually_gt_atTop 0)
  have hχ : StrictMono (· + m) := fun i j hij => Nat.add_lt_add_right hij m
  have h1 := (h.comp hχ).shift (fun n => hm (n + m) (Nat.le_add_left m n)) fun n => r (n + m)
  have hT := h.isThinning
  rw [← map_add_atTop_eq_nat m, eventually_map]
  refine (PathSequence.eventually_forall_notMem (P := (P.comp hχ).shift fun n => r (n + m))
    ((isCompact_closedBall 0 R).prod hK) ?_).mono fun n hn s hs y hy => ?_
  · rintro ⟨s, y⟩ ⟨-, hy⟩
    obtain ⟨⟨w, t⟩, hw, rfl⟩ : ∃ q ∈ (F 0).back.source, (F 0).back q = y :=
      ⟨_, (F 0).back.map_target (hKF hy), (F 0).back.right_inv (hKF hy)⟩
    have hs := h1.isSteadyAt (x := (F 0).back (w, t)) (by
      rw [hT.visible_eq]
      exact .inl (.inr ((F 0).back.map_source hw)))
    set ζ : ℂ := 2 - t + (s + (F 0).backHeight w : ℝ) * I
    have hζ : 2 - ζ.re = t := by simp [ζ]
    have h2 : (F 0).backMap (ζ, w) = (s, (F 0).back (w, t)) := by
      simp [PlugField.backMap, discMap, ζ]
    have h3 : (w, 2 - ζ.re) ∈ (F 0).back.source := by rwa [hζ]
    have h4 := h1.isBoxAt_backMap (q := (ζ, w)) (by rwa [hT.back_eq])
    rw [hT.backMap_eq] at h4
    rw [← h2]
    exact (((hL.comp hχ).back (ζ, w) h3).eq_zero_iff (by rwa [h2]) h4.map_nhds).1
      (hB ζ w h3 (by rwa [hζ]))
  · have h2 := hn (s - r (n + m), y) ⟨by simpa [dist_eq_norm] using hs, hy⟩
    rw [PathSequence.mem_smallSet_shift, raise, sub_add_cancel] at h2
    exact h2

/-- **Small spinors outside the plug** need a whole page: if infinitely many paths have a small
spinor there at some time, the number of points of the short orbit grows at some level by more than
the multiplicity of the disc. -/
theorem IsLevelChain.exists_lt_of_mem_smallSet [RiemannSurface S] [Nonempty S]
    (hD : IsPlugDiagram a b c T) (h : IsPlugSequence F A D P) (hε : (F 0).IsFine ε) {m : ℕ}
    {s : ℕ → Fin m → ℝ} {q : Fin (m + 1) → SymmetricProductSpace S g × ℕ} {N : Fin m → ℂ → S → ℕ∞}
    {u : Fin m → C(closedBall (0 : ℂ) 1, SymmetricProductSpace S g)}
    (hc : IsLevelChain P (F 0) ε s q N u)
    (hq : (q 0).1 ∈ (torus fun j => range (a j)) ∩ torus fun j => range (b j)) {n : Fin m → ℤ}
    (hn : ∀ j, HasClassMultiplicity SymmetricProductSpace.mk (fun j => range (a j))
      (fun j => range (b j)) (c.symm 0) (Quot.mk _ ⟨u j, (hc.isLevel j).isWhitneyDisk⟩) (n j))
    (ht : ∃ᶠ i in atTop, ∃ t, ∃ y ∈ (F 0).slab (11 / 4) (13 / 4), ε ≤ ‖(F 0).winding y‖ ∧
      (t, y) ∈ P.smallSet i) : ∃ j, (q j.castSucc).2 + n j < (q j.succ).2 := by
  have hT := hD.lt
  by_contra! hj
  let K : Set M := {y ∈ (F 0).slab (11 / 4) (13 / 4) | ε ≤ ‖(F 0).winding y‖}
  have hK : IsCompact K := ((F 0).isCompact_slab _ _).inter_right
    (isClosed_le continuous_const (F 0).contMDiff_winding.continuous.norm)
  have hKF (y) (hy : y ∈ K) : ∃ q ∈ (F 0).back.source, q.2 ∈ Icc (11 / 4) (13 / 4) ∧
      (F 0).back q = y := (F 0).exists_back_eq hT (by norm_num) (by linarith) hy.1
    (norm_pos_iff.1 (hε.pos.trans_le hy.2))
  -- about the times of the levels there are no small spinors
  have h1 (j : Fin m) (R : ℝ) : ∀ᶠ i in atTop, ∀ r ∈ closedBall (s i j) R, ∀ y ∈ K,
      (r, y) ∉ P.smallSet i := by
    obtain ⟨B, E, hL, hB⟩ := hc.exists_hasLimit j
    refine hL.eventually_forall_notMem h hK (fun y hy => ?_)
      (fun ζ w hw hζ => by_contra fun h1 => ?_) R
    · obtain ⟨q, hq, -, rfl⟩ := hKF y hy
      exact (F 0).back.map_source hq
    obtain ⟨q', hq', hq1, hq2⟩ := hKF _ hζ
    obtain rfl := (F 0).back.injOn hq' hw hq2
    obtain ⟨k, hk, hu⟩ :=
      hB (.inl ⟨_, w, ⟨by linarith [hq1.1], by linarith [hq1.2]⟩, h1⟩)
    obtain ⟨n', hn', hk', -⟩ := hu.exists_multiplicity
    have hz {a : Fin g → Circle → S} (ha : ∀ j, Disjoint (range (a j)) (c.symm '' closedBall 0 2))
        (j : Fin g) : c.symm 0 ∉ range (a j) :=
      fun h => disjoint_left.1 (ha j) h ⟨0, by simp, rfl⟩
    have h2 := DiagramClasses.hasClassMultiplicity_unique (hz hD.disjoint_lower)
      (hz hD.disjoint_upper) (hn j) hn'
    have := hj j
    omega
  have hq' (j : Fin (m + 1)) :
      (q j).1 ∈ (torus fun j => range (a j)) ∩ torus fun j => range (b j) := by
    refine Fin.cases hq (fun i => ?_) j
    have h2 := (hc.isLevel i).isWhitneyDisk
    rw [← h2.2.1 ⟨I, by simp⟩ rfl]
    exact ⟨h2.2.2.1 _ (by simp) (by simp), h2.2.2.2 _ (by simp) (by simp)⟩
  obtain ⟨R, hR⟩ := hc.exists_isNearLabel
  have hs : ∀ᶠ i in atTop, ∀ j j', j < j' → s i j < s i j' :=
    eventually_all.2 fun j => eventually_all.2 fun j' => by
      by_cases hjj : j < j'
      · exact ((hc.tendsto_sub j j' hjj).eventually_gt_atTop 0).mono fun i hi _ => sub_pos.1 hi
      · exact .of_forall fun i h => absurd h hjj
  obtain ⟨i, ⟨t, y, hy, hy0, ht⟩, ⟨h2, hR⟩, hs⟩ :=
    (ht.and_eventually (((eventually_all.2 fun j => h1 j |R|).and hR).and hs)).exists
  have h3 (j : Fin m) : R < |t - s i j| :=
    (le_abs_self R).trans_lt (not_le.1 fun h => h2 j t h y ⟨hy, hy0⟩ ht)
  -- the generator at the time `t`
  obtain ⟨j, hj, hj'⟩ := wellFounded_lt.has_min
    {j : Fin (m + 1) | ∀ j', j ≤ j'.castSucc → t < s i j'}
    ⟨Fin.last m, fun j' h => absurd h (Fin.castSucc_lt_last j').not_ge⟩
  refine (hR j t (fun j' h => ?_) fun j' h => ?_).slab_notMem hT hε (hq' j) hy hy0 ht
  · obtain ⟨k, hk, hk'⟩ : ∃ k : Fin m, j'.castSucc ≤ k.castSucc ∧ s i k ≤ t := by
      by_contra! h4
      exact hj' j'.castSucc h4 h
    have h4 : s i j' ≤ s i k :=
      (show StrictMono (s i) from fun _ _ => hs _ _).monotone (Fin.castSucc_le_castSucc_iff.1 hk)
    have h5 := h3 j'
    rw [abs_of_nonneg (by linarith)] at h5
    linarith
  · have h4 := hj j' h
    have h5 := h3 j'
    rw [abs_of_neg (by linarith)] at h5
    linarith

end SeibergWitten.HeegaardPlug
