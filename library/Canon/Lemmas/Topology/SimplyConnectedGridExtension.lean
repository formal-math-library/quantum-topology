/-
Extension of maps of open subsets of the plane to a simply connected group.
-/
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Topology.Algebra.Group.Basic
import Mathlib.Topology.MetricSpace.Thickening

/-!
# Maps of plane sets to simply connected groups extend

A continuous map to a simply connected topological group, defined on an open set of the plane,
agrees near any compact subset with a continuous map of the whole plane.  The plane is cut into
small squares; the values on a vertex, an edge or a square contained in the domain are the given
ones, an edge is otherwise filled by a path and a square by a null homotopy of its boundary.

## Main results

* `SimplyConnectedSpace.exists_square_fill`: four paths along the sides of a square extend to
  the square.
* `SimplyConnectedSpace.exists_continuous_eqOn_nhds`: the extension from a neighbourhood of a
  compact subset of the plane.
-/

open Set Function Metric Topology

noncomputable section

namespace SimplyConnectedSpace

variable {G : Type*} [TopologicalSpace G] [Group G] [IsTopologicalGroup G] [SimplyConnectedSpace G]

/-- In a simply connected group four paths which match at the corners of the unit square extend
to a continuous map of the plane. -/
theorem exists_square_fill {b r l t : ℝ → G} (hb : Continuous b) (hr : Continuous r)
    (hl : Continuous l) (ht : Continuous t) (h00 : l 0 = b 0) (h10 : r 0 = b 1)
    (h01 : t 0 = l 1) (h11 : t 1 = r 1) :
    ∃ F : ℝ × ℝ → G, Continuous F ∧ ∀ x ∈ Icc (0 : ℝ) 1,
      F (x, 0) = b x ∧ F (x, 1) = t x ∧ F (0, x) = l x ∧ F (1, x) = r x := by
  set T : ℝ → G := fun x => (l 1 * (b 0)⁻¹ * b x)⁻¹ * t x with hT
  set L : ℝ → G := fun y => (T y)⁻¹ * (l y * (b 0)⁻¹ * b 1)⁻¹ * r y with hL
  have hTc : Continuous T := by rw [hT]; fun_prop
  have hLc : Continuous L := by rw [hL]; fun_prop
  have hT0 : T 0 = 1 := by simp [hT, h01]
  have hL0 : L 0 = 1 := by simp [hL, hT0, h00, h10]
  have hL1 : L 1 = 1 := by
    simp only [hL, hT, h11]
    group
  let p : Path (1 : G) 1 := {
    toFun := fun y => L y
    continuous_toFun := hLc.comp continuous_subtype_val
    source' := by simpa using hL0
    target' := by simpa using hL1 }
  obtain ⟨H⟩ := SimplyConnectedSpace.paths_homotopic (Path.refl (1 : G)) p
  set Λ : ℝ × ℝ → G := fun z => H (projIcc 0 1 zero_le_one z.1, projIcc 0 1 zero_le_one z.2)
    with hΛ
  have hΛc : Continuous Λ := by
    rw [hΛ]
    exact (map_continuous H).comp ((continuous_projIcc.comp continuous_fst).prodMk
      (continuous_projIcc.comp continuous_snd))
  refine ⟨fun z => l z.2 * (b 0)⁻¹ * b z.1 * T (min z.1 z.2) * Λ z, by fun_prop,
    fun x hx => ⟨?_, ?_, ?_, ?_⟩⟩
  · have : Λ (x, 0) = 1 := by simp [hΛ]
    simp [this, min_eq_right hx.1, hT0, h00]
  · have : Λ (x, 1) = 1 := by simp [hΛ]
    simp [this, min_eq_left hx.2, hT, mul_assoc]
  · have : Λ (0, x) = 1 := by simp [hΛ]
    simp [this, min_eq_left hx.1, hT0]
  · have : Λ (1, x) = L x := by simp [hΛ, p, projIcc_of_mem _ hx]
    simp [this, min_eq_right hx.2, hL, mul_assoc]

/-- A continuous map of an open set of the plane to a simply connected group agrees with a
continuous map of the plane on every unit square with integral vertices inside the open set. -/
private theorem exists_continuous_eqOn_squares {N : Set (ℝ × ℝ)} {g : ℝ × ℝ → G}
    (hg : ContinuousOn g N) :
    ∃ h : ℝ × ℝ → G, Continuous h ∧ ∀ i j : ℤ,
      Icc (i : ℝ) (i + 1) ×ˢ Icc (j : ℝ) (j + 1) ⊆ N →
        EqOn h g (Icc (i : ℝ) (i + 1) ×ˢ Icc (j : ℝ) (j + 1)) := by
  classical
  set V : ℝ × ℝ → G := fun p => if p ∈ N then g p else 1 with hV
  -- the edges
  have hedge : ∀ c : ℝ → ℝ × ℝ, Continuous c → ∃ e : ℝ → G, Continuous e ∧ e 0 = V (c 0) ∧
      e 1 = V (c 1) ∧ ((∀ s ∈ Icc (0 : ℝ) 1, c s ∈ N) → ∀ s ∈ Icc (0 : ℝ) 1, e s = g (c s)) := by
    intro c hc
    by_cases hN : ∀ s ∈ Icc (0 : ℝ) 1, c s ∈ N
    · refine ⟨fun s => g (c (projIcc 0 1 zero_le_one s)),
        hg.comp_continuous
          (hc.comp (continuous_subtype_val.comp (continuous_projIcc (h := zero_le_one))))
          fun s => hN _ (projIcc 0 1 zero_le_one s).2, ?_, ?_, ?_⟩
      · simp [hV, hN 0 (left_mem_Icc.2 zero_le_one)]
      · simp [hV, hN 1 (right_mem_Icc.2 zero_le_one)]
      · intro _ s hs
        simp [projIcc_of_mem _ hs]
    · exact ⟨(PathConnectedSpace.somePath (V (c 0)) (V (c 1))).extend,
        Path.continuous_extend _, Path.extend_zero _, Path.extend_one _, fun h => absurd h hN⟩
  choose eh hehc heh0 heh1 hehg using fun i j : ℤ =>
    hedge (fun s => ((i : ℝ) + s, (j : ℝ))) (by fun_prop)
  choose ev hevc hev0 hev1 hevg using fun i j : ℤ =>
    hedge (fun s => ((i : ℝ), (j : ℝ) + s)) (by fun_prop)
  -- the squares
  have hcell : ∀ i j : ℤ, ∃ F : ℝ × ℝ → G, Continuous F ∧
      (∀ x ∈ Icc (0 : ℝ) 1, F (x, 0) = eh i j x ∧ F (x, 1) = eh i (j + 1) x ∧
        F (0, x) = ev i j x ∧ F (1, x) = ev (i + 1) j x) ∧
      (Icc (i : ℝ) (i + 1) ×ˢ Icc (j : ℝ) (j + 1) ⊆ N →
        ∀ x ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) 1, F (x, y) = g ((i : ℝ) + x, (j : ℝ) + y)) := by
    intro i j
    by_cases hN : Icc (i : ℝ) (i + 1) ×ˢ Icc (j : ℝ) (j + 1) ⊆ N
    · have hmem : ∀ x ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) 1,
          ((i : ℝ) + x, (j : ℝ) + y) ∈ N := fun x hx y hy =>
        hN ⟨⟨by linarith [hx.1], by linarith [hx.2]⟩, ⟨by linarith [hy.1], by linarith [hy.2]⟩⟩
      refine ⟨fun z => g ((i : ℝ) + projIcc 0 1 zero_le_one z.1,
          (j : ℝ) + projIcc 0 1 zero_le_one z.2), ?_, ?_, ?_⟩
      · refine hg.comp_continuous (by fun_prop) fun z => ?_
        exact hmem _ (projIcc 0 1 zero_le_one z.1).2 _ (projIcc 0 1 zero_le_one z.2).2
      · intro x hx
        have h0 := left_mem_Icc.2 (zero_le_one' ℝ)
        have h1 := right_mem_Icc.2 (zero_le_one' ℝ)
        refine ⟨?_, ?_, ?_, ?_⟩
        · rw [hehg i j (fun s hs => by simpa using hmem s hs 0 h0) x hx]
          simp [projIcc_of_mem _ hx]
        · rw [hehg i (j + 1) (fun s hs => by simpa using hmem s hs 1 h1) x hx]
          simp [projIcc_of_mem _ hx]
        · rw [hevg i j (fun s hs => by simpa using hmem 0 h0 s hs) x hx]
          simp [projIcc_of_mem _ hx]
        · rw [hevg (i + 1) j (fun s hs => by simpa using hmem 1 h1 s hs) x hx]
          simp [projIcc_of_mem _ hx]
      · intro _ x hx y hy
        simp [projIcc_of_mem _ hx, projIcc_of_mem _ hy]
    · obtain ⟨F, hF, hFs⟩ := exists_square_fill (hehc i j) (hevc (i + 1) j) (hevc i j)
        (hehc i (j + 1)) (by simp [hev0, heh0]) (by simp [hev0, heh1])
        (by simp [hev1, heh0]) (by simp [hev1, heh1])
      exact ⟨F, hF, fun x hx => hFs x hx, fun h => absurd h hN⟩
  choose F hFc hFs hFg using hcell
  set h : ℝ × ℝ → G := fun z => F ⌊z.1⌋ ⌊z.2⌋ (z.1 - ⌊z.1⌋, z.2 - ⌊z.2⌋) with hh
  have hfloor : ∀ {x : ℝ} {i : ℤ}, x ∈ Icc (i : ℝ) (i + 1) →
      ⌊x⌋ = i ∨ (⌊x⌋ = i + 1 ∧ x = i + 1) := by
    intro x i hx
    rcases hx.2.lt_or_eq with hlt | heq
    · exact Or.inl (Int.floor_eq_iff.2 ⟨hx.1, hlt⟩)
    · refine Or.inr ⟨?_, heq⟩
      rw [heq]
      exact_mod_cast Int.floor_intCast (R := ℝ) (i + 1)
  have hsq : ∀ i j : ℤ, ∀ z ∈ Icc (i : ℝ) (i + 1) ×ˢ Icc (j : ℝ) (j + 1),
      h z = F i j (z.1 - i, z.2 - j) := by
    rintro i j ⟨x, y⟩ ⟨hx, hy⟩
    dsimp only at hx hy ⊢
    have hvert : h (x, y) = F ⌊x⌋ j (x - ⌊x⌋, y - j) := by
      rcases hfloor hy with hj | ⟨hj, hyj⟩
      · simp only [hh, hj]
      · have hx' : x - ⌊x⌋ ∈ Icc (0 : ℝ) 1 :=
          ⟨sub_nonneg.2 (Int.floor_le x), by linarith [Int.lt_floor_add_one x]⟩
        have h1 := (hFs ⌊x⌋ (j + 1) _ hx').1
        have h2 := (hFs ⌊x⌋ j _ hx').2.1
        simp only [hh, hj]
        simp only [hyj, Int.cast_add, Int.cast_one, sub_self, add_sub_cancel_left]
        rw [h1, h2]
    rw [hvert]
    rcases hfloor hx with hi | ⟨hi, hxi⟩
    · rw [hi]
    · have hy' : y - (j : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨sub_nonneg.2 hy.1, by linarith [hy.2]⟩
      have h1 := (hFs (i + 1) j _ hy').2.2.1
      have h2 := (hFs i j _ hy').2.2.2
      rw [hi]
      simp only [hxi, Int.cast_add, Int.cast_one, sub_self, add_sub_cancel_left]
      rw [h1, h2]
  refine ⟨h, ?_, fun i j hN z hz => ?_⟩
  · refine LocallyFinite.continuous
      (f := fun k : ℤ × ℤ => Icc (k.1 : ℝ) (k.1 + 1) ×ˢ Icc (k.2 : ℝ) (k.2 + 1)) ?_ ?_
      (fun k => isClosed_Icc.prod isClosed_Icc) fun k => ?_
    · rintro ⟨x, y⟩
      refine ⟨ball x 1 ×ˢ ball y 1, prod_mem_nhds (ball_mem_nhds _ one_pos)
        (ball_mem_nhds _ one_pos), ((finite_Icc (⌊x⌋ - 2) (⌊x⌋ + 2)).prod
        (finite_Icc (⌊y⌋ - 2) (⌊y⌋ + 2))).subset ?_⟩
      rintro ⟨i, j⟩ ⟨⟨u, v⟩, ⟨hu, hv⟩, hxu, hyv⟩
      simp only [mem_ball, Real.dist_eq, abs_lt] at hxu hyv
      have := Int.floor_le x
      have := Int.lt_floor_add_one x
      have := Int.floor_le y
      have := Int.lt_floor_add_one y
      refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;>
        · rw [← @Int.cast_le ℝ]
          push_cast
          linarith [hu.1, hu.2, hv.1, hv.2, hxu.1, hxu.2, hyv.1, hyv.2]
    · refine eq_univ_of_forall fun z => mem_iUnion.2 ⟨(⌊z.1⌋, ⌊z.2⌋), ⟨?_, ?_⟩, ?_, ?_⟩
      · exact Int.floor_le _
      · exact (Int.lt_floor_add_one _).le
      · exact Int.floor_le _
      · exact (Int.lt_floor_add_one _).le
    · exact ((hFc k.1 k.2).comp (by fun_prop)).continuousOn.congr fun z hz => hsq k.1 k.2 z hz
  · rw [hsq i j z hz, hFg i j hN _ ⟨sub_nonneg.2 hz.1.1, by linarith [hz.1.2]⟩ _
      ⟨sub_nonneg.2 hz.2.1, by linarith [hz.2.2]⟩]
    simp

/-- A continuous map of an open set of the plane to a simply connected group agrees near every
compact subset of the set with a continuous map of the plane. -/
theorem exists_continuous_eqOn_nhds {N K : Set (ℝ × ℝ)} {g : ℝ × ℝ → G} (hN : IsOpen N)
    (hg : ContinuousOn g N) (hK : IsCompact K) (hKN : K ⊆ N) :
    ∃ (h : ℝ × ℝ → G) (O : Set (ℝ × ℝ)), Continuous h ∧ IsOpen O ∧ K ⊆ O ∧ O ⊆ N ∧
      EqOn h g O := by
  obtain ⟨ε, hε, hεN⟩ := hK.exists_cthickening_subset_open hN hKN
  set δ := ε / 2 with hδ
  have hδ0 : 0 < δ := half_pos hε
  obtain ⟨h, hh, heq⟩ := exists_continuous_eqOn_squares
    (N := (fun w => δ • w) ⁻¹' N) (g := g ∘ fun w => δ • w)
    (hg.comp (continuous_const_smul δ).continuousOn fun w hw => hw)
  refine ⟨fun z => h (δ⁻¹ • z), thickening δ K, hh.comp (continuous_const_smul _),
    isOpen_thickening, self_subset_thickening hδ0 K,
    ((thickening_mono (by linarith) K).trans (thickening_subset_cthickening ε K)).trans hεN,
    fun z hz => ?_⟩
  set w := δ⁻¹ • z with hw
  have hzw : δ • w = z := smul_inv_smul₀ hδ0.ne' z
  have hmem : w ∈ Icc (⌊w.1⌋ : ℝ) (⌊w.1⌋ + 1) ×ˢ Icc (⌊w.2⌋ : ℝ) (⌊w.2⌋ + 1) :=
    ⟨⟨Int.floor_le _, (Int.lt_floor_add_one _).le⟩, Int.floor_le _, (Int.lt_floor_add_one _).le⟩
  have hsub : Icc (⌊w.1⌋ : ℝ) (⌊w.1⌋ + 1) ×ˢ Icc (⌊w.2⌋ : ℝ) (⌊w.2⌋ + 1) ⊆
      (fun v => δ • v) ⁻¹' N := by
    intro v hv
    obtain ⟨k, hk, hzk⟩ := mem_thickening_iff.1 hz
    refine hεN (mem_cthickening_of_dist_le _ k ε K hk ?_)
    have hvw : dist v w ≤ 1 := max_le
      (abs_sub_le_iff.2 ⟨by linarith [hv.1.2, hmem.1.1], by linarith [hv.1.1, hmem.1.2]⟩)
      (abs_sub_le_iff.2 ⟨by linarith [hv.2.2, hmem.2.1], by linarith [hv.2.1, hmem.2.2]⟩)
    have hd : dist (δ • v) z ≤ δ := by
      rw [← hzw, dist_smul₀, Real.norm_of_nonneg hδ0.le]
      exact mul_le_of_le_one_right hδ0.le hvw
    linarith [dist_triangle (δ • v) z k]
  show h w = g z
  rw [heq _ _ hsub hmem, Function.comp_apply, hzw]

end SimplyConnectedSpace
