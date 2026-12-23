/-
Homotopic maps of fat graphs have homotopic maps of spaces.
-/
import Canon.Lemmas.Surface.FatGraph.SpaceMap

/-!
# Homotopies of maps of fat graphs

* `Surface.FatGraph.WalkMap.Homotopic.isSpaceMap`: homotopic maps of graphs have homotopic maps of
  spaces.
* `Surface.FatGraph.WalkMap.homotopic_comp`: the map of spaces of a composite is homotopic to the
  composite of the maps of spaces.
-/

noncomputable section

open unitInterval

namespace Surface

namespace FatGraph

variable {G H K : FatGraph}

/-- A homotopy between two edge paths that slides along the path `p` of the interval. -/
theorem exists_slide {u v : H.Dart} {l : List H.Dart} (h : H.IsWalk u l v) (ρ₀ ρ₁ : C(I, ℝ)) :
    ∃ Φ : C(I × I, H.Space), ∀ s t, Φ (s, t) =
      H.pathPoint u l ((1 - (s : ℝ)) * ρ₀ t + s * ρ₁ t) :=
  ⟨⟨fun st => H.pathPoint u l ((1 - (st.1 : ℝ)) * ρ₀ st.2 + st.1 * ρ₁ st.2),
    (continuous_pathPoint h).comp (by fun_prop)⟩, fun _ _ => rfl⟩

namespace WalkMap

variable {g g' : WalkMap G H} {F F' : C(G.Space, H.Space)}

/-- Maps which differ by backtracks have homotopic maps of spaces. -/
theorem homotopic_of_pathEquiv (hb : ∀ d, H.SameVertex (g.base d) (g'.base d))
    (he : ∀ d, H.PathEquiv (g.word d) (g'.word d)) (hF : g.IsSpaceMap F)
    (hF' : g'.IsSpaceMap F') : F.Homotopic F' := by
  refine homotopic_of_darts (fun d => ContinuousMap.const I (Space.mk (g.base d) 0))
    (fun d => ContinuousMap.ext fun s => (g.base_σ d).mk_zero_eq.symm) fun d => ?_
  have h' : H.IsWalk (g.base d) (g'.word d) (g.base (G.τ d)) :=
    ((g'.isWalk d).congr_start (hb d)).congr_end (hb _).symm
  obtain ⟨Φ⟩ := (g.isWalk d).homotopicRel_of_pathEquiv h' (he d)
  refine ⟨⟨Φ, Φ.continuous⟩, fun t => ?_, fun t => ?_, fun s => ?_, fun s => ?_⟩
  · exact (Φ.map_zero_left t).trans (hF d t).symm
  · exact ((Φ.map_one_left t).trans ((g'.isWalk d).pathPoint_congr (hb d) _)).trans (hF' d t).symm
  · refine (Φ.eq_fst s (Set.mem_insert 0 _)).trans ?_
    simp only [IsWalk.toMap_apply, Set.Icc.coe_zero, mul_zero]
    exact (g.isWalk d).pathPoint_of_le le_rfl
  · refine (Φ.eq_fst s (Set.mem_insert_of_mem _ rfl)).trans ?_
    simp only [IsWalk.toMap_apply, Set.Icc.coe_one, mul_one]
    exact (g.isWalk d).pathPoint_of_ge le_rfl

/-- Homotopic maps of graphs have homotopic maps of spaces. -/
theorem Homotopic.isSpaceMap (h : g.Homotopic g') (hF : g.IsSpaceMap F)
    (hF' : g'.IsSpaceMap F') : F.Homotopic F' := by
  obtain ⟨c, hc, hσ, he⟩ := h
  -- the middle map runs out and back along the paths of the vertices
  let W : G.Dart → List H.Dart := fun d => H.revWalk (c d) ++ g.word d ++ c (G.τ d)
  have hW : ∀ d, H.IsWalk (g'.base d) (W d) (g'.base (G.τ d)) := fun d =>
    ((hc d).revWalk.append (g.isWalk d)).append (hc (G.τ d))
  let m : WalkMap G H :=
    { base := g'.base
      word := W
      base_σ := g'.base_σ
      word_τ := fun d => by simp [W, G.τ_τ, g.word_τ, List.append_assoc]
      isWalk := hW }
  obtain ⟨M, hM⟩ := m.exists_isSpaceMap
  refine ContinuousMap.Homotopic.trans ?_
    (homotopic_of_pathEquiv (g := m) (g' := g') (fun d => SameVertex.refl H _)
      (fun d => (he d).symm) hM hF')
  refine homotopic_of_darts (fun d => ⟨fun s => H.pathPoint (g'.base d) (H.revWalk (c d))
      ((1 - (s : ℝ)) * (c d).length),
    (continuous_pathPoint (hc d).revWalk).comp (by fun_prop)⟩) (fun d => ?_) fun d => ?_
  · refine ContinuousMap.ext fun s => ?_
    simp only [ContinuousMap.coe_mk, hσ d]
    exact (hc d).revWalk.pathPoint_congr (g'.base_σ d).symm _
  set n : ℝ := ((c d).length : ℝ) with hn
  set L : ℝ := ((g.word d).length : ℝ) with hL
  set n' : ℝ := ((c (G.τ d)).length : ℝ) with hn'
  have hN : ((W d).length : ℝ) = n + L + n' := by simp [W, hn, hL, hn', add_assoc]
  have hv : H.IsWalk (g'.base d) (H.revWalk (c d) ++ g.word d) (g.base (G.τ d)) :=
    (hc d).revWalk.append (g.isWalk d)
  have hlen : ((H.revWalk (c d) ++ g.word d).length : ℝ) = n + L := by simp [hn, hL]
  obtain ⟨Φ, hΦ⟩ := exists_slide (hW d) ⟨fun t => n + L * (t : ℝ), by fun_prop⟩
    ⟨fun t => (n + L + n') * (t : ℝ), by fun_prop⟩
  refine ⟨Φ, fun t => ?_, fun t => ?_, fun s => ?_, fun s => ?_⟩
  · have h0 : 0 ≤ L * (t : ℝ) := mul_nonneg (Nat.cast_nonneg _) t.2.1
    have h1 : L * (t : ℝ) ≤ L := mul_le_of_le_one_right (Nat.cast_nonneg _) t.2.2
    rw [hF d t, spaceFun, hΦ]
    simp only [ContinuousMap.coe_mk, Set.Icc.coe_zero, sub_zero, one_mul, zero_mul, add_zero]
    rw [show W d = H.revWalk (c d) ++ g.word d ++ c (G.τ d) from rfl,
      hv.pathPoint_append_of_le (hc (G.τ d)) (by rw [hlen]; linarith),
      (hc d).revWalk.pathPoint_append_of_ge (g.isWalk d) (by rw [length_revWalk, ← hn]; linarith),
      length_revWalk, ← hn, add_sub_cancel_left]
  · rw [hM d t, spaceFun, hΦ]
    simp only [ContinuousMap.coe_mk, Set.Icc.coe_one, sub_self, zero_mul, one_mul, zero_add]
    rw [← hN]
  · have h0 : (1 - (s : ℝ)) * n ≤ n :=
      mul_le_of_le_one_left (Nat.cast_nonneg _) (by linarith [s.2.1])
    rw [hΦ]
    simp only [ContinuousMap.coe_mk, Set.Icc.coe_zero, mul_zero, add_zero]
    rw [show W d = H.revWalk (c d) ++ g.word d ++ c (G.τ d) from rfl, List.append_assoc,
      (hc d).revWalk.pathPoint_append_of_le ((g.isWalk d).append (hc (G.τ d)))
        (by rw [length_revWalk, ← hn]; exact h0)]
  · have h0 : 0 ≤ (s : ℝ) * n' := mul_nonneg s.2.1 (Nat.cast_nonneg _)
    rw [hΦ]
    simp only [ContinuousMap.coe_mk, Set.Icc.coe_one, mul_one]
    rw [show W d = H.revWalk (c d) ++ g.word d ++ c (G.τ d) from rfl,
      hv.pathPoint_append_of_ge (hc (G.τ d)) (by rw [hlen]; nlinarith),
      ← (hc (G.τ d)).pathPoint_revWalk, hlen]
    congr 1
    ring

/-- A map of graphs carries edge paths to edge paths, at some speed. -/
theorem exists_speed {g' : WalkMap H K} {F' : C(H.Space, K.Space)} (hF' : g'.IsSpaceMap F')
    {u v : H.Dart} {l : List H.Dart} (h : H.IsWalk u l v) :
    ∃ ρ : ℝ → ℝ, Continuous ρ ∧ (∀ x, 0 ≤ ρ x) ∧ ρ 0 = 0 ∧
      ρ l.length = (g'.wordImage l).length ∧
      ∀ x, 0 ≤ x → F' (H.pathPoint u l x) = K.pathPoint (g'.base u) (g'.wordImage l) (ρ x) := by
  induction l generalizing u with
  | nil =>
    refine ⟨fun _ => 0, continuous_const, fun _ => le_rfl, rfl, by simp, fun x _ => ?_⟩
    rw [wordImage_nil, pathPoint_nil, pathPoint_nil, hF', spaceFun, Set.Icc.coe_zero, mul_zero]
    exact (g'.isWalk u).pathPoint_of_le le_rfl
  | cons a l ih =>
    obtain ⟨ρ, hcont, hnn, hzero, hend, hρ⟩ := ih h.2
    set m : ℝ := ((g'.word a).length : ℝ) with hm
    have hm0 : 0 ≤ m := Nat.cast_nonneg _
    refine ⟨fun x => m * (Set.projIcc (0 : ℝ) 1 zero_le_one x : ℝ) + ρ (max (x - 1) 0), ?_,
      fun x => add_nonneg (mul_nonneg hm0 (Set.projIcc (0 : ℝ) 1 zero_le_one x).2.1) (hnn _),
      ?_, ?_, fun x hx => ?_⟩
    · exact ((continuous_subtype_val.comp continuous_projIcc).const_mul m).add
        (hcont.comp (by fun_prop))
    · dsimp only
      rw [Set.projIcc_left, show max ((0 : ℝ) - 1) 0 = 0 by norm_num, hzero]
      simp
    · have := Nat.cast_nonneg (α := ℝ) l.length
      simp only [List.length_cons, Nat.cast_add, Nat.cast_one, add_sub_cancel_right,
        max_eq_left this, hend, Set.projIcc_of_right_le zero_le_one (le_add_of_nonneg_left this),
        mul_one, wordImage_cons, List.length_append, hm]
    · have hsv := g'.sameVertex_base h.1
      have hhead := (g'.isWalk a).congr_start hsv
      have htail := g'.isWalk_wordImage h.2
      rw [wordImage_cons]
      dsimp only
      rcases le_total x 1 with h1 | h1
      · rw [h.pathPoint_cons_of_le h1, hF', spaceFun, max_eq_right (by linarith), hzero, add_zero,
          hhead.pathPoint_append_of_le htail
            (mul_le_of_le_one_right hm0 (Set.projIcc (0 : ℝ) 1 zero_le_one x).2.2),
          (g'.isWalk a).pathPoint_congr hsv]
      · rw [h.pathPoint_cons_of_ge h1, hρ _ (by linarith), max_eq_left (by linarith),
          Set.projIcc_of_right_le zero_le_one h1]
        simp only [mul_one]
        rw [hhead.pathPoint_append_of_ge htail (le_add_of_nonneg_right (hnn _)),
          add_sub_cancel_left]

/-- The map of spaces of a composite of maps of graphs is homotopic to the composite. -/
theorem homotopic_comp {g' : WalkMap H K} {w : WalkMap G K} {F' : C(H.Space, K.Space)}
    {M : C(G.Space, K.Space)} (hb : ∀ d, K.SameVertex (w.base d) (g'.base (g.base d)))
    (he : ∀ d, K.PathEquiv (w.word d) (g'.wordImage (g.word d))) (hF : g.IsSpaceMap F)
    (hF' : g'.IsSpaceMap F') (hM : w.IsSpaceMap M) : M.Homotopic (F'.comp F) := by
  let m : WalkMap G K :=
    { base := fun d => g'.base (g.base d)
      word := fun d => g'.wordImage (g.word d)
      base_σ := fun d => g'.sameVertex_base (g.base_σ d)
      word_τ := fun d => by simp [g.word_τ]
      isWalk := fun d => g'.isWalk_wordImage (g.isWalk d) }
  obtain ⟨M', hM'⟩ := m.exists_isSpaceMap
  refine (homotopic_of_pathEquiv (g' := m) hb he hM hM').trans ?_
  refine homotopic_of_darts
    (fun d => ContinuousMap.const I (Space.mk (g'.base (g.base d)) 0))
    (fun d => ContinuousMap.ext fun s => (g'.sameVertex_base (g.base_σ d)).mk_zero_eq.symm)
    fun d => ?_
  obtain ⟨ρ, hcont, hnn, hzero, hend, hρ⟩ := exists_speed hF' (g.isWalk d)
  have hW := g'.isWalk_wordImage (g.isWalk d)
  obtain ⟨Φ, hΦ⟩ := exists_slide hW
    ⟨fun t => ((g'.wordImage (g.word d)).length : ℝ) * (t : ℝ), by fun_prop⟩
    ⟨fun t => ρ (((g.word d).length : ℝ) * (t : ℝ)), hcont.comp (by fun_prop)⟩
  refine ⟨Φ, fun t => ?_, fun t => ?_, fun s => ?_, fun s => ?_⟩
  · rw [hM' d t, spaceFun, hΦ]
    simp only [ContinuousMap.coe_mk, Set.Icc.coe_zero, sub_zero, one_mul, zero_mul, add_zero]
    rfl
  · rw [ContinuousMap.comp_apply, hF d t, spaceFun,
      hρ _ (mul_nonneg (Nat.cast_nonneg _) t.2.1), hΦ]
    simp only [ContinuousMap.coe_mk, Set.Icc.coe_one, sub_self, zero_mul, one_mul, zero_add]
  · rw [hΦ]
    simp only [ContinuousMap.coe_mk, Set.Icc.coe_zero, mul_zero, hzero, add_zero,
      ContinuousMap.const_apply]
    exact hW.pathPoint_of_le le_rfl
  · rw [hΦ]
    simp only [ContinuousMap.coe_mk, Set.Icc.coe_one, mul_one, hend, ContinuousMap.const_apply]
    exact hW.pathPoint_of_ge (le_of_eq (by ring))

end WalkMap

end FatGraph

end Surface

end
