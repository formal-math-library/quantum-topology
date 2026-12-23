/-
A closed word with at most two maxima is, up to curls, a plat on four strands.
-/
import Canon.Lemmas.Kontsevich.Combinatorial.TwistedPlat
import Canon.Lemmas.QuiverSeries.Bridge.CurlScalar
import Canon.Lemmas.Tangle.Box
import Canon.Lemmas.Tangle.ClosedLink
import Canon.Lemmas.Tangle.Ribbon.EventRelations

/-!
# Closed words with at most two maxima

A closed word that is not empty has a maximum; a zig-zag adds one; so a closed word with at most
two maxima is, up to curls, the word of a plat on four strands.

* `QuiverSeries.ne_nil_of_isMorseWord`: the word of a closed tangle with a component.
* `QuiverSeries.exists_curlEq_platSlabs`: the plat on four strands.
-/

open Set Autonomous.WordCat StrandChord StrandChord.Plat StrandChord.SlicedPlat TangleB
  Kontsevich.Plat

namespace QuiverSeries

/-- The word of a closed tangle with a component is not empty. -/
theorem ne_nil_of_isMorseWord {c : ℕ} {T : TangleB 0 c} {w : List (Slab RibbonCat.sig)}
    (hw : T.IsMorseWord w) (j : Fin c) : w ≠ [] := by
  obtain ⟨zs, ws, -, -, hf, rfl, hreg⟩ := hw
  -- the height of the component has a largest value
  obtain ⟨t, ht⟩ : ∃ t, ∀ u, (T.circle j u).2.2 ≤ (T.circle j t).2.2 := by
    have hcont : Continuous fun u => (T.circle j u).2.2 :=
      continuous_snd.comp (continuous_snd.comp (T.circle_contDiff j).continuous)
    obtain ⟨t, -, ht⟩ := isCompact_Icc.exists_isMaxOn
      (nonempty_Icc.2 (zero_le_one : (0 : ℝ) ≤ 1)) hcont.continuousOn
    refine ⟨t, fun u => ?_⟩
    obtain ⟨u', hu', e⟩ := (T.circle_periodic j).exists_mem_Ico₀ zero_lt_one u
    rw [e]
    exact ht (Ico_subset_Icc_self hu')
  have hz := T.circle_snd_snd_mem_Ioo j t
  have hmem : (T.circle j t).2.2 ∈ zs := by
    by_contra hn
    obtain ⟨⟨l, -, js, hjs, -, hne, -⟩, -⟩ := hreg _ (Ioo_subset_Icc_self hz) hn
    refine hne (T.circle j t, deriv (T.circle j) t) ((hjs _).2
      ⟨Or.inr ⟨j, t, rfl⟩, rfl, (T.circle_fst_mem_Ioo j t).1, (T.circle_fst_mem_Ioo j t).2⟩) ?_
    have hd : HasDerivAt (fun u => (T.circle j u).2.2) (deriv (T.circle j) t).2.2 t :=
      ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp
        (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).hasFDerivAt.comp_hasDerivAt t
        ((T.circle_contDiff j).differentiable (by simp) t).hasDerivAt
    exact IsLocalMax.hasDerivAt_eq_zero (Filter.Eventually.of_forall ht) hd
  intro hnil
  obtain ⟨ws', hws', hitem⟩ := exists_of_forall₂_of_mem hf hmem
  have : ws' = [] := List.flatten_eq_nil_iff.1 hnil ws' hws'
  rcases hitem with ⟨-, s, -, rfl⟩ | ⟨m, hm, -⟩
  · simp at this
  · exact List.not_mem_nil hm

/-- A word without maxima does not shorten the levels. -/
theorem length_le_of_numCaps_eq_zero {w : List (Slab RibbonCat.sig)} :
    ∀ {X Y : List Bool}, IsPath X w Y → numCaps w = 0 → X.length ≤ Y.length := by
  induction w with
  | nil =>
    intro X Y h _
    obtain rfl : X = Y := h
    exact le_rfl
  | cons s w ih =>
    intro X Y h h0
    obtain ⟨rfl, h⟩ := h
    obtain ⟨L, g, R⟩ := s
    cases g with
    | cap b => simp [numCaps] at h0
    | cup b =>
      refine le_trans ?_ (ih h (by simpa [numCaps] using h0))
      simp [Slab.src, Slab.tgt, Gen.dom, Gen.cod]
      omega
    | box g =>
      refine le_trans ?_ (ih h (by simpa [numCaps] using h0))
      obtain ⟨p, s, t⟩ := g
      simp [Slab.src, Slab.tgt, Gen.dom, Gen.cod]

/-- A closed word that is not empty starts with a minimum, and has a maximum. -/
theorem exists_cup_cons {w : List (Slab RibbonCat.sig)} (h : IsPath (S := RibbonCat.sig) [] w [])
    (hne : w ≠ []) : ∃ b w', w = ⟨[], .cup b, []⟩ :: w' ∧
      IsPath [b, !b] w' [] ∧ 1 ≤ numCaps w := by
  obtain ⟨⟨L, g, R⟩, w', rfl⟩ := List.exists_cons_of_ne_nil hne
  obtain ⟨hsrc, hw'⟩ := h
  have hlen := congrArg List.length hsrc
  cases g with
  | cap b => simp [Slab.src, Gen.dom] at hlen
  | box g =>
    obtain ⟨p, s, t⟩ := g
    simp [Slab.src, Gen.dom] at hlen
  | cup b =>
    obtain rfl : L = [] := List.eq_nil_of_length_eq_zero (by simp [Slab.src, Gen.dom] at hlen; omega)
    obtain rfl : R = [] := List.eq_nil_of_length_eq_zero (by simp [Slab.src, Gen.dom] at hlen; omega)
    refine ⟨b, w', rfl, by simpa [Slab.tgt, Gen.cod] using hw', ?_⟩
    by_contra h0
    have := length_le_of_numCaps_eq_zero hw' (by simp [numCaps] at h0 ⊢; omega)
    simp [Slab.tgt, Gen.cod] at this

/-- **A zig-zag adds a maximum.** A closed word that is not empty agrees with a word with one
maximum more. -/
theorem exists_wordEq_numCaps_succ {w : List (Slab RibbonCat.sig)}
    (h : IsPath (S := RibbonCat.sig) [] w []) (hne : w ≠ []) :
    ∃ w', WordEq [] [] w' w ∧ numCaps w' = numCaps w + 1 := by
  obtain ⟨b, u, rfl, hu, -⟩ := exists_cup_cons h hne
  have hz : IsPath (S := RibbonCat.sig) [b] [⟨[], .cup b, [b]⟩, ⟨[b], .cap b, []⟩] [b] := by
    simp [IsPath, Slab.src, Slab.tgt, Gen.dom, Gen.cod]
  have e0 : WordEq [b] [b] [⟨[], .cup b, [b]⟩, ⟨[b], .cap b, []⟩] [] :=
    .of_forall hz rfl fun h h' => RibbonCat.ofWord_zig b h h'
  have e := ((e0.addRight [!b]).append_right
    (show IsPath ([b] ++ [!b]) u [] from hu)).append_left
    (show IsPath (S := RibbonCat.sig) [] [⟨[], .cup b, []⟩] ([b] ++ [!b]) from
      ⟨rfl, by simp [IsPath, Slab.tgt, Gen.cod]⟩)
  refine ⟨_, e, ?_⟩
  simp [numCaps, Slab.addRight]

/-- A closed word is, up to curls, the plat of its events. -/
theorem exists_curlEq_platSlabs_numCaps {n : ℕ} {w : List (Slab RibbonCat.sig)}
    (h : IsPath (S := RibbonCat.sig) [] w []) (hn : numCaps w = n) :
    ∃ (W : List (Fin (2 * n - 1) × Bool)) (e : ℤ), IsPlatWord W ∧ CurlEq w (platSlabs W) e := by
  subst hn
  have hW := isPlatWord_eventsWord h
  have h₁ : IsPath (S := RibbonCat.sig) [] (twistedSlabs (fun _ => 0) w) [] :=
    isPath_twistedSlabs _ h
  have h₂ := isPath_twistedSlabs (fun _ => (0 : ℤ)) (isPath_platSlabs hW)
  have e₀ : WordEq [] [] (twistedSlabs (fun _ => 0) w)
      (twistedSlabs (fun _ => 0) (platSlabs (eventsWord (2 * numCaps w) (slabEvents w) 0 0))) :=
    ⟨h₁, h₂, ofWord_twistedSlabs_eq_platSlabs h (fun _ => 0) h₁ h₂⟩
  obtain ⟨n₁, e₁⟩ := exists_curlEq_twistedSlabs (fun _ => 0) h
  obtain ⟨n₂, e₂⟩ := exists_curlEq_twistedSlabs (fun _ => 0) (isPath_platSlabs hW)
  exact ⟨_, _, hW, e₁.symm.trans ((CurlEq.of_wordEq e₀).trans e₂)⟩

/-- **Plats on four strands.** A closed word that is not empty and has at most two maxima is, up
to curls, the word of a plat on four strands. -/
theorem exists_curlEq_platSlabs {w : List (Slab RibbonCat.sig)}
    (h : IsPath (S := RibbonCat.sig) [] w []) (hne : w ≠ []) (h2 : numCaps w ≤ 2) :
    ∃ (W : List (Fin (2 * 2 - 1) × Bool)) (e : ℤ), IsPlatWord W ∧
      CurlEq w (platSlabs W) e := by
  obtain ⟨-, -, -, -, h1⟩ := exists_cup_cons h hne
  rcases Nat.lt_or_ge (numCaps w) 2 with hlt | hge
  · obtain ⟨w', e, hnum⟩ := exists_wordEq_numCaps_succ h hne
    obtain ⟨W, n, hW, hn⟩ := exists_curlEq_platSlabs_numCaps (n := 2) e.isPath_left (by omega)
    exact ⟨W, _, hW, (CurlEq.of_wordEq e.symm).trans hn⟩
  · exact exists_curlEq_platSlabs_numCaps h (by omega)

end QuiverSeries
