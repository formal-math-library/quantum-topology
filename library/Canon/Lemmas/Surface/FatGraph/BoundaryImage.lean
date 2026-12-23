/-
Induced maps of fat graphs carry boundary cycles to boundary cycles.
-/
import Canon.Lemmas.Surface.FatGraph.BoundaryCycle
import Canon.Lemmas.Surface.FatGraph.Faithful
import Canon.Lemmas.Surface.FatGraph.InducedMap
import Canon.Lemmas.Surface.FatGraph.SpaceHomotopy
import Canon.Lemmas.Surface.FatGraph.StripEnds
import Canon.Lemmas.Surface.FatGraph.Represents

/-!
# Images of the boundary cycles

* `Surface.FatGraph.WalkMap.IsInducedBy.exists_boundaryPerm`: a map induced by a homeomorphism of
  thickenings permutes the boundary cycles, up to direction, conjugation and backtracks.
* `Surface.FatGraph.Represents.exists_boundaryPerm`: so does the blow-up of a representative of a
  mapping class.
-/

noncomputable section

open unitInterval NNReal
open scoped Manifold

namespace Surface

namespace FatGraph

variable {G H : FatGraph}

/-- A boundary cycle is the bottom of its line of strips. -/
theorem stripPoint_zero_eq (d : G.Dart) {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ G.cyclePeriod d) :
    G.stripPoint d x 0 = G.toThickening (G.pathPoint d (G.cycleWord d) x) := by
  have hn := cyclePeriod_pos d
  have hne : G.cycleWord d ≠ [] := List.ne_nil_of_length_pos (by rwa [length_cycleWord])
  simp only [pathPoint, if_neg hne, length_cycleWord]
  set i : ℕ := min ⌊x⌋₊ (G.cyclePeriod d - 1) with hi
  have hi1 : (i : ℝ) ≤ x :=
    le_trans (Nat.cast_le.2 (min_le_left _ _)) (Nat.floor_le h0)
  have hi2 : x ≤ i + 1 := by
    rcases min_choice ⌊x⌋₊ (G.cyclePeriod d - 1) with e | e <;> rw [hi, e]
    · exact (Nat.lt_floor_add_one x).le
    · rw [Nat.cast_pred hn]
      linarith
  have hget : (G.cycleWord d).getD i d = G.cycleDart d i := by
    rw [List.getD_eq_getElem _ _ (by rw [length_cycleWord]; omega), cycleDart_natCast]
    simp [cycleWord]
  have hmem : x - i ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have := stripPoint_int_add d i ⟨x - i, hmem⟩ 0
  simp only [Int.cast_natCast, add_sub_cancel] at this
  rw [this, hget, Set.projIcc_of_mem zero_le_one hmem]
  rfl

/-- A homotopy of loops. -/
theorem homotopicWith_loop {Z : Type*} [TopologicalSpace Z] {f f' : C(I, Z)} (K : C(I × I, Z))
    (h0 : ∀ t, K (0, t) = f t) (h1 : ∀ t, K (1, t) = f' t) (hper : ∀ s, K (s, 0) = K (s, 1)) :
    f.HomotopicWith f' (fun k : C(I, Z) => k 0 = k 1) :=
  ⟨{ toContinuousMap := K, map_zero_left := h0, map_one_left := h1, prop' := hper }⟩

/-- The image of a boundary cycle whose high circle winds `k = ±1` times around the half-cylinder
of `d'` is conjugate, up to backtracks, to the cycle of `d'`, run in that direction. -/
theorem WalkMap.IsInducedBy.exists_conj_cycleWord {gb : WalkMap G H}
    {Φ : G.Thickening ≃ₜ H.Thickening} (h : gb.IsInducedBy Φ) {d : G.Dart} {d' : H.Dart}
    {y : ℝ≥0} {E : C(ℝ, ℝ)} {k : ℤ} (hk : k = 1 ∨ k = -1)
    (hE : ∀ x, Φ (G.stripPoint d x y) =
      H.stripPoint d' (E x) (H.height (Φ (G.stripPoint d x y))))
    (hper : ∀ x, E (x + G.cyclePeriod d) = E x + k * H.cyclePeriod d') :
    ∃ w L, (k = 1 ∧ L = H.cycleWord d' ∨ k = -1 ∧ L = H.revWalk (H.cycleWord d')) ∧
      H.IsWalk (gb.base d) w d' ∧
      H.PathEquiv (gb.wordImage (G.cycleWord d)) (w ++ L ++ H.revWalk w) := by
  obtain ⟨F, hF, ⟨hh⟩⟩ := h
  obtain ⟨r, hr, -⟩ := H.exists_retraction
  set n : ℕ := G.cyclePeriod d with hn
  set n' : ℕ := H.cyclePeriod d' with hn'
  have hc := isWalk_cycleWord d
  have hA := gb.isWalk_wordImage hc
  have hwrap : ∀ z : ℝ≥0, G.stripPoint d ((n : ℝ) * ((1 : I) : ℝ)) z =
      G.stripPoint d ((n : ℝ) * ((0 : I) : ℝ)) z := fun z => by
    simpa using stripPoint_add_period d 0 1 z
  -- the image of the cycle is the composite, at some speed
  obtain ⟨ρ, hρc, hρ0, hρzero, hρend, hρ⟩ := WalkMap.exists_speed hF hc
  obtain ⟨S, hS⟩ := exists_slide hA
    ⟨fun t => ((gb.wordImage (G.cycleWord d)).length : ℝ) * (t : ℝ), by fun_prop⟩
    ⟨fun t => ρ ((G.cycleWord d).length * (t : ℝ)), hρc.comp (by fun_prop)⟩
  have hAB : hA.toMap.HomotopicWith (F.comp hc.toMap) (fun k : C(I, H.Space) => k 0 = k 1) := by
    refine homotopicWith_loop S (fun t => ?_) (fun t => ?_) fun s => ?_
    · rw [hS]
      simp [IsWalk.toMap_apply]
    · rw [hS, ContinuousMap.comp_apply, hc.toMap_apply,
        hρ _ (mul_nonneg (Nat.cast_nonneg _) t.2.1)]
      simp
    · rw [hS, hS]
      simp only [ContinuousMap.coe_mk, Set.Icc.coe_zero, Set.Icc.coe_one, mul_zero, mul_one,
        hρzero, hρend, add_zero]
      rw [hA.pathPoint_of_le le_rfl, hA.pathPoint_of_ge (le_of_eq (by ring))]
  -- the composite is homotopic to the image of the bottom of the strips
  let P : C(I × I, G.Thickening) :=
    ⟨fun st => G.stripPoint d ((n : ℝ) * (st.2 : ℝ)) (Real.toNNReal (st.1 : ℝ) * y),
      (continuous_stripPoint d).comp (f := fun st : I × I =>
        ((n : ℝ) * (st.2 : ℝ), Real.toNNReal (st.1 : ℝ) * y)) (by fun_prop)⟩
  let C₁ : C(I, H.Space) :=
    r.comp (((Φ : C(_, _)).comp P).comp ⟨fun t => (0, t), by fun_prop⟩)
  let D : C(I, H.Space) :=
    r.comp (((Φ : C(_, _)).comp P).comp ⟨fun t => (1, t), by fun_prop⟩)
  have hbot : ∀ t, P (0, t) = G.toThickening (hc.toMap t) := fun t => by
    simp only [P, ContinuousMap.coe_mk, Set.Icc.coe_zero, Real.toNNReal_zero, zero_mul]
    rw [hc.toMap_apply, length_cycleWord, stripPoint_zero_eq d
      (mul_nonneg (Nat.cast_nonneg _) t.2.1) (mul_le_of_le_one_right (Nat.cast_nonneg _) t.2.2)]
  have hBC : (F.comp hc.toMap).HomotopicWith C₁ (fun k : C(I, H.Space) => k 0 = k 1) := by
    refine homotopicWith_loop ((r.comp hh.toContinuousMap).comp
      ((ContinuousMap.id I).prodMap hc.toMap)) (fun t => ?_) (fun t => ?_) fun s => ?_
    · exact (congrArg r (hh.map_zero_left _)).trans (DFunLike.congr_fun hr _)
    · exact (congrArg r (hh.map_one_left _)).trans (congrArg (fun z => r (Φ z)) (hbot t)).symm
    · exact congrArg (fun z => r (hh (s, z))) (hc.toMap_zero.trans hc.toMap_one.symm)
  have hCD : C₁.HomotopicWith D (fun k : C(I, H.Space) => k 0 = k 1) :=
    homotopicWith_loop (r.comp ((Φ : C(_, _)).comp P)) (fun _ => rfl) (fun _ => rfl) fun s =>
      congrArg (fun z => r (Φ z)) (hwrap _).symm
  -- the image of a high circle winds once around the image cycle
  let ht : C(I, ℝ≥0) := H.height.comp (((Φ : C(_, _)).comp P).comp ⟨fun t => (1, t), by fun_prop⟩)
  let Q : C(I × I, H.Thickening) :=
    ⟨fun st => H.stripPoint d'
        ((1 - (st.1 : ℝ)) * E ((n : ℝ) * (st.2 : ℝ)) + (st.1 : ℝ) * ((k * n' : ℝ) * (st.2 : ℝ)))
        (Real.toNNReal (1 - (st.1 : ℝ)) * ht st.2),
      (continuous_stripPoint d').comp (f := fun st : I × I =>
        ((1 - (st.1 : ℝ)) * E ((n : ℝ) * (st.2 : ℝ)) + (st.1 : ℝ) * ((k * n' : ℝ) * (st.2 : ℝ)),
          Real.toNNReal (1 - (st.1 : ℝ)) * ht st.2)) (by fun_prop)⟩
  have hDE : ∀ {f : C(I, H.Space)}, (∀ t, r (Q (1, t)) = f t) →
      D.HomotopicWith f (fun k : C(I, H.Space) => k 0 = k 1) := by
    intro f hf
    refine homotopicWith_loop (r.comp Q) (fun t => ?_) hf fun s => ?_
    · simp only [D, Q, P, ht, ContinuousMap.comp_apply, ContinuousMap.coe_mk, ← hE,
        Set.Icc.coe_zero, Set.Icc.coe_one, sub_zero, one_mul, zero_mul, add_zero,
        Real.toNNReal_one]
    · have hht : ht 1 = ht 0 := congrArg (fun z => H.height (Φ z)) (hwrap _)
      simp only [Q, ContinuousMap.comp_apply, ContinuousMap.coe_mk, hht]
      have := hper 0
      simp only [zero_add, hn, hn'] at this
      rw [← stripPoint_add_period d' _ k]
      congr 2
      simp only [Set.Icc.coe_zero, Set.Icc.coe_one, mul_zero, mul_one, this, hn', hn]
      ring
  have hQ : ∀ t, Q (1, t) = H.stripPoint d' ((k * n' : ℝ) * (t : ℝ)) 0 := fun t => by simp [Q]
  have hchain := (hAB.trans (hBC.trans hCD))
  have hLwalk := isWalk_cycleWord d'
  have conj : ∀ {L : List H.Dart} (hL : H.IsWalk d' L d'),
      (∀ t, r (Q (1, t)) = hL.toMap t) → ∃ w, H.IsWalk (gb.base d) w d' ∧
        H.PathEquiv (gb.wordImage (G.cycleWord d)) (w ++ L ++ H.revWalk w) := by
    intro L hL hf
    obtain ⟨K⟩ := (hchain.trans (hDE hf)).symm
    exact exists_conj_of_freeHomotopy hL hA K.toHomotopy.toContinuousMap K.map_zero_left
      K.map_one_left K.prop
  rcases hk with rfl | rfl
  · obtain ⟨w, hw⟩ := conj hLwalk fun t => by
      rw [hQ, Int.cast_one, one_mul, hLwalk.toMap_apply, length_cycleWord, ← hn',
        stripPoint_zero_eq _ (mul_nonneg (Nat.cast_nonneg _) t.2.1)
          (mul_le_of_le_one_right (Nat.cast_nonneg _) t.2.2)]
      exact DFunLike.congr_fun hr _
    exact ⟨w, _, Or.inl ⟨rfl, rfl⟩, hw⟩
  · obtain ⟨w, hw⟩ := conj hLwalk.revWalk fun t => by
      have h0 : (0 : ℝ) ≤ n' * (1 - (t : ℝ)) :=
        mul_nonneg (Nat.cast_nonneg _) (by linarith [t.2.2])
      rw [hQ, IsWalk.toMap_apply, length_revWalk, length_cycleWord, ← hn',
        ← stripPoint_add_period d' _ 1,
        show ((-1 : ℤ) : ℝ) * (n' : ℝ) * (t : ℝ) + ((1 : ℤ) : ℝ) * (H.cyclePeriod d' : ℝ) =
          n' * (1 - (t : ℝ)) by push_cast [hn']; ring,
        stripPoint_zero_eq _ h0
          (mul_le_of_le_one_right (Nat.cast_nonneg _) (by linarith [t.2.1]))]
      refine (DFunLike.congr_fun hr _).trans ?_
      rw [← hLwalk.pathPoint_revWalk, length_cycleWord, ← hn', ContinuousMap.id_apply]
      congr 1
      ring
    exact ⟨w, _, Or.inr ⟨rfl, rfl⟩, hw⟩

/-- A map induced by a homeomorphism of thickenings permutes the boundary cycles, up to
direction, conjugation and backtracks. -/
theorem WalkMap.IsInducedBy.exists_boundaryPerm {gb : WalkMap G H}
    {Φ : G.Thickening ≃ₜ H.Thickening} (h : gb.IsInducedBy Φ) :
    ∃ π : G.Dart → H.Dart,
      (∀ d e, G.OnCycle d e ↔ H.OnCycle (π d) (π e)) ∧ (∀ d', ∃ d, H.OnCycle (π d) d') ∧
      ∀ d, ∃ w L, (L = H.cycleWord (π d) ∨ L = H.revWalk (H.cycleWord (π d))) ∧
        H.IsWalk (gb.base d) w (π d) ∧
        H.PathEquiv (gb.wordImage (G.cycleWord d)) (w ++ L ++ H.revWalk w) := by
  obtain ⟨π, hπ, hsurj, hend⟩ := exists_endMap Φ
  refine ⟨π, hπ, hsurj, fun d => ?_⟩
  obtain ⟨Y, k, hk, -, hF⟩ := hend d
  obtain ⟨E, hE, hper⟩ := hF (Y + 1) (lt_add_one Y)
  obtain ⟨w, L, hL, hw⟩ := h.exists_conj_cycleWord hk hE hper
  exact ⟨w, L, hL.imp And.right And.right, hw⟩


section Represents

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold (𝓡 2) 1 S] {o : Manifold.Orientation (𝓡 2) S} {f : HomeoMod o (∅ : Set S)}

/-- The blow-up of a representative is induced by a homeomorphism conjugate to one of the class. -/
theorem Represents.exists_isInducedBy {g : FatMap G G} (h : Represents g f)
    {gb : WalkMap G.blowUp G.blowUp} (hw : gb.word = g.blowUpWord) (hb : gb.base = g.blowUpBase) :
    ∃ (θ : G.blowUp.Thickening ≃ₜ S) (φ : homeoGroup o (∅ : Set S)),
      gb.IsInducedBy (θ.trans (φ.1.trans θ.symm)) := by
  obtain ⟨θ, φ, gb', F, -, hw', hb', hF, hh⟩ := h
  have hF' : gb.IsSpaceMap F := fun d t => by
    rw [hF d t]
    simp only [WalkMap.spaceFun, hw, hb, hw', hb']
  refine ⟨θ, φ, F, hF', ?_⟩
  have h2 := (ContinuousMap.Homotopic.refl (θ.symm : C(S, G.blowUp.Thickening))).comp hh
  convert h2 using 1
  · exact ContinuousMap.ext fun z => (θ.symm_apply_apply _).symm
  · rfl

/-- The blow-up of a representative of a mapping class permutes the boundary cycles, up to
direction, conjugation and backtracks. -/
theorem Represents.exists_boundaryPerm {g : FatMap G G} (h : Represents g f)
    {gb : WalkMap G.blowUp G.blowUp} (hw : gb.word = g.blowUpWord) (hb : gb.base = g.blowUpBase) :
    ∃ π : G.blowUp.Dart → G.blowUp.Dart,
      (∀ d e, G.blowUp.OnCycle d e ↔ G.blowUp.OnCycle (π d) (π e)) ∧
      (∀ d', ∃ d, G.blowUp.OnCycle (π d) d') ∧
      ∀ d, ∃ w L, (L = G.blowUp.cycleWord (π d) ∨
          L = G.blowUp.revWalk (G.blowUp.cycleWord (π d))) ∧
        G.blowUp.IsWalk (gb.base d) w (π d) ∧
        G.blowUp.PathEquiv (gb.wordImage (G.blowUp.cycleWord d))
          (w ++ L ++ G.blowUp.revWalk w) := by
  obtain ⟨θ, φ, hi⟩ := h.exists_isInducedBy hw hb
  exact hi.exists_boundaryPerm

end Represents

end FatGraph

end Surface

end
