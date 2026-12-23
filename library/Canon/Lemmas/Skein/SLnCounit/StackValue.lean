/-
The row of a web lying over another is the sorted stack.
-/
import Canon.Lemmas.Skein.SLnCounit.StackBraid
import Canon.Lemmas.Skein.SLnCounit.StackPresentations
import Canon.Lemmas.Skein.SLnCounit.StackedReadings
import Canon.Lemmas.Skein.SLnCounit.WebRow

/-!
# The stack law

When a web lies over another and their ends are in three bands, a reading of their union splits
into readings of the two, which are stacked.  Pulled apart, the resolved drawing is the
juxtaposition of the two resolved drawings under lanes that sort the end points, so the row of the
union is the sorted stack of the two rows.

## Main results

* `Skein.SLnCounit.sameEntries_readingVal`: the value of a presenting reading and a row.
* `Skein.SLnCounit.isValue_sortedStack`: the stack law.
-/

open CategoryTheory MonoidalCategory Set RibbonGraphB
open scoped Manifold ContDiff

noncomputable section

universe u

namespace Skein.SLnCounit

open SLnSkein SLnTriangle

variable {R : Type u} [CommRing R] {n : ℕ} [NeZero n] (v : Rˣ) {N N' M : Net n}

/-- A point of an end in cube coordinates, with its letter. -/
def cubeEnd (p : (EuclideanHalfSpace 2 × ℝ) × Bool) : (ℝ × ℝ × ℝ) × Bool :=
  (cubeCoord p.1, p.2)

/-- The end point of a reading, with its letter. -/
def readEnd (γ : Reading N) (i : Fin N.ends) : (ℝ × ℝ × ℝ) × Bool :=
  (γ.pos (N.freeEnd i), !(N.freeEnd i).2)

omit [NeZero n] in
/-- **The end word of a presented web lists the end points of the reading.** -/
theorem map_leaves_eq {γ : Reading N} {σ : Fin N.ends → Fin n}
    {W : FramedWeb (𝓡∂ 2) (EuclideanHalfSpace 2) n} (h : γ.Presents σ W)
    {L : Word ((EuclideanHalfSpace 2 × ℝ) × Bool)} (hL : IsEndWord W L) :
    L.leaves.map cubeEnd = List.ofFn (readEnd γ) := by
  obtain ⟨c, e, s, hp, hf, -, -, hN, hr, -⟩ := h
  have : T2Space (EuclideanHalfSpace 2) :=
    inferInstanceAs (T2Space {x : EuclideanSpace ℝ _ // _})
  have hL' : IsEndWord W (Word.ofList (List.ofFn fun i : Fin N.ends =>
      ((endFrame e (N.freeEnd i)).proj, !(N.freeEnd i).2))) := by
    refine ⟨?_, _, _, c, e, hp, hf, fun p d => ?_⟩
    · rw [Word.leaves_ofList]
      exact List.pairwise_ofFn.2 fun _ _ hij => hN.strictMono_height hij
    · rw [Word.leaves_ofList, List.mem_ofFn']
      constructor
      · rintro ⟨i, hi⟩
        obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 hi
        exact ⟨(hN.boundary_iff _).2 ⟨i, rfl⟩, N.freeEnd i, rfl, rfl⟩
      · rintro ⟨hb, x, rfl, rfl⟩
        obtain ⟨i, rfl⟩ := (hN.boundary_iff x).1 hb
        exact ⟨i, rfl⟩
  rw [hL.leaves_eq hL', Word.leaves_ofList, List.map_ofFn]
  exact congrArg List.ofFn (funext fun i => Prod.ext (hr.pos_eq _).symm rfl)

omit [NeZero n] in
/-- The end point of a restricted reading is that of the whole. -/
theorem readEnd_pull (ι : N.Part M) (γ : Reading M) (i : Fin N.ends) :
    readEnd (ι.pull γ) i = readEnd γ (ι.ends i) := by
  rw [readEnd, readEnd, ι.freeEnd_eq]
  rfl

variable {ε : StatedSLnSkein n halfPlaneOrientation R v →ₗ[R] R}

/-- **A row of a web has the entries of the value of a presenting reading.** -/
theorem sameEntries_readingVal
    (hε : ∀ W, ε (StatedSLnSkein.mk halfPlaneOrientation R v W) = webVal v W)
    {U U₁ : FramedWeb (𝓡∂ 2) (EuclideanHalfSpace 2) n} (hf : U₁.frames = U.frames)
    (hv : U₁.vertices = U.vertices) {γ : Reading N} {σ : Fin N.ends → Fin n}
    (h : γ.Presents σ U₁) {L : Word ((EuclideanHalfSpace 2 × ℝ) × Bool)} (hL : IsEndWord U L)
    {G : (⟨.unit⟩ : VectorCat R n v) ⟶ ⟨L.map Prod.snd⟩} (hG : IsValue ε U L G) :
    SameEntries (readingVal v γ) G := by
  obtain ⟨hletters, -, -, hrow⟩ := exists_row (R := R) v h (hL.of_frames_eq hf)
  have h0 : strandCount (∅ : Boundary (VectorCat R n v)).evalObj.word =
      strandCount (⟨.unit⟩ : VectorCat R n v).word := by
    rw [show (∅ : Boundary (VectorCat R n v)) = Boundary.empty from rfl, Boundary.evalObj_empty]
    rfl
  have h1 : strandCount (topBoundary (R := R) v N).evalObj.word =
      strandCount (L.map Prod.snd) := by
    rw [strandCount_eq_length (letter := id) (l := (topBoundary (R := R) v N).evalObj.word.leaves)
      (List.map_id _), strandCount_eq_length (letter := id) (l := (L.map Prod.snd).leaves)
      (List.map_id _), hletters]
  refine ⟨h0, h1, fun a b => ?_⟩
  by_cases ha : a.length = strandCount (⟨.unit⟩ : VectorCat R n v).word
  · by_cases hb : b.length = strandCount (L.map Prod.snd)
    · obtain rfl : a = [] := List.length_eq_zero_iff.1 ha
      obtain ⟨j, rfl⟩ := exists_stateList_eq v (L.map Prod.snd) b hb
      obtain ⟨⟨U', h₁, h₂, h₃⟩, hval⟩ := hrow j
      rw [← hval U' h₁ h₂ h₃, ← hε, hG U' j (h₁.trans hf) (h₂.trans hv) h₃]
      exact (entry_stateList (X := (⟨.unit⟩ : VectorCat R n v)) (Y := ⟨L.map Prod.snd⟩) G
        PUnit.unit j).symm
    · rw [entry_eq_zero_right (readingVal v γ) a (fun e => hb (e.trans h1)),
        entry_eq_zero_right G a hb]
  · rw [entry_eq_zero_left (readingVal v γ) (fun e => ha (e.trans h0)),
      entry_eq_zero_left G ha]

omit [NeZero n] in
/-- Of an end of the upper web and one of the lower, the upper is higher, or both the heights and
the places along the wall are in the order of the bands. -/
theorem height_or_band {A M C A' M' C' : Word ((EuclideanHalfSpace 2 × ℝ) × Bool)} {d d' : ℝ}
    (hs : (Word.tensor (.tensor A A') (.tensor (.tensor M M') (.tensor C C'))).leaves.Pairwise
      fun p q => p.1.2 < q.1.2)
    (hA : ∀ p ∈ A.leaves ++ A'.leaves, p.1.1.1 1 < d)
    (hM : ∀ p ∈ M.leaves ++ M'.leaves, d < p.1.1.1 1 ∧ p.1.1.1 1 < d')
    (hC : ∀ p ∈ C.leaves ++ C'.leaves, d' < p.1.1.1 1) (hdd : d < d') :
    ∀ p ∈ (Word.tensor A' (.tensor M' C')).leaves, ∀ q ∈ (Word.tensor A (.tensor M C)).leaves,
      q.1.2 < p.1.2 ∨ (p.1.2 < q.1.2 ∧ p.1.1.1 1 < q.1.1.1 1) := by
  simp only [Word.leaves, List.pairwise_append, List.mem_append] at hs hA hM hC
  obtain ⟨⟨-, -, hAA⟩, ⟨⟨-, -, hMM⟩, ⟨-, -, hCC⟩, hMC⟩, hAr⟩ := hs
  intro p hp q hq
  simp only [Word.leaves, List.mem_append] at hp hq
  rcases hp with hp | hp | hp <;> rcases hq with hq | hq | hq
  · exact Or.inl (hAA q hq p hp)
  · exact Or.inr ⟨hAr p (.inr hp) q (.inl (.inl hq)),
      lt_trans (hA p (.inr hp)) (hM q (.inl hq)).1⟩
  · exact Or.inr ⟨hAr p (.inr hp) q (.inr (.inl hq)),
      (hA p (.inr hp)).trans (hdd.trans (hC q (.inl hq)))⟩
  · exact Or.inl (hAr q (.inl hq) p (.inl (.inr hp)))
  · exact Or.inl (hMM q hq p hp)
  · exact Or.inr ⟨hMC p (.inr hp) q (.inl hq),
      lt_trans (hM p (.inr hp)).2 (hC q (.inl hq))⟩
  · exact Or.inl (hAr q (.inl hq) p (.inr (.inr hp)))
  · exact Or.inl (hMC q (.inl hq) p (.inr hp))
  · exact Or.inl (hCC q hq p hp)

/-- **The stack law**: the row of a web over another with the ends in three bands is the sorted
stack of their rows. -/
theorem isValue_sortedStack
    (hε : ∀ W, ε (StatedSLnSkein.mk halfPlaneOrientation R v W) = webVal v W)
    (W U U' : FramedWeb (𝓡∂ 2) (EuclideanHalfSpace 2) n)
    (A M C A' M' C' : Word ((EuclideanHalfSpace 2 × ℝ) × Bool)) (d d' : ℝ)
    (G : (⟨.unit⟩ : VectorCat R n v) ⟶
      ⟨(Word.tensor A' (.tensor M' C')).map Prod.snd⟩)
    (G' : (⟨.unit⟩ : VectorCat R n v) ⟶ ⟨(Word.tensor A (.tensor M C)).map Prod.snd⟩)
    (hdd : d < d') (hWf : W.frames = U.frames ∪ U'.frames)
    (hWv : W.vertices = U.vertices ∪ U'.vertices)
    (habove : ∀ z ∈ U.carrier, ∀ z' ∈ U'.carrier, z.1 = z'.1 → z'.2 < z.2)
    (hL' : IsEndWord U' (.tensor A (.tensor M C)))
    (hL : IsEndWord U (.tensor A' (.tensor M' C')))
    (hLW : IsEndWord W (.tensor (.tensor A A') (.tensor (.tensor M M') (.tensor C C'))))
    (hA : ∀ p ∈ A.leaves ++ A'.leaves, p.1.1.1 1 < d)
    (hM : ∀ p ∈ M.leaves ++ M'.leaves, d < p.1.1.1 1 ∧ p.1.1.1 1 < d')
    (hC : ∀ p ∈ C.leaves ++ C'.leaves, d' < p.1.1.1 1)
    (hG' : IsValue ε U' _ G') (hG : IsValue ε U _ G) :
    IsValue ε W (.tensor (.tensor A A') (.tensor (.tensor M M') (.tensor C C')))
      (VectorCat.sortedStack G' G) := by
  obtain ⟨N, N', K, ι, κ, γ, hc, hpW, hpU, hpU', hover, hends⟩ :=
    exists_stacked_presentations hWf hWv habove hL hL' (height_or_band hLW.1 hA hM hC hdd)
  obtain ⟨W₀, hW₀f, hW₀v, hW₀⟩ := hpW fun _ => 0
  obtain ⟨U₀, hU₀f, hU₀v, hU₀⟩ := hpU fun _ => 0
  obtain ⟨U₀', hU₀'f, hU₀'v, hU₀'⟩ := hpU' fun _ => 0
  obtain ⟨D, E, η, δ, r, D', E', η', δ', r', T, T₁, T₂, h, h', hst, hpts, hT, hval, hT₁, hval₁,
    hT₂, hval₂⟩ := hc.exists_isStacked (R := R) v hW₀.isWeb hU₀.isWeb hU₀'.isWeb hover hends
  -- the last stage
  obtain ⟨-, -, -, a₃⟩ := isAdmissible_stage h hst.strictMono hst.slot_mem true
  obtain ⟨-, -, -, b₃⟩ := isAdmissible_stage h' hst.strictMono' hst.slot_mem' false
  have htop : ∀ {L : Net n} (F : Drawing L) (e : ℝ) (x : Fin L.ends → ℝ) (s : Bool),
      (stage₀ F e x).targetPts (R := R) v = (stage₃ F e x s).targetPts v := fun F e x s => by
    refine congrArg range (funext fun i => ?_)
    have h1 : laneTime 1 = 1 := laneTime_eq (by norm_num)
    simp (disch := norm_num) [stage₀, stage₃, stagePlacement, h1, smoothStep_of_ge]
  obtain ⟨T₃, hT₃⟩ := Placement.exists_pair_diagram v h h' a₃ b₃
    (by simpa using hst.apart₂₃ h h' v 1) (B := topBoundary v K) (by rw [hpts, ← htop, ← htop])
  have hstage := hst.presentedVal_stage h h' v (isCentred_topBoundary v K) hpts hT hT₃
  -- the two rows
  have hf : SameEntries
      (show (⟨.unit⟩ : VectorCat R n v) ⊗ ⟨.unit⟩ ⟶
          ((⟨A.map Prod.snd⟩ : VectorCat R n v) ⊗
              ((⟨M.map Prod.snd⟩ : VectorCat R n v) ⊗ ⟨C.map Prod.snd⟩)) ⊗
            ((⟨A'.map Prod.snd⟩ : VectorCat R n v) ⊗
              ((⟨M'.map Prod.snd⟩ : VectorCat R n v) ⊗ ⟨C'.map Prod.snd⟩)) from G' ⊗ₘ G)
      (T₂.presentedVal (VectorCat.isRibbon_twist v) Boundary.isCentred_empty
          (isCentred_topBoundary v N') ⊗ₘ
        T₁.presentedVal (VectorCat.isRibbon_twist v) Boundary.isCentred_empty
          (isCentred_topBoundary v N)) := by
    rw [← hval₁, ← hval₂]
    exact ((sameEntries_readingVal v hε hU₀'f hU₀'v hU₀' hL' hG').tensorHom
      (sameEntries_readingVal v hε hU₀f hU₀v hU₀ hL hG)).symm
  -- the labels
  set φ : Fin (N'.ends + N.ends) → Fin K.ends := Fin.append κ.ends ι.ends
  have hφ : Function.Bijective φ := by
    constructor
    · intro x y he
      induction x using Fin.addCases with
      | left i =>
        induction y using Fin.addCases with
        | left k =>
          simp only [φ, Fin.append_left] at he
          rw [κ.ends.injective he]
        | right k =>
          simp only [φ, Fin.append_left, Fin.append_right] at he
          exact (Set.disjoint_left.1 hc.ends.disjoint ⟨k, rfl⟩ ⟨i, he⟩).elim
      | right i =>
        induction y using Fin.addCases with
        | left k =>
          simp only [φ, Fin.append_left, Fin.append_right] at he
          exact (Set.disjoint_left.1 hc.ends.disjoint ⟨i, rfl⟩ ⟨k, he.symm⟩).elim
        | right k =>
          simp only [φ, Fin.append_right] at he
          rw [ι.ends.injective he]
    · intro l
      have : l ∈ range ι.ends ∪ range κ.ends := by
        rw [show range ι.ends ∪ range κ.ends = Set.univ from hc.ends.sup_eq_top]
        trivial
      rcases this with ⟨i, rfl⟩ | ⟨k, rfl⟩
      · exact ⟨Fin.natAdd _ i, Fin.append_right _ _ i⟩
      · exact ⟨Fin.castAdd _ k, Fin.append_left _ _ k⟩
  set lab : Fin (N'.ends + N.ends) → (ℝ × ℝ × ℝ) × Bool := readEnd γ ∘ φ
  have hlabinj : Function.Injective lab := fun x y he =>
    hφ.1 (hW₀.isWeb.end_order.injective (congrArg (fun p => p.1.1) he))
  set rank : (ℝ × ℝ × ℝ) × Bool → ℝ := Function.extend lab (fun x => (x : ℕ)) 0
  have hrank : ∀ x, rank (lab x) = (x : ℕ) := fun x => hlabinj.extend_apply _ _ x
  have hcard : N'.ends + N.ends = K.ends := by
    simpa using Fintype.card_of_bijective hφ
  set e : Equiv.Perm (Fin (N'.ends + N.ends)) :=
    (finCongr hcard).trans (Equiv.ofBijective φ hφ).symm
  have he : ∀ x, φ (e x) = Fin.cast hcard x := fun x =>
    (Equiv.ofBijective φ hφ).apply_symm_apply _
  have hlanes := realises_stackLanes (R := R) (v := v) (letter := Prod.snd) (rank := rank)
    hst.strictMono hst.strictMono' hst.slot_mem hst.slot_mem' hst.slot_ne lab
    (funext fun x => by
      induction x using Fin.addCases <;>
        simp [lab, φ, readEnd, stackLetters, ι.freeEnd_eq, κ.freeEnd_eq])
    (fun i k => by
      rw [hrank, hrank]
      exact Nat.cast_lt.2 (by simp; omega))
    e (fun x y hxy => by
      have key : ∀ z, Fin.append (slot K.ends ∘ κ.ends) (slot K.ends ∘ ι.ends) z =
          slot K.ends (φ z) := fun z => by
        induction z using Fin.addCases <;> simp [φ]
      simp only [key, he]
      exact strictMono_slot _ (Fin.cast_strictMono hcard hxy))
  have hlow : List.ofFn (fun k => lab (Fin.castAdd N.ends k)) =
      A.leaves.map cubeEnd ++ (M.leaves.map cubeEnd ++ C.leaves.map cubeEnd) := by
    rw [← List.map_append, ← List.map_append]
    refine Eq.trans ?_ (map_leaves_eq hU₀' (hL'.of_frames_eq hU₀'f)).symm
    exact congrArg List.ofFn (funext fun k => by simp [lab, φ, readEnd_pull])
  have hup : List.ofFn (fun i => lab (Fin.natAdd N'.ends i)) =
      A'.leaves.map cubeEnd ++ (M'.leaves.map cubeEnd ++ C'.leaves.map cubeEnd) := by
    rw [← List.map_append, ← List.map_append]
    refine Eq.trans ?_ (map_leaves_eq hU₀ (hL.of_frames_eq hU₀f)).symm
    exact congrArg List.ofFn (funext fun i => by simp [lab, φ, readEnd_pull])
  have hl : List.ofFn lab =
      (A.leaves.map cubeEnd ++ (M.leaves.map cubeEnd ++ C.leaves.map cubeEnd)) ++
        (A'.leaves.map cubeEnd ++ (M'.leaves.map cubeEnd ++ C'.leaves.map cubeEnd)) := by
    rw [← hlow, ← hup, ← List.ofFn_fin_append]
    exact congrArg List.ofFn (Fin.append_castAdd_natAdd).symm
  have hl' : List.ofFn (lab ∘ e) =
      (A.leaves.map cubeEnd ++ A'.leaves.map cubeEnd) ++
        ((M.leaves.map cubeEnd ++ M'.leaves.map cubeEnd) ++
          (C.leaves.map cubeEnd ++ C'.leaves.map cubeEnd)) := by
    simp only [← List.map_append]
    refine Eq.trans ?_ (map_leaves_eq hW₀ (hLW.of_frames_eq hW₀f)).symm
    rw [List.ofFn_congr hcard]
    exact congrArg List.ofFn (funext fun x => by simp [lab, he])
  rw [hl, hl'] at hlanes
  have hex := realises_sortExchange (R := R) v (n := n) (letter := Prod.snd) (rank := rank)
    (A := A.map Prod.snd) (M := M.map Prod.snd) (C := C.map Prod.snd) (A' := A'.map Prod.snd)
    (M' := M'.map Prod.snd) (C' := C'.map Prod.snd) (a := A.leaves.map cubeEnd)
    (m := M.leaves.map cubeEnd) (c := C.leaves.map cubeEnd) (a' := A'.leaves.map cubeEnd)
    (m' := M'.leaves.map cubeEnd) (c' := C'.leaves.map cubeEnd)
    (by rw [List.map_map, leaves_map]; rfl) (by rw [List.map_map, leaves_map]; rfl)
    (by rw [List.map_map, leaves_map]; rfl) (by rw [List.map_map, leaves_map]; rfl)
    (by rw [List.map_map, leaves_map]; rfl) (by rw [List.map_map, leaves_map]; rfl)
    (fun p hp q hq => by
      rw [← hlow, List.mem_ofFn'] at hp
      rw [← hup, List.mem_ofFn'] at hq
      obtain ⟨k, rfl⟩ := hp
      obtain ⟨i, rfl⟩ := hq
      rw [hrank, hrank]
      exact Nat.cast_lt.2 (by simp; omega))
  have hg := hex.sameEntries hlanes (by
    rw [← hl, List.map_ofFn, List.nodup_ofFn]
    exact fun x y he => by simpa [hrank, Fin.val_inj] using he)
  have key : SameEntries (readingVal v γ) (VectorCat.sortedStack G' G) := by
    rw [hval, hstage]
    exact (hst.sameEntries_stage₃ v h h' (isCentred_topBoundary v K)
      (by rw [hpts, ← htop, ← htop]) hT₃ hT₁ hT₂ _ _ hf hg).trans
      (sameEntries_sortedStack G' G)
  intro W₁ j h₁ h₂ h₃
  rw [hε, ((exists_row v hW₀ (hLW.of_frames_eq hW₀f)).2.choose_spec.2 j).2 W₁
    (h₁.trans hW₀f.symm) (h₂.trans hW₀v.symm) h₃, key.2.2]
  exact entry_stateList (X := (⟨.unit⟩ : VectorCat R n v)) _ PUnit.unit j

end Skein.SLnCounit

end
