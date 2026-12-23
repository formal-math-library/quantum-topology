/-
Crossing words of closed curves cut at the edges of an ideal triangulation.
-/
import Canon.Lemmas.Surface.WallCrossing
import Canon.Lemmas.Surface.IdealRealization.BoundaryComponents
import Canon.Lemmas.QuantumTrace.CrossTransverse
import Canon.Lemmas.QuantumTrace.SLn.Tighten.LiftedLoop
import Canon.Lemmas.QuantumTrace.SLn.Classical.RouteValue

/-!
# Crossing words on an ideal triangulation

The edges of an ideal triangulation form a wall system: the collar of an edge consists, in every
face, of the points at which the coordinate vanishing on a side of that edge is smaller than the
other two, and the side function is this coordinate with a sign which differs on the two sides.
So the sides carry letters, opposite on glued sides, such that closed curves cut at the edges
which are freely homotopic have conjugate words of the sides through which they enter the faces.

## Main statements

* `Surface.IdealTriangulation.exists_isWallSystem_edgeSet`: the edges as a wall system.
* `Surface.IdealTriangulation.exists_transport_crossingWord`: the transport of crossings.
* `Surface.IdealTriangulation.exists_isSideLabel_crossingWord`: the labelling.
* `AddCircle.loopHomotopic_of_homotopic`: homotopic closed curves as periodic curves.
-/

open Set Topology unitInterval

noncomputable section

namespace Surface

/-- The points of the triangle nearer to the side `k` than to the other two sides. -/
def sideCone (k : Fin 3) : Set (Fin 3 → ℝ) :=
  {p | p (k + 2) < p k ∧ p (k + 2) < p (k + 1)}

/-- The points near two different sides are different. -/
theorem eq_of_mem_sideCone {p : Fin 3 → ℝ} {k l : Fin 3} (hk : p ∈ sideCone k)
    (hl : p ∈ sideCone l) : k = l := by
  simp only [sideCone, mem_ofPred_eq] at hk hl
  fin_cases k <;> fin_cases l <;> first | rfl | (simp at hk hl; linarith)

/-- A point of a side is near it. -/
theorem mem_sideCone_of_eq_zero {p : Fin 3 → ℝ} (hp : p ∈ idealTriangle) {k : Fin 3}
    (h : p (k + 2) = 0) : p ∈ sideCone k := by
  have hs := idealTriangle_sum hp k
  have h1 : ∀ i, p i ≠ 1 := hp.2
  have h0 : ∀ i, 0 ≤ p i := hp.1.1
  refine ⟨?_, ?_⟩ <;> rw [h]
  · exact lt_of_le_of_ne (h0 k) fun e => h1 (k + 1) (by linarith)
  · exact lt_of_le_of_ne (h0 (k + 1)) fun e => h1 k (by linarith)

/-- The set of points near a side is open. -/
theorem isOpen_sideCone (k : Fin 3) : IsOpen (sideCone k) :=
  (isOpen_lt (continuous_apply (k + 2)) (continuous_apply k)).inter
    (isOpen_lt (continuous_apply (k + 2)) (continuous_apply (k + 1)))

namespace IdealTriangulation

variable {S : Type*} [TopologicalSpace S] {F E : Type*} (lam : IdealTriangulation S F E)

/-- The collar of the edge `e`: the images of the points near a side on `e`. -/
def collar (e : E) : Set S :=
  {x | ∃ g k, ∃ p : idealTriangle, lam.side g k = e ∧ (p : Fin 3 → ℝ) ∈ sideCone k ∧
    lam.faceMap g p = x}

/-- Membership of the collar is seen in any face. -/
theorem faceMap_mem_collar_iff {g : F} {p : idealTriangle} {e : E} :
    lam.faceMap g p ∈ lam.collar e ↔ ∃ k, lam.side g k = e ∧ (p : Fin 3 → ℝ) ∈ sideCone k := by
  refine ⟨?_, fun ⟨k, hk, hp⟩ => ⟨g, k, p, hk, hp, rfl⟩⟩
  rintro ⟨g', k', p', hk', hp', h⟩
  rcases lam.faceMap_eq_faceMap_iff.1 h with ⟨rfl, rfl⟩ | ⟨i, l, -, hil, hi, hl, -, -⟩
  · exact ⟨k', hk', hp'⟩
  · obtain rfl := eq_of_mem_sideCone (mem_sideCone_of_eq_zero p'.2 hi) hp'
    exact ⟨l, hil.symm.trans hk', mem_sideCone_of_eq_zero p.2 hl⟩

open Classical in
/-- The signed coordinate in the collar of the edge `e`, for the sides `pos`. -/
def collarSide (pos : F → Fin 3 → Bool) (e : E) (x : S) : ℝ :=
  let g := (lam.exists_faceMap_eq x).choose
  let p := (lam.exists_faceMap_eq x).choose_spec.choose
  ∑ k, if lam.side g k = e ∧ (p : Fin 3 → ℝ) ∈ sideCone k then
    (if pos g k then (p : Fin 3 → ℝ) (k + 2) else -(p : Fin 3 → ℝ) (k + 2)) else 0

/-- The signed coordinate in any face. -/
theorem collarSide_faceMap (pos : F → Fin 3 → Bool) {g : F} {p : idealTriangle} {k : Fin 3}
    (hp : (p : Fin 3 → ℝ) ∈ sideCone k) :
    lam.collarSide pos (lam.side g k) (lam.faceMap g p) =
      if pos g k then (p : Fin 3 → ℝ) (k + 2) else -(p : Fin 3 → ℝ) (k + 2) := by
  classical
  set g' := (lam.exists_faceMap_eq (lam.faceMap g p)).choose
  set p' := (lam.exists_faceMap_eq (lam.faceMap g p)).choose_spec.choose
  have h : lam.faceMap g' p' = lam.faceMap g p :=
    (lam.exists_faceMap_eq (lam.faceMap g p)).choose_spec.choose_spec
  show (∑ i, if lam.side g' i = lam.side g k ∧ (p' : Fin 3 → ℝ) ∈ sideCone i then
    (if pos g' i then (p' : Fin 3 → ℝ) (i + 2) else -(p' : Fin 3 → ℝ) (i + 2)) else 0) = _
  have hsum : ∀ i, lam.side g' i = lam.side g k → (p' : Fin 3 → ℝ) ∈ sideCone i →
      (∑ j, if lam.side g' j = lam.side g k ∧ (p' : Fin 3 → ℝ) ∈ sideCone j then
        (if pos g' j then (p' : Fin 3 → ℝ) (j + 2) else -(p' : Fin 3 → ℝ) (j + 2)) else 0) =
      if pos g' i then (p' : Fin 3 → ℝ) (i + 2) else -(p' : Fin 3 → ℝ) (i + 2) := fun i h1 h2 => by
    rw [Finset.sum_eq_single i (fun j _ hj => if_neg fun hj' => hj (eq_of_mem_sideCone hj'.2 h2))
      (fun hi => absurd (Finset.mem_univ i) hi), if_pos ⟨h1, h2⟩]
  rcases lam.faceMap_eq_faceMap_iff.1 h with ⟨e1, e2⟩ | ⟨i, l, -, hil, hi, hl, -, -⟩
  · rw [hsum k (by rw [e1]) (by rw [e2]; exact hp), e1, e2]
  · obtain rfl := eq_of_mem_sideCone (mem_sideCone_of_eq_zero p.2 hl) hp
    rw [hsum i hil (mem_sideCone_of_eq_zero p'.2 hi), hi, hl]
    simp

/-- **The edges form a wall system.** -/
theorem exists_isWallSystem_edgeSet (pos : F → Fin 3 → Bool) :
    IsWallSystem lam.edgeSet lam.collar (lam.collarSide pos) := by
  classical
  refine ⟨?_, fun e => ?_, ?_, fun e => ?_, fun e => ?_, fun e x hx => ?_⟩
  · have := lam.finite_edges
    exact isClosed_iUnion_of_finite fun e => lam.isClosed_edgeSet e
  · refine lam.isOpen_iff_faceMap.2 fun g => ?_
    have h : {p : idealTriangle | lam.faceMap g p ∈ lam.collar e} =
        ⋃ k : {k // lam.side g k = e}, Subtype.val ⁻¹' sideCone k.1 := by
      ext p
      simp only [mem_ofPred_eq, faceMap_mem_collar_iff, mem_iUnion, mem_preimage, Subtype.exists,
        exists_prop]
    rw [h]
    exact isOpen_iUnion fun k => (isOpen_sideCone _).preimage continuous_subtype_val
  · intro e e' hne
    refine Set.disjoint_left.2 fun x hx hx' => ?_
    obtain ⟨g, k, p, hk, hp, rfl⟩ := hx
    obtain ⟨k', hk', hp'⟩ := lam.faceMap_mem_collar_iff.1 hx'
    obtain rfl := eq_of_mem_sideCone hp hp'
    exact hne (hk.symm.trans hk')
  · rintro x ⟨g, k, p, hk, hp, rfl⟩
    exact ⟨g, k, p, hk, mem_sideCone_of_eq_zero p.2 hp, rfl⟩
  · have hV : IsOpen (lam.collar e) := by
      refine lam.isOpen_iff_faceMap.2 fun g => ?_
      simp only [faceMap_mem_collar_iff]
      have : {p : idealTriangle | ∃ k, lam.side g k = e ∧ (p : Fin 3 → ℝ) ∈ sideCone k} =
          ⋃ k : {k // lam.side g k = e}, Subtype.val ⁻¹' sideCone k.1 := by
        ext p
        simp
      rw [this]
      exact isOpen_iUnion fun k => (isOpen_sideCone _).preimage continuous_subtype_val
    refine (continuousOn_open_iff hV).2 fun U hU => lam.isOpen_iff_faceMap.2 fun g => ?_
    have h : {p : idealTriangle | lam.faceMap g p ∈ lam.collar e ∩ lam.collarSide pos e ⁻¹' U} =
        ⋃ k : {k // lam.side g k = e}, Subtype.val ⁻¹' (sideCone k.1 ∩
          (fun p : Fin 3 → ℝ => if pos g k.1 then p (k.1 + 2) else -p (k.1 + 2)) ⁻¹' U) := by
      ext p
      simp only [mem_ofPred_eq, mem_inter_iff, mem_preimage, faceMap_mem_collar_iff, mem_iUnion,
        Subtype.exists]
      constructor
      · rintro ⟨⟨k, hk, hp⟩, hpU⟩
        subst hk
        rw [collarSide_faceMap lam pos hp] at hpU
        exact ⟨k, rfl, hp, hpU⟩
      · rintro ⟨k, hk, hp, hpU⟩
        subst hk
        rw [collarSide_faceMap lam pos hp]
        exact ⟨⟨k, rfl, hp⟩, hpU⟩
    rw [h]
    refine isOpen_iUnion fun k => IsOpen.preimage continuous_subtype_val ?_
    refine (isOpen_sideCone _).inter (hU.preimage ?_)
    split_ifs
    · exact continuous_apply _
    · exact (continuous_apply _).neg
  · obtain ⟨g, k, p, rfl, hp, rfl⟩ := hx
    rw [collarSide_faceMap lam pos hp]
    constructor
    · intro h0
      exact lam.faceMap_mem_edgeSet (by split_ifs at h0 <;> linarith)
    · intro hmem
      obtain ⟨j, -, hj⟩ := (faceMap_mem_edgeSet_iff (T := lam)).1 hmem
      obtain rfl := eq_of_mem_sideCone (mem_sideCone_of_eq_zero p.2 hj) hp
      simp [hj]

/-- The centre of the triangle. -/
private def triangleCentre : idealTriangle :=
  ⟨fun _ => 1 / 3, ⟨fun _ => by norm_num, by simp⟩, fun _ => by norm_num⟩

/-- **The transport of crossings.**  The sides of an ideal triangulation carry letters, opposite on
glued sides, and there is a path transport with values in the free group on the edges which is
trivial off the edges and whose value on a closed curve cut at the edges is conjugate to the word of
the sides through which the curve enters the faces. -/
theorem exists_transport_crossingWord :
    ∃ (lab : F × Fin 3 → E × Bool) (τ : PathTransport S (FreeGroup E)),
      Skein.SnakePaths.IsSideLabel lam.IsMate lab ∧
      τ.IsPotentialOn (⋃ e, lam.edgeSet e)ᶜ (fun _ => 1) ∧
      ∀ {γ : ℝ → S} {m : ℕ} {t : ℕ → ℝ} {f : ℕ → F} {a b : ℕ → Fin 3}
        {y : ℕ → ℝ → Fin 3 → ℝ} (h : lam.IsLiftedLoop γ m t f a b y),
        IsConj (τ.alongCurve h.continuous 0 1)
          (FreeGroup.mk ((steps m f a b).map fun s => lab (entry s))) := by
  classical
  -- one side of every edge is positive
  choose sec hsec using fun e : E => (by
    obtain ⟨g, k, hk⟩ := lam.side_surjective e
    exact ⟨(g, k), hk⟩ : ∃ q : F × Fin 3, lam.side q.1 q.2 = e)
  set pos : F → Fin 3 → Bool := fun g k => decide ((g, k) = sec (lam.side g k)) with hpos
  set lab : F × Fin 3 → E × Bool := fun q => (lam.side q.1 q.2, pos q.1 q.2) with hlab
  have hopp : ∀ {q q'}, lam.IsMate q q' → pos q'.1 q'.2 = !pos q.1 q.2 := by
    intro q q' hq
    have hqs : q = sec (lam.side q.1 q.2) ∨ q' = sec (lam.side q.1 q.2) := by
      rcases lam.side_le_two q q' (sec (lam.side q.1 q.2)) hq.2 (hq.2.symm.trans (hsec _).symm) with
        h | h | h
      · exact absurd h hq.1
      · exact Or.inr h
      · exact Or.inl h
    simp only [hpos, Prod.mk.eta, ← hq.2]
    rcases hqs with h | h
    · rw [decide_eq_false (fun h' => hq.1 (h.trans h'.symm)), decide_eq_true h]
      rfl
    · rw [decide_eq_true h, decide_eq_false (fun h' => hq.1 (h'.trans h.symm))]
      rfl
  have hside : Skein.SnakePaths.IsSideLabel lam.IsMate lab := by
    refine ⟨fun {p q} hpq => Prod.ext hpq.2.symm (hopp hpq), fun {p p' q q'} hp hp' he => ?_⟩
    obtain ⟨h1, h2⟩ := Prod.ext_iff.1 he
    simp only [hlab, hpos, Prod.mk.eta] at h1 h2
    rw [← h1] at h2
    by_cases h : p = sec (lam.side p.1 p.2)
    · rw [decide_eq_true h, eq_comm, decide_eq_true_eq] at h2
      exact h.trans h2.symm
    · rw [decide_eq_false h, eq_comm, decide_eq_false_iff_not] at h2
      rcases lam.side_le_two p p' (sec (lam.side p.1 p.2)) h1 (h1.symm.trans (hsec _).symm) with
        h' | h' | h'
      · exact h'
      · exact absurd h' h2
      · exact absurd h' h
  -- the transport
  have hW := lam.exists_isWallSystem_edgeSet pos
  obtain ⟨τ, hτK, hτV⟩ := hW.exists_transport
  set g : F × Fin 3 → FreeGroup E := fun q =>
    if pos q.1 q.2 then FreeGroup.of (lam.side q.1 q.2) else 1 with hg
  have hletter : ∀ {q q'}, lam.IsMate q' q → (g q')⁻¹ = FreeGroup.mk [lab q] * (g q)⁻¹ := by
    intro q q' hq
    simp only [hg, hlab, hopp hq, hq.2]
    cases pos q'.1 q'.2
    · rw [← mul_inv_cancel (FreeGroup.of (lam.side q.1 q.2))]
      simp [FreeGroup.of, FreeGroup.invRev]
    · simp [FreeGroup.of, FreeGroup.invRev]
  set T : ∀ f : F, idealTriangle → idealTriangle → FreeGroup E := fun f x z =>
    τ.toFun ((trianglePath x z).map (lam.continuous_faceMap f)) with hT
  have hpath : ∀ (f : F) {x z : idealTriangle} (P : Path x z),
      τ.toFun (P.map (lam.continuous_faceMap f)) = T f x z := fun f x z P =>
    τ.map_homotopic ((homotopic_idealTriangle P _).map (lam.faceC f))
  have hTmul : ∀ (f : F) (x z w : idealTriangle), T f x z * T f z w = T f x w := fun f x z w => by
    rw [← hpath f ((trianglePath x z).trans (trianglePath z w)), Path.map_trans, τ.map_trans]
  have hhalf : ∀ (f : F) (P : idealTriangle) (k : Fin 3), (P : Fin 3 → ℝ) (k + 2) = 0 →
      T f P triangleCentre = g (f, k) := by
    intro f P k hP
    have hcone := mem_sideCone_of_eq_zero P.2 hP
    set M : idealTriangle := trianglePath P triangleCentre ⟨1 / 2, by norm_num, by norm_num⟩
    have hM : ∀ i, (M : Fin 3 → ℝ) i = (P : Fin 3 → ℝ) i / 2 + 1 / 6 := fun i => by
      show (1 - (1 / 2 : ℝ)) * (P : Fin 3 → ℝ) i + (1 / 2) * (1 / 3) = _
      ring
    rw [← hTmul f P M triangleCentre]
    have h1 : T f P M = g (f, k) := by
      have hin : ∀ s : I, (trianglePath P M s : Fin 3 → ℝ) ∈ sideCone k := fun s => by
        have hs0 : (0 : ℝ) ≤ s := s.2.1
        have hs1 : (s : ℝ) ≤ 1 := s.2.2
        have hval : ∀ i, (trianglePath P M s : Fin 3 → ℝ) i =
            (1 - (s : ℝ) / 2) * (P : Fin 3 → ℝ) i + (s : ℝ) / 6 := fun i => by
          show (1 - (s : ℝ)) * (P : Fin 3 → ℝ) i + (s : ℝ) * (M : Fin 3 → ℝ) i = _
          rw [hM]
          ring
        refine ⟨?_, ?_⟩ <;> rw [hval, hval, hP]
        · nlinarith [hcone.1, hP]
        · nlinarith [hcone.2, hP]
      simp only [hT]
      rw [hτV _ fun s => mem_iUnion.2 ⟨_, f, k, trianglePath P M s, rfl, hin s, rfl⟩,
        hW.wallSide_of_mem ⟨f, k, P, rfl, hcone, rfl⟩,
        hW.wallSide_of_mem ⟨f, k, M, rfl, by simpa using hin 1, rfl⟩,
        collarSide_faceMap lam pos hcone, collarSide_faceMap lam pos (by simpa using hin 1),
        hP, hM, hP]
      simp only [hg]
      cases pos f k <;> simp
    have h2 : T f M triangleCentre = 1 := by
      simp only [hT]
      rw [hτK _ fun s => ?_, inv_one, one_mul]
      rintro hs
      obtain ⟨e, he⟩ := mem_iUnion.1 hs
      refine lam.faceMap_notMem_edgeSet_of_pos (x := trianglePath M triangleCentre s) (fun i => ?_)
        e he
      show 0 < (1 - (s : ℝ)) * (M : Fin 3 → ℝ) i + (s : ℝ) * (1 / 3)
      have := P.2.1.1 i
      have hs0 : (0 : ℝ) ≤ s := s.2.1
      have hs1 : (s : ℝ) ≤ 1 := s.2.2
      rw [hM]
      nlinarith
    rw [h1, h2, mul_one]
  have hside' : ∀ (f : F) (P Q : idealTriangle) (k l : Fin 3), (P : Fin 3 → ℝ) (k + 2) = 0 →
      (Q : Fin 3 → ℝ) (l + 2) = 0 → T f P Q = g (f, k) * (g (f, l))⁻¹ := by
    intro f P Q k l hP hQ
    rw [← hhalf f P k hP, ← hhalf f Q l hQ, eq_mul_inv_iff_mul_eq, hTmul]
  -- the value on a cut curve
  have hval : ∀ {γ : ℝ → S} {m : ℕ} {t : ℕ → ℝ} {f : ℕ → F} {a b : ℕ → Fin 3}
      {y : ℕ → ℝ → Fin 3 → ℝ} (h : lam.IsLiftedLoop γ m t f a b y),
      IsConj (τ.alongCurve h.continuous 0 1)
        (FreeGroup.mk ((steps m f a b).map fun s => lab (entry s))) := by
    intro γ m t f a b y h
    have hseg : ∀ (j : ℕ) (s : I), Path.segment (t j) (t (j + 1)) s ∈ Icc (t j) (t (j + 1)) := by
      intro j s
      rw [← segment_eq_Icc (h.lt j).le, ← Path.range_segment]
      exact ⟨s, rfl⟩
    have hpiece : ∀ j, τ.alongCurve h.continuous (t j) (t (j + 1)) =
        g (f j, a j) * (g (f j, b j))⁻¹ := by
      intro j
      let P : idealTriangle := ⟨y j (t j), (h.lift j _ ⟨le_rfl, (h.lt j).le⟩).1⟩
      let Q : idealTriangle := ⟨y j (t (j + 1)), (h.lift j _ ⟨(h.lt j).le, le_rfl⟩).1⟩
      let η : Path P Q :=
        { toFun := fun s => ⟨y j (Path.segment (t j) (t (j + 1)) s), (h.lift j _ (hseg j s)).1⟩
          continuous_toFun := Continuous.subtype_mk
            ((h.continuousOn j).comp_continuous (Path.segment _ _).continuous (hseg j)) _
          source' := Subtype.ext (by simp [P])
          target' := Subtype.ext (by simp [Q]) }
      rw [← hside' (f j) P Q _ _ (h.start j) (h.stop j), ← hpath (f j) η]
      exact τ.toFun_congr _ _ fun s => ((h.lift j _ (hseg j s)).2).symm
    have hprod : ∀ n, τ.alongCurve h.continuous (t 0) (t n) = g (f 0, a 0) *
        FreeGroup.mk ((List.range n).map fun i => lab (f (i + 1), a (i + 1))) *
          (g (f n, a n))⁻¹ := by
      intro n
      induction n with
      | zero => simp [τ.alongCurve_self, ← FreeGroup.one_eq_mk]
      | succ n ih =>
        rw [← τ.alongCurve_mul h.continuous (t 0) (t n) (t (n + 1)), ih, hpiece,
          hletter (h.mate n), List.range_succ, List.map_append, List.map_singleton,
          ← FreeGroup.mul_mk]
        group
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero h.pos.ne'
    have h1 := hprod (n + 1)
    rw [h.t_m, h.f_m, h.a_m] at h1
    refine (τ.isConj_alongCurve_add_one h.continuous h.periodic 0 (t 0)).trans ?_ |> fun hc => by
      simpa using hc
    rw [h1]
    have h2 : FreeGroup.mk ((List.range (n + 1)).map fun i => lab (f (i + 1), a (i + 1))) =
        FreeGroup.mk ((List.range n).map fun i => lab (f (i + 1), a (i + 1))) *
          FreeGroup.mk [lab (f 0, a 0)] := by
      rw [List.range_succ, List.map_append, List.map_singleton, ← FreeGroup.mul_mk]
      show _ * FreeGroup.mk [lab (f (n + 1), a (n + 1))] = _
      rw [h.f_m, h.a_m]
    have h3 : FreeGroup.mk ((steps (n + 1) f a b).map fun s => lab (entry s)) =
        FreeGroup.mk [lab (f 0, a 0)] *
          FreeGroup.mk ((List.range n).map fun i => lab (f (i + 1), a (i + 1))) := by
      rw [steps, List.range_succ_eq_map, List.map_cons, List.map_cons, List.map_map, List.map_map,
        FreeGroup.mul_mk]
      rfl
    rw [h2, h3]
    exact isConj_iff.2 ⟨FreeGroup.mk [lab (f 0, a 0)] * (g (f 0, a 0))⁻¹, by group⟩
  exact ⟨lab, τ, hside, hτK, hval⟩

/-- **Crossing words.**  The sides of an ideal triangulation carry letters, opposite on glued
sides, such that two closed curves cut at the edges which are freely homotopic have conjugate
words of the sides through which they enter the faces, and the word of one which is freely
homotopic to a constant or to a curve off the edges is trivial. -/
theorem exists_isSideLabel_crossingWord :
    ∃ lab : F × Fin 3 → E × Bool, Skein.SnakePaths.IsSideLabel lam.IsMate lab ∧
      ∀ {γ : ℝ → S} {m : ℕ} {t : ℕ → ℝ} {f : ℕ → F} {a b : ℕ → Fin 3}
        {y : ℕ → ℝ → Fin 3 → ℝ}, lam.IsLiftedLoop γ m t f a b y →
        (∀ {γ' : ℝ → S} {m' : ℕ} {t' : ℕ → ℝ} {f' : ℕ → F} {a' b' : ℕ → Fin 3}
          {y' : ℕ → ℝ → Fin 3 → ℝ}, lam.IsLiftedLoop γ' m' t' f' a' b' y' →
          LoopHomotopic γ γ' →
          IsConj (FreeGroup.mk ((steps m f a b).map fun s => lab (entry s)))
            (FreeGroup.mk ((steps m' f' a' b').map fun s => lab (entry s)))) ∧
        (∀ x : S, LoopHomotopic γ (fun _ => x) →
          FreeGroup.mk ((steps m f a b).map fun s => lab (entry s)) = 1) ∧
        ∀ γ' : ℝ → S, Continuous γ' → (∀ s e, γ' s ∉ lam.edgeSet e) → LoopHomotopic γ γ' →
          FreeGroup.mk ((steps m f a b).map fun s => lab (entry s)) = 1 := by
  obtain ⟨lab, τ, hside, hτK, hval⟩ := lam.exists_transport_crossingWord
  refine ⟨lab, hside, fun {γ m t f a b y} h => ⟨fun h' hh => ?_, fun x hh => ?_,
    fun γ' hγ' hoff hh => ?_⟩⟩
  · exact (hval h).symm.trans ((τ.isConj_alongCurve_of_loopHomotopic _ _ hh).trans (hval h'))
  · refine isConj_one_right.1 (((hval h).symm.trans
      (τ.isConj_alongCurve_of_loopHomotopic _ continuous_const hh)).trans ?_).symm
    rw [show τ.alongCurve (continuous_const (y := x)) 0 1 = 1 from
      (τ.toFun_congr _ (Path.refl x) fun _ => rfl).trans (τ.map_refl x)]
  · refine isConj_one_right.1 (((hval h).symm.trans
      (τ.isConj_alongCurve_of_loopHomotopic _ hγ' hh)).trans ?_).symm
    rw [τ.alongCurve_eq_of_isPotentialOn hγ' hτK fun s _ hs => ?_, inv_one, one_mul]
    obtain ⟨e, he⟩ := mem_iUnion.1 hs
    exact hoff s e he

end IdealTriangulation

end Surface

namespace AddCircle

/-- Homotopic closed curves are freely homotopic as periodic curves. -/
theorem loopHomotopic_of_homotopic {X : Type*} [TopologicalSpace X]
    {α β : C(AddCircle (1 : ℝ), X)} (h : α.Homotopic β) :
    Surface.LoopHomotopic (fun s : ℝ => α (s : AddCircle (1 : ℝ)))
      (fun s : ℝ => β (s : AddCircle (1 : ℝ))) := by
  obtain ⟨H⟩ := h
  refine ⟨fun z => H (Set.projIcc 0 1 zero_le_one z.1, (z.2 : AddCircle (1 : ℝ))), ?_, fun t => ?_,
    fun t => ?_, fun u t => by simp⟩
  · exact H.continuous.comp ((continuous_projIcc.comp continuous_fst).prodMk
      ((AddCircle.continuous_mk' 1).comp continuous_snd))
  · simp [Set.projIcc_left]
  · simp [Set.projIcc_right]

end AddCircle
