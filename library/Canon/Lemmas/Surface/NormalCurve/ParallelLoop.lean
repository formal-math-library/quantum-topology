/-
Closed curves parallel to a loop edge of a triangulation of a closed surface.
-/
import Canon.Lemmas.Surface.NormalCurve.ClosedStripHomotopy
import Canon.Lemmas.Surface.NormalCurve.ReverseHomotopy
import Canon.Lemmas.Surface.NormalCurve.Reverse

/-!
# Closed curves parallel to a loop edge

In a triangulation of a closed surface by closed triangles, a side of a triangle whose two ends
are the same vertex is a closed curve of the surface, a *loop edge*.  A cut closed curve of the
complement of the vertices which turns around that vertex in all of its pieces but one, and in
the remaining piece cuts off the corner opposite to the loop edge, runs beside the loop edge.

## Main definitions

* `Surface.PuncturedIdealTriangulation.sideLoop T g k`: the side `k` of the closed triangle `g`
  as a curve of the surface of period `1`, from its first corner to its last.

## Main results

* `Surface.IdealTriangulation.IsCutStructure.loopHomotopic_sideLoop`: a cut closed curve with
  one piece from the side `a` to the side `a + 1` of a triangle, all other pieces turning around
  a corner, is freely homotopic in the closed surface to the side `a + 2` of that triangle, run
  backwards.
* `Surface.IdealTriangulation.IsCutStructure.loopHomotopic_neg_of_side_eq`: two such curves on
  the two sides of the same loop edge are freely homotopic, one of them run backwards.
-/

open Set Topology

namespace Surface

open IdealRealization

/-! ### Points of a side of the closed triangle -/

/-- The points of a side of the triangle at the parameters between `0` and `1` lie in the
closed triangle. -/
theorem sideAt_mem_stdSimplex (k : Fin 3) {u : ℝ} (h0 : 0 ≤ u) (h1 : u ≤ 1) :
    sideAt k u ∈ stdSimplex ℝ (Fin 3) := by
  refine ⟨fun i => ?_, ?_⟩
  · unfold sideAt
    split_ifs <;> linarith
  · fin_cases k <;> simp [sideAt, Fin.sum_univ_three]

/-- The point of the side `k` at the parameter `0` is the corner `k`. -/
theorem sideAt_zero (k : Fin 3) : sideAt k 0 = Pi.single k 1 := by
  funext i
  fin_cases k <;> fin_cases i <;> simp [sideAt]

/-- The point of the side `k` at the parameter `1` is the corner `k + 1`. -/
theorem sideAt_one (k : Fin 3) : sideAt k 1 = Pi.single (k + 1) 1 := by
  funext i
  fin_cases k <;> fin_cases i <;> simp [sideAt]

/-- The point of a side depends continuously on the parameter. -/
theorem continuous_sideAt (k : Fin 3) : Continuous (sideAt k) := by
  refine continuous_pi fun i => ?_
  unfold sideAt
  split_ifs <;> fun_prop

/-- The points of two sides at the parameters `u` and `1 - u` correspond. -/
theorem isSideFlip_sideAt (k l : Fin 3) (u : ℝ) : IsSideFlip k l (sideAt k u) (sideAt l (1 - u)) :=
  ⟨sideAt_add_two k u, sideAt_add_two l _, by rw [sideAt_self, sideAt_add_one]; ring,
    by rw [sideAt_self, sideAt_add_one]⟩

namespace PuncturedIdealTriangulation

variable {S : Type*} [TopologicalSpace S] {V : Set S} {F E : Type*}

/-- The side `k` of the closed triangle `g` as a curve of the surface of period `1`: during
each period it runs along the side from the corner `k` to the corner `k + 1`.  It is a closed
curve when the two corners are the same point of the surface. -/
noncomputable def sideLoop (T : PuncturedIdealTriangulation S V F E) (g : F) (k : Fin 3)
    (s : ℝ) : S :=
  T.faceMap g ⟨sideAt k (Int.fract s),
    sideAt_mem_stdSimplex k (Int.fract_nonneg s) (Int.fract_lt_one s).le⟩

/-- The side curve has period `1`. -/
theorem sideLoop_add_one (T : PuncturedIdealTriangulation S V F E) (g : F) (k : Fin 3) (s : ℝ) :
    T.sideLoop g k (s + 1) = T.sideLoop g k s := by
  unfold sideLoop
  exact T.faceMap_congr rfl (by rw [Int.fract_add_one]) _ _

/-- The side curve at a time between `0` and `1`, the time `1` excluded. -/
theorem sideLoop_of_mem_Ico (T : PuncturedIdealTriangulation S V F E) (g : F) (k : Fin 3)
    {s : ℝ} (hs : s ∈ Ico (0 : ℝ) 1) :
    T.sideLoop g k s = T.faceMap g ⟨sideAt k s, sideAt_mem_stdSimplex k hs.1 hs.2.le⟩ := by
  unfold sideLoop
  exact T.faceMap_congr rfl (by rw [Int.fract_eq_self.2 hs]) _ _

/-- The side curve run backwards, at a time between `0` and `1`, the time `0` excluded. -/
theorem sideLoop_neg_of_mem_Ioc (T : PuncturedIdealTriangulation S V F E) (g : F) (k : Fin 3)
    {s : ℝ} (hs : s ∈ Ioc (0 : ℝ) 1) :
    T.sideLoop g k (-s) = T.faceMap g ⟨sideAt k (1 - s),
      sideAt_mem_stdSimplex k (by linarith [hs.2]) (by linarith [hs.1])⟩ := by
  have e : -s = (1 - s) + ((-1 : ℤ) : ℝ) := by push_cast; ring
  unfold sideLoop
  refine T.faceMap_congr rfl ?_ _ _
  rw [e, Int.fract_add_intCast, Int.fract_eq_self.2 ⟨by linarith [hs.2], by linarith [hs.1]⟩]

/-- **The two sides of an edge, as curves.**  Two different sides with the same label, the
second of which has its two ends at the same point of the surface, are the same curve, run in
opposite directions. -/
theorem sideLoop_eq_sideLoop_neg (T : PuncturedIdealTriangulation S V F E) {g g' : F}
    {k l : Fin 3} (hne : (g, k) ≠ (g', l)) (hside : T.side g k = T.side g' l)
    (hl : T.faceMap g' (triangleCorner l) = T.faceMap g' (triangleCorner (l + 1))) (s : ℝ) :
    T.sideLoop g k s = T.sideLoop g' l (-s) := by
  have hper : ∀ (n : ℤ) (x : ℝ), T.sideLoop g' l (x + n) = T.sideLoop g' l x := by
    intro n x
    unfold sideLoop
    exact T.faceMap_congr rfl (by rw [Int.fract_add_intCast]) _ _
  have e : -s = -Int.fract s + ((-⌊s⌋ : ℤ) : ℝ) := by
    push_cast
    linarith [Int.floor_add_fract s]
  rw [e, hper]
  rcases eq_or_lt_of_le (Int.fract_nonneg s) with h0 | h0
  · -- an integer time: the two curves are at the ends of the sides
    unfold sideLoop
    have e0 : T.faceMap g ⟨sideAt k (Int.fract s),
        sideAt_mem_stdSimplex k (Int.fract_nonneg s) (Int.fract_lt_one s).le⟩ =
        T.faceMap g ⟨sideAt k 0, sideAt_mem_stdSimplex k le_rfl zero_le_one⟩ :=
      T.faceMap_congr rfl (by rw [← h0]) _ _
    have e1 : T.faceMap g ⟨sideAt k 0, sideAt_mem_stdSimplex k le_rfl zero_le_one⟩ =
        T.faceMap g' ⟨sideAt l (1 - 0), sideAt_mem_stdSimplex l (by norm_num) (by norm_num)⟩ :=
      T.faceMap_eq_of_isSideFlip hne hside (isSideFlip_sideAt k l 0) _ _
    have e2 : T.faceMap g' ⟨sideAt l (1 - 0),
        sideAt_mem_stdSimplex l (by norm_num) (by norm_num)⟩ =
        T.faceMap g' (triangleCorner (l + 1)) :=
      T.faceMap_congr rfl (by rw [sub_zero, sideAt_one]) _ _
    have e3 : T.faceMap g' (triangleCorner l) =
        T.faceMap g' ⟨sideAt l (Int.fract (-Int.fract s)),
          sideAt_mem_stdSimplex l (Int.fract_nonneg _) (Int.fract_lt_one _).le⟩ :=
      T.faceMap_congr rfl (by rw [← h0, neg_zero, Int.fract_zero, sideAt_zero]) _ _
    exact e0.trans (e1.trans (e2.trans (hl.symm.trans e3)))
  · have hmem : Int.fract s ∈ Ioc (0 : ℝ) 1 := ⟨h0, (Int.fract_lt_one s).le⟩
    rw [T.sideLoop_neg_of_mem_Ioc g' l hmem]
    unfold sideLoop
    exact T.faceMap_eq_of_isSideFlip hne hside (isSideFlip_sideAt k l _) _ _

end PuncturedIdealTriangulation

namespace IdealTriangulation

variable {S : Type*} [TopologicalSpace S] {V : Set S} {F E : Type*}
  {T : PuncturedIdealTriangulation S V F E} {S' : Type*} [TopologicalSpace S']
  {lam : IdealTriangulation S' F E} {ι : S' → S} {δ δ' : ℝ → S'} {m m' : ℕ} {t t' : ℤ → ℝ}
  {f f' : ℤ → F} {a b a' b' : ℤ → Fin 3} {y y' : ℤ → ℝ → Fin 3 → ℝ}

/-- Along a cut closed curve whose piece `0` runs from the side `a 0` to the side `a 0 + 1` of
its triangle and whose following pieces turn around a corner, the corners around which the
pieces `1, …, i` turn are the same point of the closed surface: the corner `a 0 + 2` of the
triangle of the piece `0`. -/
theorem IsCutStructure.faceMap_triangleCorner_eq_of_turns (hside : lam.side = T.side)
    (h : lam.IsCutStructure δ m t f a b y) (h₀ : b 0 = a 0 + 1)
    (hc : ∀ i : ℕ, 0 < i → i < m → b i = a i + 2) {i : ℕ} (h1 : 0 < i) (hi : i ≤ m) :
    T.faceMap (f i) (triangleCorner (a i)) = T.faceMap (f 0) (triangleCorner (a 0 + 2)) := by
  have hs : ∀ j, T.side (f j) (b j) = T.side (f (j + 1)) (a (j + 1)) := fun j => by
    rw [← hside]
    exact h.side_eq j
  induction i, h1 using Nat.le_induction with
  | base =>
    have e := T.faceMap_triangleCorner_eq_of_side (h.side_ne 0) (hs 0)
    rw [h₀, add_assoc, show (1 : Fin 3) + 1 = 2 from rfl, zero_add] at e
    rw [Nat.cast_one]
    exact e.symm
  | succ i hi' ih =>
    have e := T.faceMap_triangleCorner_eq_of_side (h.side_ne i) (hs i)
    rw [hc i hi' (by omega), add_assoc, show (2 : Fin 3) + 1 = 0 from rfl, add_zero] at e
    rw [Nat.cast_succ, ← e]
    exact ih (by omega)

/-- **A closed curve beside a loop edge, from its first piece.**  A cut closed curve of the
complement of the vertices whose piece `0` runs from the side `a 0` to the side `a 0 + 1` of
its triangle, while every other piece turns around a corner, is freely homotopic in the closed
surface to the side `a 0 + 2` of that triangle, run backwards: the pieces which turn around a
corner are pulled into the corner, and the piece `0` onto the side. -/
theorem IsCutStructure.loopHomotopic_sideLoop_zero (hside : lam.side = T.side)
    (hface : ∀ (g : F) (x : idealTriangle), ι (lam.faceMap g x) = T.faceMap g (toSimplex x))
    (h : lam.IsCutStructure δ m t f a b y) (h₀ : b 0 = a 0 + 1)
    (hc : ∀ i : ℕ, 0 < i → i < m → b i = a i + 2) :
    LoopHomotopic (fun s => ι (δ s)) fun s => T.sideLoop (f 0) (a 0 + 2) (-s) := by
  have hs : ∀ j, T.side (f j) (b j) = T.side (f (j + 1)) (a (j + 1)) := fun j => by
    rw [← hside]
    exact h.side_eq j
  have hchain : ∀ i : ℕ, 0 < i → i ≤ m →
      T.faceMap (f i) (triangleCorner (a i)) = T.faceMap (f 0) (triangleCorner (a 0 + 2)) :=
    fun i h1 hi => h.faceMap_triangleCorner_eq_of_turns hside h₀ hc h1 hi
  have hfm : f m = f 0 := by simpa using h.f_add 0
  have ham : a m = a 0 := by simpa using h.a_add 0
  have hclosed : T.faceMap (f 0) (triangleCorner (a 0)) =
      T.faceMap (f 0) (triangleCorner (a 0 + 2)) := by
    have e := hchain m h.pos le_rfl
    rwa [hfm, ham] at e
  have hk1 : a 0 + 2 + 1 = a 0 := by
    rw [add_assoc, show (2 : Fin 3) + 1 = 0 from rfl, add_zero]
  -- the window of the curve
  have hδ := (h.isPiecewiseLift hface).isWindowLift
  -- the window of the side: the first piece runs along the side, the others stay at its end
  have hE : T.IsWindowLift (fun s => T.sideLoop (f 0) (a 0 + 2) (-s)) m
      (fun i => if i = 0 then 0 else 1) (fun i => f i)
      (fun i s => if i = 0 then sideAt (a 0 + 2) (1 - s) else Pi.single (a i) 1) :=
    { pos := h.pos
      periodic := fun s => by
        have e : -(s + 1) + 1 = -s := by ring
        change T.sideLoop (f 0) (a 0 + 2) (-(s + 1)) = T.sideLoop (f 0) (a 0 + 2) (-s)
        rw [← T.sideLoop_add_one (f 0) (a 0 + 2) (-(s + 1)), e]
      le_succ := fun i _ => by
        simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, if_false]
        split_ifs <;> norm_num
      w_m := by simp [h.pos.ne']
      f_m := hfm
      y_m := by
        simp only [h.pos.ne', if_false, if_true, sub_zero]
        rw [ham, sideAt_one, hk1]
      continuousOn := fun i _ => by
        by_cases hi0 : i = 0
        · simp only [hi0, if_true]
          exact ((continuous_sideAt (a 0 + 2)).comp (by fun_prop)).continuousOn
        · simp only [hi0, if_false]
          exact continuousOn_const
      lift := fun i hi s hs => by
        by_cases hi0 : i = 0
        · subst hi0
          simp only [if_true, zero_add, one_ne_zero, if_false] at hs ⊢
          refine ⟨sideAt_mem_stdSimplex _ (by linarith [hs.2]) (by linarith [hs.1]), ?_⟩
          rcases eq_or_lt_of_le hs.1 with h0 | h0
          · subst h0
            rw [neg_zero, T.sideLoop_of_mem_Ico (f 0) (a 0 + 2) ⟨le_rfl, zero_lt_one⟩]
            have e1 : T.faceMap (f ((0 : ℕ) : ℤ)) ⟨sideAt (a 0 + 2) (1 - 0),
                sideAt_mem_stdSimplex _ (by norm_num) (by norm_num)⟩ =
                T.faceMap (f 0) (triangleCorner (a 0)) :=
              T.faceMap_congr (by simp) (by rw [sub_zero, sideAt_one, hk1]) _ _
            have e2 : T.faceMap (f 0) (triangleCorner (a 0 + 2)) =
                T.faceMap (f 0) ⟨sideAt (a 0 + 2) 0,
                  sideAt_mem_stdSimplex _ le_rfl zero_le_one⟩ :=
              T.faceMap_congr rfl (by rw [sideAt_zero]) _ _
            exact e1.trans (hclosed.trans e2)
          · rw [T.sideLoop_neg_of_mem_Ioc (f 0) (a 0 + 2) ⟨h0, hs.2⟩]
            exact T.faceMap_congr (by simp) rfl _ _
        · have hi1 : 0 < i := Nat.pos_of_ne_zero hi0
          simp only [hi0, Nat.add_eq_zero_iff, one_ne_zero, and_false, if_false] at hs ⊢
          obtain rfl : s = 1 := le_antisymm hs.2 hs.1
          refine ⟨single_mem_stdSimplex ℝ (a i), ?_⟩
          rw [T.sideLoop_neg_of_mem_Ioc (f 0) (a 0 + 2) ⟨zero_lt_one, le_rfl⟩]
          have e2 : T.faceMap (f 0) (triangleCorner (a 0 + 2)) =
              T.faceMap (f 0) ⟨sideAt (a 0 + 2) (1 - 1),
                sideAt_mem_stdSimplex _ (by norm_num) (by norm_num)⟩ :=
            T.faceMap_congr rfl (by rw [sub_self, sideAt_zero]) _ _
          exact (hchain i hi1 hi.le).trans e2 }
  refine hδ.loopHomotopic hE (fun _ _ => rfl) fun i hi c _ _ h1 h2 => ?_
  -- the junction points of the window of the side are corners
  have e1 : (if i = 0 then sideAt (a 0 + 2) (1 - if i + 1 = 0 then (0 : ℝ) else 1)
      else Pi.single (a i) 1) = Pi.single (b i + 1) 1 := by
    by_cases hi0 : i = 0
    · subst hi0
      simp only [if_true, zero_add, one_ne_zero, if_false, sub_self, Nat.cast_zero]
      rw [sideAt_zero, h₀, add_assoc]
      rfl
    · simp only [hi0, if_false]
      rw [hc i (Nat.pos_of_ne_zero hi0) hi, add_assoc, show (2 : Fin 3) + 1 = 0 from rfl,
        add_zero]
  have e2 : (if i + 1 = 0 then sideAt (a 0 + 2) (1 - if i + 1 = 0 then (0 : ℝ) else 1)
      else Pi.single (a ((i + 1 : ℕ) : ℤ)) 1) = Pi.single (a ((i : ℤ) + 1)) 1 := by
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, if_false, Nat.cast_succ]
  have hfl := (h.isSideFlip_succ (i : ℤ)).combo (isSideFlip_single_succ (b i) (a ((i : ℤ) + 1))) c
  have h1' : (1 - c) • y i (t ((i : ℤ) + 1)) + c • Pi.single (b i + 1) 1 ∈
      stdSimplex ℝ (Fin 3) := by
    rw [← e1]
    exact_mod_cast h1
  have h2' : (1 - c) • y ((i : ℤ) + 1) (t ((i : ℤ) + 1)) + c • Pi.single (a ((i : ℤ) + 1)) 1 ∈
      stdSimplex ℝ (Fin 3) := by
    rw [← e2]
    exact_mod_cast h2
  exact (T.faceMap_congr rfl (by rw [e1]; push_cast; rfl) h1 h1').trans
    ((T.faceMap_eq_of_isSideFlip (h.side_ne i) (hs i) hfl h1' h2').trans
      (T.faceMap_congr (by push_cast; rfl) (by rw [e2]; push_cast; rfl) h2 h2').symm)

/-- **A closed curve beside a loop edge.**  A cut closed curve of the complement of the
vertices one piece of which, the piece `j₀`, runs from the side `a j₀` to the side `a j₀ + 1`
of its triangle, while the other pieces of a period turn around a corner, is freely homotopic
in the closed surface to the side `a j₀ + 2` of that triangle, run backwards. -/
theorem IsCutStructure.loopHomotopic_sideLoop (hside : lam.side = T.side)
    (hface : ∀ (g : F) (x : idealTriangle), ι (lam.faceMap g x) = T.faceMap g (toSimplex x))
    (h : lam.IsCutStructure δ m t f a b y) {j₀ : ℤ} (h₀ : b j₀ = a j₀ + 1)
    (hc : ∀ i : ℕ, 0 < i → i < m → b (j₀ + i) = a (j₀ + i) + 2) :
    LoopHomotopic (fun s => ι (δ s)) fun s => T.sideLoop (f j₀) (a j₀ + 2) (-s) := by
  have key := (h.shift j₀).loopHomotopic_sideLoop_zero hside hface
    (by simpa only [zero_add] using h₀)
    (fun i h1 h2 => by simpa only [add_comm] using hc i h1 h2)
  simpa only [zero_add] using key

/-- The two ends of the side beside which such a curve runs are the same point of the closed
surface: the side is a loop edge. -/
theorem IsCutStructure.faceMap_triangleCorner_add_two_eq (hside : lam.side = T.side)
    (h : lam.IsCutStructure δ m t f a b y) {j₀ : ℤ} (h₀ : b j₀ = a j₀ + 1)
    (hc : ∀ i : ℕ, 0 < i → i < m → b (j₀ + i) = a (j₀ + i) + 2) :
    T.faceMap (f j₀) (triangleCorner (a j₀ + 2)) =
      T.faceMap (f j₀) (triangleCorner (a j₀ + 2 + 1)) := by
  have e := (h.shift j₀).faceMap_triangleCorner_eq_of_turns (T := T) hside
    (by simpa only [zero_add] using h₀)
    (fun i h1 h2 => by simpa only [add_comm] using hc i h1 h2) h.pos le_rfl
  have hfm : f (m + j₀) = f j₀ := by simpa only [add_comm] using h.f_add j₀
  have ham : a (m + j₀) = a j₀ := by simpa only [add_comm] using h.a_add j₀
  simp only [zero_add] at e
  rw [hfm, ham] at e
  rw [← e, add_assoc, show (2 : Fin 3) + 1 = 0 from rfl, add_zero]

/-- **Closed curves on the two sides of a loop edge.**  Two cut closed curves of the complement
of the vertices, each with one piece which runs from a side of its triangle to the next side,
all other pieces turning around a corner, such that the third sides of the two triangles are
the two sides of one edge, are freely homotopic in the closed surface, one of them run
backwards: both are freely homotopic to that edge. -/
theorem IsCutStructure.loopHomotopic_neg_of_side_eq (hside : lam.side = T.side)
    (hface : ∀ (g : F) (x : idealTriangle), ι (lam.faceMap g x) = T.faceMap g (toSimplex x))
    (h : lam.IsCutStructure δ m t f a b y) (h' : lam.IsCutStructure δ' m' t' f' a' b' y')
    {j₀ j₀' : ℤ} (h₀ : b j₀ = a j₀ + 1)
    (hc : ∀ i : ℕ, 0 < i → i < m → b (j₀ + i) = a (j₀ + i) + 2)
    (h₀' : b' j₀' = a' j₀' + 1)
    (hc' : ∀ i : ℕ, 0 < i → i < m' → b' (j₀' + i) = a' (j₀' + i) + 2)
    (hne : (f j₀, a j₀ + 2) ≠ (f' j₀', a' j₀' + 2))
    (hedge : T.side (f j₀) (a j₀ + 2) = T.side (f' j₀') (a' j₀' + 2)) :
    LoopHomotopic (fun s => ι (δ s)) fun s => ι (δ' (-s)) := by
  have H := h.loopHomotopic_sideLoop hside hface h₀ hc
  have H' := h'.loopHomotopic_sideLoop hside hface h₀' hc'
  have hl := h'.faceMap_triangleCorner_add_two_eq hside h₀' hc'
  have e : (fun s => T.sideLoop (f' j₀') (a' j₀' + 2) (-s)) =
      T.sideLoop (f j₀) (a j₀ + 2) :=
    funext fun s => (T.sideLoop_eq_sideLoop_neg hne hedge hl s).symm
  rw [e] at H'
  have H'' := H'.comp_mul (ε := -1) (Or.inr rfl)
  simp only [neg_one_mul] at H''
  exact H.trans H''.symm

end IdealTriangulation

end Surface
