/-
Sliding a strand of a normal curve across a vertex: the free homotopy in the closed surface.
-/
import Canon.Lemmas.Surface.NormalCurve.ClosedStripHomotopy
import Canon.Lemmas.Surface.VertexSlide.CombOld

/-!
# The slide across a vertex is a free homotopy in the closed surface

Let `T` be a triangulation of a closed surface by closed triangles whose corners go to the
punctures.  A closed curve of the punctured surface which runs, near a vertex, through the old
block of a slide (`Surface.slideOld`: it crosses the edge ends `c, σ c, …, σ^m c` at the vertex)
and a closed curve which runs through the new block instead (`Surface.slideNew`: it crosses the
other edge ends at the vertex) and through the same faces and sides elsewhere are freely
homotopic in the closed surface.

Each of the two curves is first *pulled into the vertex*: the pieces of its block are replaced
by the straight path from the point where the curve enters the block to the corner of the first
triangle, constant paths at the corners of the triangles between, and the straight path from
the corner of the last triangle to the point where the curve leaves the block.  The curve is
freely homotopic to the pulled curve, by straight homotopies in the closed triangles which are
glued along the sides, the crossing points of the block moving along their edges into the
vertex.  The two pulled curves run from the entry to the vertex in the same triangle, from the
vertex to the exit in the same triangle, and then through the same triangles: they are freely
homotopic by straight homotopies again.

## Main statements

* `Surface.PuncturedIdealTriangulation.IsWindowLift.exists_pull`: pulling a block of pieces of
  a closed curve into a vertex.
* `Surface.loopHomotopic_of_slide_block`: the free homotopy between a curve through the old
  block of a slide and a curve through the new block.
-/

open Set

noncomputable section

namespace Surface

/-- The cut times of the curve obtained by pulling the pieces `0, …, n - 1` of a closed curve
into a vertex: the pieces `1, …, n - 2` get length zero, at the time `w 1`. -/
def pullTime (n : ℕ) (w : ℕ → ℝ) (i : ℕ) : ℝ :=
  if i = 0 then w 0 else if i < n then w 1 else w i

/-- The paths of the curve obtained by pulling the pieces `0, …, n - 1` of a closed curve into
a vertex: the straight path from the start of the piece `0` to the corner `κ 0`, the constant
paths at the corners `κ i` for the pieces `1, …, n - 2`, the straight path from the corner
`κ (n - 1)` to the end of the piece `n - 1`, and the paths of the other pieces, unchanged. -/
def pullPath (n : ℕ) (w : ℕ → ℝ) (κ : ℕ → Fin 3) (y : ℕ → ℝ → Fin 3 → ℝ) (i : ℕ) (s : ℝ) :
    Fin 3 → ℝ :=
  if i = 0 then
    (1 - (s - w 0) / (w 1 - w 0)) • y 0 (w 0) + ((s - w 0) / (w 1 - w 0)) • Pi.single (κ 0) 1
  else if i + 1 < n then Pi.single (κ i) 1
  else if i + 1 = n then
    (1 - (s - w 1) / (w n - w 1)) • Pi.single (κ i) 1 + ((s - w 1) / (w n - w 1)) • y i (w n)
  else y i s

namespace PuncturedIdealTriangulation

variable {S : Type*} [TopologicalSpace S] {V : Set S} {F E : Type*}
  {T : PuncturedIdealTriangulation S V F E} {γ : ℝ → S} {M : ℕ} {w : ℕ → ℝ}
  {f : ℕ → F} {y : ℕ → ℝ → Fin 3 → ℝ}

/-- **Pulling a block of pieces into a vertex.**  Let a closed curve be cut into pieces in the
closed triangles on one period, and suppose that at each of the junctions between the pieces
`0, …, n - 1` the two junction points lie on two glued sides and correspond under the gluing, as
do the corners `κ i` and `κ (i + 1)` of the two triangles.  Then the curve is freely homotopic
to a curve `β` which runs through the corners instead of crossing these sides, and `β` is cut
into pieces on one period as follows: a piece `0` in the triangle of the old piece `0`, which
ends at the corner `κ 0`; a piece `1` in the triangle of the old piece `n - 1`, which starts at
the corner `κ (n - 1)` and ends where the old piece `n - 1` ends; and the old pieces from `n`
on, unchanged. -/
theorem IsWindowLift.exists_pull (h : T.IsWindowLift γ M w f y) {n : ℕ} (hn : 2 ≤ n)
    (hnM : n ≤ M) (h01 : w 0 < w 1) (h1n : w 1 < w n) (κ : ℕ → Fin 3)
    (hJ : ∀ i, i + 1 < n → ∃ k l, (f i, k) ≠ (f (i + 1), l) ∧
      T.side (f i) k = T.side (f (i + 1)) l ∧
      IsSideFlip k l (y i (w (i + 1))) (y (i + 1) (w (i + 1))) ∧
      IsSideFlip k l (Pi.single (κ i) 1) (Pi.single (κ (i + 1)) 1)) :
    ∃ (β : ℝ → S) (w₂ : ℕ → ℝ) (f₂ : ℕ → F) (y₂ : ℕ → ℝ → Fin 3 → ℝ),
      LoopHomotopic γ β ∧ T.IsWindowLift β (M - n + 2) w₂ f₂ y₂ ∧ f₂ 0 = f 0 ∧
      (∀ k, f₂ (k + 1) = f (n - 1 + k)) ∧ y₂ 0 (w₂ 1) = Pi.single (κ 0) 1 ∧
      y₂ 1 (w₂ 1) = Pi.single (κ (n - 1)) 1 ∧
      (∀ k, y₂ (k + 1) (w₂ (k + 2)) = y (n - 1 + k) (w (n + k))) ∧
      ∀ k, y₂ (k + 2) (w₂ (k + 2)) = y (n + k) (w (n + k)) := by
  have hd0 : w 1 - w 0 ≠ 0 := (sub_pos.2 h01).ne'
  have hd1 : w n - w 1 ≠ 0 := (sub_pos.2 h1n).ne'
  -- the cut times of the pulled curve
  have A0 : pullTime n w 0 = w 0 := if_pos rfl
  have A1 : ∀ i, 0 < i → i < n → pullTime n w i = w 1 := fun i h0 hi => by
    rw [pullTime, if_neg (by omega), if_pos hi]
  have A2 : ∀ i, n ≤ i → pullTime n w i = w i := fun i hi => by
    rw [pullTime, if_neg (by omega), if_neg (by omega)]
  -- the paths of the pulled curve
  have Y0 : ∀ s, pullPath n w κ y 0 s = (1 - (s - w 0) / (w 1 - w 0)) • y 0 (w 0) +
      ((s - w 0) / (w 1 - w 0)) • Pi.single (κ 0) 1 := fun s => if_pos rfl
  have Y1 : ∀ i, 0 < i → i + 1 < n → ∀ s, pullPath n w κ y i s = Pi.single (κ i) 1 :=
    fun i h0 hi s => by rw [pullPath, if_neg (by omega), if_pos hi]
  have Y2 : ∀ i, i + 1 = n → ∀ s, pullPath n w κ y i s =
      (1 - (s - w 1) / (w n - w 1)) • Pi.single (κ i) 1 +
        ((s - w 1) / (w n - w 1)) • y i (w n) := fun i hi s => by
    rw [pullPath, if_neg (by omega), if_neg (by omega), if_pos hi]
  have Y3 : ∀ i, n ≤ i → ∀ s, pullPath n w κ y i s = y i s := fun i hi s => by
    rw [pullPath, if_neg (by omega), if_neg (by omega), if_neg (by omega)]
  -- the junction points of the pulled curve
  have Eend : ∀ i, i + 1 < n →
      pullPath n w κ y i (pullTime n w (i + 1)) = Pi.single (κ i) 1 := fun i hi => by
    rcases Nat.eq_zero_or_pos i with rfl | h0
    · rw [Y0, A1 1 one_pos hi, div_self hd0]
      simp
    · exact Y1 i h0 hi _
  have Estart : ∀ i, i + 1 < n →
      pullPath n w κ y (i + 1) (pullTime n w (i + 1)) = Pi.single (κ (i + 1)) 1 := fun i hi => by
    rcases Nat.lt_or_ge (i + 1 + 1) n with h2 | h2
    · exact Y1 (i + 1) (by omega) h2 _
    · rw [Y2 (i + 1) (by omega), A1 (i + 1) (by omega) hi, sub_self, zero_div]
      simp
  have Eend' : ∀ i, n ≤ i + 1 →
      pullPath n w κ y i (pullTime n w (i + 1)) = y i (w (i + 1)) := fun i hi => by
    rw [A2 (i + 1) hi]
    rcases Nat.lt_or_ge i n with h2 | h2
    · obtain rfl : i + 1 = n := by omega
      rw [Y2 i rfl, div_self hd1]
      simp
    · exact Y3 i h2 _
  have Estart' : ∀ i, n ≤ i + 1 →
      pullPath n w κ y (i + 1) (pullTime n w (i + 1)) = y (i + 1) (w (i + 1)) := fun i hi => by
    rw [A2 (i + 1) hi, Y3 (i + 1) hi]
  have hy0 : y 0 (w 0) ∈ stdSimplex ℝ (Fin 3) :=
    (h.lift 0 h.pos (w 0) ⟨le_rfl, h.le_succ 0 h.pos⟩).1
  -- the pulled curve
  obtain ⟨β, hβ⟩ : ∃ β : ℝ → S, T.IsWindowLift β M (pullTime n w) f (pullPath n w κ y) := by
    refine T.exists_isWindowLift h.pos (fun i hi => ?_) ?_ h.f_m ?_ (fun i hi => ?_)
      (fun i hi s hs => ?_) fun i hi h1 h2 => ?_
    · rcases Nat.eq_zero_or_pos i with rfl | h0
      · rw [A0, A1 1 one_pos (by omega)]
        exact h01.le
      · rcases Nat.lt_or_ge (i + 1) n with h2 | h2
        · rw [A1 i h0 (by omega), A1 (i + 1) (by omega) h2]
        · rcases Nat.lt_or_ge i n with h3 | h3
          · obtain rfl : i + 1 = n := by omega
            rw [A1 i h0 h3, A2 (i + 1) le_rfl]
            exact h1n.le
          · rw [A2 i h3, A2 (i + 1) (by omega)]
            exact h.le_succ i hi
    · rw [A2 M hnM, A0, h.w_m]
    · rw [A2 M hnM, Y3 M hnM, h.y_m, A0, Y0, sub_self, zero_div]
      simp
    · rcases Nat.eq_zero_or_pos i with rfl | h0
      · have hc : Continuous fun s : ℝ => (1 - (s - w 0) / (w 1 - w 0)) • y 0 (w 0) +
            ((s - w 0) / (w 1 - w 0)) • (Pi.single (κ 0) 1 : Fin 3 → ℝ) := by fun_prop
        exact (hc.congr fun s => (Y0 s).symm).continuousOn
      · rcases Nat.lt_or_ge (i + 1) n with h2 | h2
        · exact (continuous_const.congr fun s => (Y1 i h0 h2 s).symm).continuousOn
        · rcases Nat.lt_or_ge i n with h3 | h3
          · have hc : Continuous fun s : ℝ => (1 - (s - w 1) / (w n - w 1)) •
                (Pi.single (κ i) 1 : Fin 3 → ℝ) + ((s - w 1) / (w n - w 1)) • y i (w n) := by
              fun_prop
            exact (hc.congr fun s => (Y2 i (by omega) s).symm).continuousOn
          · rw [A2 i h3, A2 (i + 1) (by omega)]
            exact (h.continuousOn i hi).congr fun s _ => Y3 i h3 s
    · rcases Nat.eq_zero_or_pos i with rfl | h0
      · rw [A0, A1 1 one_pos (by omega)] at hs
        rw [Y0]
        exact convex_stdSimplex ℝ (Fin 3) hy0 (single_mem_stdSimplex ℝ (κ 0))
          (sub_nonneg.2 ((div_le_one (sub_pos.2 h01)).2 (by linarith [hs.2])))
          (div_nonneg (by linarith [hs.1]) (sub_pos.2 h01).le) (by ring)
      · rcases Nat.lt_or_ge (i + 1) n with h2 | h2
        · rw [Y1 i h0 h2]
          exact single_mem_stdSimplex ℝ (κ i)
        · rcases Nat.lt_or_ge i n with h3 | h3
          · obtain rfl : i + 1 = n := by omega
            rw [A1 i h0 h3, A2 (i + 1) le_rfl] at hs
            rw [Y2 i rfl]
            exact convex_stdSimplex ℝ (Fin 3) (single_mem_stdSimplex ℝ (κ i))
              (h.lift i hi (w (i + 1)) ⟨h.le_succ i hi, le_rfl⟩).1
              (sub_nonneg.2 ((div_le_one (sub_pos.2 h1n)).2 (by linarith [hs.2])))
              (div_nonneg (by linarith [hs.1]) (sub_pos.2 h1n).le) (by ring)
          · rw [A2 i h3, A2 (i + 1) (by omega)] at hs
            rw [Y3 i h3]
            exact (h.lift i hi s hs).1
    · rcases Nat.lt_or_ge (i + 1) n with h3 | h3
      · obtain ⟨k, l, hne, hside, -, hfl⟩ := hJ i h3
        exact (T.faceMap_congr rfl (Eend i h3) h1 (single_mem_stdSimplex ℝ _)).trans
          ((T.faceMap_eq_of_isSideFlip hne hside hfl _ _).trans
            (T.faceMap_congr rfl (Estart i h3) h2 (single_mem_stdSimplex ℝ _)).symm)
      · exact (T.faceMap_congr rfl (Eend' i h3) h1 (Eend' i h3 ▸ h1)).trans
          ((h.faceMap_succ hi _ _).trans
            (T.faceMap_congr rfl (Estart' i h3) h2 (Estart' i h3 ▸ h2)).symm)
  -- the homotopy
  have hhom : LoopHomotopic γ β := by
    refine h.loopHomotopic hβ (fun i _ => rfl) fun i hi c _ _ h1 h2 => ?_
    rcases Nat.lt_or_ge (i + 1) n with h3 | h3
    · obtain ⟨k, l, hne, hside, hfl, hfl'⟩ := hJ i h3
      rw [← Eend i h3, ← Estart i h3] at hfl'
      exact T.faceMap_eq_of_isSideFlip hne hside (hfl.combo hfl' c) h1 h2
    · have e1 : (1 - c) • y i (w (i + 1)) + c • pullPath n w κ y i (pullTime n w (i + 1)) =
          y i (w (i + 1)) := by
        rw [Eend' i h3]
        exact Convex.combo_self (by ring) _
      have e2 : (1 - c) • y (i + 1) (w (i + 1)) +
          c • pullPath n w κ y (i + 1) (pullTime n w (i + 1)) = y (i + 1) (w (i + 1)) := by
        rw [Estart' i h3]
        exact Convex.combo_self (by ring) _
      exact (T.faceMap_congr rfl e1 h1 (e1 ▸ h1)).trans
        ((h.faceMap_succ hi _ _).trans (T.faceMap_congr rfl e2 h2 (e2 ▸ h2)).symm)
  -- the pieces of the pulled curve which have positive length
  have hι : ∀ i, i < M - n + 2 → (if i = 0 then 0 else n - 2 + i) < M ∧
      pullTime n w (if i + 1 = 0 then 0 else n - 2 + (i + 1)) =
        pullTime n w ((if i = 0 then 0 else n - 2 + i) + 1) := by
    intro i hi
    rcases Nat.eq_zero_or_pos i with rfl | h0
    · refine ⟨by simpa using h.pos, ?_⟩
      rw [if_neg (by omega), if_pos rfl, A1 (n - 2 + (0 + 1)) (by omega) (by omega),
        A1 (0 + 1) one_pos (by omega)]
    · rw [if_neg (by omega), if_neg (by omega)]
      exact ⟨by omega, rfl⟩
  have hβ₂ : T.IsWindowLift β (M - n + 2) (fun i => pullTime n w (if i = 0 then 0 else n - 2 + i))
      (fun i => f (if i = 0 then 0 else n - 2 + i))
      fun i => pullPath n w κ y (if i = 0 then 0 else n - 2 + i) := by
    have eM : (if M - n + 2 = 0 then 0 else n - 2 + (M - n + 2)) = M := by
      rw [if_neg (by omega)]
      omega
    refine ⟨by omega, hβ.periodic, fun i hi => ?_, ?_, ?_, ?_, fun i hi => ?_,
      fun i hi s hs => ?_⟩
    · rw [(hι i hi).2]
      exact hβ.le_succ _ (hι i hi).1
    · rw [eM, if_pos rfl]
      exact hβ.w_m
    · rw [eM, if_pos rfl]
      exact hβ.f_m
    · rw [eM, if_pos rfl]
      exact hβ.y_m
    · rw [(hι i hi).2]
      exact hβ.continuousOn _ (hι i hi).1
    · change s ∈ Icc (pullTime n w _) (pullTime n w _) at hs
      rw [(hι i hi).2] at hs
      exact hβ.lift _ (hι i hi).1 s hs
  refine ⟨β, _, _, _, hhom, hβ₂, rfl, fun k => ?_, ?_, ?_, fun k => ?_, fun k => ?_⟩
  · rw [if_neg (by omega)]
    congr 1
    omega
  · rw [if_pos rfl, if_neg (by omega), A1 (n - 2 + 1) (by omega) (by omega), Y0, div_self hd0]
    simp
  · rw [if_neg (by omega), show n - 2 + 1 = n - 1 by omega, A1 (n - 1) (by omega) (by omega),
      Y2 (n - 1) (by omega), sub_self, zero_div]
    simp
  · rw [if_neg (by omega), if_neg (by omega), show n - 2 + (k + 1) = n - 1 + k by omega,
      show n - 2 + (k + 2) = n - 1 + k + 1 by omega, Eend' (n - 1 + k) (by omega),
      show n - 1 + k + 1 = n + k by omega]
  · rw [if_neg (by omega), show n - 2 + (k + 2) = n + k by omega, A2 (n + k) (by omega),
      Y3 (n + k) (by omega)]

end PuncturedIdealTriangulation

open IdealRealization in
/-- **The slide across a vertex is a free homotopy in the closed surface.**  Let `δ` and `δ'`
be closed curves of the punctured surface with cut structures of `m + 2 + R` and `d - m + R`
pieces, where `d` is the number of corners at the vertex of the corner `c`.  Suppose that the
first `m + 2` pieces of `δ` enter their faces as the states of the old block of the slide of
the run `c, σ c, …, σ^(m-1) c` do, that the first `d - m` pieces of `δ'` enter their faces as
the states of the new block do, and that the `R` other pieces of the two curves enter the same
faces through the same sides.  Then the two curves are freely homotopic in the closed
surface. -/
theorem loopHomotopic_of_slide_block {S : Type*} [TopologicalSpace S] {F E : Type*} {V : Set S}
    {T : PuncturedIdealTriangulation S V F E} {U : TopologicalSpace.Opens S}
    {lam : IdealTriangulation U F E} (hside : lam.side = T.side)
    (hface : ∀ (f : F) (x : idealTriangle), (lam.faceMap f x : S) = T.faceMap f (toSimplex x))
    (hb : ∀ f k, ¬ IsBoundarySide lam.side f k) {c : F × Fin 3} {m : ℕ}
    (hmd : m + 2 ≤ Function.minimalPeriod (cornerPerm lam.sideLeTwo hb) c)
    (x : F → Fin 3 → ℕ) (N' : F → Fin 3 → ℕ) {δ δ' : ℝ → U} {M M' : ℕ} {t t' : ℤ → ℝ}
    {f f' : ℤ → F} {a a' b b' : ℤ → Fin 3} {y y' : ℤ → ℝ → Fin 3 → ℝ}
    (h : lam.IsCutStructure δ M t f a b y) (h' : lam.IsCutStructure δ' M' t' f' a' b' y')
    {R : ℕ} (hM : M = m + 2 + R)
    (hM' : M' + m = Function.minimalPeriod (cornerPerm lam.sideLeTwo hb) c + R)
    (hold : ∀ i : ℕ, i ≤ m + 1 →
      (f i, a i) = ((slideOld (cornerPerm lam.sideLeTwo hb) x c i).1,
        (slideOld (cornerPerm lam.sideLeTwo hb) x c i).2.1))
    (hnew0 : (f' 0, a' 0) = ((slideOld (cornerPerm lam.sideLeTwo hb) x c 0).1,
        (slideOld (cornerPerm lam.sideLeTwo hb) x c 0).2.1))
    (hnew : ∀ i : ℕ, 1 ≤ i →
      i + m + 1 ≤ Function.minimalPeriod (cornerPerm lam.sideLeTwo hb) c →
      (f' i, a' i) = ((slideNew (cornerPerm lam.sideLeTwo hb) N' c i).1,
        (slideNew (cornerPerm lam.sideLeTwo hb) N' c i).2.1))
    (hrest : ∀ i : ℕ, i < R → (f (m + 2 + i : ℕ), a (m + 2 + i : ℕ)) =
      (f' (Function.minimalPeriod (cornerPerm lam.sideLeTwo hb) c - m + i : ℕ),
        a' (Function.minimalPeriod (cornerPerm lam.sideLeTwo hb) c - m + i : ℕ))) :
    LoopHomotopic (fun s => (δ s : S)) fun s => (δ' s : S) := by
  have hs := lam.sideLeTwo
  set σ := cornerPerm lam.sideLeTwo hb with hσ
  set d := Function.minimalPeriod σ c with hd
  have hd0 : 0 < d := by omega
  have F12 : ∀ k : Fin 3, k + 1 + 1 = k + 2 := by decide
  have F21 : ∀ k : Fin 3, k + 2 + 1 = k := by decide
  have F22 : ∀ k : Fin 3, k + 1 + 2 = k := by decide
  -- partners and the permutation of the corners
  have P1 : ∀ q : F × Fin 3, partner lam.side (σ q).1 (σ q).2 = (q.1, q.2 + 2) := fun q => by
    rw [hσ, cornerPerm_apply, partner_partner hs hb]
  have P2 : ∀ q : F × Fin 3, partner lam.side q.1 (q.2 + 2) = σ q := fun q =>
    (cornerPerm_apply hs hb q).symm
  -- the junctions of the two cut structures, with natural indices
  have hne : ∀ i : ℕ, (f i, b i) ≠ (f ((i + 1 : ℕ) : ℤ), a ((i + 1 : ℕ) : ℤ)) := fun i => by
    have h1 := h.side_ne i
    rwa [← Nat.cast_succ] at h1
  have hsd : ∀ i : ℕ, T.side (f i) (b i) = T.side (f ((i + 1 : ℕ) : ℤ)) (a ((i + 1 : ℕ) : ℤ)) :=
    fun i => by
      have h1 := h.side_eq i
      rwa [← Nat.cast_succ, hside] at h1
  have hfl : ∀ i : ℕ, IsSideFlip (b i) (a ((i + 1 : ℕ) : ℤ)) (y i (t ((i + 1 : ℕ) : ℤ)))
      (y ((i + 1 : ℕ) : ℤ) (t ((i + 1 : ℕ) : ℤ))) := fun i => by
    have h1 := h.isSideFlip_succ i
    rwa [← Nat.cast_succ] at h1
  have hpar : ∀ (i : ℕ) (p : F × Fin 3), (f ((i + 1 : ℕ) : ℤ), a ((i + 1 : ℕ) : ℤ)) = p →
      (f i, b i) = partner lam.side p.1 p.2 := fun i p hp => by
    subst hp
    refine eq_partner hs (hne i) ?_
    have h1 := h.side_eq i
    rwa [← Nat.cast_succ] at h1
  have hne' : ∀ i : ℕ, (f' i, b' i) ≠ (f' ((i + 1 : ℕ) : ℤ), a' ((i + 1 : ℕ) : ℤ)) :=
    fun i => by
      have h1 := h'.side_ne i
      rwa [← Nat.cast_succ] at h1
  have hfl' : ∀ i : ℕ, IsSideFlip (b' i) (a' ((i + 1 : ℕ) : ℤ)) (y' i (t' ((i + 1 : ℕ) : ℤ)))
      (y' ((i + 1 : ℕ) : ℤ) (t' ((i + 1 : ℕ) : ℤ))) := fun i => by
    have h1 := h'.isSideFlip_succ i
    rwa [← Nat.cast_succ] at h1
  have hsd' : ∀ i : ℕ,
      T.side (f' i) (b' i) = T.side (f' ((i + 1 : ℕ) : ℤ)) (a' ((i + 1 : ℕ) : ℤ)) :=
    fun i => by
      have h1 := h'.side_eq i
      rwa [← Nat.cast_succ, hside] at h1
  have hpar' : ∀ (i : ℕ) (p : F × Fin 3),
      (f' ((i + 1 : ℕ) : ℤ), a' ((i + 1 : ℕ) : ℤ)) = p →
      (f' i, b' i) = partner lam.side p.1 p.2 := fun i p hp => by
    subst hp
    refine eq_partner hs (hne' i) ?_
    have h1 := h'.side_eq i
    rwa [← Nat.cast_succ] at h1
  -- the faces and the sides of the two blocks
  have hf0 : (f ((0 : ℕ) : ℤ), a ((0 : ℕ) : ℤ)) = ((σ⁻¹ c).1, (σ⁻¹ c).2 + 1) := by
    rw [hold 0 (by omega), slideOld_zero]
  have hfi : ∀ i ≤ m, (f ((i + 1 : ℕ) : ℤ), a ((i + 1 : ℕ) : ℤ)) = (σ ^ i) c := fun i hi => by
    rw [hold (i + 1) (by omega), slideOld_succ]
  have hf0' : (f' ((0 : ℕ) : ℤ), a' ((0 : ℕ) : ℤ)) = ((σ⁻¹ c).1, (σ⁻¹ c).2 + 1) := by
    rw [Nat.cast_zero, hnew0, slideOld_zero]
  have hfi' : ∀ i : ℕ, 1 ≤ i → i + m + 1 ≤ d →
      (f' i, a' i) = (((σ ^ (d - 1 - i)) c).1, ((σ ^ (d - 1 - i)) c).2 + 2) := fun i h1 h2 => by
    rw [hnew i h1 h2]
    rfl
  have hb0 : b ((0 : ℕ) : ℤ) = a ((0 : ℕ) : ℤ) + 1 := by
    have h1 := hpar 0 c (by rw [hfi 0 (Nat.zero_le m), pow_zero, Equiv.Perm.one_apply])
    have h2 := P1 (σ⁻¹ c)
    rw [show σ (σ⁻¹ c) = c from σ.apply_symm_apply c] at h2
    rw [h2] at h1
    have e1 : b ((0 : ℕ) : ℤ) = (σ⁻¹ c).2 + 2 := congrArg Prod.snd h1
    have e2 : a ((0 : ℕ) : ℤ) = (σ⁻¹ c).2 + 1 := congrArg Prod.snd hf0
    rw [e1, e2, F12]
  have hbi : ∀ i, i + 1 ≤ m → b ((i + 1 : ℕ) : ℤ) = a ((i + 1 : ℕ) : ℤ) + 2 := fun i hi => by
    have h1 := hpar (i + 1) (σ ((σ ^ i) c))
      (by rw [hfi (i + 1) hi, pow_succ', Equiv.Perm.mul_apply])
    rw [P1] at h1
    have e1 : b ((i + 1 : ℕ) : ℤ) = ((σ ^ i) c).2 + 2 := congrArg Prod.snd h1
    have e2 : a ((i + 1 : ℕ) : ℤ) = ((σ ^ i) c).2 := congrArg Prod.snd (hfi i (by omega))
    rw [e1, e2]
  have hb0' : b' ((0 : ℕ) : ℤ) = a' ((0 : ℕ) : ℤ) + 2 := by
    have h1 := hpar' 0 _ (hfi' 1 le_rfl (by omega))
    dsimp only at h1
    rw [P2, ← Equiv.Perm.mul_apply, ← pow_succ', show d - 1 - 1 + 1 = d - 1 by omega,
      ← inv_apply_eq_pow hd0] at h1
    have e1 : b' ((0 : ℕ) : ℤ) = (σ⁻¹ c).2 := congrArg Prod.snd h1
    have e2 : a' ((0 : ℕ) : ℤ) = (σ⁻¹ c).2 + 1 := congrArg Prod.snd hf0'
    rw [e1, e2, F22]
  have hbi' : ∀ i : ℕ, 1 ≤ i → i + m + 2 ≤ d → b' i = a' i + 1 := fun i hi1 hi2 => by
    have h1 := hpar' i _ (hfi' (i + 1) (by omega) (by omega))
    dsimp only at h1
    rw [P2, ← Equiv.Perm.mul_apply, ← pow_succ',
      show d - 1 - (i + 1) + 1 = d - 1 - i by omega] at h1
    have e1 : b' i = ((σ ^ (d - 1 - i)) c).2 := congrArg Prod.snd h1
    have e2 : a' i = ((σ ^ (d - 1 - i)) c).2 + 2 := congrArg Prod.snd (hfi' i hi1 (by omega))
    rw [e1, e2, F21]
  -- the two curves in the closed triangles, and their blocks pulled into the vertex
  have hα := (h.isPiecewiseLift (T := T) (ι := Subtype.val) hface).isWindowLift
  have hα' := (h'.isPiecewiseLift (T := T) (ι := Subtype.val) hface).isWindowLift
  obtain ⟨β, w₂, f₂, y₂, hαβ, hβ, hf₂0, hf₂, hy₂0, hy₂1, hy₂e, hy₂s⟩ :=
    hα.exists_pull (n := m + 2) (by omega) (by omega) (h.strictMono (by norm_num))
      (h.strictMono (by push_cast; omega))
      (fun i => if i = 0 then a ((0 : ℕ) : ℤ) + 2 else a i) (fun i hi => by
        refine ⟨b i, a ((i + 1 : ℕ) : ℤ), hne i, hsd i, hfl i, ?_⟩
        have h1 := isSideFlip_single_succ (b i) (a ((i + 1 : ℕ) : ℤ))
        rw [if_neg (Nat.succ_ne_zero i)]
        cases i with
        | zero =>
          have e : a ((0 : ℕ) : ℤ) + 2 = b ((0 : ℕ) : ℤ) + 1 := by rw [hb0, F12]
          rw [if_pos rfl, e]
          exact h1
        | succ k =>
          have e : a ((k + 1 : ℕ) : ℤ) = b ((k + 1 : ℕ) : ℤ) + 1 := by
            rw [hbi k (by omega), F21]
          rw [if_neg (Nat.succ_ne_zero k), e]
          exact h1)
  obtain ⟨β', w₂', f₂', y₂', hαβ', hβ', hf₂0', hf₂', hy₂0', hy₂1', hy₂e', hy₂s'⟩ :=
    hα'.exists_pull (n := d - m) (by omega) (by omega) (h'.strictMono (by norm_num))
      (h'.strictMono (by exact_mod_cast (by omega : 1 < d - m)))
      (fun i => if i = 0 then a' ((0 : ℕ) : ℤ) + 2 else a' i + 1) (fun i hi => by
        refine ⟨b' i, a' ((i + 1 : ℕ) : ℤ), hne' i, hsd' i, hfl' i, ?_⟩
        have h1 := isSideFlip_single (b' i) (a' ((i + 1 : ℕ) : ℤ))
        rw [if_neg (Nat.succ_ne_zero i)]
        rcases Nat.eq_zero_or_pos i with rfl | h0
        · rw [if_pos rfl, ← hb0']
          exact h1
        · rw [if_neg h0.ne', ← hbi' i h0 (by omega)]
          exact h1)
  rw [show M - (m + 2) + 2 = R + 2 by omega] at hβ
  rw [show M' - (d - m) + 2 = R + 2 by omega] at hβ'
  -- the pieces after the blocks
  have hfM : f (M : ℤ) = f ((0 : ℕ) : ℤ) := by simpa using h.f_add 0
  have haM : a (M : ℤ) = a ((0 : ℕ) : ℤ) := by simpa using h.a_add 0
  have hfM' : f' (M' : ℤ) = f' ((0 : ℕ) : ℤ) := by simpa using h'.f_add 0
  have haM' : a' (M' : ℤ) = a' ((0 : ℕ) : ℤ) := by simpa using h'.a_add 0
  have hnext : ∀ k ≤ R, (f' ((d - m + k : ℕ) : ℤ), a' ((d - m + k : ℕ) : ℤ)) =
      (f ((m + 2 + k : ℕ) : ℤ), a ((m + 2 + k : ℕ) : ℤ)) := fun k hk => by
    rcases Nat.lt_or_ge k R with h1 | h1
    · exact (hrest k h1).symm
    · rw [show d - m + k = M' by omega, show m + 2 + k = M by omega, hfM, haM, hfM', haM',
        hf0, hf0']
  have hcur : ∀ k ≤ R, (f' ((d - m - 1 + k : ℕ) : ℤ), b' ((d - m - 1 + k : ℕ) : ℤ)) =
      (f ((m + 1 + k : ℕ) : ℤ), b ((m + 1 + k : ℕ) : ℤ)) := fun k hk => by
    have h1 := hpar' (d - m - 1 + k) (f ((m + 2 + k : ℕ) : ℤ), a ((m + 2 + k : ℕ) : ℤ))
      (by rw [show d - m - 1 + k + 1 = d - m + k by omega]; exact hnext k hk)
    have h2 := hpar (m + 1 + k) (f ((m + 2 + k : ℕ) : ℤ), a ((m + 2 + k : ℕ) : ℤ))
      (by rw [show m + 1 + k + 1 = m + 2 + k by omega])
    exact h1.trans h2.symm
  -- the two pulled curves are cut in the same closed triangles
  have hff : ∀ i ≤ R + 2, f₂' i = f₂ i := by
    intro i hi
    rcases Nat.eq_zero_or_pos i with rfl | h0
    · have e1 : f ((0 : ℕ) : ℤ) = (σ⁻¹ c).1 := congrArg Prod.fst hf0
      have e2 : f' ((0 : ℕ) : ℤ) = (σ⁻¹ c).1 := congrArg Prod.fst hf0'
      rw [hf₂0, hf₂0', e1, e2]
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero h0.ne'
      rw [hf₂, hf₂']
      rcases Nat.eq_zero_or_pos k with rfl | hk0
      · have e1 : f' ((d - m - 1 + 0 : ℕ) : ℤ) = ((σ ^ m) c).1 := by
          have h1 := hfi' (d - m - 1) (by omega) (by omega)
          rw [show d - 1 - (d - m - 1) = m by omega] at h1
          exact congrArg Prod.fst h1
        have e2 : f ((m + 2 - 1 + 0 : ℕ) : ℤ) = ((σ ^ m) c).1 := congrArg Prod.fst (hfi m le_rfl)
        rw [e1, e2]
      · obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk0.ne'
        have h1 : f' ((d - m + k : ℕ) : ℤ) = f ((m + 2 + k : ℕ) : ℤ) :=
          congrArg Prod.fst (hnext k (by omega))
        rw [show d - m - 1 + (k + 1) = d - m + k by omega,
          show m + 2 - 1 + (k + 1) = m + 2 + k by omega]
        exact h1
  refine (hαβ.trans (hβ.loopHomotopic hβ' hff fun i hi c' _ _ h1 h2 => ?_)).trans hαβ'.symm
  rcases Nat.eq_zero_or_pos i with rfl | h0
  · -- both curves pass through the vertex
    have ex : y₂' 0 (w₂' (0 + 1)) = y₂ 0 (w₂ (0 + 1)) := by
      have e1 : a' ((0 : ℕ) : ℤ) = a ((0 : ℕ) : ℤ) :=
        (congrArg Prod.snd hf0').trans (congrArg Prod.snd hf0).symm
      rw [hy₂0, hy₂0', if_pos rfl, if_pos rfl, e1]
    have ez : y₂' (0 + 1) (w₂' (0 + 1)) = y₂ (0 + 1) (w₂ (0 + 1)) := by
      have e1 : a' ((d - m - 1 : ℕ) : ℤ) = ((σ ^ m) c).2 + 2 := by
        have h3 := hfi' (d - m - 1) (by omega) (by omega)
        rw [show d - 1 - (d - m - 1) = m by omega] at h3
        exact congrArg Prod.snd h3
      have e2 : a ((m + 2 - 1 : ℕ) : ℤ) = ((σ ^ m) c).2 := congrArg Prod.snd (hfi m le_rfl)
      rw [hy₂1, hy₂1', if_neg (by omega), if_neg (by omega), e1, e2, F21]
    have e1 : (1 - c') • y₂ 0 (w₂ (0 + 1)) + c' • y₂' 0 (w₂' (0 + 1)) = y₂ 0 (w₂ (0 + 1)) := by
      rw [ex]
      exact Convex.combo_self (by ring) _
    have e2 : (1 - c') • y₂ (0 + 1) (w₂ (0 + 1)) + c' • y₂' (0 + 1) (w₂' (0 + 1)) =
        y₂ (0 + 1) (w₂ (0 + 1)) := by
      rw [ez]
      exact Convex.combo_self (by ring) _
    exact (T.faceMap_congr rfl e1 h1 (e1 ▸ h1)).trans
      ((hβ.faceMap_succ hi _ _).trans (T.faceMap_congr rfl e2 h2 (e2 ▸ h2)).symm)
  · -- the two curves cross the same edge
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero h0.ne'
    have hk : k ≤ R := by omega
    have e1 : m + 2 - 1 + k = m + 1 + k := by omega
    have e2 : m + 1 + k + 1 = m + 2 + k := by omega
    have e3 : d - m - 1 + k + 1 = d - m + k := by omega
    have F1 : IsSideFlip (b ((m + 1 + k : ℕ) : ℤ)) (a ((m + 2 + k : ℕ) : ℤ))
        (y₂ (k + 1) (w₂ (k + 1 + 1))) (y₂ (k + 1 + 1) (w₂ (k + 1 + 1))) := by
      have h3 := hfl (m + 1 + k)
      rw [e2] at h3
      rw [hy₂e, hy₂s, e1]
      exact h3
    have F2 : IsSideFlip (b ((m + 1 + k : ℕ) : ℤ)) (a ((m + 2 + k : ℕ) : ℤ))
        (y₂' (k + 1) (w₂' (k + 1 + 1))) (y₂' (k + 1 + 1) (w₂' (k + 1 + 1))) := by
      have h3 := hfl' (d - m - 1 + k)
      have eb : b' ((d - m - 1 + k : ℕ) : ℤ) = b ((m + 1 + k : ℕ) : ℤ) :=
        congrArg Prod.snd (hcur k hk)
      have ea : a' ((d - m + k : ℕ) : ℤ) = a ((m + 2 + k : ℕ) : ℤ) :=
        congrArg Prod.snd (hnext k hk)
      rw [e3, eb, ea] at h3
      rw [hy₂e', hy₂s']
      exact h3
    have hne₂ : (f₂ (k + 1), b ((m + 1 + k : ℕ) : ℤ)) ≠
        (f₂ (k + 1 + 1), a ((m + 2 + k : ℕ) : ℤ)) := by
      have h3 := hne (m + 1 + k)
      rw [e2] at h3
      rw [hf₂, hf₂, e1, show m + 2 - 1 + (k + 1) = m + 2 + k by omega]
      exact h3
    have hsd₂ : T.side (f₂ (k + 1)) (b ((m + 1 + k : ℕ) : ℤ)) =
        T.side (f₂ (k + 1 + 1)) (a ((m + 2 + k : ℕ) : ℤ)) := by
      have h3 := hsd (m + 1 + k)
      rw [e2] at h3
      rw [hf₂, hf₂, e1, show m + 2 - 1 + (k + 1) = m + 2 + k by omega]
      exact h3
    exact T.faceMap_eq_of_isSideFlip hne₂ hsd₂ (F1.combo F2 c') h1 h2

end Surface
