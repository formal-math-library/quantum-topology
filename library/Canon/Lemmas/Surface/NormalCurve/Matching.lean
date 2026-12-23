import Canon.Lemmas.Surface.NormalCurve.CutPoints
import Canon.Lemmas.Surface.NormalCurve.ForcedPair
import Canon.Lemmas.Topology.TriangleCrossing

/-!
# The pieces of a normal curve system in a face

A cut structure divides a closed curve into pieces, each running in a face of the ideal
triangulation from one side to another.  For a system of disjoint curves with cut structures,
the pieces in a face are pairwise disjoint arcs of the triangle, so they form a non-crossing
matching of their end points; when the system is normal, each piece joins two different sides,
and the matching is the one forced by the numbers of end points on the three sides.

## Main statements

* `Surface.IdealTriangulation.IsNormalSystem.exists_piece_of_mem_sideParams`: every point of a
  cut curve system on a side of a face is the start or the end of a piece in that face.
* `Surface.IdealTriangulation.IsNormalSystem.finite_sideParams`: a cut curve system has
  finitely many points on every side.
* `Surface.IdealTriangulation.IsNormalSystem.exists_isTriangleMatching`: the points of a cut
  normal curve system on the sides of a face are matched by its pieces in a non-crossing way.
* `Surface.IdealTriangulation.IsNormalSystem.isForcedPair`: the side and the rank of the end of
  a piece of a cut normal curve system are forced by the side and the rank of its start, and
  conversely.
-/

open scoped Manifold ContDiff

open Set

namespace Surface

/-- A point of a side of the ideal triangle determines the side and the parameter. -/
theorem sideAt_injective_of_mem {k k' : Fin 3} {τ τ' : ℝ} (hmem : sideAt k τ ∈ idealTriangle)
    (h : sideAt k τ = sideAt k' τ') : (k, τ) = (k', τ') := by
  have hk : k = k' := side_unique hmem (sideAt_add_two k τ) (h ▸ sideAt_add_two k' τ')
  subst hk
  have h1 := congrFun h (k + 1)
  rw [sideAt_add_one, sideAt_add_one] at h1
  rw [h1]

namespace IdealTriangulation

variable {S : Type*} [TopologicalSpace S] {F E : Type*} {lam : IdealTriangulation S F E}

/-! ### The ends of the pieces of a cut structure -/

section Cut

variable {γ : ℝ → S} {m : ℕ} {t : ℤ → ℝ} {f : ℤ → F} {a b : ℤ → Fin 3}
  {y : ℤ → ℝ → Fin 3 → ℝ}

/-- A cut time moved by a whole number of periods is a cut time. -/
private theorem IsCutStructure.add_intCast_mem_range (h : lam.IsCutStructure γ m t f a b y)
    {u : ℝ} (hu : u ∈ range t) (z : ℤ) : u + z ∈ range t := by
  obtain ⟨J, rfl⟩ := hu
  exact ⟨J + z * m, h.t_add_mul J z⟩

/-- A time strictly between two consecutive cut times determines their index. -/
private theorem IsCutStructure.eq_of_mem_Ioo (h : lam.IsCutStructure γ m t f a b y) {j j' : ℤ}
    {u : ℝ} (hu : u ∈ Ioo (t j) (t (j + 1))) (hu' : u ∈ Ioo (t j') (t (j' + 1))) : j = j' := by
  have h1 := h.strictMono.lt_iff_lt.1 (hu.1.trans hu'.2)
  have h2 := h.strictMono.lt_iff_lt.1 (hu'.1.trans hu.2)
  omega

/-- The time at which the piece `j` is at its end `ε`: its starting time for `ε = false`, its
final time for `ε = true`. -/
private def endTime (t : ℤ → ℝ) (j : ℤ) (ε : Bool) : ℝ :=
  cond ε (t (j + 1)) (t j)

/-- The side of the triangle on which the piece `j` has its end `ε`. -/
private def endSide (a b : ℤ → Fin 3) (j : ℤ) (ε : Bool) : Fin 3 :=
  cond ε (b j) (a j)

/-- The end `ε` of the piece `j`, as a side of the triangle and a parameter on that side. -/
private def pieceEnd (t : ℤ → ℝ) (a b : ℤ → Fin 3) (y : ℤ → ℝ → Fin 3 → ℝ) (j : ℤ) (ε : Bool) :
    Fin 3 × ℝ :=
  (endSide a b j ε, y j (endTime t j ε) (endSide a b j ε + 1))

/-- The time of an end of the piece `j` lies between the cut times `t j` and `t (j + 1)`. -/
private theorem IsCutStructure.endTime_mem (h : lam.IsCutStructure γ m t f a b y) (j : ℤ)
    (ε : Bool) : endTime t j ε ∈ Icc (t j) (t (j + 1)) := by
  have h1 : t j < t (j + 1) := h.strictMono (lt_add_one j)
  cases ε
  · exact ⟨le_rfl, h1.le⟩
  · exact ⟨h1.le, le_rfl⟩

/-- At the time of its end `ε` the piece `j` lies on the side `endSide a b j ε` of the triangle: its
barycentric coordinate of index `endSide a b j ε + 2` vanishes there. -/
private theorem IsCutStructure.apply_endTime (h : lam.IsCutStructure γ m t f a b y) (j : ℤ)
    (ε : Bool) : y j (endTime t j ε) (endSide a b j ε + 2) = 0 := by
  cases ε
  · exact h.start j
  · exact h.stop j

/-- A time of a piece which is a cut time is the time of one of its two ends. -/
private theorem IsCutStructure.exists_eq_endTime (h : lam.IsCutStructure γ m t f a b y) {j : ℤ}
    {u : ℝ} (hu : u ∈ Icc (t j) (t (j + 1))) (hr : u ∈ range t) : ∃ ε, u = endTime t j ε := by
  obtain ⟨J, rfl⟩ := hr
  have h1 := h.strictMono.le_iff_le.1 hu.1
  have h2 := h.strictMono.le_iff_le.1 hu.2
  rcases (show J = j ∨ J = j + 1 by omega) with rfl | rfl
  · exact ⟨false, rfl⟩
  · exact ⟨true, rfl⟩

/-- A time of a piece which is not a cut time lies strictly between its two ends. -/
private theorem mem_Ioo_of_notMem_range {t : ℤ → ℝ} {j : ℤ} {u : ℝ}
    (hu : u ∈ Icc (t j) (t (j + 1))) (hr : u ∉ range t) : u ∈ Ioo (t j) (t (j + 1)) :=
  ⟨lt_of_le_of_ne hu.1 fun e => hr ⟨j, e⟩, lt_of_le_of_ne hu.2 fun e => hr ⟨j + 1, e.symm⟩⟩

/-- The indices of two ends whose times differ by a whole number of periods. -/
private theorem IsCutStructure.index_eq (h : lam.IsCutStructure γ m t f a b y) {j j' z : ℤ}
    {ε ε' : Bool} (he : endTime t j' ε' = endTime t j ε + z) :
    j' + cond ε' 1 0 = j + cond ε 1 0 + z * m := by
  have key : ∀ (j : ℤ) (ε : Bool), endTime t j ε = t (j + cond ε 1 0) := fun j ε => by
    cases ε <;> simp [endTime]
  rw [key, key, ← h.t_add_mul] at he
  exact h.strictMono.injective he

/-- Moving the index of a piece by `z` periods moves the times of its ends by `z`. -/
private theorem IsCutStructure.endTime_add_mul (h : lam.IsCutStructure γ m t f a b y) (j z : ℤ)
    (ε : Bool) : endTime t (j + z * m) ε = endTime t j ε + z := by
  cases ε
  · exact h.t_add_mul j z
  · show t (j + z * m + 1) = t (j + 1) + z
    rw [show j + z * m + 1 = j + 1 + z * m by ring, h.t_add_mul]

/-- Moving the index of a piece by a whole number of periods does not change the sides of its ends.
-/
private theorem IsCutStructure.endSide_add_mul (h : lam.IsCutStructure γ m t f a b y) (j z : ℤ)
    (ε : Bool) : endSide a b (j + z * m) ε = endSide a b j ε := by
  cases ε
  · exact h.a_add_mul j z
  · exact h.b_add_mul j z

/-- The ends of the pieces are periodic. -/
private theorem IsCutStructure.pieceEnd_add_mul (h : lam.IsCutStructure γ m t f a b y) (j z : ℤ)
    (ε : Bool) : pieceEnd t a b y (j + z * m) ε = pieceEnd t a b y j ε := by
  unfold pieceEnd
  rw [h.endSide_add_mul, h.endTime_add_mul, h.y_add_mul]

/-- The end `ε` of the piece `j` is a point of the curve on a side of the face of the piece. -/
private theorem IsCutStructure.isSidePoint_pieceEnd (h : lam.IsCutStructure γ m t f a b y)
    (j : ℤ) (ε : Bool) :
    lam.IsSidePoint (f j) (pieceEnd t a b y j ε).1 (pieceEnd t a b y j ε).2
      (γ (endTime t j ε)) := by
  cases ε
  · exact h.isSidePoint_start j
  · exact h.isSidePoint_stop j

/-- The lifted piece `j` at the time of its end `ε` is the point of the side of that end at
its parameter. -/
private theorem IsCutStructure.apply_endTime_eq_sideAt (h : lam.IsCutStructure γ m t f a b y)
    (j : ℤ) (ε : Bool) :
    y j (endTime t j ε) = sideAt (pieceEnd t a b y j ε).1 (pieceEnd t a b y j ε).2 :=
  eq_sideAt (h.lift j _ (h.endTime_mem j ε)).1 (h.apply_endTime j ε)

end Cut

/-! ### The pieces of a curve system in a face -/

section Match

variable {n : ℕ} {γ : Fin n → ℝ → S} {m : Fin n → ℕ} {t : Fin n → ℤ → ℝ} {f : Fin n → ℤ → F}
  {a b : Fin n → ℤ → Fin 3} {y : Fin n → ℤ → ℝ → Fin 3 → ℝ}

/-- **Ends of the pieces.**  Every point of a cut curve system on a side of a face is the
starting point of a piece in that face which starts on that side, or the end point of a piece
in that face which ends on that side. -/
theorem IsNormalSystem.exists_piece_of_mem_sideParams
    (hcs : ∀ i, lam.IsCutStructure (γ i) (m i) (t i) (f i) (a i) (b i) (y i)) {f' : F}
    {k : Fin 3} {τ : ℝ} (hτ : τ ∈ lam.sideParams (⋃ i, range (γ i)) f' k) :
    ∃ i j, (f i j = f' ∧ a i j = k ∧ y i j (t i j) (k + 1) = τ) ∨
      (f i j = f' ∧ b i j = k ∧ y i j (t i (j + 1)) (k + 1) = τ) := by
  obtain ⟨s, hs, hsp⟩ := hτ
  obtain ⟨i, u, rfl⟩ := mem_iUnion.1 hs
  have hedge : γ i u ∈ lam.edgeSet (lam.side f' k) :=
    mem_edgeSet_iff_isSidePoint.2 ⟨f', k, τ, rfl, hsp⟩
  obtain ⟨j, rfl⟩ := ((hcs i).mem_edgeSet_iff u).1 ⟨_, hedge⟩
  -- the piece which starts and the piece which ends at this cut time
  have h1 := (hcs i).isSidePoint_start j
  have h2 := (hcs i).isSidePoint_stop (j - 1)
  have h2' := h2
  rw [sub_add_cancel] at h2'
  have hne := (hcs i).side_ne (j - 1)
  rw [sub_add_cancel] at hne
  have e1 : lam.side f' k = lam.side (f i j) (a i j) := by
    by_contra hcon
    exact Set.disjoint_left.1 (lam.edgeSet_disjoint hcon) hedge
      (mem_edgeSet_iff_isSidePoint.2 ⟨_, _, _, rfl, h1⟩)
  have e2 : lam.side (f i j) (a i j) = lam.side (f i (j - 1)) (b i (j - 1)) := by
    have h3 := (hcs i).side_eq (j - 1)
    rw [sub_add_cancel] at h3
    exact h3.symm
  rcases lam.side_le_two (f', k) (f i j, a i j) (f i (j - 1), b i (j - 1)) e1 e2 with h | h | h
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    exact ⟨i, j, Or.inl ⟨rfl, rfl, h1.param_eq hsp⟩⟩
  · exact absurd h.symm hne
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    exact ⟨i, j - 1, Or.inr ⟨rfl, rfl, h2.param_eq (by rw [sub_add_cancel]; exact hsp)⟩⟩

/-- **Finiteness.**  A cut curve system has finitely many points on every side of every
face. -/
theorem IsNormalSystem.finite_sideParams
    (hcs : ∀ i, lam.IsCutStructure (γ i) (m i) (t i) (f i) (a i) (b i) (y i)) (f' : F)
    (k : Fin 3) : (lam.sideParams (⋃ i, range (γ i)) f' k).Finite := by
  refine (Set.finite_iUnion fun i : Fin n => Set.finite_iUnion fun ε : Bool =>
    (Set.finite_Ico (0 : ℤ) (m i)).image fun j =>
      (pieceEnd (t i) (a i) (b i) (y i) j ε).2).subset fun τ hτ => ?_
  obtain ⟨i, j, h⟩ := IsNormalSystem.exists_piece_of_mem_sideParams hcs hτ
  -- the parameter is that of an end of a piece, which may be taken in the first period
  have key : ∃ ε, (pieceEnd (t i) (a i) (b i) (y i) j ε).2 = τ := by
    rcases h with ⟨-, rfl, h⟩ | ⟨-, rfl, h⟩
    · exact ⟨false, h⟩
    · exact ⟨true, h⟩
  obtain ⟨ε, hε⟩ := key
  have hm : (0 : ℤ) < m i := by exact_mod_cast (hcs i).pos
  have hj : j % (m i : ℤ) + j / (m i : ℤ) * (m i : ℤ) = j := by
    rw [add_comm]
    exact Int.ediv_mul_add_emod j _
  have hper := (hcs i).pieceEnd_add_mul (j % (m i : ℤ)) (j / (m i : ℤ)) ε
  rw [hj] at hper
  exact mem_iUnion.2 ⟨i, mem_iUnion.2 ⟨ε, j % (m i : ℤ),
    ⟨Int.emod_nonneg _ hm.ne', Int.emod_lt_of_pos _ hm⟩, (congrArg Prod.snd hper).symm.trans hε⟩⟩

/-- The two ends of a piece of one of the curves in the face `f'`, in either order. -/
private def IsPiecePair (t : Fin n → ℤ → ℝ) (f : Fin n → ℤ → F) (a b : Fin n → ℤ → Fin 3)
    (y : Fin n → ℤ → ℝ → Fin 3 → ℝ) (f' : F) (p q : Fin 3 × ℝ) : Prop :=
  ∃ i j ε, f i j = f' ∧ p = pieceEnd (t i) (a i) (b i) (y i) j ε ∧
    q = pieceEnd (t i) (a i) (b i) (y i) j (!ε)

/-- The relation of being the two ends of a piece in a face is symmetric. -/
private theorem IsPiecePair.symm {f' : F} {p q : Fin 3 × ℝ}
    (h : IsPiecePair t f a b y f' p q) : IsPiecePair t f a b y f' q p := by
  obtain ⟨i, j, ε, hf, hp, hq⟩ := h
  exact ⟨i, j, !ε, hf, hq, by rw [Bool.not_not]; exact hp⟩

variable [ChartedSpace (EuclideanHalfSpace 2) S]

/-- Two pieces in the same face with a common end are pieces of the same curve, and the times
of the common end differ by an integer. -/
private theorem exists_endTime_eq (hn : lam.IsNormalSystem γ)
    (hcs : ∀ i, lam.IsCutStructure (γ i) (m i) (t i) (f i) (a i) (b i) (y i)) {i i' : Fin n}
    {j j' : ℤ} {ε ε' : Bool} (hf : f i j = f i' j')
    (hp : pieceEnd (t i) (a i) (b i) (y i) j ε = pieceEnd (t i') (a i') (b i') (y i') j' ε') :
    i = i' ∧ ∃ z : ℤ, endTime (t i') j' ε' = endTime (t i) j ε + z := by
  have h1 := (hcs i).isSidePoint_pieceEnd j ε
  have h2 := (hcs i').isSidePoint_pieceEnd j' ε'
  rw [← hp, ← hf] at h2
  exact hn.eq_imp i i' _ _ (h1.eq h2)

/-- An end of a piece of a cut normal system in a face is an end of no other piece in that
face: the other end of the piece is determined. -/
private theorem IsPiecePair.eq_of_left (hn : lam.IsNormalSystem γ)
    (hcs : ∀ i, lam.IsCutStructure (γ i) (m i) (t i) (f i) (a i) (b i) (y i)) {f' : F}
    {p q q' : Fin 3 × ℝ} (h : IsPiecePair t f a b y f' p q)
    (h' : IsPiecePair t f a b y f' p q') : q = q' := by
  obtain ⟨i, j, ε, hf, rfl, rfl⟩ := h
  obtain ⟨i', j', ε', hf', hp, rfl⟩ := h'
  have hff : f i j = f i' j' := hf.trans hf'.symm
  obtain ⟨rfl, z, hz⟩ := exists_endTime_eq hn hcs hff hp
  have hidx := (hcs i).index_eq hz
  have hside : (pieceEnd (t i) (a i) (b i) (y i) j ε).1 =
      (pieceEnd (t i) (a i) (b i) (y i) j' ε').1 := congrArg Prod.fst hp
  cases ε <;> cases ε'
  · -- two pieces with the same start
    obtain rfl : j' = j + z * m i := by simpa using hidx
    exact ((hcs i).pieceEnd_add_mul j z true).symm
  · -- the start of the piece `j` is the end of the piece before it, up to the period
    exfalso
    obtain rfl : j' = j - 1 + z * m i := by
      have : j' + 1 = j + 0 + z * m i := hidx
      omega
    have hne := (hcs i).side_ne (j - 1)
    rw [sub_add_cancel] at hne
    rw [(hcs i).f_add_mul] at hff
    have hs : a i j = b i (j - 1 + z * m i) := hside
    rw [(hcs i).b_add_mul] at hs
    exact hne (Prod.ext hff.symm hs.symm)
  · -- the end of the piece `j` is the start of the piece after it, up to the period
    exfalso
    obtain rfl : j' = j + 1 + z * m i := by
      have : j' + 0 = j + 1 + z * m i := hidx
      omega
    rw [(hcs i).f_add_mul] at hff
    have hs : b i j = a i (j + 1 + z * m i) := hside
    rw [(hcs i).a_add_mul] at hs
    exact (hcs i).side_ne j (Prod.ext hff hs)
  · -- two pieces with the same end
    obtain rfl : j' = j + z * m i := by
      have : j' + 1 = j + 1 + z * m i := hidx
      omega
    exact ((hcs i).pieceEnd_add_mul j z false).symm

/-- Two pieces of a cut normal system in a face which are not the same piece do not cross: the
ends of the second are not strictly on different sides of the line through the ends of the
first.  Otherwise the two lifted pieces meet; the common point is a common point of the two
curves, so the pieces are the same piece up to the period, or they have a common end. -/
private theorem IsPiecePair.not_interlaced (hn : lam.IsNormalSystem γ)
    (hcs : ∀ i, lam.IsCutStructure (γ i) (m i) (t i) (f i) (a i) (b i) (y i)) {f' : F}
    {p q p' q' : Fin 3 × ℝ} (h : IsPiecePair t f a b y f' p q)
    (h' : IsPiecePair t f a b y f' p' q') (hp : p' ≠ p) (hq : p' ≠ q) :
    ¬ ((Matrix.of ![sideAt p.1 p.2, sideAt q.1 q.2, sideAt p'.1 p'.2]).det < 0 ∧
      0 < (Matrix.of ![sideAt p.1 p.2, sideAt q.1 q.2, sideAt q'.1 q'.2]).det) := by
  rintro ⟨hneg, hpos⟩
  have hpq := h
  obtain ⟨i, j, ε, hf, rfl, rfl⟩ := h
  obtain ⟨i', j', ε', hf', rfl, rfl⟩ := h'
  -- the lifted pieces, run from the first end to the second one
  have hcomb : ∀ (i : Fin n) (j : ℤ) (ε : Bool), ∀ s ∈ Icc (0 : ℝ) 1,
      (1 - s) * endTime (t i) j ε + s * endTime (t i) j (!ε) ∈ Icc (t i j) (t i (j + 1)) :=
    fun i j ε s hs => convex_Icc _ _ ((hcs i).endTime_mem j ε) ((hcs i).endTime_mem j (!ε))
      (sub_nonneg.2 hs.2) hs.1 (sub_add_cancel 1 s)
  let P : Fin n → ℤ → Bool → ℝ → Fin 3 → ℝ := fun i j ε s =>
    y i j ((1 - s) * endTime (t i) j ε + s * endTime (t i) j (!ε))
  have hcont : ∀ i j ε, ContinuousOn (P i j ε) (Icc 0 1) := fun i j ε =>
    ((hcs i).contDiffOn j).continuousOn.comp (Continuous.continuousOn (by fun_prop))
      (hcomb i j ε)
  have hmaps : ∀ i j ε, MapsTo (P i j ε) (Icc 0 1) (stdSimplex ℝ (Fin 3)) := fun i j ε s hs =>
    ((hcs i).lift j _ (hcomb i j ε s hs)).1.1
  have h0 : ∀ i j ε, P i j ε 0 = sideAt (pieceEnd (t i) (a i) (b i) (y i) j ε).1
      (pieceEnd (t i) (a i) (b i) (y i) j ε).2 := fun i j ε => by
    show y i j ((1 - 0) * endTime (t i) j ε + 0 * endTime (t i) j (!ε)) = _
    rw [sub_zero, one_mul, zero_mul, add_zero]
    exact (hcs i).apply_endTime_eq_sideAt j ε
  have h1 : ∀ i j ε, P i j ε 1 = sideAt (pieceEnd (t i) (a i) (b i) (y i) j (!ε)).1
      (pieceEnd (t i) (a i) (b i) (y i) j (!ε)).2 := fun i j ε => by
    show y i j ((1 - 1) * endTime (t i) j ε + 1 * endTime (t i) j (!ε)) = _
    rw [sub_self, zero_mul, one_mul, zero_add]
    exact (hcs i).apply_endTime_eq_sideAt j (!ε)
  obtain ⟨u, hu, u', hu', heq⟩ : ∃ u ∈ Icc (t i j) (t i (j + 1)),
      ∃ u' ∈ Icc (t i' j') (t i' (j' + 1)), y i j u = y i' j' u' := by
    obtain ⟨s, hs, s', hs', heq⟩ := stdSimplex.exists_eq_of_interlaced (hcont i j ε)
      (hcont i' j' ε') (hmaps i j ε) (hmaps i' j' ε')
      ⟨_, (h0 i j ε).symm ▸ sideAt_add_two _ _⟩ ⟨_, (h1 i j ε).symm ▸ sideAt_add_two _ _⟩
      ⟨_, (h0 i' j' ε').symm ▸ sideAt_add_two _ _⟩ ⟨_, (h1 i' j' ε').symm ▸ sideAt_add_two _ _⟩
      (by rw [h0, h1, h0]; exact hneg) (by rw [h0, h1, h1]; exact hpos)
    exact ⟨_, hcomb i j ε s hs, _, hcomb i' j' ε' s' hs', heq⟩
  -- the common point of the lifted pieces is a common point of the two curves
  obtain ⟨hm, e⟩ := (hcs i).lift j u hu
  obtain ⟨hm', e'⟩ := (hcs i').lift j' u' hu'
  have hpt : γ i u = γ i' u' := by
    rw [← e, ← e', hf, hf']
    exact congrArg (lam.faceMap f') (Subtype.ext heq)
  obtain ⟨rfl, z, hz⟩ := hn.eq_imp i i' u u' hpt
  by_cases hr : u ∈ range (t i)
  · -- the common point is an end of both pieces
    have hr' : u' ∈ range (t i) := hz ▸ (hcs i).add_intCast_mem_range hr z
    obtain ⟨η, rfl⟩ := (hcs i).exists_eq_endTime hu hr
    obtain ⟨η', rfl⟩ := (hcs i).exists_eq_endTime hu' hr'
    have hends : pieceEnd (t i) (a i) (b i) (y i) j η =
        pieceEnd (t i) (a i) (b i) (y i) j' η' :=
      sideAt_injective_of_mem ((hcs i).apply_endTime_eq_sideAt j η ▸ hm)
        (((hcs i).apply_endTime_eq_sideAt j η).symm.trans
          (heq.trans ((hcs i).apply_endTime_eq_sideAt j' η')))
    rcases Bool.eq_or_eq_not η' ε' with rfl | rfl
    · -- the first end of the second piece is an end of the first piece
      rcases Bool.eq_or_eq_not η ε with rfl | rfl
      · exact hp hends.symm
      · exact hq hends.symm
    · -- the second end of the second piece is an end of the first piece
      have h2 : IsPiecePair t f a b y f' (pieceEnd (t i) (a i) (b i) (y i) j' (!ε'))
          (pieceEnd (t i) (a i) (b i) (y i) j' ε') :=
        ⟨i, j', !ε', hf', rfl, by rw [Bool.not_not]⟩
      rw [← hends] at h2
      rcases Bool.eq_or_eq_not η ε with rfl | rfl
      · exact hq (hpq.eq_of_left hn hcs h2).symm
      · exact hp (hpq.symm.eq_of_left hn hcs h2).symm
  · -- a common point between the ends: the same piece, up to the period
    have hr' : u' ∉ range (t i) := fun hr' => hr (by
      have h3 := (hcs i).add_intCast_mem_range hr' (-z)
      rwa [hz, Int.cast_neg, add_neg_cancel_right] at h3)
    have hI := mem_Ioo_of_notMem_range hu hr
    have hI' := mem_Ioo_of_notMem_range hu' hr'
    have hI2 : u' ∈ Ioo (t i (j + z * m i)) (t i (j + z * m i + 1)) := by
      rw [(hcs i).t_add_mul, show j + z * (m i : ℤ) + 1 = j + 1 + z * m i by ring,
        (hcs i).t_add_mul, hz]
      exact ⟨by linarith [hI.1], by linarith [hI.2]⟩
    obtain rfl : j' = j + z * m i := (hcs i).eq_of_mem_Ioo hI' hI2
    rw [(hcs i).pieceEnd_add_mul] at hp hq
    rcases Bool.eq_or_eq_not ε' ε with rfl | rfl
    · exact hp rfl
    · exact hq rfl

/-- The ends of the pieces of a cut normal curve system in a face form a non-crossing matching
of the points of the system on the three sides of the face: the pieces are pairwise disjoint arcs
joining different sides. -/
private theorem IsNormalSystem.isTriangleMatching_isPiecePair (hn : lam.IsNormalSystem γ)
    (hcs : ∀ i, lam.IsCutStructure (γ i) (m i) (t i) (f i) (a i) (b i) (y i)) (f' : F) :
    IsTriangleMatching (fun k => lam.sideParams (⋃ i, range (γ i)) f' k)
      (IsPiecePair t f a b y f') where
  finite k := IsNormalSystem.finite_sideParams hcs f' k
  subset := fun k τ ⟨s, _, hs⟩ => hs.pos_lt_one
  symm := fun p q h => h.symm
  mem := fun p q ⟨i', j', ε, hf, hp, _⟩ => by
    have h1 := (hcs i').isSidePoint_pieceEnd j' ε
    rw [hf, ← hp] at h1
    exact ⟨_, mem_iUnion.2 ⟨i', mem_range_self _⟩, h1⟩
  ne := fun p q ⟨i', j', ε, hf, hp, hq⟩ => by
    -- a piece does not return to the side on which it starts
    have h1 : a i' j' ≠ b i' j' := fun hab =>
      hn.hasNoReturn i' (f i' j') (a i' j') (y i' j') (t i' j') (t i' (j' + 1))
        ((hcs i').strictMono (lt_add_one j')) ((hcs i').contDiffOn j').continuousOn
        ((hcs i').lift j') ((hcs i').pos_of_mem_Ioo j') ((hcs i').start j')
        (hab ▸ (hcs i').stop j')
    rw [hp, hq]
    cases ε
    · exact h1
    · exact h1.symm
  total k τ hτ := by
    obtain ⟨i', j', ⟨hf, rfl, rfl⟩ | ⟨hf, rfl, rfl⟩⟩ :=
      IsNormalSystem.exists_piece_of_mem_sideParams hcs hτ
    · exact ⟨_, i', j', false, hf, rfl, rfl⟩
    · exact ⟨_, i', j', true, hf, rfl, rfl⟩
  unique p q q' h h' := h.eq_of_left hn hcs h'
  cross p q p' q' h h' hp hq := h.not_interlaced hn hcs h' hp hq

/-- **The pieces in a face form a non-crossing matching.**  In every face the points of a cut
normal curve system on the three sides are matched in pairs by the pieces of the system in that
face, and the matching is a non-crossing matching of the triangle
(`Surface.IsTriangleMatching`). -/
theorem IsNormalSystem.exists_isTriangleMatching (hn : lam.IsNormalSystem γ)
    (hcs : ∀ i, lam.IsCutStructure (γ i) (m i) (t i) (f i) (a i) (b i) (y i)) (f' : F) :
    ∃ M : Fin 3 × ℝ → Fin 3 × ℝ → Prop,
      IsTriangleMatching (fun k => lam.sideParams (⋃ i, range (γ i)) f' k) M :=
  ⟨_, hn.isTriangleMatching_isPiecePair hcs f'⟩

/-- **The pieces in a face are paired as the numbers of points on the sides force it.**  In
every face the side and the rank of the end of a piece of a cut normal curve system are given
by the side and the rank of its start, and conversely: the pieces in the face are pairwise
disjoint arcs joining different sides, so their ends form a non-crossing matching. -/
theorem IsNormalSystem.isForcedPair (hn : lam.IsNormalSystem γ)
    (hcs : ∀ i, lam.IsCutStructure (γ i) (m i) (t i) (f i) (a i) (b i) (y i)) (i : Fin n)
    (j : ℤ) :
    IsForcedPair (fun k => (lam.sideParams (⋃ i, range (γ i)) (f i j) k).ncard) (a i j)
        (lam.sideRank (⋃ i, range (γ i)) (f i j) (a i j) (y i j (t i j) (a i j + 1))) (b i j)
        (lam.sideRank (⋃ i, range (γ i)) (f i j) (b i j) (y i j (t i (j + 1)) (b i j + 1))) ∧
      IsForcedPair (fun k => (lam.sideParams (⋃ i, range (γ i)) (f i j) k).ncard) (b i j)
        (lam.sideRank (⋃ i, range (γ i)) (f i j) (b i j) (y i j (t i (j + 1)) (b i j + 1)))
        (a i j)
        (lam.sideRank (⋃ i, range (γ i)) (f i j) (a i j) (y i j (t i j) (a i j + 1))) := by
  have hM := hn.isTriangleMatching_isPiecePair hcs (f i j)
  have key : ∀ p q : Fin 3 × ℝ, IsPiecePair t f a b y (f i j) p q →
      IsForcedPair (fun k => (lam.sideParams (⋃ i, range (γ i)) (f i j) k).ncard) p.1
        (lam.sideRank (⋃ i, range (γ i)) (f i j) p.1 p.2) q.1
        (lam.sideRank (⋃ i, range (γ i)) (f i j) q.1 q.2) := fun p q h =>
    isForcedPair_of_matching (A := fun k => lam.sideParams (⋃ i, range (γ i)) (f i j) k)
      (M := IsPiecePair t f a b y (f i j)) hM.finite hM.subset hM.symm hM.mem hM.ne hM.total
      hM.unique hM.cross h
  exact ⟨key _ _ ⟨i, j, false, rfl, rfl, rfl⟩, key _ _ ⟨i, j, true, rfl, rfl, rfl⟩⟩

end Match

end IdealTriangulation

end Surface
