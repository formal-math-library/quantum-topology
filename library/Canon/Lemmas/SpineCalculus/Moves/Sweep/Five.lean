/-
The five tetrahedra of one step of a sweep.
-/
import Canon.Lemmas.SpineCalculus.Moves.Sweep.State

/-!
# The five tetrahedra of a step

When the tetrahedron `x` of the star of `v` goes over to `w`, the flip has five names: the four
vertices of `x` by their numbers and `4` for `w`. The tetrahedron that misses `4` is `x` itself, the
one that misses the number `c` of `v` is `x` moved, and the one that misses another number is the
one over the face of `x` opposite to it. These five have, two by two, one face in common, whichever
of them are there before the step and whichever after.

## Main definitions

* `SpineCalculus.fiveIndex`, `SpineCalculus.fivePoint`, `SpineCalculus.fiveCell`,
  `SpineCalculus.fiveEdge`.

## Main results

* `SpineCalculus.roleCell_old`, `SpineCalculus.roleCell_moved`, `SpineCalculus.roleCell_over`: the
  faces of the five tetrahedra, and likewise their corners and edges.
-/

open TuraevViro TuraevViro.GluedTetrahedra Finset

noncomputable section

namespace SpineCalculus

variable {M : Type*} [TopologicalSpace M] {T : GluedTetrahedra M} {hT : T.IsQuasiRegular} {v w : M}
  {X : Finset T.Tet} {x : T.Tet} {c : Fin 4}

/-- The face at a side. -/
abbrev sideFace (T : GluedTetrahedra M) (t : T.Tet) (a : Fin 4) : T.Face :=
  (T.side.symm (t, a)).1

/-- The map of vertices from a side to the first side of its face. -/
def toFirst (T : GluedTetrahedra M) (t : T.Tet) (a : Fin 4) : Equiv.Perm (Fin 4) :=
  if (T.side.symm (t, a)).2 then (T.perm (sideFace T t a)).symm else 1

/-- A side is one of the two sides of its face. -/
theorem side_sideFace (T : GluedTetrahedra M) (t : T.Tet) (a : Fin 4) :
    T.side (sideFace T t a, (T.side.symm (t, a)).2) = (t, a) := by simp [sideFace]

/-- The opposite vertex goes to the opposite vertex of the first side. -/
theorem toFirst_apex (t : T.Tet) (a : Fin 4) :
    toFirst T t a a = (T.side (sideFace T t a, false)).2 := by
  have h := side_sideFace T t a
  rw [toFirst]
  cases hb : (T.side.symm (t, a)).2 <;> rw [hb] at h
  · simp [h]
  · simp only [if_true]
    rw [Equiv.symm_apply_eq, T.perm_apex, h]

/-- The other vertices keep their points. -/
theorem cornerPoint_toFirst (hT : T.IsQuasiRegular) {t : T.Tet} {a b : Fin 4} (hb : b ≠ a) :
    cornerPoint hT (T.side (sideFace T t a, false)).1 (toFirst T t a b) = cornerPoint hT t b := by
  have h := side_sideFace T t a
  rw [toFirst]
  cases hi : (T.side.symm (t, a)).2 <;> rw [hi] at h
  · simp [h]
  · simp only [if_true]
    have hne : (T.perm (sideFace T t a)).symm b ≠ (T.side (sideFace T t a, false)).2 := by
      rw [Ne, Equiv.symm_apply_eq, T.perm_apex, h]
      exact hb
    have h' := cornerPoint_perm hT _ hne
    rw [Equiv.apply_symm_apply, h] at h'
    exact h'.symm

/-- The edges on the side keep their names. -/
theorem edgeOf_toFirst {t : T.Tet} {a b d : Fin 4} (hbd : b ≠ d) (hb : b ≠ a) (hd : d ≠ a) :
    edgeOf T (T.side (sideFace T t a, false)).1 (toFirst T t a b) (toFirst T t a d) =
      edgeOf T t b d := by
  have h := side_sideFace T t a
  rw [toFirst]
  cases hi : (T.side.symm (t, a)).2 <;> rw [hi] at h
  · simp [h]
  · simp only [if_true]
    have hne : ∀ {e : Fin 4}, e ≠ a →
        (T.perm (sideFace T t a)).symm e ≠ (T.side (sideFace T t a, false)).2 := fun he => by
      rw [Ne, Equiv.symm_apply_eq, T.perm_apex, h]
      exact he
    have h' := edgeOf_perm (T := T) (sideFace T t a) (a := (T.perm (sideFace T t a)).symm b)
      (b := (T.perm (sideFace T t a)).symm d) ((T.perm _).symm.injective.ne hbd) (hne hb) (hne hd)
    rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply, h] at h'
    exact h'.symm

/-- The side opposite a vertex other than that at `v` is in a face at `v`. -/
theorem isConeFace_sideFace (hc : cornerPoint hT x c = v) {i : Fin 4} (hi : i ≠ c) :
    IsConeFace hT v (sideFace T x i) :=
  ⟨toFirst T x i c, fun h => hi ((toFirst T x i).injective (h.trans (toFirst_apex x i).symm)).symm,
    (cornerPoint_toFirst hT hi.symm).trans hc⟩

/-- The vertex at `v` of such a face. -/
theorem coneIndex_sideFace (hc : cornerPoint hT x c = v) {i : Fin 4} (hi : i ≠ c)
    (h : IsConeFace hT v (sideFace T x i)) : coneIndex hT v h = toFirst T x i c :=
  cornerPoint_injective hT _
    ((coneIndex_spec h).2.trans ((cornerPoint_toFirst hT hi.symm).trans hc).symm)

variable (T x c) in
/-- The number, in the tetrahedron that misses the name `a`, of the vertex named `n`. -/
def fiveIndex (a n : Fin 5) : Fin 4 :=
  if ha : a = 4 then (if hn : n = 4 then 0 else n.castLT (by omega))
  else
    let i : Fin 4 := a.castLT (by omega)
    let j : Fin 4 := if hn : n = 4 then i else n.castLT (by omega)
    if i = c then j else toFirst T x i j

variable (hT x w) in
/-- The point of a name. -/
def fivePoint (n : Fin 5) : M :=
  if hn : n = 4 then w else cornerPoint hT x (n.castLT (by omega))

variable (T x c) in
/-- The face that the tetrahedra missing the names `a` and `b` have in common. -/
def fiveCell (a b : Fin 5) : SplitCell T :=
  if ha : a = 4 then
    .inl (sideFace T x (if hb : b = 4 then 0 else b.castLT (by omega)), false)
  else
    let i : Fin 4 := a.castLT (by omega)
    if hb : b = 4 then .inl (sideFace T x i, false)
    else
      let j : Fin 4 := b.castLT (by omega)
      if i = c then .inl (sideFace T x j, true)
      else if j = c then .inl (sideFace T x i, true)
      else .inr (edgeOf T x c (2 - i - j - c))

variable (T x c) in
/-- The edge between two names. -/
def fiveEdge (m n : Fin 5) : SplitEdge T :=
  if hm : m = 4 then
    if hn : n = 4 then .inr ()
    else if n.castLT (by omega) = c then .inr ()
    else .inl (edgeOf T x c (n.castLT (by omega)), true)
  else
    if hn : n = 4 then
      if m.castLT (by omega) = c then .inr ()
      else .inl (edgeOf T x c (m.castLT (by omega)), true)
    else .inl (edgeOf T x (m.castLT (by omega)) (n.castLT (by omega)), false)

/-- A name other than `4` is the number of a vertex. -/
theorem exists_castSucc {n : Fin 5} (hn : n ≠ 4) : ∃ j : Fin 4, n = j.castSucc := by
  revert n
  decide

/-- The number of a vertex is not the name `4`. -/
theorem castSucc_ne_four (j : Fin 4) : j.castSucc ≠ (4 : Fin 5) := by
  revert j
  decide

/-- The face of two names does not depend on their order. -/
theorem fiveCell_comm (a b : Fin 5) (h : a ≠ b) : fiveCell T x c a b = fiveCell T x c b a := by
  by_cases ha : a = 4 <;> by_cases hb : b = 4
  · exact absurd (ha.trans hb.symm) h
  · obtain ⟨j, rfl⟩ := exists_castSucc hb
    simp [fiveCell, ha, castSucc_ne_four]
  · obtain ⟨i, rfl⟩ := exists_castSucc ha
    simp [fiveCell, hb, castSucc_ne_four]
  · obtain ⟨i, rfl⟩ := exists_castSucc ha
    obtain ⟨j, rfl⟩ := exists_castSucc hb
    have hij : i ≠ j := fun e => h (e ▸ rfl)
    simp only [fiveCell, castSucc_ne_four, dite_false, Fin.castLT_castSucc]
    by_cases hic : i = c <;> by_cases hjc : j = c <;> simp only [hic, hjc, if_true, if_false]
    · rw [show 2 - i - j - c = 2 - j - i - c by abel]

/-- The corners of `x`, as the tetrahedron that misses `4`. -/
theorem roleCorner_old (hx : x ∉ X) {n : Fin 5} (hn : n ≠ 4) :
    roleCorner w (.inl ⟨x, hx⟩ : SplitRole hT v X) (fiveIndex T x c 4 n) = fivePoint hT w x n := by
  obtain ⟨j, rfl⟩ := exists_castSucc hn
  simp [roleCorner, fiveIndex, fivePoint, castSucc_ne_four]

/-- The corners of `x` moved, as the tetrahedron that misses the number of `v`. -/
theorem roleCorner_moved (hx : x ∈ X) (hc : cornerPoint hT x c = v) {n : Fin 5}
    (hn : n ≠ c.castSucc) :
    roleCorner w (.inr (.inl ⟨x, hx⟩) : SplitRole hT v X) (fiveIndex T x c c.castSucc n) =
      fivePoint hT w x n := by
  by_cases h4 : n = 4
  · simp [roleCorner, fiveIndex, fivePoint, castSucc_ne_four, h4, hc]
  · obtain ⟨j, rfl⟩ := exists_castSucc h4
    have hjc : cornerPoint hT x j ≠ v := fun h =>
      hn (congrArg Fin.castSucc (cornerPoint_injective hT x (h.trans hc.symm)))
    simp [roleCorner, fiveIndex, fivePoint, castSucc_ne_four, hjc]

/-- The corners of the tetrahedron over a face of `x`. -/
theorem roleCorner_over {i : Fin 4} (hi : i ≠ c) (hf : IsCutFace hT v X (sideFace T x i))
    {n : Fin 5} (hn : n ≠ i.castSucc) :
    roleCorner w (.inr (.inr ⟨_, hf⟩) : SplitRole hT v X) (fiveIndex T x c i.castSucc n) =
      fivePoint hT w x n := by
  by_cases h4 : n = 4
  · simp [roleCorner, fiveIndex, fivePoint, castSucc_ne_four, h4, hi, toFirst_apex]
  · obtain ⟨j, rfl⟩ := exists_castSucc h4
    have hji : j ≠ i := fun e => hn (e ▸ rfl)
    have hap : toFirst T x i j ≠ (T.side (sideFace T x i, false)).2 :=
      toFirst_apex x i ▸ (toFirst T x i).injective.ne hji
    simp [roleCorner, fiveIndex, fivePoint, castSucc_ne_four, hi, hap, cornerPoint_toFirst hT hji]

/-- The faces of `x`. -/
theorem roleCell_old (hx : x ∉ X) {n : Fin 5} (hn : n ≠ 4) :
    roleCell (.inl ⟨x, hx⟩ : SplitRole hT v X) (fiveIndex T x c 4 n) = fiveCell T x c 4 n := by
  obtain ⟨j, rfl⟩ := exists_castSucc hn
  simp [roleCell, fiveIndex, fiveCell, castSucc_ne_four, sideFace]

/-- The faces of `x` moved. -/
theorem roleCell_moved (hx : x ∈ X) (hc : cornerPoint hT x c = v) {n : Fin 5}
    (hn : n ≠ c.castSucc) :
    roleCell (.inr (.inl ⟨x, hx⟩) : SplitRole hT v X) (fiveIndex T x c c.castSucc n) =
      fiveCell T x c c.castSucc n := by
  by_cases h4 : n = 4
  · simp [roleCell, fiveIndex, fiveCell, castSucc_ne_four, h4, hc, sideFace]
  · obtain ⟨j, rfl⟩ := exists_castSucc h4
    have hjc : cornerPoint hT x j ≠ v := fun h =>
      hn (congrArg Fin.castSucc (cornerPoint_injective hT x (h.trans hc.symm)))
    simp [roleCell, fiveIndex, fiveCell, castSucc_ne_four, hjc, sideFace]

/-- The faces of the tetrahedron over a face of `x`. -/
theorem roleCell_over (hc : cornerPoint hT x c = v) {i : Fin 4} (hi : i ≠ c)
    (hf : IsCutFace hT v X (sideFace T x i)) {n : Fin 5} (hn : n ≠ i.castSucc) :
    roleCell (.inr (.inr ⟨_, hf⟩) : SplitRole hT v X) (fiveIndex T x c i.castSucc n) =
      fiveCell T x c i.castSucc n := by
  by_cases h4 : n = 4
  · simp [roleCell, fiveIndex, fiveCell, castSucc_ne_four, h4, hi, toFirst_apex]
  obtain ⟨j, rfl⟩ := exists_castSucc h4
  have hji : j ≠ i := fun e => hn (e ▸ rfl)
  have hap : toFirst T x i j ≠ (T.side (sideFace T x i, false)).2 :=
    toFirst_apex x i ▸ (toFirst T x i).injective.ne hji
  simp only [roleCell, fiveIndex, fiveCell, castSucc_ne_four, dite_false, Fin.castLT_castSucc, hi,
    if_false, hap, coneIndex_sideFace hc hi hf.1, (toFirst T x i).injective.eq_iff]
  by_cases hjc : j = c
  · simp [hjc]
  · simp only [hjc, if_false]
    obtain ⟨hki, hkj, hkc⟩ := fourth_spec i j c hji.symm hi hjc
    refine congrArg Sum.inr ?_
    rw [← edgeOf_toFirst (T := T) (t := x) (a := i) hkc.symm hi.symm hki]
    refine congrArg _ ?_
    rw [← toFirst_apex x i]
    have hperm : ∀ σ : Equiv.Perm (Fin 4), ∀ i j c k : Fin 4, i ≠ j → i ≠ c → j ≠ c →
        k = 2 - i - j - c → 2 - σ j - σ i - σ c = σ k := fun σ i j c k h1 h2 h3 hk => by
      obtain ⟨h4, h5, h6⟩ := fourth_spec (σ j) (σ i) (σ c) (σ.injective.ne h1.symm)
        (σ.injective.ne h3) (σ.injective.ne h2)
      obtain ⟨l, hl⟩ := σ.surjective (2 - σ j - σ i - σ c)
      rw [← hl] at h4 h5 h6 ⊢
      subst hk
      have hlj : l ≠ j := fun e => h4 (e ▸ rfl)
      have hli : l ≠ i := fun e => h5 (e ▸ rfl)
      have hlc : l ≠ c := fun e => h6 (e ▸ rfl)
      congr 1
      exact (by decide : ∀ i j c l : Fin 4, i ≠ j → i ≠ c → j ≠ c → l ≠ j → l ≠ i → l ≠ c →
        l = 2 - i - j - c) i j c l h1 h2 h3 hlj hli hlc
    exact hperm _ i j c _ hji.symm hi hjc rfl

/-- The edges of `x`. -/
theorem roleEdge_old (hx : x ∉ X) {m n : Fin 5} (hm : m ≠ 4) (hn : n ≠ 4) :
    roleEdge (.inl ⟨x, hx⟩ : SplitRole hT v X) (fiveIndex T x c 4 m) (fiveIndex T x c 4 n) =
      fiveEdge T x c m n := by
  obtain ⟨i, rfl⟩ := exists_castSucc hm
  obtain ⟨j, rfl⟩ := exists_castSucc hn
  simp [roleEdge, fiveIndex, fiveEdge, castSucc_ne_four]

/-- The edges of `x` moved. -/
theorem roleEdge_moved (hx : x ∈ X) (hc : cornerPoint hT x c = v) {m n : Fin 5}
    (hm : m ≠ c.castSucc) (hn : n ≠ c.castSucc) (hmn : m ≠ n) :
    roleEdge (.inr (.inl ⟨x, hx⟩) : SplitRole hT v X) (fiveIndex T x c c.castSucc m)
        (fiveIndex T x c c.castSucc n) = fiveEdge T x c m n := by
  have hne : ∀ j : Fin 4, j.castSucc ≠ c.castSucc → j ≠ c ∧ cornerPoint hT x j ≠ v := fun j h =>
    ⟨fun e => h (e ▸ rfl),
      fun e => h (congrArg Fin.castSucc (cornerPoint_injective hT x (e.trans hc.symm)))⟩
  by_cases hm4 : m = 4 <;> by_cases hn4 : n = 4
  · exact absurd (hm4.trans hn4.symm) hmn
  · obtain ⟨j, rfl⟩ := exists_castSucc hn4
    simp [roleEdge, fiveIndex, fiveEdge, castSucc_ne_four, hm4, hc, (hne j hn).1]
  · obtain ⟨i, rfl⟩ := exists_castSucc hm4
    simp [roleEdge, fiveIndex, fiveEdge, castSucc_ne_four, hn4, hc, (hne i hm).1,
      edgeOf_swap x c i]
  · obtain ⟨i, rfl⟩ := exists_castSucc hm4
    obtain ⟨j, rfl⟩ := exists_castSucc hn4
    simp [roleEdge, fiveIndex, fiveEdge, castSucc_ne_four, (hne i hm).2, (hne j hn).2]

/-- The edges of the tetrahedron over a face of `x`. -/
theorem roleEdge_over (hc : cornerPoint hT x c = v) {i : Fin 4} (hi : i ≠ c)
    (hf : IsCutFace hT v X (sideFace T x i)) {m n : Fin 5} (hm : m ≠ i.castSucc)
    (hn : n ≠ i.castSucc) (hmn : m ≠ n) :
    roleEdge (.inr (.inr ⟨_, hf⟩) : SplitRole hT v X) (fiveIndex T x c i.castSucc m)
        (fiveIndex T x c i.castSucc n) = fiveEdge T x c m n := by
  have hne : ∀ j : Fin 4, j.castSucc ≠ i.castSucc → j ≠ i ∧
      toFirst T x i j ≠ (T.side (sideFace T x i, false)).2 := fun j h =>
    ⟨fun e => h (e ▸ rfl),
      toFirst_apex x i ▸ (toFirst T x i).injective.ne fun e : j = i => h (e ▸ rfl)⟩
  by_cases hm4 : m = 4 <;> by_cases hn4 : n = 4
  · exact absurd (hm4.trans hn4.symm) hmn
  · obtain ⟨j, rfl⟩ := exists_castSucc hn4
    by_cases hjc : j = c
    · simp [roleEdge, fiveIndex, fiveEdge, castSucc_ne_four, hm4, hi, toFirst_apex,
        coneIndex_sideFace hc hi hf.1, hjc]
    · simp [roleEdge, fiveIndex, fiveEdge, castSucc_ne_four, hm4, hi, toFirst_apex,
        coneIndex_sideFace hc hi hf.1, hjc,
        edgeOf_toFirst (T := T) (t := x) (Ne.symm hjc) hi.symm (hne j hn).1]
  · obtain ⟨j, rfl⟩ := exists_castSucc hm4
    by_cases hjc : j = c
    · simp [roleEdge, fiveIndex, fiveEdge, castSucc_ne_four, hn4, hi, toFirst_apex,
        coneIndex_sideFace hc hi hf.1, hjc, (hjc ▸ (hne j hm).2 : _)]
    · simp [roleEdge, fiveIndex, fiveEdge, castSucc_ne_four, hn4, hi, toFirst_apex,
        coneIndex_sideFace hc hi hf.1, hjc, (hne j hm).2,
        edgeOf_toFirst (T := T) (t := x) (Ne.symm hjc) hi.symm (hne j hm).1]
  · obtain ⟨p, rfl⟩ := exists_castSucc hm4
    obtain ⟨q, rfl⟩ := exists_castSucc hn4
    have hpq : p ≠ q := fun e => hmn (e ▸ rfl)
    simp [roleEdge, fiveIndex, fiveEdge, castSucc_ne_four, hi, (hne p hm).2, (hne q hn).2,
      edgeOf_toFirst (T := T) (t := x) hpq (hne p hm).1 (hne q hn).1]

/-- Each of the five numberings is one-to-one away from the missed name. -/
theorem fiveIndex_injOn {a m n : Fin 5} (hm : m ≠ a) (hn : n ≠ a)
    (h : fiveIndex T x c a m = fiveIndex T x c a n) : m = n := by
  by_cases ha : a = 4
  · subst ha
    obtain ⟨i, rfl⟩ := exists_castSucc hm
    obtain ⟨j, rfl⟩ := exists_castSucc hn
    simpa [fiveIndex, castSucc_ne_four] using h
  obtain ⟨i, rfl⟩ := exists_castSucc ha
  have key : ∀ p : Fin 5, p ≠ i.castSucc →
      (if hp : p = 4 then i else p.castLT (by omega)) = i → p = 4 := fun p hp h => by
    by_contra hp4
    obtain ⟨j, rfl⟩ := exists_castSucc hp4
    simp [castSucc_ne_four] at h
    exact hp (h ▸ rfl)
  have h' : (if hp : m = 4 then i else m.castLT (by omega)) =
      (if hp : n = 4 then i else n.castLT (by omega)) := by
    simp only [fiveIndex, castSucc_ne_four, dite_false, Fin.castLT_castSucc] at h
    by_cases hic : i = c
    · rw [if_pos hic, if_pos hic] at h
      exact h
    · rw [if_neg hic, if_neg hic] at h
      exact (toFirst T x i).injective h
  by_cases hm4 : m = 4
  · rw [dif_pos hm4] at h'
    exact hm4.trans (key n hn h'.symm).symm
  by_cases hn4 : n = 4
  · rw [dif_pos hn4] at h'
    exact (key m hm h').trans hn4.symm
  rw [dif_neg hm4, dif_neg hn4] at h'
  exact Fin.ext (congrArg Fin.val h' : (m.castLT _).val = (n.castLT _).val)

end SpineCalculus
