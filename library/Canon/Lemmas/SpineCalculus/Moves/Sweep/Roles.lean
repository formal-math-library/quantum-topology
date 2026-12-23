/-
The tetrahedra that one step of a sweep exchanges.
-/
import Canon.Lemmas.SpineCalculus.Moves.Sweep.Five

/-!
# The tetrahedra exchanged in a step

Of the five tetrahedra of a step, those are present at a set `Z` whose description fits it. The
others are the same before and after the step.

## Main definitions

* `SpineCalculus.IsPresentName`, `SpineCalculus.stepRole`, `SpineCalculus.keepRole`,
  `SpineCalculus.stepNames`.

## Main results

* `SpineCalculus.stepNames_spec`: the names of the tetrahedra before and after.
* `SpineCalculus.exists_stepRole_or_keepRole`: every tetrahedron after the step is new or kept.
-/

open TuraevViro TuraevViro.GluedTetrahedra Finset

noncomputable section

namespace SpineCalculus

variable {M : Type*} [TopologicalSpace M] {T : GluedTetrahedra M} {hT : T.IsQuasiRegular} {v w : M}
  {X Z : Finset T.Tet} {x : T.Tet} {c : Fin 4}

variable (hT v x c) in
/-- The tetrahedron that misses the name `a` is one of the split along `Z`. -/
def IsPresentName (Z : Finset T.Tet) (a : Fin 5) : Prop :=
  (a = 4 ∧ x ∉ Z) ∨ (a = c.castSucc ∧ x ∈ Z) ∨
    ∃ i : Fin 4, a = i.castSucc ∧ i ≠ c ∧ IsCutFace hT v Z (sideFace T x i)

/-- The name of the tetrahedron over a face is not `4` and not that of `v`. -/
theorem IsPresentName.cases {a : Fin 5} (h : IsPresentName hT v x c Z a) :
    (a = 4 ∧ x ∉ Z) ∨ (a ≠ 4 ∧ a = c.castSucc ∧ x ∈ Z) ∨
      ∃ i : Fin 4, a ≠ 4 ∧ a ≠ c.castSucc ∧ a = i.castSucc ∧ i ≠ c ∧
        IsCutFace hT v Z (sideFace T x i) := by
  rcases h with h | ⟨h, h'⟩ | ⟨i, h, h', h''⟩
  · exact .inl h
  · exact .inr (.inl ⟨h ▸ castSucc_ne_four c, h, h'⟩)
  · exact .inr (.inr ⟨i, h ▸ castSucc_ne_four i,
      fun e => h' (Fin.castSucc_injective _ (h.symm.trans e)), h, h', h''⟩)

open Classical in
/-- The tetrahedron of the split that misses the name `a`. -/
def stepRole {a : Fin 5} (h : IsPresentName hT v x c Z a) : SplitRole hT v Z :=
  if h4 : a = 4 then .inl ⟨x, (h.cases.resolve_right (by
    rintro (⟨h', -⟩ | ⟨i, h', -⟩) <;> exact h' h4)).2⟩
  else if hc : a = c.castSucc then
    .inr (.inl ⟨x, ((h.cases.resolve_left fun e => h4 e.1).resolve_right
    fun ⟨i, _, h', _⟩ => h' hc).2.2⟩)
  else
    have h' := (h.cases.resolve_left fun e => h4 e.1).resolve_left fun e => hc e.2.1
    .inr (.inr ⟨sideFace T x h'.choose, h'.choose_spec.2.2.2.2⟩)

/-- The corners of the tetrahedra of a step are the points of the names. -/
theorem roleCorner_stepRole (hc : cornerPoint hT x c = v) {a n : Fin 5}
    (h : IsPresentName hT v x c Z a) (hn : n ≠ a) :
    roleCorner w (stepRole h) (fiveIndex T x c a n) = fivePoint hT w x n := by
  rcases h.cases with ⟨rfl, h'⟩ | ⟨h4, rfl, h'⟩ | ⟨i, h4, hac, rfl, hi, h'⟩
  · rw [stepRole, dif_pos rfl]
    exact roleCorner_old h' hn
  · rw [stepRole, dif_neg h4, dif_pos rfl]
    exact roleCorner_moved h' hc hn
  · rw [stepRole, dif_neg h4, dif_neg hac]
    have hch : ∀ j : Fin 4, i.castSucc = j.castSucc → j = i := fun j hj =>
      (Fin.castSucc_injective _ hj).symm
    simp only [hch _ ((h.cases.resolve_left fun e => h4 e.1).resolve_left
      fun e => hac e.2.1).choose_spec.2.2.1]
    exact roleCorner_over hi h' hn

/-- The faces of the tetrahedra of a step. -/
theorem roleCell_stepRole (hc : cornerPoint hT x c = v) {a n : Fin 5}
    (h : IsPresentName hT v x c Z a) (hn : n ≠ a) :
    roleCell (stepRole h) (fiveIndex T x c a n) = fiveCell T x c a n := by
  rcases h.cases with ⟨rfl, h'⟩ | ⟨h4, rfl, h'⟩ | ⟨i, h4, hac, rfl, hi, h'⟩
  · rw [stepRole, dif_pos rfl]
    exact roleCell_old h' hn
  · rw [stepRole, dif_neg h4, dif_pos rfl]
    exact roleCell_moved h' hc hn
  · rw [stepRole, dif_neg h4, dif_neg hac]
    have hch : ∀ j : Fin 4, i.castSucc = j.castSucc → j = i := fun j hj =>
      (Fin.castSucc_injective _ hj).symm
    simp only [hch _ ((h.cases.resolve_left fun e => h4 e.1).resolve_left
      fun e => hac e.2.1).choose_spec.2.2.1]
    exact roleCell_over hc hi h' hn

/-- The edges of the tetrahedra of a step. -/
theorem roleEdge_stepRole (hc : cornerPoint hT x c = v) {a m n : Fin 5}
    (h : IsPresentName hT v x c Z a) (hm : m ≠ a) (hn : n ≠ a) (hmn : m ≠ n) :
    roleEdge (stepRole h) (fiveIndex T x c a m) (fiveIndex T x c a n) = fiveEdge T x c m n := by
  rcases h.cases with ⟨rfl, h'⟩ | ⟨h4, rfl, h'⟩ | ⟨i, h4, hac, rfl, hi, h'⟩
  · rw [stepRole, dif_pos rfl]
    exact roleEdge_old h' hm hn
  · rw [stepRole, dif_neg h4, dif_pos rfl]
    exact roleEdge_moved h' hc hm hn hmn
  · rw [stepRole, dif_neg h4, dif_neg hac]
    have hch : ∀ j : Fin 4, i.castSucc = j.castSucc → j = i := fun j hj =>
      (Fin.castSucc_injective _ hj).symm
    simp only [hch _ ((h.cases.resolve_left fun e => h4 e.1).resolve_left
      fun e => hac e.2.1).choose_spec.2.2.1]
    exact roleEdge_over hc hi h' hm hn hmn

/-- Different names stand for different tetrahedra. -/
theorem stepRole_injective (hT' : T.IsQuasiRegular) {a b : Fin 5}
    (ha : IsPresentName hT v x c Z a) (hb : IsPresentName hT v x c Z b)
    (h : stepRole ha = stepRole hb) : a = b := by
  have hfi : ∀ {i j : Fin 4}, sideFace T x i = sideFace T x j → i = j := by
    intro i j hij
    by_contra hne
    have h1 := side_sideFace T x i
    have h2 := side_sideFace T x j
    rw [hij] at h1
    have : (T.side.symm (x, i)).2 ≠ (T.side.symm (x, j)).2 := fun e => by
      rw [e] at h1
      exact hne (congrArg Prod.snd (h1.symm.trans h2))
    refine otherSide_fst_ne hT' (x, i) ?_
    show (T.side (sideFace T x i, !(T.side.symm (x, i)).2)).1 = x
    have hb' : (T.side.symm (x, j)).2 = !(T.side.symm (x, i)).2 := by
      revert this
      cases (T.side.symm (x, i)).2 <;> cases (T.side.symm (x, j)).2 <;> simp
    rw [hb', ← hij] at h2
    exact congrArg Prod.fst h2
  rcases ha.cases with ⟨rfl, h'⟩ | ⟨h4, rfl, h'⟩ | ⟨i, h4, hac, rfl, hi, h'⟩ <;>
    rcases hb.cases with ⟨rfl, g'⟩ | ⟨g4, rfl, g'⟩ | ⟨j, g4, gac, rfl, hj, g'⟩
  all_goals first
    | rfl
    | exact absurd g' (by assumption)
    | exact absurd h' (by assumption)
    | (simp [stepRole, *] at h; done)
    | skip
  rw [stepRole, dif_neg h4, dif_neg hac, stepRole, dif_neg g4, dif_neg gac] at h
  have hch : ∀ i j : Fin 4, i.castSucc = j.castSucc → j = i := fun i j hj =>
    (Fin.castSucc_injective _ hj).symm
  have e := congrArg Subtype.val (Sum.inr_injective (Sum.inr_injective h))
  simp only [hch _ _ ((ha.cases.resolve_left fun e => h4 e.1).resolve_left
      fun e => hac e.2.1).choose_spec.2.2.1,
    hch _ _ ((hb.cases.resolve_left fun e => g4 e.1).resolve_left
      fun e => gac e.2.1).choose_spec.2.2.1] at e
  rw [hfi e]

open Classical in
variable (T x c X) in
/-- The names of the tetrahedra before the step: `4`, and the faces of `x` behind which lies a
tetrahedron of `X`. -/
def stepNames : Finset (Fin 5) :=
  univ.filter fun a => a = 4 ∨
    ∃ i : Fin 4, a = i.castSucc ∧ i ≠ c ∧ (T.neighbourSide x i).1 ∈ X

open Classical in
/-- A face of `x` at `v` is between `Z` and the rest according to the two sides. -/
theorem isCutFace_sideFace_iff (hc : cornerPoint hT x c = v) {i : Fin 4} (hi : i ≠ c) :
    IsCutFace hT v Z (sideFace T x i) ↔ (x ∈ Z ↔ (T.neighbourSide x i).1 ∉ Z) := by
  rw [IsCutFace, and_iff_right (isConeFace_sideFace hc hi)]
  have h := side_sideFace T x i
  cases hb : (T.side.symm (x, i)).2 <;> rw [hb] at h
  · have h' := T.neighbourSide_side_false (sideFace T x i)
    rw [h] at h'
    rw [h, ← h']
  · have h' := T.neighbourSide_side_true (sideFace T x i)
    rw [h] at h'
    rw [h, ← h']
    by_cases h1 : x ∈ Z <;> by_cases h2 : (T.neighbourSide x i).1 ∈ Z <;> simp [h1, h2]

open Classical in
/-- The names of the tetrahedra before the step are those present at `X`, and the others those
present afterwards. -/
theorem stepNames_spec (hc : cornerPoint hT x c = v) (hx : x ∉ X) (a : Fin 5) :
    (a ∈ stepNames T X x c → IsPresentName hT v x c X a) ∧
      (a ∉ stepNames T X x c → IsPresentName hT v x c (insert x X) a) := by
  classical
  have hnb : ∀ i : Fin 4, (T.neighbourSide x i).1 ≠ x := fun i => neighbourSide_fst_ne hT x i
  simp only [stepNames, mem_filter, mem_univ, true_and]
  constructor
  · rintro (rfl | ⟨i, rfl, hi, h⟩)
    · exact .inl ⟨rfl, hx⟩
    · exact .inr (.inr ⟨i, rfl, hi, (isCutFace_sideFace_iff hc hi).2 (by simp [hx, h])⟩)
  · intro h
    rw [not_or] at h
    obtain ⟨i, rfl⟩ := exists_castSucc h.1
    by_cases hi : i = c
    · exact .inr (.inl ⟨hi ▸ rfl, mem_insert_self _ _⟩)
    · refine .inr (.inr ⟨i, rfl, hi, (isCutFace_sideFace_iff hc hi).2 ?_⟩)
      simp only [mem_insert_self, true_iff, mem_insert, not_or]
      exact ⟨hnb i, fun h' => h.2 ⟨i, rfl, hi, h'⟩⟩

open Classical in
/-- A face between `X` and the rest that is no side of `x` stays one when `x` goes over. -/
theorem isCutFace_insert_iff {f : T.Face}
    (h0 : (T.side (f, false)).1 ≠ x) (h1 : (T.side (f, true)).1 ≠ x) :
    IsCutFace hT v (insert x X) f ↔ IsCutFace hT v X f := by
  simp [IsCutFace, h0, h1]

open Classical in
/-- A tetrahedron of the split along `X` that is none of the five, as one of the split
afterwards. -/
def keepRole (hc : cornerPoint hT x c = v) (hx : x ∉ X) (r : SplitRole hT v X)
    (h : ∀ a (ha : IsPresentName hT v x c X a), stepRole ha ≠ r) :
    SplitRole hT v (insert x X) :=
  match r, h with
  | .inl u, h => .inl ⟨u.1, fun hu => by
      rcases mem_insert.1 hu with hu | hu
      · exact h 4 (.inl ⟨rfl, hx⟩) (by simp [stepRole, ← hu])
      · exact u.2 hu⟩
  | .inr (.inl u), _ => .inr (.inl ⟨u.1, mem_insert_of_mem u.2⟩)
  | .inr (.inr f), h => .inr (.inr ⟨f.1, by
      have hf : ∀ i, sideFace T x i ≠ f.1 := fun i hi => by
        by_cases hic : i = c
        · have := not_isConeFace_of_cornerPoint_eq (hT := hT) (u := x) (a := i) (hic ▸ hc)
          rw [show (T.side.symm (x, i)).1 = f.1 from hi] at this
          exact this f.2.1
        have ha : IsPresentName hT v x c X i.castSucc := .inr (.inr ⟨i, rfl, hic, hi ▸ f.2⟩)
        refine h _ ha ?_
        have h4 := castSucc_ne_four i
        have hac : i.castSucc ≠ c.castSucc := fun e => hic (Fin.castSucc_injective _ e)
        have hch : ∀ j : Fin 4, i.castSucc = j.castSucc → j = i := fun j hj =>
          (Fin.castSucc_injective _ hj).symm
        rw [stepRole, dif_neg h4, dif_neg hac]
        exact congrArg (fun g => Sum.inr (Sum.inr g)) (Subtype.ext (by
          simp only [hch _ ((ha.cases.resolve_left fun e => h4 e.1).resolve_left
            fun e => hac e.2.1).choose_spec.2.2.1, hi]))
      refine (isCutFace_insert_iff ?_ ?_).2 f.2 <;> intro he
      · exact hf (T.side (f.1, false)).2 (by rw [sideFace, ← he]; simp)
      · exact hf (T.side (f.1, true)).2 (by rw [sideFace, ← he]; simp)⟩)

variable {r : SplitRole hT v X}

/-- A kept tetrahedron keeps its corners. -/
theorem roleCorner_keepRole (hc : cornerPoint hT x c = v) (hx : x ∉ X)
    (h : ∀ a (ha : IsPresentName hT v x c X a), stepRole ha ≠ r) (b : Fin 4) :
    roleCorner w (keepRole hc hx r h) b = roleCorner w r b := by
  rcases r with u | u | f <;> rfl

/-- A kept tetrahedron keeps its faces. -/
theorem roleCell_keepRole (hc : cornerPoint hT x c = v) (hx : x ∉ X)
    (h : ∀ a (ha : IsPresentName hT v x c X a), stepRole ha ≠ r) (b : Fin 4) :
    roleCell (keepRole hc hx r h) b = roleCell r b := by
  rcases r with u | u | f <;> rfl

/-- A kept tetrahedron keeps its edges. -/
theorem roleEdge_keepRole (hc : cornerPoint hT x c = v) (hx : x ∉ X)
    (h : ∀ a (ha : IsPresentName hT v x c X a), stepRole ha ≠ r) (b d : Fin 4) :
    roleEdge (keepRole hc hx r h) b d = roleEdge r b d := by
  rcases r with u | u | f <;> rfl

/-- What a split tetrahedron is, without the set along which the split is: an old or a moved
tetrahedron or one over a face. -/
def roleName : SplitRole hT v Z → (T.Tet × Bool) ⊕ T.Face
  | .inl u => .inl (u.1, false)
  | .inr (.inl u) => .inl (u.1, true)
  | .inr (.inr f) => .inr f.1

/-- A split tetrahedron is known from what it is. -/
theorem roleName_injective : Function.Injective (roleName (hT := hT) (v := v) (Z := Z)) := by
  rintro (a | a | a) (b | b | b) h <;>
    simp only [roleName, reduceCtorEq, Sum.inl.injEq, Sum.inr.injEq, Prod.mk.injEq,
      Bool.false_eq_true, Bool.true_eq_false, and_false, and_true] at h
  all_goals first
    | exact congrArg Sum.inl (Subtype.ext h)
    | exact congrArg (fun g => Sum.inr (Sum.inl g)) (Subtype.ext h)
    | exact congrArg (fun g => Sum.inr (Sum.inr g)) (Subtype.ext h)

/-- A kept tetrahedron is what it was. -/
theorem roleName_keepRole (hc : cornerPoint hT x c = v) (hx : x ∉ X)
    (h : ∀ a (ha : IsPresentName hT v x c X a), stepRole ha ≠ r) :
    roleName (keepRole hc hx r h) = roleName r := by
  rcases r with u | u | f <;> rfl

/-- Which tetrahedra are those of the names. -/
theorem roleName_stepRole {a : Fin 5} (h : IsPresentName hT v x c Z a) :
    (roleName (stepRole h) = .inl (x, false) ∧ a = 4) ∨
      (roleName (stepRole h) = .inl (x, true) ∧ a = c.castSucc) ∨
      ∃ i : Fin 4, roleName (stepRole h) = .inr (sideFace T x i) ∧ a = i.castSucc ∧ i ≠ c ∧
        IsCutFace hT v Z (sideFace T x i) := by
  rcases h.cases with ⟨rfl, h'⟩ | ⟨h4, rfl, h'⟩ | ⟨i, h4, hac, rfl, hi, h'⟩
  · exact .inl ⟨by simp [stepRole, roleName], rfl⟩
  · exact .inr (.inl ⟨by simp [stepRole, roleName, h4], rfl⟩)
  · refine .inr (.inr ⟨i, ?_, rfl, hi, h'⟩)
    have hch : ∀ j : Fin 4, i.castSucc = j.castSucc → j = i := fun j hj =>
      (Fin.castSucc_injective _ hj).symm
    rw [stepRole, dif_neg h4, dif_neg hac]
    simp only [roleName, hch _ ((h.cases.resolve_left fun e => h4 e.1).resolve_left
      fun e => hac e.2.1).choose_spec.2.2.1]

open Classical in
/-- Every tetrahedron after the step is one of the five or is kept. -/
theorem exists_stepRole_or_keepRole (hc : cornerPoint hT x c = v) (hx : x ∉ X)
    (r' : SplitRole hT v (insert x X)) :
    (∃ a, ∃ ha : IsPresentName hT v x c (insert x X) a, stepRole ha = r') ∨
      ∃ r h, keepRole (c := c) hc hx r h = r' := by
  classical
  by_cases hs : ∃ a, ∃ ha : IsPresentName hT v x c (insert x X) a, stepRole ha = r'
  · exact .inl hs
  right
  have hno : ∀ r : SplitRole hT v X, roleName r = roleName r' →
      ∀ a (ha : IsPresentName hT v x c X a), stepRole ha ≠ r := by
    rintro r hr a ha rfl
    rcases roleName_stepRole ha with ⟨h, -⟩ | ⟨h, -⟩ | ⟨i, h, -, hi, hcut⟩ <;> rw [h] at hr
    · rcases r' with u | u | f <;> simp [roleName] at hr
      exact u.2 (mem_insert.2 (.inl hr.symm))
    · refine hs ⟨c.castSucc, .inr (.inl ⟨rfl, mem_insert_self _ _⟩), roleName_injective ?_⟩
      rw [← hr]
      simp [stepRole, roleName, castSucc_ne_four]
    · rcases r' with u | u | f <;> simp [roleName] at hr
      have hf := f.2
      rw [← hr, isCutFace_sideFace_iff hc hi] at hf
      rw [isCutFace_sideFace_iff hc hi] at hcut
      have hne : (T.neighbourSide x i).1 ≠ x := neighbourSide_fst_ne hT x i
      simp [mem_insert, hne, hx] at hf hcut
      exact hf hcut
  rcases r' with u | u | f
  · exact ⟨.inl ⟨u.1, fun h => u.2 (mem_insert_of_mem h)⟩, hno _ rfl, rfl⟩
  · have hu : u.1 ∈ X := (mem_insert.1 u.2).resolve_left fun he => hs ⟨c.castSucc,
      .inr (.inl ⟨rfl, mem_insert_self _ _⟩), roleName_injective (by
        simp [stepRole, roleName, castSucc_ne_four, he])⟩
    exact ⟨.inr (.inl ⟨u.1, hu⟩), hno _ rfl, rfl⟩
  · have hside : ∀ b : Bool, (T.side (f.1, b)).1 ≠ x := fun b he => by
      have hi : sideFace T x (T.side (f.1, b)).2 = f.1 := by
        rw [sideFace, show ((x, (T.side (f.1, b)).2) : T.Tet × Fin 4) = T.side (f.1, b) from
          Prod.ext he.symm rfl, Equiv.symm_apply_apply]
      have hic : (T.side (f.1, b)).2 ≠ c := fun e =>
        f.2.1.cornerPoint_apex_ne b (by rw [he, e, hc])
      have ha : IsPresentName hT v x c (insert x X) (T.side (f.1, b)).2.castSucc :=
        .inr (.inr ⟨_, rfl, hic, hi.symm ▸ f.2⟩)
      refine hs ⟨_, ha, roleName_injective ?_⟩
      rcases roleName_stepRole ha with ⟨-, h⟩ | ⟨-, h⟩ | ⟨j, h, hj, -, -⟩
      · exact absurd h (castSucc_ne_four _)
      · exact absurd (Fin.castSucc_injective _ h) hic
      · rw [h, ← Fin.castSucc_injective _ hj, hi]
        rfl
    have hf : IsCutFace hT v X f.1 := (isCutFace_insert_iff (hside false) (hside true)).1 f.2
    exact ⟨.inr (.inr ⟨f.1, hf⟩), hno _ rfl, rfl⟩

end SpineCalculus
