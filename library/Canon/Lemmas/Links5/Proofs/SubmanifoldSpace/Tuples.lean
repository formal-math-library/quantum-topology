import Canon.CobordismProgram.Collapse.Proofs.Colours
import Canon.Lemmas.Links5.Proofs.SubmanifoldSpace.Stabilise
import Canon.Published5.ManifoldGamma

/-!
# Tuples of disjoint manifolds as members with colours

A tuple of disjoint closed manifolds with `θ`-structures is one member with values in the coloured
structure, the colour of a point being the entry in which it lies. In this way the continuous maps
to the space of tuples are the families of coloured members.

## Main definitions

* `Links5.SubmanifoldSpace.tupleMember`: the member of a tuple.

## Main results

* `Links5.SubmanifoldSpace.classifies_tupleMember`: the continuous maps to the space of tuples are
  the families of coloured members.
-/

open Set Filter Bundle HigherBord Published5
open CobordismProgram CobordismProgram.Submanifolds CobordismProgram.Theta
open CobordismProgram.Collapse
open scoped Topology unitInterval

noncomputable section

namespace Links5.SubmanifoldSpace

variable {d N : ℕ} {X : Type} [TopologicalSpace X] {θ : C(X, TopCat.infiniteGrassmannian d)}

/-! ### Disjoint unions -/

/-- A point with a value is a point of the manifold. -/
theorem mem_of_toMember {M : ThetaSpace N θ} {e : EuclideanSpace ℝ (Fin N)}
    {y : X × (ℕ → EuclideanSpace ℝ (Fin N))} (h : toMember M e = some y) : e ∈ M.manifold.1 :=
  (carrier_toMember M).le (Option.isSome_iff_exists.2 ⟨y, h⟩)

/-- The graph of the structure of a closed manifold in terms of the values of its member. -/
theorem mem_graph {M : ThetaSpace N θ} {p : (EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N)) ×
    TotalSpace (EuclideanSpace ℝ (Fin d)) (TangentialFibre θ)} : p ∈ M.graph ↔
      ∃ y : X × (ℕ → EuclideanSpace ℝ (Fin N)), toMember M p.1.1 = some y ∧ p.2.proj = y.1 ∧
        columnsMap y.2 (TangentialFibre.vec p.2.snd) = p.1.2 := by
  constructor
  · rintro ⟨q, rfl⟩
    exact ⟨_, dif_pos q.2.1, columnsMap_toMember (dif_pos q.2.1)⟩
  · rintro ⟨y, hy, h1, h2⟩
    have ha := isThetaValue_toMember hy
    let q : tangentVectors M.manifold.1 := ⟨p.1, mem_of_toMember hy, h2 ▸ ha.2.1 ▸
      Submodule.mem_map_of_mem (h1 ▸ TangentialFibre.vec_mem p.2.snd)⟩
    obtain ⟨h1', h2'⟩ := columnsMap_toMember (q := q) hy
    refine ⟨q, Prod.ext rfl ?_⟩
    change M.toFun q = p.2
    generalize M.toFun q = a at h1' h2'
    obtain ⟨p, x, w⟩ := p
    obtain ⟨x', w'⟩ := a
    obtain rfl : x = y.1 := h1
    obtain rfl : x' = y.1 := h1'
    refine congrArg (TotalSpace.mk' _ _) (TangentialFibre.vec_injective (sub_eq_zero.1
      (ha.2.2 _ (Submodule.sub_mem _ (TangentialFibre.vec_mem w') (TangentialFibre.vec_mem w)) ?_)))
    rw [map_sub, sub_eq_zero]
    exact h2'.trans h2.symm

/-- A value at a point is determined by the graph of the structure over it. -/
theorem toMember_eq_some {M : ThetaSpace N θ} {e : EuclideanSpace ℝ (Fin N)}
    {y : X × (ℕ → EuclideanSpace ℝ (Fin N))}
    (hy : ∀ m, columnsMap y.2 (projColumn (θ y.1) m) = y.2 m)
    (h : ∀ w : TangentialFibre θ y.1, ((e, columnsMap y.2 (TangentialFibre.vec w)),
      (⟨y.1, w⟩ : TotalSpace (EuclideanSpace ℝ (Fin d)) (TangentialFibre θ))) ∈ M.graph) :
    toMember M e = some y := by
  obtain ⟨y', hy', h1, -⟩ := mem_graph.1 (h 0)
  refine hy'.trans (congrArg some (Prod.ext h1.symm (funext fun m => ?_)))
  obtain ⟨y'', hy'', -, h2⟩ := mem_graph.1 (h ⟨projColumn (θ y.1) m, (projColumn_spec _ m).1⟩)
  obtain rfl : y' = y'' := Option.some_injective _ (hy'.symm.trans hy'')
  rw [← (isThetaValue_toMember hy').1 m, ← hy m, ← h1]
  exact h2

/-- A part of a closed manifold has the values of the manifold. -/
theorem toMember_mono {M P : ThetaSpace N θ} (h : M.graph ⊆ P.graph) {e : EuclideanSpace ℝ (Fin N)}
    {y : X × (ℕ → EuclideanSpace ℝ (Fin N))} (hy : toMember M e = some y) :
    toMember P e = some y :=
  toMember_eq_some (isThetaValue_toMember hy).1 fun _ => h (mem_graph.2 ⟨y, hy, rfl, rfl⟩)

/-- Disjoint unions of closed manifolds in terms of their members. -/
theorem isDisjointUnion_iff {M M' P : ThetaSpace N θ} : M.IsDisjointUnion M' P ↔
    Disjoint M.manifold.1 M'.manifold.1 ∧
      ∀ e y, toMember P e = some y ↔ toMember M e = some y ∨ toMember M' e = some y := by
  refine and_congr_right fun _ => ⟨fun h e y => ⟨fun hy => ?_, ?_⟩, fun h => Set.ext fun p => ?_⟩
  · have hp : ((e, 0), (⟨y.1, 0⟩ : TotalSpace (EuclideanSpace ℝ (Fin d)) (TangentialFibre θ))) ∈
        P.graph := mem_graph.2 ⟨y, hy, rfl, map_zero _⟩
    rw [h] at hp
    refine hp.imp (fun hp => ?_) fun hp => ?_ <;> obtain ⟨y', hy', -⟩ := mem_graph.1 hp <;>
      rw [hy', ← hy]
    · exact (toMember_mono (h.ge.trans' subset_union_left) hy').symm
    · exact (toMember_mono (h.ge.trans' subset_union_right) hy').symm
  · rintro (hy | hy)
    · exact toMember_mono (h.ge.trans' subset_union_left) hy
    · exact toMember_mono (h.ge.trans' subset_union_right) hy
  · exact mem_graph.trans ((exists_congr fun y => (and_congr_left' (h p.1.1 y)).trans
      or_and_right).trans (exists_or.trans (or_congr mem_graph.symm mem_graph.symm)))

/-! ### Coloured members -/

variable {m : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

open Classical in
/-- The points of a coloured member with a colour in `S`. -/
def partMember (S : Set (Fin m)) (μ : Member (thetaKind (colours θ m) E)) :
    Member (thetaKind θ E) :=
  bindValue (changeBase fun p => if p.2 ∈ S then some p.1 else none) μ

/-- The values of the part of a member with colours in a set. -/
theorem partMember_eq_some {S : Set (Fin m)} {μ : Member (thetaKind (colours θ m) E)} {e : E}
    {y : X × (ℕ → E)} : partMember S μ e = some y ↔ ∃ j ∈ S, μ e = some ((y.1, j), y.2) := by
  refine Option.bind_eq_some_iff.trans ⟨?_, ?_⟩
  · rintro ⟨⟨⟨x, j⟩, b⟩, hy, h⟩
    obtain ⟨x', hx', rfl⟩ := Option.map_eq_some_iff.1 h
    obtain ⟨hj, h⟩ := Option.ite_none_right_eq_some.1 hx'
    obtain rfl : x = x' := Option.some_injective _ h
    exact ⟨j, hj, hy⟩
  · rintro ⟨j, hj, hy⟩
    exact ⟨_, hy, congrArg (Option.map _) (if_pos hj)⟩

/-- The points with a given colour of the members of a family form a family. -/
theorem isFamily_partMember [FiniteDimensional ℝ E] (S : Set (Fin m)) {P : Type}
    [TopologicalSpace P] {v : P → Member (thetaKind (colours θ m) E)}
    (hv : IsFamily (thetaKind (colours θ m) E) d univ v) :
    IsFamily (thetaKind θ E) d univ fun s => partMember S (v s) := by
  refine isFamily_changeBase (fun p x h => ?_) ?_ ?_ hv
  · exact congrArg θ (Option.some_injective _ (Option.ite_none_right_eq_some.1 h).2).symm
  · convert (isClopen_discrete S).preimage (continuous_snd : Continuous fun p : X × Fin m => p.2)
    simp only [Option.isSome_ite]
    rfl
  · exact (continuous_fst.comp continuous_subtype_val).congr fun p => by simp

/-- A coloured member is determined by the points of each colour. -/
theorem partMember_injective {μ ν : Member (thetaKind (colours θ m) E)}
    (h : ∀ j, partMember {j} μ = partMember {j} ν) : μ = ν := by
  refine funext fun e => Option.ext fun ⟨⟨x, j⟩, b⟩ => ?_
  have key : ∀ μ : Member (thetaKind (colours θ m) E), μ e = some ((x, j), b) ↔
      partMember {j} μ e = some (x, b) := fun μ =>
    ⟨fun h => partMember_eq_some.2 ⟨j, rfl, h⟩, fun h => by
      obtain ⟨i, hi, h'⟩ := partMember_eq_some.1 h
      obtain rfl : i = j := hi
      exact h'⟩
  exact (key μ).trans ((iff_of_eq (congrArg (· e = _) (h j))).trans (key ν).symm)

/-- A member with one colour, empty for the base point. -/
def colourMember (i : Fin (m + 1)) (μ : Member (thetaKind θ E)) :
    Member (thetaKind (colours θ m) E) :=
  bindValue (changeBase fun x => if h : i = 0 then none else some (x, i.pred h)) μ

/-- The values of a member with one colour. -/
theorem colourMember_eq_some {i : Fin (m + 1)} {μ : Member (thetaKind θ E)} {e : E}
    {y : (X × Fin m) × (ℕ → E)} :
    colourMember i μ e = some y ↔ y.1.2.succ = i ∧ μ e = some (y.1.1, y.2) := by
  refine Option.bind_eq_some_iff.trans ⟨?_, ?_⟩
  · rintro ⟨⟨x, b⟩, hy, h⟩
    obtain ⟨x', hx', rfl⟩ := Option.map_eq_some_iff.1 h
    obtain ⟨hi, h⟩ := Option.dite_none_left_eq_some.1 hx'
    obtain rfl : (x, i.pred hi) = x' := Option.some_injective _ h
    exact ⟨i.succ_pred hi, hy⟩
  · rintro ⟨rfl, hy⟩
    exact ⟨_, hy, congrArg (Option.map _) (dif_neg (Fin.succ_ne_zero _))⟩

/-- The members of a family with one colour form a family. -/
theorem isFamily_colourMember [FiniteDimensional ℝ E] (j : Fin m) {P : Type}
    [TopologicalSpace P] {v : P → Member (thetaKind θ E)} (hv : IsFamily (thetaKind θ E) d univ v) :
    IsFamily (thetaKind (colours θ m) E) d univ fun s => colourMember j.succ (v s) := by
  refine isFamily_changeBase (fun x y h => ?_) (by simp [isClopen_univ]) ?_ hv
  · obtain ⟨hj, h⟩ := Option.dite_none_left_eq_some.1 h
    rw [← Option.some_injective _ h]
    rfl
  · exact (continuous_subtype_val.prodMk (continuous_const (y := j))).congr fun p => by simp

/-! ### Tuples -/

variable (N θ m) in
/-- The tuples of `m` disjoint closed manifolds in `ℝ^N` with a `θ`-structure. -/
abbrev ThetaTuple : Type :=
  DisjointManifolds (EuclideanSpace ℝ (Fin d)) (TangentialFibre θ) d (EuclideanSpace ℝ (Fin N))
    (Fin m)

/-- A union of manifolds of a tuple has the values of these manifolds. -/
theorem toMember_part {M : ThetaTuple N θ m} {S : Set (Fin m)} {e : EuclideanSpace ℝ (Fin N)}
    {y : X × (ℕ → EuclideanSpace ℝ (Fin N))} :
    toMember (M.part S) e = some y ↔ ∃ j ∈ S, toMember (M.part {j}) e = some y := by
  induction S, S.toFinite using Set.Finite.induction_on with
  | empty =>
    refine iff_of_false (fun h => ?_) (by simp)
    exact disjoint_left.1 (M.isDisjointUnion ∅ ∅ disjoint_bot_left).1 (mem_of_toMember h)
      (mem_of_toMember h)
  | @insert j S hj _ ih =>
    exact ((isDisjointUnion_iff.1 (M.isDisjointUnion {j} S (disjoint_singleton_left.2 hj))).2 e
      y).trans ((or_congr_right ih).trans
        (exists_mem_insert (P := fun j => toMember (M.part {j}) e = some y)).symm)

open Classical in
/-- A tuple of disjoint manifolds as a coloured member. -/
def tupleMember (M : ThetaTuple N θ m) :
    Member (thetaKind (colours θ m) (EuclideanSpace ℝ (Fin N))) := fun e =>
  if h : ∃ y : (X × Fin m) × (ℕ → EuclideanSpace ℝ (Fin N)),
    toMember (M.part {y.1.2}) e = some (y.1.1, y.2) then some h.choose else none

/-- The values of the member of a tuple of manifolds. -/
theorem tupleMember_eq_some {M : ThetaTuple N θ m} {e : EuclideanSpace ℝ (Fin N)}
    {y : (X × Fin m) × (ℕ → EuclideanSpace ℝ (Fin N))} :
    tupleMember M e = some y ↔ toMember (M.part {y.1.2}) e = some (y.1.1, y.2) := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · obtain ⟨h', hy⟩ := Option.dite_none_right_eq_some.1 h
    exact Option.some_injective _ hy ▸ h'.choose_spec
  · have h' : ∃ y : (X × Fin m) × (ℕ → EuclideanSpace ℝ (Fin N)),
      toMember (M.part {y.1.2}) e = some (y.1.1, y.2) := ⟨y, h⟩
    refine (dif_pos h').trans (congrArg some ?_)
    have h2 := h'.choose_spec
    generalize h'.choose = y' at h2
    obtain ⟨⟨x, i⟩, b⟩ := y
    obtain ⟨⟨x', j⟩, b'⟩ := y'
    obtain rfl : j = i := by_contra fun hij => disjoint_left.1
      (M.isDisjointUnion _ _ (disjoint_singleton.2 hij)).1
        (mem_of_toMember h2) (mem_of_toMember h)
    obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 (Option.some_injective _ (h2.symm.trans h))
    rfl

/-- The points of a tuple with a colour in `S` form the union over `S`. -/
theorem partMember_tupleMember (M : ThetaTuple N θ m) (S : Set (Fin m)) :
    partMember S (tupleMember M) = toMember (M.part S) :=
  funext fun _ => Option.ext fun y => partMember_eq_some.trans ((exists_congr fun j =>
    and_congr_right fun _ => tupleMember_eq_some (y := ((y.1, j), y.2))).trans
      (toMember_part (y := y)).symm)

/-- The tuples of disjoint manifolds classify the families of coloured members. -/
theorem classifies_tupleMember : Classifies
    (familyClass (thetaKind (colours θ m) (EuclideanSpace ℝ (Fin N))) d univ)
    (tupleMember : ThetaTuple N θ m → _) where
  injective M M' h := DisjointManifolds.ext (funext fun S => toMember_injective
    ((partMember_tupleMember M S).symm.trans ((congrArg (partMember S) h).trans
      (partMember_tupleMember M' S))))
  isMember {P} _ f := by
    have hf : ∀ S, Continuous fun p => (f p).part S := fun S =>
      (DisjointManifolds.continuous_part S).comp f.continuous
    have hW : ∀ S, IsOpen {q : EuclideanSpace ℝ (Fin N) × P | q.1 ∉ ((f q.2).part S).manifold.1} :=
      fun S => (isClosed_thetaPoints.preimage
        (continuous_fst.prodMk ((hf S).comp continuous_snd))).isOpen_compl
    refine IsFamily.of_local (fun _ => subset_univ _) fun e _ s => ?_
    by_cases h : ∃ j, e ∈ ((f s).part {j}).manifold.1
    · obtain ⟨j, hj⟩ := h
      refine ⟨_, fun p => colourMember j.succ (toMember ((f p).part {j})), univ, hW {j}ᶜ,
        disjoint_left.1 ((f s).isDisjointUnion _ _ disjoint_compl_right).1 hj,
        isFamily_colourMember j (isFamily_toMember.comp ⟨_, hf {j}⟩), trivial, fun q hq => ?_⟩
      refine Option.ext fun y => tupleMember_eq_some.trans (Iff.trans ⟨fun hy => ?_, ?_⟩
        colourMember_eq_some.symm)
      · obtain hj : y.1.2 = j := by_contra fun hj =>
          hq (mem_of_toMember (toMember_part.2 ⟨_, hj, hy⟩))
        exact ⟨congrArg Fin.succ hj, hj ▸ hy⟩
      · rintro ⟨hj, hy⟩
        exact Fin.succ_injective _ hj ▸ hy
    · refine ⟨_, fun _ => emptyMember _, univ, hW univ, fun he => h ?_, .empty, trivial,
        fun q hq => Option.eq_none_iff_forall_ne_some.2 fun y hy => hq ?_⟩
      · obtain ⟨j, -, hj⟩ := toMember_part.1 (dif_pos he)
        exact ⟨j, mem_of_toMember hj⟩
      · exact mem_of_toMember (toMember_part.2 ⟨_, trivial, tupleMember_eq_some.1 hy⟩)
  exists_eq {P} _ v hv := by
    choose f hf using fun S =>
      classifies_toMember.exists_eq (fun p => partMember S (v p)) (isFamily_partMember S hv)
    have hf' : ∀ S p e y, toMember (f S p) e = some y ↔ ∃ j ∈ S, v p e = some ((y.1, j), y.2) :=
      fun S p e y => (iff_of_eq (congrArg (· e = some y) (congrFun (hf S) p))).trans
        partMember_eq_some
    refine ⟨⟨fun p => ⟨fun S => f S p, fun S T h => isDisjointUnion_iff.2 ⟨?_, fun e y => ?_⟩⟩,
      DisjointManifolds.continuous_of_part fun S => (f S).continuous⟩,
      funext fun p => partMember_injective fun j => ?_⟩
    · refine disjoint_left.2 fun e he he' => ?_
      obtain ⟨i, hi, h1⟩ := (hf' S p e _).1 (dif_pos he)
      obtain ⟨j, hj, h2⟩ := (hf' T p e _).1 (dif_pos he')
      obtain rfl : i = j := congrArg (fun y : (X × Fin m) × _ => y.1.2)
        (Option.some_injective _ (h1.symm.trans h2))
      exact disjoint_left.1 h hi hj
    · simp only [hf', mem_union, or_and_right, exists_or]
    · exact (partMember_tupleMember _ _).trans (congrFun (hf {j}) p)

end Links5.SubmanifoldSpace
