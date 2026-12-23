import Canon.Lemmas.ShortProofs.FusionTwo.GradedPaths.Sends

/-!
# The linear Gray monoid of graded 2-vector spaces

The tensor product concatenates vertices.  Tensoring with an object spreads paths, and the
interchange exchanges the steps of a pair of paths.

## Main definitions

* `ShortProofs.GradedPaths.gray k M`: graded 2-vector spaces as a linear Gray category on one
  object.
-/

open CategoryTheory Bicategory HigherFusion
open scoped Classical

noncomputable section

namespace ShortProofs.GradedPaths

variable {k M : Type} [Monoid M] [Field k]

/-- The unit object: one empty vertex. -/
def unitSpace (k M : Type) [Monoid M] : Space k M := ⟨0, {[]}, by simp⟩

/-- The tensor product of objects: concatenations of vertices. -/
def tensor (X Y : Space k M) : Space k M :=
  ⟨X.len + Y.len, Finset.image₂ (· ++ ·) X.pts Y.pts, by
    simp only [Finset.mem_image₂]
    rintro _ ⟨v, hv, w, hw, rfl⟩
    rw [List.length_append, X.length_eq v hv, Y.length_eq w hw]⟩

omit [Monoid M] [Field k] in
theorem mem_tensor {X Y : Space k M} {x : Vertex M} :
    x ∈ (tensor X Y).pts ↔ ∃ v ∈ X.pts, ∃ w ∈ Y.pts, v ++ w = x :=
  Finset.mem_image₂

omit [Monoid M] [Field k] in
theorem tensor_assoc (X Y Z : Space k M) :
    tensor (tensor X Y) Z = tensor X (tensor Y Z) :=
  Space.ext (Nat.add_assoc _ _ _) (Finset.image₂_assoc fun a b c => List.append_assoc a b c)

omit [Field k] in
theorem unit_tensor (X : Space k M) : tensor (unitSpace k M) X = X :=
  Space.ext (Nat.zero_add _) (by simp [tensor, unitSpace])

omit [Field k] in
theorem tensor_unit (X : Space k M) : tensor X (unitSpace k M) = X :=
  Space.ext (Nat.add_zero _) (by simp [tensor, unitSpace])

/-- Tensoring on the left with `X`, as spreading. -/
abbrev leftSpread (X : Space k M) : Spread k M where
  pts := X.pts
  obj := tensor X
  act p v := p ++ v
  mem_obj _ _ := mem_tensor
  act_inj p hp p' hp' v v' e :=
    List.append_inj e ((X.length_eq p hp).trans (X.length_eq p' hp').symm)
  deg_act p v w e := by rw [deg_append, deg_append, e]

/-- Tensoring on the right with `X`, as spreading. -/
abbrev rightSpread (X : Space k M) : Spread k M where
  pts := X.pts
  obj Y := tensor Y X
  act p v := v ++ p
  mem_obj Y x := by
    rw [mem_tensor]
    exact ⟨fun ⟨v, hv, w, hw, e⟩ => ⟨w, hw, v, hv, e⟩, fun ⟨w, hw, v, hv, e⟩ => ⟨v, hv, w, hw, e⟩⟩
  act_inj p hp p' hp' v v' e :=
    (List.append_inj' e ((X.length_eq p hp).trans (X.length_eq p' hp').symm)).symm
  deg_act p v w e := by rw [deg_append, deg_append, e]

/-- The motion of vertices by `p` on the left. -/
abbrev pushL (p : Vertex M) (x : Path M) : Path M := push (fun v => p ++ v) x

/-- The motion of vertices by `q` on the right. -/
abbrev pushR (q : Vertex M) (x : Path M) : Path M := push (fun v => v ++ q) x

omit [Monoid M] in
theorem push_push (a b : Vertex M → Vertex M) (x : Path M) :
    push a (push b x) = push (fun v => a (b v)) x := by
  simp [push, List.map_map, Function.comp_def]

omit [Monoid M] in
theorem pushL_pushL (p q : Vertex M) (x : Path M) : pushL p (pushL q x) = pushL (p ++ q) x := by
  simp [pushL, push_push, List.append_assoc]

omit [Monoid M] in
theorem pushR_pushR (p q : Vertex M) (x : Path M) : pushR q (pushR p x) = pushR (p ++ q) x := by
  simp [pushR, push_push, List.append_assoc]

omit [Monoid M] in
theorem pushL_pushR (p q : Vertex M) (x : Path M) :
    pushL p (pushR q x) = pushR q (pushL p x) := by
  simp [pushL, pushR, push_push, List.append_assoc]

omit [Monoid M] in
theorem push_id (x : Path M) : push (fun v => v) x = x := by simp [push]

omit [Monoid M] [Field k] in
theorem join_assoc (p q r : Path M) : join (join p q) r = join p (join q r) := by
  simp [join, List.append_assoc]

variable {X Y Z W : Space k M}

/-- A 2-morphism spread twice, on pushed paths. -/
theorem mat_cell_cell (S T : Spread k M) {f g : X ⟶ Y} (η : f ⟶ g) {s s' t t' : Vertex M}
    (hs : s ∈ S.pts) (hs' : s' ∈ S.pts) (ht : t ∈ T.pts) (ht' : t' ∈ T.pts) {q r : Path M}
    (hq : q ∈ f.paths) (hr : r ∈ g.paths) :
    mat (S.cell (T.cell η)) (push (S.act s) (push (T.act t) q))
        (push (S.act s') (push (T.act t') r)) =
      if s = s' ∧ t = t' then mat η q r else 0 := by
  rw [S.mat_cell _ hs hs' (T.push_mem ht hq) (T.push_mem ht' hr), T.mat_cell _ ht ht' hq hr]
  exact (ite_eq_ite_ite Iff.rfl _ _).symm

theorem paths_cell_cell (S T : Spread k M) {f : X ⟶ Y} {x : Path M} :
    x ∈ (S.span (T.span f)).paths ↔
      ∃ s ∈ S.pts, ∃ t ∈ T.pts, ∃ q ∈ f.paths, push (S.act s) (push (T.act t) q) = x := by
  rw [Spread.mem_span]
  constructor
  · rintro ⟨s, hs, y, hy, rfl⟩
    obtain ⟨t, ht, q, hq, rfl⟩ := T.mem_span.1 hy
    exact ⟨s, hs, t, ht, q, hq, rfl⟩
  · rintro ⟨s, hs, t, ht, q, hq, rfl⟩
    exact ⟨s, hs, _, T.push_mem ht hq, rfl⟩

theorem left_tensor_heq (a b : Space k M) (x y : Space k M) :
    HEq ((leftSpread b).functor x y ⋙ (leftSpread a).functor _ _)
      ((leftSpread (tensor a b)).functor x y) := by
  have key : ∀ (f : x ⟶ y) (z : Path M),
      z ∈ ((leftSpread (tensor a b)).span f).paths ↔
        ∃ s ∈ a.pts, ∃ t ∈ b.pts, ∃ q ∈ f.paths, pushL s (pushL t q) = z := by
    intro f z
    rw [Spread.mem_span]
    constructor
    · rintro ⟨u, hu, q, hq, rfl⟩
      obtain ⟨s, hs, t, ht, rfl⟩ := mem_tensor.1 hu
      exact ⟨s, hs, t, ht, q, hq, pushL_pushL s t q⟩
    · rintro ⟨s, hs, t, ht, q, hq, rfl⟩
      exact ⟨s ++ t, mem_tensor.2 ⟨s, hs, t, ht, rfl⟩, q, hq, (pushL_pushL s t q).symm⟩
  refine functor_heq (tensor_assoc a b x).symm (tensor_assoc a b y).symm (fun _ => rfl)
    (fun f => Finset.ext fun z => (paths_cell_cell _ _).trans (key f z).symm) fun {f g} η => ?_
  funext u v
  change mat ((leftSpread a).cell ((leftSpread b).cell η)) u v =
    mat ((leftSpread (tensor a b)).cell η) u v
  by_cases hu : u ∈ ((leftSpread (tensor a b)).span f).paths
  · by_cases hv : v ∈ ((leftSpread (tensor a b)).span g).paths
    · obtain ⟨s, hs, t, ht, q, hq, rfl⟩ := (key f u).1 hu
      obtain ⟨s', hs', t', ht', r, hr, rfl⟩ := (key g v).1 hv
      refine (mat_cell_cell (leftSpread a) (leftSpread b) η hs hs' ht ht' hq hr).trans ?_
      rw [pushL_pushL, pushL_pushL]
      refine Eq.trans ?_ ((leftSpread (tensor a b)).mat_cell η
        (mem_tensor.2 ⟨s, hs, t, ht, rfl⟩) (mem_tensor.2 ⟨s', hs', t', ht', rfl⟩) hq hr).symm
      refine if_congr ⟨fun h => by rw [h.1, h.2], fun h => ?_⟩ rfl rfl
      exact List.append_inj h ((a.length_eq s hs).trans (a.length_eq s' hs').symm)
    · refine Eq.trans ?_ (Cell.mat_eq_zero_right _ _ hv).symm
      exact Cell.mat_eq_zero_right _ _ fun h => hv ((key g v).2 ((paths_cell_cell _ _).1 h))
  · refine Eq.trans ?_ (Cell.mat_eq_zero_left _ hu _).symm
    exact Cell.mat_eq_zero_left _ (fun h => hu ((key f u).2 ((paths_cell_cell _ _).1 h))) _

theorem right_tensor_heq (a b : Space k M) (x y : Space k M) :
    HEq ((rightSpread a).functor x y ⋙ (rightSpread b).functor _ _)
      ((rightSpread (tensor a b)).functor x y) := by
  have key : ∀ (f : x ⟶ y) (z : Path M),
      z ∈ ((rightSpread (tensor a b)).span f).paths ↔
        ∃ t ∈ b.pts, ∃ s ∈ a.pts, ∃ q ∈ f.paths, pushR t (pushR s q) = z := by
    intro f z
    rw [Spread.mem_span]
    constructor
    · rintro ⟨u, hu, q, hq, rfl⟩
      obtain ⟨s, hs, t, ht, rfl⟩ := mem_tensor.1 hu
      exact ⟨t, ht, s, hs, q, hq, pushR_pushR s t q⟩
    · rintro ⟨t, ht, s, hs, q, hq, rfl⟩
      exact ⟨s ++ t, mem_tensor.2 ⟨s, hs, t, ht, rfl⟩, q, hq, (pushR_pushR s t q).symm⟩
  refine functor_heq (tensor_assoc x a b) (tensor_assoc y a b) (fun _ => rfl)
    (fun f => Finset.ext fun z => (paths_cell_cell _ _).trans (key f z).symm) fun {f g} η => ?_
  funext u v
  change mat ((rightSpread b).cell ((rightSpread a).cell η)) u v =
    mat ((rightSpread (tensor a b)).cell η) u v
  by_cases hu : u ∈ ((rightSpread (tensor a b)).span f).paths
  · by_cases hv : v ∈ ((rightSpread (tensor a b)).span g).paths
    · obtain ⟨t, ht, s, hs, q, hq, rfl⟩ := (key f u).1 hu
      obtain ⟨t', ht', s', hs', r, hr, rfl⟩ := (key g v).1 hv
      refine (mat_cell_cell (rightSpread b) (rightSpread a) η ht ht' hs hs' hq hr).trans ?_
      rw [pushR_pushR, pushR_pushR]
      refine Eq.trans ?_ ((rightSpread (tensor a b)).mat_cell η
        (mem_tensor.2 ⟨s, hs, t, ht, rfl⟩) (mem_tensor.2 ⟨s', hs', t', ht', rfl⟩) hq hr).symm
      refine if_congr ⟨fun h => by rw [h.1, h.2], fun h => ?_⟩ rfl rfl
      exact (List.append_inj' h ((b.length_eq t ht).trans (b.length_eq t' ht').symm)).symm
    · refine Eq.trans ?_ (Cell.mat_eq_zero_right _ _ hv).symm
      exact Cell.mat_eq_zero_right _ _ fun h => hv ((key g v).2 ((paths_cell_cell _ _).1 h))
  · refine Eq.trans ?_ (Cell.mat_eq_zero_left _ hu _).symm
    exact Cell.mat_eq_zero_left _ (fun h => hu ((key f u).2 ((paths_cell_cell _ _).1 h))) _

theorem left_right_heq (a b : Space k M) (x y : Space k M) :
    HEq ((rightSpread b).functor x y ⋙ (leftSpread a).functor _ _)
      ((leftSpread a).functor x y ⋙ (rightSpread b).functor _ _) := by
  have key : ∀ (f : x ⟶ y) (z : Path M),
      z ∈ ((leftSpread a).span ((rightSpread b).span f)).paths ↔
        z ∈ ((rightSpread b).span ((leftSpread a).span f)).paths := by
    intro f z
    rw [paths_cell_cell, paths_cell_cell]
    exact ⟨fun ⟨s, hs, t, ht, q, hq, e⟩ => ⟨t, ht, s, hs, q, hq, (pushL_pushR s t q).symm.trans e⟩,
      fun ⟨t, ht, s, hs, q, hq, e⟩ => ⟨s, hs, t, ht, q, hq, (pushL_pushR s t q).trans e⟩⟩
  refine functor_heq (tensor_assoc a x b).symm (tensor_assoc a y b).symm (fun _ => rfl)
    (fun f => Finset.ext (key f)) fun {f g} η => ?_
  funext u v
  change mat ((leftSpread a).cell ((rightSpread b).cell η)) u v =
    mat ((rightSpread b).cell ((leftSpread a).cell η)) u v
  by_cases hu : u ∈ ((leftSpread a).span ((rightSpread b).span f)).paths
  · by_cases hv : v ∈ ((leftSpread a).span ((rightSpread b).span g)).paths
    · obtain ⟨s, hs, t, ht, q, hq, rfl⟩ := (paths_cell_cell _ _).1 hu
      obtain ⟨s', hs', t', ht', r, hr, rfl⟩ := (paths_cell_cell _ _).1 hv
      rw [mat_cell_cell (leftSpread a) (rightSpread b) η hs hs' ht ht' hq hr]
      change _ = mat ((rightSpread b).cell ((leftSpread a).cell η))
        (pushL s (pushR t q)) (pushL s' (pushR t' r))
      rw [pushL_pushR, pushL_pushR]
      refine Eq.trans ?_
        (mat_cell_cell (rightSpread b) (leftSpread a) η ht ht' hs hs' hq hr).symm
      exact if_congr and_comm rfl rfl
    · refine (Cell.mat_eq_zero_right _ _ hv).trans ?_
      exact (Cell.mat_eq_zero_right _ _ fun h => hv ((key g v).2 h)).symm
  · refine (Cell.mat_eq_zero_left _ hu _).trans ?_
    exact (Cell.mat_eq_zero_left _ (fun h => hu ((key f u).2 h)) _).symm

theorem mem_span_left_unit {f : X ⟶ Y} {z : Path M} :
    z ∈ ((leftSpread (unitSpace k M)).span f).paths ↔ z ∈ f.paths := by
  simp only [Spread.mem_span, unitSpace, Finset.mem_singleton, exists_eq_left, List.nil_append,
    push_id, exists_eq_right]

theorem mat_cell_left_unit {f g : X ⟶ Y} (η : f ⟶ g) :
    mat ((leftSpread (unitSpace k M)).cell η) = mat η := by
  funext u v
  by_cases hu : u ∈ f.paths
  · by_cases hv : v ∈ g.paths
    · have h := (leftSpread (unitSpace k M)).mat_cell η (p := []) (p' := [])
        (Finset.mem_singleton_self _) (Finset.mem_singleton_self _) hu hv
      simpa [push_id] using h
    · refine Eq.trans ?_ (Cell.mat_eq_zero_right _ _ hv).symm
      exact Cell.mat_eq_zero_right _ _ fun h => hv (mem_span_left_unit.1 h)
  · refine Eq.trans ?_ (Cell.mat_eq_zero_left _ hu _).symm
    exact Cell.mat_eq_zero_left _ (fun h => hu (mem_span_left_unit.1 h)) _

theorem left_unit_heq (x y : Space k M) :
    HEq ((leftSpread (unitSpace k M)).functor x y) (𝟭 (x ⟶ y)) :=
  functor_heq (unit_tensor x) (unit_tensor y) (fun _ => rfl)
    (fun _ => Finset.ext fun _ => mem_span_left_unit) fun η => mat_cell_left_unit η

theorem mem_span_right_unit {f : X ⟶ Y} {z : Path M} :
    z ∈ ((rightSpread (unitSpace k M)).span f).paths ↔ z ∈ f.paths := by
  simp only [Spread.mem_span, unitSpace, Finset.mem_singleton, exists_eq_left, List.append_nil,
    push_id, exists_eq_right]

theorem mat_cell_right_unit {f g : X ⟶ Y} (η : f ⟶ g) :
    mat ((rightSpread (unitSpace k M)).cell η) = mat η := by
  funext u v
  by_cases hu : u ∈ f.paths
  · by_cases hv : v ∈ g.paths
    · have h := (rightSpread (unitSpace k M)).mat_cell η (p := []) (p' := [])
        (Finset.mem_singleton_self _) (Finset.mem_singleton_self _) hu hv
      simpa [push_id] using h
    · refine Eq.trans ?_ (Cell.mat_eq_zero_right _ _ hv).symm
      exact Cell.mat_eq_zero_right _ _ fun h => hv (mem_span_right_unit.1 h)
  · refine Eq.trans ?_ (Cell.mat_eq_zero_left _ hu _).symm
    exact Cell.mat_eq_zero_left _ (fun h => hu (mem_span_right_unit.1 h)) _

theorem right_unit_heq (x y : Space k M) :
    HEq ((rightSpread (unitSpace k M)).functor x y) (𝟭 (x ⟶ y)) :=
  functor_heq (tensor_unit x) (tensor_unit y) (fun _ => rfl)
    (fun _ => Finset.ext fun _ => mem_span_right_unit) fun η => mat_cell_right_unit η

/-! ### The interchange -/

/-- The path that takes the steps of `p` beside the start of `r`, then those of `r`. -/
abbrev firstThen (i : Path M × Path M) : Path M :=
  join (pushR i.2.1 i.1) (pushL (tip i.1.1 i.1.2) i.2)

/-- The path that takes the steps of `r` beside the start of `p`, then those of `p`. -/
abbrev secondThen (i : Path M × Path M) : Path M :=
  join (pushL i.1.1 i.2) (pushR (tip i.2.1 i.2.2) i.1)

omit [Monoid M] in
theorem meet_firstThen (i : Path M × Path M) :
    tip (pushR i.2.1 i.1).1 (pushR i.2.1 i.1).2 = (pushL (tip i.1.1 i.1.2) i.2).1 :=
  tip_push' _ _

omit [Monoid M] in
theorem meet_secondThen (i : Path M × Path M) :
    tip (pushL i.1.1 i.2).1 (pushL i.1.1 i.2).2 = (pushR (tip i.2.1 i.2.2) i.1).1 :=
  tip_push' _ _

omit [Monoid M] in
theorem tip_firstThen (i : Path M × Path M) :
    tip (firstThen i).1 (firstThen i).2 = tip i.1.1 i.1.2 ++ tip i.2.1 i.2.2 := by
  rw [tip_join _ _ (meet_firstThen i), tip_push']

omit [Monoid M] in
theorem tip_secondThen (i : Path M × Path M) :
    tip (secondThen i).1 (secondThen i).2 = tip i.1.1 i.1.2 ++ tip i.2.1 i.2.2 := by
  rw [tip_join _ _ (meet_secondThen i), tip_push']

omit [Monoid M] in
theorem length_push (a : Vertex M → Vertex M) (x : Path M) : (push a x).2.length = x.2.length :=
  List.length_map _

omit [Monoid M] in
theorem head_firstThen {n : ℕ} {p : Path M} (r : Path M) (h : p.2.length = n) :
    head n (firstThen (p, r)) = pushR r.1 p :=
  head_join ((length_push _ p).trans h) _

omit [Monoid M] in
theorem rest_firstThen {n : ℕ} {p : Path M} (r : Path M) (h : p.2.length = n) :
    rest n (firstThen (p, r)) = pushL (tip p.1 p.2) r :=
  rest_join ((length_push _ p).trans h) (meet_firstThen (p, r))

omit [Monoid M] in
theorem head_secondThen {n : ℕ} (p : Path M) {r : Path M} (h : r.2.length = n) :
    head n (secondThen (p, r)) = pushL p.1 r :=
  head_join ((length_push _ r).trans h) _

omit [Monoid M] in
theorem rest_secondThen {n : ℕ} (p : Path M) {r : Path M} (h : r.2.length = n) :
    rest n (secondThen (p, r)) = pushR (tip r.1 r.2) p :=
  rest_join ((length_push _ r).trans h) (meet_secondThen (p, r))

omit [Monoid M] in
theorem push_fst (a : Vertex M → Vertex M) (x : Path M) : (push a x).1 = a x.1 := rfl

omit [Monoid M] in
theorem left_firstThen (u : Vertex M) (p r : Path M) :
    firstThen (pushL u p, r) = pushL u (firstThen (p, r)) := by
  simp only [firstThen, pushL, pushR, tip_push']
  simp only [← join_push, push_push, List.append_assoc]

omit [Monoid M] in
theorem left_secondThen (u : Vertex M) (p r : Path M) :
    secondThen (pushL u p, r) = pushL u (secondThen (p, r)) := by
  simp only [secondThen, pushL, pushR]
  simp only [← join_push, push_fst, push_push, List.append_assoc]

omit [Monoid M] in
theorem right_firstThen (u : Vertex M) (p r : Path M) :
    firstThen (p, pushR u r) = pushR u (firstThen (p, r)) := by
  simp only [firstThen, pushL, pushR]
  simp only [← join_push, push_fst, push_push, List.append_assoc]

omit [Monoid M] in
theorem right_secondThen (u : Vertex M) (p r : Path M) :
    secondThen (p, pushR u r) = pushR u (secondThen (p, r)) := by
  simp only [secondThen, pushL, pushR, tip_push']
  simp only [← join_push, push_push, List.append_assoc]

omit [Monoid M] in
theorem middle_firstThen (u : Vertex M) (p r : Path M) :
    firstThen (p, pushL u r) = firstThen (pushR u p, r) := by
  simp only [firstThen, pushL, pushR, tip_push']
  simp only [push_fst, push_push, List.append_assoc]

omit [Monoid M] in
theorem middle_secondThen (u : Vertex M) (p r : Path M) :
    secondThen (p, pushL u r) = secondThen (pushR u p, r) := by
  simp only [secondThen, pushL, pushR, tip_push']
  simp only [push_fst, push_push, List.append_assoc]

section Interchange

variable {a a' b b' : Space k M} (f : a ⟶ a') (g : b ⟶ b')

/-- The composite of `f` beside `b` with `a'` beside `g`. -/
abbrev sourceSpan : tensor a b ⟶ tensor a' b' :=
  (rightSpread b).span f ≫ (leftSpread a').span g

/-- The composite of `a` beside `g` with `f` beside `b'`. -/
abbrev targetSpan : tensor a b ⟶ tensor a' b' :=
  (leftSpread a).span g ≫ (rightSpread b').span f

theorem mem_sourceSpan {x : Path M} :
    x ∈ (sourceSpan f g).paths ↔ ∃ i ∈ f.paths ×ˢ g.paths, firstThen i = x := by
  constructor
  · intro h
    obtain ⟨h₁, h₂⟩ := mem_comp.1 h
    obtain ⟨q, hq, p, hp, e⟩ := Spread.mem_span _ |>.1 h₁
    obtain ⟨p', hp', r, hr, e'⟩ := Spread.mem_span _ |>.1 h₂
    have h₀ : tip p.1 p.2 ++ q = p' ++ r.1 :=
      (tip_push' (· ++ q) p).symm.trans ((congrArg (fun z : Path M => tip z.1 z.2) e).trans
        (congrArg Prod.fst e').symm)
    obtain ⟨rfl, rfl⟩ := List.append_inj h₀
      ((a'.length_eq _ (f.tgt_mem p hp)).trans (a'.length_eq p' hp').symm)
    exact ⟨(p, r), Finset.mem_product.2 ⟨hp, hr⟩,
      (congrArg₂ join e e').trans (join_head_rest _ _)⟩
  · rintro ⟨⟨p, r⟩, hi, rfl⟩
    obtain ⟨hp, hr⟩ := Finset.mem_product.1 hi
    exact join_mem_comp ((rightSpread b).push_mem (g.src_mem r hr) hp)
      ((leftSpread a').push_mem (f.tgt_mem p hp) hr) (meet_firstThen (p, r))

theorem mem_targetSpan {x : Path M} :
    x ∈ (targetSpan f g).paths ↔ ∃ i ∈ f.paths ×ˢ g.paths, secondThen i = x := by
  constructor
  · intro h
    obtain ⟨h₁, h₂⟩ := mem_comp.1 h
    obtain ⟨p', hp', r, hr, e⟩ := Spread.mem_span _ |>.1 h₁
    obtain ⟨q, hq, p, hp, e'⟩ := Spread.mem_span _ |>.1 h₂
    have h₀ : p' ++ tip r.1 r.2 = p.1 ++ q :=
      (tip_push' (p' ++ ·) r).symm.trans ((congrArg (fun z : Path M => tip z.1 z.2) e).trans
        (congrArg Prod.fst e').symm)
    obtain ⟨rfl, rfl⟩ := List.append_inj h₀
      ((a.length_eq p' hp').trans (a.length_eq _ (f.src_mem p hp)).symm)
    exact ⟨(p, r), Finset.mem_product.2 ⟨hp, hr⟩,
      (congrArg₂ join e e').trans (join_head_rest _ _)⟩
  · rintro ⟨⟨p, r⟩, hi, rfl⟩
    obtain ⟨hp, hr⟩ := Finset.mem_product.1 hi
    exact join_mem_comp ((leftSpread a).push_mem (f.src_mem p hp) hr)
      ((rightSpread b').push_mem (g.tgt_mem r hr) hp) (meet_secondThen (p, r))

theorem injOn_firstThen : Set.InjOn firstThen (↑(f.paths ×ˢ g.paths) : Set (Path M × Path M)) := by
  rintro ⟨p, r⟩ hi ⟨p', r'⟩ hj e
  obtain ⟨hp, hr⟩ := Finset.mem_product.1 hi
  obtain ⟨hp', hr'⟩ := Finset.mem_product.1 hj
  have l := f.length_eq p hp
  have l' := f.length_eq p' hp'
  exact Prod.ext
    ((rightSpread b).push_inj (g.src_mem _ hr) (g.src_mem _ hr')
      ((head_firstThen r l).symm.trans ((congrArg (head f.steps) e).trans (head_firstThen r' l')))).2
    ((leftSpread a').push_inj (f.tgt_mem _ hp) (f.tgt_mem _ hp')
      ((rest_firstThen r l).symm.trans ((congrArg (rest f.steps) e).trans (rest_firstThen r' l')))).2

theorem injOn_secondThen :
    Set.InjOn secondThen (↑(f.paths ×ˢ g.paths) : Set (Path M × Path M)) := by
  rintro ⟨p, r⟩ hi ⟨p', r'⟩ hj e
  obtain ⟨hp, hr⟩ := Finset.mem_product.1 hi
  obtain ⟨hp', hr'⟩ := Finset.mem_product.1 hj
  have l := g.length_eq r hr
  have l' := g.length_eq r' hr'
  exact Prod.ext
    ((rightSpread b').push_inj (g.tgt_mem _ hr) (g.tgt_mem _ hr')
      ((rest_secondThen p l).symm.trans
        ((congrArg (rest g.steps) e).trans (rest_secondThen p' l')))).2
    ((leftSpread a).push_inj (f.src_mem _ hp) (f.src_mem _ hp')
      ((head_secondThen p l).symm.trans
        ((congrArg (head g.steps) e).trans (head_secondThen p' l')))).2

/-- The interchange: the exchange of the steps of two paths. -/
def interchange : sourceSpan f g ≅ targetSpan f g where
  hom := swapCell (f.paths ×ˢ g.paths) firstThen secondThen
    (fun i hi => (mem_sourceSpan f g).2 ⟨i, hi, rfl⟩)
    (fun i hi => (mem_targetSpan f g).2 ⟨i, hi, rfl⟩) (fun _ _ => rfl)
    fun i _ => (tip_firstThen i).trans (tip_secondThen i).symm
  inv := swapCell (f.paths ×ˢ g.paths) secondThen firstThen
    (fun i hi => (mem_targetSpan f g).2 ⟨i, hi, rfl⟩)
    (fun i hi => (mem_sourceSpan f g).2 ⟨i, hi, rfl⟩) (fun _ _ => rfl)
    fun i _ => (tip_secondThen i).trans (tip_firstThen i).symm
  hom_inv_id := eq_of_sends fun x hx => by
    obtain ⟨i, hi, rfl⟩ := (mem_sourceSpan f g).1 hx
    exact ⟨_, (sends_swapCell (injOn_firstThen f g) hi).comp
      (sends_swapCell (injOn_secondThen f g) hi), sends_eqToHom rfl hx⟩
  inv_hom_id := eq_of_sends fun x hx => by
    obtain ⟨i, hi, rfl⟩ := (mem_targetSpan f g).1 hx
    exact ⟨_, (sends_swapCell (injOn_secondThen f g) hi).comp
      (sends_swapCell (injOn_firstThen f g) hi), sends_eqToHom rfl hx⟩

theorem sends_interchange {p r : Path M} (hp : p ∈ f.paths) (hr : r ∈ g.paths) :
    Sends (interchange f g).hom (firstThen (p, r)) (secondThen (p, r)) := by
  unfold interchange
  dsimp only
  exact sends_swapCell (injOn_firstThen f g) (Finset.mem_product.2 ⟨hp, hr⟩)

theorem mat_comp_interchange {e : tensor a b ⟶ tensor a' b'} (η : e ⟶ sourceSpan f g) (x : Path M)
    {p r : Path M} (hp : p ∈ f.paths) (hr : r ∈ g.paths) :
    mat (η ≫ (interchange f g).hom) x (secondThen (p, r)) = mat η x (firstThen (p, r)) := by
  unfold interchange
  dsimp only
  exact mat_comp_swapCell (injOn_secondThen f g) (Finset.mem_product.2 ⟨hp, hr⟩) η x

end Interchange

theorem interchange_natural_left {a a' b b' : Space k M} {f f' : a ⟶ a'} (η : f ⟶ f')
    (g : b ⟶ b') :
    ((rightSpread b).cell η ▷ (leftSpread a').span g) ≫ (interchange f' g).hom =
      (interchange f g).hom ≫ ((leftSpread a).span g ◁ (rightSpread b').cell η) :=
  cell_ext_mem fun x hx y hy => by
    obtain ⟨⟨p, r⟩, hi, rfl⟩ := (mem_sourceSpan f g).1 hx
    obtain ⟨⟨p', r'⟩, hi', rfl⟩ := (mem_targetSpan f' g).1 hy
    obtain ⟨hp, hr⟩ := Finset.mem_product.1 hi
    obtain ⟨hp', hr'⟩ := Finset.mem_product.1 hi'
    rw [mat_comp_interchange f' g _ _ hp' hr', mat_comp_of_sends (sends_interchange f g hp hr)]
    change mat (wRight ((rightSpread b).cell η) ((leftSpread a').span g)) _ _ =
      mat (wLeft ((leftSpread a).span g) ((rightSpread b').cell η)) _ _
    have lp : (pushR r.1 p).2.length = f.steps := (List.length_map _).trans (f.length_eq p hp)
    have lp' : (pushR r'.1 p').2.length = f'.steps :=
      (List.length_map _).trans (f'.length_eq p' hp')
    have lr : (pushL p.1 r).2.length = g.steps := (List.length_map _).trans (g.length_eq r hr)
    have lr' : (pushL p'.1 r').2.length = g.steps :=
      (List.length_map _).trans (g.length_eq r' hr')
    trans if r = r' then mat η p p' else 0
    · by_cases e : tip p.1 p.2 = tip p'.1 p'.2 ∧ r = r'
      · obtain ⟨e, rfl⟩ := e
        rw [if_pos rfl, mat_wRight_pos _ _ (by
            change rest f.steps (firstThen (p, r)) = rest f'.steps (firstThen (p', r))
            rw [rest_join lp (meet_firstThen (p, r)), rest_join lp' (meet_firstThen (p', r)), e])
          (by
            change rest f.steps (firstThen (p, r)) ∈ _
            rw [rest_join lp (meet_firstThen (p, r))]
            exact (leftSpread a').push_mem (f.tgt_mem p hp) hr)]
        change mat _ (head f.steps _) (head f'.steps _) = _
        rw [head_join lp, head_join lp', (rightSpread b).mat_cell η (g.src_mem r hr)
          (g.src_mem r hr) hp hp', if_pos rfl]
      · rw [mat_wRight_neg]
        · split_ifs with h
          · by_contra hne
            exact e ⟨(mat_supp η (Ne.symm hne)).2.2.2, h⟩
          · rfl
        · intro h
          change rest f.steps (firstThen (p, r)) = rest f'.steps (firstThen (p', r')) at h
          rw [rest_join lp (meet_firstThen (p, r)), rest_join lp' (meet_firstThen (p', r'))] at h
          exact e ((leftSpread a').push_inj (f.tgt_mem p hp) (f'.tgt_mem p' hp') h)
    · by_cases e : p.1 = p'.1 ∧ r = r'
      · obtain ⟨e, rfl⟩ := e
        rw [if_pos rfl, mat_wLeft_pos _ _ (by
            change head g.steps (secondThen (p, r)) = head g.steps (secondThen (p', r))
            rw [head_join lr, head_join lr', e])
          (by
            change head g.steps (secondThen (p, r)) ∈ _
            rw [head_join lr]
            exact (leftSpread a).push_mem (f.src_mem p hp) hr)]
        change _ = mat _ (rest g.steps _) (rest g.steps _)
        rw [rest_join lr (meet_secondThen (p, r)), rest_join lr' (meet_secondThen (p', r)),
          (rightSpread b').mat_cell η (g.tgt_mem r hr) (g.tgt_mem r hr) hp hp', if_pos rfl]
      · rw [mat_wLeft_neg]
        · split_ifs with h
          · by_contra hne
            exact e ⟨(mat_supp η hne).2.2.1, h⟩
          · rfl
        · intro h
          change head g.steps (secondThen (p, r)) = head g.steps (secondThen (p', r')) at h
          rw [head_join lr, head_join lr'] at h
          exact e ((leftSpread a).push_inj (f.src_mem p hp) (f'.src_mem p' hp') h)

theorem interchange_natural_right {a a' b b' : Space k M} (f : a ⟶ a') {g g' : b ⟶ b'}
    (θ : g ⟶ g') :
    ((rightSpread b).span f ◁ (leftSpread a').cell θ) ≫ (interchange f g').hom =
      (interchange f g).hom ≫ ((leftSpread a).cell θ ▷ (rightSpread b').span f) :=
  cell_ext_mem fun x hx y hy => by
    obtain ⟨⟨p, r⟩, hi, rfl⟩ := (mem_sourceSpan f g).1 hx
    obtain ⟨⟨p', r'⟩, hi', rfl⟩ := (mem_targetSpan f g').1 hy
    obtain ⟨hp, hr⟩ := Finset.mem_product.1 hi
    obtain ⟨hp', hr'⟩ := Finset.mem_product.1 hi'
    rw [mat_comp_interchange f g' _ _ hp' hr', mat_comp_of_sends (sends_interchange f g hp hr)]
    change mat (wLeft ((rightSpread b).span f) ((leftSpread a').cell θ)) _ _ =
      mat (wRight ((leftSpread a).cell θ) ((rightSpread b').span f)) _ _
    have lp : (pushR r.1 p).2.length = f.steps := (List.length_map _).trans (f.length_eq p hp)
    have lp' : (pushR r'.1 p').2.length = f.steps :=
      (List.length_map _).trans (f.length_eq p' hp')
    have lr : (pushL p.1 r).2.length = g.steps := (List.length_map _).trans (g.length_eq r hr)
    have lr' : (pushL p'.1 r').2.length = g'.steps :=
      (List.length_map _).trans (g'.length_eq r' hr')
    trans if p = p' then mat θ r r' else 0
    · by_cases e : r.1 = r'.1 ∧ p = p'
      · obtain ⟨e, rfl⟩ := e
        rw [if_pos rfl, mat_wLeft_pos _ _ (by
            change head f.steps (firstThen (p, r)) = head f.steps (firstThen (p, r'))
            rw [head_join lp, head_join lp', e])
          (by
            change head f.steps (firstThen (p, r)) ∈ _
            rw [head_join lp]
            exact (rightSpread b).push_mem (g.src_mem r hr) hp)]
        change mat _ (rest f.steps _) (rest f.steps _) = _
        rw [rest_join lp (meet_firstThen (p, r)), rest_join lp' (meet_firstThen (p, r')),
          (leftSpread a').mat_cell θ (f.tgt_mem p hp) (f.tgt_mem p hp) hr hr', if_pos rfl]
      · rw [mat_wLeft_neg]
        · split_ifs with h
          · by_contra hne
            exact e ⟨(mat_supp θ (Ne.symm hne)).2.2.1, h⟩
          · rfl
        · intro h
          change head f.steps (firstThen (p, r)) = head f.steps (firstThen (p', r')) at h
          rw [head_join lp, head_join lp'] at h
          exact e ((rightSpread b).push_inj (g.src_mem r hr) (g'.src_mem r' hr') h)
    · by_cases e : tip r.1 r.2 = tip r'.1 r'.2 ∧ p = p'
      · obtain ⟨e, rfl⟩ := e
        rw [if_pos rfl, mat_wRight_pos _ _ (by
            change rest g.steps (secondThen (p, r)) = rest g'.steps (secondThen (p, r'))
            rw [rest_join lr (meet_secondThen (p, r)), rest_join lr' (meet_secondThen (p, r')), e])
          (by
            change rest g.steps (secondThen (p, r)) ∈ _
            rw [rest_join lr (meet_secondThen (p, r))]
            exact (rightSpread b').push_mem (g.tgt_mem r hr) hp)]
        change _ = mat _ (head g.steps _) (head g'.steps _)
        rw [head_join lr, head_join lr', (leftSpread a).mat_cell θ (f.src_mem p hp)
          (f.src_mem p hp) hr hr', if_pos rfl]
      · rw [mat_wRight_neg]
        · split_ifs with h
          · by_contra hne
            exact e ⟨(mat_supp θ hne).2.2.2, h⟩
          · rfl
        · intro h
          change rest g.steps (secondThen (p, r)) = rest g'.steps (secondThen (p', r')) at h
          rw [rest_join lr (meet_secondThen (p, r)), rest_join lr' (meet_secondThen (p', r'))] at h
          exact e ((rightSpread b').push_inj (g.tgt_mem r hr) (g'.tgt_mem r' hr') h)

omit [Field k] in
/-- A path of a composite is a concatenation. -/
theorem exists_join {f : X ⟶ Y} {g : Y ⟶ Z} {x : Path M} (hx : x ∈ (f ≫ g).paths) :
    ∃ p ∈ f.paths, ∃ q ∈ g.paths, tip p.1 p.2 = q.1 ∧ join p q = x :=
  ⟨_, (mem_comp.1 hx).1, _, (mem_comp.1 hx).2, rfl, join_head_rest _ _⟩

omit [Field k] in
theorem mem_assoc {f : W ⟶ X} {g : X ⟶ Y} {h : Y ⟶ Z} {x : Path M} :
    x ∈ ((f ≫ g) ≫ h).paths ↔ x ∈ (f ≫ g ≫ h).paths := by
  rw [span_assoc]

theorem sends_assoc_hom {f : W ⟶ X} {g : X ⟶ Y} {h : Y ⟶ Z} {x : Path M}
    (hx : x ∈ ((f ≫ g) ≫ h).paths) : Sends (α_ f g h).hom x x :=
  sends_eqToHom (span_assoc f g h) hx

theorem sends_assoc_inv {f : W ⟶ X} {g : X ⟶ Y} {h : Y ⟶ Z} {x : Path M}
    (hx : x ∈ (f ≫ g ≫ h).paths) : Sends (α_ f g h).inv x x :=
  sends_eqToHom (span_assoc f g h).symm hx

theorem interchange_comp_left {a a' a'' b b' : Space k M} (f : a ⟶ a') (f' : a' ⟶ a'')
    (g : b ⟶ b') (e₁ : sourceSpan (f ≫ f') g =
      ((rightSpread b).span f ≫ (rightSpread b).span f') ≫ (leftSpread a'').span g)
    (e₂ : (leftSpread a).span g ≫ (rightSpread b').span f ≫ (rightSpread b').span f' =
      targetSpan (f ≫ f') g) :
    (interchange (f ≫ f') g).hom = eqToHom e₁ ≫ (α_ _ _ _).hom ≫
      ((rightSpread b).span f ◁ (interchange f' g).hom) ≫ (α_ _ _ _).inv ≫
      ((interchange f g).hom ▷ (rightSpread b').span f') ≫ (α_ _ _ _).hom ≫ eqToHom e₂ :=
  eq_of_sends fun x hx => by
    obtain ⟨⟨pp, r⟩, hi, rfl⟩ := (mem_sourceSpan (f ≫ f') g).1 hx
    obtain ⟨hpp, hr⟩ := Finset.mem_product.1 hi
    refine ⟨_, sends_interchange (f ≫ f') g hpp hr, ?_⟩
    obtain ⟨p, hp, p', hp', hm, rfl⟩ := exists_join hpp
    have m1 : tip (pushR r.1 p).1 (pushR r.1 p).2 = (pushR r.1 p').1 := by
      rw [tip_push', hm]; rfl
    have x₁ : firstThen (join p p', r) = join (pushR r.1 p) (firstThen (p', r)) := by
      simp only [firstThen, ← join_push]
      rw [tip_join _ _ hm, join_assoc]
    have x₂ : join (pushR r.1 p) (secondThen (p', r)) =
        join (firstThen (p, r)) (pushR (tip r.1 r.2) p') := by
      simp only [firstThen, secondThen]
      rw [← hm, join_assoc]
    have x₃ : join (secondThen (p, r)) (pushR (tip r.1 r.2) p') =
        secondThen (join p p', r) := by
      simp only [secondThen, ← join_push]
      rw [join_assoc]
      rfl
    have h₁ := Sends.wLeft ((rightSpread b).push_mem (g.src_mem r hr) hp)
      (q := firstThen (p', r)) m1 (sends_interchange f' g hp' hr)
    have h₂ := Sends.wRight ((rightSpread b').push_mem (g.tgt_mem r hr) hp')
      (p := firstThen (p, r)) ((tip_firstThen (p, r)).trans (congrArg (· ++ _) hm))
      (sends_interchange f g hp hr)
    rw [x₁, ← x₃]
    rw [x₂] at h₁
    exact (sends_eqToHom e₁ (x₁ ▸ hx)).comp ((sends_assoc_hom (mem_assoc.2 h₁.mem.1)).comp
      (h₁.comp ((sends_assoc_inv h₁.mem.2.1).comp (h₂.comp ((sends_assoc_hom h₂.mem.2.1).comp
        (sends_eqToHom e₂ (mem_assoc.1 h₂.mem.2.1)))))))

theorem interchange_comp_right {a a' b b' b'' : Space k M} (f : a ⟶ a') (g : b ⟶ b')
    (g' : b' ⟶ b'') (e₁ : sourceSpan f (g ≫ g') =
      (rightSpread b).span f ≫ (leftSpread a').span g ≫ (leftSpread a').span g')
    (e₂ : ((leftSpread a).span g ≫ (leftSpread a).span g') ≫ (rightSpread b'').span f =
      targetSpan f (g ≫ g')) :
    (interchange f (g ≫ g')).hom = eqToHom e₁ ≫ (α_ _ _ _).inv ≫
      ((interchange f g).hom ▷ (leftSpread a').span g') ≫ (α_ _ _ _).hom ≫
      ((leftSpread a).span g ◁ (interchange f g').hom) ≫ (α_ _ _ _).inv ≫ eqToHom e₂ :=
  eq_of_sends fun x hx => by
    obtain ⟨⟨p, rr⟩, hi, rfl⟩ := (mem_sourceSpan f (g ≫ g')).1 hx
    obtain ⟨hp, hrr⟩ := Finset.mem_product.1 hi
    refine ⟨_, sends_interchange f (g ≫ g') hp hrr, ?_⟩
    obtain ⟨r, hr, r', hr', hm, rfl⟩ := exists_join hrr
    have x₁ : firstThen (p, join r r') = join (firstThen (p, r)) (pushL (tip p.1 p.2) r') := by
      simp only [firstThen, ← join_push]
      rw [join_assoc]
      rfl
    have x₂ : join (secondThen (p, r)) (pushL (tip p.1 p.2) r') =
        join (pushL p.1 r) (firstThen (p, r')) := by
      simp only [firstThen, secondThen]
      rw [← hm, join_assoc]
    have x₃ : join (pushL p.1 r) (secondThen (p, r')) = secondThen (p, join r r') := by
      simp only [secondThen, ← join_push]
      rw [tip_join _ _ hm, join_assoc]
    have h₁ := Sends.wRight ((leftSpread a').push_mem (f.tgt_mem p hp) hr')
      (p := firstThen (p, r)) ((tip_firstThen (p, r)).trans (congrArg (tip p.1 p.2 ++ ·) hm))
      (sends_interchange f g hp hr)
    have h₂ := Sends.wLeft ((leftSpread a).push_mem (f.src_mem p hp) hr)
      (q := firstThen (p, r'))
      ((tip_push' (p.1 ++ ·) r).trans (congrArg (p.1 ++ ·) hm)) (sends_interchange f g' hp hr')
    rw [x₁, ← x₃]
    rw [x₂] at h₁
    exact (sends_eqToHom e₁ (x₁ ▸ hx)).comp ((sends_assoc_inv (mem_assoc.1 h₁.mem.1)).comp
      (h₁.comp ((sends_assoc_hom h₁.mem.2.1).comp (h₂.comp ((sends_assoc_inv h₂.mem.2.1).comp
        (sends_eqToHom e₂ (mem_assoc.2 h₂.mem.2.1)))))))

variable (k M) in
/-- Graded 2-vector spaces as a linear Gray category on one object. -/
def gray : LinearGrayCat.{0, 0} k (Fin 1) where
  hom _ _ := twoCat k M
  unit _ := unitSpace k M
  tensor X Y := tensor X Y
  tensor_assoc := tensor_assoc
  unit_tensor := unit_tensor
  tensor_unit := tensor_unit
  left a := (leftSpread a).twoFun
  right b := (rightSpread b).twoFun
  left_unit := left_unit_heq
  right_unit := right_unit_heq
  left_tensor := left_tensor_heq
  right_tensor := right_tensor_heq
  left_right := left_right_heq
  interchange f g := interchange f g
  interchange_natural_left η g := interchange_natural_left η g
  interchange_natural_right f _ _ θ := interchange_natural_right f θ
  interchange_comp_left f f' g := interchange_comp_left f f' g _ _
  interchange_comp_right f g g' := interchange_comp_right f g g' _ _
  left_interchange {_ _ _ _} c {a a' b b'} f g := by
    refine heq_of_sends (tensor_assoc c a b).symm (tensor_assoc c a' b').symm rfl ?_ rfl ?_
      fun x hx => ?_
    · ext x
      change x ∈ ((leftSpread c).span (sourceSpan f g)).paths ↔
        x ∈ (sourceSpan ((leftSpread c).span f) g).paths
      rw [Spread.mem_span, mem_sourceSpan]
      constructor
      · rintro ⟨u, hu, z, hz, rfl⟩
        obtain ⟨⟨p, r⟩, hi, rfl⟩ := (mem_sourceSpan f g).1 hz
        obtain ⟨hp, hr⟩ := Finset.mem_product.1 hi
        exact ⟨(pushL u p, r), Finset.mem_product.2 ⟨(leftSpread c).push_mem hu hp, hr⟩,
          left_firstThen u p r⟩
      · rintro ⟨⟨z, r⟩, hi, rfl⟩
        obtain ⟨hz, hr⟩ := Finset.mem_product.1 hi
        obtain ⟨u, hu, p, hp, rfl⟩ := Spread.mem_span _ |>.1 hz
        exact ⟨u, hu, _, (mem_sourceSpan f g).2 ⟨(p, r), Finset.mem_product.2 ⟨hp, hr⟩, rfl⟩,
          (left_firstThen u p r).symm⟩
    · ext x
      change x ∈ ((leftSpread c).span (targetSpan f g)).paths ↔
        x ∈ (targetSpan ((leftSpread c).span f) g).paths
      rw [Spread.mem_span, mem_targetSpan]
      constructor
      · rintro ⟨u, hu, z, hz, rfl⟩
        obtain ⟨⟨p, r⟩, hi, rfl⟩ := (mem_targetSpan f g).1 hz
        obtain ⟨hp, hr⟩ := Finset.mem_product.1 hi
        exact ⟨(pushL u p, r), Finset.mem_product.2 ⟨(leftSpread c).push_mem hu hp, hr⟩,
          left_secondThen u p r⟩
      · rintro ⟨⟨z, r⟩, hi, rfl⟩
        obtain ⟨hz, hr⟩ := Finset.mem_product.1 hi
        obtain ⟨u, hu, p, hp, rfl⟩ := Spread.mem_span _ |>.1 hz
        exact ⟨u, hu, _, (mem_targetSpan f g).2 ⟨(p, r), Finset.mem_product.2 ⟨hp, hr⟩, rfl⟩,
          (left_secondThen u p r).symm⟩
    · obtain ⟨u, hu, z, hz, rfl⟩ := Spread.mem_span _ |>.1 hx
      obtain ⟨⟨p, r⟩, hi, rfl⟩ := (mem_sourceSpan f g).1 hz
      obtain ⟨hp, hr⟩ := Finset.mem_product.1 hi
      refine ⟨_, (sends_interchange f g hp hr).spread _ hu, ?_⟩
      change Sends _ (pushL u (firstThen (p, r))) (pushL u (secondThen (p, r)))
      rw [← left_firstThen, ← left_secondThen]
      exact sends_interchange _ _ ((leftSpread c).push_mem hu hp) hr
  right_interchange {_ _ _ _} c {a a' b b'} f g := by
    refine heq_of_sends (tensor_assoc a b c) (tensor_assoc a' b' c) rfl ?_ rfl ?_ fun x hx => ?_
    · ext x
      change x ∈ ((rightSpread c).span (sourceSpan f g)).paths ↔
        x ∈ (sourceSpan f ((rightSpread c).span g)).paths
      rw [Spread.mem_span, mem_sourceSpan]
      constructor
      · rintro ⟨u, hu, z, hz, rfl⟩
        obtain ⟨⟨p, r⟩, hi, rfl⟩ := (mem_sourceSpan f g).1 hz
        obtain ⟨hp, hr⟩ := Finset.mem_product.1 hi
        exact ⟨(p, pushR u r), Finset.mem_product.2 ⟨hp, (rightSpread c).push_mem hu hr⟩,
          right_firstThen u p r⟩
      · rintro ⟨⟨p, z⟩, hi, rfl⟩
        obtain ⟨hp, hz⟩ := Finset.mem_product.1 hi
        obtain ⟨u, hu, r, hr, rfl⟩ := Spread.mem_span _ |>.1 hz
        exact ⟨u, hu, _, (mem_sourceSpan f g).2 ⟨(p, r), Finset.mem_product.2 ⟨hp, hr⟩, rfl⟩,
          (right_firstThen u p r).symm⟩
    · ext x
      change x ∈ ((rightSpread c).span (targetSpan f g)).paths ↔
        x ∈ (targetSpan f ((rightSpread c).span g)).paths
      rw [Spread.mem_span, mem_targetSpan]
      constructor
      · rintro ⟨u, hu, z, hz, rfl⟩
        obtain ⟨⟨p, r⟩, hi, rfl⟩ := (mem_targetSpan f g).1 hz
        obtain ⟨hp, hr⟩ := Finset.mem_product.1 hi
        exact ⟨(p, pushR u r), Finset.mem_product.2 ⟨hp, (rightSpread c).push_mem hu hr⟩,
          right_secondThen u p r⟩
      · rintro ⟨⟨p, z⟩, hi, rfl⟩
        obtain ⟨hp, hz⟩ := Finset.mem_product.1 hi
        obtain ⟨u, hu, r, hr, rfl⟩ := Spread.mem_span _ |>.1 hz
        exact ⟨u, hu, _, (mem_targetSpan f g).2 ⟨(p, r), Finset.mem_product.2 ⟨hp, hr⟩, rfl⟩,
          (right_secondThen u p r).symm⟩
    · obtain ⟨u, hu, z, hz, rfl⟩ := Spread.mem_span _ |>.1 hx
      obtain ⟨⟨p, r⟩, hi, rfl⟩ := (mem_sourceSpan f g).1 hz
      obtain ⟨hp, hr⟩ := Finset.mem_product.1 hi
      refine ⟨_, (sends_interchange f g hp hr).spread _ hu, ?_⟩
      change Sends _ (pushR u (firstThen (p, r))) (pushR u (secondThen (p, r)))
      rw [← right_firstThen, ← right_secondThen]
      exact sends_interchange _ _ hp ((rightSpread c).push_mem hu hr)
  middle_interchange {_ _ _ _} c {a a' b b'} f g := by
    refine heq_of_sends (tensor_assoc a c b) (tensor_assoc a' c b') rfl ?_ rfl ?_ fun x hx => ?_
    · ext x
      change x ∈ (sourceSpan ((rightSpread c).span f) g).paths ↔
        x ∈ (sourceSpan f ((leftSpread c).span g)).paths
      rw [mem_sourceSpan, mem_sourceSpan]
      constructor
      · rintro ⟨⟨z, r⟩, hi, rfl⟩
        obtain ⟨hz, hr⟩ := Finset.mem_product.1 hi
        obtain ⟨u, hu, p, hp, rfl⟩ := Spread.mem_span _ |>.1 hz
        exact ⟨(p, pushL u r), Finset.mem_product.2 ⟨hp, (leftSpread c).push_mem hu hr⟩,
          middle_firstThen u p r⟩
      · rintro ⟨⟨p, z⟩, hi, rfl⟩
        obtain ⟨hp, hz⟩ := Finset.mem_product.1 hi
        obtain ⟨u, hu, r, hr, rfl⟩ := Spread.mem_span _ |>.1 hz
        exact ⟨(pushR u p, r), Finset.mem_product.2 ⟨(rightSpread c).push_mem hu hp, hr⟩,
          (middle_firstThen u p r).symm⟩
    · ext x
      change x ∈ (targetSpan ((rightSpread c).span f) g).paths ↔
        x ∈ (targetSpan f ((leftSpread c).span g)).paths
      rw [mem_targetSpan, mem_targetSpan]
      constructor
      · rintro ⟨⟨z, r⟩, hi, rfl⟩
        obtain ⟨hz, hr⟩ := Finset.mem_product.1 hi
        obtain ⟨u, hu, p, hp, rfl⟩ := Spread.mem_span _ |>.1 hz
        exact ⟨(p, pushL u r), Finset.mem_product.2 ⟨hp, (leftSpread c).push_mem hu hr⟩,
          middle_secondThen u p r⟩
      · rintro ⟨⟨p, z⟩, hi, rfl⟩
        obtain ⟨hp, hz⟩ := Finset.mem_product.1 hi
        obtain ⟨u, hu, r, hr, rfl⟩ := Spread.mem_span _ |>.1 hz
        exact ⟨(pushR u p, r), Finset.mem_product.2 ⟨(rightSpread c).push_mem hu hp, hr⟩,
          (middle_secondThen u p r).symm⟩
    · obtain ⟨⟨z, r⟩, hi, rfl⟩ := (mem_sourceSpan _ g).1 hx
      obtain ⟨hz, hr⟩ := Finset.mem_product.1 hi
      obtain ⟨u, hu, p, hp, rfl⟩ := Spread.mem_span _ |>.1 hz
      refine ⟨_, sends_interchange _ g hz hr, ?_⟩
      rw [← middle_firstThen, ← middle_secondThen]
      exact sends_interchange f _ hp ((leftSpread c).push_mem hu hr)

end ShortProofs.GradedPaths
