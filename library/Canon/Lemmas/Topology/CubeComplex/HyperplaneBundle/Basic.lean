import Canon.Lemmas.Topology.CubeComplex.Labelling.Hyperplanes
import Canon.Lemmas.Topology.CubeComplex.SpecialOfHalfspaces

/-!
# The interval bundle over the hyperplanes of a cube complex

A cube has a midcube for each of its coordinates.  The midcubes of the cubes of a complex are glued
to the hyperplanes of the complex, and the cubes, with a copy for each midcube, are glued to an
interval bundle over the hyperplanes.  The components of this bundle are the hyperplanes in the
sense of the classes of edges dual to them, and the components of its boundary are the classes of
parallel oriented edges.

## Main definitions

* `CubeComplex.MarkedPoint`: a point of a cube with a marked coordinate.
* `CubeComplex.IsGlued`: the gluing of a facet along the marked coordinate to a cube.
* `CubeComplex.IsHyperplaneBundle`: the quotient of the marked points by the gluings.

## Main results

* `CubeComplex.eqvGen_isGlued_iff`: marked points are glued when they lie in one smallest face along
  the marked coordinate.
* `CubeComplex.IsHyperplaneBundle.mem_connectedComponent_iff`,
  `CubeComplex.IsHyperplaneBundle.mem_connectedComponentIn_iff`: the components of the bundle and of
  its boundary.
-/

universe u v

open Function Set Topology

noncomputable section

namespace CubeComplex

/-- The midpoint of the interval. -/
def half : unitInterval :=
  ⟨1 / 2, by norm_num, by norm_num⟩

@[simp]
theorem turn_half (b : Bool) : turn b half = half :=
  Subtype.ext (by rw [coe_turn]; cases b <;> norm_num [half])

/-- The varying coordinates of a subcube are determined by its inclusion. -/
theorem Subcube.free_eq_of_apply_eq {m n : ℕ} {φ φ' : Subcube m n} (h : φ.apply = φ'.apply)
    (i : Fin m) : φ.free i = φ'.free i := by
  by_contra hne
  have h1 := congrFun (congrFun h (update (fun _ => half) i 0)) (φ.free i)
  rw [apply_update, apply_update, update_self, update_of_ne hne, ← h, apply_free, turn_half] at h1
  have h2 := congrArg Subtype.val h1
  rw [coe_turn] at h2
  split_ifs at h2 <;> norm_num [half] at h2

variable {X : Type u} [TopologicalSpace X] (K : CubeComplex X)

/-- The points of the cubes with a marked coordinate. -/
abbrev MarkedPoint : Type u :=
  Σ c : (Σ n, K.cell n × Fin n), Cube c.1

/-- A facet along the marked coordinate is glued to a cube, in which the same coordinate is
marked. -/
def IsGlued (p q : K.MarkedPoint) : Prop :=
  ∃ (n : ℕ) (e : K.cell (n + 1)) (j : Fin (n + 1)) (b : Bool) (e' : K.cell n) (σ : CubeIsometry n),
    (∀ x, K.map e (faceInclusion j b x) = K.map e' (σ.apply x)) ∧ ∃ (i : Fin n) (x : Cube n),
      p = ⟨⟨n + 1, e, j.succAbove (σ.perm i)⟩, faceInclusion j b x⟩ ∧ q = ⟨⟨n, e', i⟩, σ.apply x⟩

/-- The marked point `q` is the marked point `p` seen in a face along the marked coordinate. -/
def IsMarkedFace (p q : K.MarkedPoint) : Prop :=
  ∃ φ : Subcube q.1.1 p.1.1, K.IsFace p.1.2.1 φ q.1.2.1 ∧ φ.free q.1.2.2 = p.1.2.2 ∧
    φ.apply q.2 = p.2

/-- No smaller face along the marked coordinate contains the point. -/
def IsReduced (p : K.MarkedPoint) : Prop :=
  ∀ j, j ≠ p.1.2.2 → 0 < (p.2 j : ℝ) ∧ (p.2 j : ℝ) < 1

variable {K}

theorem isMarkedFace_refl (p : K.MarkedPoint) : K.IsMarkedFace p p :=
  ⟨Subcube.refl _, isFace_refl _, rfl, Subcube.refl_apply _⟩

theorem IsMarkedFace.trans {p q r : K.MarkedPoint} (h : K.IsMarkedFace p q)
    (h' : K.IsMarkedFace q r) : K.IsMarkedFace p r := by
  obtain ⟨φ, h1, h2, h3⟩ := h
  obtain ⟨φ', h1', h2', h3'⟩ := h'
  exact ⟨φ.comp φ', h1.comp h1', (congrArg φ.free h2').trans h2, by
    rw [Subcube.comp_apply, h3', h3]⟩

/-- To prove a statement about marked faces, it is enough to treat the points of a face. -/
theorem IsMarkedFace.elim {M : K.MarkedPoint → K.MarkedPoint → Prop}
    (H : ∀ {m n : ℕ} {e : K.cell n} {φ : Subcube m n} {e' : K.cell m} (i : Fin m) (y : Cube m),
      K.IsFace e φ e' → M ⟨⟨n, e, φ.free i⟩, φ.apply y⟩ ⟨⟨m, e', i⟩, y⟩) {p q : K.MarkedPoint}
    (h : K.IsMarkedFace p q) : M p q := by
  obtain ⟨⟨n, e, i⟩, x⟩ := p
  obtain ⟨⟨m, e', i'⟩, y⟩ := q
  obtain ⟨φ, h1, h2, h3⟩ := h
  have := H i' y h1
  rw [h2, h3] at this
  exact this

theorem IsGlued.isMarkedFace {p q : K.MarkedPoint} (h : K.IsGlued p q) : K.IsMarkedFace p q := by
  obtain ⟨n, e, j, b, e', σ, hσ, i, x, rfl, rfl⟩ := h
  let τ : Subcube n n := ⟨σ.perm.toEmbedding, σ.flip, fun _ => false⟩
  have hτ : ∀ w, σ.apply (τ.apply w) = w := fun w => funext fun j => by
    have h1 : τ.apply w (σ.perm j) = turn (σ.flip j) (w j) := τ.apply_free w j
    change turn (σ.flip j) (τ.apply w (σ.perm j)) = w j
    rw [h1, turn_turn]
  have hσi : Injective σ.apply := LeftInverse.injective σ.symm_apply
  refine ⟨(facet j b).comp τ, fun w => ?_, rfl, ?_⟩
  · rw [Subcube.comp_apply, facet_apply, hσ, hτ]
  · rw [Subcube.comp_apply, facet_apply, hσi (hτ (σ.apply x))]

/-- Every marked point is glued to one in a smallest face along the marked coordinate. -/
theorem exists_isReduced (p : K.MarkedPoint) :
    ∃ q, Relation.EqvGen K.IsGlued p q ∧ K.IsMarkedFace p q ∧ K.IsReduced q := by
  obtain ⟨⟨n, e, i⟩, x⟩ := p
  induction n with
  | zero => exact i.elim0
  | succ n ih =>
    by_cases h : K.IsReduced ⟨⟨n + 1, e, i⟩, x⟩
    · exact ⟨_, .refl _, isMarkedFace_refl _, h⟩
    · simp only [IsReduced, not_forall] at h
      obtain ⟨j, hj, h⟩ := h
      obtain ⟨b, hb⟩ : ∃ b, x j = endPoint b := by
        by_cases h0 : x j = 0
        · exact ⟨false, h0⟩
        by_cases h1 : x j = 1
        · exact ⟨true, h1⟩
        exact absurd ⟨unitInterval.pos_iff_ne_zero.2 h0, unitInterval.lt_one_iff_ne_one.2 h1⟩ h
      obtain ⟨l, rfl⟩ := Fin.exists_succAbove_eq hj.symm
      obtain ⟨e', σ, hσ⟩ := K.exists_face e j b
      obtain ⟨k, rfl⟩ := σ.perm.surjective l
      obtain ⟨q, hq, hf, hq'⟩ := ih e' k (σ.apply (j.removeNth x))
      have h : K.IsGlued ⟨⟨n + 1, e, j.succAbove (σ.perm k)⟩, x⟩
          ⟨⟨n, e', k⟩, σ.apply (j.removeNth x)⟩ :=
        ⟨n, e, j, b, e', σ, hσ, k, j.removeNth x, by
          rw [faceInclusion, ← hb, Fin.insertNth_self_removeNth], rfl⟩
      exact ⟨q, .trans _ _ _ (.rel _ _ h) hq, h.isMarkedFace.trans hf, hq'⟩

/-- The smallest face along the marked coordinate is unique. -/
theorem IsMarkedFace.eq {p q r : K.MarkedPoint} (hq : K.IsMarkedFace p q) (hq' : K.IsReduced q)
    (hr : K.IsMarkedFace p r) (hr' : K.IsReduced r) : q = r := by
  obtain ⟨⟨n, e, i⟩, x⟩ := p
  obtain ⟨⟨m, e₁, i₁⟩, y⟩ := q
  obtain ⟨⟨k, e₂, i₂⟩, z⟩ := r
  obtain ⟨φ, h1, h2, h3⟩ := hq
  obtain ⟨φ', h1', h2', h3'⟩ := hr
  dsimp only at φ φ' h1 h2 h3 h1' h2' h3'
  have hi : ∀ {m} {e : K.cell m} {i : Fin m} {y : Cube m}, K.IsReduced ⟨⟨m, e, i⟩, y⟩ →
      IsInterior (update y i half) := fun {m e i y} h j => by
    rcases eq_or_ne j i with rfl | hj
    · rw [update_self]
      norm_num [half]
    · rw [update_of_ne hj]
      exact h j hj
  have hu : φ.apply (update y i₁ half) = φ'.apply (update z i₂ half) := by
    rw [Subcube.apply_update, Subcube.apply_update, h2, h2', h3, h3', turn_half, turn_half]
  have h := (K.rep_unique (hi hq') (hi hr') hu h1 h1').1
  simp only [Sigma.mk.injEq] at h
  obtain ⟨rfl, h⟩ := h
  simp only [heq_eq_eq, Prod.mk.injEq] at h
  obtain ⟨rfl, h⟩ := h
  have ha : φ.apply = φ'.apply := h1.apply_eq (hi hq') (h ▸ hu) h1'
  obtain rfl : i₁ = i₂ := φ.free.injective (by
    rw [h2, Subcube.free_eq_of_apply_eq ha, h2'])
  obtain rfl : y = z := φ.apply_injective (by rw [h3, ha, h3'])
  rfl

/-- Marked points are glued when they lie in the same smallest face along the marked
coordinate. -/
theorem eqvGen_isGlued_iff {p q : K.MarkedPoint} : Relation.EqvGen K.IsGlued p q ↔
    ∃ r, K.IsReduced r ∧ K.IsMarkedFace p r ∧ K.IsMarkedFace q r := by
  refine ⟨fun h => ?_, fun ⟨r, hr, hp, hq⟩ => ?_⟩
  · induction h with
    | rel p q h =>
      obtain ⟨r, -, hr, hr'⟩ := exists_isReduced q
      exact ⟨r, hr', h.isMarkedFace.trans hr, hr⟩
    | refl p =>
      obtain ⟨r, -, hr, hr'⟩ := exists_isReduced p
      exact ⟨r, hr', hr, hr⟩
    | symm p q _ ih => exact ih.imp fun _ h => ⟨h.1, h.2.2, h.2.1⟩
    | trans p q r _ _ h h' =>
      obtain ⟨a, ha, hp, hq⟩ := h
      obtain ⟨b, hb, hq', hr⟩ := h'
      obtain rfl := hq.eq ha hq' hb
      exact ⟨a, ha, hp, hr⟩
  · obtain ⟨a, ha, ha', ha''⟩ := exists_isReduced p
    obtain ⟨b, hb, hb', hb''⟩ := exists_isReduced q
    obtain rfl := ha'.eq ha'' hp hr
    obtain rfl := hb'.eq hb'' hq hr
    exact ha.trans _ _ _ hb.symm

namespace MarkedPoint

/-- The height of a marked point is its marked coordinate. -/
def height (p : K.MarkedPoint) : unitInterval :=
  p.2 p.1.2.2

/-- The marked point at another height over the same point of the hyperplane. -/
def move (p : K.MarkedPoint) (t : unitInterval) : K.MarkedPoint :=
  ⟨p.1, update p.2 p.1.2.2 t⟩

@[simp]
theorem height_move (p : K.MarkedPoint) (t : unitInterval) : (p.move t).height = t :=
  update_self _ _ _

@[simp]
theorem move_move (p : K.MarkedPoint) (s t : unitInterval) : (p.move s).move t = p.move t :=
  congrArg (Sigma.mk p.1) (update_idem _ _ _)

@[simp]
theorem move_height (p : K.MarkedPoint) : p.move p.height = p :=
  congrArg (Sigma.mk p.1) (update_eq_self _ _)

/-- A side of the cube in the marked direction, that starts at height `0` for `false` and at height
`1` for `true`. -/
def side (p : K.MarkedPoint) (b : Bool) : K.End :=
  K.side p.1.2.1 (fun _ => b) p.1.2.2

theorem exists_height_eq_iff {p : K.MarkedPoint} :
    (∃ b, p.height = endPoint b) ↔ p.height = 0 ∨ p.height = 1 := by
  simp [Bool.exists_bool, endPoint]

end MarkedPoint

/-- A face along the marked coordinate keeps the heights and the directions of the marked sides, or
reverses them all. -/
theorem IsMarkedFace.exists_turn {p q : K.MarkedPoint} (h : K.IsMarkedFace p q) :
    ∃ b, p.height = turn b q.height ∧ (∀ t, K.IsMarkedFace (p.move t) (q.move (turn b t))) ∧
      ∀ b', K.Parallel (p.side (xor b b')) (q.side b') := by
  refine h.elim (M := fun p q => ∃ b, p.height = turn b q.height ∧
    (∀ t, K.IsMarkedFace (p.move t) (q.move (turn b t))) ∧
      ∀ b', K.Parallel (p.side (xor b b')) (q.side b')) fun {m n e φ e'} i y h1 =>
    ⟨φ.flip i, φ.apply_free y i, fun t => ⟨φ, h1, rfl, ?_⟩, fun b' => ?_⟩
  · refine (φ.apply_update y i _).trans ?_
    rw [turn_turn]
    rfl
  · rw [MarkedPoint.side, MarkedPoint.side, ← h1.side_eq]
    exact parallel_side e (by rw [Subcube.applyCorner_free])

/-- The sides of a cube in one direction are dual to one hyperplane. -/
theorem sameHyperplane_side {n : ℕ} (e : K.cell n) (c c' : Fin n → Bool) (i : Fin n) :
    K.SameHyperplane (K.side e c i) (K.side e c' i) := by
  by_cases h : c i = c' i
  · exact Or.inl (parallel_side e h)
  · refine Or.inr ?_
    rw [← side_update]
    exact parallel_side e (by rw [update_self]; exact Bool.eq_not_of_ne h)

/-- An oriented edge is the side of its edge at its start. -/
theorem side_self (a : K.End) : K.side a.1 (fun _ => a.2) 0 = a := by
  refine (IsEdgeAt.eq_side fun t => congrArg (K.map a.1) (funext fun j => ?_)).symm
  rw [Subsingleton.elim j 0, update_self]

/-- The start of an oriented edge as a marked point. -/
def End.point (a : K.End) : K.MarkedPoint :=
  ⟨⟨1, a.1, 0⟩, fun _ => endPoint a.2⟩

/-- A corner of a cube with a marked coordinate is the start of its side in this direction. -/
theorem isMarkedFace_corner {n : ℕ} (e : K.cell n) (c : Fin n → Bool) (i : Fin n) :
    K.IsMarkedFace ⟨⟨n, e, i⟩, corner c⟩ (K.side e c i).point := by
  have ha := K.isEdgeAt_side e c i
  set a := K.side e c i
  let φ : Subcube 1 n := ⟨⟨fun _ => i, fun _ _ _ => Subsingleton.elim _ _⟩,
    fun _ => xor (c i) a.2, c⟩
  have hφ : ∀ w, φ.apply w = update (corner c) i (turn (xor (c i) a.2) (w 0)) := fun w => by
    funext j
    rcases eq_or_ne j i with rfl | hj
    · rw [update_self]
      exact φ.apply_free w 0
    · rw [update_of_ne hj]
      exact φ.apply_fixed w fun ⟨_, h⟩ => hj h.symm
  refine ⟨φ, fun (w : Cube 1) => ?_, rfl, ?_⟩
  · refine (congrArg (K.map e) (hφ w)).trans ?_
    rw [turn_xor]
    refine (ha (turn a.2 (w 0))).trans (congrArg (K.map a.1) (funext fun j => ?_))
    rw [Subsingleton.elim j 0]
    exact turn_turn _ _
  · change φ.apply (fun _ => endPoint a.2) = corner c
    rw [hφ, turn_endPoint, show ∀ a b : Bool, xor (xor a b) b = a by decide]
    exact update_eq_self i (corner c)

variable {N : Type v} [TopologicalSpace N] {ψ : K.MarkedPoint → N}

/-- The interval bundle over the hyperplanes: the quotient of the cubes with a marked coordinate by
the gluings along this coordinate. -/
structure IsHyperplaneBundle (ψ : K.MarkedPoint → N) : Prop where
  isQuotientMap : IsQuotientMap ψ
  eq_iff (p q : K.MarkedPoint) : ψ p = ψ q ↔ Relation.EqvGen K.IsGlued p q

namespace IsHyperplaneBundle

omit [TopologicalSpace N] in
variable (ψ) in
/-- The boundary of the bundle. -/
def boundary : Set N :=
  ψ '' {p | p.height = 0 ∨ p.height = 1}

omit [TopologicalSpace N] in
theorem point_mem_boundary (a : K.End) : ψ a.point ∈ boundary ψ :=
  ⟨_, MarkedPoint.exists_height_eq_iff.1 ⟨a.2, rfl⟩, rfl⟩

variable (h : IsHyperplaneBundle ψ)

include h

theorem eq_of_isMarkedFace {p q : K.MarkedPoint} (hpq : K.IsMarkedFace p q) : ψ p = ψ q := by
  obtain ⟨r, -, hq, hr⟩ := exists_isReduced q
  exact (h.eq_iff p q).2 (eqvGen_isGlued_iff.2 ⟨r, hr, hpq.trans hq, hq⟩)

theorem eq_of_isReduced {p q : K.MarkedPoint} (hp : K.IsReduced p) (hq : K.IsReduced q)
    (hpq : ψ p = ψ q) : p = q := by
  obtain ⟨r, hr, hp', hq'⟩ := eqvGen_isGlued_iff.1 ((h.eq_iff p q).1 hpq)
  exact ((isMarkedFace_refl p).eq hp hp' hr).trans (hq'.eq hr (isMarkedFace_refl q) hq)

theorem continuous_mk (c : Σ n, K.cell n × Fin n) : Continuous fun x : Cube c.1 => ψ ⟨c, x⟩ :=
  h.isQuotientMap.continuous.comp continuous_sigmaMk

section Invariant

variable {P : K.MarkedPoint → Prop} (hP : ∀ p q, K.IsMarkedFace p q → (P p ↔ P q))

include hP

/-- A property of marked points that is the same in all faces is a property of the points of the
bundle. -/
theorem mem_image_iff {p : K.MarkedPoint} : ψ p ∈ ψ '' {p | P p} ↔ P p := by
  refine ⟨fun ⟨q, hq, hqp⟩ => ?_, fun hp => ⟨p, hp, rfl⟩⟩
  obtain ⟨r, -, hq', hp⟩ := eqvGen_isGlued_iff.1 ((h.eq_iff q p).1 hqp)
  exact (hP p r hp).2 ((hP q r hq').1 hq)

theorem isOpen_image (ho : ∀ c, IsOpen {x : Cube c.1 | P ⟨c, x⟩}) : IsOpen (ψ '' {p | P p}) :=
  h.isQuotientMap.isOpen_preimage.1 (isOpen_sigma_iff.2 fun c => by
    convert ho c using 1
    exact Set.ext fun x => h.mem_image_iff hP)

theorem isClosed_image (hc : ∀ c, IsClosed {x : Cube c.1 | P ⟨c, x⟩}) :
    IsClosed (ψ '' {p | P p}) :=
  h.isQuotientMap.isClosed_preimage.1 (isClosed_sigma_iff.2 fun c => by
    convert hc c using 1
    exact Set.ext fun x => h.mem_image_iff hP)

end Invariant

/-- A cube of the bundle lies in the component of the starts of its marked sides. -/
theorem connectedComponent_eq_point {n : ℕ} (e : K.cell n) (i : Fin n) (x : Cube n)
    (c : Fin n → Bool) :
    connectedComponent (ψ ⟨⟨n, e, i⟩, x⟩) = connectedComponent (ψ (K.side e c i).point) := by
  rw [← h.eq_of_isMarkedFace (isMarkedFace_corner e c i)]
  exact connectedComponent_eq ((isPreconnected_range
    (h.continuous_mk ⟨n, e, i⟩)).subset_connectedComponent ⟨x, rfl⟩ ⟨corner c, rfl⟩)

/-- The components of the bundle are its parts over the hyperplanes. -/
theorem mem_connectedComponent_iff {a b : K.End} :
    ψ b.point ∈ connectedComponent (ψ a.point) ↔ K.SameHyperplane a b := by
  have hE := sameHyperplane_equivalence (K := K)
  constructor
  · intro hb
    have hP : ∀ p q, K.IsMarkedFace p q →
        (K.SameHyperplane a (p.side false) ↔ K.SameHyperplane a (q.side false)) := fun p q hpq => by
      obtain ⟨b, -, -, hs⟩ := hpq.exists_turn
      have : K.SameHyperplane (p.side false) (q.side false) :=
        hE.trans (sameHyperplane_side _ _ _ _) (Or.inl (hs false))
      exact ⟨fun h => hE.trans h this, fun h => hE.trans h (hE.symm this)⟩
    have hcl : IsClopen (ψ '' {p | K.SameHyperplane a (p.side false)}) :=
      ⟨h.isClosed_image hP fun c => isClosed_const (X := Cube c.1)
        (p := K.SameHyperplane a (K.side c.2.1 (fun _ => false) c.2.2)),
        h.isOpen_image hP fun c => isOpen_const (X := Cube c.1)
        (p := K.SameHyperplane a (K.side c.2.1 (fun _ => false) c.2.2))⟩
    have hs : ∀ a : K.End, K.SameHyperplane (a.point.side false) a := fun a =>
      (congrArg (K.SameHyperplane _) (side_self a)).mp (sameHyperplane_side a.1 _ _ 0)
    exact hE.trans ((h.mem_image_iff hP).1 (hcl.connectedComponent_subset
      ((h.mem_image_iff hP).2 (hE.symm (hs a))) hb)) (hs b)
  · intro hab
    have hpar : ∀ {a b : K.End}, K.Parallel a b →
        connectedComponent (ψ a.point) = connectedComponent (ψ b.point) := fun {a b} hab => by
      induction hab with
      | rel a b hab =>
        obtain ⟨e, c, i, j, -, ha, hb⟩ := hab
        rw [ha.eq_side, hb.eq_side, ← h.connectedComponent_eq_point e i (corner c) c,
          ← h.connectedComponent_eq_point e i (corner c)]
      | refl a => rfl
      | symm a b _ ih => exact ih.symm
      | trans a b c _ _ ih₁ ih₂ => exact ih₁.trans ih₂
    have hrev : connectedComponent (ψ b.reverse.point) = connectedComponent (ψ b.point) :=
      (connectedComponent_eq ((isPreconnected_range (h.continuous_mk
        ⟨1, b.1, 0⟩)).subset_connectedComponent ⟨_, rfl⟩ ⟨_, rfl⟩)).symm
    rw [hab.elim hpar fun h' => (hpar h').trans hrev]
    exact mem_connectedComponent

/-- The components of the boundary are its parts along the classes of parallel oriented edges. -/
theorem mem_connectedComponentIn_iff {a b : K.End} :
    ψ b.point ∈ connectedComponentIn (boundary ψ) (ψ a.point) ↔ K.Parallel a b := by
  constructor
  · intro hb
    by_contra hab
    let At (P : K.End → Prop) (p : K.MarkedPoint) : Prop :=
      ∃ b, p.height = endPoint b ∧ P (p.side b)
    have hAt : ∀ {P : K.End → Prop}, (∀ c d, K.Parallel c d → P c → P d) → ∀ p q,
        K.IsMarkedFace p q → (At P p ↔ At P q) := fun {P} hP p q hpq => by
      obtain ⟨b, hb, -, hs⟩ := hpq.exists_turn
      refine ⟨fun ⟨b', hb', hP'⟩ => ⟨xor b b', ?_, hP _ _ (hs _) (by simpa using hP')⟩,
        fun ⟨b', hb', hP'⟩ => ⟨xor b b', ?_, hP _ _ (hs b').symm hP'⟩⟩
      · rw [← turn_endPoint, ← hb', hb, turn_turn]
      · rw [hb, hb', turn_endPoint]
    have hcl : ∀ {P : K.End → Prop}, (∀ c d, K.Parallel c d → P c → P d) →
        IsClosed (ψ '' {p | At P p}) := fun {P} hP => h.isClosed_image (hAt hP) fun c => by
      simp only [At, Bool.exists_bool]
      have : ∀ b, IsClosed {x : Cube c.1 | x c.2.2 = endPoint b ∧
          P (K.side c.2.1 (fun _ => b) c.2.2)} := fun b =>
        (isClosed_eq (continuous_apply _) continuous_const).inter isClosed_const
      exact (this false).union (this true)
    have hpt : ∀ {P : K.End → Prop} (c : K.End), P c → At P c.point := fun {P} c hP =>
      ⟨c.2, rfl, (congrArg P (side_self c)).mpr hP⟩
    have hP : ∀ c d, K.Parallel c d → K.Parallel a c → K.Parallel a d := fun c d h h' =>
      h'.trans _ _ _ h
    have hP' : ∀ c d, K.Parallel c d → ¬K.Parallel a c → ¬K.Parallel a d := fun c d h h' h'' =>
      h' (h''.trans _ _ _ h.symm)
    obtain ⟨z, -, ⟨p, ⟨c, hc, hp⟩, rfl⟩, hp'⟩ := isPreconnected_closed_iff.1
      (isPreconnected_connectedComponentIn (x := ψ a.point) (F := boundary ψ)) _ _ (hcl hP)
      (hcl hP') (by
        refine (connectedComponentIn_subset _ _).trans ?_
        rintro _ ⟨p, hp, rfl⟩
        obtain ⟨c, hc⟩ := MarkedPoint.exists_height_eq_iff.2 hp
        by_cases hac : K.Parallel a (p.side c)
        · exact Or.inl ⟨p, ⟨c, hc, hac⟩, rfl⟩
        · exact Or.inr ⟨p, ⟨c, hc, hac⟩, rfl⟩)
      ⟨_, mem_connectedComponentIn (point_mem_boundary a), a.point, hpt a (.refl _), rfl⟩
      ⟨_, hb, b.point, hpt (P := fun c => ¬K.Parallel a c) b hab, rfl⟩
    obtain ⟨c', hc', hp'⟩ := (h.mem_image_iff (hAt hP')).1 hp'
    rw [hc] at hc'
    exact hp' (StandardCube.endPoint_injective hc' ▸ hp)
  · intro hab
    suffices H : connectedComponentIn (boundary ψ) (ψ a.point) =
        connectedComponentIn (boundary ψ) (ψ b.point) from
      H ▸ mem_connectedComponentIn (point_mem_boundary b)
    induction hab with
    | rel a b hab =>
      obtain ⟨e, c, i, j, hij, ha, hb⟩ := hab
      rw [ha.eq_side, hb.eq_side, ← h.eq_of_isMarkedFace (isMarkedFace_corner e c i),
        ← h.eq_of_isMarkedFace (isMarkedFace_corner e _ i)]
      refine connectedComponentIn_eq ((isPreconnected_range ((h.continuous_mk ⟨2, e, i⟩).comp
        (continuous_const.update j continuous_id :
          Continuous fun t => update (corner c) j t))).subset_connectedComponentIn
        ⟨corner c j, by simp⟩ ?_ ⟨endPoint (!c j), ?_⟩)
      · rintro _ ⟨t, rfl⟩
        refine ⟨_, MarkedPoint.exists_height_eq_iff.1 ⟨c i, ?_⟩, rfl⟩
        exact update_of_ne hij _ _
      · exact congrArg (fun x : Cube 2 => ψ ⟨⟨2, e, i⟩, x⟩) (comp_update endPoint c j _).symm
    | refl a => rfl
    | symm a b _ ih => exact ih.symm
    | trans a b c _ _ ih₁ ih₂ => exact ih₁.trans ih₂

end IsHyperplaneBundle

end CubeComplex
