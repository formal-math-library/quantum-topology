/-
A ring round the end of a string on the surface of a ball.
-/
import Canon.Lemmas.FurtherNotions.WalkerWangBoundary.OpenStringValues
import Canon.Lemmas.FurtherNotions.WalkerWangBoundary.RingCharge
import Canon.Lemmas.FurtherNotions.WalkerWangBoundary.SignStrings
import Canon.Models.FurtherNotions.WalkerWangBoundary.SolidTorusString

/-!
# A ring round the end of a string

The surface of a ball is cut into the six squares of a cube, which lie in the top sheet, so that the
outside is above. The six edges that meet neither the vertex `6` nor the opposite vertex `7` form a
ring round `6`, with the vertices `0` to `5` in this order; those with an even number have an edge
to `6`, the others one to `7`. An open string runs out of the ring, from `6` over `0` and `1` to
`7`. The operators of the ring and of the string commute for the toric code and anticommute for the
semions, so the ring reads the charge that a semion string leaves at its end.

## Main definitions

* `FurtherNotions.WalkerWang.CubeBall.squares`: the curves of the squares.
* `FurtherNotions.WalkerWang.CubeBall.ring`, `FurtherNotions.WalkerWang.CubeBall.arc`: the two strings.

## Main results

* `FurtherNotions.WalkerWang.SurfaceString.op_single`: the value of an open string of the toric code or
  of the semions on a configuration, from the outcome of its steps.
* `FurtherNotions.WalkerWang.CubeBall.ring_arc`: the ring and the open string.
* `FurtherNotions.WalkerWang.CubeBall.ring_semion`: the charge at the end of a semion string.
-/

open CombinatorialMapB FusionTheory LatticeConjectures LatticeConjectures.SignModel

set_option synthInstance.maxSize 2000

namespace FurtherNotions.WalkerWang

universe u

/-- Two operators that agree on the admissible configurations agree on the states without a violated
vertex. -/
theorem apply_eq_of_isAdmissibleAt {M D : Type u} [Fintype M] [DecidableEq M] [Fintype D]
    [DecidableEq D] {V E F : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {T : FusionTheory M} {Γ : CombinatorialMapB D V E F} {b : {dir : E → D // Γ.IsBranching dir}}
    {f g : EuclideanSpace ℂ ((x : E ⊕ V) → T.SiteBasis Γ x) →L[ℂ]
      EuclideanSpace ℂ ((x : E ⊕ V) → T.SiteBasis Γ x)}
    (h : ∀ c, (∀ v, T.IsAdmissibleAt Γ b.1 c v) →
      f (EuclideanSpace.single c 1) = g (EuclideanSpace.single c 1))
    {Ω : EuclideanSpace ℂ ((x : E ⊕ V) → T.SiteBasis Γ x)}
    (hΩ : ∀ v, T.vertexProj Γ b v Ω = Ω) : f Ω = g Ω := by
  have hsum : Ω = ∑ c, Ω c • EuclideanSpace.single c (1 : ℂ) := by
    refine PiLp.ext fun d => ?_
    simp [Pi.single_apply]
  rw [hsum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [map_smul, map_smul]
  by_cases hc : ∀ v, T.IsAdmissibleAt Γ b.1 c v
  · rw [h c hc]
  · obtain ⟨v, hv⟩ := not_forall.1 hc
    have h0 := congrFun (congrArg WithLp.ofLp (hΩ v)) c
    simp only [FusionTheory.vertexProj, Matrix.ofLp_toEuclideanCLM, Matrix.mulVec_diagonal,
      if_neg hv, zero_mul] at h0
    rw [← h0, zero_smul, zero_smul]

variable {D V E F : Type} [Fintype D] [DecidableEq D] [Fintype V] [DecidableEq V] [Fintype E]
  [DecidableEq E] {Γ : CombinatorialMapB D V E F} {b : {dir : E → D // Γ.IsBranching dir}}

omit [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] in
/-- A configuration is admissible at a vertex if its labels fuse at the root. -/
theorem isAdmissibleAt_signConfig (w : Bool) (l : E → ℤˣ) {v : V} {r : D}
    (hr : Γ.vert r = v ∧ Γ.IsRoot b.1 r ∧ ∀ r', Γ.vert r' = v → Γ.IsRoot b.1 r' → r' = r) :
    (signTheory w).IsAdmissibleAt Γ b.1 (signConfig w l) v ↔ Balanced b l r := by
  constructor
  · intro h
    obtain ⟨x, hx⟩ := h r hr.1 (Or.inl hr.2.1)
    exact ((isStateAt_signConfig b w l hr.2.1 x).1 hx).2
  · rintro h r' hr' (h' | h')
    · obtain rfl := hr.2.2 r' hr' h'
      exact ⟨_, (isStateAt_signConfig b w l h' _).2 ⟨rfl, h⟩⟩
    · exact absurd hr.2.1 (h' r hr.1)

variable {P : Type*} {L : PlaquetteCurves Γ P}

/-- The image of a configuration under an open string, from the outcome of its steps. -/
theorem SurfaceString.op_single (C : SurfaceString L) (hC : C.stop ≠ C.curves.start none)
    (w : Bool) (s : ℤˣ) {steps : List (D ⊕ (D × Bool × Bool))}
    (hsteps : (C.points.flatMap fun x => C.curves.chordSteps b x (C.curves.chord x)) =
      steps.map Sum.inl)
    (hv : ∀ d, Sum.inl d ∈ steps → Γ.vert d ∈ C.vertices) {rt : V → D}
    (hrt : ∀ v, Γ.vert (rt v) = v ∧ Γ.IsRoot b.1 (rt v) ∧
      ∀ r, Γ.vert r = v → Γ.IsRoot b.1 r → r = rt v)
    {l l' : E → ℤˣ} (hl : ∀ v ∈ C.vertices, Balanced b l (rt v))
    (hl' : ∀ v ∈ C.vertices, Balanced b l' (rt v))
    (hlab : ∀ e, l' e = if ∃ x ∈ C.stop :: C.points, x.2.1 = false ∧ Γ.edge x.1 = e then
      s * l e else l e)
    {j : ℤˣ × ℤˣ} {n : ZMod 4} (hn : ∀ v ∈ C.vertices, (tipWalk b w s steps
      (stateAt b rt l, j)).map (fun r => (r.2, r.1.1 v)) = some (n, stateAt b rt l' v))
    (hj : ∀ i, i ≠ j → tipWalk b w s steps (stateAt b rt l, i) = none) :
    C.op (signTheory w) (signBraiding w) b s (EuclideanSpace.single (signConfig w l) 1) =
      iPow n • EuclideanSpace.single (signConfig w l') 1 := by
  obtain ⟨c', z, -, -, hc', h⟩ := C.exists_op_single w hC b s (c := signConfig w l) fun v hv =>
    (isAdmissibleAt_signConfig w l (hrt v)).2 (hl v hv)
  obtain ⟨k, rfl⟩ := exists_eq_signConfig w c'
  have hk : ∀ (k : E → ℤˣ) e, (signTheory w).dartLabel Γ (signConfig w k) (b.1 e) = k e :=
    fun k e => congrArg k (b.2.1 e)
  obtain rfl : k = l' := funext fun e => by
    have he := hc' (b.1 e)
    rw [hk, hk, b.2.1 e] at he
    rw [he, hlab]
  -- the outcome of the steps
  obtain ⟨r, hr, hr'⟩ := Option.map_eq_some_iff.1 (hn (Γ.vert (C.curves.start none).1)
    (List.mem_toFinset.2 (List.mem_map_of_mem List.mem_cons_self)))
  rw [hr] at hn
  have hn' : (tipWalk b w s steps (stateAt b rt l, j)).map Prod.snd = some n := by
    rw [hr]
    exact congrArg some (Prod.mk.inj hr').1
  have hG : ∀ r ∈ tipWalk b w s steps (stateAt b rt l, j), ∀ v ∈ C.vertices,
      r.1.1 v = stateAt b rt k v := by
    rw [hr]
    rintro _ ⟨⟩ v hv
    exact (Prod.mk.inj (Option.some.inj (hn v hv))).2
  have hz := congrArg (fun v => v.ofLp (signConfig w k)) h
  rw [SurfaceString.op, FusionTheory.WalkerWangTest.toEuclideanCLM_single] at hz
  simp only [Matrix.of_apply, PiLp.smul_apply, PiLp.single_apply, if_true, smul_eq_mul,
    mul_one] at hz
  have hs : (C.points.flatMap fun x => C.curves.chordSteps b x (C.curves.chord x)).map
      (C.stepMatrix (signTheory w) (signBraiding w) b s) =
      steps.map (stringStep b w s C.vertices) := by
    rw [hsteps, List.map_map]
    exact List.map_congr_left fun a _ => by cases a <;> rfl
  rw [h, ← hz]
  refine congrArg (· • _) ((if_pos ⟨fun e he => ?_, fun _ _ => rfl⟩).trans
    ((congrArg (fun l : List (Matrix _ _ ℂ) => stateSum b w _ _ _ _ l.reverse.prod) hs).trans
      (stateSum_eq b w s C.curves.trivalent hv hC hrt hl hl' j hn' hG hj)))
  rw [hk, hk, hlab, if_neg]
  rintro ⟨x, hx, h0, hxe⟩
  exact he x hx h0 hxe

namespace CubeBall

/-- The `k`-th dart after `d` at the same vertex. Three darts `3 v`, `3 v + 1`, `3 v + 2` are at the
vertex `v`. -/
abbrev turn (k : ℕ) (d : Fin 24) : Fin 24 := Fin.ofNat 24 (3 * (d / 3) + (d + k) % 3)

/-- The other end of the edge of a dart. -/
abbrev otherEnd : Fin 24 → Fin 24 :=
  ![4, 18, 15, 8, 0, 21, 10, 19, 3, 14, 6, 23, 16, 20, 9, 2, 12, 22, 1, 7, 13, 5, 17, 11]

/-- The edges: those of the ring are `0` to `5`. -/
abbrev edgeOf : Fin 24 → Fin 12 :=
  ![0, 6, 5, 1, 0, 9, 2, 7, 1, 3, 2, 10, 4, 8, 3, 5, 4, 11, 6, 7, 8, 9, 11, 10]

/-- The square to the left of a dart: `0`, `1` and `4` have the vertex `6`. -/
abbrev squareOf : Fin 24 → Fin 6 :=
  ![0, 1, 2, 0, 2, 3, 4, 0, 3, 4, 3, 5, 1, 4, 5, 1, 5, 2, 0, 4, 1, 2, 5, 3]

/-- The surface of a cube. -/
def cube : CombinatorialMapB (Fin 24) (Fin 8) (Fin 12) (Fin 6) :=
  ofTables ⟨turn 1, turn 2, by decide +kernel, by decide +kernel⟩
    ⟨otherEnd, otherEnd, by decide +kernel, by decide +kernel⟩
    (fun d => Fin.ofNat 8 (d / 3)) edgeOf squareOf 4
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

/-- The edges of one more curve: of the ring, or of a circle that passes the vertices `6`, `0`, `1`,
`7`, `3` and `4`. -/
abbrev IsExtra : Option Bool → Fin 12 → Prop
  | none, _ => False
  | some true, e => e < 6
  | some false, e => e ∈ ({0, 3, 6, 8, 9, 10} : Finset (Fin 12))

/-- Whether an edge is one of the extra curve can be decided. -/
instance (k : Option Bool) (e : Fin 12) : Decidable (IsExtra k e) := by
  unfold IsExtra
  split <;> infer_instance

/-- The points on an edge: those of the two squares and that of the extra curve between them. -/
abbrev mid (k : Option Bool) (e : Fin 12) (top : Bool) : ℕ :=
  bif top then if IsExtra k e then 3 else 2 else 0

/-- The dart and the number of the other end of the chord at a point. The last point of a leg goes
to the first point of the next leg, round the corner of a square. -/
abbrev partnerIndex (k : Option Bool) (d : Fin 24) (i : ℕ) : Fin 24 × ℕ :=
  if i + 1 = mid k (edgeOf d) true then (turn 1 d, 0)
  else if i = 0 then (turn 2 d, mid k (edgeOf (turn 2 d)) true - 1)
  else (if IsExtra k (edgeOf (turn 1 d)) then turn 1 d else turn 2 d, 1)

/-- The other end of each chord is a point of its side. -/
theorem partnerIndex_lt (k : Option Bool) : ∀ x : cube.SidePoint (mid k) fun _ => 0,
    (partnerIndex k x.1 x.2.2.2).2 <
      cube.sidePoints (mid k) (fun _ => 0) (partnerIndex k x.1 x.2.2.2).1 false x.2.2.1 := by
  revert k
  decide +kernel

/-- The other end of the chord at a point. -/
def partner (k : Option Bool) (x : cube.SidePoint (mid k) fun _ => 0) :
    cube.SidePoint (mid k) fun _ => 0 :=
  ⟨(partnerIndex k x.1 x.2.2.2).1, false, x.2.2.1, ⟨_, partnerIndex_lt k x⟩⟩

/-- Each point is the other end of the chord at its partner. -/
theorem partner_partner (k : Option Bool) : ∀ x, partner k (partner k x) = x := by
  revert k
  decide +kernel

/-- The darts at which the curves of the squares start. -/
abbrev startDart : Fin 6 → Fin 24 := ![0, 1, 2, 5, 6, 11]

/-- The curves of the squares start at the last point of their dart. -/
def start (k : Option Bool) (p : Fin 6) : cube.SidePoint (mid k) fun _ => 0 :=
  ⟨startDart p, false, true, ⟨mid k (edgeOf (startDart p)) true - 1, by
    revert k p; decide +kernel⟩⟩

/-- The curves of the six squares. -/
def squares : cube.PlaquetteSystem (Fin 6) where
  trivalent := by decide +kernel
  mid := mid none
  corner := fun _ => 0
  chord := ⟨partner none, partner none, partner_partner none, partner_partner none⟩
  start := start none
  chord_chord := by decide +kernel
  chord_ne := by decide +kernel
  chord_vert := by decide +kernel
  chord_sheet := by decide +kernel
  noncrossing := by decide +kernel
  start_mid := by decide +kernel
  once := once_of_periodic _ _ 4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  cover := cover_of_periodic _ _ 4 (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- The same curves and one more, `none`: the ring or the circle. -/
def squaresAndCurve (isRing : Bool) : cube.PlaquetteSystem (Option (Fin 6)) where
  trivalent := by decide +kernel
  mid := mid isRing
  corner := fun _ => 0
  chord := ⟨partner isRing, partner isRing, partner_partner isRing, partner_partner isRing⟩
  start := fun p => p.elim
    ⟨bif isRing then 0 else 1, false, true, ⟨1, by revert isRing; decide +kernel⟩⟩ (start isRing)
  chord_chord := by revert isRing; decide +kernel
  chord_ne := by revert isRing; decide +kernel
  chord_vert := by revert isRing; decide +kernel
  chord_sheet := by revert isRing; decide +kernel
  noncrossing := by revert isRing; decide +kernel
  start_mid := by revert isRing; decide +kernel
  once := once_of_periodic _ _ 12 (by decide +kernel) (by revert isRing; decide +kernel)
    (by revert isRing; decide +kernel)
  cover := cover_of_periodic _ _ 12 (by decide +kernel) (by revert isRing; decide +kernel)
    (by revert isRing; decide +kernel)

/-- Distances of the gaps from one in their piece, without an extra curve. -/
abbrev distances : Fin 24 → List (List ℕ) :=
  ![[[0], [3, 0, 3], [1], [2]], [[2], [3, 1, 5], [3], [4]], [[2], [5, 1, 3], [1], [2]],
    [[3], [6, 2, 4], [2], [3]], [[1], [4, 1, 4], [2], [3]], [[3], [4, 2, 6], [4], [5]],
    [[6], [7, 4, 9], [7], [8]], [[6], [9, 4, 6], [5], [6]], [[4], [5, 3, 7], [5], [6]],
    [[9], [10, 6, 10], [8], [9]], [[7], [10, 5, 8], [8], [9]], [[7], [8, 5, 10], [8], [9]],
    [[6], [9, 4, 7], [7], [8]], [[6], [7, 4, 9], [7], [8]], [[8], [9, 5, 9], [7], [8]],
    [[3], [4, 2, 6], [4], [5]], [[5], [6, 3, 8], [6], [7]], [[5], [8, 3, 5], [4], [5]],
    [[3], [6, 2, 4], [4], [5]], [[5], [5, 3, 8], [6], [7]], [[5], [8, 3, 6], [4], [5]],
    [[4], [7, 3, 5], [5], [6]], [[6], [6, 4, 9], [7], [8]], [[6], [9, 4, 7], [5], [6]]]

set_option synthInstance.maxSize 4000 in
/-- The squares leave the inside and the outside. -/
theorem natCard_pieces : Nat.card (Quot squares.AreAdjacent) = 2 :=
  natCard_quot_areAdjacent squares
    (fun g => if g.2.1 = false ∧ g.2.2.1 = true ∧ (g.2.2.2 : ℕ) = 1 then 1 else 0)
    ![⟨0, false, false, ⟨0, by decide +kernel⟩⟩, ⟨0, false, true, ⟨1, by decide +kernel⟩⟩]
    (fun g => rankOf distances g.1 g.2.1 g.2.2.1 g.2.2.2)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

/-- The pieces beside the ring: the inside, `0`, and the outside, of which the ring cuts off the
piece `2`, that of the vertex `6`. -/
abbrev ringPiece (d : Fin 24) (c top : Bool) (i : ℕ) : Fin 3 :=
  if c = true ∨ top = false ∨ i = 0 ∨ i = mid (some true) (edgeOf d) true then 0
  else if squareOf (if i = 1 then otherEnd d else d) ∈ ({0, 1, 4} : Finset (Fin 6)) then 2 else 1

set_option synthInstance.maxSize 4000 in
/-- The ring cuts the outside in two. -/
theorem natCard_pieces_ring : Nat.card (Quot (squaresAndCurve true).AreAdjacent) = 3 :=
  natCard_quot_areAdjacent (squaresAndCurve true)
    (fun g => ringPiece g.1 g.2.1 g.2.2.1 g.2.2.2)
    ![⟨0, false, false, ⟨0, by decide +kernel⟩⟩, ⟨0, false, true, ⟨1, by decide +kernel⟩⟩,
      ⟨0, false, true, ⟨2, by decide +kernel⟩⟩]
    (fun g => rankOf distances g.1 g.2.1 g.2.2.1
      (if (g.2.2.2 : ℕ) = mid (some true) (edgeOf g.1) true then 2 else min g.2.2.2 1))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

/-- The first point of a leg in the top sheet. -/
abbrev firstPoint (d : Fin 24) : cube.SidePoint (mid none) fun _ => 0 :=
  ⟨d, false, true, ⟨0, by revert d; decide +kernel⟩⟩

/-- A square goes from the first point of a leg to the leg before. -/
theorem partner_firstPoint_ne : ∀ d, (partner none (firstPoint d)).1 ≠ d := by
  decide +kernel

/-- The squares cellulate a manifold whose boundary has genus zero. -/
theorem isBoundedCellulation_squares : IsBoundedCellulation (ofSystem squares) 0 := by
  refine ⟨fun d => ⟨firstPoint d, 0, rfl, rfl, fun k hk => absurd hk (Nat.not_lt_zero k), rfl,
    partner_firstPoint_ne d⟩, ?_⟩
  rw [SolidTorus.natCard_pieces_ofSystem, natCard_pieces]
  simp

/-- The number of a point on an edge when there is one more curve: the first point stays the first
and the last one the last. -/
def keepIndex (isRing : Bool) (d : Fin 24) (c top : Bool) :
    Fin (cube.sidePoints (mid none) (fun _ => 0) d c top) ↪o
      Fin (cube.sidePoints (mid isRing) (fun _ => 0) d c top) :=
  OrderEmbedding.ofStrictMono
    (fun i => ⟨if (i : ℕ) = 0 then 0 else mid isRing (edgeOf d) top - 1, by
      revert isRing d c top; decide +kernel⟩)
    (by
      unfold StrictMono
      revert isRing d c top
      decide +kernel)

/-- A point of `squares` as a point of `squaresAndCurve`. -/
abbrev keep (isRing : Bool) (x : cube.SidePoint (mid none) fun _ => 0) :
    cube.SidePoint (mid isRing) fun _ => 0 :=
  ⟨x.1, x.2.1, x.2.2.1, keepIndex isRing _ _ _ x.2.2.2⟩

/-- The chords, the other sides and the starts of the curves stay the same. -/
theorem keep_squares (isRing : Bool) :
    (∀ x, keep isRing (partner none x) = partner isRing (keep isRing x)) ∧
      (∀ x, keep isRing (joinPoint x) = joinPoint (keep isRing x)) ∧
        ∀ p, keep isRing (start none p) = start isRing p := by
  revert isRing
  decide +kernel

/-- The ring, or the open string from the vertex `6` over `0` and `1` to `7`. -/
def path (isRing : Bool) : SurfaceString (ofSystem squares) where
  curves := ofSystem (squaresAndCurve isRing)
  stop := ⟨bif isRing then 0 else 21, false, true, ⟨1, by revert isRing; decide +kernel⟩⟩
  source := bif isRing then 1 else 6
  target := bif isRing then 0 else 7
  sourceCells := {p | (bif isRing then 1 else 6) ∈ (ofSystem squares).plaquetteVertices p}
  targetCells := {p | (bif isRing then 0 else 7) ∈ (ofSystem squares).plaquetteVertices p}
  isSubsystem := ⟨keepIndex isRing, keep_squares isRing⟩
  once q x hx y hy := by
    obtain ⟨m, -, rfl⟩ := List.mem_iterate.1 hx
    obtain ⟨n, -, rfl⟩ := List.mem_iterate.1 hy
    exact (squaresAndCurve isRing).once q m n
  stop_mem := (ofSystem (squaresAndCurve isRing)).mem_loop_iff_iterate.2
    ⟨bif isRing then 0 else 2, by revert isRing; decide +kernel⟩
  stop_mid := rfl
  source_eq := by revert isRing; decide +kernel
  target_eq := by revert isRing; decide +kernel
  mem_sourceCells := fun _ => Iff.rfl
  mem_targetCells := fun _ => Iff.rfl

/-- The ring. -/
abbrev ring : SurfaceString (ofSystem squares) := path true

/-- The open string. -/
abbrev arc : SurfaceString (ofSystem squares) := path false

/-- The edges of the ring follow it. At `6` and at `7` some edges leave and some enter. -/
abbrev along : {dir : Fin 12 → Fin 24 // cube.IsBranching dir} :=
  ⟨![0, 3, 6, 9, 12, 15, 1, 19, 20, 5, 23, 22], by decide +kernel⟩

/-- The roots of the vertices. -/
abbrev root : Fin 8 → Fin 24 := ![2, 4, 6, 9, 12, 15, 18, 21]

/-- Each vertex has one root. -/
theorem root_unique : ∀ v, cube.vert (root v) = v ∧ cube.IsRoot along.1 (root v) ∧
    ∀ r, cube.vert r = v → cube.IsRoot along.1 r → r = root v := by
  decide +kernel

/-- The labels with the values `x` on the ring that fuse at its vertices. -/
abbrev labels (x : Fin 6 → ℤˣ) : Fin 12 → ℤˣ :=
  ![x 0, x 1, x 2, x 3, x 4, x 5, x 0 * x 5, x 1 * x 2, x 3 * x 4, x 1 * x 0, x 2 * x 3, x 4 * x 5]

/-- The points of the ring and of the circle. -/
theorem loop_squaresAndCurve (isRing : Bool) : (ofSystem (squaresAndCurve isRing)).loop none =
    List.iterate (ofSystem (squaresAndCurve isRing)).next
      ((ofSystem (squaresAndCurve isRing)).start none) 6 :=
  (ofSystem (squaresAndCurve isRing)).loop_eq_iterate none 6 (by decide)
    (by revert isRing; decide +kernel) (by revert isRing; decide +kernel)

/-- The steps of the ring. -/
abbrev ringSteps : List (LoopStep (Fin 24)) :=
  [Sum.inl (Sum.inl 0), Sum.inl (Sum.inr (1, true, true)), Sum.inl (Sum.inl 1),
    Sum.inl (Sum.inl 15), Sum.inl (Sum.inl 12), Sum.inl (Sum.inr (13, true, true)),
    Sum.inl (Sum.inl 13), Sum.inl (Sum.inl 9), Sum.inl (Sum.inl 6),
    Sum.inl (Sum.inr (7, true, true)), Sum.inl (Sum.inl 7), Sum.inl (Sum.inl 3)]

/-- The exponent of the phase of the ring. -/
def ringExp (w : Bool) (x : Fin 6 → ℤˣ) : ZMod 4 :=
  (walkFun along w (-1) ringSteps (stateAt along root (labels x), firstJunction (-1) (x 0) true,
    firstJunction (-1) (x 0) true)).elim 0 Prod.snd

/-- The ring flips all its labels. -/
theorem op_ring (w : Bool) (x : Fin 6 → ℤˣ) :
    ring.op (signTheory w) (signBraiding w) along (-1)
        (EuclideanSpace.single (signConfig w (labels x)) 1) =
      iPow (ringExp w x) • EuclideanSpace.single (signConfig w (labels (-x))) 1 := by
  rw [ring.op_eq_loopOp _ _ _ rfl]
  refine loopOp_single_of_mem (ofSystem (squaresAndCurve true)) along w (-1) none ringSteps ?_ root
    root_unique ?_ ?_ (labels x) (labels (-x)) ?_ ?_ ?_
    (G' := stateAt along root (labels (-x))) (j := firstJunction (-1) (-x 0) false) ?_
  · rw [PlaquetteCurves.loopSteps, loop_squaresAndCurve]
    decide +kernel
  · intro d hd
    simp only [List.mem_cons, Sum.inl.injEq, reduceCtorEq, List.not_mem_nil, false_or,
      or_false] at hd
    simp only [PlaquetteCurves.plaquetteVertices, loop_squaresAndCurve]
    revert d
    decide +kernel
  all_goals simp only [PlaquetteCurves.plaquetteVertices, loop_squaresAndCurve]
  · decide +kernel
  · revert x
    decide +kernel
  · revert x
    decide +kernel
  · revert x
    decide +kernel
  · revert w x
    decide +kernel

/-- The open string passes the vertices `0` and `1`. -/
theorem points_arc : arc.points =
    List.iterate (ofSystem (squaresAndCurve false)).next
      ((ofSystem (squaresAndCurve false)).start none) 2 := by
  rw [SurfaceString.points]
  change _ :: ((ofSystem (squaresAndCurve false)).loop none).tail.takeWhile _ = _
  rw [loop_squaresAndCurve]
  decide +kernel

/-- The steps of the open string. -/
abbrev arcSteps : List (Fin 24 ⊕ (Fin 24 × Bool × Bool)) :=
  [Sum.inl 1, Sum.inr (2, true, true), Sum.inl 2, Sum.inr (0, true, false),
    Sum.inr (4, true, false), Sum.inl 4, Sum.inr (5, true, false)]

/-- The exponent of the phase of the open string. -/
def arcExp (w : Bool) (x : Fin 6 → ℤˣ) : ZMod 4 :=
  (tipWalk along w (-1) arcSteps (stateAt along root (labels x),
    firstJunction (-1) (x 0 * x 5) true)).elim 0 Prod.snd

/-- The open string flips one label of the ring. -/
theorem op_arc (w : Bool) (x : Fin 6 → ℤˣ) :
    arc.op (signTheory w) (signBraiding w) along (-1)
        (EuclideanSpace.single (signConfig w (labels x)) 1) =
      iPow (arcExp w x) •
        EuclideanSpace.single (signConfig w (labels (Function.update x 0 (-x 0)))) 1 := by
  have hv : arc.vertices = {0, 1} := by
    rw [SurfaceString.vertices, points_arc]
    decide +kernel
  refine arc.op_single (by decide +kernel) w (-1) (steps := arcSteps) ?_ ?_ root_unique
    ?_ ?_ ?_ (j := firstJunction (-1) (x 0 * x 5) true) ?_ ?_
  · rw [points_arc]
    decide +kernel
  · intro d hd
    simp only [List.mem_cons, Sum.inl.injEq, reduceCtorEq, List.not_mem_nil, false_or,
      or_false] at hd
    rw [hv]
    revert d
    decide +kernel
  · rw [hv]
    revert x
    decide +kernel
  · rw [hv]
    revert x
    decide +kernel
  · rw [points_arc]
    revert x
    decide +kernel
  · rw [hv]
    revert w x
    decide +kernel
  · revert w x
    decide +kernel

/-- The open string flips one label of the ring. If the ring is laid after the string instead of
before it, the phase of the semions changes its sign. -/
theorem arcExp_add_ringExp (w : Bool) (x : Fin 6 → ℤˣ) :
    arcExp w x + ringExp w (Function.update x 0 (-x 0)) =
      (bif w then 2 else 0) + (ringExp w x + arcExp w (-x)) := by
  revert w x
  decide +kernel

/-- The labels of an admissible configuration are given by those of the ring. -/
theorem eq_labels {l : Fin 12 → ℤˣ} (h : ∀ v, Balanced along l (root v)) :
    l = labels fun i => l (i.castLE (by decide)) := by
  have hs : ∀ a b c : ℤˣ, a * b = c → a = b * c ∧ b = a * c := by decide
  have he : ∀ v : Fin 6, cube.edge (cube.firstLeg along.1 (root (v.castLE (by decide)))) =
      ![6, 1, 7, 2, 8, 4] v ∧ cube.edge (cube.secondLeg along.1 (root (v.castLE (by decide)))) =
      ![0, 9, 1, 10, 3, 11] v ∧ cube.edge (root (v.castLE (by decide))) =
      ![5, 0, 2, 3, 4, 5] v := by decide +kernel
  have hl : ∀ v : Fin 6, l (![6, 1, 7, 2, 8, 4] v) * l (![0, 9, 1, 10, 3, 11] v) =
      l (![5, 0, 2, 3, 4, 5] v) := fun v => by
    rw [← (he v).1, ← (he v).2.1, ← (he v).2.2]
    exact h _
  funext e
  fin_cases e
  exacts [rfl, rfl, rfl, rfl, rfl, rfl, (hs _ _ _ (hl 0)).1, (hs _ _ _ (hl 2)).1,
    (hs _ _ _ (hl 4)).1, (hs _ _ _ (hl 1)).2, (hs _ _ _ (hl 3)).2, (hs _ _ _ (hl 5)).2]

/-- **A ring round one end of a string** crosses the string once. Their operators commute for the
toric code and anticommute for the semions. -/
theorem ring_arc (w : Bool) {Ω : EuclideanSpace ℂ
      ((x : Fin 12 ⊕ Fin 8) → (signTheory w).SiteBasis cube x)}
    (hΩ : ∀ v, (signTheory w).vertexProj cube along v Ω = Ω) :
    ring.op (signTheory w) (signBraiding w) along (-1)
        (arc.op (signTheory w) (signBraiding w) along (-1) Ω) =
      (bif w then -1 else 1 : ℂ) • arc.op (signTheory w) (signBraiding w) along (-1)
        (ring.op (signTheory w) (signBraiding w) along (-1) Ω) := by
  set R := ring.op (signTheory w) (signBraiding w) along (-1) with hR
  set S := arc.op (signTheory w) (signBraiding w) along (-1) with hS
  have key : ∀ c, (∀ v, (signTheory w).IsAdmissibleAt cube along.1 c v) →
      (R * S) (EuclideanSpace.single c 1) =
        ((bif w then -1 else 1 : ℂ) • (S * R)) (EuclideanSpace.single c 1) := by
    intro c hc
    obtain ⟨l, rfl⟩ := exists_eq_signConfig w c
    obtain ⟨x, rfl⟩ : ∃ x, l = labels x := ⟨_, eq_labels fun v =>
      (isAdmissibleAt_signConfig w l (root_unique v)).1 (hc v)⟩
    have hx : Function.update (-x) 0 (-(-x) 0) = -Function.update x 0 (-x 0) :=
      Function.update_neg x 0 (-x 0)
    have h2 : iPow (bif w then 2 else 0) = bif w then -1 else 1 := by
      cases w
      exacts [iPow_values.1, iPow_values.2.2]
    rw [mul_apply_eq_comp, smul_apply, mul_apply_eq_comp, hR, hS, op_arc, op_ring, map_smul,
      map_smul, op_arc, op_ring, hx, smul_smul (iPow _), ← iPow_add, arcExp_add_ringExp,
      smul_smul (iPow _), ← iPow_add, ← h2, smul_smul, ← iPow_add]
  have h := apply_eq_of_isAdmissibleAt key hΩ
  rwa [mul_apply_eq_comp, smul_apply, mul_apply_eq_comp] at h

/-- The curves of the squares. -/
theorem loop_squares (p : Fin 6) : (ofSystem squares).loop p =
    List.iterate (ofSystem squares).next ((ofSystem squares).start p) 4 :=
  (ofSystem squares).loop_eq_iterate p 4 (by decide) (by revert p; decide +kernel)
    (by revert p; decide +kernel)

/-- No square passes both ends of the open string. -/
theorem disjoint_arc : Disjoint arc.sourceCells arc.targetCells := by
  have h : ∀ p, ¬ (6 ∈ (ofSystem squares).plaquetteVertices p ∧
      7 ∈ (ofSystem squares).plaquetteVertices p) := by
    simp only [PlaquetteCurves.plaquetteVertices, loop_squares]
    decide +kernel
  exact Set.disjoint_left.2 fun p h1 h2 => h p ⟨h1, h2⟩

/-- **The charge at the end of a semion string.** In a ground state the value of the ring is `1`;
after an open string out of the ring it is `-1`. -/
theorem ring_semion {Ω : EuclideanSpace ℂ
      ((x : Fin 12 ⊕ Fin 8) → (signTheory true).SiteBasis cube x)}
    (hΩ : Ω ∈ (ofSystem squares).groundSpace (signTheory true) (signBraiding true) along)
    (h0 : Ω ≠ 0) :
    arc.op (signTheory true) (signBraiding true) along (-1) Ω ≠ 0 ∧
      ring.op (signTheory true) (signBraiding true) along (-1) Ω = Ω ∧
        ring.op (signTheory true) (signBraiding true) along (-1)
            (arc.op (signTheory true) (signBraiding true) along (-1) Ω) =
          -arc.op (signTheory true) (signBraiding true) along (-1) Ω := by
  have hB : (signBraiding true).IsNondegenerate := by
    intro x hx
    obtain rfl : x = -1 := (Int.units_eq_one_or x).resolve_left hx
    refine ⟨-1, 1, fun h => ?_⟩
    have e := congrFun (congrFun h ⟨by decide⟩) ⟨by decide⟩
    erw [Matrix.mul_apply, SignModel.sum_V_sign, dif_pos (by decide), Matrix.one_apply_eq] at e
    change signPhase true (-1) (-1) * signPhase true (-1) (-1) = 1 at e
    rw [signPhase_eq, ← iPow_add, show (phaseExp true (-1) (-1)) + phaseExp true (-1)
        (-1) = 2 by decide, iPow_values.2.2] at e
    norm_num at e
  have h1 : ring.op (signTheory true) (signBraiding true) along (-1) Ω = Ω := by
    rw [ring.op_apply_of_mem_groundSpace _ _ _ hB zero_le_one isBoundedCellulation_squares
      rfl ?_ hΩ, qdim_signTheory, Complex.ofReal_one, one_smul]
    exact (SolidTorus.natCard_pieces_ofSystem _).trans (natCard_pieces_ring.trans (congrArg (· + 1)
      ((SolidTorus.natCard_pieces_ofSystem _).trans natCard_pieces).symm))
  refine ⟨fun h => ?_, h1, ?_⟩
  · have hne := (arc.vertexProj_op_ne isBoundedCellulation_squares.1 disjoint_arc
      (show (-1 : ℤˣ) ≠ (signTheory true).one by decide) hΩ h0).1
    rw [h, map_zero] at hne
    exact hne rfl
  rw [ring_arc true, h1]
  · exact neg_one_smul ℂ _
  · simp only [PlaquetteCurves.groundSpace, Submodule.mem_inf, Submodule.mem_iInf,
      LinearMap.mem_ker, LinearMap.sub_apply, Module.End.one_apply, sub_eq_zero,
      ContinuousLinearMap.coe_coe] at hΩ
    exact hΩ.1

end CubeBall

end FurtherNotions.WalkerWang
