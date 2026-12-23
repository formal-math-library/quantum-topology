/-
The pairings of the points of a normal surface and those of its discs have the same orbits.
-/
import Canon.Lemmas.NormalSurface.Gluing.CellPieces
import Canon.Lemmas.NormalSurfaces.Counting.Bridge
import Canon.Lemmas.NormalSurfaces.Counting.InputSystem
import Canon.Published5.NormalPairing

/-!
# Two pairing systems of a normal surface

The pairings of `Published5.PointNumbering` join the points of a normal surface on the edges of
the triangulation, numbered along the edges. Those of `NormalSurfaces.OrbitCount.systemPairings`
join its discs, numbered by tetrahedra and types. Two points are in one orbit exactly when the
discs on which they lie are.
-/

open NormalSurface NormalSurfaces NormalSurfaces.OrbitCount Published5 StateCircles
open TetrahedralGluing

namespace Links5

/-- Runs of consecutive numbers. -/
theorem eq_add_or_add_eq {w : ℕ} {f : ℕ → ℕ} (hf : (∀ m, m + 1 < w → f (m + 1) = f m + 1) ∨
    ∀ m, m + 1 < w → f m = f (m + 1) + 1) :
    (∀ m < w, f m = f 0 + m) ∨ ∀ m < w, f m + m = f 0 := by
  refine hf.imp (fun h m => ?_) fun h m => ?_ <;> induction m with
  | zero => simp
  | succ m ih =>
    intro hm
    have := h m hm
    have := ih (by omega)
    omega

/-- Two runs of consecutive numbers of one length are joined by a pairing. -/
theorem exists_intervalPairing {w : ℕ} (hw : 0 < w) {f h : ℕ → ℕ}
    (hf : (∀ m, m + 1 < w → f (m + 1) = f m + 1) ∨ ∀ m, m + 1 < w → f m = f (m + 1) + 1)
    (hh : (∀ m, m + 1 < w → h (m + 1) = h m + 1) ∨ ∀ m, m + 1 < w → h m = h (m + 1) + 1) :
    ∃ g : IntervalPairing, ∀ p q, g.Sends p q ↔ ∃ m < w, f m = p ∧ h m = q := by
  have hw' : w - 1 < w := by omega
  rcases eq_add_or_add_eq hf with hf | hf <;> rcases eq_add_or_add_eq hh with hh | hh
  · refine ⟨⟨f 0, f 0 + (w - 1), h 0, h 0 + (w - 1), by omega, by omega⟩, fun p q => ?_⟩
    simp only [IntervalPairing.Sends, Nat.le_add_right, if_true]
    constructor
    · rintro ⟨h₁, h₂, h₃⟩
      exact ⟨p - f 0, by omega, by rw [hf _ (by omega)]; omega, by rw [hh _ (by omega)]; omega⟩
    · rintro ⟨m, hm, rfl, rfl⟩
      rw [hf m hm, hh m hm]
      omega
  · have := hh _ hw'
    refine ⟨⟨f 0, f 0 + (w - 1), h 0, h (w - 1), by omega, by omega⟩, fun p q => ?_⟩
    simp only [IntervalPairing.Sends]
    constructor
    · rintro ⟨h₁, h₂, h₃⟩
      have := hf (p - f 0) (by omega)
      have := hh (p - f 0) (by omega)
      refine ⟨p - f 0, by omega, by omega, ?_⟩
      split_ifs at h₃ <;> omega
    · rintro ⟨m, hm, rfl, rfl⟩
      have := hf m hm
      have := hh m hm
      split_ifs <;> omega
  all_goals
    have := hf _ hw'
    have := hh _ hw'
    refine ⟨⟨f (w - 1), f 0, h (w - 1), h 0, by omega, by omega⟩, fun p q => ?_⟩
    simp only [IntervalPairing.Sends]
    constructor
    · rintro ⟨h₁, h₂, h₃⟩
      have := hf (f 0 - p) (by omega)
      have := hh (f 0 - p) (by omega)
      refine ⟨f 0 - p, by omega, by omega, ?_⟩
      split_ifs at h₃ <;> omega
    · rintro ⟨m, hm, rfl, rfl⟩
      have := hf m hm
      have := hh m hm
      split_ifs <;> omega

variable {n : ℕ} {G : PartialGluing n} {x : Fin n × Fin 7 → ℕ}

/-- The numbers of points on the edges agree. -/
theorem edgeCount_extendCoordinates (o : OrientedEdge (Fin n)) :
    edgeCount (extendCoordinates x) o = edgePoints x o.1.1 o.1.2.1 o.1.2.2 := by
  obtain ⟨⟨t, i, j⟩, hij⟩ := o
  have key : ∀ c i j : Fin 4, i ≠ j → c ≠ i → c ≠ j → ∀ k : Fin 7,
      ((if k = i.castLE (by norm_num) then 1 else 0) +
        if 4 ≤ k.val ∧ (c ∈ discSide k ↔ i ∈ discSide k) then 1 else 0) +
      ((if k = j.castLE (by norm_num) then 1 else 0) +
        if 4 ≤ k.val ∧ (c ∈ discSide k ↔ j ∈ discSide k) then 1 else 0) =
        if ¬ (i ∈ discSide k ↔ j ∈ discSide k) then 1 else 0 := by
    unfold discSide
    decide
  have hc := thirdCorner_ne i j
  have harcs : ∀ c i : Fin 4, arcsAt x t c i = ∑ k : Fin 7,
      ((if k = i.castLE (by norm_num) then 1 else 0) +
        if 4 ≤ k.val ∧ (c ∈ discSide k ↔ i ∈ discSide k) then 1 else 0) * x (t, k) := fun c i => by
    simp only [arcsAt, Finset.sum_filter, add_mul, ite_mul, one_mul, zero_mul,
      Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  show arcSum (extendCoordinates x) (t, thirdCorner i j) i +
    arcSum (extendCoordinates x) (t, thirdCorner i j) j = edgePoints x t i j
  rw [arcSum_extendCoordinates x t hc.1.symm, arcSum_extendCoordinates x t hc.2.symm, harcs, harcs,
    ← Finset.sum_add_distrib, edgePoints, Finset.sum_filter]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← add_mul, key _ i j hij hc.1 hc.2 k, ite_mul, one_mul, zero_mul]

/-- An edge from a corner to itself has no points. -/
theorem edgePoints_self (t : Fin n) (i : Fin 4) : edgePoints x t i i = 0 := by
  simp [edgePoints]

variable (ν : PointNumbering G x)

/-- The descriptions of a point have one number. -/
theorem num_eq_of_samePoint {p q : Fin n × Fin 4 × Fin 4 × ℕ}
    (hp : p.2.2.2 < edgePoints x p.1 p.2.1 p.2.2.1) (h : SamePoint G x p q) :
    ν.num p.1 p.2.1 p.2.2.1 p.2.2.2 = ν.num q.1 q.2.1 q.2.2.1 q.2.2.2 :=
  (ν.num_eq_num_iff _ _ _ _ _ _ _ _ fun h => absurd ((ν.num_eq_zero_iff ..).1 h)
    (not_le.2 hp)).2 h

/-- The number of the point at the end of a flag. -/
def endNumber (φ : CellFlag (extendCoordinates x)) : ℕ :=
  ν.num φ.tetrahedron φ.corner φ.far φ.index

/-- The place of the end of a flag is one of the places on its edge. -/
theorem index_lt_edgePoints (φ : CellFlag (extendCoordinates x)) :
    φ.index < edgePoints x φ.tetrahedron φ.corner φ.far :=
  φ.index_lt_edgeCount.trans_eq (edgeCount_extendCoordinates φ.edge)

/-- The number of the point of a flag given by a place on an edge. -/
theorem endNumber_flagAt (o : OrientedEdge (Fin n)) (c : Fin 4) (hca : c ≠ o.1.2.1)
    (hcb : c ≠ o.1.2.2) (i : ℕ) (hi : i < edgeCount (extendCoordinates x) o) :
    endNumber ν (flagAt _ o c hca hcb i hi) = ν.num o.1.1 o.1.2.1 o.1.2.2 i := by
  by_cases h : i < arcSum (extendCoordinates x) (o.1.1, c) o.1.2.1
  · rw [flagAt_of_lt o c hca hcb i hi h]
    rfl
  · obtain ⟨h', e⟩ := flagAt_of_not_lt o c hca hcb i hi h
    rw [e]
    have he := edgeCount_extendCoordinates (x := x) o
    refine (num_eq_of_samePoint ν (p := (o.1.1, o.1.2.1, o.1.2.2, i))
      (q := (o.1.1, o.1.2.2, o.1.2.1, oppositeIndex (edgeCount (extendCoordinates x) o) i))
      (he ▸ hi) (.rel _ _ (.inl ⟨_, ?_, rfl⟩))).symm
    rw [← he]
    unfold oppositeIndex
    omega

/-- The end stays when the face there changes. -/
theorem endNumber_sidePerm (φ : CellFlag (extendCoordinates x)) :
    endNumber ν (sidePerm _ φ) = endNumber ν φ := by
  have h := fourthCorner_ne _ _ _ φ.face_ne_corner φ.face_ne_far φ.corner_ne_far
  rw [sidePerm_apply, CellFlag.sideFlip]
  exact endNumber_flagAt ν φ.edge _ h.2.1 h.2.2 φ.index φ.index_lt_edgeCount

/-- The two ends of an arc are joined by a pairing. -/
theorem sameOrbit_endPerm (φ : CellFlag (extendCoordinates x)) :
    SameOrbit ν.pairings (endNumber ν φ) (endNumber ν (endPerm _ φ)) := by
  obtain ⟨h₁, h₂, h₃⟩ := fourthCorner_ne _ _ _ φ.face_ne_corner φ.face_ne_far φ.corner_ne_far
  have harc := arcSum_extendCoordinates x φ.tetrahedron (a := φ.face) φ.face_ne_corner.symm
  have hφ : φ.index < arcsAt x φ.tetrahedron φ.face φ.corner := harc ▸ φ.index_lt
  have hrun : ∀ e, e ≠ φ.face → e ≠ φ.corner →
      (∀ m, m + 1 < arcsAt x φ.tetrahedron φ.face φ.corner →
          ν.num φ.tetrahedron φ.corner e (m + 1) = ν.num φ.tetrahedron φ.corner e m + 1) ∨
        ∀ m, m + 1 < arcsAt x φ.tetrahedron φ.face φ.corner →
          ν.num φ.tetrahedron φ.corner e m = ν.num φ.tetrahedron φ.corner e (m + 1) + 1 :=
    fun e he he' => by
      have hle : arcsAt x φ.tetrahedron φ.face φ.corner ≤
          edgePoints x φ.tetrahedron φ.corner e := by
        rw [← harc, ← edgeCount_extendCoordinates ⟨(φ.tetrahedron, φ.corner, e), he'.symm⟩,
          edgeCount_eq _ _ (c := φ.face) φ.face_ne_corner he.symm]
        exact Nat.le_add_right _ _
      exact (ν.num_succ φ.tetrahedron φ.corner e).imp (fun h m hm => h m (hm.trans_le hle))
        fun h m hm => h m (hm.trans_le hle)
  obtain ⟨g, hg⟩ := exists_intervalPairing (Nat.zero_lt_of_lt hφ)
    (hrun φ.far φ.face_ne_far.symm φ.corner_ne_far.symm) (hrun _ h₁ h₂)
  refine .rel _ _ ⟨g, ⟨φ.tetrahedron, φ.face, φ.corner, φ.far, _, ?_, Nat.zero_lt_of_lt hφ, hg⟩,
    (hg _ _).2 ⟨φ.index, hφ, rfl, rfl⟩⟩
  simp [φ.face_ne_corner, φ.face_ne_far, φ.corner_ne_far, h₁.symm, h₂.symm, h₃.symm]

/-- There is at most one octagon of each type, namely none. -/
theorem octagon_le_one (t : Fin n) (k : Fin 10) (hk : 7 ≤ k.val) :
    extendCoordinates x (t, k) ≤ 1 := by
  simp [extendCoordinates, Nat.not_lt.2 hk]

/-- The ends of the arcs of one disc are in one orbit. -/
theorem sameOrbit_of_pieceOf_eq (hc : IsCompatible (extendCoordinates x))
    {φ ψ : CellFlag (extendCoordinates x)} (h : φ.pieceOf hc = ψ.pieceOf hc) :
    SameOrbit ν.pairings (endNumber ν φ) (endNumber ν ψ) :=
  circleSetoid_le (r := ⟨fun φ ψ => SameOrbit ν.pairings (endNumber ν φ) (endNumber ν ψ),
      fun _ => .refl _, fun h => .symm _ _ h, fun h h' => .trans _ _ _ h h'⟩)
    (sameOrbit_endPerm ν)
    (fun φ => show SameOrbit _ _ _ by rw [endNumber_sidePerm]; exact .refl _)
    (CellFlag.circle_of_pieceOf_eq hc octagon_le_one h)

/-- The ends of the arcs of the discs of one component are in one orbit. -/
theorem sameOrbit_of_sameComponent (hc : IsCompatible (extendCoordinates x))
    {φ ψ : CellFlag (extendCoordinates x)}
    (h : SameComponent G (extendCoordinates x) (φ.pieceOf hc) (ψ.pieceOf hc)) :
    SameOrbit ν.pairings (endNumber ν φ) (endNumber ν ψ) := by
  suffices key : ∀ P Q, SameComponent G (extendCoordinates x) P Q →
      ∀ φ ψ : CellFlag (extendCoordinates x), φ.pieceOf hc = P → ψ.pieceOf hc = Q →
        SameOrbit ν.pairings (endNumber ν φ) (endNumber ν ψ) from key _ _ h _ _ rfl rfl
  intro P Q hPQ
  induction hPQ with
  | rel P Q hPQ =>
    rintro φ ψ rfl rfl
    obtain ⟨a, b, i, f, σ, hf, hba, hp, hq, hq'⟩ := hPQ
    obtain ⟨he₁, he₂⟩ := thirdCorner_ne a b
    have hσ := G.pairing_opposite _ _ _ hf
    let u : CellFlag (extendCoordinates x) :=
      ⟨(φ.pieceOf hc).1, a, b, thirdCorner a b, i, hba.symm, he₁.symm, he₂.symm, hp.lt_arcSum⟩
    let v : CellFlag (extendCoordinates x) :=
      ⟨(ψ.pieceOf hc).1, f.2, σ b, σ (thirdCorner a b), i, hσ ▸ σ.injective.ne hba.symm,
        hσ ▸ σ.injective.ne he₁.symm, σ.injective.ne he₂.symm, hq'.lt_arcSum⟩
    have huv : endNumber ν u = endNumber ν v :=
      num_eq_of_samePoint ν (p := (u.tetrahedron, u.corner, u.far, u.index))
        (q := (v.tetrahedron, v.corner, v.far, v.index)) (index_lt_edgePoints u)
        (.rel _ _ (.inr ⟨a, f, σ, hf, hba, he₁, by rw [← hq]⟩))
    refine .trans _ _ _ (sameOrbit_of_pieceOf_eq ν hc (ψ := u) (u.eq_pieceOf hc rfl hp)) ?_
    rw [huv]
    exact sameOrbit_of_pieceOf_eq ν hc (v.eq_pieceOf hc rfl hq').symm
  | refl P => exact fun φ ψ hφ hψ => sameOrbit_of_pieceOf_eq ν hc (hφ.trans hψ.symm)
  | symm P Q _ ih => exact fun φ ψ hφ hψ => .symm _ _ (ih ψ φ hψ hφ)
  | trans P Q R hPQ hQR ih₁ ih₂ =>
    intro φ ψ hφ hψ
    have hQ : Q ∈ allPieces (extendCoordinates x) := by
      rcases mem_allPieces_of_sameComponent hPQ with rfl | h
      · exact mem_allPieces.2 (hφ ▸ (φ.pieceOf_spec hc).2.1)
      · exact h.2
    obtain ⟨s, hs⟩ := exists_isFlagSeat Q.2.1
    obtain ⟨χ, hχ, -⟩ := CellFlag.exists_flag hc (mem_allPieces.1 hQ) hs
    exact .trans _ _ _ (ih₁ φ χ hφ hχ) (ih₂ χ ψ hχ hψ)

/-- The disc through a point does not depend on the face in which the point is seen. -/
theorem pieceOf_flagAt (hc : IsCompatible (extendCoordinates x)) (o : OrientedEdge (Fin n))
    {c c' : Fin 4} (hca : c ≠ o.1.2.1) (hcb : c ≠ o.1.2.2) (hca' : c' ≠ o.1.2.1)
    (hcb' : c' ≠ o.1.2.2) (i : ℕ) (hi : i < edgeCount (extendCoordinates x) o) :
    (flagAt _ o c hca hcb i hi).pieceOf hc = (flagAt _ o c' hca' hcb' i hi).pieceOf hc := by
  by_cases h : c' = c
  · subst h
    rfl
  · obtain rfl := eq_fourthCorner _ _ _ c' hca hcb o.2 h hca' hcb'
    rw [← sideFlip_flagAt o c hca hcb i hi]
    exact (CellFlag.sidePerm_pieceOf hc octagon_le_one _).1.symm

/-- The edges of glued faces have equally many points. -/
theorem edgeCount_glue (hm : SatisfiesMatching G x) {t : Fin n} {a i j : Fin 4}
    {u : Fin n × Fin 4} {σ : Equiv.Perm (Fin 4)} (hf : G.pairing (t, a) = some (u, σ))
    (hij : i ≠ j) (hi : a ≠ i) (hj : a ≠ j) :
    edgeCount (extendCoordinates x) ⟨(u.1, σ i, σ j), σ.injective.ne hij⟩ =
      edgeCount (extendCoordinates x) ⟨(t, i, j), hij⟩ := by
  have hσ := G.pairing_opposite _ _ _ hf
  rw [edgeCount_eq _ _ (c := u.2) (hσ ▸ σ.injective.ne hi) (hσ ▸ σ.injective.ne hj),
    edgeCount_eq _ _ (c := a) hi hj, hm.arcSum_eq t a u σ hf, hm.arcSum_eq t a u σ hf]

/-- The discs through a point of two glued faces share an arc. -/
theorem adjacent_flagAt (hm : SatisfiesMatching G x) (hc : IsCompatible (extendCoordinates x))
    {t : Fin n} {a i j : Fin 4} {u : Fin n × Fin 4} {σ : Equiv.Perm (Fin 4)}
    (hf : G.pairing (t, a) = some (u, σ)) (hij : i ≠ j) (hi : a ≠ i) (hj : a ≠ j)
    (hi' : u.2 ≠ σ i) (hj' : u.2 ≠ σ j) {m : ℕ}
    (h : m < edgeCount (extendCoordinates x) ⟨(t, i, j), hij⟩)
    (h' : m < edgeCount (extendCoordinates x) ⟨(u.1, σ i, σ j), σ.injective.ne hij⟩) :
    Adjacent G (extendCoordinates x)
      ((flagAt _ ⟨(t, i, j), hij⟩ a hi hj m h).pieceOf hc)
      ((flagAt _ ⟨(u.1, σ i, σ j), σ.injective.ne hij⟩ u.2 hi' hj' m h').pieceOf hc) := by
  have key : ∀ φ ψ : CellFlag (extendCoordinates x), φ.tetrahedron = t → φ.face = a →
      ψ.tetrahedron = u.1 → ψ.face = u.2 → ψ.corner = σ φ.corner → ψ.index = φ.index →
      Adjacent G (extendCoordinates x) (φ.pieceOf hc) (ψ.pieceOf hc) := by
    rintro φ ψ rfl rfl hψ₁ hψ₂ hψ₃ hψ₄
    obtain ⟨h₁, h₂⟩ := φ.pieceOf_spec hc
    obtain ⟨h₃, h₄⟩ := ψ.pieceOf_spec hc
    rw [hψ₂, hψ₃, hψ₄] at h₄
    exact ⟨φ.face, φ.corner, φ.index, u, σ, by rw [h₁]; exact hf, φ.face_ne_corner.symm, h₂,
      h₃.trans hψ₁, h₄⟩
  have harc := hm.arcSum_eq t a u σ hf i
  by_cases hlt : m < arcSum (extendCoordinates x) (t, a) i
  · rw [flagAt_of_lt _ a hi hj m h hlt, flagAt_of_lt _ u.2 hi' hj' m h' (harc ▸ hlt)]
    exact key _ _ rfl rfl rfl rfl rfl rfl
  · obtain ⟨h₁, e₁⟩ := flagAt_of_not_lt _ a hi hj m h hlt
    obtain ⟨h₂, e₂⟩ := flagAt_of_not_lt _ u.2 hi' hj' m h' (harc ▸ hlt)
    rw [e₁, e₂]
    exact key _ _ rfl rfl rfl rfl rfl
      (congrArg (oppositeIndex · m) (edgeCount_glue hm hf hij hi hj))

/-- The component of the disc through a point does not depend on how the point is described. -/
theorem sameComponent_of_samePoint (hm : SatisfiesMatching G x)
    (hc : IsCompatible (extendCoordinates x)) {p q : Fin n × Fin 4 × Fin 4 × ℕ}
    (hpq : SamePoint G x p q) (hp : p.2.1 ≠ p.2.2.1) (hq : q.2.1 ≠ q.2.2.1) {c d : Fin 4}
    (hc₁ : c ≠ p.2.1) (hc₂ : c ≠ p.2.2.1) (hd₁ : d ≠ q.2.1) (hd₂ : d ≠ q.2.2.1)
    (hip : p.2.2.2 < edgeCount (extendCoordinates x) ⟨(p.1, p.2.1, p.2.2.1), hp⟩)
    (hiq : q.2.2.2 < edgeCount (extendCoordinates x) ⟨(q.1, q.2.1, q.2.2.1), hq⟩) :
    SameComponent G (extendCoordinates x)
      ((flagAt _ ⟨(p.1, p.2.1, p.2.2.1), hp⟩ c hc₁ hc₂ _ hip).pieceOf hc)
      ((flagAt _ ⟨(q.1, q.2.1, q.2.2.1), hq⟩ d hd₁ hd₂ _ hiq).pieceOf hc) := by
  let F : Fin n × Fin 4 × Fin 4 × ℕ → Set (Piece n) := fun p => {P | ∃ (hp : p.2.1 ≠ p.2.2.1)
    (c : Fin 4) (hc₁ : c ≠ p.2.1) (hc₂ : c ≠ p.2.2.1)
    (hi : p.2.2.2 < edgeCount (extendCoordinates x) ⟨(p.1, p.2.1, p.2.2.1), hp⟩),
    SameComponent G (extendCoordinates x)
      ((flagAt _ ⟨(p.1, p.2.1, p.2.2.1), hp⟩ c hc₁ hc₂ _ hi).pieceOf hc) P}
  have hglue : ∀ (t : Fin n) (i j : Fin 4) (m : ℕ) a u σ, G.pairing (t, a) = some (u, σ) →
      i ≠ a → j ≠ a → F (t, i, j, m) ⊆ F (u.1, σ i, σ j, m) := by
    rintro t i j m a u σ hf hi hj P ⟨hij, c, hc₁, hc₂, hm', hP⟩
    have hσ := G.pairing_opposite _ _ _ hf
    have hi' : u.2 ≠ σ i := hσ ▸ σ.injective.ne hi.symm
    have hj' : u.2 ≠ σ j := hσ ▸ σ.injective.ne hj.symm
    have h' := hm'.trans_eq (edgeCount_glue hm hf hij hi.symm hj.symm).symm
    refine ⟨σ.injective.ne hij, u.2, hi', hj', h', .trans _ _ _ (.symm _ _ ?_) hP⟩
    dsimp only
    rw [pieceOf_flagAt hc ⟨(t, i, j), hij⟩ hc₁ hc₂ hi.symm hj.symm m hm']
    exact .rel _ _ (adjacent_flagAt hm hc hf hij hi.symm hj.symm hi' hj' hm' h')
  have hswap : ∀ (t : Fin n) (i j : Fin 4) (m m' : ℕ), m + m' + 1 = edgePoints x t i j →
      F (t, i, j, m) ⊆ F (t, j, i, m') := by
    rintro t i j m m' he P ⟨hij, c, hc₁, hc₂, hm', hP⟩
    obtain rfl : oppositeIndex (edgeCount (extendCoordinates x) ⟨(t, i, j), hij⟩) m = m' := by
      rw [edgeCount_extendCoordinates, oppositeIndex]
      dsimp only
      omega
    dsimp only at hP
    rw [← flagAt_reverse] at hP
    exact ⟨hij.symm, c, hc₂, hc₁, _, hP⟩
  have hF : ∀ p q, SamePoint G x p q → F p = F q := by
    intro p q h
    induction h with
    | rel p q h =>
      obtain ⟨t, i, j, m⟩ := p
      rcases h with ⟨m', hm', rfl⟩ | ⟨a, u, σ, hf, hi, hj, rfl⟩
      · refine (hswap t i j m m' hm').antisymm (hswap t j i m' m ?_)
        rw [Nat.add_comm m', hm', edgePoints, edgePoints]
        simp only [Iff.comm]
      · refine (hglue t i j m a u σ hf hi hj).antisymm ?_
        have h := hglue u.1 (σ i) (σ j) m u.2 (t, a) σ⁻¹ (G.pairing_symm _ _ _ hf)
        have hσ := G.pairing_opposite _ _ _ hf
        simpa [← hσ, hi, hj] using h
    | refl p => rfl
    | symm p q _ ih => exact ih.symm
    | trans p q r _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  obtain ⟨_, c', hc₁', hc₂', _, h⟩ := (hF q p (.symm _ _ hpq)).le ⟨hq, d, hd₁, hd₂, hiq, .refl _⟩
  rwa [pieceOf_flagAt hc _ hc₁ hc₂ hc₁' hc₂' _ hip]

/-- Arcs that end in points with one number belong to discs of one component. -/
theorem sameComponent_of_endNumber_eq (hm : SatisfiesMatching G x)
    (hc : IsCompatible (extendCoordinates x)) {φ ψ : CellFlag (extendCoordinates x)}
    (h : endNumber ν φ = endNumber ν ψ) :
    SameComponent G (extendCoordinates x) (φ.pieceOf hc) (ψ.pieceOf hc) := by
  have h' := sameComponent_of_samePoint hm hc
    ((ν.num_eq_num_iff _ _ _ _ _ _ _ _ fun h => absurd ((ν.num_eq_zero_iff ..).1 h)
      (not_le.2 (index_lt_edgePoints φ))).1 h) φ.corner_ne_far ψ.corner_ne_far φ.face_ne_corner
    φ.face_ne_far ψ.face_ne_corner ψ.face_ne_far φ.index_lt_edgeCount ψ.index_lt_edgeCount
  exact φ.flagAt_edge ▸ ψ.flagAt_edge ▸ h'

/-- Two ends of arcs are in one orbit of the pairings of the points exactly when the discs of the
arcs are in one component. -/
theorem sameOrbit_endNumber_iff (hm : SatisfiesMatching G x)
    (hc : IsCompatible (extendCoordinates x)) (φ ψ : CellFlag (extendCoordinates x)) :
    SameOrbit ν.pairings (endNumber ν φ) (endNumber ν ψ) ↔
      SameComponent G (extendCoordinates x) (φ.pieceOf hc) (ψ.pieceOf hc) := by
  refine ⟨fun h => ?_, sameOrbit_of_sameComponent ν hc⟩
  have key : ∀ p q, SameOrbit ν.pairings p q → p = q ∨
      ∃ φ ψ : CellFlag (extendCoordinates x), endNumber ν φ = p ∧ endNumber ν ψ = q ∧
        SameComponent G (extendCoordinates x) (φ.pieceOf hc) (ψ.pieceOf hc) := by
    intro p q h
    induction h with
    | rel p q h =>
      obtain ⟨g, ⟨t, a, b, c, d, hnd, -, hg⟩, hpq⟩ := h
      obtain ⟨m, hlt, rfl, rfl⟩ := (hg p q).1 hpq
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
        not_false_eq_true, and_true, List.nodup_nil] at hnd
      obtain ⟨⟨hab, hac, had⟩, ⟨hbc, hbd⟩, hcd⟩ := hnd
      obtain rfl := eq_fourthCorner a b c d hab hac hbc (Ne.symm had) (Ne.symm hbd) (Ne.symm hcd)
      let φ : CellFlag (extendCoordinates x) := ⟨t, a, b, c, m, hab, hac, hbc,
        (arcSum_extendCoordinates x t (Ne.symm hab)).symm ▸ hlt⟩
      exact .inr ⟨φ, endPerm _ φ, rfl, rfl, by rw [(φ.endPerm_pieceOf hc).1]; exact .refl _⟩
    | refl p => exact .inl rfl
    | symm p q _ ih =>
      exact ih.imp Eq.symm fun ⟨φ, ψ, hφ, hψ, h⟩ => ⟨ψ, φ, hψ, hφ, .symm _ _ h⟩
    | trans p q r _ _ ih₁ ih₂ =>
      rcases ih₁ with rfl | ⟨φ, ψ, hφ, hψ, h⟩
      · exact ih₂
      · rcases ih₂ with rfl | ⟨φ', ψ', hφ', hψ', h'⟩
        · exact .inr ⟨φ, ψ, hφ, hψ, h⟩
        · exact .inr ⟨φ, ψ', hφ, hψ', .trans _ _ _ h (.trans _ _ _
            (sameComponent_of_endNumber_eq ν hm hc (hψ.trans hφ'.symm)) h')⟩
  rcases key _ _ h with h | ⟨φ', ψ', hφ, hψ, h⟩
  · exact sameComponent_of_endNumber_eq ν hm hc h
  · exact .trans _ _ _ (sameComponent_of_endNumber_eq ν hm hc hφ.symm)
      (.trans _ _ _ h (sameComponent_of_endNumber_eq ν hm hc hψ))

/-- The disc `P` passes through the point at the place `m` on the edge of the tetrahedron `t` from
the corner `i` to the corner `j`: in a face with this edge an arc of `P` ends there. -/
def PassesThrough (x : Fin n × Fin 7 → ℕ) (P : Piece n) (t : Fin n) (i j : Fin 4) (m : ℕ) : Prop :=
  P.1 = t ∧ i ≠ j ∧ ∃ a, a ≠ i ∧ a ≠ j ∧ (IsPieceArc (extendCoordinates x) P a i m ∨
    ∃ m', m + m' + 1 = edgePoints x t i j ∧ IsPieceArc (extendCoordinates x) P a j m')

/-- A disc through a point has an arc that ends there. -/
theorem PassesThrough.exists_flag (hc : IsCompatible (extendCoordinates x)) {P : Piece n}
    {t : Fin n} {i j : Fin 4} {m : ℕ} (h : PassesThrough x P t i j m) :
    ∃ φ : CellFlag (extendCoordinates x), φ.pieceOf hc = P ∧ endNumber ν φ = ν.num t i j m := by
  obtain ⟨rfl, hij, a, hi, hj, h | ⟨m', he, h⟩⟩ := h
  · exact ⟨⟨P.1, a, i, j, m, hi, hj, hij, h.lt_arcSum⟩, (CellFlag.eq_pieceOf hc _ rfl h).symm, rfl⟩
  · exact ⟨⟨P.1, a, j, i, m', hj, hi, hij.symm, h.lt_arcSum⟩,
      (CellFlag.eq_pieceOf hc _ rfl h).symm, (num_eq_of_samePoint ν (p := (P.1, i, j, m))
        (q := (P.1, j, i, m')) (by dsimp only; omega) (.rel _ _ (.inl ⟨m', he, rfl⟩))).symm⟩

/-- **Two points lie in one orbit of `Published5.PointNumbering.pairings` exactly when the discs
through them lie in one component.** -/
theorem sameOrbit_num_iff_sameComponent (hm : SatisfiesMatching G x) (hs : HasOneSquareType x)
    {P Q : Piece n} {t u : Fin n} {i j k l : Fin 4} {m m' : ℕ} (hP : PassesThrough x P t i j m)
    (hQ : PassesThrough x Q u k l m') :
    SameOrbit ν.pairings (ν.num t i j m) (ν.num u k l m') ↔
      SameComponent G (extendCoordinates x) P Q := by
  obtain ⟨φ, rfl, hφ⟩ := hP.exists_flag ν hs.isCompatible
  obtain ⟨ψ, rfl, hψ⟩ := hQ.exists_flag ν hs.isCompatible
  rw [← hφ, ← hψ, sameOrbit_endNumber_iff ν hm hs.isCompatible]

/-- A disc through a point is one of the discs of the coordinates. -/
theorem PassesThrough.mem_allPieces {P : Piece n} {t : Fin n} {i j : Fin 4} {m : ℕ}
    (h : PassesThrough x P t i j m) : P ∈ allPieces (extendCoordinates x) := by
  obtain ⟨-, -, a, -, -, h | ⟨m', -, h⟩⟩ := h <;> exact OrbitCount.mem_allPieces.2 h.1

/-- The orbits of `NormalSurfaces.OrbitCount.systemPairings` are the components of the discs. -/
theorem joined_position_iff {y : Fin n × Fin 10 → ℕ} {P Q : Piece n} (hP : P ∈ allPieces y)
    (hQ : Q ∈ allPieces y) :
    Joined (systemEdge G y) (position y P) (position y Q) ↔ SameComponent G y P Q := by
  constructor
  · rintro ⟨s, s', h⟩
    exact sameComponent_of_eqvGen_liftedRel ((eqvGen_systemEdge_iff hP hQ s s').1 h)
  · intro h
    obtain ⟨s', h⟩ := (exists_liftedRel (eqvGen_arcStep_iff.2 h)).1 false
    exact ⟨false, s', (eqvGen_systemEdge_iff hP hQ _ _).2 h⟩

/-- **The two pairing systems of a normal surface agree.**  Two points on edges lie in one orbit of
`Published5.PointNumbering.pairings` exactly when the discs through them lie in one orbit of
`NormalSurfaces.OrbitCount.systemPairings`. -/
theorem sameOrbit_num_iff_joined (hm : SatisfiesMatching G x) (hs : HasOneSquareType x)
    {P Q : Piece n} {t u : Fin n} {i j k l : Fin 4} {m m' : ℕ} (hP : PassesThrough x P t i j m)
    (hQ : PassesThrough x Q u k l m') :
    SameOrbit ν.pairings (ν.num t i j m) (ν.num u k l m') ↔
      Joined (systemEdge G (extendCoordinates x)) (position (extendCoordinates x) P)
        (position (extendCoordinates x) Q) :=
  (sameOrbit_num_iff_sameComponent ν hm hs hP hQ).trans
    (joined_position_iff hP.mem_allPieces hQ.mem_allPieces).symm

/-- Every number from `1` to `N` is that of the end of an arc. -/
theorem exists_endNumber_eq {p : ℕ} (hp : p ≠ 0) (hN : p ≤ ν.N) :
    ∃ φ : CellFlag (extendCoordinates x), endNumber ν φ = p := by
  obtain ⟨t, i, j, m, rfl⟩ := (ν.exists_num_eq_iff p hp).2 hN
  have hm := not_le.1 fun h => hp ((ν.num_eq_zero_iff t i j m).2 h)
  have hij : i ≠ j := by
    rintro rfl
    simp [edgePoints_self] at hm
  obtain ⟨hc₁, hc₂⟩ := thirdCorner_ne i j
  exact ⟨_, endNumber_flagAt ν ⟨(t, i, j), hij⟩ _ hc₁ hc₂ m
    (hm.trans_eq (edgeCount_extendCoordinates ⟨(t, i, j), hij⟩).symm)⟩

/-- The number at the end of an arc is one of `1, …, N`. -/
theorem endNumber_mem_Icc (φ : CellFlag (extendCoordinates x)) :
    endNumber ν φ ∈ Set.Icc 1 ν.N := by
  have h : endNumber ν φ ≠ 0 := fun h =>
    absurd ((ν.num_eq_zero_iff ..).1 h) (not_le.2 (index_lt_edgePoints φ))
  exact ⟨Nat.one_le_iff_ne_zero.2 h, (ν.exists_num_eq_iff _ h).1 ⟨_, _, _, _, rfl⟩⟩

/-- **The two pairing systems have equally many orbits.** -/
theorem card_orbits (hm : SatisfiesMatching G x) (hs : HasOneSquareType x) :
    Nat.card (Quot fun p q : Set.Icc 1 ν.N => SameOrbit ν.pairings p q) =
      ((Finset.range (total (extendCoordinates x))).image (orbit (total (extendCoordinates x))
        (systemEdge G (extendCoordinates x)))).card := by
  classical
  have hc := hs.isCompatible
  set y := extendCoordinates x
  let f : CellFlag y → Quot fun p q : Set.Icc 1 ν.N => SameOrbit ν.pairings p q :=
    fun φ => Quot.mk _ ⟨endNumber ν φ, endNumber_mem_Icc ν φ⟩
  have hmem : ∀ φ : CellFlag y, φ.pieceOf hc ∈ allPieces y := fun φ =>
    OrbitCount.mem_allPieces.2 (φ.pieceOf_spec hc).2.1
  let g : CellFlag y → (Finset.range (total y)).image (orbit (total y) (systemEdge G y)) :=
    fun φ => ⟨orbit (total y) (systemEdge G y) (position y (φ.pieceOf hc)),
      Finset.mem_image_of_mem _ (image_position y ▸ Finset.mem_image_of_mem _ (hmem φ))⟩
  have hf : Function.Surjective f := by
    rintro ⟨p, hp, hN⟩
    obtain ⟨φ, rfl⟩ := exists_endNumber_eq ν (Nat.one_le_iff_ne_zero.1 hp) hN
    exact ⟨φ, rfl⟩
  have hg : Function.Surjective g := by
    rintro ⟨c, hc'⟩
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hc'
    rw [← image_position y] at hi
    obtain ⟨P, hP, rfl⟩ := Finset.mem_image.1 hi
    obtain ⟨s, hs⟩ := exists_isFlagSeat P.2.1
    obtain ⟨φ, rfl, -⟩ := CellFlag.exists_flag hc (OrbitCount.mem_allPieces.1 hP) hs
    exact ⟨φ, rfl⟩
  have hker : Setoid.ker f = Setoid.ker g := by
    ext φ ψ
    have h₁ : f φ = f ψ ↔ SameComponent G y (φ.pieceOf hc) (ψ.pieceOf hc) := by
      rw [← sameOrbit_endNumber_iff ν hm hc]
      exact Quot.eq.trans (Equivalence.eqvGen_iff
        ⟨fun _ => .refl _, fun h => .symm _ _ h, fun h h' => .trans _ _ _ h h'⟩)
    rw [Setoid.ker_def, Setoid.ker_def, h₁, Subtype.ext_iff]
    constructor
    · intro h
      show orbit _ _ _ = orbit _ _ _
      rw [orbit_position (hmem φ), orbit_position (hmem ψ)]
      congr 1
      ext P
      rw [mem_componentPieces, mem_componentPieces]
      exact and_congr_right fun _ => ⟨.trans _ _ _ (.symm _ _ h), .trans _ _ _ h⟩
    · intro h
      have h' : position y (ψ.pieceOf hc) ∈ orbit (total y) (systemEdge G y)
          (position y (φ.pieceOf hc)) := by
        refine h.ge (Finset.mem_filter.2 ⟨?_, .refl _ _⟩)
        exact image_position y ▸ Finset.mem_image_of_mem _ (hmem ψ)
      exact (joined_position_iff (hmem φ) (hmem ψ)).1 (Finset.mem_filter.1 h').2
  rw [← Nat.card_congr (Setoid.quotientKerEquivOfSurjective f hf), hker,
    Nat.card_congr (Setoid.quotientKerEquivOfSurjective g hg), Nat.card_eq_fintype_card,
    Fintype.card_coe]

/-- The tuples of `NormalSurfaces.systemTuples` are the pairings of
`NormalSurfaces.OrbitCount.systemPairings`, so that they join the same discs. -/
theorem systemEdge_iff_exists_tuple (y : Fin n × Fin 10 → ℕ) (u v : ℕ × Bool) :
    systemEdge G y u v ↔ ∃ e ∈ systemTuples (gluingList G) (coordinateList y),
      (Pairing.mk e.1 e.2.1 e.2.2.1 e.2.2.2.1 e.2.2.2.2).Edge u v := by
  rw [← map_systemPairings]
  simp [systemEdge]

end Links5
