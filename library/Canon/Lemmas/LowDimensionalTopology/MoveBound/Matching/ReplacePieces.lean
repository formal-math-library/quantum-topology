/-
A copy of one piece of a surface in the place of another.
-/
import Canon.Lemmas.LowDimensionalTopology.MoveBound.Matching.ReplaceSheet
import Canon.Lemmas.LowDimensionalTopology.MoveBound.Matching.GlueExchange
import Canon.Lemmas.LowDimensionalTopology.MoveBound.Matching.PieceSector

/-!
# Exchanging parallel pieces

Two pieces whose frontiers are neighbours in their gaps, with the same sectors and the same
chords along them, can be exchanged: the interior of the second is left out and a copy of the first
is put beside it, ending on the frontier of the second.

## Main definitions

* `LowDimensionalTopology.Matching.Sheet.PieceShift`: the two pieces with the neighbour relation.
* `LowDimensionalTopology.Matching.Sheet.PieceShift.surface`: the surface after the exchange.

## Main results

* `LowDimensionalTopology.Matching.Sheet.PieceShift.isConnected_surface`,
  `PieceShift.isSpherical_surface`, `PieceShift.weight_surface`.
-/

namespace LowDimensionalTopology.Matching.Sheet

open Equiv StateCircles FlagSurface NormalSurfaces.Knottedness
open scoped Classical

variable {n : ℕ} {R : Rim n} (S : Sheet R)

/-- A flag of a piece at an interior point on a side of a level. -/
def MemAt (K : Set (R.Flag S.pts)) (k : ZMod n) (x : Fin n × ℤ) (t : Bool) : Prop :=
  ∃ φ ∈ K, φ.1 = (k, .inl x, t)

/-- An interior point all of whose flags are in a piece. -/
def IsInnerPoint (K : Set (R.Flag S.pts)) (x : Fin n × ℤ) : Prop :=
  x ∈ S.pts ∧ ∀ k t, S.MemAt K k x t

/-- An interior point with flags in a piece and off it. -/
def IsFrontier (K : Set (R.Flag S.pts)) (x : Fin n × ℤ) : Prop :=
  x ∈ S.pts ∧ (∃ k t, S.MemAt K k x t) ∧ ∃ k t, ¬ S.MemAt K k x t

variable {S}

/-- A flag is in a piece at its own place. -/
theorem memAt_iff {K : Set (R.Flag S.pts)} {φ : R.Flag S.pts} {k : ZMod n} {x : Fin n × ℤ}
    {t : Bool}
    (hφ : φ.1 = (k, .inl x, t)) : S.MemAt K k x t ↔ φ ∈ K :=
  ⟨fun ⟨_, hψ, e⟩ => Subtype.ext (hφ.trans e.symm) ▸ hψ, fun h => ⟨φ, h, hφ⟩⟩

/-- A flag at an interior point. -/
theorem MemAt.mem_pts {K : Set (R.Flag S.pts)} {k : ZMod n} {x : Fin n × ℤ} {t : Bool}
    (h : S.MemAt K k x t) : x ∈ S.pts := by
  obtain ⟨φ, -, e⟩ := h
  have := φ.2.1
  rw [e] at this
  exact (R.inl_mem_levelPts S.pts k).1 this

/-- The other polygon at an interior point. -/
theorem changePolygon_inl {φ : R.Flag S.pts} {k : ZMod n} {x : Fin n × ℤ} {t : Bool}
    (hφ : φ.1 = (k, .inl x, t)) : (R.changePolygon S.pts φ).1 = (k, .inl x, !t) := by
  rw [Rim.changePolygon_val, hφ, if_pos (R.meets_inl x _)]

/-- Two pieces with neighbouring frontiers and the same sectors. -/
structure PieceShift (S : Sheet R) where
  /-- The piece that is copied. -/
  A : Set (R.Flag S.pts)
  /-- The piece that is left out. -/
  B : Set (R.Flag S.pts)
  /-- The copied piece is a piece. -/
  pieceA : IsPiece S.changeEnd (R.changeSide S.pts) (R.changePolygon S.pts)
    S.isBorderedSurface.invol₂ A
  /-- The piece left out is a piece. -/
  pieceB : IsPiece S.changeEnd (R.changeSide S.pts) (R.changePolygon S.pts)
    S.isBorderedSurface.invol₂ B
  /-- The neighbour of a frontier point. -/
  target : Fin n × ℤ → Fin n × ℤ
  /-- The frontier point of a neighbour. -/
  source : Fin n × ℤ → Fin n × ℤ
  /-- The side of the copy. -/
  dir : Fin n × ℤ → ℤ
  /-- The neighbours of frontier points are frontier points. -/
  target_mem : ∀ x, S.IsFrontier A x → S.IsFrontier B (target x) ∧ source (target x) = x
  /-- All frontier points of the piece left out are neighbours. -/
  source_mem : ∀ q, S.IsFrontier B q → S.IsFrontier A (source q) ∧ target (source q) = q
  /-- The sectors agree. -/
  sector : ∀ x, S.IsFrontier A x → ∀ k t, (S.MemAt A k x t ↔ S.MemAt B k (target x) t)
  /-- The chords along the frontiers correspond. -/
  mate_target : ∀ x, S.IsFrontier A x → ∀ k, ¬ (S.MemAt A k x true ↔ S.MemAt A k x false) →
    ∀ y, S.mate k (.inl x) = .inl y → S.mate k (.inl (target x)) = .inl (target y)
  /-- A side is one step up or down. -/
  dir_eq : ∀ k t x, S.MemAt A k x t → dir x = 1 ∨ dir x = -1
  /-- The ends of a chord of the copied piece have opposite sides. -/
  dir_mate : ∀ k t x, S.MemAt A k x t → ∀ y, S.mate k (.inl x) = .inl y → dir y = -dir x
  /-- The neighbour is next on the side of the copy. -/
  adjacent : ∀ x, S.IsFrontier A x →
    (target x).1 = x.1 ∧ 0 < dir x * ((target x).2 - x.2) ∧
      ∀ i, (x.1, i) ∈ S.pts → ¬ (0 < dir x * (i - x.2) ∧ 0 < dir x * ((target x).2 - i))
  /-- The copy of a neighbour is put beyond it. -/
  dir_target : ∀ x, S.IsFrontier A x → ∀ k t, S.MemAt A k (target x) t → dir (target x) = dir x

/-- A chord at a point of a piece ends at a point of it. -/
theorem MemAt.mate [NeZero n] {K : Set (R.Flag S.pts)}
    (hK : IsPiece S.changeEnd (R.changeSide S.pts) (R.changePolygon S.pts)
      S.isBorderedSurface.invol₂ K) {k : ZMod n} {x : Fin n × ℤ} {t : Bool}
    (h : S.MemAt K k x t) :
    ∃ y, S.mate k (.inl x) = .inl y ∧ ∀ t', (S.MemAt K k y t' ↔ S.MemAt K k x t') := by
  obtain ⟨φ, hφ, e⟩ := h
  obtain ⟨y, hy⟩ := exists_inl_of_mem hK ((hK.mem₀ φ).2 hφ)
  rw [changeEnd_val, e] at hy
  refine ⟨y, hy, fun t' => ?_⟩
  have hx := φ.2.1
  rw [e] at hx
  let ψ : R.Flag S.pts := ⟨(k, .inl x, t'), hx, R.meets_inl x t'⟩
  rw [memAt_iff (φ := ψ) rfl, memAt_iff (φ := S.changeEnd ψ)
    (by rw [changeEnd_val]; exact Prod.ext rfl (Prod.ext hy rfl)), hK.mem₀]

/-- A point with a whole chord in a piece is inner or on the frontier. -/
theorem MemAt.inner_or_frontier {K : Set (R.Flag S.pts)} {k : ZMod n} {x : Fin n × ℤ} {t : Bool}
    (h : S.MemAt K k x t) : S.IsInnerPoint K x ∨ S.IsFrontier K x := by
  by_cases hi : ∀ k t, S.MemAt K k x t
  · exact Or.inl ⟨h.mem_pts, hi⟩
  · push Not at hi
    exact Or.inr ⟨h.mem_pts, ⟨k, t, h⟩, hi⟩

/-- Inner points are not on the frontier. -/
theorem IsInnerPoint.not_isFrontier {K : Set (R.Flag S.pts)} {x : Fin n × ℤ}
    (h : S.IsInnerPoint K x) :
    ¬ S.IsFrontier K x := fun ⟨_, _, k, t, e⟩ => e (h.2 k t)

namespace PieceShift

variable [NeZero n] (X : S.PieceShift)

open scoped Classical in
/-- The data of the replacement: whole chords of the one piece are copied, of the other left out. -/
noncomputable def replacement : S.Replacement where
  copied k := S.pts.filter fun x => ∀ t, S.MemAt X.A k x t
  removed k := S.pts.filter fun x => ∀ t, S.MemAt X.B k x t
  fresh := S.pts.filter (S.IsInnerPoint X.A)
  gone := S.pts.filter (S.IsInnerPoint X.B)
  turns _ := ∅
  target := X.target
  source := X.source
  dir := X.dir
  fresh_subset := Finset.filter_subset _ _
  gone_subset := Finset.filter_subset _ _
  copied_subset _ := Finset.filter_subset _ _
  mate_copied k x hx := by
    obtain ⟨-, hx⟩ := Finset.mem_filter.1 hx
    obtain ⟨y, hy, hxy⟩ := (hx true).mate X.pieceA
    exact ⟨y, Finset.mem_filter.2 ⟨((hxy true).2 (hx true)).mem_pts, fun t => (hxy t).2 (hx t)⟩, hy⟩
  mate_removed k x hx := by
    obtain ⟨-, hx⟩ := Finset.mem_filter.1 hx
    obtain ⟨y, hy, hxy⟩ := (hx true).mate X.pieceB
    exact ⟨y, Finset.mem_filter.2 ⟨((hxy true).2 (hx true)).mem_pts, fun t => (hxy t).2 (hx t)⟩, hy⟩
  gone_removed k x hx := by
    obtain ⟨hp, hx⟩ := Finset.mem_filter.1 hx
    exact Finset.mem_filter.2 ⟨hp, hx.2 k⟩
  removed_subset _ := Finset.filter_subset _ _
  turns_subset _ := Finset.empty_subset _
  fresh_copied k x hx := by
    obtain ⟨hp, hx⟩ := Finset.mem_filter.1 hx
    exact iff_of_true (Finset.mem_filter.2 ⟨hp, hx.2 k⟩) (Finset.notMem_empty _)
  target_mem k x hx := by
    rcases hx with hx | ⟨hx, hf⟩
    · exact absurd hx (Finset.notMem_empty _)
    obtain ⟨hp, hx⟩ := Finset.mem_filter.1 hx
    have hF : S.IsFrontier X.A x := ((hx true).inner_or_frontier).resolve_left fun e =>
      hf (Finset.mem_filter.2 ⟨hp, e⟩)
    obtain ⟨hB, hs⟩ := X.target_mem x hF
    exact ⟨Finset.mem_filter.2 ⟨hB.1, fun t => (X.sector x hF k t).1 (hx t)⟩,
      fun e => (Finset.mem_filter.1 e).2.not_isFrontier hB, hs⟩
  source_mem k q hq hg := by
    obtain ⟨hp, hq⟩ := Finset.mem_filter.1 hq
    have hF : S.IsFrontier X.B q := ((hq true).inner_or_frontier).resolve_left fun e =>
      hg (Finset.mem_filter.2 ⟨hp, e⟩)
    obtain ⟨hA, ht⟩ := X.source_mem q hF
    refine ⟨Or.inr ⟨Finset.mem_filter.2 ⟨hA.1, fun t => (X.sector _ hA k t).2 (ht.symm ▸ hq t)⟩,
      fun e => (Finset.mem_filter.1 e).2.not_isFrontier hA⟩, ht⟩
  dir_eq k x hx := by
    rw [Finset.union_empty] at hx
    exact X.dir_eq k true x ((Finset.mem_filter.1 hx).2 true)
  dir_mate k x hx := X.dir_mate k true x ((Finset.mem_filter.1 hx).2 true)
  adjacent k x hx := by
    rcases hx with hx | ⟨hx, hf⟩
    · exact absurd hx (Finset.notMem_empty _)
    exact X.adjacent x (((Finset.mem_filter.1 hx).2 true).inner_or_frontier.resolve_left fun e =>
      hf (Finset.mem_filter.2 ⟨(Finset.mem_filter.1 hx).1, e⟩))
  dir_target k k' x hx ht := by
    rcases hx with hx | ⟨hx, hf⟩
    · exact absurd hx (Finset.notMem_empty _)
    rw [Finset.union_empty] at ht
    exact X.dir_target x (((Finset.mem_filter.1 hx).2 true).inner_or_frontier.resolve_left fun e =>
      hf (Finset.mem_filter.2 ⟨(Finset.mem_filter.1 hx).1, e⟩)) k' true
        ((Finset.mem_filter.1 ht).2 true)

/-- The surface after the exchange. -/
noncomputable def surface : Sheet R :=
  X.replacement.result

/-- The copy of an inner point is a new point. -/
theorem image_inner {x : Fin n × ℤ} (h : S.IsInnerPoint X.A x) :
    X.replacement.image x = shift (.inl x) (X.dir x) :=
  if_pos (Finset.mem_filter.2 ⟨h.1, h⟩)

/-- The copy of a frontier point is its neighbour. -/
theorem image_frontier {x : Fin n × ℤ} (h : S.IsFrontier X.A x) :
    X.replacement.image x = shift (.inl (X.target x)) 0 :=
  if_neg fun e => (Finset.mem_filter.1 e).2.not_isFrontier h

omit [NeZero n] in
/-- Going on one level keeps the copies. -/
theorem next_shift (p : Point n) (r : ℤ) :
    next (shift p r) = shift (next p) r ∧ next.symm (shift p r) = shift (next.symm p) r := by
  rcases p with x | x <;> exact ⟨rfl, rfl⟩

omit [NeZero n] in
/-- The moved point is met where it was. -/
theorem meets_shift (p : Point n) (r : ℤ) (t : Bool) : R.Meets (shift p r) t ↔ R.Meets p t := by
  rcases p with x | x
  · exact iff_of_true (R.meets_inl _ t) (R.meets_inl _ t)
  · exact Iff.rfl

/-- The place of the flag after the exchange of a flag of the copied piece. -/
noncomputable def copyPlace (φ : R.Flag S.pts) : ZMod n × Point n × Bool :=
  (φ.1.1, X.replacement.copy φ.1.2.1, φ.1.2.2)

/-- The flags of the copy are flags of the surface after the exchange. -/
theorem copyPlace_mem {φ : R.Flag S.pts} (hφ : φ ∈ X.A) :
    (X.copyPlace φ).2.1 ∈ R.levelPts X.surface.pts (X.copyPlace φ).1 ∧
      R.Meets (X.copyPlace φ).2.1 (X.copyPlace φ).2.2 := by
  obtain ⟨⟨k, p, t⟩, hp⟩ := φ
  obtain ⟨x, rfl⟩ : ∃ x, p = .inl x := exists_inl_of_mem X.pieceA hφ
  show X.replacement.image x ∈ R.levelPts X.replacement.newPts k ∧
    R.Meets (X.replacement.image x) t
  have hx : S.MemAt X.A k x t := ⟨_, hφ, rfl⟩
  rcases hx.inner_or_frontier with h | h
  · rw [X.image_inner h]
    exact ⟨Replacement.mem_levelPts_newPts.2
      (Or.inr ⟨x, Finset.mem_filter.2 ⟨h.1, h⟩, rfl⟩), R.meets_inl _ t⟩
  · rw [X.image_frontier h]
    obtain ⟨hB, -⟩ := X.target_mem x h
    exact ⟨Replacement.mem_levelPts_newPts.2 (Or.inl ⟨.inl (X.target x),
      (R.inl_mem_levelPts S.pts k).2 hB.1, fun y hy e =>
        (Sum.inl_injective e ▸ (Finset.mem_filter.1 hy).2).not_isFrontier hB, rfl⟩),
      R.meets_inl _ t⟩

/-- The flags off the piece left out stay. -/
theorem restPlace_mem {φ : R.Flag S.pts} (hφ : φ ∉ X.B) :
    shift φ.1.2.1 0 ∈ R.levelPts X.surface.pts φ.1.1 ∧
      R.Meets (shift φ.1.2.1 0) φ.1.2.2 := by
  refine ⟨Replacement.mem_levelPts_newPts.2 (Or.inl ⟨_, φ.2.1, fun y hy e => ?_, rfl⟩),
    (meets_shift _ 0 _).2 φ.2.2⟩
  exact hφ ((memAt_iff (φ := φ) (Prod.ext rfl (Prod.ext e rfl))).1
    ((Finset.mem_filter.1 hy).2.2 _ _))

/-- The flag after the exchange. -/
noncomputable def flag : X.A ⊕ (X.Bᶜ : Set (R.Flag S.pts)) → R.Flag X.surface.pts
  | .inl φ => ⟨X.copyPlace φ.1, X.copyPlace_mem φ.2⟩
  | .inr φ => ⟨(φ.1.1.1, shift φ.1.1.2.1 0, φ.1.1.2.2), X.restPlace_mem φ.2⟩

/-- Copies of different points differ. -/
theorem image_injOn {x y : Fin n × ℤ} (hx : S.IsInnerPoint X.A x ∨ S.IsFrontier X.A x)
    (hy : S.IsInnerPoint X.A y ∨ S.IsFrontier X.A y)
    (e : X.replacement.image x = X.replacement.image y) : x = y := by
  have bounds : ∀ {x}, S.IsInnerPoint X.A x → -1 ≤ X.dir x ∧ X.dir x ≤ 1 ∧ X.dir x ≠ 0 :=
      fun {x} h => by
    rcases X.dir_eq 0 true x (h.2 0 true) with h | h <;> omega
  rcases hx with hx | hx <;> rcases hy with hy | hy
  · rw [X.image_inner hx, X.image_inner hy] at e
    have := congrArg unshift e
    rw [unshift_shift _ (bounds hx).1 (bounds hx).2.1,
      unshift_shift _ (bounds hy).1 (bounds hy).2.1] at this
    exact Sum.inl_injective this
  · rw [X.image_inner hx, X.image_frontier hy] at e
    exact absurd e (Replacement.shift_ne (bounds hx).1 (bounds hx).2.1 (bounds hx).2.2)
  · rw [X.image_frontier hx, X.image_inner hy] at e
    exact absurd e.symm (Replacement.shift_ne (bounds hy).1 (bounds hy).2.1 (bounds hy).2.2)
  · rw [X.image_frontier hx, X.image_frontier hy] at e
    have := congrArg unshift e
    rw [unshift_shift _ (by omega) (by omega), unshift_shift _ (by omega) (by omega)] at this
    rw [← (X.target_mem x hx).2, ← (X.target_mem y hy).2, Sum.inl_injective this]

/-- The flags after the exchange are those of the copy and of the rest. -/
theorem flag_bijective : Function.Bijective X.flag := by
  constructor
  · rintro (⟨⟨⟨k, p, t⟩, hp⟩, hφ⟩ | ⟨⟨⟨k, p, t⟩, hp⟩, hφ⟩)
      (⟨⟨⟨k', p', t'⟩, hp'⟩, hψ⟩ | ⟨⟨⟨k', p', t'⟩, hp'⟩, hψ⟩) e
    all_goals
      have e' := congrArg Subtype.val e
      simp only [flag, copyPlace, Prod.mk.injEq] at e'
      obtain ⟨rfl, e', rfl⟩ := e'
    · obtain ⟨x, rfl⟩ : ∃ x, p = .inl x := exists_inl_of_mem X.pieceA hφ
      obtain ⟨y, rfl⟩ : ∃ y, p' = .inl y := exists_inl_of_mem X.pieceA hψ
      obtain rfl : x = y := X.image_injOn (MemAt.inner_or_frontier ⟨_, hφ, rfl⟩)
        (MemAt.inner_or_frontier ⟨_, hψ, rfl⟩) e'
      rfl
    · obtain ⟨x, rfl⟩ : ∃ x, p = .inl x := exists_inl_of_mem X.pieceA hφ
      exfalso
      have hx : S.MemAt X.A k x t := ⟨_, hφ, rfl⟩
      rcases hx.inner_or_frontier with h | h
      · rcases X.dir_eq k t x hx with d | d
        · exact Replacement.shift_ne (by omega) (by omega) (by omega)
            ((X.image_inner h).symm.trans e')
        · exact Replacement.shift_ne (by omega) (by omega) (by omega)
            ((X.image_inner h).symm.trans e')
      · have := congrArg unshift ((X.image_frontier h).symm.trans e')
        rw [unshift_shift _ (by omega) (by omega), unshift_shift _ (by omega) (by omega)] at this
        subst this
        exact hψ ((memAt_iff rfl).1 ((X.sector x h k t).1 hx))
    · obtain ⟨y, rfl⟩ : ∃ y, p' = .inl y := exists_inl_of_mem X.pieceA hψ
      exfalso
      have hy : S.MemAt X.A k y t := ⟨_, hψ, rfl⟩
      rcases hy.inner_or_frontier with h | h
      · rcases X.dir_eq k t y hy with d | d
        · exact Replacement.shift_ne (by omega) (by omega) (by omega)
            ((X.image_inner h).symm.trans e'.symm)
        · exact Replacement.shift_ne (by omega) (by omega) (by omega)
            ((X.image_inner h).symm.trans e'.symm)
      · have := congrArg unshift ((X.image_frontier h).symm.trans e'.symm)
        rw [unshift_shift _ (by omega) (by omega), unshift_shift _ (by omega) (by omega)] at this
        subst this
        exact hφ ((memAt_iff rfl).1 ((X.sector y h k t).1 hy))
    · have := congrArg unshift e'
      rw [unshift_shift _ (by omega) (by omega), unshift_shift _ (by omega) (by omega)] at this
      subst this
      rfl
  · rintro ⟨⟨k, P, t⟩, hP, hm⟩
    rcases Replacement.mem_levelPts_newPts.1 hP with ⟨p, hp, hg, rfl⟩ | ⟨x, hx, rfl⟩
    · set φ : R.Flag S.pts := ⟨(k, p, t), hp, (meets_shift p 0 t).1 hm⟩
      by_cases hφ : φ ∈ X.B
      · obtain ⟨q, rfl⟩ : ∃ q, p = .inl q := exists_inl_of_mem X.pieceB hφ
        have hq : S.MemAt X.B k q t := ⟨φ, hφ, rfl⟩
        have hF : S.IsFrontier X.B q := hq.inner_or_frontier.resolve_left fun e =>
          hg q (Finset.mem_filter.2 ⟨e.1, e⟩) rfl
        obtain ⟨hA, ht⟩ := X.source_mem q hF
        obtain ⟨ψ, hψ, e⟩ := (X.sector _ hA k t).2 (ht.symm ▸ hq)
        refine ⟨.inl ⟨ψ, hψ⟩, Subtype.ext ?_⟩
        simp only [flag, copyPlace, e, Replacement.copy, X.image_frontier hA, ht]
      · exact ⟨.inr ⟨φ, hφ⟩, rfl⟩
    · obtain ⟨ψ, hψ, e⟩ := (Finset.mem_filter.1 hx).2.2 k t
      refine ⟨.inl ⟨ψ, hψ⟩, Subtype.ext ?_⟩
      simp only [flag, copyPlace, e, Replacement.copy,
        X.image_inner (Finset.mem_filter.1 hx).2]
      rfl

/-- The flags after the exchange, told apart. -/
noncomputable def flagEquiv : X.A ⊕ (X.Bᶜ : Set (R.Flag S.pts)) ≃ R.Flag X.surface.pts :=
  Equiv.ofBijective X.flag X.flag_bijective

/-- The chord at a copy. -/
theorem mate_copy {φ : R.Flag S.pts} (hφ : φ ∈ X.A) :
    X.surface.mate φ.1.1 (X.replacement.copy φ.1.2.1) =
      X.replacement.copy (S.mate φ.1.1 φ.1.2.1) := by
  obtain ⟨⟨k, p, t⟩, hp⟩ := φ
  obtain ⟨x, rfl⟩ : ∃ x, p = .inl x := exists_inl_of_mem X.pieceA hφ
  have hx : S.MemAt X.A k x t := ⟨_, hφ, rfl⟩
  obtain ⟨y, hy, hxy⟩ := hx.mate X.pieceA
  show X.replacement.newMate k (X.replacement.image x) = X.replacement.copy (S.mate k (.inl x))
  rw [hy]
  show _ = X.replacement.image y
  by_cases hall : ∀ t', S.MemAt X.A k x t'
  · exact (Replacement.IsChord.copied (D := X.replacement) x y
      (Finset.mem_filter.2 ⟨hx.mem_pts, hall⟩)
      (Finset.mem_filter.2 ⟨((hxy t).2 hx).mem_pts, fun t' => (hxy t').2 (hall t')⟩) hy).newMate_eq
  push Not at hall
  obtain ⟨t', ht'⟩ := hall
  have hF : S.IsFrontier X.A x := ⟨hx.mem_pts, ⟨k, t, hx⟩, k, t', ht'⟩
  have hFy : S.IsFrontier X.A y :=
    ⟨((hxy t).2 hx).mem_pts, ⟨k, t, (hxy t).2 hx⟩, k, t', fun e => ht' ((hxy t').1 e)⟩
  have hone : ¬ (S.MemAt X.A k x true ↔ S.MemAt X.A k x false) := fun e => by
    cases t <;> cases t' <;> simp_all
  rw [X.image_frontier hF, X.image_frontier hFy]
  have hm := X.mate_target x hF k hone y hy
  have := (Replacement.IsChord.kept (D := X.replacement) (k := k) (.inl (X.target x))
    ((R.inl_mem_levelPts S.pts k).2 (X.target_mem x hF).1.1) fun z hz e => by
      obtain rfl : X.target x = z := Sum.inl_injective e
      exact ht' ((X.sector x hF k t').2 ((Finset.mem_filter.1 hz).2 t'))).newMate_eq
  rwa [hm] at this

/-- The chord at a point that stays. -/
theorem mate_rest {φ : R.Flag S.pts} (hφ : φ ∉ X.B) :
    X.surface.mate φ.1.1 (shift φ.1.2.1 0) = shift (S.mate φ.1.1 φ.1.2.1) 0 :=
  (Replacement.IsChord.kept (D := X.replacement) φ.1.2.1 φ.2.1 fun _ hz e =>
    hφ ((memAt_iff (φ := φ) (Prod.ext rfl (Prod.ext e rfl))).1
      ((Finset.mem_filter.1 hz).2 φ.1.2.2))).newMate_eq

/-- The neighbouring frontier flag across the frontier of the copy. -/
theorem frontier_of_notMem {x : X.A} (hx : R.changePolygon S.pts x.1 ∉ X.A) :
    ∃ k z t, x.1.1 = (k, .inl z, t) ∧ S.IsFrontier X.A z ∧ ¬ S.MemAt X.A k z (!t) := by
  obtain ⟨⟨⟨k, p, t⟩, hp⟩, hφ⟩ := x
  obtain ⟨z, rfl⟩ : ∃ z, p = .inl z := exists_inl_of_mem X.pieceA hφ
  have hno : ¬ S.MemAt X.A k z (!t) := fun e =>
    hx ((memAt_iff (changePolygon_inl rfl)).1 e)
  exact ⟨k, z, t, rfl, ⟨(R.inl_mem_levelPts S.pts k).1 hp.1, ⟨k, t, _, hφ, rfl⟩, k, !t, hno⟩, hno⟩

/-- **The surface after the exchange is an exchange of pieces.** -/
theorem isPieceExchange :
    IsPieceExchange S.changeEnd (R.changeSide S.pts) (R.changePolygon S.pts)
      S.isBorderedSurface.invol₂ X.A X.B X.surface.changeEnd (R.changeSide X.surface.pts)
      (R.changePolygon X.surface.pts) X.flagEquiv where
  pieceA := X.pieceA
  pieceB := X.pieceB
  copy₀ x y e := by
    refine Subtype.ext ?_
    simp only [flagEquiv, Equiv.ofBijective_apply, flag, changeEnd_val, copyPlace, e]
    rw [X.mate_copy x.2]
  copy₁ x y e := by
    refine Subtype.ext ?_
    obtain ⟨⟨⟨k, p, t⟩, hp⟩, hφ⟩ := x
    obtain ⟨z, rfl⟩ : ∃ z, p = .inl z := exists_inl_of_mem X.pieceA hφ
    simp only [flagEquiv, Equiv.ofBijective_apply, flag, copyPlace, e, Rim.changeSide_val]
    cases t <;>
      simp only [Rim.stepFlag, next_inl, next_symm_inl, Replacement.copy, Replacement.image] <;>
      split <;> rfl
  copy₂ x y e := by
    refine Subtype.ext ?_
    obtain ⟨⟨⟨k, p, t⟩, hp⟩, hφ⟩ := x
    obtain ⟨z, rfl⟩ : ∃ z, p = .inl z := exists_inl_of_mem X.pieceA hφ
    simp only [flagEquiv, Equiv.ofBijective_apply, flag, copyPlace, Rim.changePolygon_val, e,
      R.meets_inl, if_true]
    rw [if_pos]
    simp only [Replacement.copy, Replacement.image]
    split <;> exact R.meets_inl _ _
  rest₀ x y e := by
    refine Subtype.ext ?_
    simp only [flagEquiv, Equiv.ofBijective_apply, flag, changeEnd_val, e]
    rw [X.mate_rest x.2]
  rest₁ x y e := by
    refine Subtype.ext ?_
    obtain ⟨⟨⟨k, p, t⟩, hp⟩, hφ⟩ := x
    simp only [flagEquiv, Equiv.ofBijective_apply, flag, e, Rim.changeSide_val]
    cases t <;> simp only [Rim.stepFlag, (next_shift p 0).1, (next_shift p 0).2]
  rest₂ x y e := by
    refine Subtype.ext ?_
    simp only [flagEquiv, Equiv.ofBijective_apply, flag, Rim.changePolygon_val, e,
      meets_shift]
    split <;> rfl
  across_copy x hx := by
    obtain ⟨k, z, t, hx₁, hF, hno⟩ := X.frontier_of_notMem hx
    obtain ⟨hB, -⟩ := X.target_mem z hF
    let ψ : R.Flag S.pts := ⟨(k, .inl (X.target z), !t),
      (R.inl_mem_levelPts S.pts k).2 hB.1, R.meets_inl _ _⟩
    have hψ : ψ ∉ X.B := fun e => hno ((X.sector z hF k (!t)).2 ⟨ψ, e, rfl⟩)
    refine ⟨⟨ψ, hψ⟩, Subtype.ext ?_⟩
    simp only [flagEquiv, Equiv.ofBijective_apply, flag, copyPlace, Rim.changePolygon_val, hx₁,
      Replacement.copy, X.image_frontier hF, meets_shift, R.meets_inl, if_true, ψ]
  across_rest x hx := by
    obtain ⟨⟨⟨k, p, t⟩, hp⟩, hφ⟩ := x
    obtain ⟨q, hq⟩ := exists_inl_of_mem X.pieceB hx
    obtain ⟨x, rfl⟩ : ∃ x, p = .inl x := by
      rw [Rim.changePolygon_val] at hq
      split at hq <;> exact ⟨q, hq⟩
    have hin : S.MemAt X.B k x (!t) := ⟨_, hx, changePolygon_inl rfl⟩
    have hout : ¬ S.MemAt X.B k x t := fun e => hφ ((memAt_iff rfl).1 e)
    obtain ⟨hA, ht⟩ := X.source_mem x ⟨hin.mem_pts, ⟨k, !t, hin⟩, k, t, hout⟩
    obtain ⟨ψ, hψ, e⟩ := (X.sector _ hA k (!t)).2 (ht.symm ▸ hin)
    refine ⟨⟨ψ, hψ⟩, Subtype.ext ?_⟩
    simp only [flagEquiv, Equiv.ofBijective_apply, flag, copyPlace, Rim.changePolygon_val, e,
      Replacement.copy, X.image_frontier hA, ht, meets_shift, R.meets_inl, if_true]
  copy_interior x ψ hψ := by
    obtain ⟨⟨⟨k, p, t⟩, hp⟩, hφ⟩ := x
    obtain ⟨z, rfl⟩ : ∃ z, p = .inl z := exists_inl_of_mem X.pieceA hφ
    have hle : circleSetoid (R.changeSide X.surface.pts) (R.changePolygon X.surface.pts) ≤
        Setoid.ker X.surface.pointOf :=
      circleSetoid_le (fun u => (X.surface.pointOf_changeSide u).symm)
        fun u => (X.surface.pointOf_changePolygon u).symm
    have e := hle hψ
    intro hfix
    rw [Rim.changePolygon_eq_self_iff] at hfix
    obtain ⟨⟨k', P, t'⟩, hP⟩ := ψ
    rcases P with w | w
    · exact hfix (R.meets_inl w _)
    · obtain ⟨u, hu⟩ : ∃ u, X.replacement.image z = .inl u := by
        unfold Replacement.image
        split <;> exact ⟨_, rfl⟩
      have e' : X.surface.pointOf (X.flagEquiv (.inl ⟨⟨(k, .inl z, t), hp⟩, hφ⟩)) =
          X.surface.pointOf ⟨(k', .inr w, t'), hP⟩ := e
      rw [pointOf_inr, show X.flagEquiv (.inl ⟨⟨(k, .inl z, t), hp⟩, hφ⟩) =
        ⟨(k, .inl u, t), by
          have := X.copyPlace_mem hφ
          simpa [copyPlace, Replacement.copy, hu] using this⟩ from
          Subtype.ext (by simp [flagEquiv, flag, copyPlace, Replacement.copy, hu]),
        pointOf_inl] at e'
      exact Sum.inl_ne_inr e'
  copy_simple x y hx hy h := by
    obtain ⟨k, z, t, hx₁, hF, -⟩ := X.frontier_of_notMem hx
    obtain ⟨k', w, t', hy₁, hF', -⟩ := X.frontier_of_notMem hy
    have hle : circleSetoid (R.changeSide X.surface.pts) (R.changePolygon X.surface.pts) ≤
        Setoid.ker X.surface.pointOf :=
      circleSetoid_le (fun u => (X.surface.pointOf_changeSide u).symm)
        fun u => (X.surface.pointOf_changePolygon u).symm
    have e := hle h
    obtain ⟨⟨_, hp⟩, hφ⟩ := x
    obtain ⟨⟨_, hq⟩, hψ⟩ := y
    dsimp only at hx₁ hy₁
    subst hx₁ hy₁
    have key : ∀ {k : ZMod n} {z : Fin n × ℤ} {t : Bool} (hp) (hφ : (⟨(k, .inl z, t), hp⟩ :
        R.Flag S.pts) ∈ X.A) (hF : S.IsFrontier X.A z),
        X.flagEquiv (.inl ⟨_, hφ⟩) = ⟨(k, .inl ((X.target z).1, 3 * (X.target z).2 + 0), t),
          by simpa [copyPlace, Replacement.copy, X.image_frontier hF, shift] using
            X.copyPlace_mem hφ⟩ := fun hp hφ hF => Subtype.ext (by
      simp [flagEquiv, flag, copyPlace, Replacement.copy, X.image_frontier hF, shift])
    have e' : X.surface.pointOf _ = X.surface.pointOf _ := e
    rw [key hp hφ hF, key hq hψ hF', pointOf_inl, pointOf_inl, Sum.inl.injEq, Subtype.mk.injEq,
      Prod.mk.injEq] at e'
    have hzw : X.target z = X.target w := Prod.ext e'.1 (by omega)
    obtain rfl : z = w := by rw [← (X.target_mem z hF).2, hzw, (X.target_mem w hF').2]
    exact S.circle_of_pointOf_eq rfl

/-- **The weight after the exchange.** -/
theorem weight_surface :
    X.surface.weight + {x | S.IsInnerPoint X.B x}.ncard =
      S.weight + {x | S.IsInnerPoint X.A x}.ncard := by
  classical
  have key : ∀ K : Set (R.Flag S.pts), {x | S.IsInnerPoint K x}.ncard =
      (S.pts.filter (S.IsInnerPoint K)).card := fun K => by
    rw [← Set.ncard_coe_finset]
    congr 1
    ext x
    simpa using fun h : S.IsInnerPoint K x => h.1
  rw [key, key]
  exact Replacement.weight_result X.replacement

/-- **The surface after the exchange is connected** when the copied piece is and the old one. -/
theorem isConnected_surface (hc : S.IsConnected)
    (hA : FlagSurface.IsConnected (S.changeEnd.subtypePerm X.pieceA.mem₀)
      ((R.changeSide S.pts).subtypePerm X.pieceA.mem₁)
      ((cutPerm _ S.isBorderedSurface.invol₂ X.A).subtypePerm (cutPerm_mem_iff _)))
    (hmeet : ∃ φ ∈ X.A, R.changePolygon S.pts φ ∉ X.A) : X.surface.IsConnected :=
  X.isPieceExchange.isConnected hc hA hmeet

/-- **Discs are exchanged into a disc.** -/
theorem isSpherical_surface (hS : S.IsSpherical) (hc : S.IsConnected)
    (hA : FlagSurface.IsConnected (S.changeEnd.subtypePerm X.pieceA.mem₀)
      ((R.changeSide S.pts).subtypePerm X.pieceA.mem₁)
      ((cutPerm _ S.isBorderedSurface.invol₂ X.A).subtypePerm (cutPerm_mem_iff _)))
    (hmeet : ∃ φ ∈ X.A, R.changePolygon S.pts φ ∉ X.A)
    (hA₁ : eulerChar (S.changeEnd.subtypePerm X.pieceA.mem₀)
      ((R.changeSide S.pts).subtypePerm X.pieceA.mem₁)
      ((cutPerm _ S.isBorderedSurface.invol₂ X.A).subtypePerm (cutPerm_mem_iff _)) = 1)
    (hB₁ : eulerChar (S.changeEnd.subtypePerm X.pieceB.mem₀)
      ((R.changeSide S.pts).subtypePerm X.pieceB.mem₁)
      ((cutPerm _ S.isBorderedSurface.invol₂ X.B).subtypePerm (cutPerm_mem_iff _)) = 1) :
    X.surface.IsSpherical := by
  refine X.surface.isSpherical_of_eulerChar (X.isConnected_surface hc hA hmeet) ?_
  have h := X.isPieceExchange.eulerChar_add S.isBorderedSurface X.surface.isBorderedSurface
  rw [hA₁, hB₁, S.eulerChar_eq_one hS hc] at h
  omega

end PieceShift

end LowDimensionalTopology.Matching.Sheet
