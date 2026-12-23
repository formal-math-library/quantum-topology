/-
The squares between end lakes and the curves beside them.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.Completeness.EndPush.Pattern
import Canon.Lemmas.NormalSurfaces.Knottedness.Invariance.Marks

/-!
# Beside end lakes

Across every edge of the rims of end lakes the nearest points on the edges leaving them are joined
by an arc, also on the far side of a glued region. A set of whole curves that misses the curves
beside the lakes and meets other curves only at these is a split: the point of the surface at an
edge leaving the lakes is the only place where it ends.

## Main definitions

* `PatternedComplex.Pattern.IsVerticalPoint`: the nearest points on the edges leaving the lakes.
* `PatternedComplex.Pattern.IsEndSplit`: the splits.

## Main results

* `IsEndLakes.exists_rimTop`: the square at an edge of a rim.
* `IsEndLakes.isEndRim_of_not_iff`, `IsEndLakes.exists_of_isEndRim_glued`: where splits end.
-/

namespace NormalSurfaces.Knottedness.PatternedComplex.Pattern

open Equiv StateCircles

variable {C : PatternedComplex} (P : C.Pattern) (K : Finset (Fin C.size))

/-- The nearest point on an edge at an end where it leaves the lakes. -/
def IsVerticalPoint (p : Point P.count) : Prop :=
  (p.2.1 = 0 ∧ IsEndVertical K p.1) ∨
    (p.2.1 + 1 = P.count p.1 ∧ IsEndVertical K (C.flip p.1))

/-- A set of whole curves that misses those beside the lakes and meets other curves only at
them. -/
structure IsEndSplit (W : Point P.count → Prop) : Prop where
  /-- Whole curves: the set follows the arcs. -/
  arc : ∀ p, W (P.arc p) ↔ W p
  /-- Whole curves: the set follows the flips. -/
  flip : ∀ p, W (P.flipPoint p) ↔ W p
  /-- The curves beside the lakes are outside. -/
  not_isEndPoint : ∀ p, P.IsEndPoint K p → ¬ W p
  /-- Beyond a side of the set are its curves or those beside the lakes. -/
  glue : ∀ p, W p → ¬ W (P.gluePoint p) → P.IsEndPoint K (P.gluePoint p)

variable {P K}

/-- The edge before a vertical along its rim is seen from across the glued region. -/
theorem rot_flip_glue_of_glued {v : Fin C.size} (hv : C.kind v = .glued) :
    C.rot (C.flip (C.glue v)) = C.glue (C.flip (C.rot (C.rot v))) := by
  have h := C.next_glue_next (C.flip (C.rot (C.rot v))) (by rw [kind_flip_rot_rot]; exact hv)
  simp only [C.flip_flip, C.rot_rot_rot] at h
  exact h

namespace IsEndLakes

variable {s : Point P.count → Bool} {b : Bool} (hK : P.IsEndLakes s b K)
include hK

/-- An arc keeps to the curves beside the lakes. -/
theorem isEndPoint_arc {p : Point P.count} (h : P.IsEndPoint K p) :
    P.IsEndPoint K (P.arc p) := by
  obtain ⟨e, he, a, rfl | rfl⟩ := h
  · have b' := hK.count_rot_pos (hK.next_mem e he)
    exact ⟨C.next e, hK.next_mem e he, b', Or.inr
      ((hK.isEndLake e he).arc_eq e (Perm.SameCycle.refl _ _) a b')⟩
  · have he' := hK.flip_rot_rot_mem he
    have a₀ := hK.count_rot_pos he'
    have hn : C.next (C.flip (C.rot (C.rot e))) = e := next_flip_rot_rot e
    refine ⟨_, he', a₀, Or.inl ?_⟩
    have h := (hK.isEndLake _ he').arc_eq _ (Perm.SameCycle.refl _ _) a₀ (hn.symm ▸ a)
    have he : (⟨C.rot (C.next (C.flip (C.rot (C.rot e)))), ⟨0, hn.symm ▸ a⟩⟩ : Point P.count) =
        ⟨C.rot e, ⟨0, a⟩⟩ := Point.ext_val (congrArg C.rot hn) rfl
    rw [he] at h
    rw [← h, P.arc_arc]

omit hK in
/-- A flip keeps to the curves beside the lakes. -/
theorem isEndPoint_flipPoint {p : Point P.count} (h : P.IsEndPoint K p) :
    P.IsEndPoint K (P.flipPoint p) := by
  obtain ⟨e, he, a, rfl | rfl⟩ := h
  · exact ⟨e, he, a, Or.inr rfl⟩
  · exact ⟨e, he, a, Or.inl (P.flipPoint_flipPoint _)⟩

omit hK in
/-- The points beside the lakes are on edges leaving them. -/
theorem isVerticalPoint_of_isEndPoint {p : Point P.count} (h : P.IsEndPoint K p) :
    P.IsVerticalPoint K p := by
  obtain ⟨e, he, a, rfl | rfl⟩ := h
  · exact Or.inl ⟨rfl, e, he, Setoid.refl' _ _⟩
  · refine Or.inr ⟨?_, ?_⟩
    · rw [val_flipPoint, fst_flipPoint, P.count_flip]
      dsimp only
      omega
    · rw [fst_flipPoint, C.flip_flip]
      exact ⟨e, he, Setoid.refl' _ _⟩

omit hK in
/-- Flipping keeps the nearest points. -/
theorem isVerticalPoint_flipPoint (p : Point P.count) :
    P.IsVerticalPoint K (P.flipPoint p) ↔ P.IsVerticalPoint K p := by
  have := p.2.2
  simp only [IsVerticalPoint, fst_flipPoint, C.flip_flip, val_flipPoint, P.count_flip]
  constructor <;> rintro (⟨h, hv⟩ | ⟨h, hv⟩)
  exacts [Or.inr ⟨by omega, hv⟩, Or.inl ⟨by omega, hv⟩, Or.inr ⟨by omega, hv⟩,
    Or.inl ⟨by omega, hv⟩]

omit hK in
/-- Gluing keeps the nearest points. -/
theorem isVerticalPoint_gluePoint (p : Point P.count) :
    P.IsVerticalPoint K (P.gluePoint p) ↔ P.IsVerticalPoint K p := by
  by_cases hp : C.kind p.1 = .glued
  · have := p.2.2
    have h₁ : IsEndVertical K (C.glue p.1) ↔ IsEndVertical K (C.flip p.1) := by
      rw [← isEndVertical_flip_glue ((C.kind_glue p.1).trans hp), C.glue_glue]
    have h₂ := isEndVertical_flip_glue (K := K) hp
    simp only [IsVerticalPoint, fst_gluePoint, P.val_gluePoint hp, P.count_glue, h₁, h₂]
    constructor <;> rintro (⟨h, hv⟩ | ⟨h, hv⟩)
    exacts [Or.inr ⟨by omega, hv⟩, Or.inl ⟨by omega, hv⟩, Or.inr ⟨by omega, hv⟩,
      Or.inl ⟨by omega, hv⟩]
  · rw [P.gluePoint_eq_self hp]

omit hK in
/-- Being a nearest point belongs to the point of the surface. -/
theorem isVerticalPoint_congr {p q : Point P.count}
    (h : circleSetoid P.flipPoint P.gluePoint p q) :
    P.IsVerticalPoint K p ↔ P.IsVerticalPoint K q :=
  Iff.of_eq (circleSetoid_le (r := Setoid.ker (P.IsVerticalPoint K))
    (fun x => (propext (isVerticalPoint_flipPoint x)).symm)
    (fun x => (propext (isVerticalPoint_gluePoint x)).symm) h)

/-- The point of the surface at a nearest point is beside one of the lakes. -/
theorem exists_isEndPoint {p : Point P.count} (h : P.IsVerticalPoint K p) :
    ∃ q, circleSetoid P.flipPoint P.gluePoint p q ∧ P.IsEndPoint K q := by
  have key : ∀ x y, C.endSetoid x y → P.count x = P.count y ∧ ∀ a a',
      circleSetoid P.flipPoint P.gluePoint ⟨x, ⟨0, a⟩⟩ ⟨y, ⟨0, a'⟩⟩ := by
    intro x y hxy
    induction hxy with
    | rel x y hxy =>
      obtain ⟨hx, rfl⟩ := hxy
      refine ⟨by rw [P.count_flip, P.count_glue], fun a a' => ?_⟩
      rw [← flipPoint_gluePoint_first hx a a']
      exact Setoid.trans' _ (circleSetoid_right _ _ _) (circleSetoid_left _ _ _)
    | refl x => exact ⟨rfl, fun _ _ => Setoid.refl' _ _⟩
    | symm x y _ ih => exact ⟨ih.1.symm, fun a a' => Setoid.symm' _ (ih.2 a' a)⟩
    | trans x y z _ _ ih ih' =>
      exact ⟨ih.1.trans ih'.1, fun a a' =>
        Setoid.trans' _ (ih.2 a (ih.1 ▸ a)) (ih'.2 _ a')⟩
  have first : ∀ q : Point P.count, q.2.1 = 0 → IsEndVertical K q.1 →
      ∃ r, circleSetoid P.flipPoint P.gluePoint q r ∧ P.IsEndPoint K r := by
    rintro ⟨d, i⟩ hi ⟨e, he, hed⟩
    have a := hK.count_rot_pos he
    refine ⟨⟨C.rot e, ⟨0, a⟩⟩, Setoid.symm' _ ?_, e, he, a, Or.inl rfl⟩
    rw [show i = ⟨0, Nat.lt_of_le_of_lt (Nat.zero_le _) i.2⟩ from Fin.ext hi]
    exact (key _ _ hed).2 _ _
  rcases h with ⟨h0, hv⟩ | ⟨hl, hv⟩
  · exact first p h0 hv
  · obtain ⟨r, hr, hA⟩ := first (P.flipPoint p) (by rw [val_flipPoint]; omega)
      (by rwa [fst_flipPoint])
    exact ⟨r, Setoid.trans' _ (circleSetoid_left _ _ p) hr, hA⟩

variable (hS : C.HasSteadyBridges) (hcap : C.HasSeparateCaps) (hs : P.IsCoorientation s)
include hS hcap hs

/-- The nearest point at the tail crosses towards the chosen side. -/
theorem sign_first {p : Point P.count} (h0 : p.2.1 = 0) (hv : IsEndVertical K p.1) : s p = b := by
  obtain ⟨-, -, a, h⟩ := hK.of_isEndVertical hS hcap hs hv
  rwa [show p = ⟨p.1, ⟨0, a⟩⟩ from Point.ext_val rfl h0]

/-- The nearest point at the head crosses away from it. -/
theorem sign_last {p : Point P.count} (hl : p.2.1 + 1 = P.count p.1)
    (hv : IsEndVertical K (C.flip p.1)) : ¬ s p = b := fun e => by
  have := hK.sign_first hS hcap hs (p := P.flipPoint p) (by rw [val_flipPoint]; omega)
    (by rwa [fst_flipPoint])
  rw [hs.flip, e] at this
  cases b <;> cases this

omit hcap hs in
/-- **The square at an edge of a rim**: on one of its sides a lake, with the nearest points at
both ends joined across it. -/
theorem exists_rimTop {x : Fin C.size} (h : IsEndRim K x) :
    ∃ y, (y = x ∨ y = C.flip x) ∧ C.kind y = .lake ∧ IsEndRim K y ∧
      IsEndVertical K (C.rot y) ∧ IsEndVertical K (C.rot (C.rot (C.flip y))) ∧
      (y ∈ K ∨ C.kind (C.flip y) = .glued ∧ C.flip (C.glue (C.flip y)) ∈ K) ∧
      ∀ a a', P.arc ⟨C.rot y, ⟨0, a⟩⟩ =
        P.flipPoint ⟨C.rot (C.rot (C.flip y)), ⟨0, a'⟩⟩ := by
  obtain ⟨e, he, hx⟩ := hK.exists_of_isEndRim hS h
  have hn := hK.next_mem e he
  have hk : C.kind e = .lake := (hK.isEndLake e he).kind_eq
  have harc := (hK.isEndLake e he).arc_eq e (Perm.SameCycle.refl _ _)
  have hr : IsEndRim K e := ⟨e, he, Setoid.refl' _ _⟩
  have hne : C.rot (C.rot (C.flip e)) = C.rot (C.next e) := by rw [next_apply]
  have hcase : (x = e ∨ x = C.flip e) ∨ (C.kind (C.flip e) = .glued ∧
      (x = C.glue (C.flip e) ∨ x = C.flip (C.glue (C.flip e)))) := by tauto
  rcases hcase with hx' | ⟨hg, hx'⟩
  · refine ⟨e, ?_, hk, hr, ⟨e, he, Setoid.refl' _ _⟩, ⟨_, hn, by rw [hne]⟩, Or.inl he,
      fun a a' => ?_⟩
    · rcases hx' with rfl | rfl
      exacts [Or.inl rfl, Or.inr (C.flip_flip _).symm]
    · rw [harc a (hne ▸ a')]
      exact congrArg P.flipPoint (Point.ext_val hne.symm rfl)
  · set y := C.flip (C.glue (C.flip e)) with hy
    have hfy : C.flip y = C.glue (C.flip e) := C.flip_flip _
    set v := C.rot e with hv₀
    set v' := C.rot (C.next e) with hv₁
    have hkv : C.kind v = .glued := (kind_rot e).trans hg
    have hv' : C.rot v' = C.flip e := by rw [hv₁, next_apply, C.rot_rot_rot]
    have hkv' : C.kind (C.flip v') = .glued := by rw [← kind_rot, hv', hg]
    have hy₁ : C.rot (C.rot (C.flip y)) = C.flip (C.glue v) := by
      have h := rot_flip_glue_of_glued hkv
      rw [hv₀, C.rot_rot_rot, ← hfy] at h
      rw [← h, C.rot_rot_rot]
    have hy₂ : C.rot y = C.glue (C.flip v') := by
      have h := C.next_glue_next (C.flip v') hkv'
      simp only [C.flip_flip] at h
      rw [hv', ← hfy, C.flip_flip] at h
      exact h
    refine ⟨y, ?_, ?_, ?_, ?_, ?_, Or.inr ?_, fun a a' => ?_⟩
    · rcases hx' with rfl | rfl
      exacts [Or.inr rfl, Or.inl rfl]
    · rw [hy, hS _ hg, C.flip_flip, hk]
    · rw [hy, isEndRim_flip, isEndRim_glue, isEndRim_flip]
      exact hr
    · rw [hy₂]
      exact ⟨_, hn, Setoid.symm' _ (Relation.EqvGen.rel _ _
        ⟨(C.kind_glue _).trans hkv', by rw [C.glue_glue, C.flip_flip]⟩)⟩
    · rw [hy₁]
      exact ⟨e, he, Relation.EqvGen.rel _ _ ⟨hkv, rfl⟩⟩
    · rw [hfy, C.kind_glue, C.glue_glue, C.flip_flip]
      exact ⟨hg, he⟩
    · have b₀ := hK.count_rot_pos he
      have b₁ := hK.count_rot_pos hn
      have e₁ : (⟨C.rot y, ⟨0, a⟩⟩ : Point P.count) =
          P.gluePoint (P.flipPoint ⟨v', ⟨0, b₁⟩⟩) :=
        by
          rw [gluePoint_flipPoint_first hkv' b₁ (hy₂ ▸ a)]
          exact Point.ext_val hy₂ rfl
      have e₂ : (⟨C.rot (C.rot (C.flip y)), ⟨0, a'⟩⟩ : Point P.count) =
          P.flipPoint (P.gluePoint ⟨v, ⟨0, b₀⟩⟩) :=
        by
          rw [flipPoint_gluePoint_first hkv b₀ (hy₁ ▸ a')]
          exact Point.ext_val hy₁ rfl
      rw [e₁, e₂, P.arc_gluePoint, P.flipPoint_flipPoint, ← harc b₀ b₁, P.arc_arc]

/-- The square at the rim after the edge that leaves the lakes. -/
theorem of_isEndRim_rot_rot {v : Fin C.size} (hv : IsEndVertical K v)
    (hr : IsEndRim K (C.rot (C.rot v))) :
    IsEndVertical K (C.rot (C.rot (C.flip (C.rot (C.rot v))))) ∧
      (C.rot (C.rot v) ∈ K ∨
        C.kind v = .glued ∧ C.flip (C.glue (C.flip (C.rot (C.rot v)))) ∈ K) ∧
      ∀ a a', P.arc ⟨v, ⟨0, a⟩⟩ =
        P.flipPoint ⟨C.rot (C.rot (C.flip (C.rot (C.rot v)))), ⟨0, a'⟩⟩ := by
  obtain ⟨y, hy, -, -, -, h₂, h₃, h₄⟩ := hK.exists_rimTop hS hr
  rcases hy with rfl | rfl
  · rw [kind_flip_rot_rot] at h₃
    refine ⟨h₂, h₃, fun a a' => ?_⟩
    have := h₄ (by rwa [C.rot_rot_rot]) a'
    rwa [show (⟨C.rot (C.rot (C.rot v)), ⟨0, _⟩⟩ : Point P.count) = ⟨v, ⟨0, a⟩⟩ from
      Point.ext_val (C.rot_rot_rot v) rfl] at this
  · rw [C.flip_flip, C.rot_rot_rot] at h₂
    exact absurd h₂ (hK.not_isEndVertical_rot hS hcap hs hv)

/-- The square at the rim before the edge that leaves the lakes. -/
theorem of_isEndRim_rot {w : Fin C.size} (hw : IsEndVertical K w) (hr : IsEndRim K (C.rot w)) :
    ∃ u, IsEndVertical K u ∧ IsEndRim K (C.rot (C.rot u)) ∧
      C.rot (C.rot (C.flip (C.rot (C.rot u)))) = w := by
  obtain ⟨y, hy, -, hyr, h₁, -, -, -⟩ := hK.exists_rimTop hS hr
  rcases hy with rfl | rfl
  · exact absurd h₁ (hK.not_isEndVertical_rot_rot hS hcap hs hw)
  · exact ⟨_, h₁, by rwa [C.rot_rot_rot], by
      rw [C.rot_rot_rot, C.flip_flip, C.rot_rot_rot]⟩

/-- Of the two sides at a rim in a glued region one is beside the lakes. -/
theorem exists_of_isEndRim_glued {v : Fin C.size} (hv : IsEndVertical K v)
    (hk : C.kind v = .glued) (hr : IsEndRim K (C.rot (C.rot v))) (a : 0 < P.count v) :
    P.IsEndPoint K ⟨v, ⟨0, a⟩⟩ ∨ P.IsEndPoint K (P.gluePoint ⟨v, ⟨0, a⟩⟩) := by
  obtain ⟨-, h | ⟨-, h⟩, -⟩ := hK.of_isEndRim_rot_rot hS hcap hs hv hr
  · refine Or.inl ⟨_, h, ?_, Or.inl (Point.ext_val (C.rot_rot_rot v).symm rfl)⟩
    rwa [C.rot_rot_rot]
  · have hσ : C.rot (C.next (C.flip (C.glue (C.flip (C.rot (C.rot v)))))) =
        C.flip (C.glue v) := by
      rw [next_flip, ← rot_flip_glue_of_glued hk, C.rot_rot_rot]
    have a' : 0 < P.count (C.flip (C.glue v)) := by rwa [P.count_flip, P.count_glue]
    refine Or.inr ⟨_, hK.next_mem _ h, by rwa [hσ], Or.inr ?_⟩
    rw [← P.flipPoint_flipPoint (P.gluePoint _), flipPoint_gluePoint_first hk a a']
    exact congrArg P.flipPoint (Point.ext_val hσ.symm rfl)

end IsEndLakes

namespace IsEndSplit

variable {W : Point P.count → Prop} (hW : P.IsEndSplit K W)
include hW

/-- Off the nearest points a split holds whole points of the surface. -/
theorem iff_of_not_isVerticalPoint {p q : Point P.count} (hp : ¬ P.IsVerticalPoint K p)
    (h : circleSetoid P.flipPoint P.gluePoint p q) : W p ↔ W q := by
  induction h with
  | rel x y hxy =>
    rcases hxy with rfl | rfl
    · exact (hW.flip x).symm
    · refine ⟨fun hx => by_contra fun hy => ?_, fun hy => by_contra fun hx => ?_⟩
      · exact hp ((IsEndLakes.isVerticalPoint_gluePoint x).1
          (IsEndLakes.isVerticalPoint_of_isEndPoint (hW.glue x hx hy)))
      · have := hW.glue _ hy (by rwa [P.gluePoint_gluePoint])
        rw [P.gluePoint_gluePoint] at this
        exact hp (IsEndLakes.isVerticalPoint_of_isEndPoint this)
  | refl => exact Iff.rfl
  | symm x y hxy ih =>
    exact (ih fun hx => hp ((IsEndLakes.isVerticalPoint_congr hxy).1 hx)).symm
  | trans x y z hxy _ ih ih' =>
    exact (ih hp).trans (ih' fun hy => hp ((IsEndLakes.isVerticalPoint_congr hxy).2 hy))

/-- The complement of a split ends at sides beside the lakes. -/
theorem isEndPoint_of_isFrontier {p : Point P.count}
    (hp : P.IsFrontier (fun q => ¬ W q) p) : P.IsEndPoint K p := by
  have h := hW.glue (P.gluePoint p) (not_not.1 hp.2) (by rw [P.gluePoint_gluePoint]; exact hp.1)
  rwa [P.gluePoint_gluePoint] at h

/-- The complement of a split has its frontier beside the lakes. -/
theorem isEndSide_of_isFrontier {s : Point P.count → Bool} {b : Bool} (hK : P.IsEndLakes s b K)
    {p : Point P.count} (hp : P.IsFrontier (fun q => ¬ W q) p) : P.IsEndSide K p := by
  have hk := hp.kind_eq
  obtain ⟨e, he, a, rfl | rfl⟩ := hW.isEndPoint_of_isFrontier hp
  · exact ⟨e, he, (kind_rot e).symm.trans hk, a, Or.inl rfl⟩
  · have he' := hK.flip_rot_rot_mem he
    have a₀ := hK.count_rot_pos he'
    have hn : C.next (C.flip (C.rot (C.rot e))) = e := next_flip_rot_rot e
    have h := (hK.isEndLake _ he').arc_eq _ (Perm.SameCycle.refl _ _) a₀ (hn.symm ▸ a)
    rw [show (⟨C.rot (C.next (C.flip (C.rot (C.rot e)))), ⟨0, hn.symm ▸ a⟩⟩ : Point P.count) =
      ⟨C.rot e, ⟨0, a⟩⟩ from Point.ext_val (congrArg C.rot hn) rfl] at h
    refine ⟨_, he', ?_, a₀, Or.inr h.symm⟩
    rw [C.flip_flip, kind_rot]
    rwa [fst_flipPoint] at hk

variable {s : Point P.count → Bool} {b : Bool} (hK : P.IsEndLakes s b K)
  (hS : C.HasSteadyBridges) (hcap : C.HasSeparateCaps) (hs : P.IsCoorientation s)
include hK hS hcap hs

/-- Where a split ends across a glued region at an edge leaving the lakes, the edge before it
there is a rim. -/
theorem isEndRim_of_not_iff {v : Fin C.size} (hv : IsEndVertical K v) (hk : C.kind v = .glued)
    (a : 0 < P.count v) (h : ¬ (W ⟨v, ⟨0, a⟩⟩ ↔ W (P.gluePoint ⟨v, ⟨0, a⟩⟩))) :
    IsEndRim K (C.rot (C.rot v)) := by
  set p : Point P.count := ⟨v, ⟨0, a⟩⟩
  have hsp : s p = b := hK.sign_first hS hcap hs rfl hv
  have hsg : ¬ s (P.gluePoint p) = b := by
    rw [hs.glue p hk, hsp]
    simp
  by_cases hp : W p
  · have hg : ¬ W (P.gluePoint p) := fun e => h (iff_of_true hp e)
    obtain ⟨e, he, a₀, e₀ | e₀⟩ := hW.glue p hp hg
    · exact absurd (e₀ ▸ hK.sign_eq e he a₀) hsg
    · have hd : C.glue v = C.flip (C.rot e) := by
        have := congrArg Sigma.fst e₀
        rwa [fst_gluePoint, fst_flipPoint] at this
      have h₁ : C.glue (C.flip (C.rot (C.rot v))) = C.rot (C.rot e) := by
        rw [← rot_flip_glue_of_glued hk, hd, C.flip_flip]
      rw [← isEndRim_flip, ← isEndRim_glue, h₁]
      exact ⟨_, hK.flip_rot_rot_mem he, by
        have := circleSetoid_left C.flip C.glue (C.flip (C.rot (C.rot e)))
        rwa [C.flip_flip] at this⟩
  · have hg : W (P.gluePoint p) := by_contra fun e => h (iff_of_false hp e)
    have := hW.glue _ hg (by rwa [P.gluePoint_gluePoint])
    rw [P.gluePoint_gluePoint] at this
    obtain ⟨e, he, a₀, e₀ | e₀⟩ := this
    · refine ⟨e, he, ?_⟩
      rw [show v = C.rot e from congrArg Sigma.fst e₀, C.rot_rot_rot]
    · have hd : s p = !b := by rw [e₀, hs.flip, hK.sign_eq e he a₀]
      rw [hsp] at hd
      cases b <;> cases hd

end IsEndSplit

end NormalSurfaces.Knottedness.PatternedComplex.Pattern
