import Canon.Lemmas.NormalSurfaces.Surface.PolygonEuler
import Canon.Published2.PolygonalPresentation.Cells

/-!
# The cells of a union of polygons

The proofs present a given space by polygons whose sides are glued in pairs, and give a union of
some of the polygons the structure of a cell complex. The official notion is the cell complex that
is glued from the polygons. The maps of the polygons carry this space onto the union, and the
characteristic maps of the proofs are the official ones followed by this map. Only corners can have
the same image: the official space is the union of the polygons unless corners meet that no glued
sides join.

## Main definitions and results

* `Published3.Links.PolygonCells.presentation`: the official polygonal presentation.
* `Published3.Links.PolygonCells.toSpace`: the map from the official space onto the union.
* `Published3.Links.PolygonCells.carrierMap_cell`: the characteristic maps correspond.
* `Published3.Links.PolygonCells.surjective_cell`, `Published3.Links.PolygonCells.injective_cell`:
  the cells correspond, up to the vertices with the same image.
* `Published3.Links.PolygonCells.homeomorph`: if there are none, the two spaces are homeomorphic.
-/

open Metric Set Topology Surface NormalSurfaces Canon.CubeBall Published2.PolygonalPresentation

noncomputable section

namespace Published3.Links.PolygonCells

variable {X : Type} [TopologicalSpace X] {ι : Type} [Finite ι] (P : Surface.PolygonPresentation X ι)
  (κ : Set ι)

open Classical in
/-- The letter of a side is the one of the two glued sides that stands for their edge. It comes with
the direction in which the side runs through the edge. -/
def signedLetter (s : P.Side) : P.Side × Bool :=
  if s ∈ edgeSides P κ then (s, true) else (P.partner s, !P.flipped s)

/-- The official polygonal presentation of a union of polygons. -/
def presentation : Published2.PolygonalPresentation κ P.Side where
  word i := List.ofFn fun k => signedLetter P κ ⟨i, k⟩
  word_ne_nil i h := by
    have h1 := congrArg List.length h
    rw [List.length_ofFn, List.length_nil] at h1
    have := P.two_le i
    omega

variable {P κ}

/-- A side of the official presentation as a side of the given one. -/
def toSide (s : (presentation P κ).Side) : P.Side := ⟨s.1, s.2.cast List.length_ofFn⟩

/-- The letter of a side and its direction. -/
theorem label_eq (s : (presentation P κ).Side) : s.label = signedLetter P κ (toSide s) :=
  List.get_ofFn _ _

/-- The letter of a side of the polygons stands for an edge. -/
theorem signedLetter_mem {s : P.Side} (hs : s.1 ∈ κ) : (signedLetter P κ s).1 ∈ edgeSides P κ := by
  unfold signedLetter
  split_ifs with h
  · exact h
  · have h' : (P.partner s).1 ∈ κ ∧
        ¬ Finite.equivFin P.Side s < Finite.equivFin P.Side (P.partner s) := by
      by_contra h'
      exact h ⟨hs, fun hp => by_contra fun hn => h' ⟨hp, hn⟩⟩
    refine ⟨h'.1, fun _ => ?_⟩
    rw [P.partner_partner]
    exact lt_of_le_of_ne (not_lt.1 h'.2) ((Equiv.injective _).ne (P.partner_ne s))

/-- A side that stands for an edge is its own letter. -/
theorem signedLetter_of_mem {s : P.Side} (hs : s ∈ edgeSides P κ) :
    signedLetter P κ s = (s, true) :=
  if_pos hs

/-- A side that is run in the direction of its letter has the image of the letter. -/
theorem point_signedLetter (s : P.Side) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    P.point s (turnParam (!(signedLetter P κ s).2) t) = P.point (signedLetter P κ s).1 t := by
  unfold signedLetter
  split_ifs
  · rfl
  · change P.point s (turnParam (!!P.flipped s) t) = P.point (P.partner s) t
    rw [Bool.not_not, P.point_partner s (turnParam_mem_Icc.2 ht), turnParam_self]

/-- The map of a polygon at a point of a side that is run counterclockwise. -/
theorem map_point (s : (presentation P κ).Side) (t : ℝ) :
    P.map s.1 (s.point t).2 = P.point (toSide s) t := by
  rw [coe_point]
  exact congrArg (fun n => P.map s.1 (rim n _)) List.length_ofFn

/-- The map of a polygon at a point of a side that is run in the direction of its letter. -/
theorem map_along (s : (presentation P κ).Side) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    P.map s.1 (s.along t).2 = P.point s.label.1 t := by
  rw [coe_along, label_eq, ← point_signedLetter _ ht]
  exact congrArg (fun n => P.map s.1 (rim n _)) List.length_ofFn

variable (P κ) in
/-- The map from the official space to the given one that the maps of the polygons induce. -/
def toSpace : (presentation P κ).Realisation → X :=
  Quot.lift (fun x => P.map x.1 x.2) (by
    intro x y hxy
    obtain ⟨r, s, h, t, ht, rfl, rfl⟩ := glue_iff.1 hxy
    exact (map_along r ht).trans ((congrArg (P.point · t) h).trans (map_along s ht).symm))

/-- The map is continuous. -/
theorem continuous_toSpace : Continuous (toSpace P κ) :=
  continuous_quot_lift _ (continuous_sigma fun i =>
    (P.continuousOn i).comp_continuous continuous_subtype_val fun z => z.2)

/-- The map is onto the union of the polygons. -/
theorem range_toSpace : range (toSpace P κ) = carrier P κ := by
  refine Set.ext fun x => ⟨?_, ?_⟩
  · rintro ⟨⟨i, z⟩, rfl⟩
    exact ⟨i, i.2, z, z.2, rfl⟩
  · rintro ⟨i, hi, z, hz, rfl⟩
    exact ⟨Quot.mk _ ⟨⟨i, hi⟩, z, hz⟩, rfl⟩

/-- Of the two sides of an edge inside the union only one stands for the edge. -/
theorem partner_notMem {s : P.Side} (hs : s ∈ edgeSides P κ) : P.partner s ∉ edgeSides P κ :=
  fun h => (hs.2 h.1).asymm (by
    have := h.2
    rw [P.partner_partner] at this
    exact this hs.1)

/-- The letter of a side stands for an edge. -/
theorem letter_mem (s : (presentation P κ).Side) : s.label.1 ∈ edgeSides P κ :=
  label_eq s ▸ signedLetter_mem s.1.2

/-- Only corners can have the image of another point. -/
theorem eq_of_toSpace_eq {x y : (presentation P κ).Realisation}
    (h : toSpace P κ x = toSpace P κ y) (hx : ∀ v : (presentation P κ).CellIndex 0, x ≠ v.1) :
    x = y := by
  obtain ⟨⟨i, z⟩, rfl⟩ := Quot.exists_rep x
  obtain ⟨⟨j, w⟩, rfl⟩ := Quot.exists_rep y
  rcases (mem_closedBall_zero_iff.1 z.2).lt_or_eq with hz | hz
  · obtain ⟨h1, h2⟩ := P.interior_inj i z (mem_ball_zero_iff.2 hz) j w w.2 h.symm
    obtain rfl := Subtype.ext h1
    rw [Subtype.ext h2]
  rcases (mem_closedBall_zero_iff.1 w.2).lt_or_eq with hw | hw
  · obtain ⟨h1, h2⟩ := P.interior_inj j w (mem_ball_zero_iff.2 hw) i z z.2 h
    obtain rfl := Subtype.ext h1
    rw [Subtype.ext h2]
  obtain ⟨s, t, ht, hs⟩ := exists_along_eq (P := presentation P κ) (x := ⟨i, z⟩) hz
  obtain ⟨r, u, hu, hr⟩ := exists_along_eq (P := presentation P κ) (x := ⟨j, w⟩) hw
  rw [hs] at h hx ⊢
  rw [hr] at h ⊢
  replace h : P.point s.label.1 t = P.point r.label.1 u :=
    (map_along s ht).symm.trans (h.trans (map_along r hu))
  have hv : ∀ b : ℝ, b = 0 ∨ b = 1 → t ≠ b := by
    rintro b hb rfl
    obtain ⟨q, hq⟩ := exists_point_zero_eq s (t := if s.label.2 then t else 1 - t) (by
      rcases hb with rfl | rfl <;> split_ifs <;> simp)
    exact hx ⟨_, q, rfl⟩ (congrArg (Quot.mk _) hq)
  replace ht : t ∈ Ioo (0 : ℝ) 1 :=
    ⟨lt_of_le_of_ne ht.1 (hv 0 (.inl rfl)).symm, lt_of_le_of_ne ht.2 (hv 1 (.inr rfl))⟩
  rcases P.point_eq_point ht hu h.symm with ⟨h1, rfl⟩ | ⟨h1, -⟩
  · exact Quot.sound (glue_iff.2 ⟨s, r, h1.symm, u, hu, rfl, rfl⟩)
  · exact absurd (letter_mem r) (h1 ▸ partner_notMem (letter_mem s))

variable (P κ) in
/-- The cells of the official space as cells of the union of the polygons. -/
def cell : (n : ℕ) → (presentation P κ).CellIndex n → carrierCell P κ n
  | 0, v => ⟨toSpace P κ v.1, by
      obtain ⟨_, s, rfl⟩ := v
      exact ⟨toSide s, s.1.2, (map_point s 0).symm⟩⟩
  | 1, a => ⟨a.1, by
      obtain ⟨s, hs⟩ := a.2
      exact hs ▸ letter_mem s⟩
  | 2, i => i
  | _ + 3, e => e.elim

/-- **The characteristic maps** of the cells of a union of polygons are the official ones, followed
by the map onto the union. -/
theorem carrierMap_cell : ∀ (n : ℕ)
    (c : RelCWComplex.cell (univ : Set (presentation P κ).Realisation) n) {y : Fin n → ℝ}
    (_ : y ∈ closedBall 0 1),
    carrierMap P κ n (cell P κ n c) y = toSpace P κ (RelCWComplex.map n c y)
  | 0, _, _, _ => rfl
  | 1, a, y, hy => by
    refine Eq.trans ?_ (map_along _ (time_mem_Icc hy)).symm
    rw [a.2.choose_spec]
    rfl
  | 2, i, y, hy => (congrArg (toSpace P κ) (faceMap_eq hy)).symm
  | _ + 3, e, _, _ => e.elim

/-- Every side of the polygons is a side of the official presentation. -/
theorem exists_toSide_eq {s : P.Side} (hs : s.1 ∈ κ) :
    ∃ r : (presentation P κ).Side, toSide r = s :=
  ⟨⟨⟨s.1, hs⟩, s.2.cast List.length_ofFn.symm⟩, rfl⟩

/-- Every cell of the union comes from an official cell. -/
theorem surjective_cell : ∀ n, Function.Surjective (cell P κ n)
  | 0, ⟨_, s, hs, rfl⟩ => by
    obtain ⟨r, rfl⟩ := exists_toSide_eq hs
    exact ⟨⟨_, r, rfl⟩, Subtype.ext (map_point r 0)⟩
  | 1, e => by
    obtain ⟨r, hr⟩ := exists_toSide_eq e.2.1
    exact ⟨⟨e.1, r, by rw [label_eq, hr, signedLetter_of_mem e.2]⟩, rfl⟩
  | 2, i => ⟨i, rfl⟩
  | _ + 3, e => e.elim

/-- Different edges and faces of the official space are different in the union. -/
theorem injective_cell : ∀ n, n ≠ 0 → Function.Injective (cell P κ n)
  | 0, h => absurd rfl h
  | 1, _ => fun _ _ h => Subtype.ext (congrArg (fun e : edgeSides P κ => e.1) h)
  | 2, _ => fun _ _ h => h
  | _ + 3, _ => fun e => e.elim

/-- The map to the union is injective if and only if no two official vertices have one image. -/
theorem injective_toSpace_iff :
    Function.Injective (toSpace P κ) ↔ Function.Injective (cell P κ 0) := by
  refine ⟨fun h v w hvw => Subtype.ext (h (congrArg Subtype.val hvw)), fun h x y hxy => ?_⟩
  by_cases hx : ∀ v : (presentation P κ).CellIndex 0, x ≠ v.1
  · exact eq_of_toSpace_eq hxy hx
  by_cases hy : ∀ v : (presentation P κ).CellIndex 0, y ≠ v.1
  · exact (eq_of_toSpace_eq hxy.symm hy).symm
  push Not at hx hy
  obtain ⟨v, rfl⟩ := hx
  obtain ⟨w, rfl⟩ := hy
  exact congrArg Subtype.val (h (Subtype.ext hxy))

/-- In this case the official space is the union of the polygons. -/
def homeomorph [T2Space X] (h : Function.Injective (cell P κ 0)) :
    (presentation P κ).Realisation ≃ₜ carrier P κ :=
  have : CompactSpace (presentation P κ).Realisation :=
    inferInstanceAs (CompactSpace (Quot (presentation P κ).Glue))
  Continuous.homeoOfEquivCompactToT2 (f := .ofBijective
      (fun x => ⟨toSpace P κ x, range_toSpace (P := P) (κ := κ) ▸ mem_range_self x⟩)
      ⟨fun _ _ h' => injective_toSpace_iff.2 h (congrArg Subtype.val h'), fun ⟨_, hx⟩ =>
        let ⟨y, hy⟩ := range_toSpace (P := P) (κ := κ) ▸ hx
        ⟨y, Subtype.ext hy⟩⟩)
    (continuous_toSpace.subtype_mk _)

end Published3.Links.PolygonCells
