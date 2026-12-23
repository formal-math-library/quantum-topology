import Canon.Lemmas.StrandChord.Lifts
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.BigOperators

/-!
# Liftings as choices of strands

A set of chords over a raw chord set `T` moves every end point of `T` to a strand over its own
strand. So the liftings of a diagram along a map of strands are the choices of such a strand for
every end point.

* `StrandChord.Diagram.moveEnds`: the chords of `T`, with every end point on its chosen strand.
* `StrandChord.Diagram.lifts_eq_map_choice`: the liftings of a diagram, listed by the choices.
* `StrandChord.Diagram.card_lifts`: their number is the product, over the end points, of the
  numbers of strands over the strand of the end point.
-/

namespace StrandChord

namespace Diagram

variable {ι κ : Type*} [DecidableEq ι] [DecidableEq κ]

/-- The chords of `T`, with every end point moved to the strand that `g` chooses for it; heights
are kept. -/
def moveEnds (T : Finset (Sym2 (ι × ℕ))) (g : {x // x ∈ Raw.points T} → κ) :
    Finset (Sym2 (κ × ℕ)) :=
  T.attach.image fun c =>
    (c.1.attachWith fun _ hx => Raw.mem_points.mpr ⟨c.1, c.2, hx⟩).map fun x => (g x, x.1.2)

/-- A chord is one of the moved chords when it is the image of a chord of `T`. -/
theorem mem_moveEnds {T : Finset (Sym2 (ι × ℕ))} {g : {x // x ∈ Raw.points T} → κ}
    {c : Sym2 (κ × ℕ)} :
    c ∈ moveEnds T g ↔ ∃ x y : {x // x ∈ Raw.points T}, s(x.1, y.1) ∈ T ∧
      s((g x, x.1.2), (g y, y.1.2)) = c := by
  unfold moveEnds
  rw [Finset.mem_image]
  constructor
  · rintro ⟨⟨d, hd⟩, -, h⟩
    induction d using Sym2.ind with
    | _ x y =>
      exact ⟨⟨x, Raw.mem_points.mpr ⟨_, hd, Sym2.mem_mk_left x y⟩⟩,
        ⟨y, Raw.mem_points.mpr ⟨_, hd, Sym2.mem_mk_right x y⟩⟩, hd, h⟩
  · rintro ⟨x, y, hd, h⟩
    exact ⟨⟨_, hd⟩, Finset.mem_attach _ _, h⟩

/-- The end points of the moved chords are the moved end points. -/
theorem mem_points_moveEnds {T : Finset (Sym2 (ι × ℕ))} {g : {x // x ∈ Raw.points T} → κ}
    {z : κ × ℕ} :
    z ∈ Raw.points (moveEnds T g) ↔ ∃ x : {x // x ∈ Raw.points T}, (g x, x.1.2) = z := by
  rw [Raw.mem_points]
  constructor
  · rintro ⟨c, hc, hz⟩
    obtain ⟨x, y, -, rfl⟩ := mem_moveEnds.mp hc
    rcases Sym2.mem_iff.mp hz with h | h
    · exact ⟨x, h.symm⟩
    · exact ⟨y, h.symm⟩
  · rintro ⟨x, rfl⟩
    obtain ⟨c, hc, hx⟩ := Raw.mem_points.mp x.2
    obtain ⟨y, rfl⟩ := hx
    exact ⟨_, mem_moveEnds.mpr ⟨x, ⟨y, Raw.mem_points.mpr ⟨_, hc, Sym2.mem_mk_right x.1 y⟩⟩, hc,
      rfl⟩, Sym2.mem_mk_left _ _⟩

section Choice

variable (f : κ → Option ι) {T : Finset (Sym2 (ι × ℕ))} {g : {x // x ∈ Raw.points T} → κ}

omit [DecidableEq κ] in
/-- A moved end point lies over the end point from which it comes. -/
theorem map_moved (hg : ∀ x, f (g x) = some x.1.1) (x : {x // x ∈ Raw.points T}) :
    Prod.map f id (g x, x.1.2) = Prod.map some id x.1 :=
  Prod.ext (hg x) rfl

/-- When every end point is moved to a strand over its own, the moved chords lie over `T`. -/
theorem moveEnds_mem_rawLifts [Fintype κ] (hg : ∀ x, f (g x) = some x.1.1) :
    moveEnds T g ∈ rawLifts f T := by
  have himage : (moveEnds T g).image (Sym2.map (Prod.map f id)) =
      T.image (Sym2.map (Prod.map some id)) := by
    ext c
    simp only [Finset.mem_image]
    constructor
    · rintro ⟨d, hd, rfl⟩
      obtain ⟨x, y, hxy, rfl⟩ := mem_moveEnds.mp hd
      refine ⟨_, hxy, ?_⟩
      rw [Sym2.map_mk, Sym2.map_mk, map_moved f hg, map_moved f hg]
    · rintro ⟨d, hd, rfl⟩
      induction d using Sym2.ind with
      | _ x y =>
        have hx : x ∈ Raw.points T := Raw.mem_points.mpr ⟨_, hd, Sym2.mem_mk_left x y⟩
        have hy : y ∈ Raw.points T := Raw.mem_points.mpr ⟨_, hd, Sym2.mem_mk_right x y⟩
        refine ⟨_, mem_moveEnds.mpr ⟨⟨x, hx⟩, ⟨y, hy⟩, hd, rfl⟩, ?_⟩
        rw [Sym2.map_mk, Sym2.map_mk, map_moved f hg, map_moved f hg]
  refine (mem_rawLifts f).mpr ⟨le_antisymm ?_ ?_, himage⟩
  · exact Finset.card_image_le.trans_eq Finset.card_attach
  · rw [← Finset.card_image_of_injective T map_some_id_injective, ← himage]
    exact Finset.card_image_le

/-- The moved chords determine the choice of strands. -/
theorem eq_of_moveEnds_eq {g' : {x // x ∈ Raw.points T} → κ} (hg : ∀ x, f (g x) = some x.1.1)
    (hg' : ∀ x, f (g' x) = some x.1.1) (h : moveEnds T g = moveEnds T g') : g = g' := by
  funext x
  have hx : (g x, x.1.2) ∈ Raw.points (moveEnds T g') := h ▸ mem_points_moveEnds.mpr ⟨x, rfl⟩
  obtain ⟨y, hy⟩ := mem_points_moveEnds.mp hx
  have hyx : y = x := Subtype.ext (some_id_injective
    ((map_moved f hg' y).symm.trans ((congrArg _ hy).trans (map_moved f hg x))))
  subst hyx
  exact (congrArg Prod.fst hy).symm

variable [Fintype κ]

/-- Every set of chords over a valid raw chord set comes from a choice of strands for its end
points. -/
theorem exists_moveEnds_eq (hT : Raw.IsValid T) {S : Finset (Sym2 (κ × ℕ))}
    (hS : S ∈ rawLifts f T) :
    ∃ g : {x // x ∈ Raw.points T} → κ, (∀ x, f (g x) = some x.1.1) ∧ moveEnds T g = S := by
  have hex : ∀ x : {x // x ∈ Raw.points T}, ∃ z ∈ Raw.points S,
      Prod.map f id z = Prod.map some id x.1 := by
    rintro ⟨x, hx⟩
    obtain ⟨d, hd, hxd⟩ := Raw.mem_points.mp hx
    obtain ⟨c, hc, hcd⟩ := exists_over_of_mem f hS hd
    obtain ⟨z, hz, hzx⟩ := Sym2.mem_map.mp (hcd ▸ Sym2.mem_map.mpr ⟨x, hxd, rfl⟩)
    exact ⟨z, Raw.mem_points.mpr ⟨c, hc, hz⟩, hzx⟩
  choose z hz hzx using hex
  have hg : ∀ x, f (z x).1 = some x.1.1 := fun x => congrArg Prod.fst (hzx x)
  have hpt : ∀ x : {x // x ∈ Raw.points T}, ∀ u ∈ Raw.points S,
      Prod.map some id x.1 = Prod.map f id u → ((z x).1, x.1.2) = u := fun x u hu hux =>
    (Prod.ext rfl (congrArg Prod.snd (hzx x)).symm : ((z x).1, x.1.2) = z x).trans
      (injOn_points_of_mem_rawLifts f hT hS (hz x) hu ((hzx x).trans hux))
  refine ⟨fun x => (z x).1, hg, (Finset.eq_of_subset_of_card_le (fun c hc => ?_) ?_).symm⟩
  · obtain ⟨d, hd, hdc⟩ := exists_of_mem_rawLifts f hS hc
    induction c using Sym2.ind with
    | _ u v =>
      induction d using Sym2.ind with
      | _ x y =>
        have hx : x ∈ Raw.points T := Raw.mem_points.mpr ⟨_, hd, Sym2.mem_mk_left x y⟩
        have hy : y ∈ Raw.points T := Raw.mem_points.mpr ⟨_, hd, Sym2.mem_mk_right x y⟩
        have hu : u ∈ Raw.points S := Raw.mem_points.mpr ⟨_, hc, Sym2.mem_mk_left u v⟩
        have hv : v ∈ Raw.points S := Raw.mem_points.mpr ⟨_, hc, Sym2.mem_mk_right u v⟩
        refine mem_moveEnds.mpr ⟨⟨x, hx⟩, ⟨y, hy⟩, hd, ?_⟩
        rw [Sym2.map_mk, Sym2.map_mk, Sym2.eq_iff] at hdc
        rw [Sym2.eq_iff]
        rcases hdc with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Or.inl ⟨hpt ⟨x, hx⟩ u hu h1, hpt ⟨y, hy⟩ v hv h2⟩
        · exact Or.inr ⟨hpt ⟨x, hx⟩ v hv h1, hpt ⟨y, hy⟩ u hu h2⟩
  · rw [((mem_rawLifts f).mp (moveEnds_mem_rawLifts f hg)).1, ((mem_rawLifts f).mp hS).1]

/-- The sets of chords over a valid raw chord set are given by the choices, for every end point,
of a strand over its strand. -/
theorem rawLifts_eq_image (hT : Raw.IsValid T) :
    rawLifts f T = (Finset.univ : Finset
      {g : {x // x ∈ Raw.points T} → κ // ∀ x, f (g x) = some x.1.1}).image
        fun g => moveEnds T g.1 := by
  ext S
  rw [Finset.mem_image]
  constructor
  · intro hS
    obtain ⟨g, hg, h⟩ := exists_moveEnds_eq f hT hS
    exact ⟨⟨g, hg⟩, Finset.mem_univ _, h⟩
  · rintro ⟨g, -, rfl⟩
    exact moveEnds_mem_rawLifts f g.2

/-- The liftings of a diagram along a map of strands are the diagrams obtained by moving every
end point to a strand over its own, one for every choice of these strands. -/
theorem lifts_eq_map_choice (D : Diagram ι) :
    lifts f D = (Finset.univ : Finset
      {g : {x // x ∈ Raw.points D.chords} → κ // ∀ x, f (g x) = some x.1.1}).val.map
        fun g => ofRaw (moveEnds D.chords g.1) := by
  unfold lifts
  rw [rawLifts_eq_image f D.isValid_chords, Finset.image_val_of_injOn
    fun g _ g' _ h => Subtype.ext (eq_of_moveEnds_eq f g.2 g'.2 h), Multiset.map_map]
  rfl

/-- The number of liftings of a diagram is the product, over its end points, of the numbers of
strands over the strand of the end point. -/
theorem card_lifts (D : Diagram ι) :
    (lifts f D).card =
      ∏ x ∈ Raw.points D.chords, (Finset.univ.filter fun a => f a = some x.1).card := by
  rw [lifts_eq_map_choice, Multiset.card_map, Finset.card_val, Finset.card_univ,
    ← Finset.prod_coe_sort, Fintype.card_congr (Equiv.subtypePiEquivPi (p := fun
      (x : {x // x ∈ Raw.points D.chords}) a => f a = some x.1.1)), Fintype.card_pi]
  exact Finset.prod_congr rfl fun x _ => Fintype.card_subtype _

end Choice

end Diagram

end StrandChord
