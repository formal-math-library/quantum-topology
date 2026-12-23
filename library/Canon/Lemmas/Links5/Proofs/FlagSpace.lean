/-
The space glued from simplices, one for each flag of a cell complex.
-/
import Mathlib.Analysis.Convex.StdSimplex
import Mathlib.Logic.Relation

/-!
# The space of a complex of flags

A cell complex of dimension `n` is recorded by its flags, the chains of cells of the dimensions
`0`, …, `n`, and by the permutations `s i` that change the `i`-dimensional cell of a flag and keep
the others; a flag is fixed by `s i` where there is no other such cell. The space of the complex
has one `n`-simplex for each flag, whose vertex `i` is the centre of the `i`-dimensional cell. The
simplices of `x` and of `s i x` are glued along the faces opposite to the vertex `i`.

## Main definitions

* `Links5.SharesCells`: two flags with the same cells of certain dimensions.
* `Links5.FlagSpace`, `Links5.FlagSpace.point`: the space and its points.
* `Links5.FlagSpace.lift`: functions given on the simplices.
* `Links5.FlagSpace.star`: the points near a point.
* `Links5.FlagSpace.glueMap`: the map onto a space with more gluings.
* `Links5.FlagSpace.map`: maps of flags.

## Main results

* `Links5.FlagSpace.point_eq_point_iff`: when two points of simplices are glued.
* `Links5.FlagSpace.instT2Space`, `Links5.FlagSpace.instCompactSpace`.
-/

open Set Topology Relation

namespace Links5

variable {X Y : Type*} {n : ℕ}

/-- Two flags are joined by changes of cells of dimensions at which `w` vanishes. -/
def SharesCells (s : Fin (n + 1) → Equiv.Perm X) (w : Fin (n + 1) → ℝ) : X → X → Prop :=
  EqvGen fun x y => ∃ i, w i = 0 ∧ s i x = y

namespace SharesCells

variable {s : Fin (n + 1) → Equiv.Perm X} {w w' : Fin (n + 1) → ℝ} {x y z : X}

/-- A flag shares all cells with itself. -/
theorem refl (x : X) : SharesCells s w x x := EqvGen.refl x

/-- Sharing cells is symmetric. -/
theorem symm (h : SharesCells s w x y) : SharesCells s w y x := EqvGen.symm _ _ h

/-- Sharing cells is transitive. -/
theorem trans (h : SharesCells s w x y) (h' : SharesCells s w y z) : SharesCells s w x z :=
  EqvGen.trans _ _ _ h h'

/-- A flag and the one with another cell of a dimension at which `w` vanishes. -/
theorem step {i : Fin (n + 1)} (hi : w i = 0) (x : X) : SharesCells s w x (s i x) :=
  EqvGen.rel _ _ ⟨i, hi, rfl⟩

/-- Where more weights vanish more flags are joined. -/
theorem mono (hw : ∀ i, w i = 0 → w' i = 0) (h : SharesCells s w x y) : SharesCells s w' x y :=
  EqvGen.mono (fun _ _ ⟨i, hi, e⟩ => ⟨i, hw i hi, e⟩) _ _ h

/-- A function of flags that the changes do not alter has one value. -/
theorem apply_eq {β : Type*} {f : X → β} (h : SharesCells s w x y)
    (hf : ∀ i, w i = 0 → ∀ x, f (s i x) = f x) : f x = f y := by
  induction h with
  | rel x y h =>
    obtain ⟨i, hi, rfl⟩ := h
    exact (hf i hi x).symm
  | refl x => rfl
  | symm x y _ ih => exact ih.symm
  | trans x y z _ _ ih ih' => exact ih.trans ih'

/-- Flags that share all cells are equal. -/
theorem eq_of_forall_ne (h : SharesCells s w x y) (hw : ∀ i, w i ≠ 0) : x = y :=
  h.apply_eq (f := id) fun i hi => absurd hi (hw i)

/-- Flags that share all cells except those of one dimension. -/
theorem eq_or_eq_of_forall_ne (h : SharesCells s w x y) {i : Fin (n + 1)}
    (hi : ∀ x, s i (s i x) = x) (hw : ∀ j, j ≠ i → w j ≠ 0) : y = x ∨ y = s i x := by
  have e := h.apply_eq (f := fun x => ({x, s i x} : Set X)) fun j hj x => by
    obtain rfl : j = i := not_not.1 fun hne => hw j hne hj
    rw [hi, pair_comm]
  have : y ∈ ({x, s i x} : Set X) := e ▸ mem_insert y _
  simpa using this

/-- A map of flags that commutes with the changes keeps the shared cells. -/
theorem map {t : Fin (n + 1) → Equiv.Perm Y} {f : X → Y} (hf : ∀ i x, f (s i x) = t i (f x))
    (h : SharesCells s w x y) : SharesCells t w (f x) (f y) := by
  induction h with
  | rel x y h =>
    obtain ⟨i, hi, rfl⟩ := h
    rw [hf]
    exact step hi _
  | refl x => exact refl _
  | symm x y _ ih => exact ih.symm
  | trans x y z _ _ ih ih' => exact ih.trans ih'

end SharesCells

/-- The gluing of the simplices of the flags. -/
def flagSetoid (s : Fin (n + 1) → Equiv.Perm X) :
    Setoid (Σ _ : X, stdSimplex ℝ (Fin (n + 1))) where
  r a b := a.2 = b.2 ∧ SharesCells s a.2.1 a.1 b.1
  iseqv :=
    { refl := fun _ => ⟨rfl, .refl _⟩
      symm := fun ⟨h, h'⟩ => ⟨h.symm, h ▸ h'.symm⟩
      trans := fun ⟨h, h'⟩ ⟨k, k'⟩ => ⟨h.trans k, h'.trans (h ▸ k')⟩ }

/-- The space of a complex of flags: a simplex for each flag, glued along the faces of shared
cells. -/
def FlagSpace (s : Fin (n + 1) → Equiv.Perm X) : Type _ :=
  Quotient (flagSetoid s)

namespace FlagSpace

variable (s : Fin (n + 1) → Equiv.Perm X) (t : Fin (n + 1) → Equiv.Perm Y)
  {s' : Fin (n + 1) → Equiv.Perm X}

/-- The space is a quotient of the sum of the simplices. -/
instance : TopologicalSpace (FlagSpace s) :=
  inferInstanceAs (TopologicalSpace (Quotient (flagSetoid s)))

/-- The point of the simplex of the flag `x` with the barycentric coordinates `z`. -/
def point (x : X) (z : stdSimplex ℝ (Fin (n + 1))) : FlagSpace s :=
  Quotient.mk (flagSetoid s) ⟨x, z⟩

variable {s t} {x y : X} {z z' : stdSimplex ℝ (Fin (n + 1))}

/-- Every point is a point of a simplex. -/
theorem exists_point (p : FlagSpace s) : ∃ x z, point s x z = p := by
  obtain ⟨⟨x, z⟩, rfl⟩ := Quotient.mk_surjective p
  exact ⟨x, z, rfl⟩

/-- Points of simplices are glued when they have the same coordinates and their flags share the
cells at which these do not vanish. -/
theorem point_eq_point_iff : point s x z = point s y z' ↔ z = z' ∧ SharesCells s z.1 x y :=
  Quotient.eq (r := flagSetoid s)

/-- The face opposite to the vertex `i` is shared by the simplices of `x` and `s i x`. -/
theorem point_step {i : Fin (n + 1)} (hi : z.1 i = 0) (x : X) : point s (s i x) z = point s x z :=
  (point_eq_point_iff.2 ⟨rfl, SharesCells.step hi x⟩).symm

/-- A set is open when it is open in every simplex. -/
theorem isOpen_iff {U : Set (FlagSpace s)} : IsOpen U ↔ ∀ x, IsOpen {z | point s x z ∈ U} :=
  isOpen_coinduced.trans isOpen_sigma_iff

/-- A function is continuous when it is continuous on every simplex. -/
theorem continuous_iff {T : Type*} [TopologicalSpace T] {f : FlagSpace s → T} :
    Continuous f ↔ ∀ x, Continuous fun z => f (point s x z) := by
  rw [continuous_def]
  simp only [continuous_def]
  exact ⟨fun h x U hU => isOpen_iff.1 (h U hU) x, fun h U hU => isOpen_iff.2 fun x => h x U hU⟩

/-- The simplex of a flag is a continuous image of the standard simplex. -/
theorem continuous_point (x : X) : Continuous (point s x) :=
  continuous_iff.1 continuous_id x

/-- The function given by functions on the simplices that agree on shared faces. -/
def lift {T : Type*} {F : X → stdSimplex ℝ (Fin (n + 1)) → T}
    (hF : ∀ i x z, z.1 i = 0 → F (s i x) z = F x z) : FlagSpace s → T :=
  Quotient.lift (fun a => F a.1 a.2) fun ⟨x, z⟩ ⟨y, z'⟩ ⟨(e : z = z'), h⟩ => by
    subst e
    exact h.apply_eq (f := fun x => F x z) fun i hi x => hF i x z hi

/-- The function given by functions on the simplices, on a simplex. -/
@[simp]
theorem lift_point {T : Type*} {F : X → stdSimplex ℝ (Fin (n + 1)) → T}
    (hF : ∀ i x z, z.1 i = 0 → F (s i x) z = F x z) (x : X) (z : stdSimplex ℝ (Fin (n + 1))) :
    lift hF (point s x z) = F x z := rfl

/-- The barycentric coordinates of a point, the same in all simplices that contain it. -/
def coord : FlagSpace s → stdSimplex ℝ (Fin (n + 1)) :=
  Quotient.lift Sigma.snd fun _ _ h => h.1

/-- The coordinates of a point of a simplex. -/
@[simp]
theorem coord_point (x : X) (z : stdSimplex ℝ (Fin (n + 1))) : coord (point s x z) = z := rfl

/-- The coordinates are continuous. -/
theorem continuous_coord : Continuous (coord (s := s)) :=
  continuous_iff.2 fun _ => continuous_id

/-- Finitely many simplices have a compact union. -/
instance instCompactSpace [Finite X] : CompactSpace (FlagSpace s) :=
  inferInstanceAs (CompactSpace (Quotient (flagSetoid s)))

/-- The points near the points of the simplex of `x` at which exactly the weights of `w` do not
vanish: those of the simplices that share the cells there, with positive weights there. -/
def star (s : Fin (n + 1) → Equiv.Perm X) (w : Fin (n + 1) → ℝ) (x : X) : Set (FlagSpace s) :=
  {p | ∃ y, p = point s y (coord p) ∧ SharesCells s w x y ∧ ∀ i, w i ≠ 0 → (coord p).1 i ≠ 0}

/-- The points of a simplex in a star. -/
theorem point_mem_star_iff {w : Fin (n + 1) → ℝ} :
    point s y z ∈ star s w x ↔ SharesCells s w x y ∧ ∀ i, w i ≠ 0 → z.1 i ≠ 0 := by
  constructor
  · rintro ⟨y', h, h', hz⟩
    refine ⟨h'.trans ((point_eq_point_iff.1 h).2.symm.mono fun i hi => ?_), hz⟩
    by_contra hne
    exact hz i hne hi
  · rintro ⟨h, hz⟩
    exact ⟨y, rfl, h, hz⟩

/-- Stars are open. -/
theorem isOpen_star (w : Fin (n + 1) → ℝ) (x : X) : IsOpen (star s w x) := by
  refine isOpen_iff.2 fun y => ?_
  simp only [point_mem_star_iff]
  by_cases h : SharesCells s w x y
  · simp only [h, true_and, ofPred_forall]
    refine isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun _ => ?_
    exact isOpen_ne_fun ((continuous_apply i).comp continuous_subtype_val) continuous_const
  · simp [h]

/-- A point is in its star. -/
theorem point_mem_star (x : X) (z : stdSimplex ℝ (Fin (n + 1))) : point s x z ∈ star s z.1 x :=
  point_mem_star_iff.2 ⟨.refl _, fun _ => id⟩

/-- The space is Hausdorff. -/
instance instT2Space : T2Space (FlagSpace s) where
  t2 p q hne := by
    by_cases hz : coord p = coord q
    · obtain ⟨x, z, rfl⟩ := exists_point p
      obtain ⟨y, z', rfl⟩ := exists_point q
      obtain rfl : z = z' := hz
      refine ⟨_, _, isOpen_star z.1 x, isOpen_star z.1 y, point_mem_star x z, point_mem_star y z,
        disjoint_left.2 fun p hp hp' => hne ?_⟩
      obtain ⟨x', z', rfl⟩ := exists_point p
      exact point_eq_point_iff.2
        ⟨rfl, (point_mem_star_iff.1 hp).1.trans (point_mem_star_iff.1 hp').1.symm⟩
    · obtain ⟨U, V, hU, hV, hp, hq, hd⟩ := t2_separation hz
      exact ⟨_, _, hU.preimage continuous_coord, hV.preimage continuous_coord, hp, hq,
        hd.preimage coord⟩

/-- The map onto a space in which more faces are glued. -/
def glueMap (h : ∀ i x, s i x = x ∨ s i x = s' i x) : C(FlagSpace s, FlagSpace s') where
  toFun := lift (F := point s') fun i x z hi => by
    obtain h | h := h i x <;> rw [h]
    exact point_step hi x
  continuous_toFun := continuous_iff.2 continuous_point

/-- The map of spaces of a map of flags that commutes with the changes of cells. -/
def map (f : X → Y) (hf : ∀ i x, f (s i x) = t i (f x)) : FlagSpace s → FlagSpace t :=
  Quotient.lift (fun a => point t (f a.1) a.2) fun _ _ h =>
    point_eq_point_iff.2 ⟨h.1, h.2.map hf⟩

/-- The map of spaces on the points of a simplex. -/
@[simp]
theorem map_point (f : X → Y) (hf : ∀ i x, f (s i x) = t i (f x)) (x : X)
    (z : stdSimplex ℝ (Fin (n + 1))) : map f hf (point s x z) = point t (f x) z := rfl

/-- Maps of flags give continuous maps. -/
theorem continuous_map (f : X → Y) (hf : ∀ i x, f (s i x) = t i (f x)) : Continuous (map f hf) :=
  continuous_iff.2 fun x => continuous_point (f x)

end FlagSpace

end Links5
