/-
Regions on the four faces of the boundary of a tetrahedron.
-/
import Canon.Lemmas.NormalSurfaces.Pattern.Potential
import Canon.Lemmas.NormalSurfaces.Pattern.PotentialGluing

/-!
# Regions on the boundary of a tetrahedron

The boundary of a tetrahedron is four circles' discs, one for each face, any two along an edge
and any three at a vertex.  When the regions of the faces are joined along the edges, the
components of the two colours form a tree: every adjacency of two components separates.

Each face carries its own points in the cyclic order cut open; they are sent to common points of
the boundary, and two faces share the points of their edge.

## Main definitions

* `NormalSurfaces.FaceRegions`: the regions of the four faces, with the common points.
* `NormalSurfaces.FaceRegions.component`: the components on the boundary.

## Main results

* `NormalSurfaces.FaceRegions.exists_potential_of_jumps`: prescribed jumps at the neighbours.
* `NormalSurfaces.FaceRegions.exists_potential`: prescribed jumps between components.
* `NormalSurfaces.FaceRegions.exists_separation`: **every adjacency separates.**
-/

namespace NormalSurfaces

/-- Regions on the faces `ι` of the boundary of a cell, with their points among the points `P` of
the boundary: two faces share a chain of neighbours, and a fixed face has a point in common with
any two. -/
structure FaceRegions (ι P : Type*) (α : ι → Type*) [∀ a, LinearOrder (α a)] where
  /-- The point of the boundary. -/
  point : ∀ a, α a → P
  /-- A face meets a point once. -/
  point_injective : ∀ a, Function.Injective (point a)
  /-- The colour of a point. -/
  colour : P → Bool
  /-- The regions of a face. -/
  regions : ∀ a, Setoid (α a)
  /-- Neighbours on the boundary of a face. -/
  Adj : ∀ a, α a → α a → Prop
  /-- Nothing lies between neighbours. -/
  not_separates : ∀ a {x y}, Adj a x y → ∀ u v, ¬ Separates u v x y
  /-- The regions of a face are non-crossing. -/
  isRegionPair : ∀ a, IsRegionPair (fun x => colour (point a x)) (regions a)
  /-- Common points of two different faces are joined by neighbours common to both. -/
  joined : ∀ a b, a ≠ b → ∀ x x' y y', point a x = point b x' → point a y = point b y' →
    Relation.EqvGen (fun p q : α a => Adj a p q ∧
      ∃ p' q', point a p = point b p' ∧ point a q = point b q' ∧ Adj b p' q') x y
  /-- A face that meets any two faces in a common point. -/
  base : ι
  /-- The common point. -/
  exists_common : ∀ a b, ∃ x y z, point base x = point a y ∧ point base x = point b z

namespace FaceRegions

variable {ι P : Type*} {α : ι → Type*} [∀ a, LinearOrder (α a)] (F : FaceRegions ι P α)

/-- The components on the boundary: regions joined through common points. -/
def component : Setoid P :=
  Relation.EqvGen.setoid fun p q =>
    ∃ a x y, F.point a x = p ∧ F.point a y = q ∧ F.regions a x y

/-- A region lies in one component. -/
theorem component_of_regions {a : ι} {x y : α a} (h : F.regions a x y) :
    F.component (F.point a x) (F.point a y) :=
  Relation.EqvGen.rel _ _ ⟨a, x, y, rfl, rfl, h⟩

/-- **Prescribed jumps at the neighbours of the four faces**, equal for the neighbours of one
region pair in a face and for common neighbours of two faces, are the increments of one function
that is constant on every component. -/
theorem exists_potential_of_jumps [∀ a, Finite (α a)] (wt : ∀ a, α a → α a → ZMod 2)
    (hsymm : ∀ a x y, wt a x y = wt a y x)
    (hwt : ∀ a {x x' y}, F.regions a x x' → wt a x y = wt a x' y)
    (hedge : ∀ a b {x y x' y'}, F.point a x = F.point b x' → F.point a y = F.point b y' →
      F.Adj a x y → F.Adj b x' y' → ¬ F.regions a x y → wt a x y = wt b x' y') :
    ∃ φ : P → ZMod 2, (∀ p q, F.component p q → φ p = φ q) ∧
      ∀ a x y, F.Adj a x y → ¬ F.regions a x y →
        φ (F.point a x) + φ (F.point a y) = wt a x y := by
  classical
  choose f hf hj using fun a => (F.isRegionPair a).exists_potential_of_weight
    (Adj := F.Adj a) (fun {x y} h => F.not_separates a h) (wt a) (hsymm a)
    fun {x x' y} h => hwt a h
  have hd : ∀ a b, ∀ x x' y y', F.point a x = F.point b x' → F.point a y = F.point b y' →
      f a x - f a y = f b x' - f b y' := by
    intro a b x x' y y' hx hy
    rcases eq_or_ne a b with rfl | hab
    · rw [F.point_injective a hx, F.point_injective a hy]
    have key : ∀ p q : α a, Relation.EqvGen (fun p q : α a => F.Adj a p q ∧ ∃ p' q',
        F.point a p = F.point b p' ∧ F.point a q = F.point b q' ∧ F.Adj b p' q') p q →
        (p = q ∨ ((∃ p', F.point a p = F.point b p') ∧ ∃ q', F.point a q = F.point b q')) ∧
        ∀ p' q', F.point a p = F.point b p' → F.point a q = F.point b q' →
          f a p - f a q = f b p' - f b q' := by
      intro p q h
      induction h with
      | rel p q hpq =>
        obtain ⟨hA, p₀, q₀, hp₀, hq₀, hB⟩ := hpq
        refine ⟨Or.inr ⟨⟨p₀, hp₀⟩, q₀, hq₀⟩, fun p' q' hp hq => ?_⟩
        obtain rfl := F.point_injective b (hp₀.symm.trans hp)
        obtain rfl := F.point_injective b (hq₀.symm.trans hq)
        by_cases hr : F.regions a p q
        · have hr' : F.regions b p₀ q₀ := by
            refine (F.isRegionPair b).rel_of_not_separates ?_ (F.not_separates b hB)
            rw [← hp₀, ← hq₀]
            exact (F.isRegionPair a).colour_eq hr
          rw [hf a p q hr, hf b p₀ q₀ hr', sub_self, sub_self]
        · have hr' : ¬ F.regions b p₀ q₀ := by
            intro hr'
            refine hr ((F.isRegionPair a).rel_of_not_separates ?_ (F.not_separates a hA))
            rw [hp₀, hq₀]
            exact (F.isRegionPair b).colour_eq hr'
          rw [CharTwo.sub_eq_add, CharTwo.sub_eq_add, hj a p q hA hr, hj b p₀ q₀ hB hr',
            hedge a b hp₀ hq₀ hA hB hr]
      | refl p =>
        refine ⟨Or.inl rfl, fun p' q' hp hq => ?_⟩
        rw [F.point_injective b (hp.symm.trans hq), sub_self, sub_self]
      | symm p q _ ih =>
        refine ⟨ih.1.imp Eq.symm And.symm, fun p' q' hp hq => ?_⟩
        rw [← neg_sub, ih.2 q' p' hq hp, neg_sub]
      | trans p q r _ _ ih ih' =>
        refine ⟨?_, fun p' r' hp hr => ?_⟩
        · rcases ih.1 with rfl | h1
          · exact ih'.1
          · rcases ih'.1 with rfl | h2
            · exact Or.inr h1
            · exact Or.inr ⟨h1.1, h2.2⟩
        · obtain ⟨q', hq⟩ : ∃ q', F.point a q = F.point b q' := by
            rcases ih.1 with rfl | h1
            · exact ⟨p', hp⟩
            · exact h1.2
          rw [← sub_add_sub_cancel (f a p) (f a q), ih.2 p' q' hp hq, ih'.2 q' r' hq hr,
            sub_add_sub_cancel]
    exact (key x y (F.joined a b hab x x' y y' hx hy)).2 x' y' hx hy
  let val : ι → P → ZMod 2 := fun a => Function.extend (F.point a) (f a) 0
  have hval : ∀ a x, val a (F.point a x) = f a x := fun a x =>
    (F.point_injective a).extend_apply _ _ x
  obtain ⟨s, hs⟩ := exists_shift_eq_on_overlaps (fun a p => p ∈ Set.range (F.point a)) val F.base
    (by
      rintro a b _ _ ⟨x, rfl⟩ ⟨x', hx⟩ ⟨y, rfl⟩ ⟨y', hy⟩
      rw [hval, hval, ← hx, ← hy, hval, hval]
      exact hd a b x x' y y' hx.symm hy.symm)
    fun a b => by
      obtain ⟨x, y, z, hy, hz⟩ := F.exists_common a b
      exact ⟨_, ⟨x, rfl⟩, ⟨y, hy.symm⟩, ⟨z, hz.symm⟩⟩
  let φ : P → ZMod 2 := fun p =>
    if h : ∃ a, p ∈ Set.range (F.point a) then val h.choose p + s h.choose else 0
  have hφ : ∀ a x, φ (F.point a x) = f a x + s a := by
    intro a x
    have h : ∃ b, F.point a x ∈ Set.range (F.point b) := ⟨a, x, rfl⟩
    simp only [φ, dif_pos h]
    rw [hs _ a _ h.choose_spec ⟨x, rfl⟩, hval]
  refine ⟨φ, fun p q hpq => ?_, fun a x y hxy hr => ?_⟩
  · induction hpq with
    | rel p q hpq =>
      obtain ⟨a, x, y, rfl, rfl, hxy⟩ := hpq
      rw [hφ, hφ, hf a x y hxy]
    | refl p => rfl
    | symm p q _ ih => exact ih.symm
    | trans p q r _ _ ih ih' => exact ih.trans ih'
  · rw [hφ, hφ, add_add_add_comm, CharTwo.add_self_eq_zero, add_zero, hj a x y hxy hr]

/-- **Prescribed jumps between components** are the increments of one function. -/
theorem exists_potential [∀ a, Finite (α a)] (wt : P → P → ZMod 2) (hsymm : ∀ p q, wt p q = wt q p)
    (hwt : ∀ {p p' q}, F.component p p' → wt p q = wt p' q) :
    ∃ φ : P → ZMod 2, (∀ p q, F.component p q → φ p = φ q) ∧
      ∀ a x y, F.Adj a x y → ¬ F.regions a x y →
        φ (F.point a x) + φ (F.point a y) = wt (F.point a x) (F.point a y) :=
  F.exists_potential_of_jumps (fun a x y => wt (F.point a x) (F.point a y))
    (fun _ _ _ => hsymm _ _) (fun _ _ _ _ h => hwt (F.component_of_regions h))
    fun a b x y x' y' hx hy _ _ _ => by rw [hx, hy]

/-- **Every adjacency of two components separates**: a function constant on components takes
different values on the two and changes across no other adjacency. -/
theorem exists_separation [∀ a, Finite (α a)] {a₀ : ι} {u w : α a₀} (huw : F.Adj a₀ u w)
    (hr : ¬ F.regions a₀ u w) :
    ∃ φ : P → Bool, (∀ p q, F.component p q → φ p = φ q) ∧
      φ (F.point a₀ u) ≠ φ (F.point a₀ w) ∧
      ∀ a x y, F.Adj a x y → φ (F.point a x) ≠ φ (F.point a y) →
        F.component (F.point a x) (F.point a₀ u) ∧ F.component (F.point a y) (F.point a₀ w) ∨
          F.component (F.point a x) (F.point a₀ w) ∧ F.component (F.point a y) (F.point a₀ u) := by
  classical
  obtain ⟨φ, hc, hj⟩ := F.exists_potential (fun p q =>
      if F.component p (F.point a₀ u) ∧ F.component q (F.point a₀ w) ∨
        F.component p (F.point a₀ w) ∧ F.component q (F.point a₀ u) then 1 else 0)
    (fun p q => if_congr (by tauto) rfl rfl) fun {p p' q} h => if_congr (by
      constructor <;> rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · exact Or.inl ⟨Setoid.trans' _ (Setoid.symm' _ h) h1, h2⟩
      · exact Or.inr ⟨Setoid.trans' _ (Setoid.symm' _ h) h1, h2⟩
      · exact Or.inl ⟨Setoid.trans' _ h h1, h2⟩
      · exact Or.inr ⟨Setoid.trans' _ h h1, h2⟩) rfl rfl
  refine ⟨fun p => decide (φ p = 1), fun p q h => by simp only [hc p q h], ?_, ?_⟩
  · have h := hj a₀ u w huw hr
    rw [if_pos (Or.inl ⟨Setoid.refl' _ _, Setoid.refl' _ _⟩)] at h
    revert h
    dsimp only
    generalize φ (F.point a₀ u) = i
    generalize φ (F.point a₀ w) = j
    revert i j
    decide
  · intro a x y hxy hne
    have hr' : ¬ F.regions a x y := fun h => hne (by
      simp only [hc _ _ (F.component_of_regions h)])
    have h := hj a x y hxy hr'
    by_contra hno
    rw [if_neg hno] at h
    refine hne ?_
    revert h
    dsimp only
    generalize φ (F.point a x) = i
    generalize φ (F.point a y) = j
    revert i j
    decide

end FaceRegions

end NormalSurfaces
