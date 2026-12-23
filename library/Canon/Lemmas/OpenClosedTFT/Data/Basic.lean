/-
Combinatorial data of open-closed surfaces and their contraction.
-/
import Mathlib.Data.Fintype.Sum
import Mathlib.GroupTheory.Perm.Cycle.Basic

/-!
# Combinatorial data of open-closed surfaces

The datum of a compact oriented open-closed surface with circles indexed by `γ` and intervals
indexed by `α` records the component of every boundary piece, the successor of every interval
along the boundary (the free arc from the end of `a` ends at the start of `succ a`), and the
genus and the number of windows of every component.

Gluing two intervals `a` and `b` of a datum with successor `σ` replaces `σ` by the first return of
`σ * swap a b` to the other intervals; every cycle of `σ * swap a b` inside `{a, b}` becomes a
window, and the genus rises when `a` and `b` lie on different cycles of one component.

## Main definitions

* `OpenClosedTFT.SurfaceDatum γ α`: the data.
* `OpenClosedTFT.SurfaceDatum.Iso`: isomorphisms of data over fixed boundary pieces.
* `OpenClosedTFT.SurfaceDatum.disjointUnion`, `OpenClosedTFT.SurfaceDatum.relabel`.
* `OpenClosedTFT.SurfaceDatum.glueCircles`, `OpenClosedTFT.SurfaceDatum.glueIntervals`.
-/

universe u v w

namespace OpenClosedTFT

/-- The combinatorial datum of an open-closed surface with circles `γ` and intervals `α`. -/
structure SurfaceDatum (γ : Type u) (α : Type v) where
  /-- The components. -/
  Comp : Type w
  /-- There are finitely many components. -/
  [finite : Finite Comp]
  /-- The component of a circle. -/
  circ : γ → Comp
  /-- The component of an interval. -/
  intv : α → Comp
  /-- The interval at the end of the free arc from the end of an interval. -/
  succ : Equiv.Perm α
  /-- An interval and its successor lie in one component. -/
  intv_succ : ∀ a, intv (succ a) = intv a
  /-- The number of free boundary circles of a component. -/
  windows : Comp → ℕ
  /-- The genus of a component. -/
  genus : Comp → ℕ

/-- There are finitely many components. -/
instance SurfaceDatum.finiteComp {γ : Type u} {α : Type v} (d : SurfaceDatum.{u, v, w} γ α) :
    Finite d.Comp :=
  d.finite

namespace SurfaceDatum

variable {γ : Type u} {α : Type v}

/-- An isomorphism of data over the same boundary pieces. -/
structure Iso (d e : SurfaceDatum.{u, v, w} γ α) where
  /-- The bijection of the components. -/
  compEquiv : d.Comp ≃ e.Comp
  /-- It respects the components of the circles. -/
  circ_eq : ∀ c, compEquiv (d.circ c) = e.circ c
  /-- It respects the components of the intervals. -/
  intv_eq : ∀ a, compEquiv (d.intv a) = e.intv a
  /-- The successors agree. -/
  succ_eq : d.succ = e.succ
  /-- It respects the windows. -/
  windows_eq : ∀ p, e.windows (compEquiv p) = d.windows p
  /-- It respects the genus. -/
  genus_eq : ∀ p, e.genus (compEquiv p) = d.genus p

/-- A datum is isomorphic to itself. -/
def Iso.refl (d : SurfaceDatum.{u, v, w} γ α) : Iso d d where
  compEquiv := Equiv.refl _
  circ_eq _ := rfl
  intv_eq _ := rfl
  succ_eq := rfl
  windows_eq _ := rfl
  genus_eq _ := rfl

/-- Isomorphisms of data can be reversed. -/
def Iso.symm {d e : SurfaceDatum.{u, v, w} γ α} (f : Iso d e) : Iso e d where
  compEquiv := f.compEquiv.symm
  circ_eq c := by rw [← f.circ_eq, Equiv.symm_apply_apply]
  intv_eq a := by rw [← f.intv_eq, Equiv.symm_apply_apply]
  succ_eq := f.succ_eq.symm
  windows_eq p := by rw [← f.windows_eq, Equiv.apply_symm_apply]
  genus_eq p := by rw [← f.genus_eq, Equiv.apply_symm_apply]

/-- Isomorphisms of data compose. -/
def Iso.trans {d e f : SurfaceDatum.{u, v, w} γ α} (x : Iso d e) (y : Iso e f) : Iso d f where
  compEquiv := x.compEquiv.trans y.compEquiv
  circ_eq c := by simp [x.circ_eq, y.circ_eq]
  intv_eq a := by simp [x.intv_eq, y.intv_eq]
  succ_eq := x.succ_eq.trans y.succ_eq
  windows_eq p := by simp [x.windows_eq, y.windows_eq]
  genus_eq p := by simp [x.genus_eq, y.genus_eq]

/-- The datum of a disjoint union. -/
def disjointUnion {γ' : Type u} {α' : Type v} (d : SurfaceDatum.{u, v, w} γ α)
    (e : SurfaceDatum.{u, v, w} γ' α') : SurfaceDatum.{u, v, w} (γ ⊕ γ') (α ⊕ α') where
  Comp := d.Comp ⊕ e.Comp
  circ := Sum.map d.circ e.circ
  intv := Sum.map d.intv e.intv
  succ := Equiv.Perm.sumCongr d.succ e.succ
  intv_succ := by rintro (a | a) <;> simp [d.intv_succ, e.intv_succ]
  windows := Sum.elim d.windows e.windows
  genus := Sum.elim d.genus e.genus

/-- The datum with renamed boundary pieces. -/
def relabel {γ' : Type u} {α' : Type v} (d : SurfaceDatum.{u, v, w} γ α) (e : γ ≃ γ')
    (f : α ≃ α') : SurfaceDatum.{u, v, w} γ' α' where
  Comp := d.Comp
  circ := d.circ ∘ e.symm
  intv := d.intv ∘ f.symm
  succ := f.permCongr d.succ
  intv_succ a := by simp [d.intv_succ]
  windows := d.windows
  genus := d.genus

section Merge

variable (d : SurfaceDatum.{u, v, w} γ α) (p q : d.Comp)

/-- The components after `q` has been merged into `p`; nothing changes when `q = p`. -/
abbrev Merged : Type w := {r : d.Comp // r = p ∨ r ≠ q}

open Classical in
/-- The merged component of a component. -/
noncomputable def merge (r : d.Comp) : d.Merged p q :=
  if h : r = q then ⟨p, Or.inl rfl⟩ else ⟨r, Or.inr h⟩

/-- The component into which `q` is merged. -/
theorem merge_right : d.merge p q q = ⟨p, Or.inl rfl⟩ := by
  simp [merge]

/-- A component other than `q` keeps its place. -/
theorem merge_of_ne {r : d.Comp} (h : r ≠ q) : (d.merge p q r : d.Comp) = r := by
  simp [merge, h]

/-- The component `p` keeps its place. -/
theorem merge_left : (d.merge p q p : d.Comp) = p := by
  by_cases h : p = q
  · subst h; simp [merge]
  · exact d.merge_of_ne p q h

open Classical in
/-- The number carried by a component after merging: the sum over the merged components. -/
noncomputable def mergeCount (f : d.Comp → ℕ) (r : d.Merged p q) : ℕ :=
  f r + if (r : d.Comp) = p ∧ p ≠ q then f q else 0

end Merge

open Classical in
/-- The datum after the circles `c` and `c'` have been glued: their components merge, and the
genus rises when it was one component. -/
noncomputable def glueCircles (d : SurfaceDatum.{u, v, w} γ α) (c c' : γ) :
    SurfaceDatum.{u, v, w} {x : γ // x ≠ c ∧ x ≠ c'} α where
  Comp := d.Merged (d.circ c) (d.circ c')
  circ x := d.merge _ _ (d.circ x)
  intv a := d.merge _ _ (d.intv a)
  succ := d.succ
  intv_succ a := by rw [d.intv_succ]
  windows := d.mergeCount _ _ d.windows
  genus r := d.mergeCount _ _ d.genus r +
    if (r : d.Comp) = d.circ c ∧ d.circ c = d.circ c' then 1 else 0

section Bypass

variable [DecidableEq α]

/-- A permutation with a point taken out of its cycle and fixed. -/
def bypass (π : Equiv.Perm α) (a : α) : Equiv.Perm α := Equiv.swap a (π a) * π

/-- The point taken out is fixed. -/
theorem bypass_self (π : Equiv.Perm α) (a : α) : bypass π a a = a := by
  simp [bypass]

/-- The predecessor of the point taken out goes to its successor. -/
theorem bypass_of_apply_eq (π : Equiv.Perm α) {a x : α} (h : π x = a) : bypass π a x = π a := by
  simp [bypass, h]

/-- The other points keep their successors. -/
theorem bypass_of_apply_ne (π : Equiv.Perm α) {a x : α} (h : π x ≠ a) (hx : x ≠ a) :
    bypass π a x = π x := by
  have h' : π x ≠ π a := fun e => hx (π.injective e)
  simp [bypass, Equiv.swap_apply_of_ne_of_ne h h']

/-- A property constant along the cycles stays constant when a point is taken out. -/
theorem apply_bypass {β : Type*} (f : α → β) (π : Equiv.Perm α) (hf : ∀ x, f (π x) = f x)
    (a x : α) : f (bypass π a x) = f x := by
  by_cases hx : x = a
  · subst hx; rw [bypass_self]
  · by_cases h : π x = a
    · rw [bypass_of_apply_eq π h, hf, ← h, hf]
    · rw [bypass_of_apply_ne π h hx, hf]

/-- The successor before windows are removed: from `a` on as from `b`, and conversely. -/
def jump (σ : Equiv.Perm α) (a b : α) : Equiv.Perm α := σ * Equiv.swap a b

/-- The successor after `a` and `b` have been glued, on all intervals. -/
def gluedSucc (σ : Equiv.Perm α) (a b : α) : Equiv.Perm α := bypass (bypass (jump σ a b) a) b

/-- After gluing, the first glued interval is fixed. -/
theorem gluedSucc_left (σ : Equiv.Perm α) (a b : α) : gluedSucc σ a b a = a := by
  unfold gluedSucc
  by_cases h : a = b
  · subst h; exact bypass_self _ _
  · rw [bypass_of_apply_ne _ (by rwa [bypass_self]) h, bypass_self]

/-- After gluing, the second glued interval is fixed. -/
theorem gluedSucc_right (σ : Equiv.Perm α) (a b : α) : gluedSucc σ a b b = b := bypass_self _ _

/-- Gluing keeps the other intervals among themselves. -/
theorem gluedSucc_mem_iff (σ : Equiv.Perm α) (a b x : α) :
    gluedSucc σ a b x ≠ a ∧ gluedSucc σ a b x ≠ b ↔ x ≠ a ∧ x ≠ b :=
  and_congr ((gluedSucc σ a b).injective.ne_iff' (gluedSucc_left σ a b))
    ((gluedSucc σ a b).injective.ne_iff' (gluedSucc_right σ a b))

/-- The number of windows which gluing `a` and `b` creates: the cycles of `jump σ a b` inside
`{a, b}`. -/
def newWindows (σ : Equiv.Perm α) (a b : α) : ℕ :=
  (if jump σ a b a = a then 1 else 0) + if bypass (jump σ a b) a b = b then 1 else 0

end Bypass

open Classical in
/-- The datum after the intervals `a` and `b` have been glued: their components merge, the
successors are those of `gluedSucc`, every cycle inside `{a, b}` becomes a window, and the genus
rises when `a` and `b` were on different boundary cycles of one component. -/
noncomputable def glueIntervals (d : SurfaceDatum.{u, v, w} γ α) (a b : α) :
    SurfaceDatum.{u, v, w} γ {x : α // x ≠ a ∧ x ≠ b} where
  Comp := d.Merged (d.intv a) (d.intv b)
  circ c := d.merge _ _ (d.circ c)
  intv x := d.merge _ _ (d.intv x)
  succ := (gluedSucc d.succ a b).subtypePerm fun x => gluedSucc_mem_iff d.succ a b x
  intv_succ x := by
    have hf : ∀ y, d.merge (d.intv a) (d.intv b) (d.intv (jump d.succ a b y)) =
        d.merge (d.intv a) (d.intv b) (d.intv y) := by
      intro y
      rw [jump, Equiv.Perm.mul_apply, d.intv_succ]
      by_cases ha : y = a
      · subst ha
        rw [Equiv.swap_apply_left, merge_right]
        exact Subtype.ext (d.merge_left _ _).symm
      · by_cases hb : y = b
        · subst hb
          rw [Equiv.swap_apply_right, merge_right]
          exact Subtype.ext (d.merge_left _ _)
        · rw [Equiv.swap_apply_of_ne_of_ne ha hb]
    exact apply_bypass (fun y => d.merge (d.intv a) (d.intv b) (d.intv y)) _
      (apply_bypass (fun y => d.merge (d.intv a) (d.intv b) (d.intv y)) _ hf a) b x.1
  windows r := d.mergeCount _ _ d.windows r +
    if (r : d.Comp) = d.intv a then newWindows d.succ a b else 0
  genus r := d.mergeCount _ _ d.genus r +
    if (r : d.Comp) = d.intv a ∧ d.intv a = d.intv b ∧ ¬ d.succ.SameCycle a b then 1 else 0

end SurfaceDatum

end OpenClosedTFT
