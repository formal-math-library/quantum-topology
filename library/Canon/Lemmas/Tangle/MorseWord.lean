/-
The word of a tangle diagram in crossings, cups and caps: the nodes of a diagram in general
position with respect to the height, the sign words of its levels, and the list of slabs that is
read in a window of the plane.
-/
import Canon.Lemmas.Tangle.Ribbon.Presented
import Canon.Lemmas.Tangle.IsotopyExtension
import Canon.Lemmas.Tangle.Components

/-!
# The word of a tangle diagram

A tangle is drawn in the `(x, z)`-plane. Its diagram is in general position with respect to
the height `z` when all critical points of the height on the tangle are nondegenerate, no
branch of a crossing is horizontal, and no two of these *nodes* have the same height. Reading
the nodes upwards, each with the signs of the strands on its left and on its right, gives a
word of slabs in the generators of `TangleB.RibbonCat.sig`.

Everything is said in a window `[x₀, x₁] × [a, b]` of the plane, so that a part of a diagram can
be read by itself.

* `TangleB.IsLevelWord T x₀ x₁ z l`: the level `z` is regular in the window and its points,
  from left to right, have the directions `l` (`true` for a strand directed downwards).
* `TangleB.IsNode T q g`: the point `q` of the plane is a node of kind `g`.
* `TangleB.IsLayerAt T x₀ x₁ z s`: the level `z` carries exactly one node in the window, and
  reads as the slab `s`.
* `TangleB.Mark`, `TangleB.twistSlabs`: marked points with a multiplicity, read as curls.
* `TangleB.IsWordIn T x₀ x₁ a b M w`: the window reads as the word `w`.
* `TangleB.IsMorseWord T w`: the whole diagram, without marks, reads as `w`.
-/

open Set Autonomous.WordCat

namespace TangleB

variable {a c : ℕ}

/-- The points of the tangle `T` at the height `z` whose `x`-coordinate lies strictly between
`x₀` and `x₁`, each with its velocity. -/
def levelJets (T : TangleB a c) (x₀ x₁ z : ℝ) : Set ((ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ)) :=
  {j | j ∈ T.jets ∧ j.1.2.2 = z ∧ x₀ < j.1.1 ∧ j.1.1 < x₁}

/-- The directions of a list of points with velocities: `true` where the velocity points
downwards. -/
noncomputable def jetSigns (js : List ((ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ))) : List Bool :=
  js.map fun j => decide (j.2.2.2 < 0)

/-- The points of `T` at the height `z` with `x`-coordinate strictly between `x₀` and `x₁`
are finitely many, lie over pairwise different points of the plane, none of them is a critical
point of the height, and from left to right their directions spell the word `l`. -/
def IsStrandWord (T : TangleB a c) (x₀ x₁ z : ℝ) (l : List Bool) : Prop :=
  ∃ js : List ((ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ)),
    (∀ j, j ∈ js ↔ j ∈ T.levelJets x₀ x₁ z) ∧ js.Pairwise (fun j j' => j.1.1 < j'.1.1) ∧
    (∀ j ∈ js, j.2.2.2 ≠ 0) ∧ l = jetSigns js

/-- No point of `T` at the height `z` lies over the end points `x₀`, `x₁` of the window. -/
def IsClearLevel (T : TangleB a c) (x₀ x₁ z : ℝ) : Prop :=
  ∀ j ∈ T.jets, j.1.2.2 = z → j.1.1 ≠ x₀ ∧ j.1.1 ≠ x₁

/-- The level `z` is regular in the window from `x₀` to `x₁` and reads as the sign word `l`: no
point of the tangle at this height lies over `x₀` or `x₁`, and the points between them are
regular points of the height, over different points of the plane, with directions `l` from left
to right. -/
def IsLevelWord (T : TangleB a c) (x₀ x₁ z : ℝ) (l : List Bool) : Prop :=
  T.IsClearLevel x₀ x₁ z ∧ T.IsStrandWord x₀ x₁ z l

/-- The point `q` of the plane is a turning point of the diagram of `T`: exactly one point of
the tangle lies over `q`, it is a nondegenerate critical point of the height, a maximum when
`top` holds and a minimum otherwise, and the tangle passes it from left to right exactly when
`s` holds. -/
def IsTurn (T : TangleB a c) (q : ℝ × ℝ) (top s : Bool) : Prop :=
  ∃ κ, ∃ t ∈ familyDomain (a := a) (c := c) κ, proj (T.comp κ t) = q ∧
    (deriv (T.comp κ) t).2.2 = 0 ∧
    (if top then iteratedDeriv 2 (fun τ => (T.comp κ τ).2.2) t < 0
      else 0 < iteratedDeriv 2 (fun τ => (T.comp κ τ).2.2) t) ∧
    (deriv (T.comp κ) t).1 ≠ 0 ∧ (s = true ↔ 0 < (deriv (T.comp κ) t).1) ∧
    ∀ j ∈ T.jets, proj j.1 = q → j.1 = T.comp κ t

/-- The point `q` of the plane is a crossing of kind `(p, s, t)` of the diagram of `T`: exactly
two points of the tangle lie over `q`, neither branch is horizontal there, and the two branches
have different slopes `dx / dz`. The first branch is the one with the larger slope, which lies
on the left of the other below the crossing and on its right above it; `p` says that it is in
front, `s` that it is directed downwards, and `t` that the second branch is directed
downwards. -/
def IsCross (T : TangleB a c) (q : ℝ × ℝ) (p s t : Bool) : Prop :=
  ∃ j ∈ T.jets, ∃ j' ∈ T.jets, proj j.1 = q ∧ proj j'.1 = q ∧ j.1.2.1 ≠ j'.1.2.1 ∧
    (∀ j'' ∈ T.jets, proj j''.1 = q → j''.1 = j.1 ∨ j''.1 = j'.1) ∧
    j.2.2.2 ≠ 0 ∧ j'.2.2.2 ≠ 0 ∧ j'.2.1 / j'.2.2.2 < j.2.1 / j.2.2.2 ∧
    (p = true ↔ j.1.2.1 < j'.1.2.1) ∧ (s = true ↔ j.2.2.2 < 0) ∧ (t = true ↔ j'.2.2.2 < 0)

/-- The point `q` of the plane is a node of kind `g` of the diagram of `T`: a crossing for a
box, a minimum of the height for a cup and a maximum for a cap. The cup and the cap of sign `s`
are passed from left to right exactly when `s` holds. -/
def IsNode (T : TangleB a c) (q : ℝ × ℝ) : Gen RibbonCat.sig → Prop
  | .box g => T.IsCross q g.1 g.2.1 g.2.2
  | .cup s => T.IsTurn q false s
  | .cap s => T.IsTurn q true s

/-- The level `z` carries exactly one node in the window from `x₀` to `x₁`, and reads as the
slab `s`: the node has the kind of the generator of `s`, the points of the level on its left are
regular and spell the left word of `s`, and those on its right spell the right word. -/
def IsLayerAt (T : TangleB a c) (x₀ x₁ z : ℝ) (s : Slab RibbonCat.sig) : Prop :=
  T.IsClearLevel x₀ x₁ z ∧ ∃ x : ℝ, x₀ < x ∧ x < x₁ ∧ T.IsNode (x, z) s.gen ∧
    T.IsStrandWord x₀ x z s.left ∧ T.IsStrandWord x x₁ z s.right

/-- What is written at a marked point of a tangle with `a` arcs and `c` closed curves: the number
of a component, a real number for the parameter of the point, and the number of curls to be put
there, counted with sign.  The framed tangle whose framing makes, along every component, the sum of
the multiplicities of its marks more turns than the framing of the diagram is a member of the class
of the word with these curls (`TangleB.FramedHom.Stacking.isClassOf_wordClass`); where on the
component the marks lie and how the sum is divided among them makes no difference
(`TangleB.IsWordIn.ofWord_eq_of_markSum_eq`).  These are data alone: an arc has points only at the
parameters in `[0, 1]`, and a mark on it with another number is read on no level.

See more: standard textbooks
Convention: a marked point records the number of curls to be inserted in the strand there, counted with sign, as `TangleB.twistSlabs` reads it; the parameter may be any real, it counts modulo the period on a closed curve, and on an arc only a parameter in `[0, 1]` is ever met by `TangleB.IsMarkAt`. -/
structure Mark (a c : ℕ) where
  /-- The component that carries the mark. -/
  comp : Fin a ⊕ Fin c
  /-- The parameter of the marked point, if the component has a point there. -/
  param : ℝ
  /-- The multiplicity of the mark: the number of curls, counted with sign. -/
  mult : ℤ

/-- The height of a mark on the tangle `T`. -/
def Mark.height (m : Mark a c) (T : TangleB a c) : ℝ :=
  (T.comp m.comp m.param).2.2

/-- The three slabs of a curl to the right of a strand of sign `s`, between the passive strands
`L` and `R`: a cup, a crossing of the strand with itself, of kind `p`, and a cap. -/
def curlSlabs (p s : Bool) (L R : List Bool) : List (Slab RibbonCat.sig) :=
  [⟨L ++ [s], .cup s, R⟩, ⟨L, .box (p, s, s), (!s) :: R⟩, ⟨L ++ [s], .cap (!s), R⟩]

/-- The slabs of `|n|` curls on a strand of sign `s` between the passive strands `L` and `R`:
positive curls for `n > 0`, negative curls for `n < 0`. -/
def twistSlabs (n : ℤ) (s : Bool) (L R : List Bool) : List (Slab RibbonCat.sig) :=
  (List.replicate n.natAbs (curlSlabs (decide (0 < n)) s L R)).flatten

/-- The three slabs of a curl on a strand of sign `s` between the passive strands `L` and `R`
lead from the word `L ++ s :: R` back to it. -/
theorem isPath_curlSlabs (p s : Bool) (L R : List Bool) :
    IsPath (S := RibbonCat.sig) (L ++ s :: R) (curlSlabs p s L R) (L ++ s :: R) := by
  simp [IsPath, curlSlabs, Slab.src, Slab.tgt, Gen.dom, Gen.cod]

/-- Equally many curls of one kind, one after the other, lead from the word `L ++ s :: R` back
to it. -/
theorem isPath_replicate_curlSlabs (p s : Bool) (L R : List Bool) (k : ℕ) :
    IsPath (S := RibbonCat.sig) (L ++ s :: R) (List.replicate k (curlSlabs p s L R)).flatten
      (L ++ s :: R) := by
  induction k with
  | zero => exact rfl
  | succ k ih =>
    rw [List.replicate_succ, List.flatten_cons]
    exact (isPath_curlSlabs p s L R).append ih

/-- The slabs of the curls of a mark on a strand of sign `s` between the passive strands `L`
and `R` lead from the word `L ++ s :: R` back to it. -/
theorem isPath_twistSlabs (n : ℤ) (s : Bool) (L R : List Bool) :
    IsPath (S := RibbonCat.sig) (L ++ s :: R) (twistSlabs n s L R) (L ++ s :: R) :=
  isPath_replicate_curlSlabs _ s L R _

/-- The mark `m` lies at the height `z` inside the window from `x₀` to `x₁`, at a regular
point of the height that is alone over its point of the plane; the other points of the level
are regular, and the level reads as the slabs `ws`: the curls of the mark between the sign
words on its left and on its right. -/
def IsMarkAt (T : TangleB a c) (x₀ x₁ z : ℝ) (m : Mark a c) (ws : List (Slab RibbonCat.sig)) :
    Prop :=
  T.IsClearLevel x₀ x₁ z ∧ m.param ∈ familyDomain (a := a) (c := c) m.comp ∧ m.height T = z ∧
    x₀ < (T.comp m.comp m.param).1 ∧ (T.comp m.comp m.param).1 < x₁ ∧
    (deriv (T.comp m.comp) m.param).2.2 ≠ 0 ∧
    (∀ j ∈ T.jets, proj j.1 = proj (T.comp m.comp m.param) → j.1 = T.comp m.comp m.param) ∧
    ∃ L R : List Bool, T.IsStrandWord x₀ (T.comp m.comp m.param).1 z L ∧
      T.IsStrandWord (T.comp m.comp m.param).1 x₁ z R ∧
      ws = twistSlabs m.mult (decide ((deriv (T.comp m.comp) m.param).2.2 < 0)) L R

/-- The level `z` carries one item of the tangle `T` with the marks `M`, read in the window
from `x₀` to `x₁` as the slabs `ws`: either no mark has this height and the level carries one
node, read as one slab, or exactly one mark has this height and the level carries no node. -/
def IsItemAt (T : TangleB a c) (x₀ x₁ : ℝ) (M : List (Mark a c)) (z : ℝ)
    (ws : List (Slab RibbonCat.sig)) : Prop :=
  ((∀ m ∈ M, m.height T ≠ z) ∧ ∃ s, T.IsLayerAt x₀ x₁ z s ∧ ws = [s]) ∨
    ∃ m ∈ M, T.IsMarkAt x₀ x₁ z m ws ∧ ∀ m' ∈ M, m'.height T = z → m' = m

/-- The window `[x₀, x₁] × [a, b]` of the diagram of `T` with the marks `M` reads as the word
`w`: finitely many levels strictly between `a` and `b` carry one item each, read upwards the
items give the slabs of `w`, and every other level from `a` to `b` is regular in the window
and carries no mark. -/
def IsWordIn (T : TangleB a c) (x₀ x₁ a' b' : ℝ) (M : List (Mark a c))
    (w : List (Slab RibbonCat.sig)) : Prop :=
  ∃ (zs : List ℝ) (ws : List (List (Slab RibbonCat.sig))),
    zs.Pairwise (· < ·) ∧ (∀ z ∈ zs, a' < z ∧ z < b') ∧
    List.Forall₂ (T.IsItemAt x₀ x₁ M) zs ws ∧ w = ws.flatten ∧
    ∀ z ∈ Icc a' b', z ∉ zs → (∃ l, T.IsLevelWord x₀ x₁ z l) ∧ ∀ m ∈ M, m.height T ≠ z

/-- The diagram of `T` reads as the word `w`: the whole box, without marks. A tangle with such
a word has a diagram in general position with respect to the height. -/
def IsMorseWord (T : TangleB a c) (w : List (Slab RibbonCat.sig)) : Prop :=
  T.IsWordIn 0 T.width 0 T.height [] w

/-- The sum of the multiplicities of the marks of `M` on the component `κ`. -/
def markSum (M : List (Mark a c)) (κ : Fin a ⊕ Fin c) : ℤ :=
  ((M.filter fun m => m.comp = κ).map Mark.mult).sum

end TangleB
