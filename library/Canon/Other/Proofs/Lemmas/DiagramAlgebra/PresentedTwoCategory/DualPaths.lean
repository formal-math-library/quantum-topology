import Canon.Other.Proofs.Lemmas.DiagramAlgebra.PresentedTwoCategory.Mate

/-!
# Duals of paths made of strands with duals

When each strand of a family has a right dual, a path of these strands has the reversed path of
duals as right dual, with the nested units and counits. Taking mates between such paths is linear,
reverses products and moves added strands to the opposite sides.

## Main definitions

* `Canon.TwoPresentation.StrandDuals`: strands with right duals.
* `Canon.TwoPresentation.StrandDuals.mate`: mates between the paths of these strands.

## Main statements

* `Canon.TwoPresentation.StrandDuals.isDualPair`: the nested units and counits.
* `Canon.TwoPresentation.StrandDuals.mate_mul`, `Canon.TwoPresentation.StrandDuals.mate_whisker`.
-/

noncomputable section

namespace Canon

universe w

variable {k L X Γ J : Type*} [CommRing k] [AddCommGroup X] [AddCommGroup Γ]
  {S : TwoPresentation.{w} k L X Γ}

namespace TwoPresentation

open GradedTwoQuiver

/-- Strands with right duals: for each member of a family a label, the label of its dual, and a
unit and a counit. -/
structure StrandDuals (S : TwoPresentation.{w} k L X Γ) (J : Type*) where
  /-- The label of a strand. -/
  letter : J → L
  /-- The label of the dual of a strand. -/
  dual : J → L
  /-- The unit. -/
  unit : J → S.quiver.DiagramAlgebra k
  /-- The counit. -/
  counit : J → S.quiver.DiagramAlgebra k
  isDualPair_strand : ∀ j, S.IsDualPair [letter j] [dual j] (unit j) (counit j)

namespace StrandDuals

variable (D : S.StrandDuals J)

/-- The dual of a path: the duals in the opposite order. -/
abbrev dualPath (x : List J) : List L := x.reverse.map D.dual

/-- The nested units of a path. -/
def pathUnit : List J → S.quiver.DiagramAlgebra k
  | [] => 1
  | j :: x => pathUnit x * S.quiver.whisker k (D.dualPath x) (x.map D.letter) (D.unit j)

/-- The nested counits of a path. -/
def pathCounit : List J → S.quiver.DiagramAlgebra k
  | [] => 1
  | j :: x => S.quiver.whisker k [D.letter j] [D.dual j] (pathCounit x) * D.counit j

/-- The nested units and counits make the dual path a right dual. -/
lemma isDualPair : ∀ x : List J,
    S.IsDualPair (x.map D.letter) (D.dualPath x) (D.pathUnit x) (D.pathCounit x)
  | [] =>
    { unit_mem := one_mem_diagrams _
      counit_mem := one_mem_diagrams _
      weight_add := by simp
      zigzag_right := fun _ => Congr.of_eq (by simp [pathUnit, pathCounit])
      zigzag_left := fun _ => Congr.of_eq (by simp [pathUnit, pathCounit])
      degree_add := fun lam => ⟨0, by
          simpa [pathUnit] using one_mem_homogeneousDiagrams (k := k) (Q := S.quiver)
            (lam + S.quiver.pathWeight []) [], by
          simpa [pathCounit] using one_mem_homogeneousDiagrams (k := k) (Q := S.quiver) lam []⟩ }
  | j :: x => by
    simpa [dualPath, pathUnit, pathCounit] using (D.isDualPair_strand j).comp (isDualPair x)

/-- The nested units of a juxtaposition of paths. -/
lemma pathUnit_append : ∀ u x : List J, D.pathUnit (u ++ x) =
    D.pathUnit x * S.quiver.whisker k (D.dualPath x) (x.map D.letter) (D.pathUnit u)
  | [], x => by simp [pathUnit]
  | j :: u, x => by
    simp [pathUnit, pathUnit_append u x, dualPath, whisker_whisker, mul_assoc]

/-- The nested counits of a juxtaposition of paths. -/
lemma pathCounit_append : ∀ u x : List J, D.pathCounit (u ++ x) =
    S.quiver.whisker k (u.map D.letter) (D.dualPath u) (D.pathCounit x) * D.pathCounit u
  | [], x => by simp [pathCounit, dualPath]
  | j :: u, x => by
    simp [pathCounit, pathCounit_append u x, dualPath, whisker_whisker, mul_assoc]

/-- The mate of a combination from the path `x` to the path `y`, from the dual of `y` to that of
`x`. -/
def mate (x y : List J) : S.quiver.DiagramAlgebra k →ₗ[k] S.quiver.DiagramAlgebra k :=
  LinearMap.mulRight k (S.quiver.whisker k (D.dualPath x) [] (D.pathCounit y)) ∘ₗ
    LinearMap.mulLeft k (S.quiver.whisker k [] (D.dualPath y) (D.pathUnit x)) ∘ₗ
      (S.quiver.whisker k (D.dualPath x) (D.dualPath y)).toLinearMap

/-- The mate in the form of `mateBetween`. -/
lemma mate_apply (x y : List J) (a : S.quiver.DiagramAlgebra k) :
    D.mate x y a =
      mateBetween (D.dualPath x) (D.dualPath y) (D.pathUnit x) (D.pathCounit y) a :=
  rfl

variable {x y z : List J} {lam : X} {a b : S.quiver.DiagramAlgebra k}

/-- A mate is a combination between the dual paths. -/
lemma mate_mem (ha : a ∈ S.quiver.diagrams k (x.map D.letter) (y.map D.letter)) :
    D.mate x y a ∈ S.quiver.diagrams k (D.dualPath y) (D.dualPath x) :=
  mateBetween_mem (D.isDualPair x) (D.isDualPair y) ha

/-- Congruent combinations have congruent mates. -/
lemma mate_congr (h : S.Congr (lam + S.quiver.pathWeight (D.dualPath y)) (x.map D.letter)
    (y.map D.letter) a b) :
    S.Congr lam (D.dualPath y) (D.dualPath x) (D.mate x y a) (D.mate x y b) :=
  mateBetween_congr (D.isDualPair x) (D.isDualPair y) h

/-- The mate of an identity is an identity. -/
lemma mate_one (x : List J) (lam : X) :
    S.Congr lam (D.dualPath x) (D.dualPath x) (D.mate x x 1) 1 :=
  mateBetween_one (D.isDualPair x)

/-- Mates reverse products. -/
lemma mate_mul (ha : a ∈ S.quiver.diagrams k (x.map D.letter) (y.map D.letter))
    (hb : b ∈ S.quiver.diagrams k (y.map D.letter) (z.map D.letter)) :
    S.Congr lam (D.dualPath z) (D.dualPath x) (D.mate y z b * D.mate x y a)
      (D.mate x z (a * b)) :=
  mateBetween_mul (D.isDualPair x) (D.isDualPair y) (D.isDualPair z) ha hb

/-- The mate of a homogeneous combination has the same degree when the units of the first path
have the degree opposite to that of the counits of the second. -/
lemma mate_mem_homogeneous {m n : Γ}
    (hu : D.pathUnit x ∈ S.quiver.homogeneousDiagrams k (lam + S.quiver.pathWeight (D.dualPath y))
      [] (D.dualPath x ++ x.map D.letter) m)
    (hc : D.pathCounit y ∈ S.quiver.homogeneousDiagrams k lam (y.map D.letter ++ D.dualPath y) []
      (-m))
    (ha : a ∈ S.quiver.homogeneousDiagrams k (lam + S.quiver.pathWeight (D.dualPath y))
      (x.map D.letter) (y.map D.letter) n) :
    D.mate x y a ∈ S.quiver.homogeneousDiagrams k lam (D.dualPath y) (D.dualPath x) n := by
  refine mul_mem_homogeneousDiagrams (y := D.dualPath x ++ y.map D.letter ++ D.dualPath y)
    (m := m + n) (n := -m)
    (mul_mem_homogeneousDiagrams (y := D.dualPath x ++ x.map D.letter ++ D.dualPath y) ?_
      (whisker_mem_homogeneousDiagrams _ _ rfl ha) rfl) ?_ (by abel)
  · simpa using whisker_mem_homogeneousDiagrams [] (D.dualPath y) rfl hu
  · simpa using whisker_mem_homogeneousDiagrams (D.dualPath x) [] (by simp) hc

/-- Strands added on either side move to the other side of the mate. -/
lemma mate_whisker (u v : List J)
    (ha : a ∈ S.quiver.diagrams k (x.map D.letter) (y.map D.letter)) :
    S.Congr lam (D.dualPath (u ++ y ++ v)) (D.dualPath (u ++ x ++ v))
      (D.mate (u ++ x ++ v) (u ++ y ++ v)
        (S.quiver.whisker k (u.map D.letter) (v.map D.letter) a))
      (S.quiver.whisker k (D.dualPath v) (D.dualPath u) (D.mate x y a)) := by
  have ha' : S.quiver.whisker k [] (v.map D.letter) a ∈
      S.quiver.diagrams k ((x ++ v).map D.letter) ((y ++ v).map D.letter) := by
    simpa using whisker_mem_diagrams [] (v.map D.letter) ha
  have hr := mateBetween_whisker_right (lam := lam + S.quiver.pathWeight (D.dualPath u))
    (D.isDualPair x) (D.isDualPair y) (D.isDualPair v) ha
  have hl := mateBetween_whisker_left (lam := lam) (D.isDualPair (x ++ v))
    (D.isDualPair (y ++ v)) (D.isDualPair u) ha'
  have h := hr.whisker [] (D.dualPath u)
  simp only [← D.pathUnit_append, ← D.pathCounit_append, whisker_whisker, List.nil_append,
    List.append_nil] at hl h
  have e : ∀ u w : List J, D.dualPath (u ++ w) = D.dualPath w ++ D.dualPath u := fun u w => by
    simp [dualPath]
  simp only [e, List.append_assoc, mate_apply] at hl h ⊢
  exact hl.trans h

end StrandDuals

end TwoPresentation

end Canon
