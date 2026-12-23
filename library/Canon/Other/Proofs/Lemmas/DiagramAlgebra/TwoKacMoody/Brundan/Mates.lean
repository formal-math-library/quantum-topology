import Canon.Other.Proofs.Lemmas.DiagramAlgebra.KLR.EvalPairExchange
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.PresentedTwoCategory.DualPaths
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.TwoKacMoody.Decategorification.StrandMaps
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.TwoKacMoody.Brundan.Sigma

/-!
# Downward dots and crossings

The units and counits of a 2-Kac–Moody algebra make every downward path the right dual of an upward
one. Taking mates turns 2-arrows between upward paths into 2-arrows between downward paths in the
opposite direction, so the quiver Hecke relations of upward strands give relations of the downward
dots and crossings, with the order of the products reversed.

## Main statements

* `Canon.TwoKacMoody.Brundan.tauD_mul_tauD`: the square of a downward crossing.
* `Canon.TwoKacMoody.Brundan.tauD_braid`, `Canon.TwoKacMoody.Brundan.tauD_braidDifference`.
-/

noncomputable section

namespace Canon

namespace TwoKacMoody.Brundan

open SignedIndex TwoPresentation
open GradedTwoQuiver hiding degree source target

variable {I X k : Type*} [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X] [CommRing k]
  {D : CartanDatum I} {R : RootDatum D X} {P : KLRParameters D k} {lam : X}

variable (R) in
/-- The quiver of the presentation `A`. -/
abbrev qA : GradedTwoQuiver (SignedIndex I) X ℤ :=
  quiver R.toGeneralized (Generator.degree R)

variable (R k) in
/-- The unit of colour `i` as a diagram. -/
abbrev unitDiagram (i : I) : (qA R).DiagramAlgebra k :=
  (qA R).slice k [] (.unit i) []

variable (R k) in
/-- The counit of colour `i` as a diagram. -/
abbrev counitDiagram (i : I) : (qA R).DiagramAlgebra k :=
  (qA R).slice k [] (.counit i) []

variable (R P) in
/-- The upward strands with the downward strands of their colours as right duals. -/
abbrev duals : (A R P).StrandDuals I :=
  TwoKacMoody.strandDuals (isBalanced_degree R)

/-- The path of downward strands dual to the upward strands of colours `p`. -/
abbrev dualPath (p : List I) : SignedSequence I := p.reverse.map neg

/-! ### The mate map -/

lemma toA_congr {u v x y : SignedSequence I} {a b : (qA R).DiagramAlgebra k}
    (h : (A R P).Congr (lam + R.seqWeight v) x y a b)
    (ha : a ∈ (qA R).diagrams k x y) (hb : b ∈ (qA R).diagrams k x y) :
    e R P lam (u ++ x ++ v) * toA R P lam ((qA R).whisker k u v a) =
      e R P lam (u ++ x ++ v) * toA R P lam ((qA R).whisker k u v b) := by
  have hw : (A R P).quiver.pathWeight v = R.seqWeight v := R.toGeneralized_seqWeight v
  rw [toA, e]
  exact Congr.toArrows_whisker (S := A R P) (hw ▸ h) ha hb

/-- The identity of the top path of a combination of diagrams is absorbed. -/
lemma e_mul_toA_mul_e {x y : SignedSequence I} {a : (qA R).DiagramAlgebra k}
    (ha : a ∈ (qA R).diagrams k x y) :
    e R P lam x * toA R P lam a * e R P lam y = e R P lam x * toA R P lam a := by
  rw [toA, e, e, idArrow_mul_toArrows (S := A R P) ha]
  exact arrow_mul_idArrow (S := A R P) _

variable (R P lam) in
/-- The mate of a combination from the colours `p` to the colours `q`, with strands added on both
sides, as a 2-arrow. -/
def mateMap (u v : SignedSequence I) (p q : List I) :
    (qA R).DiagramAlgebra k →ₗ[k] (A R P).Arrows lam :=
  LinearMap.mulLeft k (e R P lam (u ++ dualPath q ++ v)) ∘ₗ
    (toA R P lam).toLinearMap ∘ₗ ((qA R).whisker k u v).toLinearMap ∘ₗ (duals R P).mate p q

lemma mateMap_apply (u v : SignedSequence I) (p q : List I) (a : (qA R).DiagramAlgebra k) :
    mateMap R P lam u v p q a = e R P lam (u ++ dualPath q ++ v) *
      toA R P lam ((qA R).whisker k u v ((duals R P).mate p q a)) :=
  rfl

variable {u v : SignedSequence I} {p q r : List I} {a b : (qA R).DiagramAlgebra k}

lemma mateBetween_list_mem (ha : a ∈ (qA R).diagrams k (p.map pos) (q.map pos)) :
    (duals R P).mate p q a ∈ (qA R).diagrams k (dualPath q) (dualPath p) :=
  (duals R P).mate_mem ha

lemma e_mul_mateMap (u v : SignedSequence I) (p q : List I) (a : (qA R).DiagramAlgebra k) :
    e R P lam (u ++ dualPath q ++ v) * mateMap R P lam u v p q a =
      mateMap R P lam u v p q a := by
  rw [mateMap_apply, ← mul_assoc, e_mul_e]

lemma mateMap_mul_e (ha : a ∈ (qA R).diagrams k (p.map pos) (q.map pos)) :
    mateMap R P lam u v p q a * e R P lam (u ++ dualPath p ++ v) =
      mateMap R P lam u v p q a := by
  rw [mateMap_apply]
  exact e_mul_toA_mul_e (whisker_mem_diagrams u v (mateBetween_list_mem ha))

/-- Congruent combinations have equal mates. -/
lemma mateMap_congr (h : ∀ w, (A R P).Congr w (p.map pos) (q.map pos) a b)
    (ha : a ∈ (qA R).diagrams k (p.map pos) (q.map pos))
    (hb : b ∈ (qA R).diagrams k (p.map pos) (q.map pos)) :
    mateMap R P lam u v p q a = mateMap R P lam u v p q b := by
  rw [mateMap_apply, mateMap_apply]
  exact toA_congr ((duals R P).mate_congr (h _))
    (mateBetween_list_mem ha) (mateBetween_list_mem hb)

/-- The mate of a relation vanishes. -/
lemma mateMap_relation {x : (qA R).DiagramAlgebra k}
    (h : ∀ w, Relation R.toGeneralized (Generator.degree R) P.Q w (p.map pos) (q.map pos) x) :
    mateMap R P lam u v p q x = 0 := by
  rw [mateMap_congr (b := 0) (fun w => ?_) ((h 0).mem_diagrams ..) (zero_mem _), map_zero]
  simpa [Congr] using Congr.of_relation (S := A R P) (h w)

/-- Mates reverse products. -/
lemma mateMap_mul (ha : a ∈ (qA R).diagrams k (p.map pos) (q.map pos))
    (hb : b ∈ (qA R).diagrams k (q.map pos) (r.map pos)) :
    mateMap R P lam u v p r (a * b) =
      mateMap R P lam u v q r b * mateMap R P lam u v p q a := by
  have hB := whisker_mem_diagrams u v (mateBetween_list_mem (P := P) hb)
  simp only [mateMap_apply]
  rw [← mul_assoc _ (e R P lam _) (toA R P lam _), e_mul_toA_mul_e hB, mul_assoc, ← map_mul,
    ← map_mul]
  exact (toA_congr ((duals R P).mate_mul ha hb) (mul_mem_diagrams (mateBetween_list_mem hb)
      (mateBetween_list_mem ha)) (mateBetween_list_mem (mul_mem_diagrams ha hb))).symm

lemma mateMap_one (u v : SignedSequence I) (p : List I) :
    mateMap R P lam u v p p 1 = e R P lam (u ++ dualPath p ++ v) := by
  rw [mateMap_apply, toA_congr (x := dualPath p) (y := dualPath p) ((duals R P).mate_one p _)
    (mateBetween_list_mem (one_mem_diagrams _)) (one_mem_diagrams _)]
  simp

lemma mateMap_pow (ha : a ∈ (qA R).diagrams k (p.map pos) (p.map pos)) (m : ℕ) :
    mateMap R P lam u v p p (a ^ m) =
      e R P lam (u ++ dualPath p ++ v) * mateMap R P lam u v p p a ^ m := by
  induction m with
  | zero => simp [mateMap_one]
  | succ m ih =>
    rw [pow_succ, mateMap_mul (pow_mem_diagrams ha m) ha, ih, ← mul_assoc, mateMap_mul_e ha,
      pow_succ', ← mul_assoc, e_mul_mateMap]

/-- A strand added on the left of a combination stands on the right of its mate. -/
lemma mateMap_whisker_left (w : I) (ha : a ∈ (qA R).diagrams k (p.map pos) (q.map pos)) :
    mateMap R P lam u v (w :: p) (w :: q) ((qA R).whisker k [pos w] [] a) =
      mateMap R P lam u (neg w :: v) p q a := by
  have h := (duals R P).mate_whisker (lam := lam + R.seqWeight v) [w] [] ha
  have h' := toA_congr (u := u) h
    (by
      simpa [StrandDuals.dualPath, TwoKacMoody.strandDuals] using (duals R P).mate_mem
        (show (qA R).whisker k [pos w] [] a ∈ (qA R).diagrams k ((w :: p).map pos)
          ((w :: q).map pos) by simpa using whisker_mem_diagrams [pos w] [] ha))
    (by
      simpa [StrandDuals.dualPath, TwoKacMoody.strandDuals] using
        whisker_mem_diagrams [] [neg w] (mateBetween_list_mem (P := P) ha))
  simpa [mateMap_apply, StrandDuals.dualPath, TwoKacMoody.strandDuals, whisker_whisker] using h'

/-- A strand added on the right of a combination stands on the left of its mate. -/
lemma mateMap_whisker_right (w : I) (ha : a ∈ (qA R).diagrams k (p.map pos) (q.map pos)) :
    mateMap R P lam u v (p ++ [w]) (q ++ [w]) ((qA R).whisker k [] [pos w] a) =
      mateMap R P lam (u ++ [neg w]) v p q a := by
  have h := (duals R P).mate_whisker (lam := lam + R.seqWeight v) [] [w] ha
  have h' := toA_congr (u := u) h
    (by
      simpa [StrandDuals.dualPath, TwoKacMoody.strandDuals] using (duals R P).mate_mem
        (show (qA R).whisker k [] [pos w] a ∈ (qA R).diagrams k ((p ++ [w]).map pos)
          ((q ++ [w]).map pos) by simpa using whisker_mem_diagrams [] [pos w] ha))
    (by
      simpa [StrandDuals.dualPath, TwoKacMoody.strandDuals] using
        whisker_mem_diagrams [neg w] [] (mateBetween_list_mem (P := P) ha))
  simpa [mateMap_apply, StrandDuals.dualPath, TwoKacMoody.strandDuals, whisker_whisker] using h'

/-! ### Mates of dots and crossings -/

variable (R P lam) in
/-- The crossing of downward strands from `F_i F_j` to `F_j F_i`: the mate of the crossing. -/
def tauD (u : SignedSequence I) (i j : I) (v : SignedSequence I) : (A R P).Arrows lam :=
  etaA R P lam u j (neg i :: neg j :: v) *
    etaA R P lam (u ++ [neg j]) i (pos j :: neg i :: neg j :: v) *
    tauA R P lam (u ++ [neg j, neg i]) i j (neg i :: neg j :: v) *
    epsA R P lam (u ++ [neg j, neg i, pos j]) i (neg j :: v) *
    epsA R P lam (u ++ [neg j, neg i]) j v

lemma e_mul_tauD {x u v : SignedSequence I} {i j : I} (h : x = u ++ neg i :: neg j :: v) :
    e R P lam x * tauD R P lam u i j v = tauD R P lam u i j v := by
  simp only [tauD, mul_assoc]
  rw [e_mul_el_mul (by simp [h, Generator.source])]

lemma tauD_mul_e {x u v : SignedSequence I} {i j : I} (h : x = u ++ neg j :: neg i :: v) :
    tauD R P lam u i j v * e R P lam x = tauD R P lam u i j v := by
  simp only [tauD, mul_assoc]
  rw [el_mul_e (by simp [h, Generator.target])]

lemma dot_mem (l : List I) (i : I) (r : List I) :
    (qA R).slice k (l.map pos) (.dot i) (r.map pos) ∈
      (qA R).diagrams k ((l ++ i :: r).map pos) ((l ++ i :: r).map pos) :=
  slice_mem_diagrams_of_eq _ _ _ (by simp [Generator.source]) (by simp [Generator.target])

lemma cross_mem (l : List I) (i j : I) (r : List I) :
    (qA R).slice k (l.map pos) (.cross i j) (r.map pos) ∈
      (qA R).diagrams k ((l ++ i :: j :: r).map pos) ((l ++ j :: i :: r).map pos) :=
  slice_mem_diagrams_of_eq _ _ _ (by simp [Generator.source]) (by simp [Generator.target])

/-- The mate of a dot is the downward dot. -/
lemma mateMap_dot (u v : SignedSequence I) (i : I) :
    mateMap R P lam u v [i] [i] ((qA R).slice k [] (.dot i) []) = xD R P lam u i v := by
  rw [mateMap_apply, ← e_mul_xD (x := u ++ dualPath [i] ++ v) (by simp [dualPath])]
  congr 1
  rw [StrandDuals.mate_apply]
  simp [mateBetween, StrandDuals.pathUnit, StrandDuals.pathCounit,
    StrandDuals.dualPath, TwoKacMoody.strandDuals, whisker_slice, xD, mul_assoc]

/-- The mate of a crossing is the downward crossing. -/
lemma mateMap_cross (u v : SignedSequence I) (i j : I) :
    mateMap R P lam u v [i, j] [j, i] ((qA R).slice k [] (.cross i j) []) =
      tauD R P lam u i j v := by
  rw [mateMap_apply, ← e_mul_tauD (x := u ++ dualPath [j, i] ++ v) (by simp [dualPath])]
  congr 1
  rw [StrandDuals.mate_apply]
  simp [mateBetween, StrandDuals.pathUnit, StrandDuals.pathCounit,
    StrandDuals.dualPath, TwoKacMoody.strandDuals, whisker_slice, tauD, mul_assoc]

lemma mateMap_dot_left (u v : SignedSequence I) (i j : I) :
    mateMap R P lam u v [i, j] [i, j] ((qA R).slice k [] (.dot i) [pos j]) =
      xD R P lam (u ++ [neg j]) i v := by
  have h := mateMap_whisker_right (P := P) (lam := lam) (u := u) (v := v) j
    (dot_mem (k := k) (R := R) [] i [])
  simpa [whisker_slice, mateMap_dot] using h

lemma mateMap_dot_right (u v : SignedSequence I) (i j : I) :
    mateMap R P lam u v [i, j] [i, j] ((qA R).slice k [pos i] (.dot j) []) =
      xD R P lam u j (neg i :: v) := by
  have h := mateMap_whisker_left (P := P) (lam := lam) (u := u) (v := v) i
    (dot_mem (k := k) (R := R) [] j [])
  simpa [whisker_slice, mateMap_dot] using h

lemma mateMap_cross_left (u v : SignedSequence I) (i j l : I) :
    mateMap R P lam u v [i, j, l] [j, i, l] ((qA R).slice k [] (.cross i j) [pos l]) =
      tauD R P lam (u ++ [neg l]) i j v := by
  have h := mateMap_whisker_right (P := P) (lam := lam) (u := u) (v := v) l
    (cross_mem (k := k) (R := R) [] i j [])
  simpa [whisker_slice, mateMap_cross] using h

lemma mateMap_cross_right (u v : SignedSequence I) (i j l : I) :
    mateMap R P lam u v [i, j, l] [i, l, j] ((qA R).slice k [pos i] (.cross j l) []) =
      tauD R P lam u j l (neg i :: v) := by
  have h := mateMap_whisker_left (P := P) (lam := lam) (u := u) (v := v) i
    (cross_mem (k := k) (R := R) [] j l [])
  simpa [whisker_slice, mateMap_cross] using h

lemma mateMap_dot_one (u v : SignedSequence I) (i j l : I) :
    mateMap R P lam u v [i, j, l] [i, j, l] ((qA R).slice k [] (.dot i) [pos j, pos l]) =
      xD R P lam (u ++ [neg l, neg j]) i v := by
  have h := mateMap_whisker_right (P := P) (lam := lam) (u := u) (v := v) l
    (dot_mem (k := k) (R := R) [] i [j])
  simpa [whisker_slice, mateMap_dot_left] using h

lemma mateMap_dot_two (u v : SignedSequence I) (i j l : I) :
    mateMap R P lam u v [i, j, l] [i, j, l] ((qA R).slice k [pos i] (.dot j) [pos l]) =
      xD R P lam (u ++ [neg l]) j (neg i :: v) := by
  have h := mateMap_whisker_left (P := P) (lam := lam) (u := u) (v := v) i
    (dot_mem (k := k) (R := R) [] j [l])
  simpa [whisker_slice, mateMap_dot_left] using h

lemma mateMap_dot_three (u v : SignedSequence I) (i j l : I) :
    mateMap R P lam u v [i, j, l] [i, j, l] ((qA R).slice k [pos i, pos j] (.dot l) []) =
      xD R P lam u l (neg j :: neg i :: v) := by
  have h := mateMap_whisker_left (P := P) (lam := lam) (u := u) (v := v) i
    (dot_mem (k := k) (R := R) [j] l [])
  simpa [whisker_slice, mateMap_dot_right] using h

/-! ### Relations of downward strands -/

/-- Two downward dots on different strands commute. -/
lemma xD_commute {u v r l : SignedSequence I} {a b : I} (m : SignedSequence I)
    (hr : r = m ++ neg b :: v) (hl : l = u ++ neg a :: m) :
    Commute (xD R P lam u a r) (xD R P lam l b v) := by
  subst hr hl
  have h1 := el_mul_xD (R := R) (P := P) (lam := lam) (g := .unit a) (u := u)
    (r := neg a :: m ++ neg b :: v) (l := u ++ neg a :: pos a :: neg a :: m) (i := b) (v := v)
    (neg a :: m) (by simp) (by simp [Generator.target])
  have h2 := el_mul_xD (R := R) (P := P) (lam := lam) (g := .dot a) (u := u ++ [neg a])
    (r := neg a :: m ++ neg b :: v) (l := u ++ neg a :: pos a :: neg a :: m) (i := b) (v := v)
    (neg a :: m) (by simp) (by simp [Generator.target])
  have h3 := el_mul_xD (R := R) (P := P) (lam := lam) (g := .counit a) (u := u ++ [neg a])
    (r := m ++ neg b :: v) (l := u ++ neg a :: m) (i := b) (v := v) m
    (by simp) (by simp [Generator.target])
  simp only [Generator.source, List.append_assoc, List.cons_append, List.nil_append,
    List.append_nil] at h1 h2 h3
  rw [xD, Commute, SemiconjBy, mul_assoc, mul_assoc, mul_assoc, h3,
    ← mul_assoc (el R P lam (u ++ [neg a]) (.dot a) _) (xD R P lam _ b v), h2, mul_assoc,
    ← mul_assoc (el R P lam u (.unit a) _) (xD R P lam _ b v), h1, mul_assoc]

open scoped Classical in
/-- The right one of two downward dots moves through their crossing. -/
lemma xD_mul_tauD_right (u : SignedSequence I) (i j : I) (v : SignedSequence I) :
    xD R P lam (u ++ [neg i]) j v * tauD R P lam u i j v =
      tauD R P lam u i j v * xD R P lam u j (neg i :: v) +
        if i = j then e R P lam (u ++ neg i :: neg j :: v) else 0 := by
  have hc : (qA R).slice k [] (.cross i j) [] ∈
      (qA R).diagrams k ([i, j].map pos) ([j, i].map pos) := cross_mem [] i j []
  have hd : (qA R).slice k [pos i] (.dot j) [] ∈
      (qA R).diagrams k ([i, j].map pos) ([i, j].map pos) := dot_mem [i] j []
  have hd' : (qA R).slice k [] (.dot j) [pos i] ∈
      (qA R).diagrams k ([j, i].map pos) ([j, i].map pos) := dot_mem [] j [i]
  rcases eq_or_ne i j with rfl | hij
  · have h := mateMap_relation (P := P) (lam := lam) (u := u) (v := v) (p := [i, i]) (q := [i, i])
      fun w => Relation.nilHeckeRight (Q := P.Q) (deg := Generator.degree R) w i
    rw [map_sub, map_sub, dotAt, dotAt, mateMap_mul hc hd', mateMap_mul hd hc, mateMap_dot_left,
      mateMap_dot_right, mateMap_cross, mateMap_one] at h
    rw [if_pos rfl, ← sub_eq_iff_eq_add']
    simpa [dualPath, sub_eq_zero] using h
  · have h := mateMap_relation (P := P) (lam := lam) (u := u) (v := v) (p := [i, j]) (q := [j, i])
      fun w => Relation.dotSlideRight (Q := P.Q) (deg := Generator.degree R) w hij
    rw [map_sub, dotAt, dotAt, mateMap_mul hc hd', mateMap_mul hd hc, mateMap_dot_left,
      mateMap_dot_right, mateMap_cross] at h
    rw [if_neg hij, add_zero]
    exact (sub_eq_zero.1 h).symm

open scoped Classical in
/-- The left one of two downward dots moves through their crossing. -/
lemma xD_mul_tauD_left (u : SignedSequence I) (i j : I) (v : SignedSequence I) :
    xD R P lam u i (neg j :: v) * tauD R P lam u i j v =
      tauD R P lam u i j v * xD R P lam (u ++ [neg j]) i v -
        if i = j then e R P lam (u ++ neg i :: neg j :: v) else 0 := by
  have hc : (qA R).slice k [] (.cross i j) [] ∈
      (qA R).diagrams k ([i, j].map pos) ([j, i].map pos) := cross_mem [] i j []
  have hd : (qA R).slice k [] (.dot i) [pos j] ∈
      (qA R).diagrams k ([i, j].map pos) ([i, j].map pos) := dot_mem [] i [j]
  have hd' : (qA R).slice k [pos j] (.dot i) [] ∈
      (qA R).diagrams k ([j, i].map pos) ([j, i].map pos) := dot_mem [j] i []
  rcases eq_or_ne i j with rfl | hij
  · have h := mateMap_relation (P := P) (lam := lam) (u := u) (v := v) (p := [i, i]) (q := [i, i])
      fun w => Relation.nilHeckeLeft (Q := P.Q) (deg := Generator.degree R) w i
    rw [map_sub, map_sub, dotAt, dotAt, mateMap_mul hc hd', mateMap_mul hd hc, mateMap_dot_left,
      mateMap_dot_right, mateMap_cross, mateMap_one, sub_eq_zero] at h
    rw [if_pos rfl, eq_sub_iff_add_eq', ← eq_sub_iff_add_eq]
    simpa [dualPath, eq_comm] using h
  · have h := mateMap_relation (P := P) (lam := lam) (u := u) (v := v) (p := [i, j]) (q := [j, i])
      fun w => Relation.dotSlideLeft (Q := P.Q) (deg := Generator.degree R) w hij
    rw [map_sub, dotAt, dotAt, mateMap_mul hc hd', mateMap_mul hd hc, mateMap_dot_left,
      mateMap_dot_right, mateMap_cross] at h
    rw [if_neg hij, sub_zero]
    exact (sub_eq_zero.1 h).symm

/-- The identity of a path commutes with the dot on one of its downward strands. -/
lemma commute_e_xD {x u : SignedSequence I} {i : I} {v : SignedSequence I}
    (h : x = u ++ neg i :: v) : Commute (e R P lam x) (xD R P lam u i v) := by
  rw [Commute, SemiconjBy, xD_mul_e h, e_mul_xD h]

/-- The two downward crossings of a pair compose to the polynomial in the downward dots. -/
lemma tauD_mul_tauD (u : SignedSequence I) (a b : I) (v : SignedSequence I) :
    tauD R P lam u a b v * tauD R P lam u b a v =
      e R P lam (u ++ neg a :: neg b :: v) *
        KLR.evalPair (P.Q a b) (xD R P lam u a (neg b :: v))
          (xD R P lam (u ++ [neg a]) b v) := by
  have hc : (qA R).slice k [] (.cross b a) [] ∈
      (qA R).diagrams k ([b, a].map pos) ([a, b].map pos) := cross_mem [] b a []
  have hc' : (qA R).slice k [] (.cross a b) [] ∈
      (qA R).diagrams k ([a, b].map pos) ([b, a].map pos) := cross_mem [] a b []
  have hx : (qA R).slice k [] (.dot b) [pos a] ∈
      (qA R).diagrams k ([b, a].map pos) ([b, a].map pos) := dot_mem [] b [a]
  have hy : (qA R).slice k [pos b] (.dot a) [] ∈
      (qA R).diagrams k ([b, a].map pos) ([b, a].map pos) := dot_mem [b] a []
  have h := mateMap_relation (P := P) (lam := lam) (u := u) (v := v) (p := [b, a]) (q := [b, a])
    fun w => Relation.crossSquare (Q := P.Q) (deg := Generator.degree R) w b a
  rw [map_sub, sub_eq_zero, mateMap_mul hc hc', mateMap_cross, mateMap_cross] at h
  have hd : dualPath [b, a] = [neg a, neg b] := rfl
  have hcomm := xD_commute (R := R) (P := P) (lam := lam) (u := u) (v := v) (a := a) (b := b)
    (r := neg b :: v) (l := u ++ [neg a]) [] rfl rfl
  rw [h, ← P.Q_swap b a, KLR.evalPair_rename_swap _ hcomm, KLR.evalPair, KLR.evalPair, map_sum,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [map_smul, mul_smul_comm, dotAt, dotAt, mateMap_mul (pow_mem_diagrams hx (m 0))
    (pow_mem_diagrams hy (m 1)), mateMap_pow hx, mateMap_pow hy, mateMap_dot_left,
    mateMap_dot_right, hd]
  refine congrArg (MvPolynomial.coeff m (P.Q b a) • ·) ?_
  simp only [List.append_assoc, List.cons_append, List.nil_append]
  rw [mul_assoc, ← mul_assoc (_ ^ m 1),
    ← ((commute_e_xD (R := R) (P := P) (lam := lam) rfl).pow_right (m 1)).eq, ← mul_assoc,
    ← mul_assoc, e_mul_e, mul_assoc, (hcomm.pow_pow (m 1) (m 0)).eq]

/-- The braid move of downward strands. -/
lemma tauD_braid (u : SignedSequence I) (i j l : I) (hil : i = l → i = j) (v : SignedSequence I) :
    tauD R P lam u i j (neg l :: v) * tauD R P lam (u ++ [neg j]) i l v *
        tauD R P lam u j l (neg i :: v) =
      tauD R P lam (u ++ [neg i]) j l v * tauD R P lam u i l (neg j :: v) *
        tauD R P lam (u ++ [neg l]) i j v := by
  have m1 : (qA R).slice k [] (.cross i j) [pos l] ∈
      (qA R).diagrams k ([i, j, l].map pos) ([j, i, l].map pos) := cross_mem [] i j [l]
  have m2 : (qA R).slice k [pos j] (.cross i l) [] ∈
      (qA R).diagrams k ([j, i, l].map pos) ([j, l, i].map pos) := cross_mem [j] i l []
  have m3 : (qA R).slice k [] (.cross j l) [pos i] ∈
      (qA R).diagrams k ([j, l, i].map pos) ([l, j, i].map pos) := cross_mem [] j l [i]
  have n1 : (qA R).slice k [pos i] (.cross j l) [] ∈
      (qA R).diagrams k ([i, j, l].map pos) ([i, l, j].map pos) := cross_mem [i] j l []
  have n2 : (qA R).slice k [] (.cross i l) [pos j] ∈
      (qA R).diagrams k ([i, l, j].map pos) ([l, i, j].map pos) := cross_mem [] i l [j]
  have n3 : (qA R).slice k [pos l] (.cross i j) [] ∈
      (qA R).diagrams k ([l, i, j].map pos) ([l, j, i].map pos) := cross_mem [l] i j []
  have h := mateMap_relation (P := P) (lam := lam) (u := u) (v := v) (p := [i, j, l])
    (q := [l, j, i]) fun w => Relation.braid (Q := P.Q) (deg := Generator.degree R) w i j l hil
  rw [map_sub, sub_eq_zero, mateMap_mul (mul_mem_diagrams m1 m2) m3, mateMap_mul m1 m2,
    mateMap_mul (mul_mem_diagrams n1 n2) n3, mateMap_mul n1 n2, mateMap_cross_left,
    mateMap_cross_right, mateMap_cross_left, mateMap_cross_right, mateMap_cross_left,
    mateMap_cross_right] at h
  rw [mul_assoc, mul_assoc]
  exact h.symm

/-- The two braid words of downward strands around a colour between two equal others. -/
lemma tauD_braidDifference (u : SignedSequence I) {i j : I} (hij : i ≠ j) (v : SignedSequence I) :
    tauD R P lam (u ++ [neg i]) j i v * tauD R P lam u i i (neg j :: v) *
          tauD R P lam (u ++ [neg i]) i j v -
        tauD R P lam u i j (neg i :: v) * tauD R P lam (u ++ [neg j]) i i v *
          tauD R P lam u j i (neg i :: v) =
      e R P lam (u ++ neg i :: neg j :: neg i :: v) *
        KLR.dividedDiff (P.Q i j) (xD R P lam u i (neg j :: neg i :: v))
          (xD R P lam (u ++ [neg i]) j (neg i :: v)) (xD R P lam (u ++ [neg i, neg j]) i v) := by
  have m1 : (qA R).slice k [] (.cross i j) [pos i] ∈
      (qA R).diagrams k ([i, j, i].map pos) ([j, i, i].map pos) := cross_mem [] i j [i]
  have m2 : (qA R).slice k [pos j] (.cross i i) [] ∈
      (qA R).diagrams k ([j, i, i].map pos) ([j, i, i].map pos) := cross_mem [j] i i []
  have m3 : (qA R).slice k [] (.cross j i) [pos i] ∈
      (qA R).diagrams k ([j, i, i].map pos) ([i, j, i].map pos) := cross_mem [] j i [i]
  have n1 : (qA R).slice k [pos i] (.cross j i) [] ∈
      (qA R).diagrams k ([i, j, i].map pos) ([i, i, j].map pos) := cross_mem [i] j i []
  have n2 : (qA R).slice k [] (.cross i i) [pos j] ∈
      (qA R).diagrams k ([i, i, j].map pos) ([i, i, j].map pos) := cross_mem [] i i [j]
  have n3 : (qA R).slice k [pos i] (.cross i j) [] ∈
      (qA R).diagrams k ([i, i, j].map pos) ([i, j, i].map pos) := cross_mem [i] i j []
  have hx : (qA R).slice k [] (.dot i) [pos j, pos i] ∈
      (qA R).diagrams k ([i, j, i].map pos) ([i, j, i].map pos) := dot_mem [] i [j, i]
  have hy : (qA R).slice k [pos i] (.dot j) [pos i] ∈
      (qA R).diagrams k ([i, j, i].map pos) ([i, j, i].map pos) := dot_mem [i] j [i]
  have hz : (qA R).slice k [pos i, pos j] (.dot i) [] ∈
      (qA R).diagrams k ([i, j, i].map pos) ([i, j, i].map pos) := dot_mem [i, j] i []
  have h := mateMap_relation (P := P) (lam := lam) (u := u) (v := v) (p := [i, j, i])
    (q := [i, j, i]) fun w => Relation.braidDifference (Q := P.Q) (deg := Generator.degree R) w hij
  rw [map_sub, map_sub, sub_eq_zero, mateMap_mul (mul_mem_diagrams m1 m2) m3, mateMap_mul m1 m2,
    mateMap_mul (mul_mem_diagrams n1 n2) n3, mateMap_mul n1 n2, mateMap_cross_left,
    mateMap_cross_right, mateMap_cross_left, mateMap_cross_right, mateMap_cross_left,
    mateMap_cross_right] at h
  rw [mul_assoc, mul_assoc, h, KLR.dividedDiff, map_sum, KLR.dividedDiff, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  have hd : dualPath [i, j, i] = [neg i, neg j, neg i] := rfl
  rw [map_smul, mul_smul_comm, Finset.sum_mul, Finset.sum_mul, map_sum, Finset.mul_sum,
    ← Finset.sum_range_reflect _ (m 0)]
  refine congrArg (MvPolynomial.coeff m (P.Q i j) • ·) ?_
  refine Finset.sum_congr rfl fun n hn => ?_
  rw [Finset.mem_range] at hn
  simp only [show m 0 - 1 - (m 0 - 1 - n) = n by omega, dotAt]
  rw [mateMap_mul
      (mul_mem_diagrams (pow_mem_diagrams hx (m 0 - 1 - n)) (pow_mem_diagrams hz n))
      (pow_mem_diagrams hy (m 1)),
    mateMap_mul (pow_mem_diagrams hx (m 0 - 1 - n)) (pow_mem_diagrams hz n),
    mateMap_pow hx (m 0 - 1 - n), mateMap_pow hy (m 1), mateMap_pow hz n, mateMap_dot_one,
    mateMap_dot_two, mateMap_dot_three, hd]
  simp only [List.append_assoc, List.cons_append, List.nil_append]
  set E := e R P lam (u ++ neg i :: neg j :: neg i :: v)
  set y1 := xD R P lam u i (neg j :: neg i :: v)
  set y2 := xD R P lam (u ++ [neg i]) j (neg i :: v)
  set y3 := xD R P lam (u ++ [neg i, neg j]) i v
  have c2 : Commute E y2 := commute_e_xD (by simp)
  have c1 : Commute E y1 := commute_e_xD (by simp)
  have h12 : Commute y1 y2 := xD_commute [] rfl rfl
  have h23 : Commute y2 y3 := xD_commute [] rfl (by simp)
  have absorb : ∀ {a : (A R P).Arrows lam}, Commute E a → ∀ c, E * a * (E * c) = E * (a * c) :=
    fun {a} ha c => by
      rw [← mul_assoc (E * a) E c, mul_assoc E a E, ← ha.eq, ← mul_assoc E E a, e_mul_e,
        mul_assoc]
  rw [absorb (c1.pow_right _), absorb (c2.pow_right _),
    ((h12.symm.pow_pow (m 1) n).mul_right (h23.pow_pow (m 1) (m 0 - 1 - n))).eq]

end TwoKacMoody.Brundan

end Canon

end
