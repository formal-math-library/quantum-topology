import Canon.Other.Proofs.DiagramAlgebra.TwoKacMoody
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.PresentedTwoCategory.ArrowAlgebra

/-!
# Calculating in a 2-Kac–Moody algebra

The generators of the graded 2-Kac–Moody algebra between arbitrary paths, as elements of the algebra
of 2-arrows with a given rightmost weight, and the defining relations as equations between them.
The file also has the interchange of two generators and the absorption of the idempotents of paths.
-/

noncomputable section

namespace Canon

namespace TwoKacMoody.Brundan

open SignedIndex TwoPresentation
open GradedTwoQuiver hiding degree source target

variable {I X k : Type*} [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X] [CommRing k]
  {D : CartanDatum I} {R : RootDatum D X} {P : KLRParameters D k} {lam : X}

variable (R P) in
/-- The presentation of the graded 2-Kac–Moody algebra. -/
abbrev A : TwoPresentation k (SignedIndex I) X ℤ :=
  TwoKacMoody.presentation R.toGeneralized (Generator.degree R) P.Q

variable (R P lam) in
/-- The identity of a path. -/
def e (x : SignedSequence I) : (A R P).Arrows lam := (A R P).idArrow lam x

variable (R P lam) in
/-- A generator between the paths `u` and `v`. -/
def el (u : SignedSequence I) (g : Generator I) (v : SignedSequence I) : (A R P).Arrows lam :=
  (A R P).sliceArrow lam ⟨u, g, v⟩

variable (R) in
/-- The pairing of the coroot of `i` with the weight of the region to the left of the path `v`. -/
def height (lam : X) (i : I) (v : SignedSequence I) : ℤ :=
  R.coroot i (lam + R.seqWeight v)

omit [Module.Free ℤ X] [Module.Finite ℤ X] in
@[simp] lemma height_nil (i : I) : height R lam i [] = R.coroot i lam := by
  simp [height]

omit [Module.Free ℤ X] [Module.Finite ℤ X] in
lemma height_cons_pos (i j : I) (v : SignedSequence I) :
    height R lam i (pos j :: v) = height R lam i v + D.a i j := by
  simp [height, RootDatum.seqWeight, R.coroot_root]
  ring

omit [Module.Free ℤ X] [Module.Finite ℤ X] in
lemma height_cons_neg (i j : I) (v : SignedSequence I) :
    height R lam i (neg j :: v) = height R lam i v - D.a i j := by
  simp [height, RootDatum.seqWeight, R.coroot_root]
  ring

variable (R P lam) in
/-- A combination of diagrams of the 2-Kac–Moody algebra in the algebra of 2-arrows. -/
def toA : (quiver R.toGeneralized (Generator.degree R)).DiagramAlgebra k →ₐ[k] (A R P).Arrows lam :=
  (A R P).toArrows lam

/-- The image of a slice. -/
@[simp] lemma toA_slice (u : SignedSequence I) (g : Generator I) (v : SignedSequence I) :
    toA R P lam ((quiver R.toGeneralized (Generator.degree R)).slice k u g v) =
      el R P lam u g v :=
  toArrows_slice (S := A R P) u g v

/-! ### Absorption and interchange -/

@[simp] lemma e_mul_e (x : SignedSequence I) : e R P lam x * e R P lam x = e R P lam x :=
  idArrow_mul_self x

lemma e_mul_el {x u v : SignedSequence I} {g : Generator I} (h : x = u ++ g.source ++ v) :
    e R P lam x * el R P lam u g v = el R P lam u g v := by
  subst h
  exact idArrow_mul_sliceArrow (S := A R P) ⟨u, g, v⟩

lemma el_mul_e {x u v : SignedSequence I} {g : Generator I} (h : x = u ++ g.target ++ v) :
    el R P lam u g v * e R P lam x = el R P lam u g v := by
  subst h
  exact sliceArrow_mul_idArrow (S := A R P) ⟨u, g, v⟩

lemma e_mul_el_mul {x u v : SignedSequence I} {g : Generator I} (h : x = u ++ g.source ++ v)
    (b : (A R P).Arrows lam) :
    e R P lam x * (el R P lam u g v * b) = el R P lam u g v * b := by
  rw [← mul_assoc, e_mul_el h]

lemma el_mul_e_mul {x u v : SignedSequence I} {g : Generator I} (h : x = u ++ g.target ++ v)
    (b : (A R P).Arrows lam) :
    el R P lam u g v * (e R P lam x * b) = el R P lam u g v * b := by
  rw [← mul_assoc, el_mul_e h]

/-- Two generators separated by the path `m` can be stacked in either order. -/
lemma el_interchange (g h : Generator I) (u m v : SignedSequence I) :
    el R P lam u g (m ++ h.source ++ v) * el R P lam (u ++ g.target ++ m) h v =
      el R P lam (u ++ g.source ++ m) h v * el R P lam u g (m ++ h.target ++ v) := by
  have hg := slice_mem_diagrams (k := k) (Q := (A R P).quiver) [] g []
  have hh := slice_mem_diagrams (k := k) (Q := (A R P).quiver) [] h []
  simp only [List.nil_append, List.append_nil] at hg hh
  have hs := slide (S := A R P) (lam := lam) (u := u) (m := m) (v := v) hg hh
  rw [congr_iff_toArrows] at hs
  · simp only [whisker_slice, List.append_nil, List.nil_append, map_mul] at hs
    erw [toArrows_slice, toArrows_slice, toArrows_slice, toArrows_slice] at hs
    rw [← mul_assoc, ← mul_assoc, ← e] at hs
    rw [← el, ← el, ← el, ← el] at hs
    rwa [e_mul_el (by simp), e_mul_el (by simp)] at hs
  · exact mul_mem_diagrams (by simpa using whisker_mem_diagrams u (m ++ h.source ++ v) hg)
      (by simpa using whisker_mem_diagrams (u ++ g.target ++ m) v hh)
  · exact mul_mem_diagrams
      (y := u ++ g.source ++ m ++ h.target ++ v)
      (by simpa using whisker_mem_diagrams (u ++ g.source ++ m) v hh)
      (by simpa using whisker_mem_diagrams u (m ++ h.target ++ v) hg)

/-- Two generators separated by the path `m`: the right one moves down. -/
lemma el_swap {g h : Generator I} {u v r l : SignedSequence I} (m : SignedSequence I)
    {b : (A R P).Arrows lam} (hr : r = m ++ h.source ++ v) (hl : l = u ++ g.target ++ m) :
    el R P lam u g r * (el R P lam l h v * b) =
      el R P lam (u ++ g.source ++ m) h v * (el R P lam u g (m ++ h.target ++ v) * b) := by
  subst hr hl
  rw [← mul_assoc, el_interchange, mul_assoc]

/-- Two generators separated by the path `m`: the right one moves up. -/
lemma el_swap_symm {g h : Generator I} {u v r l : SignedSequence I} (m : SignedSequence I)
    {b : (A R P).Arrows lam} (hl : l = u ++ g.source ++ m) (hr : r = m ++ h.target ++ v) :
    el R P lam l h v * (el R P lam u g r * b) =
      el R P lam u g (m ++ h.source ++ v) * (el R P lam (u ++ g.target ++ m) h v * b) := by
  subst hr hl
  rw [← mul_assoc, ← el_interchange, mul_assoc]

/-- The form of `el_swap` without a following 2-arrow. -/
lemma el_swap' {g h : Generator I} {u v r l : SignedSequence I} (m : SignedSequence I)
    (hr : r = m ++ h.source ++ v) (hl : l = u ++ g.target ++ m) :
    el R P lam u g r * el R P lam l h v =
      el R P lam (u ++ g.source ++ m) h v * el R P lam u g (m ++ h.target ++ v) := by
  subst hr hl
  exact el_interchange g h u m v

/-- The form of `el_swap_symm` without a following 2-arrow. -/
lemma el_swap_symm' {g h : Generator I} {u v r l : SignedSequence I} (m : SignedSequence I)
    (hl : l = u ++ g.source ++ m) (hr : r = m ++ h.target ++ v) :
    el R P lam l h v * el R P lam u g r =
      el R P lam u g (m ++ h.source ++ v) * el R P lam (u ++ g.target ++ m) h v := by
  subst hr hl
  exact (el_interchange g h u m v).symm

/-- A defining relation, with strands added on both sides. -/
lemma toA_relation {u v s t : SignedSequence I}
    {r : (quiver R.toGeneralized (Generator.degree R)).DiagramAlgebra k}
    (h : Relation R.toGeneralized (Generator.degree R) P.Q (lam + R.seqWeight v) s t r) :
    e R P lam (u ++ s ++ v) *
      toA R P lam ((quiver R.toGeneralized (Generator.degree R)).whisker k u v r) = 0 := by
  rw [toA]
  have hw : (A R P).quiver.pathWeight v = R.seqWeight v := R.toGeneralized_seqWeight v
  rw [e, idArrow_mul_toArrows (whisker_mem_diagrams u v (h.mem_diagrams ..)), arrow_eq_zero_iff]
  exact whisker_mem_relations u v rfl (Congr.of_relation (S := A R P) (hw ▸ h))

end TwoKacMoody.Brundan

end Canon

end
