import Canon.Other.Proofs.DiagramAlgebra.KLR.Reflection
import Canon.Other.Proofs.DiagramAlgebra.PresentedTwoCategory.Congruence
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.KLR.GradedMaps
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.PresentedTwoCategory.PathRing

/-!
# Strands satisfying the KLR relations

In a presented linear 2-category let strands of labels indexed by colours carry dots and crossings,
with the degrees and relations of the KLR algebra at every object. Then `R(ν)` maps, preserving
degrees, to the 2-arrows between the sequences of these strands of weight `ν`.

## Main definitions

* `Canon.TwoPresentation.KLRStrands`: the strands and their relations.
* `Canon.TwoPresentation.KLRStrands.toPathRing`: the algebra map.
-/

noncomputable section

namespace Canon

universe w

variable {I X L k : Type*} [AddCommGroup X] [CommRing k] {D : CartanDatum I}

namespace TwoPresentation

open KLR
open GradedTwoQuiver hiding degree source target

/-- Strands of a presented 2-category with dots and crossings that satisfy the KLR relations. -/
structure KLRStrands (S : TwoPresentation.{w} k L X ℤ) (P : KLRParameters D k) where
  /-- The label of the strand of a colour. -/
  letter : I → L
  /-- The dot. -/
  dot : I → S.quiver.Gen
  /-- The crossing from `i j` to `j i`. -/
  cross : I → I → S.quiver.Gen
  source_dot (i : I) : S.quiver.source (dot i) = [letter i]
  target_dot (i : I) : S.quiver.target (dot i) = [letter i]
  source_cross (i j : I) : S.quiver.source (cross i j) = [letter i, letter j]
  target_cross (i j : I) : S.quiver.target (cross i j) = [letter j, letter i]
  degree_dot (x : X) (i : I) : S.quiver.degree x (dot i) = D.dot i i
  degree_cross (x : X) (i j : I) : S.quiver.degree x (cross i j) = -D.dot i j
  nilHeckeLeft (x : X) (i : I) : S.Congr x [letter i, letter i] [letter i, letter i]
    (S.quiver.slice k [] (dot i) [letter i] * S.quiver.slice k [] (cross i i) [] -
      S.quiver.slice k [] (cross i i) [] * S.quiver.slice k [letter i] (dot i) []) 1
  nilHeckeRight (x : X) (i : I) : S.Congr x [letter i, letter i] [letter i, letter i]
    (S.quiver.slice k [] (cross i i) [] * S.quiver.slice k [] (dot i) [letter i] -
      S.quiver.slice k [letter i] (dot i) [] * S.quiver.slice k [] (cross i i) []) 1
  dotSlideLeft (x : X) {i j : I} (h : i ≠ j) : S.Congr x [letter i, letter j] [letter j, letter i]
    (S.quiver.slice k [] (dot i) [letter j] * S.quiver.slice k [] (cross i j) [])
    (S.quiver.slice k [] (cross i j) [] * S.quiver.slice k [letter j] (dot i) [])
  dotSlideRight (x : X) {i j : I} (h : i ≠ j) : S.Congr x [letter i, letter j] [letter j, letter i]
    (S.quiver.slice k [letter i] (dot j) [] * S.quiver.slice k [] (cross i j) [])
    (S.quiver.slice k [] (cross i j) [] * S.quiver.slice k [] (dot j) [letter i])
  crossSquare (x : X) (i j : I) : S.Congr x [letter i, letter j] [letter i, letter j]
    (S.quiver.slice k [] (cross i j) [] * S.quiver.slice k [] (cross j i) [])
    (evalPair (P.Q i j) (S.quiver.slice k [] (dot i) [letter j])
      (S.quiver.slice k [letter i] (dot j) []))
  braid (x : X) (i j l : I) (h : i = l → i = j) :
    S.Congr x [letter i, letter j, letter l] [letter l, letter j, letter i]
      (S.quiver.slice k [] (cross i j) [letter l] * S.quiver.slice k [letter j] (cross i l) [] *
        S.quiver.slice k [] (cross j l) [letter i])
      (S.quiver.slice k [letter i] (cross j l) [] * S.quiver.slice k [] (cross i l) [letter j] *
        S.quiver.slice k [letter l] (cross i j) [])
  braidDifference (x : X) {i j : I} (h : i ≠ j) :
    S.Congr x [letter i, letter j, letter i] [letter i, letter j, letter i]
      (S.quiver.slice k [] (cross i j) [letter i] * S.quiver.slice k [letter j] (cross i i) [] *
          S.quiver.slice k [] (cross j i) [letter i] -
        S.quiver.slice k [letter i] (cross j i) [] * S.quiver.slice k [] (cross i i) [letter j] *
          S.quiver.slice k [letter i] (cross i j) [])
      (dividedDiff (P.Q i j) (S.quiver.slice k [] (dot i) [letter j, letter i])
        (S.quiver.slice k [letter i] (dot j) [letter i])
        (S.quiver.slice k [letter i, letter j] (dot i) []))

namespace KLRStrands

variable {S : TwoPresentation.{w} k L X ℤ} {P : KLRParameters D k} (K : S.KLRStrands P) {lam : X}
  {ν : I →₀ ℕ}

/-- The strands of a colour sequence. -/
def sequence (K : S.KLRStrands P) (s : Seq ν) : List L := s.1.map K.letter

/-- The dot in position `a` on strand strands with the colours `l`, zero if there is none. -/
def strandDot (K : S.KLRStrands P) (l : List I) (a : ℕ) : S.quiver.DiagramAlgebra k :=
  match l[a]? with
  | some i => S.quiver.slice k ((l.take a).map K.letter) (K.dot i) ((l.drop (a + 1)).map K.letter)
  | none => 0

/-- The crossing in positions `a`, `a + 1` on strand strands with the colours `l` at the bottom,
zero if there is none. -/
def strandCrossing (K : S.KLRStrands P) (l : List I) (a : ℕ) : S.quiver.DiagramAlgebra k :=
  match l[a]?, l[a + 1]? with
  | some i, some j =>
    S.quiver.slice k ((l.take a).map K.letter) (K.cross i j) ((l.drop (a + 2)).map K.letter)
  | _, _ => 0

lemma strandDot_append (l₁ l₂ : List I) (i : I) {a : ℕ} (ha : a = l₁.length) :
    K.strandDot (l₁ ++ i :: l₂) a =
      S.quiver.slice k (l₁.map K.letter) (K.dot i) (l₂.map K.letter) := by
  subst ha
  simp [strandDot, List.drop_append, List.drop_eq_nil_of_le]

lemma strandCrossing_append (l₁ l₂ : List I) (i j : I) {a : ℕ} (ha : a = l₁.length) :
    K.strandCrossing (l₁ ++ i :: j :: l₂) a =
      S.quiver.slice k (l₁.map K.letter) (K.cross i j) (l₂.map K.letter) := by
  subst ha
  simp [strandCrossing, List.drop_append, List.drop_eq_nil_of_le]

lemma strandDot_of_le (l : List I) {a : ℕ} (h : l.length ≤ a) : K.strandDot l a = 0 := by
  rw [strandDot, List.getElem?_eq_none h]

lemma strandCrossing_of_le (l : List I) {a : ℕ} (h : l.length ≤ a + 1) :
    K.strandCrossing l a = 0 := by
  rw [strandCrossing, List.getElem?_eq_none h]
  cases l[a]? <;> rfl

lemma exists_eq_append (l : List I) {a : ℕ} (h : a < l.length) :
    ∃ (l₁ : List I) (i : I) (l₂ : List I), l = l₁ ++ i :: l₂ ∧ a = l₁.length :=
  ⟨l.take a, l[a], l.drop (a + 1), by simp, by simp; omega⟩

lemma exists_eq_append_pair (l : List I) {a : ℕ} (h : a + 1 < l.length) :
    ∃ (l₁ : List I) (i j : I) (l₂ : List I), l = l₁ ++ i :: j :: l₂ ∧ a = l₁.length :=
  ⟨l.take a, l[a], l[a + 1], l.drop (a + 2), by
    rw [← List.drop_eq_getElem_cons, ← List.drop_eq_getElem_cons, List.take_append_drop],
    by simp; omega⟩

lemma strandDot_mem (lam : X) (l : List I) (a : ℕ) :
    K.strandDot l a ∈
      S.quiver.homogeneousDiagrams k lam (l.map K.letter) (l.map K.letter) (dotDegree D l a) := by
  rcases lt_or_ge a l.length with h | h
  · obtain ⟨l₁, i, l₂, rfl, ha⟩ := exists_eq_append l h
    rw [K.strandDot_append l₁ l₂ i ha]
    refine slice_mem_homogeneousDiagrams _ _ _ (by simp [K.source_dot]) (by simp [K.target_dot]) ?_
    simp [K.degree_dot, dotDegree, ha]
  · rw [K.strandDot_of_le l h]
    exact Submodule.zero_mem _

lemma strandCrossing_mem (lam : X) (l : List I) (a : ℕ) :
    K.strandCrossing l a ∈ S.quiver.homogeneousDiagrams k lam (l.map K.letter)
      ((swapAt l a).map K.letter) (crossingDegree D l a) := by
  rcases lt_or_ge (a + 1) l.length with h | h
  · obtain ⟨l₁, i, j, l₂, rfl, ha⟩ := exists_eq_append_pair l h
    rw [K.strandCrossing_append l₁ l₂ i j ha]
    subst ha
    rw [swapAt_append]
    refine slice_mem_homogeneousDiagrams _ _ _ (by simp [K.source_cross])
        (by simp [K.target_cross]) ?_
    simp [K.degree_cross, crossingDegree]
  · rw [K.strandCrossing_of_le l h]
    exact Submodule.zero_mem _

/-- Two generators on separate groups of strands slide past each other. -/
lemma congr_slice_slide (u m v : List L) (g h : S.quiver.Gen) {x y : List L}
    (hx : u ++ S.quiver.source g ++ m ++ S.quiver.source h ++ v = x)
        (hy : u ++ S.quiver.target g ++ m ++ S.quiver.target h ++ v = y) :
    S.Congr lam x y
      (S.quiver.slice k u g (m ++ S.quiver.source h ++ v) * S.quiver.slice k (u ++ S.quiver.target g ++ m) h v)
      (S.quiver.slice k (u ++ S.quiver.source g ++ m) h v *
        S.quiver.slice k u g (m ++ S.quiver.target h ++ v)) := by
  subst hx hy
  simpa [whisker_slice] using TwoPresentation.slide (S := S) (lam := lam) (u := u) (m := m)
      (v := v)
    (slice_mem_diagrams (k := k) [] g []) (slice_mem_diagrams (k := k) [] h [])

section relations

variable {l₁ l₂ : List I}

lemma congr_strand_tau_sq (i j : I) :
    S.Congr lam ((l₁ ++ i :: j :: l₂).map K.letter) ((l₁ ++ i :: j :: l₂).map K.letter)
      (K.strandCrossing (l₁ ++ i :: j :: l₂) l₁.length *
        K.strandCrossing (l₁ ++ j :: i :: l₂) l₁.length)
      (evalPair (P.Q i j) (K.strandDot (l₁ ++ i :: j :: l₂) l₁.length)
        (K.strandDot (l₁ ++ i :: j :: l₂) (l₁.length + 1))) := by
  have h := ((K.crossSquare
      (lam + S.quiver.pathWeight (l₂.map K.letter)) i j)).whisker (l₁.map K.letter)
          (l₂.map K.letter)
  have e : (l₁ ++ i :: j :: l₂) = (l₁ ++ [i]) ++ j :: l₂ := by simp
  rw [K.strandCrossing_append _ _ _ _ rfl, K.strandCrossing_append _ _ _ _ rfl,
    K.strandDot_append _ _ _ rfl]
  conv_rhs => rw [e, K.strandDot_append _ _ _ (by simp)]
  simpa [whisker_slice] using h

open scoped Classical in
lemma congr_strand_tau_mul_x (i j : I) :
    S.Congr lam ((l₁ ++ j :: i :: l₂).map K.letter) ((l₁ ++ i :: j :: l₂).map K.letter)
      (K.strandCrossing (l₁ ++ j :: i :: l₂) l₁.length *
          K.strandDot (l₁ ++ i :: j :: l₂) l₁.length -
        K.strandDot (l₁ ++ j :: i :: l₂) (l₁.length + 1) *
          K.strandCrossing (l₁ ++ j :: i :: l₂) l₁.length)
      (if i = j then 1 else 0) := by
  have e : (l₁ ++ j :: i :: l₂) = (l₁ ++ [j]) ++ i :: l₂ := by simp
  have h1 : K.strandDot (l₁ ++ j :: i :: l₂) (l₁.length + 1) =
      S.quiver.slice k ((l₁ ++ [j]).map K.letter) (K.dot i) (l₂.map K.letter) := by
    rw [e, K.strandDot_append _ _ _ (by simp)]
  rw [K.strandCrossing_append _ _ _ _ rfl, K.strandDot_append _ _ _ rfl, h1]
  rcases eq_or_ne i j with rfl | hij
  · have h := ((K.nilHeckeRight
      (lam + S.quiver.pathWeight (l₂.map K.letter)) i)).whisker (l₁.map K.letter) (l₂.map K.letter)
    rw [if_pos rfl]
    simpa [whisker_slice] using h
  · have h := ((K.dotSlideRight
      (lam + S.quiver.pathWeight (l₂.map K.letter)) hij.symm)).whisker (l₁.map K.letter)
          (l₂.map K.letter)
    rw [if_neg hij]
    have h' := h.symm
    simpa [whisker_slice, Congr] using h'

open scoped Classical in
lemma congr_strand_x_mul_tau (i j : I) :
    S.Congr lam ((l₁ ++ j :: i :: l₂).map K.letter) ((l₁ ++ i :: j :: l₂).map K.letter)
      (K.strandDot (l₁ ++ j :: i :: l₂) l₁.length *
          K.strandCrossing (l₁ ++ j :: i :: l₂) l₁.length -
        K.strandCrossing (l₁ ++ j :: i :: l₂) l₁.length *
          K.strandDot (l₁ ++ i :: j :: l₂) (l₁.length + 1))
      (if i = j then 1 else 0) := by
  have e : (l₁ ++ i :: j :: l₂) = (l₁ ++ [i]) ++ j :: l₂ := by simp
  have h1 : K.strandDot (l₁ ++ i :: j :: l₂) (l₁.length + 1) =
      S.quiver.slice k ((l₁ ++ [i]).map K.letter) (K.dot j) (l₂.map K.letter) := by
    rw [e, K.strandDot_append _ _ _ (by simp)]
  rw [K.strandCrossing_append _ _ _ _ rfl, K.strandDot_append _ _ _ rfl, h1]
  rcases eq_or_ne i j with rfl | hij
  · have h := ((K.nilHeckeLeft
      (lam + S.quiver.pathWeight (l₂.map K.letter)) i)).whisker (l₁.map K.letter) (l₂.map K.letter)
    rw [if_pos rfl]
    simpa [whisker_slice] using h
  · have h := ((K.dotSlideLeft
      (lam + S.quiver.pathWeight (l₂.map K.letter)) hij.symm)).whisker (l₁.map K.letter)
          (l₂.map K.letter)
    rw [if_neg hij]
    simpa [whisker_slice, Congr] using h

open scoped Classical in
lemma congr_strand_braid (i j l : I) :
    S.Congr lam ((l₁ ++ l :: j :: i :: l₂).map K.letter)
      ((l₁ ++ i :: j :: l :: l₂).map K.letter)
      (K.strandCrossing (l₁ ++ l :: j :: i :: l₂) l₁.length *
          K.strandCrossing (l₁ ++ j :: l :: i :: l₂) (l₁.length + 1) *
          K.strandCrossing (l₁ ++ j :: i :: l :: l₂) l₁.length -
        K.strandCrossing (l₁ ++ l :: j :: i :: l₂) (l₁.length + 1) *
          K.strandCrossing (l₁ ++ l :: i :: j :: l₂) l₁.length *
          K.strandCrossing (l₁ ++ i :: l :: j :: l₂) (l₁.length + 1))
      (if i = l then dividedDiff (P.Q i j) (K.strandDot (l₁ ++ i :: j :: l :: l₂) l₁.length)
        (K.strandDot (l₁ ++ i :: j :: l :: l₂) (l₁.length + 1))
        (K.strandDot (l₁ ++ i :: j :: l :: l₂) (l₁.length + 2)) else 0) := by
  have c : ∀ (a b p : I) (t : List I), K.strandCrossing (l₁ ++ a :: b :: p :: t) (l₁.length + 1) =
      S.quiver.slice k ((l₁ ++ [a]).map K.letter) (K.cross b p)
          (t.map K.letter) := fun a b p t => by
    rw [show l₁ ++ a :: b :: p :: t = (l₁ ++ [a]) ++ b :: p :: t by simp,
      K.strandCrossing_append _ _ _ _ (by simp)]
  have d₁ : K.strandDot (l₁ ++ i :: j :: l :: l₂) (l₁.length + 1) =
      S.quiver.slice k ((l₁ ++ [i]).map K.letter) (K.dot j) ((l :: l₂).map K.letter) := by
    rw [show l₁ ++ i :: j :: l :: l₂ = (l₁ ++ [i]) ++ j :: l :: l₂ by simp,
      K.strandDot_append _ _ _ (by simp)]
  have d₂ : K.strandDot (l₁ ++ i :: j :: l :: l₂) (l₁.length + 2) =
      S.quiver.slice k ((l₁ ++ [i, j]).map K.letter) (K.dot l) (l₂.map K.letter) := by
    rw [show l₁ ++ i :: j :: l :: l₂ = (l₁ ++ [i, j]) ++ l :: l₂ by simp,
      K.strandDot_append _ _ _ (by simp)]
  rw [c, c, c, K.strandCrossing_append _ _ _ _ rfl, K.strandCrossing_append _ _ _ _ rfl,
    K.strandCrossing_append _ _ _ _ rfl, K.strandDot_append _ _ _ rfl, d₁, d₂]
  by_cases hb : l = i → l = j
  · have h := ((K.braid
      (lam + S.quiver.pathWeight (l₂.map K.letter)) l j i hb)).whisker (l₁.map K.letter)
          (l₂.map K.letter)
    have hz : (if i = l then dividedDiff (P.Q i j)
        (S.quiver.slice k (l₁.map K.letter) (K.dot i) ((j :: l :: l₂).map K.letter))
        (S.quiver.slice k ((l₁ ++ [i]).map K.letter) (K.dot j) ((l :: l₂).map K.letter))
        (S.quiver.slice k ((l₁ ++ [i, j]).map K.letter) (K.dot l) (l₂.map K.letter))
        else 0) = 0 := by
      rcases eq_or_ne i l with rfl | hil
      · obtain rfl := hb rfl
        simp [P.Q_self]
      · rw [if_neg hil]
    rw [hz]
    simpa [whisker_slice, Congr] using h
  · obtain ⟨rfl, hij⟩ : l = i ∧ l ≠ j := Classical.not_imp.1 hb
    have h := ((K.braidDifference
      (lam + S.quiver.pathWeight (l₂.map K.letter)) hij)).whisker (l₁.map K.letter)
          (l₂.map K.letter)
    rw [if_pos rfl]
    simpa [whisker_slice, map_dividedDiff] using h

end relations

section map

variable (lam ν)

/-- The 2-morphisms of all degrees between the sequences of strands of weight `ν`. -/
abbrev StrandRing :=
  open scoped Classical in S.PathRing lam (K.sequence (ν := ν))

variable {lam ν}

/-- The class of a single combination of diagrams between two sequences of strands. -/
def strandHom (s t : Seq ν) (a : S.quiver.DiagramAlgebra k)
    (ha : a ∈ S.quiver.diagrams k (K.sequence s) (K.sequence t)) : K.StrandRing lam ν :=
  open scoped Classical in PathRing.mk (PathRing.single s t a ha)

lemma strandHom_eq_iff {s t : Seq ν} {a b : S.quiver.DiagramAlgebra k}
    (ha : a ∈ S.quiver.diagrams k (K.sequence s) (K.sequence t))
    (hb : b ∈ S.quiver.diagrams k (K.sequence s) (K.sequence t)) :
    K.strandHom (lam := lam) s t a ha = K.strandHom s t b hb ↔
      S.Congr lam (K.sequence s) (K.sequence t) a b :=
  open scoped Classical in PathRing.mk_single_eq_iff ha hb

variable (lam) in
/-- The values of the map on the generators. -/
def strandGen : Gen ν → K.StrandRing lam ν
  | .e s => K.strandHom s s 1 (one_mem_diagrams _)
  | .x a => ∑ s, K.strandHom s s (K.strandDot s.1 a)
      (homogeneousDiagrams_le _ _ _ _ (K.strandDot_mem lam s.1 a))
  | .tau a => ∑ s, K.strandHom s (s.swap a) (K.strandCrossing s.1 a)
      (homogeneousDiagrams_le _ _ _ _ (K.strandCrossing_mem lam s.1 a))

open scoped Classical in
lemma strandHom_mul {s t t' u : Seq ν} {a b : S.quiver.DiagramAlgebra k}
    (ha : a ∈ S.quiver.diagrams k (K.sequence s) (K.sequence t))
    (hb : b ∈ S.quiver.diagrams k (K.sequence t') (K.sequence u)) (h : t = t') :
    K.strandHom (lam := lam) s t a ha * K.strandHom t' u b hb =
      K.strandHom s u (a * b) (mul_mem_diagrams ha (h ▸ hb)) := by
  subst h
  rw [strandHom, strandHom, ← map_mul, PathRing.single_mul_single]
  rfl

open scoped Classical in
lemma strandHom_mul_of_ne {s t t' u : Seq ν} {a b : S.quiver.DiagramAlgebra k}
    (ha : a ∈ S.quiver.diagrams k (K.sequence s) (K.sequence t))
    (hb : b ∈ S.quiver.diagrams k (K.sequence t') (K.sequence u)) (h : t ≠ t') :
    K.strandHom (lam := lam) s t a ha * K.strandHom t' u b hb = 0 := by
  rw [strandHom, strandHom, ← map_mul, PathRing.single_mul_single_of_ne h, map_zero]

lemma strandGen_x_mul (a : ℕ) {s t : Seq ν} {r : S.quiver.DiagramAlgebra k}
    (hr : r ∈ S.quiver.diagrams k (K.sequence s) (K.sequence t)) :
    K.strandGen lam (Gen.x a) * K.strandHom s t r hr =
      K.strandHom s t (K.strandDot s.1 a * r)
        (mul_mem_diagrams (homogeneousDiagrams_le _ _ _ _ (K.strandDot_mem lam s.1 a)) hr) := by
  rw [strandGen, Finset.sum_mul, Finset.sum_eq_single s]
  · rw [K.strandHom_mul _ _ rfl]
  · exact fun b _ hb => K.strandHom_mul_of_ne _ _ hb
  · simp

lemma strandGen_tau_mul (a : ℕ) {s u t : Seq ν} {r : S.quiver.DiagramAlgebra k}
    (hr : r ∈ S.quiver.diagrams k (K.sequence s) (K.sequence t)) (hu : u.swap a = s) :
    K.strandGen lam (Gen.tau a) * K.strandHom s t r hr =
      K.strandHom u t (K.strandCrossing u.1 a * r) (mul_mem_diagrams
        (homogeneousDiagrams_le _ _ _ _ (K.strandCrossing_mem lam u.1 a)) (by
          show r ∈ S.quiver.diagrams k ((u.swap a).1.map K.letter) _
          rw [hu]; exact hr)) := by
  rw [strandGen, Finset.sum_mul, Finset.sum_eq_single u]
  · rw [K.strandHom_mul _ _ hu]
  · exact fun b _ hb => K.strandHom_mul_of_ne _ _ fun h => hb (by
      rw [← Seq.swap_swap b a, h, ← hu, Seq.swap_swap])
  · simp

open scoped Classical in
lemma sum_strandHom_one : ∑ s : Seq ν, K.strandHom (lam := lam) s s 1
    (one_mem_diagrams _) = 1 :=
  PathRing.sum_unit

lemma strand_ext {p q : K.StrandRing lam ν}
    (h : ∀ s, p * K.strandHom s s 1 (one_mem_diagrams _) =
      q * K.strandHom s s 1 (one_mem_diagrams _)) : p = q := by
  rw [← mul_one p, ← mul_one q, ← K.sum_strandHom_one, Finset.mul_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun s _ => h s

open scoped Classical in
/-- Diagonal matrices of combinations of diagrams. -/
def strandDiagonal :
    (∀ s : Seq ν, S.endDiagrams (K.sequence s)) →ₐ[k] K.StrandRing lam ν :=
  PathRing.mk.comp
    { toFun := fun f => ⟨Matrix.diagonal fun s => (f s : S.quiver.DiagramAlgebra k),
        fun s t => by
          rw [Matrix.diagonal_apply]
          split_ifs with h
          · subst h; exact (f s).2
          · exact Submodule.zero_mem _⟩
      map_one' := Subtype.ext (by simp)
      map_mul' := fun f g => Subtype.ext (by simp)
      map_zero' := Subtype.ext (by simp)
      map_add' := fun f g => Subtype.ext (by simp)
      commutes' := fun c => Subtype.ext (by
        ext s t
        simp [Matrix.diagonal_apply, Matrix.algebraMap_matrix_apply]) }

open scoped Classical in
lemma strandDiagonal_mul (f : ∀ s : Seq ν, S.endDiagrams (K.sequence s))
    {s t : Seq ν} {r : S.quiver.DiagramAlgebra k}
    (hr : r ∈ S.quiver.diagrams k (K.sequence s) (K.sequence t)) :
    K.strandDiagonal (lam := lam) f * K.strandHom s t r hr =
      K.strandHom s t ((f s : S.quiver.DiagramAlgebra k) * r) (mul_mem_diagrams (f s).2 hr) := by
  show PathRing.mk _ * _ = _
  rw [strandHom, strandHom, ← map_mul]
  refine congrArg _ (Subtype.ext ?_)
  show Matrix.diagonal _ * Matrix.single s t r = Matrix.single s t _
  ext a b
  rw [Matrix.diagonal_mul]
  by_cases h : s = a ∧ t = b
  · obtain ⟨rfl, rfl⟩ := h; simp
  · simp [h]

/-- The dot in position `a` on every strand K.sequence. -/
def strandDots (a : ℕ) (s : Seq ν) : S.endDiagrams (K.sequence s) :=
  ⟨K.strandDot s.1 a, homogeneousDiagrams_le _ _ _ _ (K.strandDot_mem (0 : X) s.1 a)⟩

open scoped Classical in
lemma strandGen_x (a : ℕ) :
    K.strandGen lam (Gen.x a) = K.strandDiagonal (ν := ν) (K.strandDots a) := by
  refine K.strand_ext fun s => ?_
  rw [K.strandGen_x_mul, K.strandDiagonal_mul]
  rfl

lemma strandGen_x_out {a : ℕ} (h : size ν ≤ a) : K.strandGen lam (Gen.x a : Gen ν) = 0 := by
  rw [K.strandGen_x, ← map_zero (K.strandDiagonal (lam := lam) (ν := ν))]
  exact congrArg _ (funext fun s => Subtype.ext (K.strandDot_of_le s.1 (by rwa [Seq.length_eq])))

lemma strandHom_zero (s t : Seq ν) :
    K.strandHom (lam := lam) s t 0 (Submodule.zero_mem _) = 0 := by
  classical
  rw [strandHom, ← map_zero (PathRing.mk (S := S) (lam := lam)
    (π := K.sequence (ν := ν)))]
  exact congrArg _ (Subtype.ext (Matrix.single_zero _ _))

lemma strandHom_sub {s t : Seq ν} {a b : S.quiver.DiagramAlgebra k}
    (ha : a ∈ S.quiver.diagrams k (K.sequence s) (K.sequence t))
    (hb : b ∈ S.quiver.diagrams k (K.sequence s) (K.sequence t)) :
    K.strandHom (lam := lam) s t a ha - K.strandHom s t b hb =
      K.strandHom s t (a - b) (sub_mem ha hb) := by
  classical
  rw [strandHom, strandHom, ← map_sub]
  refine congrArg _ (Subtype.ext ?_)
  show Matrix.single s t a - Matrix.single s t b = Matrix.single s t (a - b)
  ext u v
  by_cases h : s = u ∧ t = v
  · obtain ⟨rfl, rfl⟩ := h; simp
  · simp [h]

lemma strandHom_congr {s t u v : Seq ν} {a b : S.quiver.DiagramAlgebra k}
    {ha : a ∈ S.quiver.diagrams k (K.sequence s) (K.sequence t)}
    {hb : b ∈ S.quiver.diagrams k (K.sequence u) (K.sequence v)}
    (hs : s = u) (ht : t = v)
    (h : S.Congr lam (K.sequence s) (K.sequence t) a b) :
    K.strandHom (lam := lam) s t a ha = K.strandHom u v b hb := by
  subst hs ht
  exact (K.strandHom_eq_iff ha hb).2 h

lemma strandGen_tau_out {a : ℕ} (h : size ν ≤ a + 1) :
    K.strandGen lam (Gen.tau a : Gen ν) = 0 := by
  rw [strandGen]
  refine Finset.sum_eq_zero fun s _ => ?_
  simp only [K.strandCrossing_of_le s.1 (show s.1.length ≤ a + 1 by rwa [Seq.length_eq])]
  exact K.strandHom_zero _ _

lemma tau_mul_tau_one {a b : ℕ} (s : Seq ν) :
    K.strandGen lam (Gen.tau a) * K.strandGen lam (Gen.tau b) *
        K.strandHom s s 1 (one_mem_diagrams _) =
      K.strandHom ((s.swap b).swap a) s
        (K.strandCrossing ((s.swap b).swap a).1 a * (K.strandCrossing (s.swap b).1 b * 1))
        (by
          refine mul_mem_diagrams (homogeneousDiagrams_le _ _ _ _ (K.strandCrossing_mem lam _ a)) ?_
          show _ ∈ S.quiver.diagrams k (K.sequence (((s.swap b).swap a).swap a)) _
          rw [Seq.swap_swap]
          refine mul_mem_diagrams (homogeneousDiagrams_le _ _ _ _ (K.strandCrossing_mem lam _ b)) ?_
          show _ ∈ S.quiver.diagrams k (K.sequence ((s.swap b).swap b)) _
          rw [Seq.swap_swap]
          exact one_mem_diagrams _) := by
  rw [mul_assoc, K.strandGen_tau_mul b _ (Seq.swap_swap s b),
    K.strandGen_tau_mul a _ (Seq.swap_swap (s.swap b) a)]

/-- The data of two separate pairs of neighbouring strands. -/
lemma exists_eq_append_four (l : List I) {a b : ℕ} (h : a + 1 < b) (hb : b + 1 < l.length) :
    ∃ (l₁ : List I) (i j : I) (m : List I) (p q : I) (l₂ : List I),
      l = l₁ ++ i :: j :: (m ++ p :: q :: l₂) ∧ a = l₁.length ∧
        b = (l₁ ++ i :: j :: m).length := by
  obtain ⟨l₁, i, j, r, hl, ha⟩ := exists_eq_append_pair l (a := a) (by omega)
  obtain ⟨m, p, q, l₂, hr, hm⟩ := exists_eq_append_pair r (a := b - a - 2) (by
    subst hl; simp at hb; omega)
  exact ⟨l₁, i, j, m, p, q, l₂, by rw [hl, hr], ha, by simp; omega⟩

lemma congr_strand_tau_mul_tau (l₁ m l₂ : List I) (i j p q : I) :
    S.Congr lam ((l₁ ++ i :: j :: (m ++ p :: q :: l₂)).map K.letter)
      ((l₁ ++ j :: i :: (m ++ q :: p :: l₂)).map K.letter)
      (S.quiver.slice k (l₁.map K.letter) (K.cross i j) ((m ++ p :: q :: l₂).map K.letter) *
        S.quiver.slice k ((l₁ ++ j :: i :: m).map K.letter) (K.cross p q) (l₂.map K.letter))
      (S.quiver.slice k ((l₁ ++ i :: j :: m).map K.letter) (K.cross p q) (l₂.map K.letter) *
        S.quiver.slice k (l₁.map K.letter) (K.cross i j) ((m ++ q :: p :: l₂).map K.letter)) := by
  have h := congr_slice_slide (lam := lam) (l₁.map K.letter) (m.map K.letter)
      (l₂.map K.letter)
    (K.cross i j) (K.cross p q) rfl rfl
  simpa [K.source_dot, K.source_cross, K.target_dot, K.target_cross] using h

lemma congr_strand_tau_mul_x_right (l₁ m l₂ : List I) (i j p : I) :
    S.Congr lam ((l₁ ++ i :: j :: (m ++ p :: l₂)).map K.letter)
      ((l₁ ++ j :: i :: (m ++ p :: l₂)).map K.letter)
      (S.quiver.slice k (l₁.map K.letter) (K.cross i j) ((m ++ p :: l₂).map K.letter) *
        S.quiver.slice k ((l₁ ++ j :: i :: m).map K.letter) (K.dot p) (l₂.map K.letter))
      (S.quiver.slice k ((l₁ ++ i :: j :: m).map K.letter) (K.dot p) (l₂.map K.letter) *
        S.quiver.slice k (l₁.map K.letter) (K.cross i j) ((m ++ p :: l₂).map K.letter)) := by
  have h := congr_slice_slide (lam := lam) (l₁.map K.letter) (m.map K.letter)
      (l₂.map K.letter)
    (K.cross i j) (K.dot p) rfl rfl
  simpa [K.source_dot, K.source_cross, K.target_dot, K.target_cross] using h

lemma congr_strand_tau_mul_x_left (l₁ m l₂ : List I) (i j p : I) :
    S.Congr lam ((l₁ ++ p :: (m ++ i :: j :: l₂)).map K.letter)
      ((l₁ ++ p :: (m ++ j :: i :: l₂)).map K.letter)
      (S.quiver.slice k (l₁.map K.letter) (K.dot p) ((m ++ i :: j :: l₂).map K.letter) *
        S.quiver.slice k ((l₁ ++ p :: m).map K.letter) (K.cross i j) (l₂.map K.letter))
      (S.quiver.slice k ((l₁ ++ p :: m).map K.letter) (K.cross i j) (l₂.map K.letter) *
        S.quiver.slice k (l₁.map K.letter) (K.dot p) ((m ++ j :: i :: l₂).map K.letter)) := by
  have h := congr_slice_slide (lam := lam) (l₁.map K.letter) (m.map K.letter)
      (l₂.map K.letter)
    (K.dot p) (K.cross i j) rfl rfl
  simpa [K.source_dot, K.source_cross, K.target_dot, K.target_cross] using h

lemma strandGen_rel_x_mul_x (a b : ℕ) :
    K.strandGen lam (Gen.x a : Gen ν) * K.strandGen lam (Gen.x b) =
      K.strandGen lam (Gen.x b) * K.strandGen lam (Gen.x a) := by
  wlog hab : a < b generalizing a b
  · rcases Nat.lt_or_eq_of_le (not_lt.1 hab) with h | h
    · exact (this b a h).symm
    · subst h; rfl
  refine K.strand_ext fun s => ?_
  rw [mul_assoc, K.strandGen_x_mul, K.strandGen_x_mul, mul_assoc, K.strandGen_x_mul,
      K.strandGen_x_mul]
  refine K.strandHom_congr rfl rfl ?_
  rw [mul_one, mul_one]
  rcases lt_or_ge b s.1.length with hb | hb
  · obtain ⟨l₁, i, r, hl, ha⟩ := exists_eq_append s.1 (a := a) (by omega)
    obtain ⟨m, p, l₂, hr, hm⟩ := exists_eq_append r (a := b - a - 1) (by
      rw [hl] at hb; simp at hb; omega)
    subst hr
    have e : l₁ ++ i :: (m ++ p :: l₂) = (l₁ ++ i :: m) ++ p :: l₂ := by simp
    rw [hl, K.strandDot_append _ _ _ ha, e, K.strandDot_append _ _ _ (by simp; omega)]
    have h := congr_slice_slide (lam := lam) (l₁.map K.letter) (m.map K.letter)
      (l₂.map K.letter) (K.dot i) (K.dot p) rfl rfl
    simpa [sequence, hl, K.source_dot, K.source_cross, K.target_dot, K.target_cross] using h
  · simp [K.strandDot_of_le _ hb, Congr.refl]

lemma strandGen_rel_tau_mul_tau {a b : ℕ} (hab : a + 1 < b) :
    K.strandGen lam (Gen.tau a : Gen ν) * K.strandGen lam (Gen.tau b) =
      K.strandGen lam (Gen.tau b) * K.strandGen lam (Gen.tau a) := by
  rcases lt_or_ge (b + 1) (size ν) with hb | hb
  swap
  · rw [K.strandGen_tau_out hb, mul_zero, zero_mul]
  refine K.strand_ext fun s => ?_
  obtain ⟨l₁, i, j, m, p, q, l₂, hl, ha, hb'⟩ :=
    exists_eq_append_four s.1 hab (by rwa [Seq.length_eq])
  have hlb : s.1 = (l₁ ++ i :: j :: m) ++ p :: q :: l₂ := by simp [hl]
  have hsb := Seq.swap_val_append hlb hb'
  have hsa := Seq.swap_val_append hl ha
  have hsba : ((s.swap b).swap a).1 = l₁ ++ j :: i :: (m ++ q :: p :: l₂) :=
    Seq.swap_val_append (by simp [hsb]) ha
  have hsab : ((s.swap a).swap b).1 = l₁ ++ j :: i :: (m ++ q :: p :: l₂) := by
    rw [Seq.swap_val_append (l₁ := l₁ ++ j :: i :: m) (l₂ := l₂) (i := p) (j := q) (by simp [hsa])
      (by simpa using hb')]
    simp
  rw [K.tau_mul_tau_one, K.tau_mul_tau_one]
  refine K.strandHom_congr (Seq.ext (hsba.trans hsab.symm)) rfl ?_
  have e : l₁ ++ i :: j :: (m ++ q :: p :: l₂) = (l₁ ++ i :: j :: m) ++ q :: p :: l₂ := by simp
  have e' : l₁ ++ j :: i :: (m ++ q :: p :: l₂) = (l₁ ++ j :: i :: m) ++ q :: p :: l₂ := by simp
  have hb'' : b = (l₁ ++ j :: i :: m).length := by simpa using hb'
  rw [mul_one, mul_one, hsba, hsab, hsb, hsa, K.strandCrossing_append _ _ _ _ hb',
    K.strandCrossing_append _ _ _ _ ha, e', K.strandCrossing_append _ _ _ _ hb'',
    K.strandCrossing_append _ _ _ _ ha]
  have h := K.congr_strand_tau_mul_tau (lam := lam) l₁ m l₂ j i q p
  simpa [sequence, hsba, hl] using h

lemma strandGen_rel_tau_mul_x {a b : ℕ} (h : b ≠ a) (h' : b ≠ a + 1) :
    K.strandGen lam (Gen.tau a : Gen ν) * K.strandGen lam (Gen.x b) =
      K.strandGen lam (Gen.x b) * K.strandGen lam (Gen.tau a) := by
  rcases lt_or_ge (a + 1) (size ν) with ha | ha
  swap
  · rw [K.strandGen_tau_out ha, mul_zero, zero_mul]
  rcases lt_or_ge b (size ν) with hb | hb
  swap
  · rw [K.strandGen_x_out hb, mul_zero, zero_mul]
  refine K.strand_ext fun s => ?_
  rw [mul_assoc, K.strandGen_x_mul, K.strandGen_tau_mul a _ (Seq.swap_swap s a), mul_assoc,
    K.strandGen_tau_mul a _ (Seq.swap_swap s a), K.strandGen_x_mul]
  refine K.strandHom_congr rfl rfl ?_
  rw [mul_one, mul_one]
  rcases lt_or_ge b a with hba | hba
  · obtain ⟨l₁, p, r, hl, hb'⟩ := exists_eq_append s.1 (a := b) (by rw [Seq.length_eq]; omega)
    obtain ⟨m, i, j, l₂, hr, hm⟩ := exists_eq_append_pair r (a := a - b - 1) (by
      have := congrArg List.length hl; simp at this; omega)
    subst hr
    have e : ∀ u v, l₁ ++ p :: (m ++ u :: v :: l₂) = (l₁ ++ p :: m) ++ u :: v :: l₂ := fun u v => by
      simp
    have ha' : a = (l₁ ++ p :: m).length := by simp; omega
    have hsa : (s.swap a).1 = l₁ ++ p :: (m ++ j :: i :: l₂) := by
      rw [Seq.swap_val_append (hl.trans (e i j)) ha', e j i]
    rw [hsa, hl, K.strandDot_append _ _ _ hb', K.strandDot_append _ _ _ hb', e j i,
      K.strandCrossing_append _ _ _ _ ha']
    have h := (K.congr_strand_tau_mul_x_left (lam := lam) l₁ m l₂ j i
        p).symm
    simpa [sequence, hsa, hl] using h
  · obtain ⟨l₁, i, j, r, hl, ha'⟩ := exists_eq_append_pair s.1 (a := a) (by
      rw [Seq.length_eq]; omega)
    obtain ⟨m, p, l₂, hr, hm⟩ := exists_eq_append r (a := b - a - 2) (by
      have := congrArg List.length hl; simp at this; omega)
    subst hr
    have e : ∀ u v, l₁ ++ u :: v :: (m ++ p :: l₂) = (l₁ ++ u :: v :: m) ++ p :: l₂ := fun u v => by
      simp
    have hsa := Seq.swap_val_append hl ha'
    have hb' : ∀ u v : I, b = (l₁ ++ u :: v :: m).length := fun u v => by simp; omega
    rw [hsa, hl, K.strandCrossing_append _ _ _ _ ha', e i j, K.strandDot_append _ _ _ (hb' i j),
      e j i, K.strandDot_append _ _ _ (hb' j i)]
    have h := K.congr_strand_tau_mul_x_right (lam := lam) l₁ m l₂ j i p
    simpa [sequence, hsa, hl] using h

lemma evalPair_strandDots (p : MvPolynomial (Fin 2) k) (a b : ℕ) (s : Seq ν) :
    ((evalPair p (K.strandDots a) (K.strandDots b) s :
      S.endDiagrams (K.sequence s)) : S.quiver.DiagramAlgebra k) =
      evalPair p (K.strandDot s.1 a) (K.strandDot s.1 b) :=
  map_evalPair ((S.endDiagrams (K.sequence s)).val.comp
    (Pi.evalAlgHom k (fun t : Seq ν => S.endDiagrams (K.sequence t)) s)) p _ _

lemma dividedDiff_strandDots (p : MvPolynomial (Fin 2) k) (a b c : ℕ) (s : Seq ν) :
    ((dividedDiff p (K.strandDots a) (K.strandDots b) (K.strandDots c) s :
      S.endDiagrams (K.sequence s)) : S.quiver.DiagramAlgebra k) =
      dividedDiff p (K.strandDot s.1 a) (K.strandDot s.1 b) (K.strandDot s.1 c) :=
  map_dividedDiff ((S.endDiagrams (K.sequence s)).val.comp
    (Pi.evalAlgHom k (fun t : Seq ν => S.endDiagrams (K.sequence t)) s)) p _ _
        _

variable {s : Seq ν} {l₁ l₂ : List I} {i j l : I}

open scoped Classical in
lemma strandGen_rel_tau_mul_x_left (hs : s.1 = l₁ ++ i :: j :: l₂) :
    (K.strandGen lam (Gen.tau l₁.length : Gen ν) * K.strandGen lam (Gen.x l₁.length) -
        K.strandGen lam (Gen.x (l₁.length + 1)) * K.strandGen lam (Gen.tau l₁.length)) *
          K.strandGen lam (Gen.e s) = if i = j then K.strandGen lam (Gen.e s) else 0 := by
  have hw := Seq.swap_val_append hs rfl
  rw [show K.strandGen lam (Gen.e s) = K.strandHom s s 1 (one_mem_diagrams _) from rfl, sub_mul,
    mul_assoc, mul_assoc, K.strandGen_x_mul, K.strandGen_tau_mul _ _ (Seq.swap_swap s _),
    K.strandGen_tau_mul _ _ (Seq.swap_swap s _), K.strandGen_x_mul, K.strandHom_sub]
  rcases eq_or_ne i j with rfl | hij
  · rw [if_pos rfl]
    refine K.strandHom_congr (Seq.ext (hw.trans hs.symm)) rfl ?_
    rw [mul_one, mul_one, hw, hs]
    simpa [sequence, hw, hs] using
      K.congr_strand_tau_mul_x (lam := lam) (l₁ := l₁) (l₂ := l₂) i i
  · rw [if_neg hij, ← K.strandHom_zero (lam := lam) (s.swap l₁.length) s]
    refine K.strandHom_congr rfl rfl ?_
    rw [mul_one, mul_one, hw, hs]
    simpa [sequence, hw, hs, hij] using
      K.congr_strand_tau_mul_x (lam := lam) (l₁ := l₁) (l₂ := l₂) i j

open scoped Classical in
lemma strandGen_rel_x_mul_tau_left (hs : s.1 = l₁ ++ i :: j :: l₂) :
    (K.strandGen lam (Gen.x l₁.length : Gen ν) * K.strandGen lam (Gen.tau l₁.length) -
        K.strandGen lam (Gen.tau l₁.length) * K.strandGen lam (Gen.x (l₁.length + 1))) *
          K.strandGen lam (Gen.e s) = if i = j then K.strandGen lam (Gen.e s) else 0 := by
  have hw := Seq.swap_val_append hs rfl
  rw [show K.strandGen lam (Gen.e s) = K.strandHom s s 1 (one_mem_diagrams _) from rfl, sub_mul,
    mul_assoc, mul_assoc, K.strandGen_x_mul, K.strandGen_tau_mul _ _ (Seq.swap_swap s _),
    K.strandGen_tau_mul _ _ (Seq.swap_swap s _), K.strandGen_x_mul, K.strandHom_sub]
  rcases eq_or_ne i j with rfl | hij
  · rw [if_pos rfl]
    refine K.strandHom_congr (Seq.ext (hw.trans hs.symm)) rfl ?_
    rw [mul_one, mul_one, hw, hs]
    simpa [sequence, hw, hs] using
      K.congr_strand_x_mul_tau (lam := lam) (l₁ := l₁) (l₂ := l₂) i i
  · rw [if_neg hij, ← K.strandHom_zero (lam := lam) (s.swap l₁.length) s]
    refine K.strandHom_congr rfl rfl ?_
    rw [mul_one, mul_one, hw, hs]
    simpa [sequence, hw, hs, hij] using
      K.congr_strand_x_mul_tau (lam := lam) (l₁ := l₁) (l₂ := l₂) i j

lemma strandGen_rel_tau_sq (hs : s.1 = l₁ ++ i :: j :: l₂) :
    K.strandGen lam (Gen.tau l₁.length : Gen ν) * K.strandGen lam (Gen.tau l₁.length) *
        K.strandGen lam (Gen.e s) =
      evalPair (P.Q i j) (K.strandGen lam (Gen.x l₁.length))
        (K.strandGen lam (Gen.x (l₁.length + 1))) * K.strandGen lam (Gen.e s) := by
  have hw := Seq.swap_val_append hs rfl
  rw [show K.strandGen lam (Gen.e s) = K.strandHom s s 1 (one_mem_diagrams _) from rfl,
    K.tau_mul_tau_one, K.strandGen_x, K.strandGen_x, ← map_evalPair, K.strandDiagonal_mul]
  refine K.strandHom_congr (Seq.swap_swap s _) rfl ?_
  rw [K.evalPair_strandDots]
  simp only [Seq.swap_swap, mul_one, hw, hs]
  simpa [sequence, hs] using
    K.congr_strand_tau_sq (lam := lam) (l₁ := l₁) (l₂ := l₂) i j

open scoped Classical in
lemma strandGen_rel_braid (hs : s.1 = l₁ ++ i :: j :: l :: l₂) :
    (K.strandGen lam (Gen.tau l₁.length : Gen ν) * K.strandGen lam (Gen.tau (l₁.length + 1)) *
          K.strandGen lam (Gen.tau l₁.length) -
        K.strandGen lam (Gen.tau (l₁.length + 1)) * K.strandGen lam (Gen.tau l₁.length) *
          K.strandGen lam (Gen.tau (l₁.length + 1))) * K.strandGen lam (Gen.e s) =
      if i = l then dividedDiff (P.Q i j) (K.strandGen lam (Gen.x l₁.length))
        (K.strandGen lam (Gen.x (l₁.length + 1))) (K.strandGen lam (Gen.x (l₁.length + 2))) *
          K.strandGen lam (Gen.e s) else 0 := by
  have hw₁ := Seq.swap_val_append (l₂ := l :: l₂) hs rfl
  have hw₂ : (s.swap (l₁.length + 1)).1 = l₁ ++ i :: l :: j :: l₂ := by
    rw [Seq.swap_val_append (l₁ := l₁ ++ [i]) (l₂ := l₂) (i := j) (j := l) (by simp [hs])
      (by simp)]
    simp
  have hw₁₂ : ((s.swap l₁.length).swap (l₁.length + 1)).1 = l₁ ++ j :: l :: i :: l₂ := by
    rw [Seq.swap_val_append (l₁ := l₁ ++ [j]) (l₂ := l₂) (i := i) (j := l) (by simp [hw₁])
      (by simp)]
    simp
  have hw₂₁ := Seq.swap_val_append (l₂ := j :: l₂) hw₂ rfl
  have hu := Seq.swap_val_append (l₂ := i :: l₂) hw₁₂ rfl
  have hu' : (((s.swap (l₁.length + 1)).swap l₁.length).swap (l₁.length + 1)).1 =
      l₁ ++ l :: j :: i :: l₂ := by
    rw [Seq.swap_val_append (l₁ := l₁ ++ [l]) (l₂ := l₂) (i := i) (j := j) (by simp [hw₂₁])
      (by simp)]
    simp
  have huu : ((s.swap (l₁.length + 1)).swap l₁.length).swap (l₁.length + 1) =
      ((s.swap l₁.length).swap (l₁.length + 1)).swap l₁.length := Seq.ext (hu'.trans hu.symm)
  rw [show K.strandGen lam (Gen.e s) = K.strandHom s s 1 (one_mem_diagrams _) from rfl, sub_mul,
    mul_assoc, mul_assoc, mul_assoc, mul_assoc, K.strandGen_tau_mul _ _ (Seq.swap_swap s _),
    K.strandGen_tau_mul _ _ (Seq.swap_swap (s.swap l₁.length) _),
    K.strandGen_tau_mul _ _ (Seq.swap_swap ((s.swap l₁.length).swap (l₁.length + 1)) _),
    K.strandGen_tau_mul _ _ (Seq.swap_swap s _),
    K.strandGen_tau_mul _ _ (Seq.swap_swap (s.swap (l₁.length + 1)) _),
    K.strandGen_tau_mul _ _ (Seq.swap_swap ((s.swap (l₁.length + 1)).swap l₁.length) _)]
  simp only [huu]
  rw [K.strandHom_sub]
  have h := K.congr_strand_braid (lam := lam) (l₁ := l₁) (l₂ := l₂) i j l
  rcases eq_or_ne i l with rfl | hil
  · rw [if_pos rfl, K.strandGen_x, K.strandGen_x, K.strandGen_x, ← map_dividedDiff,
        K.strandDiagonal_mul]
    refine K.strandHom_congr (Seq.ext (hu.trans hs.symm)) rfl ?_
    rw [K.dividedDiff_strandDots]
    simp only [sequence, hu, hw₁, hw₂, hw₁₂, hw₂₁, hs, mul_one, ← mul_assoc]
    simpa using h
  · rw [if_neg hil, ← K.strandHom_zero (lam := lam)
      (((s.swap l₁.length).swap (l₁.length + 1)).swap l₁.length) s]
    refine K.strandHom_congr rfl rfl ?_
    simp only [sequence, hu, hw₁, hw₂, hw₁₂, hw₂₁, hs, mul_one, ← mul_assoc]
    simpa [hil] using h

variable (lam) in
/-- The algebra map from `R(ν)` to the 2-morphisms between sequences of strands: an idempotent goes
to
the identity of its sequence, a dot to a dot and a crossing to a crossing. -/
def toPathRing (ν : I →₀ ℕ) : KLRAlgebra P ν →ₐ[k] K.StrandRing lam ν :=
  KLR.lift (K.strandGen lam) fun p q h => by
    classical
    cases h with
    | e_mul_e s t =>
      simp only [map_mul, apply_ite (FreeAlgebra.lift k (K.strandGen lam)), map_zero,
          FreeAlgebra.lift_ι_apply, strandGen]
      split_ifs with hst
      · subst hst
        rw [K.strandHom_mul _ _ rfl]
        simp only [one_mul]
      · exact K.strandHom_mul_of_ne _ _ hst
    | sum_e => simp only [map_sum, map_one, FreeAlgebra.lift_ι_apply, strandGen,
        K.sum_strandHom_one]
    | x_out a h => simp only [FreeAlgebra.lift_ι_apply, map_zero, K.strandGen_x_out h]
    | tau_out a h => simp only [FreeAlgebra.lift_ι_apply, map_zero, K.strandGen_tau_out h]
    | x_mul_e a s =>
      simp only [map_mul, FreeAlgebra.lift_ι_apply]
      rw [show K.strandGen lam (Gen.e s) = K.strandHom s s 1 (one_mem_diagrams _) from rfl,
        K.strandGen_x_mul, strandGen, Finset.mul_sum, Finset.sum_eq_single s]
      · rw [K.strandHom_mul _ _ rfl]
        simp only [mul_one, one_mul]
      · exact fun b _ hb => K.strandHom_mul_of_ne _ _ (Ne.symm hb)
      · simp
    | tau_mul_e a s =>
      simp only [map_mul, FreeAlgebra.lift_ι_apply]
      rw [show K.strandGen lam (Gen.e s) = K.strandHom s s 1 (one_mem_diagrams _) from rfl,
        show K.strandGen lam (Gen.e (s.swap a)) =
          K.strandHom (s.swap a) (s.swap a) 1 (one_mem_diagrams _) from rfl,
        K.strandGen_tau_mul a _ (Seq.swap_swap s a), strandGen, Finset.mul_sum,
        Finset.sum_eq_single (s.swap a)]
      · rw [K.strandHom_mul _ _ rfl]
        exact K.strandHom_congr rfl (Seq.swap_swap s a).symm
            (Congr.of_eq (by rw [mul_one, one_mul]))
      · exact fun b _ hb => K.strandHom_mul_of_ne _ _ (Ne.symm hb)
      · simp
    | x_mul_x a b =>
      simp only [map_mul, FreeAlgebra.lift_ι_apply]
      exact K.strandGen_rel_x_mul_x a b
    | tau_mul_tau a b h =>
      simp only [map_mul, FreeAlgebra.lift_ι_apply]
      exact K.strandGen_rel_tau_mul_tau h
    | tau_mul_x a b h h' =>
      simp only [map_mul, FreeAlgebra.lift_ι_apply]
      exact K.strandGen_rel_tau_mul_x h h'
    | tau_mul_x_left s l₁ l₂ i j hs =>
      simp only [map_mul, map_sub, apply_ite (FreeAlgebra.lift k (K.strandGen lam)), map_zero,
          FreeAlgebra.lift_ι_apply]
      exact K.strandGen_rel_tau_mul_x_left hs
    | x_mul_tau_left s l₁ l₂ i j hs =>
      simp only [map_mul, map_sub, apply_ite (FreeAlgebra.lift k (K.strandGen lam)), map_zero,
          FreeAlgebra.lift_ι_apply]
      exact K.strandGen_rel_x_mul_tau_left hs
    | tau_sq s l₁ l₂ i j hs =>
      simp only [map_mul, map_evalPair, FreeAlgebra.lift_ι_apply]
      exact K.strandGen_rel_tau_sq hs
    | braid s l₁ l₂ i j l hs =>
      simp only [map_mul, map_sub, apply_ite (FreeAlgebra.lift k (K.strandGen lam)), map_zero,
          map_dividedDiff, FreeAlgebra.lift_ι_apply]
      exact K.strandGen_rel_braid hs

variable (lam)

lemma toPathRing_e (s : Seq ν) :
    K.toPathRing lam ν (e P s) = K.strandHom s s 1 (one_mem_diagrams _) := lift_mk _ _ _

lemma toPathRing_x_mul_e (a : ℕ) (s : Seq ν) :
    K.toPathRing lam ν (x P ν a * e P s) = K.strandHom s s (K.strandDot s.1 a)
      (homogeneousDiagrams_le _ _ _ _ (K.strandDot_mem lam s.1 a)) := by
  rw [map_mul, K.toPathRing_e]
  refine (congrArg (· * _) (lift_mk _ _ _)).trans ((K.strandGen_x_mul a _).trans ?_)
  simp only [mul_one]

lemma toPathRing_tau_mul_e (a : ℕ) (s : Seq ν) :
    K.toPathRing lam ν (tau P ν a * e P s) = K.strandHom (s.swap a) s
      (K.strandCrossing (s.swap a).1 a) (by
        have := homogeneousDiagrams_le _ _ _ _ (K.strandCrossing_mem lam
          (s.swap a).1 a)
        rwa [show swapAt (s.swap a).1 a = s.1 from swapAt_swapAt _ _] at this) := by
  rw [map_mul, K.toPathRing_e]
  refine (congrArg (· * _) (lift_mk _ _ _)).trans
    ((K.strandGen_tau_mul a _ (Seq.swap_swap s a)).trans ?_)
  simp only [mul_one]

open scoped Classical in
/-- The map preserves degrees. -/
theorem toPathRing_mem_homogeneous {n : ℤ} {r : KLRAlgebra P ν} (hr : r ∈ degreePiece P ν n) :
    K.toPathRing lam ν r ∈ PathRing.homogeneous (S := S) n := by
  classical
  refine apply_mem_of_mem_degreePiece (K.toPathRing lam ν) _ (fun t => ?_) (fun a t => ?_)
    (fun a t => ?_) hr
  · rw [K.toPathRing_e]
    exact PathRing.mk_single_mem_homogeneous (one_mem_homogeneousDiagrams lam _)
  · rw [K.toPathRing_x_mul_e]
    refine PathRing.mk_single_mem_homogeneous ?_
    exact K.strandDot_mem lam t.1 a
  · rw [K.toPathRing_tau_mul_e]
    refine PathRing.mk_single_mem_homogeneous ?_
    have h := K.strandCrossing_mem lam (t.swap a).1 a
    rwa [show swapAt (t.swap a).1 a = t.1 from swapAt_swapAt _ _, crossingDegree_swap_self] at h

end map

end KLRStrands

end TwoPresentation

end Canon
