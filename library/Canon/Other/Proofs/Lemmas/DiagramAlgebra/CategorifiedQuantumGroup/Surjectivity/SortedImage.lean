import Canon.Other.Proofs.Lemmas.DiagramAlgebra.CategorifiedQuantumGroup.DownwardRelations
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.CategorifiedQuantumGroup.Surjectivity.SortedRing
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.CategorifiedQuantumGroup.Surjectivity.SortedWord

/-!
# Sorted words come from the tensor product of KLR algebras

Every sorted word between sorted sequences is the image of a homogeneous element of the tensor
product of `R(ν)`, `R(ν')` and the closed diagrams: a dot or crossing of upward strands is the
image of a generator of `R(ν)`, one of downward strands of a generator of `R(ν')`, and a circle at
the far right that of a closed diagram.

## Main statements

* `Canon.CategorifiedQuantumGroup.exists_sortedMap_eq_single`
-/

noncomputable section

open CategoryTheory TensorProduct

namespace Canon

variable {I X k : Type*} [AddCommGroup X] [Field k] {D : CartanDatum I}
  {R : RootDatum D X} {P : KLRParameters D k} {lam : X}

namespace CategorifiedQuantumGroup

open TwoPresentation KLR SignedIndex
open GradedTwoQuiver hiding degree source target

open scoped Classical

/-- Rotation takes strands added on both sides to the rotated strands on the other sides. -/
lemma rotate_whisker (u v : SignedSequence I) {x y : SignedSequence I}
    {a : (quiver R).DiagramAlgebra k} (ha : a ∈ (quiver R).diagrams k x y) :
    (presentation R P).Congr lam (swapReverse (u ++ (y ++ v))) (swapReverse (u ++ (x ++ v)))
      (rotate k R (u ++ (x ++ v)) (u ++ (y ++ v)) ((quiver R).whisker k u v a))
      ((quiver R).whisker k (swapReverse v) (swapReverse u) (rotate k R x y a)) := by
  have h₁ := rotate_whisker_left (R := R) (P := P) (lam := lam) (k := k) u
    (show (quiver R).whisker k [] v a ∈ (quiver R).diagrams k (x ++ v) (y ++ v) by
      simpa using whisker_mem_diagrams [] v ha)
  have h₂ := (rotate_whisker_right (R := R) (P := P) (lam := lam + R.seqWeight (swapReverse u))
    (k := k) v ha).whisker [] (swapReverse u)
  simp only [whisker_whisker, List.nil_append, List.append_nil] at h₁ h₂
  refine h₁.trans ?_
  simpa [whisker_whisker] using h₂

variable (R P lam) in
/-- The combination of diagrams `a` between sorted paths is the image of a homogeneous element. -/
def IsSortedImage {ν ν' : I →₀ ℕ} (s t : Seq ν × (Seq ν' × Unit))
    (a : (quiver R).DiagramAlgebra k) : Prop :=
  ∃ (n : ℤ) (c : SortedAlgebra R P lam ν ν') (ha : a ∈ (quiver R).homogeneousDiagrams k lam
      (sortedPaths ν ν' s) (sortedPaths ν ν' t) n),
    c ∈ sortedPiece R P lam ν ν' n ∧
      sortedMap R P lam ν ν' c = PathRing.mk
        (PathRing.single (S := presentation R P) s t a (homogeneousDiagrams_le _ _ _ _ ha))

variable {ν ν' : I →₀ ℕ}

lemma IsSortedImage.one (s : Seq ν × (Seq ν' × Unit)) : IsSortedImage R P lam s s 1 := by
  obtain ⟨s₁, s₂, ⟨⟩⟩ := s
  exact ⟨0, e P s₁ ⊗ₜ (e P s₂ ⊗ₜ 1), one_mem_homogeneousDiagrams lam _,
    tmul_mem_tensorPiece (i := 0) (j := 0) (e_mem_degreePiece P s₁)
      (tmul_mem_tensorPiece (i := 0) (j := 0) (e_mem_degreePiece P s₂) SetLike.GradedOne.one_mem),
    sortedMap_e R P lam s₁ s₂⟩

lemma IsSortedImage.mul {s t u : Seq ν × (Seq ν' × Unit)} {a b : (quiver R).DiagramAlgebra k}
    (ha : IsSortedImage R P lam s t a) (hb : IsSortedImage R P lam t u b) :
    IsSortedImage R P lam s u (a * b) := by
  obtain ⟨m, c, ha, hc, e⟩ := ha
  obtain ⟨n, d, hb, hd, e'⟩ := hb
  refine ⟨m + n, c * d, mul_mem_homogeneousDiagrams ha hb rfl,
    SetLike.GradedMul.mul_mem hc hd, ?_⟩
  rw [map_mul, e, e', ← map_mul, PathRing.single_mul_single]

lemma sortedPaths_apply (s : Seq ν) (t : Seq ν') (u : Unit) :
    sortedPaths (I := I) ν ν' (s, (t, u)) = upwardSequence s ++ downwardSequence t :=
  congrArg _ (List.append_nil _)

lemma sortedPaths_eq (s : Seq ν × (Seq ν' × Unit)) :
    sortedPaths ν ν' s = sortedSequence s.1.1 s.2.1.1.reverse := by
  obtain ⟨a, b, c⟩ := s
  rw [sortedPaths_apply]
  simp [ upwardSequence, downwardSequence, swapReverse, List.map_reverse,
    Function.comp_def]

lemma sortedSequence_inj {p q p' q' : List I} (h : sortedSequence p q = sortedSequence p' q') :
    p = p' ∧ q = q' := by
  induction p generalizing p' with
  | nil =>
    cases p' with
    | nil => exact ⟨rfl, List.map_injective_iff.2 (fun a b e => SignedIndex.neg.inj e) h⟩
    | cons i p' => cases q <;> simp [sortedSequence] at h
  | cons i p ih =>
    cases p' with
    | nil => cases q' <;> simp [sortedSequence] at h
    | cons j p' =>
      simp [sortedSequence] at h
      obtain ⟨rfl, rfl⟩ := ih (p' := p') h.2
      exact ⟨by rw [h.1], rfl⟩

/-- An element of `R(ν)` acts on the upward strands. -/
lemma isSortedImage_left {n : ℤ} {c : KLRAlgebra P ν} (hc : c ∈ degreePiece P ν n)
    {s s' : Seq ν} {a : (quiver R).DiagramAlgebra k}
    (ha : a ∈ (quiver R).diagrams k (upwardSequence s) (upwardSequence s'))
    (ha' : a ∈ (quiver R).homogeneousDiagrams k (downwardWeight R lam ν') (upwardSequence s)
      (upwardSequence s') n)
    (e : upwardKLR R P (downwardWeight R lam ν') ν c = upwardHom s s' a ha) (t : Seq ν') :
    IsSortedImage R P lam (s, (t, ())) (s', (t, ()))
      ((quiver R).whisker k [] (downwardSequence t) a) := by
  have hmem : (quiver R).whisker k [] (downwardSequence t) a ∈
      (quiver R).homogeneousDiagrams k lam (sortedPaths ν ν' (s, (t, ())))
        (sortedPaths ν ν' (s', (t, ()))) n := by
    simpa [sortedPaths_apply] using whisker_mem_homogeneousDiagrams (lam := lam) []
      (downwardSequence t)
      (by simpa [downwardSequence] using (downwardWeight_eq (R := R) lam t).symm) ha'
  refine ⟨n, c ⊗ₜ (KLR.e P t ⊗ₜ 1), hmem, ?_, ?_⟩
  · simpa using tmul_mem_tensorPiece hc
      (tmul_mem_tensorPiece (i := 0) (j := 0) (e_mem_degreePiece P t)
        (SetLike.GradedOne.one_mem (A := circlePiece R P lam)))
  have h1 : (1 : CircleRing R P lam) = PathRing.unit () := by
    rw [← PathRing.sum_unit]
    exact Fintype.sum_unique _
  show PathRing.juxtapose _ (upwardKLR R P _ ν c ⊗ₜ
    PathRing.juxtapose (π₂ := emptyPaths (I := I)) (seqWeight_emptyPaths (R := R) P lam)
      (downwardKLR R P lam ν' (KLR.e P t) ⊗ₜ (1 : CircleRing R P lam))) = _
  rw [h1, downwardKLR_e, PathRing.juxtapose_unit, e]
  refine (PathRing.juxtapose_single _ _ (one_mem_diagrams _)).trans
    ((PathRing.mk_single_eq_iff _ _).2 (Congr.of_eq ?_))
  simp

/-- An element of `R(ν')` acts on the downward strands. -/
lemma isSortedImage_right {n : ℤ} {c : KLRAlgebra P ν'} (hc : c ∈ degreePiece P ν' n)
    {t t' : Seq ν'} {b : (quiver R).DiagramAlgebra k}
    (hb : b ∈ (quiver R).diagrams k (downwardSequence t) (downwardSequence t'))
    (hb' : b ∈ (quiver R).homogeneousDiagrams k lam (downwardSequence t) (downwardSequence t') n)
    (e : downwardKLR R P lam ν' c =
      PathRing.mk (PathRing.single (S := presentation R P) t t' b hb)) (s : Seq ν) :
    IsSortedImage R P lam (s, (t, ())) (s, (t', ()))
      ((quiver R).whisker k (upwardSequence s) [] b) := by
  have hmem : (quiver R).whisker k (upwardSequence s) [] b ∈
      (quiver R).homogeneousDiagrams k lam (sortedPaths ν ν' (s, (t, ())))
        (sortedPaths ν ν' (s, (t', ()))) n := by
    simpa [sortedPaths_apply] using whisker_mem_homogeneousDiagrams (lam := lam) (upwardSequence s)
      [] (by simp) hb'
  refine ⟨n, KLR.e P s ⊗ₜ (c ⊗ₜ 1), hmem, ?_, ?_⟩
  · simpa using tmul_mem_tensorPiece (i := 0) (e_mem_degreePiece P s)
      (tmul_mem_tensorPiece (j := 0) hc (SetLike.GradedOne.one_mem (A := circlePiece R P lam)))
  have h1 : (1 : CircleRing R P lam) = PathRing.unit () := by
    rw [← PathRing.sum_unit]
    exact Fintype.sum_unique _
  show PathRing.juxtapose _ (upwardKLR R P _ ν (KLR.e P s) ⊗ₜ
    PathRing.juxtapose (π₂ := emptyPaths (I := I)) (seqWeight_emptyPaths (R := R) P lam)
      (downwardKLR R P lam ν' c ⊗ₜ (1 : CircleRing R P lam))) = _
  rw [h1, upwardKLR_e, e]
  unfold PathRing.unit upwardHom
  rw [PathRing.juxtapose_single, PathRing.juxtapose_single]
  refine (PathRing.mk_single_eq_iff _ _).2 (Congr.of_eq ?_)
  simp

/-- A closed diagram acts at the far right. -/
lemma isSortedImage_circle {n : ℤ} {b : (quiver R).DiagramAlgebra k}
    (hb : b ∈ (quiver R).homogeneousDiagrams k lam [] [] n) (s : Seq ν × (Seq ν' × Unit)) :
    IsSortedImage R P lam s s ((quiver R).whisker k (sortedPaths ν ν' s) [] b) := by
  obtain ⟨s, t, ⟨⟩⟩ := s
  have hmem : (quiver R).whisker k (sortedPaths ν ν' (s, (t, ()))) [] b ∈
      (quiver R).homogeneousDiagrams k lam (sortedPaths ν ν' (s, (t, ())))
        (sortedPaths ν ν' (s, (t, ()))) n := by
    simpa using whisker_mem_homogeneousDiagrams (lam := lam) (sortedPaths ν ν' (s, (t, ()))) []
      (by simp) hb
  refine ⟨n, KLR.e P s ⊗ₜ (KLR.e P t ⊗ₜ circleClass R P lam n ⟨b, hb⟩), hmem, ?_, ?_⟩
  · simpa using tmul_mem_tensorPiece (i := 0) (e_mem_degreePiece P s)
      (tmul_mem_tensorPiece (i := 0) (e_mem_degreePiece P t)
        (range_circleClass R P lam n ▸ LinearMap.mem_range_self _ _))
  show PathRing.juxtapose _ (upwardKLR R P _ ν (KLR.e P s) ⊗ₜ
    PathRing.juxtapose (π₂ := emptyPaths (I := I)) (seqWeight_emptyPaths (R := R) P lam)
      (downwardKLR R P lam ν' (KLR.e P t) ⊗ₜ circleClass R P lam n ⟨b, hb⟩)) = _
  rw [downwardKLR_e, upwardKLR_e]
  unfold PathRing.unit upwardHom circleClass
  simp only [LinearMap.coe_mk, AddHom.coe_mk]
  rw [PathRing.juxtapose_single, PathRing.juxtapose_single]
  refine (PathRing.mk_single_eq_iff _ _).2 (Congr.of_eq ?_)
  simp [sortedPaths_apply, whisker_whisker]

/-- The image of a generator of a rotated combination of diagrams. -/
lemma downwardKLR_eq_of_upward {c : KLRAlgebra P ν'} {t t' : Seq ν'}
    {a b : (quiver R).DiagramAlgebra k}
    {ha : a ∈ (quiver R).diagrams k (upwardSequence t') (upwardSequence t)}
    (hb : b ∈ (quiver R).diagrams k (downwardSequence t) (downwardSequence t'))
    (e : upwardKLR R P (downwardWeight R lam ν') ν' (reflection P ν' c).unop =
      upwardHom t' t a ha)
    (h : (presentation R P).Congr lam (downwardSequence t) (downwardSequence t')
      (rotate k R (upwardSequence t') (upwardSequence t) a) b) :
    downwardKLR R P lam ν' c =
      PathRing.mk (PathRing.single (S := presentation R P) t t' b hb) := by
  show rotatePathRing R P lam ν' (upwardKLR R P _ ν' (reflection P ν' c).unop) = _
  rw [e, upwardHom, rotatePathRing_mk]
  refine PathRing.mk_eq_iff.2 fun u v => ?_
  show (presentation R P).Congr lam _ _ (rotate k R _ _ (Matrix.single t' t a v u))
    (Matrix.single t t' b u v)
  by_cases h' : t = u ∧ t' = v
  · obtain ⟨rfl, rfl⟩ := h'
    simpa using h
  · rw [Matrix.single_apply, Matrix.single_apply, if_neg h', if_neg fun e => h' ⟨e.2, e.1⟩,
      map_zero]
    exact Congr.refl _

lemma downwardSequence_eq_map_neg {t : Seq ν'} {q : List I} (ht : t.1.reverse = q) :
    downwardSequence t = q.map neg := by
  simp [← ht, downwardSequence, upwardSequence, swapReverse, List.map_reverse, Function.comp_def]

lemma swap_eq_of_reverse {t t' : Seq ν'} {q₁ q₂ : List I} {i j : I}
    (ht : t.1.reverse = q₁ ++ i :: j :: q₂) (ht₁ : t'.1.reverse = q₁ ++ j :: i :: q₂) :
    t.swap q₂.length = t' := Seq.ext (by
  show swapAt t.1 _ = t'.1
  rw [← List.reverse_reverse t.1, ← List.reverse_reverse t'.1, ht, ht₁,
    show q₂.length = q₂.reverse.length by simp]
  simp only [List.reverse_append, List.reverse_cons, List.append_assoc, List.singleton_append]
  exact swapAt_append ..)

variable [P.IsCyclic]

omit [P.IsCyclic] in
/-- A dot of `R(ν')` goes to the dot on the corresponding downward strand. -/
lemma downwardKLR_x_mul_e {q₁ : List I} {i : I} {q₂ : List I} (t : Seq ν')
    (ht : t.1.reverse = q₁ ++ i :: q₂)
    (hb : (quiver R).slice k (q₁.map neg) (Generator.dot (neg i)) (q₂.map neg) ∈
      (quiver R).diagrams k (downwardSequence t) (downwardSequence t)) :
    downwardKLR R P lam ν' (x P ν' q₂.length * KLR.e P t) =
      PathRing.mk (PathRing.single (S := presentation R P) t t
        ((quiver R).slice k (q₁.map neg) (Generator.dot (neg i)) (q₂.map neg)) hb) := by
  have ht' : t.1 = q₂.reverse ++ i :: q₁.reverse := by
    rw [← List.reverse_reverse t.1, ht]
    simp
  have hx : reflection P ν' (x P ν' q₂.length * KLR.e P t) =
      MulOpposite.op (x P ν' q₂.length * KLR.e P t) := by
    rw [map_mul, reflection_x, reflection_e, ← MulOpposite.op_mul, x_mul_e]
  refine downwardKLR_eq_of_upward hb
    (by rw [hx, MulOpposite.unop_op]; exact upwardKLR_x_mul_e R P _ _ t) ?_
  rw [ht', upwardDot_append _ _ _ (by simp)]
  have h₁ := rotate_whisker (R := R) (P := P) (lam := lam) (k := k) (q₂.reverse.map pos)
    (q₁.reverse.map pos) (slice_mem_diagrams_of_eq (x := [pos i]) (y := [pos i]) []
      (Generator.dot (pos i)) [] rfl rfl)
  have h₂ := (rotate_dot (R := R) (P := P) (k := k)
    (lam := lam + R.seqWeight (q₂.map neg)) i).whisker (q₁.map neg) (q₂.map neg)
  simp only [dotAt] at h₂
  have h₁' := h₁.trans (by simpa [swapReverse, List.map_reverse, Function.comp_def] using h₂)
  simpa [upwardSequence, downwardSequence, ht', swapReverse, List.map_reverse, Function.comp_def,
    whisker_slice] using h₁'

/-- A crossing of `R(ν')` goes to the crossing of the corresponding downward strands. -/
lemma downwardKLR_tau_mul_e {q₁ : List I} {i j : I} {q₂ : List I} (t t' : Seq ν')
    (ht : t.1.reverse = q₁ ++ i :: j :: q₂) (ht₁ : t'.1.reverse = q₁ ++ j :: i :: q₂)
    (hb : (quiver R).slice k (q₁.map neg) (Generator.crossDown i j) (q₂.map neg) ∈
      (quiver R).diagrams k (downwardSequence t) (downwardSequence t')) :
    downwardKLR R P lam ν' (tau P ν' q₂.length * KLR.e P t') =
      PathRing.mk (PathRing.single (S := presentation R P) t t'
        ((quiver R).slice k (q₁.map neg) (Generator.crossDown i j) (q₂.map neg)) hb) := by
  have ht' : t.1 = q₂.reverse ++ j :: i :: q₁.reverse := by
    rw [← List.reverse_reverse t.1, ht]
    simp
  have ht₁' : t'.1 = q₂.reverse ++ i :: j :: q₁.reverse := by
    rw [← List.reverse_reverse t'.1, ht₁]
    simp
  have hs := swap_eq_of_reverse ht ht₁
  have hx : reflection P ν' (tau P ν' q₂.length * KLR.e P t') =
      MulOpposite.op (tau P ν' q₂.length * KLR.e P t) := by
    rw [map_mul, reflection_tau, reflection_e, ← MulOpposite.op_mul, e_mul_tau, ← hs,
      Seq.swap_swap]
  have hup : upwardCrossing k R t'.1 q₂.length ∈
      (quiver R).diagrams k (upwardSequence t') (upwardSequence t) := by
    have h := homogeneousDiagrams_le _ _ _ _ (upwardCrossing_mem (k := k) (R := R) lam t'.1
      q₂.length)
    rwa [show swapAt t'.1 q₂.length = t.1 by rw [← hs]; exact swapAt_swapAt _ _] at h
  refine downwardKLR_eq_of_upward hb
    (c := tau P ν' q₂.length * KLR.e P t') (t := t) (t' := t') (a := upwardCrossing k R t'.1
      q₂.length) (ha := hup)
    (by rw [hx, MulOpposite.unop_op]; subst hs; exact upwardKLR_tau_mul_e R P _ _ t) ?_
  rw [ht₁', upwardCrossing_append _ _ _ _ (by simp)]
  have h₁ := rotate_whisker (R := R) (P := P) (lam := lam) (k := k) (q₂.reverse.map pos)
    (q₁.reverse.map pos) (slice_mem_diagrams_of_eq (x := [pos i, pos j]) (y := [pos j, pos i]) []
      (Generator.crossUp i j) [] rfl rfl)
  have h₂ := (rotate_crossUp (R := R) (P := P) (k := k)
    (lam := lam + R.seqWeight (q₂.map neg)) i j).whisker (q₁.map neg) (q₂.map neg)
  simp only [KLRParameters.t_eq_one, Units.val_one, one_smul] at h₂
  have h₁' := h₁.trans (by simpa [swapReverse, List.map_reverse, Function.comp_def] using h₂)
  simpa [upwardSequence, downwardSequence, ht', ht₁', swapReverse, List.map_reverse,
    Function.comp_def, whisker_slice] using h₁'

omit [P.IsCyclic] in
/-- Dots on downward strands come from `R(ν')`. -/
lemma isSortedImage_dotDown {q₁ : List I} {i : I} {q₂ : List I} (t : Seq ν')
    (ht : t.1.reverse = q₁ ++ i :: q₂) (s : Seq ν) :
    IsSortedImage R P lam (s, (t, ())) (s, (t, ()))
      ((quiver R).slice k (sortedSequence s.1 q₁) (Generator.dot (neg i)) (q₂.map neg)) := by
  have ht' : t.1 = q₂.reverse ++ i :: q₁.reverse := by
    rw [← List.reverse_reverse t.1, ht]
    simp
  have hd := downwardSequence_eq_map_neg ht
  have hb : (quiver R).slice k (q₁.map neg) (Generator.dot (neg i)) (q₂.map neg) ∈
      (quiver R).homogeneousDiagrams k lam (downwardSequence t) (downwardSequence t)
        (dotDegree D t.1 q₂.length) := by
    refine slice_mem_homogeneous _ _ _ (by simp [hd, Generator.source])
      (by simp [hd, Generator.target]) ?_
    simp [Generator.degree, dotDegree, ht', SignedIndex.index]
  simpa [whisker_slice, sortedSequence, upwardSequence] using
    isSortedImage_right (x_mul_e_mem_degreePiece P q₂.length t)
      (homogeneousDiagrams_le _ _ _ _ hb) hb (downwardKLR_x_mul_e t ht _) s

/-- Crossings of downward strands come from `R(ν')`. -/
lemma isSortedImage_crossDown {q₁ : List I} {i j : I} {q₂ : List I} (t t' : Seq ν')
    (ht : t.1.reverse = q₁ ++ i :: j :: q₂) (ht₁ : t'.1.reverse = q₁ ++ j :: i :: q₂) (s : Seq ν) :
    IsSortedImage R P lam (s, (t, ())) (s, (t', ()))
      ((quiver R).slice k (sortedSequence s.1 q₁) (Generator.crossDown i j) (q₂.map neg)) := by
  have ht' : t.1 = q₂.reverse ++ j :: i :: q₁.reverse := by
    rw [← List.reverse_reverse t.1, ht]
    simp
  have hs := swap_eq_of_reverse ht ht₁
  have hd := downwardSequence_eq_map_neg ht
  have hd' := downwardSequence_eq_map_neg ht₁
  have hb : (quiver R).slice k (q₁.map neg) (Generator.crossDown i j) (q₂.map neg) ∈
      (quiver R).homogeneousDiagrams k lam (downwardSequence t) (downwardSequence t')
        (crossingDegree D t.1 q₂.length) := by
    refine slice_mem_homogeneous _ _ _ (by simp [hd, Generator.source])
      (by simp [hd', Generator.target]) ?_
    simp [Generator.degree, crossingDegree, ht', D.dot_comm]
  have hc : tau P ν' q₂.length * KLR.e P t' ∈
      degreePiece P ν' (crossingDegree D t.1 q₂.length) := by
    rw [← crossingDegree_swap_self t q₂.length, hs]
    exact tau_mul_e_mem_degreePiece P q₂.length t'
  simpa [whisker_slice, sortedSequence, upwardSequence] using
    isSortedImage_right hc (homogeneousDiagrams_le _ _ _ _ hb) hb
      (downwardKLR_tau_mul_e t t' ht ht₁ _) s

/-- A sorted word from a sorted path is the image of a homogeneous element. -/
theorem exists_sortedMap_eq_single {x y : SignedSequence I} {a : (quiver R).DiagramAlgebra k}
    (h : SortedWord k R x y a) (s : Seq ν × (Seq ν' × Unit)) (hs : sortedPaths ν ν' s = x) :
    ∃ t, sortedPaths ν ν' t = y ∧ IsSortedImage R P lam s t a := by
  induction h generalizing s with
  | one p q => exact ⟨s, hs, .one s⟩
  | circle p q σ m =>
    refine ⟨s, hs, ?_⟩
    rw [← hs]
    exact isSortedImage_circle (circle_mem_homogeneous lam σ m) s
  | dotUp p₁ i p₂ q =>
    obtain ⟨s, t, ⟨⟩⟩ := s
    refine ⟨_, hs, ?_⟩
    rw [sortedPaths_eq] at hs
    obtain ⟨h₁, rfl⟩ := sortedSequence_inj hs
    have h := isSortedImage_left (R := R) (lam := lam) (x_mul_e_mem_degreePiece P p₁.length s) _
      (upwardDot_mem _ _ _) (upwardKLR_x_mul_e R P _ _ s) t
    rw [h₁, upwardDot_append _ _ _ rfl, whisker_slice] at h
    simpa [sortedSequence, downwardSequence, upwardSequence, swapReverse, List.map_reverse,
      Function.comp_def] using h
  | dotDown p q₁ i q₂ =>
    obtain ⟨s, t, ⟨⟩⟩ := s
    refine ⟨_, hs, ?_⟩
    rw [sortedPaths_eq] at hs
    obtain ⟨rfl, h₂⟩ := sortedSequence_inj hs
    exact isSortedImage_dotDown t h₂ s
  | crossUp p₁ i j p₂ q =>
    obtain ⟨s, t, ⟨⟩⟩ := s
    rw [sortedPaths_eq] at hs
    obtain ⟨h₁, rfl⟩ := sortedSequence_inj hs
    have hswap : (s.swap p₁.length).1 = p₁ ++ j :: i :: p₂ := by
      show swapAt s.1 _ = _
      rw [h₁, swapAt_append]
    refine ⟨(s.swap p₁.length, (t, ())), by rw [sortedPaths_eq, hswap], ?_⟩
    have h := isSortedImage_left (R := R) (lam := lam)
      (tau_mul_e_mem_degreePiece P p₁.length (s.swap p₁.length)) _
      (by
        have h := upwardCrossing_mem (k := k) (R := R) (downwardWeight R lam ν') s.1 p₁.length
        rw [Seq.swap_swap, crossingDegree_swap_self]
        simpa [upwardSequence, Seq.swap] using h)
      (upwardKLR_tau_mul_e R P _ p₁.length (s.swap p₁.length)) t
    simp only [Seq.swap_swap] at h
    rw [h₁, upwardCrossing_append _ _ _ _ rfl, whisker_slice] at h
    simpa [sortedSequence, downwardSequence, upwardSequence, swapReverse, List.map_reverse,
      Function.comp_def] using h
  | crossDown p q₁ i j q₂ =>
    obtain ⟨s, t, ⟨⟩⟩ := s
    rw [sortedPaths_eq] at hs
    obtain ⟨rfl, h₂⟩ := sortedSequence_inj hs
    have hswap : (t.swap q₂.length).1.reverse = q₁ ++ j :: i :: q₂ := by
      show (swapAt t.1 _).reverse = _
      have ht' : t.1 = q₂.reverse ++ j :: i :: q₁.reverse := by
        rw [← List.reverse_reverse t.1, h₂]
        simp
      rw [ht', show q₂.length = q₂.reverse.length by simp, swapAt_append]
      simp
    exact ⟨(s, (t.swap q₂.length, ())), by rw [sortedPaths_eq, hswap],
      isSortedImage_crossDown t _ h₂ hswap s⟩
  | mul h h' ih ih' =>
    obtain ⟨t, ht, ha⟩ := ih s hs
    obtain ⟨u, hu, hb⟩ := ih' t ht
    exact ⟨u, hu, ha.mul hb⟩

end CategorifiedQuantumGroup

end Canon

end
