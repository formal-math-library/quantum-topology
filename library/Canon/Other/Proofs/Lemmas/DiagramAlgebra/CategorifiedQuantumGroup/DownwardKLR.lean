import Canon.Other.Proofs.DiagramAlgebra.KLR.GrothendieckGroup
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.CategorifiedQuantumGroup.UpwardKLR

/-!
# The KLR algebra acts on sequences of downward strands

Rotation by half a turn reverses products, and so does the reflection of the KLR algebra; their
composite with the action on upward strands is a degree preserving algebra map from `R(ν)` to the
2-morphisms between downward sequences.

## Main definitions

* `Canon.CategorifiedQuantumGroup.downwardKLR`: the algebra map.
-/

noncomputable section

namespace Canon

variable {I X k : Type*} [AddCommGroup X] [CommRing k] {D : CartanDatum I}
  {R : RootDatum D X} {P : KLRParameters D k} {lam : X}
  {ν : I →₀ ℕ}

namespace CategorifiedQuantumGroup

open Generator SignedIndex TwoPresentation KLR MulOpposite
open GradedTwoQuiver hiding degree source target

/-! ### The degree of nested cups -/

variable (R) in
/-- The degree of nested cups on the sequence `x` with `λ` to their right. -/
def nestedCupDegree : X → SignedSequence I → ℤ
  | _, [] => 0
  | lam, s :: x => Generator.degree R lam (cup s) + nestedCupDegree (lam + R.signedRoot s.swap) x

lemma nestedCup_mem_homogeneous (lam : X) (x : SignedSequence I) :
    nestedCup k R x ∈
      (quiver R).homogeneousDiagrams k lam [] (x ++ swapReverse x) (nestedCupDegree R lam x) := by
  induction x generalizing lam with
  | nil => exact one_mem_homogeneousDiagrams lam []
  | cons s x ih =>
    have h : (quiver R).whisker k [s] [s.swap] (nestedCup k R x) ∈
        (quiver R).homogeneousDiagrams k lam [s, s.swap] (s :: x ++ swapReverse (s :: x))
          (nestedCupDegree R (lam + R.signedRoot s.swap) x) := by
      simpa using whisker_mem_homogeneousDiagrams (lam := lam) [s] [s.swap] (by simp)
        (ih (lam + R.signedRoot s.swap))
    exact mul_mem_homogeneousDiagrams (slice_mem_homogeneous [] (cup s) [] rfl rfl (by simp)) h rfl

lemma coroot_signedRoot (i : I) (t : SignedIndex I) :
    R.coroot i (R.signedRoot t) = t.sign * D.a i t.index := by
  cases t <;> simp [R.coroot_root, SignedIndex.sign, SignedIndex.index]

lemma nestedCap_mem_homogeneous (lam : X) (x : SignedSequence I) :
    nestedCap k R (swapReverse x) ∈ (quiver R).homogeneousDiagrams k lam (swapReverse x ++ x) []
      (-nestedCupDegree R (lam + R.seqWeight x) x) := by
  induction x generalizing lam with
  | nil =>
    simpa [nestedCap, nestedCupDegree] using one_mem_homogeneousDiagrams (Q := quiver R) lam []
  | cons s x ih =>
    rw [swapReverse_cons, nestedCap_append, swapReverse_swapReverse]
    have hcap : nestedCap k R [s.swap] ∈ (quiver R).homogeneousDiagrams k (lam + R.seqWeight x)
        [s.swap, s] [] (Generator.degree R (lam + R.seqWeight x) (cap s.swap)) := by
      simpa [nestedCap] using slice_mem_homogeneous (k := k) (lam := lam + R.seqWeight x) []
        (cap s.swap) [] (x := [s.swap, s]) (y := []) (by simp [Generator.source])
        (by simp [Generator.target]) (by simp)
    have h := whisker_mem_homogeneousDiagrams (lam := lam) (swapReverse x) x rfl hcap
    have h' : (quiver R).whisker k (swapReverse x) x (nestedCap k R [s.swap]) ∈
        (quiver R).homogeneousDiagrams k lam (swapReverse x ++ [s.swap] ++ s :: x)
          (swapReverse x ++ x) (Generator.degree R (lam + R.seqWeight x) (cap s.swap)) := by
      simpa using h
    refine mul_mem_homogeneousDiagrams h' (ih lam) ?_
    simp only [nestedCupDegree, RootDatum.seqWeight_cons, RootDatum.signedRoot_swap]
    rw [show lam + (R.signedRoot s + R.seqWeight x) + -R.signedRoot s = lam + R.seqWeight x by abel]
    cases s <;>
      simp [Generator.degree, SignedIndex.sign, SignedIndex.index, map_add, R.coroot_root,
        D.a_self] <;> ring

lemma nestedCupDegree_perm {x y : SignedSequence I} (h : x.Perm y) (lam : X) :
    nestedCupDegree R lam x = nestedCupDegree R lam y := by
  induction h generalizing lam with
  | nil => rfl
  | cons s _ ih => simp [nestedCupDegree, ih]
  | trans _ _ ih ih' => exact (ih lam).trans (ih' lam)
  | swap s t l =>
    simp only [nestedCupDegree]
    rw [show lam + R.signedRoot t.swap + R.signedRoot s.swap =
      lam + R.signedRoot s.swap + R.signedRoot t.swap by abel]
    have hsym := D.symmetrizable s.index t.index
    simp only [Generator.degree, map_add, coroot_signedRoot]
    cases s <;> cases t <;> simp [SignedIndex.sign, SignedIndex.index] at hsym ⊢ <;>
      first
        | linear_combination hsym
        | linear_combination -hsym

lemma seqWeight_perm {x y : SignedSequence I} (h : x.Perm y) :
    R.seqWeight x = R.seqWeight y :=
  (h.map _).sum_eq

lemma rotate_mem_homogeneous {x y : SignedSequence I} (hxy : x.Perm y) {n : ℤ}
    {a : (quiver R).DiagramAlgebra k}
    (ha : a ∈ (quiver R).homogeneousDiagrams k (lam + R.seqWeight (swapReverse x)) x y n) :
    rotate k R x y a ∈
      (quiver R).homogeneousDiagrams k lam (swapReverse y) (swapReverse x) n := by
  rw [rotate_apply]
  have h1 : (quiver R).whisker k (swapReverse y) [] (nestedCup k R x) ∈
      (quiver R).homogeneousDiagrams k lam (swapReverse y)
        (swapReverse y ++ x ++ swapReverse x) (nestedCupDegree R lam x) := by
    simpa using whisker_mem_homogeneousDiagrams (lam := lam) (swapReverse y) [] (by simp)
      (nestedCup_mem_homogeneous (k := k) lam x)
  have h3 : (quiver R).whisker k [] (swapReverse x) (nestedCap k R (swapReverse y)) ∈
      (quiver R).homogeneousDiagrams k lam (swapReverse y ++ y ++ swapReverse x) (swapReverse x)
        (-nestedCupDegree R lam x) := by
    have h := whisker_mem_homogeneousDiagrams (lam := lam) [] (swapReverse x) rfl
      (nestedCap_mem_homogeneous (k := k) (lam + R.seqWeight (swapReverse x)) y)
    rw [seqWeight_swapReverse, ← seqWeight_perm hxy, neg_add_cancel_right,
      ← nestedCupDegree_perm hxy] at h
    simpa using h
  exact mul_mem_homogeneousDiagrams h1
    (mul_mem_homogeneousDiagrams (whisker_mem_homogeneousDiagrams _ _ rfl ha) h3 rfl) (by ring)

/-! ### The map -/

/-- The downward strands of a colour sequence, read backwards. -/
def downwardSequence (s : Seq ν) : SignedSequence I := swapReverse (upwardSequence s)

lemma upwardSequence_perm (s t : Seq ν) :
    (upwardSequence s).Perm (upwardSequence t) :=
  (Multiset.coe_eq_coe.1 (s.2.trans t.2.symm)).map pos

variable (R) in
/-- The weight to the left of downward strands of weight `ν` with `λ` to their right. -/
def downwardWeight (lam : X) (ν : I →₀ ℕ) : X :=
  lam + R.seqWeight (swapReverse ((Finsupp.toMultiset ν).toList.map pos))

lemma downwardWeight_eq (lam : X) (s : Seq ν) :
    downwardWeight R lam ν = lam + R.seqWeight (swapReverse (upwardSequence s)) := by
  rw [downwardWeight, seqWeight_swapReverse, seqWeight_swapReverse, upwardSequence,
    seqWeight_perm ((Multiset.coe_eq_coe.1 ((Multiset.coe_toList _).trans s.2.symm)).map pos)]

section map

open scoped Classical

variable (R P lam ν)

/-- The 2-morphisms of all degrees between the downward sequences of weight `ν`. -/
abbrev DownwardRing := (presentation R P).PathRing lam (downwardSequence (I := I) (ν := ν))

variable {R P lam ν}

/-- Rotation of each entry of a matrix of combinations of diagrams. -/
def rotateMatrix :
    (presentation R P).pathMatrices (upwardSequence (I := I) (ν := ν)) →ₗ[k]
      (presentation R P).pathMatrices (downwardSequence (I := I) (ν := ν)) where
  toFun M := ⟨Matrix.of fun s t => rotate k R (upwardSequence t) (upwardSequence s)
      ((M : Matrix (Seq ν) (Seq ν) ((quiver R).DiagramAlgebra k)) t s),
    fun s t => rotate_mem (M.2 t s)⟩
  map_add' M N := Subtype.ext (Matrix.ext fun s t => by
    exact map_add (rotate k R (upwardSequence t) (upwardSequence s)) _ _)
  map_smul' c M := Subtype.ext (Matrix.ext fun s t => by
    exact map_smul (rotate k R (upwardSequence t) (upwardSequence s)) _ _)

lemma mk_rotateMatrix_eq {M N : (presentation R P).pathMatrices (upwardSequence (I := I) (ν := ν))}
    (h : PathRing.mk (lam := downwardWeight R lam ν) M = PathRing.mk N) :
    (PathRing.mk (rotateMatrix M) : DownwardRing R P lam ν) = PathRing.mk (rotateMatrix N) := by
  refine PathRing.mk_eq_iff.2 fun s t => congr_rotate ?_
  rw [← downwardWeight_eq]
  exact PathRing.mk_eq_iff.1 h t s

variable (R P lam ν) in
/-- Rotation of 2-morphisms between upward sequences to ones between downward sequences. -/
def rotatePathRing : UpwardRing R P (downwardWeight R lam ν) ν →+ DownwardRing R P lam ν :=
  (PathRing.mk (S := presentation R P) (lam := downwardWeight R lam ν)
      (π := upwardSequence (I := I) (ν := ν))).toRingHom.toAddMonoidHom.liftOfSurjective
    PathRing.mk_surjective
    ⟨(PathRing.mk (S := presentation R P) (lam := lam)
        (π := downwardSequence (I := I) (ν := ν))).toRingHom.toAddMonoidHom.comp
        rotateMatrix.toAddMonoidHom,
      fun M hM => by
        rw [AddMonoidHom.mem_ker] at hM ⊢
        exact (mk_rotateMatrix_eq (N := 0) (hM.trans (map_zero _).symm)).trans
          (by rw [map_zero, map_zero])⟩

lemma rotatePathRing_mk (M : (presentation R P).pathMatrices (upwardSequence (I := I) (ν := ν))) :
    rotatePathRing R P lam ν (PathRing.mk M) = PathRing.mk (rotateMatrix M) := by
  unfold rotatePathRing AddMonoidHom.liftOfSurjective
  exact AddMonoidHom.liftOfRightInverse_comp_apply _ _ _ _ _

lemma rotatePathRing_smul (c : k) (q : UpwardRing R P (downwardWeight R lam ν) ν) :
    rotatePathRing R P lam ν (c • q) = c • rotatePathRing R P lam ν q := by
  obtain ⟨M, rfl⟩ := PathRing.mk_surjective q
  rw [← map_smul, rotatePathRing_mk, rotatePathRing_mk, map_smul, map_smul]

lemma rotatePathRing_one : rotatePathRing R P lam ν 1 = 1 := by
  rw [← map_one (PathRing.mk (S := presentation R P) (lam := downwardWeight R lam ν)
    (π := upwardSequence (I := I) (ν := ν))), rotatePathRing_mk, ← map_one PathRing.mk]
  refine PathRing.mk_eq_iff.2 fun s t => ?_
  show (presentation R P).Congr lam _ _ (rotate k R _ _ ((1 : Matrix (Seq ν) (Seq ν) _) t s)) _
  simp only [OneMemClass.coe_one, Matrix.one_apply]
  rcases eq_or_ne s t with rfl | h
  · rw [if_pos rfl]
    exact rotate_one lam _
  · rw [if_neg (Ne.symm h), if_neg h, map_zero]
    exact Congr.refl _

lemma rotatePathRing_mul (p q : UpwardRing R P (downwardWeight R lam ν) ν) :
    rotatePathRing R P lam ν (p * q) = rotatePathRing R P lam ν q * rotatePathRing R P lam ν p := by
  obtain ⟨M, rfl⟩ := PathRing.mk_surjective p
  obtain ⟨N, rfl⟩ := PathRing.mk_surjective q
  rw [← map_mul, rotatePathRing_mk, rotatePathRing_mk, rotatePathRing_mk, ← map_mul]
  refine (PathRing.mk_eq_iff.2 fun s t => ?_).symm
  show (presentation R P).Congr lam _ _
    (((rotateMatrix N).1 * (rotateMatrix M).1) s t)
    (rotate k R _ _ ((M.1 * N.1) t s))
  rw [Matrix.mul_apply, Matrix.mul_apply, map_sum]
  show _ - _ ∈ _
  rw [← Finset.sum_sub_distrib]
  exact sum_mem fun r _ => rotate_mul (M.2 t r) (N.2 r s)

variable (R P lam) in
/-- The algebra map from `R(ν)` to the 2-morphisms between downward sequences: reflection followed
by the action on upward strands and rotation. -/
def downwardKLR (ν : I →₀ ℕ) : KLRAlgebra P ν →ₐ[k] DownwardRing R P lam ν :=
  AlgHom.ofLinearMap
    { toFun := fun r => rotatePathRing R P lam ν
        (upwardKLR R P (downwardWeight R lam ν) ν (reflection P ν r).unop)
      map_add' := fun a b => by simp
      map_smul' := fun c a => by simp [rotatePathRing_smul] }
    (by simp [rotatePathRing_one]) fun a b => by simp [rotatePathRing_mul]

lemma downwardKLR_e (s : Seq ν) : downwardKLR R P lam ν (e P s) = PathRing.unit s := by
  show rotatePathRing R P lam ν (upwardKLR R P _ ν (reflection P ν (e P s)).unop) = _
  rw [reflection_e, unop_op, upwardKLR_e, upwardHom, rotatePathRing_mk, PathRing.unit]
  refine PathRing.mk_eq_iff.2 fun u v => ?_
  show (presentation R P).Congr lam _ _ (rotate k R _ _ (Matrix.single s s 1 v u))
    (Matrix.single s s 1 u v)
  by_cases h : s = u ∧ s = v
  · obtain ⟨rfl, rfl⟩ := h
    simpa [downwardSequence] using rotate_one (R := R) (P := P) (k := k) lam (upwardSequence s)
  · rw [Matrix.single_apply, Matrix.single_apply, if_neg h, if_neg fun h' => h ⟨h'.2, h'.1⟩,
      map_zero]
    exact Congr.refl _

/-- The map preserves degrees. -/
theorem downwardKLR_mem_homogeneous {n : ℤ} {r : KLRAlgebra P ν} (hr : r ∈ degreePiece P ν n) :
    downwardKLR R P lam ν r ∈ PathRing.homogeneous (S := presentation R P) n := by
  obtain ⟨M, hM, hMr⟩ :=
    upwardKLR_mem_homogeneous R P (downwardWeight R lam ν) (reflection_mem_degreePiece P hr)
  refine ⟨rotateMatrix M, fun s t => rotate_mem_homogeneous (upwardSequence_perm t s) ?_, ?_⟩
  · rw [← downwardWeight_eq]
    exact hM t s
  · rw [← rotatePathRing_mk, hMr]
    rfl

end map

end CategorifiedQuantumGroup

end Canon
