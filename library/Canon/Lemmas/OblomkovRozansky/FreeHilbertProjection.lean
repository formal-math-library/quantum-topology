import Canon.Lemmas.OblomkovRozansky.FreeHilbertWords
import Mathlib.LinearAlgebra.FreeModule.StrongRankCondition
import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# The projection of the free flag Hilbert scheme to rank one less

Forgetting the first row maps a triple `(Z, v)` of size `m + 1`, whose matrices have first column
zero below the diagonal, to a triple of size `m`.  Over the set where the word matrix of a
suffix-closed tuple `w` of words is invertible on the smaller triple, the first rows with given
corner entries form a free module with coordinates of two kinds:

* the `m` first entries of the word vectors of `w`, on which the translations act simply
  transitively (`coordMap_translate`);
* the homogeneous coordinates, one for each word `a :: w j` outside `w`, which translations fix
  and which are, up to the minor of the smaller triple, the minors of the extended words
  (`det_wordMatrix_extend`).

The triple is cyclic exactly if the homogeneous coordinates generate the unit ideal
(`isCyclic_extend_iff`), so the fibres are projective spaces; with two matrices their dimension
is `m` (`natCard_freeWord`).
-/

open Matrix

namespace OblomkovRozansky

variable {R : Type*} [CommRing R] {ι : Type*} {m : ℕ}

/-- The triple without its first row and column. -/
abbrev dropFirst (Z : ι → Matrix (Fin (m + 1)) (Fin (m + 1)) R) :
    ι → Matrix (Fin m) (Fin m) R :=
  fun a => (Z a).submatrix Fin.succ Fin.succ

/-- A tuple of words is suffix-closed if it has the empty word and the tail of each of its
words. -/
structure IsSuffixClosed (w : Fin m → List ι) : Prop where
  nil : ∃ j, w j = []
  tail : ∀ i a l, w i = a :: l → ∃ j, w j = l

section Cyclic

variable {Z : ι → Matrix (Fin (m + 1)) (Fin (m + 1)) R} {v : Fin (m + 1) → R}
  {w : Fin m → List ι}

/-- The lower entries of `Z a *ᵥ x` do not see the first entry of `x`. -/
theorem mulVec_comp_succ (hZ : ∀ a i, Z a (Fin.succ i) 0 = 0) (a : ι) (x : Fin (m + 1) → R) :
    (Z a *ᵥ x) ∘ Fin.succ = dropFirst Z a *ᵥ (x ∘ Fin.succ) := by
  funext i
  simp [mulVec, dotProduct, Fin.sum_univ_succ, hZ]

/-- The word vectors of the smaller triple are the lower entries of those of the triple. -/
theorem wordVec_comp_succ (hZ : ∀ a i, Z a (Fin.succ i) 0 = 0) (l : List ι) :
    wordVec Z v l ∘ Fin.succ = wordVec (dropFirst Z) (v ∘ Fin.succ) l := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [wordVec, mulVec_comp_succ hZ, ih, wordVec]

/-- Forgetting the first row keeps a triple cyclic. -/
theorem IsCyclic.dropFirst (hZ : ∀ a i, Z a (Fin.succ i) 0 = 0) (h : IsCyclic Z v) :
    IsCyclic (OblomkovRozansky.dropFirst Z) (v ∘ Fin.succ) := by
  intro W hv hW
  have hU : W.comap (LinearMap.funLeft R R (Fin.succ : Fin m → Fin (m + 1))) = ⊤ :=
    h _ hv fun a x hx => by
      show (Z a *ᵥ x) ∘ Fin.succ ∈ W
      rw [mulVec_comp_succ hZ]
      exact hW a _ hx
  refine eq_top_iff.mpr fun x _ => ?_
  have hx : (Fin.cons 0 x : Fin (m + 1) → R) ∈
      W.comap (LinearMap.funLeft R R (Fin.succ : Fin m → Fin (m + 1))) :=
    hU ▸ Submodule.mem_top
  simpa [LinearMap.funLeft, Function.comp_def] using hx

/-- The first entry of `x` after subtracting the combination of the word vectors of `w` with the
same lower entries. -/
noncomputable def reducedCoord (Z : ι → Matrix (Fin (m + 1)) (Fin (m + 1)) R)
    (v : Fin (m + 1) → R) (w : Fin m → List ι) (x : Fin (m + 1) → R) : R :=
  x 0 - ∑ i, ((wordMatrix (dropFirst Z) (v ∘ Fin.succ) w)⁻¹ *ᵥ (x ∘ Fin.succ)) i *
    wordVec Z v (w i) 0

/-- A vector is the sum of its reduced first entry and a combination of word vectors. -/
theorem eq_reducedCoord_add_sum (hZ : ∀ a i, Z a (Fin.succ i) 0 = 0)
    (hw : IsUnit (wordMatrix (dropFirst Z) (v ∘ Fin.succ) w).det) (x : Fin (m + 1) → R) :
    x = reducedCoord Z v w x • Pi.single 0 1 + ∑ i,
      ((wordMatrix (dropFirst Z) (v ∘ Fin.succ) w)⁻¹ *ᵥ (x ∘ Fin.succ)) i •
        wordVec Z v (w i) := by
  funext r
  refine Fin.cases ?_ (fun k => ?_) r
  · simp [reducedCoord]
  · have e : (wordMatrix (dropFirst Z) (v ∘ Fin.succ) w *ᵥ
        ((wordMatrix (dropFirst Z) (v ∘ Fin.succ) w)⁻¹ *ᵥ (x ∘ Fin.succ))) k = x k.succ := by
      rw [mulVec_mulVec, mul_nonsing_inv _ hw, one_mulVec, Function.comp_apply]
    simp only [Pi.add_apply, Pi.smul_apply, Pi.single_eq_of_ne (Fin.succ_ne_zero k),
      Finset.sum_apply, smul_eq_mul, mul_zero, zero_add]
    refine e.symm.trans ?_
    simp only [mulVec, dotProduct, wordMatrix_apply, ← wordVec_comp_succ hZ, Function.comp_apply]
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _

/-- The minor of the extended words is the minor of the smaller triple times the reduced
coordinate of the new word. -/
theorem det_wordMatrix_cons (hZ : ∀ a i, Z a (Fin.succ i) 0 = 0)
    (hw : IsUnit (wordMatrix (dropFirst Z) (v ∘ Fin.succ) w).det) (l : List ι) :
    (wordMatrix Z v (Fin.cons l w)).det =
      (wordMatrix (dropFirst Z) (v ∘ Fin.succ) w).det * reducedCoord Z v w (wordVec Z v l) := by
  let A : Matrix (Fin (m + 1)) (Fin (m + 1)) R :=
    Matrix.of fun r => Fin.cons ((Pi.single 0 1 : Fin (m + 1) → R) r)
      fun i => wordVec Z v (w i) r
  let c : Fin (m + 1) → R := Fin.cons (reducedCoord Z v w (wordVec Z v l))
    ((wordMatrix (dropFirst Z) (v ∘ Fin.succ) w)⁻¹ *ᵥ (wordVec Z v l ∘ Fin.succ))
  have hA : A.det = (wordMatrix (dropFirst Z) (v ∘ Fin.succ) w).det := by
    rw [det_succ_column_zero, Finset.sum_eq_single 0]
    · have : A.submatrix (Fin.succAbove 0) Fin.succ =
          wordMatrix (dropFirst Z) (v ∘ Fin.succ) w := by
        ext r i
        simp [A, wordMatrix_apply, ← wordVec_comp_succ hZ]
      rw [this]
      simp [A]
    · intro i _ hi
      simp [A, hi]
    · simp
  have hM : wordMatrix Z v (Fin.cons l w) = A.updateCol 0 fun k => ∑ i, c i • A k i := by
    ext r i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp only [updateCol_self, wordMatrix_apply, Fin.cons_zero, Fin.sum_univ_succ, c, A,
        of_apply, Fin.cons_succ, smul_eq_mul]
      conv_lhs => rw [eq_reducedCoord_add_sum hZ hw (wordVec Z v l)]
      simp
    · simp [A, wordMatrix_apply, Fin.succ_ne_zero]
  rw [hM, det_updateCol_sum, hA]
  simp [c, mul_comm]

/-- Over an invertible word matrix of the smaller triple, a triple is cyclic exactly if the
minors of the extended words generate the unit ideal. -/
theorem isCyclic_iff_span_det_eq_top (hZ : ∀ a i, Z a (Fin.succ i) 0 = 0)
    (hw : IsUnit (wordMatrix (dropFirst Z) (v ∘ Fin.succ) w).det) (hnil : ∃ j, w j = []) :
    IsCyclic Z v ↔ Ideal.span (Set.range fun p : ι × Fin m =>
      (wordMatrix Z v (Fin.cons (p.1 :: w p.2) w)).det) = ⊤ := by
  set I := Ideal.span (Set.range fun p : ι × Fin m =>
      (wordMatrix Z v (Fin.cons (p.1 :: w p.2) w)).det)
  have hred : ∀ (a : ι) (j : Fin m), reducedCoord Z v w (wordVec Z v (a :: w j)) ∈ I := by
    intro a j
    have h : (wordMatrix Z v (Fin.cons (a :: w j) w)).det ∈ I :=
      Ideal.subset_span ⟨(a, j), rfl⟩
    rwa [det_wordMatrix_cons hZ hw, Ideal.unit_mul_mem_iff_mem _ hw] at h
  have hcol : ∀ i, reducedCoord Z v w (wordVec Z v (w i)) = 0 := by
    intro i
    have h : (wordMatrix Z v (Fin.cons (w i) w)).det = 0 :=
      det_zero_of_column_eq (Fin.succ_ne_zero i).symm fun r => by simp [wordMatrix_apply]
    rwa [det_wordMatrix_cons hZ hw, hw.mul_right_eq_zero] at h
  let T : (Fin (m + 1) → R) →ₗ[R] R :=
    { toFun := reducedCoord Z v w
      map_add' := fun x y => by
        have e : (x + y) ∘ Fin.succ = x ∘ Fin.succ + y ∘ Fin.succ := rfl
        simp only [reducedCoord, e, mulVec_add, Pi.add_apply, add_mul, Finset.sum_add_distrib]
        ring
      map_smul' := fun r x => by
        have e : (r • x) ∘ Fin.succ = r • (x ∘ Fin.succ) := rfl
        simp only [reducedCoord, e, mulVec_smul, Pi.smul_apply, smul_eq_mul, mul_assoc,
          ← Finset.mul_sum, RingHom.id_apply]
        ring }
  constructor
  · intro h
    have hU : Submodule.comap T I = (⊤ : Submodule R (Fin (m + 1) → R)) := by
      refine h _ ?_ fun a x hx => ?_
      · obtain ⟨j, hj⟩ := hnil
        show T v ∈ I
        have e : v = wordVec Z v (w j) := by rw [hj]; rfl
        rw [e]
        show reducedCoord Z v w (wordVec Z v (w j)) ∈ I
        rw [hcol]
        exact I.zero_mem
      · show T (Z a *ᵥ x) ∈ I
        have he : Z a *ᵥ Pi.single 0 1 = Z a 0 0 • (Pi.single 0 1 : Fin (m + 1) → R) := by
          funext r
          refine Fin.cases ?_ (fun k => ?_) r <;> simp [hZ]
        have hx' : reducedCoord Z v w x ∈ I := hx
        rw [eq_reducedCoord_add_sum hZ hw x]
        simp only [mulVec_add, mulVec_smul, he, mulVec_sum, map_add, map_smul, map_sum,
          smul_eq_mul]
        exact add_mem (I.mul_mem_right _ hx') (sum_mem fun i _ => I.mul_mem_left _ (hred a i))
    have h1 : T (Pi.single 0 1) ∈ I :=
      show Pi.single 0 1 ∈ Submodule.comap T I from hU ▸ Submodule.mem_top
    have e : ((Pi.single 0 1 : Fin (m + 1) → R) ∘ Fin.succ) = 0 := by
      funext i
      simp [Fin.succ_ne_zero]
    rw [Ideal.eq_top_iff_one]
    simpa [T, reducedCoord, e] using h1
  · intro h W hv hW
    have hmem : ∀ l, wordVec Z v l ∈ W := wordVec_mem hv hW
    have hd : ∀ p : ι × Fin m,
        reducedCoord Z v w (wordVec Z v (p.1 :: w p.2)) • Pi.single 0 1 ∈ W := by
      intro p
      have := eq_reducedCoord_add_sum hZ hw (wordVec Z v (p.1 :: w p.2))
      rw [eq_sub_of_add_eq this.symm]
      exact sub_mem (hmem _) (sum_mem fun i _ => W.smul_mem _ (hmem _))
    have h1 : (Pi.single 0 1 : Fin (m + 1) → R) ∈ W := by
      have hle : I ≤ W.comap (LinearMap.toSpanSingleton R _ (Pi.single 0 1)) := by
        rw [Ideal.span_le]
        rintro _ ⟨p, rfl⟩
        show (wordMatrix Z v (Fin.cons (p.1 :: w p.2) w)).det • Pi.single 0 1 ∈ W
        rw [det_wordMatrix_cons hZ hw, mul_smul]
        exact W.smul_mem _ (hd p)
      simpa using hle (show (1 : R) ∈ I from h ▸ Submodule.mem_top)
    refine eq_top_iff.mpr fun x _ => ?_
    rw [eq_reducedCoord_add_sum hZ hw x]
    exact add_mem (W.smul_mem _ h1) (sum_mem fun i _ => W.smul_mem _ (hmem _))

end Cyclic

/-! ### The first rows -/

/-- A first row: the first entry of the vector and, for each matrix, the entries right of the
corner. -/
abbrev FirstRow (R : Type*) (ι : Type*) (m : ℕ) : Type _ :=
  R × (ι → Fin m → R)

variable (Z : ι → Matrix (Fin m) (Fin m) R) (v : Fin m → R) (z : ι → R)

/-- The family of size `m + 1` with the given first row and corner entries. -/
def extendFamily (f : FirstRow R ι m) : ι → Matrix (Fin (m + 1)) (Fin (m + 1)) R :=
  fun a => Matrix.of (Fin.cons (Fin.cons (z a) (f.2 a)) fun i => Fin.cons 0 (Z a i))

/-- The vector of size `m + 1` with the given first entry. -/
def extendVec (f : FirstRow R ι m) : Fin (m + 1) → R :=
  Fin.cons f.1 v

/-- The first entry of the word vector, as a linear function of the first row. -/
def headVal : List ι → FirstRow R ι m →ₗ[R] R
  | [] => LinearMap.fst R R _
  | a :: l => z a • headVal l +
      (dotProductBilin R R).flip (wordVec Z v l) ∘ₗ LinearMap.proj a ∘ₗ LinearMap.snd R R _

/-- The first entry after one more letter. -/
theorem headVal_cons (a : ι) (l : List ι) (f : FirstRow R ι m) :
    headVal Z v z (a :: l) f = z a * headVal Z v z l f + f.2 a ⬝ᵥ wordVec Z v l :=
  rfl

/-- The word vectors of an extended triple. -/
theorem wordVec_extend (f : FirstRow R ι m) (l : List ι) :
    wordVec (extendFamily Z z f) (extendVec v f) l =
      Fin.cons (headVal Z v z l f) (wordVec Z v l) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    funext r
    rw [wordVec, ih]
    refine Fin.cases ?_ (fun k => ?_) r <;>
      simp [mulVec, dotProduct, Fin.sum_univ_succ, extendFamily, headVal_cons, wordVec]

/-- The extension does not change the smaller triple. -/
theorem dropFirst_extendFamily (f : FirstRow R ι m) : dropFirst (extendFamily Z z f) = Z := by
  funext a
  ext i j
  simp [extendFamily]

omit [CommRing R] in
/-- The vector without its new first entry. -/
theorem extendVec_comp_succ (f : FirstRow R ι m) : extendVec v f ∘ Fin.succ = v :=
  rfl

/-- The first column of an extended triple vanishes below the diagonal. -/
theorem extendFamily_succ_zero (f : FirstRow R ι m) (a : ι) (i : Fin m) :
    extendFamily Z z f a i.succ 0 = 0 := by
  simp [extendFamily]

variable {Z v z} {w : Fin m → List ι}

/-- Equal words of a tuple with invertible word matrix index equal entries. -/
theorem apply_eq_of_word_eq
    (hw : IsUnit (wordMatrix Z v w).det) {i j : Fin m} (hij : w i = w j) (A : Fin m → R) :
    A i = A j := by
  rcases eq_or_ne i j with rfl | hne
  · rfl
  · have h : (wordMatrix Z v w).det = 0 :=
      det_zero_of_column_eq hne fun r => by rw [wordMatrix_apply, wordMatrix_apply, hij]
    have := subsingleton_of_zero_eq_one (isUnit_zero_iff.mp (h ▸ hw))
    exact Subsingleton.elim _ _

/-- The words `a :: w j` that are not among the words of `w`: they index the homogeneous
coordinates of the fibre. -/
abbrev FreeWord (w : Fin m → List ι) : Type _ :=
  {p : ι × Fin m // p.1 :: w p.2 ∉ Set.range w}

variable (Z v z w)

/-- The first entries of the word vectors of `w`, and the homogeneous coordinates. -/
noncomputable def coordMap :
    FirstRow R ι m →ₗ[R] (Fin m → R) × (FreeWord w → R) :=
  (LinearMap.pi fun i => headVal Z v z (w i)).prod
    (LinearMap.pi fun p => headVal Z v z (p.1.1 :: w p.1.2) -
      ∑ i, ((wordMatrix Z v w)⁻¹ *ᵥ wordVec Z v (p.1.1 :: w p.1.2)) i •
        headVal Z v z (w i))

variable {Z v z w}

/-- The homogeneous coordinates are reduced coordinates of the extended triple. -/
theorem coordMap_snd_apply (f : FirstRow R ι m) (p : FreeWord w) :
    (coordMap Z v z w f).2 p =
      reducedCoord (extendFamily Z z f) (extendVec v f) w
        (wordVec (extendFamily Z z f) (extendVec v f) (p.1.1 :: w p.1.2)) := by
  simp only [coordMap, LinearMap.prod_apply, LinearMap.pi_apply, LinearMap.sub_apply,
    LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, reducedCoord, wordVec_extend,
    dropFirst_extendFamily, extendVec_comp_succ, Fin.cons_zero, Function.prod_apply]
  rfl

/-- The minor of the extended words is the minor of `w` times the homogeneous coordinate. -/
theorem det_wordMatrix_extend (hw : IsUnit (wordMatrix Z v w).det) (f : FirstRow R ι m)
    (p : FreeWord w) :
    (wordMatrix (extendFamily Z z f) (extendVec v f) (Fin.cons (p.1.1 :: w p.1.2) w)).det =
      (wordMatrix Z v w).det * (coordMap Z v z w f).2 p := by
  have hw' : IsUnit (wordMatrix (dropFirst (extendFamily Z z f))
      (extendVec v f ∘ Fin.succ) w).det := by
    rwa [dropFirst_extendFamily, extendVec_comp_succ]
  rw [det_wordMatrix_cons (extendFamily_succ_zero Z z f) hw', coordMap_snd_apply,
    dropFirst_extendFamily, extendVec_comp_succ]

/-- The extended triple is cyclic exactly if its homogeneous coordinates generate the unit
ideal. -/
theorem isCyclic_extend_iff (hw : IsUnit (wordMatrix Z v w).det) (hnil : ∃ j, w j = [])
    (f : FirstRow R ι m) :
    IsCyclic (extendFamily Z z f) (extendVec v f) ↔
      Ideal.span (Set.range (coordMap Z v z w f).2) = ⊤ := by
  have hw' : IsUnit (wordMatrix (dropFirst (extendFamily Z z f))
      (extendVec v f ∘ Fin.succ) w).det := by
    rwa [dropFirst_extendFamily, extendVec_comp_succ]
  rw [isCyclic_iff_span_det_eq_top (extendFamily_succ_zero Z z f) hw' hnil]
  refine Eq.congr_left (le_antisymm (Ideal.span_le.mpr ?_) (Ideal.span_le.mpr ?_))
  · rintro _ ⟨p, rfl⟩
    by_cases hp : p.1 :: w p.2 ∈ Set.range w
    · obtain ⟨i, hi⟩ := hp
      dsimp only
      rw [← hi, det_zero_of_column_eq (Fin.succ_ne_zero i).symm fun r => by
        simp [wordMatrix_apply]]
      exact zero_mem _
    · dsimp only
      rw [det_wordMatrix_extend hw f ⟨p, hp⟩]
      exact Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_range_self _))
  · rintro _ ⟨p, rfl⟩
    rw [SetLike.mem_coe, ← Ideal.unit_mul_mem_iff_mem _ hw, ← det_wordMatrix_extend hw f p]
    exact Ideal.subset_span ⟨p.1, rfl⟩

/-- The coordinates determine the first row, and every value occurs. -/
theorem coordMap_bijective (hw : IsUnit (wordMatrix Z v w).det) (hsuf : IsSuffixClosed w) :
    Function.Bijective (coordMap Z v z w) := by
  classical
  constructor
  · rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro f hf
    have h1 : ∀ i, headVal Z v z (w i) f = 0 := fun i => congrFun (congrArg Prod.fst hf) i
    have hall : ∀ (a : ι) (j : Fin m), headVal Z v z (a :: w j) f = 0 := by
      intro a j
      by_cases hp : a :: w j ∈ Set.range w
      · obtain ⟨i, hi⟩ := hp
        rw [← hi]
        exact h1 i
      · have h2 := congrFun (congrArg Prod.snd hf) ⟨(a, j), hp⟩
        simpa [coordMap, h1, LinearMap.sum_apply] using h2
    obtain ⟨j₀, hj₀⟩ := hsuf.nil
    refine Prod.ext ?_ (funext fun a => ?_)
    · have := h1 j₀
      rw [hj₀] at this
      exact this
    · have hrow : f.2 a ᵥ* wordMatrix Z v w = 0 := funext fun j => by
        have := hall a j
        rw [headVal_cons, h1, mul_zero, zero_add] at this
        exact this
      have := congrArg (· ᵥ* (wordMatrix Z v w)⁻¹) hrow
      simpa [vecMul_vecMul, mul_nonsing_inv _ hw] using this
  · rintro ⟨A, Q⟩
    let val : ι → Fin m → R := fun a j =>
      if h : a :: w j ∈ Set.range w then A h.choose
      else Q ⟨(a, j), h⟩ + ∑ i, ((wordMatrix Z v w)⁻¹ *ᵥ wordVec Z v (a :: w j)) i * A i
    obtain ⟨j₀, hj₀⟩ := hsuf.nil
    let f : FirstRow R ι m :=
      (A j₀, fun a => (fun j => val a j - z a * A j) ᵥ* (wordMatrix Z v w)⁻¹)
    have hf : ∀ a j, f.2 a ⬝ᵥ wordVec Z v (w j) = val a j - z a * A j := fun a j => by
      have : (f.2 a ᵥ* wordMatrix Z v w) j = val a j - z a * A j := by
        simp [f, vecMul_vecMul, nonsing_inv_mul _ hw]
      simpa [vecMul, dotProduct, wordMatrix_apply] using this
    have hhead : ∀ l i, w i = l → headVal Z v z l f = A i := by
      intro l
      induction l with
      | nil => exact fun i hi => apply_eq_of_word_eq hw (hj₀.trans hi.symm) A
      | cons a l ih =>
        intro i hi
        obtain ⟨j, hj⟩ := hsuf.tail i a l hi
        rw [headVal_cons, ih j hj, ← hj, hf]
        have hmem : a :: w j ∈ Set.range w := ⟨i, by rw [hi, hj]⟩
        simp only [val, dif_pos hmem]
        rw [apply_eq_of_word_eq hw (hmem.choose_spec.trans (hj.symm ▸ hi.symm :)) A]
        ring
    refine ⟨f, Prod.ext (funext fun i => hhead _ i rfl) (funext fun p => ?_)⟩
    simp only [coordMap, LinearMap.prod_apply, Function.prod_apply, LinearMap.pi_apply,
      LinearMap.sub_apply, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, headVal_cons,
      hf, hhead _ _ rfl, val, dif_neg p.2]
    ring

/-- First rows as pairs of translation and homogeneous coordinates. -/
noncomputable def coordEquiv (z : ι → R) (hw : IsUnit (wordMatrix Z v w).det)
    (hsuf : IsSuffixClosed w) :
    FirstRow R ι m ≃ₗ[R] (Fin m → R) × (FreeWord w → R) :=
  LinearEquiv.ofBijective (coordMap Z v z w) (coordMap_bijective hw hsuf)

/-- The number of homogeneous coordinates: with two matrices it is `m + 1`, so the fibre is a
projective space of dimension `m`. -/
theorem natCard_freeWord [Nontrivial R] [Finite ι] (hw : IsUnit (wordMatrix Z v w).det)
    (hsuf : IsSuffixClosed w) : Nat.card (FreeWord w) + m = Nat.card ι * m + 1 := by
  classical
  have := Fintype.ofFinite ι
  have := Fintype.ofFinite (FreeWord w)
  have h := (coordEquiv (0 : ι → R) hw hsuf).finrank_eq
  simp only [Module.finrank_prod, Module.finrank_self, Module.finrank_pi_fintype,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at h
  simp only [Nat.card_eq_fintype_card]
  omega

/-! ### Translations -/

variable (Z v z)

/-- The translation of a first row by `u`: conjugation by the matrix with first row `(1, u)` and
the identity below. -/
def translate (u : Fin m → R) (f : FirstRow R ι m) : FirstRow R ι m :=
  (f.1 + u ⬝ᵥ v, fun a => f.2 a + u ᵥ* Z a - z a • u)

/-- The matrix with first row `(1, u)` and the identity below. -/
def firstRowShear (u : Fin m → R) : Matrix (Fin (m + 1)) (Fin (m + 1)) R :=
  Matrix.of (Fin.cons (Fin.cons 1 u) fun i => Fin.cons 0 ((1 : Matrix (Fin m) (Fin m) R) i))

/-- Translation is conjugation by the shear on the matrices. -/
theorem firstRowShear_mul_extendFamily (u : Fin m → R) (f : FirstRow R ι m) (a : ι) :
    firstRowShear u * extendFamily Z z f a =
      extendFamily Z z (translate Z v z u f) a * firstRowShear u := by
  ext r s
  refine Fin.cases ?_ (fun i => ?_) r <;> refine Fin.cases ?_ (fun j => ?_) s <;>
    simp [mul_apply, Fin.sum_univ_succ, firstRowShear, extendFamily, translate, vecMul,
      dotProduct, one_apply]

/-- Translation is the shear on the vector. -/
theorem firstRowShear_mulVec_extendVec (u : Fin m → R) (f : FirstRow R ι m) :
    firstRowShear u *ᵥ extendVec v f = extendVec v (translate Z v z u f) := by
  funext r
  refine Fin.cases ?_ (fun i => ?_) r <;>
    simp [mulVec, dotProduct, Fin.sum_univ_succ, firstRowShear, extendVec, translate, one_apply]

/-- A translation adds `u ⬝ᵥ` the word vector to the first entry. -/
theorem headVal_translate (u : Fin m → R) (f : FirstRow R ι m) (l : List ι) :
    headVal Z v z l (translate Z v z u f) = headVal Z v z l f + u ⬝ᵥ wordVec Z v l := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [headVal_cons, ih, headVal_cons, translate]
    simp only [sub_dotProduct, add_dotProduct, smul_dotProduct, smul_eq_mul, wordVec,
      dotProduct_mulVec]
    ring

variable {Z v z}

/-- Translations act simply transitively on the first coordinates and fix the homogeneous
ones. -/
theorem coordMap_translate (hw : IsUnit (wordMatrix Z v w).det) (u : Fin m → R)
    (f : FirstRow R ι m) :
    coordMap Z v z w (translate Z v z u f) =
      ((coordMap Z v z w f).1 + u ᵥ* wordMatrix Z v w, (coordMap Z v z w f).2) := by
  refine Prod.ext (funext fun i => ?_) (funext fun p => ?_)
  · simp [coordMap, headVal_translate, vecMul, dotProduct, wordMatrix_apply]
  · have hsum : ∑ i, ((wordMatrix Z v w)⁻¹ *ᵥ wordVec Z v (p.1.1 :: w p.1.2)) i *
        (u ⬝ᵥ wordVec Z v (w i)) = u ⬝ᵥ wordVec Z v (p.1.1 :: w p.1.2) := by
      conv_rhs => rw [← one_mulVec (wordVec Z v (p.1.1 :: w p.1.2)), ← mul_nonsing_inv _ hw,
        ← mulVec_mulVec, dotProduct_mulVec]
      simp [vecMul, dotProduct, wordMatrix_apply, mul_comm]
    simp only [coordMap, LinearMap.prod_apply, Function.prod_apply, LinearMap.pi_apply,
      LinearMap.sub_apply, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
      headVal_translate, mul_add,
      Finset.sum_add_distrib, hsum]
    ring

end OblomkovRozansky
