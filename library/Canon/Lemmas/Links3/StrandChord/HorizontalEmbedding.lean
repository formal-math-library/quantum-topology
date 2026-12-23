import Canon.Lemmas.ChordDiagram.HorizontalCombed
import Canon.Lemmas.Links3.StrandChord.SwapWeight
import Canon.Lemmas.StrandChord.Comul

/-!
# Horizontal chord diagrams embed in all chord diagrams

The algebra of horizontal chord diagrams on `n` strands is a subalgebra of the algebra of all chord
diagrams on `n` strands, over any commutative ring: the homomorphism that sends a chord to the same
chord is injective.

Combing writes a horizontal diagram on `n + 1` strands as a sum of words in the chords to the last
strand, each followed by a diagram on the first `n` strands. A word is read off in the algebra of
all chord diagrams: after each of its letters has got a strand of its own, its chords exchange these
strands with the last one, and a product of such exchanges determines their order. The coproduct
then gives the diagram that follows a shortest word, and the proof goes on by induction on `n`.

## Main definitions

* `Published3.HorizontalEmbedding.toChords`: the homomorphism.

## Main results

* `Published3.HorizontalEmbedding.toChords_injective`: it is injective.
-/

open StrandChord ChordDiagram

open scoped TensorProduct

namespace Published3.HorizontalEmbedding

noncomputable section

/-! ### Exchanges with a base point -/

section Star

variable {α : Type*} [DecidableEq α] {o : α}

/-- The product of the exchanges with the base point fixes the other elements. -/
theorem prod_swap_apply_of_notMem {l : List α} {x : α} (hx : x ≠ o) (h : x ∉ l) :
    (l.map (Equiv.swap o)).prod x = x := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.mem_cons, not_or] at h
    rw [List.map_cons, List.prod_cons, Equiv.Perm.mul_apply, ih h.2,
      Equiv.swap_apply_of_ne_of_ne hx h.1]

/-- The product of the exchanges of a base point with distinct elements moves each of them. -/
theorem prod_swap_apply_ne {l : List α} (hl : l.Nodup) (ho : o ∉ l) {x : α} (hx : x ∈ l) :
    (l.map (Equiv.swap o)).prod x ≠ x := by
  induction l with
  | nil => simp at hx
  | cons a l ih =>
    rw [List.nodup_cons] at hl
    rw [List.mem_cons, not_or] at ho
    rw [List.map_cons, List.prod_cons, Equiv.Perm.mul_apply]
    rcases eq_or_ne x a with rfl | hxa
    · rw [prod_swap_apply_of_notMem (Ne.symm ho.1) hl.1, Equiv.swap_apply_right]
      exact ho.1
    · have hxl : x ∈ l := (List.mem_cons.1 hx).resolve_left hxa
      intro h
      refine ih hl.2 ho.2 hxl ((Equiv.swap o a).injective (h.trans ?_))
      rw [Equiv.swap_apply_of_ne_of_ne (by rintro rfl; exact ho.2 hxl) hxa]

/-- A product of exchanges of a base point with as many distinct elements determines them and
their order. -/
theorem eq_of_prod_swap_eq {l l' : List α} (hl : l.Nodup) (ho : o ∉ l) (ho' : o ∉ l')
    (hlen : l'.length = l.length)
    (h : (l'.map (Equiv.swap o)).prod = (l.map (Equiv.swap o)).prod) : l' = l := by
  induction l generalizing l' with
  | nil => exact List.length_eq_zero_iff.1 hlen
  | cons a l ih =>
    have hsub : (a :: l) ⊆ l' := fun x hx => by
      by_contra hx'
      exact prod_swap_apply_ne hl ho hx (h ▸ prod_swap_apply_of_notMem
        (by rintro rfl; exact ho hx) hx')
    have hl' : l'.Nodup := ((hl.subperm hsub).perm_of_length_le hlen.le).nodup_iff.1 hl
    cases l' with
    | nil => simp at hlen
    | cons b l' =>
      rw [List.nodup_cons] at hl hl'
      rw [List.mem_cons, not_or] at ho ho'
      have key {c : α} {m : List α} (hc : c ∉ m) (hoc : o ≠ c) :
          ((c :: m).map (Equiv.swap o)).prod c = o := by
        rw [List.map_cons, List.prod_cons, Equiv.Perm.mul_apply,
          prod_swap_apply_of_notMem (Ne.symm hoc) hc, Equiv.swap_apply_right]
      obtain rfl : b = a := ((b :: l').map (Equiv.swap o)).prod.injective
        ((key hl'.1 ho'.1).trans ((congrArg (· a) h).trans (key hl.1 ho.1)).symm)
      rw [List.map_cons, List.map_cons, List.prod_cons, List.prod_cons, mul_right_inj] at h
      rw [ih hl.2 ho.2 ho'.2 (by simpa using hlen) h]

end Star

/-! ### Words in the chords to the last strand -/

variable (R : Type*) [CommRing R] {k n : ℕ}

/-- The chord from a strand to the last strand. -/
def lastChord (i : Fin k) : ChordAlgebra R (Fin (k + 1)) :=
  ChordAlgebra.of R _ (Diagram.chord i.castSucc (Fin.last k))

/-- The exchange of a strand with the last strand. -/
def lastSwap (i : Fin k) : Equiv.Perm (Fin (k + 1)) := Equiv.swap (Fin.last k) i.castSucc

/-- The weight of a word in the chords to the last strand. -/
theorem weight_prod_lastChord (l : List (Fin k)) (p : Fin (k + 1) → Fin (k + 1)) :
    SwapWeight.weight R (k + 1) (Fin (k + 1)) (l.map (lastChord R)).prod p id =
      if p = ((l.map lastSwap).prod⁻¹ : Equiv.Perm (Fin (k + 1))) then (-1) ^ l.length else 0 := by
  induction l generalizing p with
  | nil => simp [Matrix.one_apply, Equiv.Perm.coe_one]
  | cons i l ih =>
    rw [List.map_cons, List.prod_cons, map_mul, Matrix.mul_apply]
    simp only [ih, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    rw [lastChord, SwapWeight.weight_chord R (Fin.castSucc_ne_last i) p (Equiv.injective _),
      ite_mul, zero_mul, List.length_cons, pow_succ']
    refine if_congr (Eq.congr_right ?_) rfl rfl
    rw [List.map_cons, List.prod_cons, mul_inv_rev, lastSwap, Equiv.swap_inv, Equiv.swap_comm]
    rfl

variable (k) in
/-- The functional that picks the word in which every strand but the last occurs once, in order. -/
def orderedCoeff : ChordAlgebra R (Fin (k + 1)) →ₗ[R] R :=
  (-1 : R) ^ k • (Matrix.entryLinearMap R R (⇑(((List.finRange k).map lastSwap).prod⁻¹)) id).comp
      (SwapWeight.weight R (k + 1) (Fin (k + 1))).toLinearMap

/-- The functional is one at the ordered word and zero at the other words of its length. -/
theorem orderedCoeff_prod (l : List (Fin k)) (hl : l.length = k) :
    orderedCoeff R k (l.map (lastChord R)).prod = if l = List.finRange k then 1 else 0 := by
  have h : ((List.finRange k).map lastSwap).prod⁻¹ = (l.map lastSwap).prod⁻¹ ↔
      l = List.finRange k := by
    refine ⟨fun h => ?_, fun h => h ▸ rfl⟩
    refine List.map_injective_iff.2 (Fin.castSucc_injective k) (eq_of_prod_swap_eq
      (o := Fin.last k) ((List.nodup_finRange k).map (Fin.castSucc_injective k)) ?_ ?_ ?_ ?_)
    · simp [Fin.castSucc_ne_last]
    · simp [Fin.castSucc_ne_last]
    · simp [hl]
    · rw [List.map_map, List.map_map]
      exact (inv_injective h).symm
  rw [orderedCoeff, LinearMap.smul_apply, LinearMap.comp_apply, AlgHom.toLinearMap_apply,
    Matrix.entryLinearMap_apply, weight_prod_lastChord, hl]
  simp only [DFunLike.coe_fn_eq, h]
  split_ifs
  · rw [smul_eq_mul, ← mul_pow, neg_one_mul, neg_neg, one_pow]
  · rw [smul_zero]

/-- The value of a noncommutative polynomial at the chords to the last strand. -/
def ofLetters : FreeAlgebra R (Fin k) →ₐ[R] ChordAlgebra R (Fin (k + 1)) :=
  FreeAlgebra.lift R (lastChord R)

/-- The value of a word is the product of its chords. -/
theorem ofLetters_basis (w : FreeMonoid (Fin k)) :
    ofLetters R (FreeAlgebra.basisFreeMonoid R _ w) = (w.toList.map (lastChord R)).prod := by
  rw [FreeAlgebra.basisFreeMonoid_apply, FreeMonoid.lift_apply, map_list_prod, List.map_map]
  congr 2
  funext i
  exact FreeAlgebra.lift_ι_apply _ _

/-- On polynomials of degree `k` the functional is the coefficient of the ordered word. -/
theorem orderedCoeff_ofLetters {y : FreeAlgebra R (Fin k)}
    (hy : y ∈ FreeAlgebra.gradedPart R (Fin k) k) : orderedCoeff R k (ofLetters R y) =
      (FreeAlgebra.basisFreeMonoid R (Fin k)).repr y (.ofList (List.finRange k)) := by
  classical
  rw [FreeAlgebra.gradedPart_eq_span_basis] at hy
  induction hy using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨w, hw, rfl⟩ := hy
    rw [ofLetters_basis, orderedCoeff_prod R _ hw, Module.Basis.repr_self, Finsupp.single_apply]
    exact if_congr Iff.rfl rfl rfl
  | zero => simp
  | add x y _ _ hx hy => simp only [map_add, hx, hy, Finsupp.add_apply]
  | smul r x _ hx => simp only [map_smul, hx, Finsupp.smul_apply]

/-- The substitution of the sum of the new letters over `i` for the letter `i`. -/
def spread (c : Fin k → Fin n) : FreeAlgebra R (Fin n) →ₐ[R] FreeAlgebra R (Fin k) :=
  FreeAlgebra.lift R fun i => ∑ m with c m = i, FreeAlgebra.ι R m

/-- The substitution keeps the degree. -/
theorem spread_mem (c : Fin k → Fin n) (i : Fin n) :
    spread R c (FreeAlgebra.ι R i) ∈ FreeAlgebra.gradedPart R (Fin k) 1 := by
  rw [spread, FreeAlgebra.lift_ι_apply, FreeAlgebra.gradedPart, pow_one]
  exact Submodule.sum_mem _ fun m _ => Submodule.subset_span ⟨m, rfl⟩

/-- A word occurs in the image of a word exactly when it lies over it. -/
theorem repr_spread (c : Fin k → Fin n) (l : List (Fin n)) (v : List (Fin k))
    (h : v.length = l.length) : (FreeAlgebra.basisFreeMonoid R (Fin k)).repr
      (spread R c (l.map (FreeAlgebra.ι R)).prod) (.ofList v) = if v.map c = l then 1 else 0 := by
  classical
  have hι (m : Fin k) : FreeAlgebra.ι R m =
      FreeAlgebra.basisFreeMonoid R (Fin k) (.ofList [m]) := by
    rw [FreeAlgebra.basisFreeMonoid_apply]
    rfl
  induction l generalizing v with
  | nil =>
    obtain rfl := List.length_eq_zero_iff.1 h
    have h₁ : (1 : FreeAlgebra R (Fin k)) =
        FreeAlgebra.basisFreeMonoid R (Fin k) (.ofList []) := by
      rw [FreeAlgebra.basisFreeMonoid_apply]
      rfl
    rw [List.map_nil, List.prod_nil, map_one, h₁, Module.Basis.repr_self, Finsupp.single_eq_same]
    rfl
  | cons i l ih =>
    cases v with
    | nil => simp at h
    | cons m v =>
      rw [List.map_cons, List.prod_cons, map_mul,
        FreeAlgebra.repr_mul_of_mem_gradedPart (spread_mem R c i)]
      simp only [FreeMonoid.toList_ofList, List.take_succ_cons, List.take_zero,
        List.drop_succ_cons, List.drop_zero]
      rw [ih v (by simpa using h), spread, FreeAlgebra.lift_ι_apply, map_sum,
        Finsupp.finsetSum_apply]
      have h₂ (x : Fin k) : (FreeAlgebra.basisFreeMonoid R (Fin k)).repr (FreeAlgebra.ι R x)
          (.ofList [m]) = if x = m then 1 else 0 := by
        rw [hι, Module.Basis.repr_self, Finsupp.single_apply]
        exact if_congr (FreeMonoid.ofList.injective.eq_iff.trans List.singleton_inj) rfl rfl
      simp only [h₂, Finset.sum_ite_eq', Finset.mem_filter, Finset.mem_univ, true_and,
        List.map_cons, List.cons.injEq]
      split_ifs <;> simp_all

/-- The strand of which a new strand is a copy: the last strand for the last one. -/
def copyOf (c : Fin k → Fin n) (a : Fin (k + 1)) : Option (Fin (n + 1)) :=
  some (Fin.lastCases (motive := fun _ => Fin (n + 1)) (Fin.last n) (fun m => (c m).castSucc) a)

/-- Cabling substitutes for each letter the sum of its copies. -/
theorem pull_ofLetters (c : Fin k → Fin n) (y : FreeAlgebra R (Fin n)) :
    ChordAlgebra.pull R (copyOf c) (ofLetters R y) = ofLetters R (spread R c y) := by
  refine DFunLike.congr_fun (f := (ChordAlgebra.pull R (copyOf c)).comp (ofLetters R))
    (g := (ofLetters R).comp (spread R c)) (FreeAlgebra.hom_ext (funext fun i => ?_)) y
  simp only [Function.comp_apply, AlgHom.comp_apply, ofLetters, spread, FreeAlgebra.lift_ι_apply,
    map_sum]
  rw [lastChord, ChordAlgebra.pull_of_chord R _ (Fin.castSucc_ne_last i)]
  simp [Finset.sum_filter, Fin.sum_univ_castSucc, copyOf, lastChord, Fin.castSucc_ne_last,
    (Fin.castSucc_ne_last _).symm]

/-- The functional that picks a given word in the chords to the last strand. -/
def wordCoeff (c : Fin k → Fin n) : ChordAlgebra R (Fin (n + 1)) →ₗ[R] R :=
  (orderedCoeff R k).comp (ChordAlgebra.pull R (copyOf c)).toLinearMap

/-- The functional is one at its word and zero at the other words of the same length. -/
theorem wordCoeff_prod (c : Fin k → Fin n) (l : List (Fin n)) (hl : l.length = k) :
    wordCoeff R c (l.map (lastChord R)).prod = if List.ofFn c = l then 1 else 0 := by
  have h₁ : (l.map (lastChord R)).prod = ofLetters R (l.map (FreeAlgebra.ι R)).prod := by
    rw [map_list_prod, List.map_map]
    congr 2
    funext i
    exact (FreeAlgebra.lift_ι_apply _ _).symm
  have h₂ (l : List (Fin n)) : spread R c (l.map (FreeAlgebra.ι R)).prod ∈
      FreeAlgebra.gradedPart R (Fin k) l.length := by
    induction l with
    | nil => exact (map_one (spread R c)).symm ▸ SetLike.one_mem_graded _
    | cons i l ih =>
      rw [List.map_cons, List.prod_cons, map_mul, List.length_cons, add_comm]
      exact SetLike.mul_mem_graded (spread_mem R c i) ih
  rw [wordCoeff, LinearMap.comp_apply, AlgHom.toLinearMap_apply, h₁, pull_ofLetters,
    orderedCoeff_ofLetters R (hl ▸ h₂ l), repr_spread R c l _ (by simp [hl]), List.ofFn_eq_map]

/-! ### The embedding -/

variable (n) in
/-- The homomorphism from the algebra of horizontal chord diagrams to the algebra of all chord
diagrams that sends a chord to the same chord. -/
def toChords : HorizontalAlgebra R n →ₐ[R] ChordAlgebra R (Fin n) :=
  HorizontalAlgebra.liftFamily (fun i j => ChordAlgebra.of R _ (Diagram.chord i j))
    (fun i j => by
      rcases eq_or_ne i j with rfl | h
      · rfl
      · rw [Diagram.chord_comm h])
    (fun _ _ _ hij hil hjl => ChordAlgebra.of_chord_mul_add hij hil hjl)
    fun _ _ _ _ hij hlm hil him hjl hjm => ChordAlgebra.of_chord_mul_comm hij hlm hil him hjl hjm

variable {R}

/-- A chord goes to the same chord. -/
theorem toChords_chord {i j : Fin n} (h : i ≠ j) :
    toChords R n (HorizontalAlgebra.chord R i j h) = ChordAlgebra.of R _ (Diagram.chord i j) :=
  HorizontalAlgebra.liftFamily_chord ..

/-- The term of degree zero is the counit. -/
theorem coeff_zero_gradeHom {ι : Type*} [DecidableEq ι] (x : ChordAlgebra R ι) :
    (ChordAlgebra.gradeHom R ι x).coeff 0 = algebraMap R _ (ChordAlgebra.counit R ι x) := by
  refine LinearMap.congr_fun (f := (Polynomial.lcoeff _ 0).restrictScalars R ∘ₗ
      (ChordAlgebra.gradeHom R ι).toLinearMap)
    (g := Algebra.linearMap R _ ∘ₗ (ChordAlgebra.counit R ι).toLinearMap)
    (LinearMap.ext_on_range (ChordAlgebra.span_range_of R) fun D => ?_) x
  change (ChordAlgebra.gradeHom R ι (ChordAlgebra.of R ι D)).coeff 0 =
    algebraMap R _ (ChordAlgebra.counit R ι (ChordAlgebra.of R ι D))
  rw [ChordAlgebra.gradeHom_of, ChordAlgebra.counit_of, Polynomial.coeff_monomial]
  split_ifs with h
  · rw [Diagram.eq_one_of_degree_eq_zero h, map_one, map_one]
  · rw [map_zero]

variable (R n) in
/-- The coproduct followed by the deletion of the last strand from the second part: the sum of the
splittings of a diagram in which the second part has no chord on the last strand. -/
def split : ChordAlgebra R (Fin (n + 1)) →ₐ[R]
    ChordAlgebra R (Fin (n + 1)) ⊗[R] ChordAlgebra R (Fin n) :=
  (Algebra.TensorProduct.map (AlgHom.id R _)
    (ChordAlgebra.pull R fun a : Fin n => some a.castSucc)).comp
      (Bialgebra.comulAlgHom R (ChordAlgebra R (Fin (n + 1))))

/-- A chord to the last strand lies in the first part. -/
theorem split_lastChord (i : Fin n) : split R n (lastChord R i) = lastChord R i ⊗ₜ 1 := by
  have h : Coalgebra.comul (R := R) (lastChord R i) =
    lastChord R i ⊗ₜ[R] 1 + 1 ⊗ₜ[R] lastChord R i := ChordAlgebra.comul_of_chord R _ _
  rw [split, AlgHom.comp_apply, Bialgebra.comulAlgHom_apply, h, map_add,
    Algebra.TensorProduct.map_tmul, Algebra.TensorProduct.map_tmul, map_one, lastChord,
    ChordAlgebra.pull_of_chord R _ (Fin.castSucc_ne_last i)]
  simp [Fin.castSucc_ne_last]

/-- A word in the chords to the last strand lies in the first part. -/
theorem split_prod (l : List (Fin n)) :
    split R n (l.map (lastChord R)).prod = (l.map (lastChord R)).prod ⊗ₜ 1 := by
  induction l with
  | nil => exact map_one _
  | cons i l ih =>
    rw [List.map_cons, List.prod_cons, map_mul, ih, split_lastChord,
      Algebra.TensorProduct.tmul_mul_tmul, one_mul]

/-- A chord between the first strands lies in the first or in the second part. -/
theorem split_chord {i j : Fin n} (h : i ≠ j) :
    split R n (ChordAlgebra.of R _ (Diagram.chord i.castSucc j.castSucc)) =
      ChordAlgebra.of R _ (Diagram.chord i.castSucc j.castSucc) ⊗ₜ 1 +
        1 ⊗ₜ ChordAlgebra.of R _ (Diagram.chord i j) := by
  have h' : Coalgebra.comul (R := R) (ChordAlgebra.of R _ (Diagram.chord i.castSucc j.castSucc)) =
    ChordAlgebra.of R _ (Diagram.chord i.castSucc j.castSucc) ⊗ₜ[R] 1 +
      1 ⊗ₜ[R] ChordAlgebra.of R _ (Diagram.chord i.castSucc j.castSucc) :=
    ChordAlgebra.comul_of_chord R _ _
  rw [split, AlgHom.comp_apply, Bialgebra.comulAlgHom_apply, h', map_add,
    Algebra.TensorProduct.map_tmul, Algebra.TensorProduct.map_tmul, map_one,
    ChordAlgebra.pull_of_chord R _ ((Fin.castSucc_injective n).ne h)]
  simp [Finset.filter_eq']

/-- The splittings with empty first part give the diagram on the first strands back. -/
theorem counit_split (a : HorizontalAlgebra R n) :
    TensorProduct.lid R _ ((ChordAlgebra.counit R _).toLinearMap.rTensor _
      (split R n (toChords R (n + 1) (HorizontalAlgebra.inclSucc R n a)))) = toChords R n a := by
  let φ : ChordAlgebra R (Fin (n + 1)) ⊗[R] ChordAlgebra R (Fin n) →ₐ[R] ChordAlgebra R (Fin n) :=
    (Algebra.TensorProduct.lid R (ChordAlgebra R (Fin n))).toAlgHom.comp
      (Algebra.TensorProduct.map (ChordAlgebra.counit R _) (AlgHom.id R _))
  have h : (φ.comp (split R n)).comp ((toChords R (n + 1)).comp (HorizontalAlgebra.inclSucc R n)) =
      toChords R n := by
    refine HorizontalAlgebra.algHom_ext fun c => ?_
    obtain ⟨i, j, h, rfl⟩ := Chord.exists_eq_mk c
    change φ (split R n (toChords R (n + 1) (HorizontalAlgebra.inclSucc R n
      (HorizontalAlgebra.chord R i j h)))) = toChords R n (HorizontalAlgebra.chord R i j h)
    rw [HorizontalAlgebra.inclSucc_chord, toChords_chord, toChords_chord, split_chord h]
    simp [φ, ChordAlgebra.counit_of, Diagram.degree_chord]
  exact DFunLike.congr_fun h a

/-- The functional that picks a given word, and is zero in the other degrees. -/
def headCoeff (c : Fin k → Fin n) : ChordAlgebra R (Fin (n + 1)) →ₗ[R] R :=
  wordCoeff R c ∘ₗ (Polynomial.lcoeff _ k).restrictScalars R ∘ₗ
    (ChordAlgebra.gradeHom R _).toLinearMap

/-- The degree of a word is its length. -/
theorem prod_lastChord_mem (l : List (Fin n)) :
    (l.map (lastChord R)).prod ∈ ChordAlgebra.degreePart R (Fin (n + 1)) l.length := by
  induction l with
  | nil => exact SetLike.one_mem_graded _
  | cons i l ih =>
    rw [List.map_cons, List.prod_cons, List.length_cons, add_comm l.length]
    exact SetLike.mul_mem_graded (ChordAlgebra.of_chord_mem_degreePart R _ _) ih

/-- The value of the functional at a diagram that begins with a word at least as long. -/
theorem headCoeff_mul (c : Fin k → Fin n) (l : List (Fin n)) (hl : k ≤ l.length)
    (x : ChordAlgebra R (Fin (n + 1))) : headCoeff c ((l.map (lastChord R)).prod * x) =
      (if List.ofFn c = l then 1 else 0) * ChordAlgebra.counit R _ x := by
  have h : headCoeff c ((l.map (lastChord R)).prod * x) = wordCoeff R c
      ((ChordAlgebra.gradeHom R _ ((l.map (lastChord R)).prod * x)).coeff k) := rfl
  rw [h, map_mul, ChordAlgebra.gradeHom_of_mem R _ (prod_lastChord_mem l)]
  rw [← Polynomial.C_mul_X_pow_eq_monomial, mul_assoc, Polynomial.coeff_C_mul,
    Polynomial.coeff_X_pow_mul']
  split_ifs with h₁ h₂ h₂
  · rw [Nat.sub_eq_zero_of_le hl, coeff_zero_gradeHom, ← Algebra.commutes, ← Algebra.smul_def,
      map_smul, wordCoeff_prod R c l (h₁.antisymm hl), if_pos h₂, smul_eq_mul, mul_comm]
  · rw [Nat.sub_eq_zero_of_le hl, coeff_zero_gradeHom, ← Algebra.commutes, ← Algebra.smul_def,
      map_smul, wordCoeff_prod R c l (h₁.antisymm hl), if_neg h₂, smul_zero, zero_mul]
  · exact absurd (h₂ ▸ (List.length_ofFn ..).le) h₁
  · rw [mul_zero, map_zero, zero_mul]

/-- The diagram on the first strands that follows a given word in the chords to the last one. -/
def restCoeff (c : Fin k → Fin n) : ChordAlgebra R (Fin (n + 1)) →ₗ[R] ChordAlgebra R (Fin n) :=
  (TensorProduct.lid R _).toLinearMap ∘ₗ (headCoeff c).rTensor _ ∘ₗ (split R n).toLinearMap

/-- The value at a combed diagram whose word is at least as long as the given one. -/
theorem restCoeff_mul (c : Fin k → Fin n) (l : List (Fin n)) (hl : k ≤ l.length)
    (a : HorizontalAlgebra R n) :
    restCoeff c ((l.map (lastChord R)).prod *
        toChords R (n + 1) (HorizontalAlgebra.inclSucc R n a)) =
      if List.ofFn c = l then toChords R n a else 0 := by
  have h₂ (z : ChordAlgebra R (Fin (n + 1)) ⊗[R] ChordAlgebra R (Fin n)) :
      TensorProduct.lid R _ ((headCoeff c).rTensor _ ((l.map (lastChord R)).prod ⊗ₜ 1 * z)) =
        (if List.ofFn c = l then 1 else 0 : R) •
          TensorProduct.lid R _ ((ChordAlgebra.counit R _).toLinearMap.rTensor _ z) := by
    induction z using TensorProduct.induction_on with
    | zero => simp
    | tmul x y =>
      rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul, LinearMap.rTensor_tmul,
        headCoeff_mul c l hl, LinearMap.rTensor_tmul, TensorProduct.lid_tmul,
        TensorProduct.lid_tmul, mul_smul]
      rfl
    | add x y hx hy => simp only [mul_add, map_add, hx, hy, smul_add]
  have h₃ : restCoeff c ((l.map (lastChord R)).prod *
      toChords R (n + 1) (HorizontalAlgebra.inclSucc R n a)) =
    TensorProduct.lid R _ ((headCoeff c).rTensor _ (split R n ((l.map (lastChord R)).prod *
      toChords R (n + 1) (HorizontalAlgebra.inclSucc R n a)))) := rfl
  rw [h₃, map_mul, split_prod, h₂, counit_split, ite_smul, one_smul, zero_smul]

/-- The image of a combed diagram. -/
theorem toChords_combEquiv (w : FreeMonoid (Fin n)) (a : HorizontalAlgebra R n) :
    toChords R (n + 1) (HorizontalAlgebra.combEquiv R n
        (FreeAlgebra.basisFreeMonoid R _ w ⊗ₜ a)) =
      (w.toList.map (lastChord R)).prod *
        toChords R (n + 1) (HorizontalAlgebra.inclSucc R n a) := by
  have h : (toChords R (n + 1)).comp (HorizontalAlgebra.strandFree R (Fin.last n)) =
      ofLetters R := by
    refine FreeAlgebra.hom_ext (funext fun i => ?_)
    simp only [Function.comp_apply, AlgHom.comp_apply, HorizontalAlgebra.strandFree, ofLetters,
      FreeAlgebra.lift_ι_apply]
    exact toChords_chord _
  rw [HorizontalAlgebra.combEquiv_tmul, map_mul, ← ofLetters_basis, ← h]
  rfl

/-- **Horizontal chord diagrams embed in all chord diagrams**, over any commutative ring. -/
theorem toChords_injective (n : ℕ) : Function.Injective (toChords R n) := by
  induction n with
  | zero =>
    have h := (HorizontalAlgebra.bijective_algebraMap_of_le_one R 0 zero_le_one).2
    intro x y hxy
    obtain ⟨r, rfl⟩ := h x
    obtain ⟨s, rfl⟩ := h y
    rw [AlgHom.commutes, AlgHom.commutes] at hxy
    rw [ChordAlgebra.algebraMap_injective R _ hxy]
  | succ n ih =>
    rw [injective_iff_map_eq_zero]
    intro x hx
    obtain ⟨t, rfl⟩ := (HorizontalAlgebra.combEquiv R n).surjective x
    obtain ⟨y, rfl⟩ := TensorProduct.eq_repr_basis_left (FreeAlgebra.basisFreeMonoid R (Fin n)) t
    have hy : y = 0 := by
      by_contra hy
      obtain ⟨w, hw, hmin⟩ := y.support.exists_min_image FreeMonoid.length
        (Finsupp.support_nonempty_iff.2 hy)
      have h := congrArg (restCoeff w.toList.get) hx
      rw [Finsupp.sum, map_sum, map_sum, map_sum, map_zero, Finset.sum_eq_single_of_mem w hw] at h
      · rw [toChords_combEquiv, restCoeff_mul _ _ le_rfl, if_pos (List.ofFn_get _)] at h
        exact Finsupp.mem_support_iff.1 hw (ih (h.trans (map_zero _).symm))
      · intro u hu huw
        rw [toChords_combEquiv, restCoeff_mul w.toList.get u.toList (hmin u hu), if_neg]
        rw [List.ofFn_get]
        exact fun e => huw (FreeMonoid.toList.injective e.symm)
    rw [hy, Finsupp.sum_zero_index, map_zero]

end

end Published3.HorizontalEmbedding
