import Canon.Lemmas.Soergel.Singular.PieceBound.Basic
import Canon.Lemmas.Soergel.Singular.PolynomialAction
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.RingTheory.TensorProduct.MvPolynomial

/-!
# The lowest pieces of the complexes of small coloured words

The complex of a negative crossing of two strands of colour one, seen inside the complex of the
word of this one letter, has in internal degree `-1` one generator in each of the homological
degrees zero and one.  The two rings act differently on the first and alike on the second.

## Main results

* `Soergel.Singular.negWordEquiv`: the complex of the word is that of the crossing.
* `Soergel.Singular.finrank_piece_negWord`: its piece of bidegree `(-1, 1)` has rank one.
-/

noncomputable section

namespace Soergel.Singular

open TensorProduct MvPolynomial GradedBimoduleComplex

section Pieces

variable {K : Type} [Field K]

/-- A linear equivalence that maps pieces into pieces maps them onto the pieces. -/
theorem symm_mem_piece {ι κ ι' κ' : Type} {wl : ι → ℤ} {wr : κ → ℤ}
    (M : GradedBimoduleComplex K wl wr) {wl' : ι' → ℤ} {wr' : κ' → ℤ}
    {M' : GradedBimoduleComplex K wl' wr'} (e : M.carrier ≃ₗ[K] M'.carrier)
    (he : ∀ a c m, m ∈ M.piece a c → e m ∈ M'.piece a c) {a c : ℤ} {y : M'.carrier}
    (hy : y ∈ M'.piece a c) : e.symm y ∈ M.piece a c := by
  let P : ℤ × ℤ → Submodule K M.carrier := fun x => M.piece x.1 x.2
  let Q : ℤ × ℤ → Submodule K M'.carrier := fun x => M'.piece x.1 x.2
  have key : Internal.proj Q M'.isInternal (a, c) ∘ₗ e.toLinearMap =
      e.toLinearMap ∘ₗ Internal.proj P M.isInternal (a, c) := by
    refine Internal.ext_of_isInternal P M.isInternal fun x v hv => ?_
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe]
    by_cases hx : (a, c) = x
    · subst hx
      rw [Internal.proj_of_mem P M.isInternal hv,
        Internal.proj_of_mem Q M'.isInternal (he _ _ _ hv)]
    · rw [Internal.proj_of_mem_ne P M.isInternal hx hv, map_zero,
        Internal.proj_of_mem_ne Q M'.isInternal hx (he _ _ _ hv)]
  have h := LinearMap.congr_fun key (e.symm y)
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply] at h
  rw [Internal.proj_of_mem Q M'.isInternal hy] at h
  have hs := congrArg e.symm h
  rw [LinearEquiv.symm_apply_apply] at hs
  rw [hs]
  exact Internal.proj_mem P M.isInternal (a, c) _

variable (K)

/-- The pieces of the polynomial ring of constants. -/
theorem finrank_weighted_zero {σ : Type} {w : σ → ℤ} [Finite σ] (hw : ∀ s, 0 < w s) :
    Module.finrank K ↥(weightedHomogeneousSubmodule K w 0) = 1 := by
  have h : weightedHomogeneousSubmodule K w 0 = Submodule.span K {(1 : MvPolynomial σ K)} := by
    refine le_antisymm (fun p hp => Submodule.mem_span_singleton.2 ⟨coeff 0 p, ?_⟩)
      ((Submodule.span_singleton_le_iff_mem _ _).2 (isWeightedHomogeneous_one K w))
    rw [smul_eq_C_mul, mul_one]
    refine MvPolynomial.ext _ _ fun e => ?_
    classical
    rw [coeff_C]
    split_ifs with he
    · rw [← he]
    · by_contra hne
      have hw0 := (mem_weightedHomogeneousSubmodule K _ _ _).mp hp (Ne.symm hne)
      obtain ⟨i, hi⟩ := Finsupp.ne_iff.1 (Ne.symm he)
      rw [Finsupp.weight_apply, Finsupp.sum] at hw0
      have := (Finset.sum_eq_zero_iff_of_nonneg fun s _ => nsmul_nonneg (hw s).le _).1 hw0 i
        (Finsupp.mem_support_iff.2 hi)
      rw [nsmul_eq_mul] at this
      rcases mul_eq_zero.1 this with h' | h'
      · exact hi (Nat.cast_eq_zero.1 h')
      · exact (hw i).ne' h'
  rw [h, finrank_span_singleton one_ne_zero]

/-- The pieces of the ring as a complex. -/
theorem finrank_regular_piece {σ : Type} (w : σ → ℤ) (a i : ℤ) :
    Module.finrank K ↥((regularGraded K w).piece a i) =
      if i = 0 then Module.finrank K ↥(weightedHomogeneousSubmodule K w a) else 0 := by
  by_cases hi : i = 0
  · subst hi
    rw [if_pos rfl]
    have h : (regularGraded K w).piece a 0 =
        (weightedHomogeneousSubmodule K w a).map (ofPoly K w).toLinearMap := by
      change ((if (0 : ℤ) = 0 then weightedHomogeneousSubmodule K w a else ⊥) :
        Submodule K (MvPolynomial σ K)) = (weightedHomogeneousSubmodule K w a).map LinearMap.id
      rw [if_pos rfl, Submodule.map_id]
    rw [h]
    exact ((ofPoly K w).submoduleMap _).finrank_eq.symm
  · rw [if_neg hi, show (regularGraded K w).piece a i = ⊥ from if_neg hi]
    exact finrank_bot K _

end Pieces

section NegWord

variable (K : Type) [Field K]

/-- Two strands of colour one. -/
abbrev twoOnes : Fin 2 → ℕ := fun _ => 1

/-- The word with one negative crossing. -/
abbrev negWord : List (Fin (2 - 1) × Bool) := [(0, false)]

instance : IsEmpty (OtherVar twoOnes 0) := by
  refine ⟨fun ⟨⟨s, r⟩, h1, h2⟩ => ?_⟩
  fin_cases s
  · exact h1 rfl
  · exact h2 rfl

/-- The inclusion of the crossing in the complex of the letter. -/
def toLetter :
    (negativeCrossing K 1 1).carrier ≃ₗ[K] (letterComplex twoOnes 0 K false).carrier :=
  (TensorProduct.rid K (negativeCrossing K 1 1).carrier).symm.trans
    (TensorProduct.congr (LinearEquiv.refl K _)
      (MvPolynomial.isEmptyAlgEquiv K (OtherVar twoOnes 0)).symm.toLinearEquiv)

/-- The complex of the word is that of the crossing. -/
def negWordEquiv :
    (negativeCrossing K 1 1).carrier ≃ₗ[K] (braidComplex K twoOnes negWord).carrier :=
  (toLetter K).trans (rightUnitEquiv (letterComplex twoOnes 0 K false))

theorem toLetter_apply (m : (negativeCrossing K 1 1).carrier) :
    toLetter K m = m ⊗ₜ[K] (1 : MvPolynomial (OtherVar twoOnes 0) K) := by
  change m ⊗ₜ[K] (MvPolynomial.isEmptyAlgEquiv K (OtherVar twoOnes 0)).symm 1 = _
  rw [map_one]

theorem toLetter_mem (a c : ℤ) (m : (negativeCrossing K 1 1).carrier)
    (hm : m ∈ (negativeCrossing K 1 1).piece a c) :
    toLetter K m ∈ (letterComplex twoOnes 0 K false).piece a c := by
  rw [toLetter_apply]
  change m ⊗ₜ[K] (1 : MvPolynomial (OtherVar twoOnes 0) K) ∈
    extendedPiece (negativeCrossing K 1 1)
      (fun y : OtherVar twoOnes 0 => colourWeight twoOnes y.1) a c
  refine Submodule.subset_span ⟨(a, c), m, 1, hm, ?_, rfl⟩
  simp only [sub_self]
  exact (isWeightedHomogeneous_one K _)

theorem negWordEquiv_mem (a c : ℤ) (m : (negativeCrossing K 1 1).carrier)
    (hm : m ∈ (negativeCrossing K 1 1).piece a c) :
    negWordEquiv K m ∈ (braidComplex K twoOnes negWord).piece a c := by
  have := tmul_mem_piece (letterComplex twoOnes 0 K false) (regularGraded K _)
    (toLetter_mem K a c m hm) ofPoly_one_mem
  rwa [add_zero, add_zero] at this

theorem xl_negWordEquiv (x : ColourVar twoOnes) (g : Fin 1 ⊕ Fin 1)
    (hg : leftStrandVar twoOnes 0 x = .inl g) (m : (negativeCrossing K 1 1).carrier) :
    (braidComplex K twoOnes negWord).xl x (negWordEquiv K m) =
      negWordEquiv K ((negativeCrossing K 1 1).xl g m) := by
  change tmul _ _ ((letterComplex twoOnes 0 K false).xl x (toLetter K m)) (ofPoly K _ 1) =
    tmul _ _ (toLetter K ((negativeCrossing K 1 1).xl g m)) (ofPoly K _ 1)
  congr 1
  rw [toLetter_apply, toLetter_apply]
  change extendedOp (negativeCrossing K 1 1) (negativeCrossing K 1 1).xl
    (leftStrandVar twoOnes 0 x) (m ⊗ₜ 1) = _
  rw [hg]
  rfl

theorem xr_negWordEquiv (x : ColourVar twoOnes) (g : Fin 1 ⊕ Fin 1)
    (hg : rightStrandVar twoOnes 0 x = .inl g) (m : (negativeCrossing K 1 1).carrier) :
    (braidComplex K twoOnes negWord).xr x (negWordEquiv K m) =
      negWordEquiv K ((negativeCrossing K 1 1).xr g m) := by
  change tmul _ _ (toLetter K m) ((regularGraded K _).xl x (ofPoly K _ 1)) =
    tmul _ _ (toLetter K ((negativeCrossing K 1 1).xr g m)) (ofPoly K _ 1)
  rw [← xr_tmul]
  congr 1
  rw [toLetter_apply, toLetter_apply]
  change extendedOp (negativeCrossing K 1 1) (negativeCrossing K 1 1).xr
    (rightStrandVar twoOnes 0 x) (m ⊗ₜ 1) = _
  rw [hg]
  rfl

/-- The generator of the term in homological degree `i`. -/
def crossingUnit (i : Fin 2) : (negativeCrossing K 1 1).carrier :=
  Pi.single (M := fun i : Fin (min 1 1 + 1) => SquareRing K 1 1 i) i 1

/-- In internal degree `-1` a term consists of the multiples of its generator. -/
theorem mem_piece_negOne {c : ℤ} {m : (negativeCrossing K 1 1).carrier}
    (hm : m ∈ (negativeCrossing K 1 1).piece (-1) c) :
    (∀ i : Fin 2, c ≠ (i : ℤ) → m i = 0) ∧
      ∀ i : Fin 2, c = (i : ℤ) → ∃ r : K, m = r • crossingUnit K i := by
  have h := Internal.mem_placedPiece.mp hm
  refine ⟨fun i hi => (h i).2 hi, fun i hi => ?_⟩
  obtain ⟨f, hf, he⟩ := (h i).1 hi
  have h0 : (-1 : ℤ) + (((1 * 1 : ℕ) : ℤ) - (i : ℤ) * i + i) = 0 := by fin_cases i <;> rfl
  rw [SetLike.mem_coe, mem_weightedHomogeneousSubmodule] at hf
  have hfC : f = C (coeff 0 f) := by
    classical
    refine MvPolynomial.ext _ _ fun e => ?_
    rw [coeff_C]
    split_ifs with he0
    · rw [← he0]
    · by_contra hne
      obtain ⟨g, hg⟩ := Finsupp.ne_iff.1 (Ne.symm he0)
      have hw := hf hne
      rw [Finsupp.weight_apply, Finsupp.sum] at hw
      have hpos := squareWeight_pos 1 1 (i : ℕ)
      have hlt : (0 : ℤ) < ∑ s ∈ e.support, e s • squareWeight 1 1 (i : ℕ) s :=
        Finset.sum_pos' (fun s _ => nsmul_nonneg (hpos s).le _)
          ⟨g, Finsupp.mem_support_iff.2 hg, nsmul_pos (hpos g) hg⟩
      push_cast at h0
      omega
  refine ⟨coeff 0 f, funext fun i' => ?_⟩
  change m i' = coeff 0 f •
    (Pi.single (M := fun i : Fin (min 1 1 + 1) => SquareRing K 1 1 i) i 1) i'
  by_cases hii : i' = i
  · subst hii
    rw [Pi.single_eq_same, ← he]
    conv_lhs => rw [hfC]
    rw [← Algebra.algebraMap_eq_smul_one]
    rfl
  · rw [Pi.single_eq_of_ne hii, smul_zero]
    exact (h i').2 fun hc => hii (Fin.ext (by omega))

/-- On the first term the two actions of the first variable differ. -/
theorem leftValue_ne_rightValue :
    leftValue K 1 1 0 (.inl 0) ≠ rightValue K 1 1 0 (.inl 0) := by
  let v : MvPolynomial (SquareGen 1 1 0) K →ₐ[K] K := MvPolynomial.aeval fun g =>
    match g with
    | .common r => r.elim0
    | .leftFirst _ => 1
    | .leftSecond _ => 0
    | .rightFirst _ => 0
    | .rightSecond _ => 1
  have hker : ∀ p ∈ squareIdeal K 1 1 0, v p = 0 := by
    refine fun p hp => Submodule.span_induction ?_ (map_zero v)
      (fun x y _ _ hx hy => by rw [map_add, hx, hy, add_zero])
      (fun a x _ hx => by rw [smul_eq_mul, map_mul, hx, mul_zero]) hp
    rintro _ ⟨t, rfl⟩
    change v.toRingHom ((squareRelation K 1 1 0).coeff t) = 0
    rw [← Polynomial.coeff_map]
    simp [squareRelation, freePoly, monicOf, v]
    rw [mul_comm, sub_self]
  intro h
  have h' : (Ideal.Quotient.lift (squareIdeal K 1 1 0) v.toRingHom hker)
      (leftValue K 1 1 0 (.inl 0)) = (Ideal.Quotient.lift (squareIdeal K 1 1 0) v.toRingHom hker)
      (rightValue K 1 1 0 (.inl 0)) := by rw [h]
  simp [leftValue, rightValue, leftImage, squarePoly, monicOf, v] at h'

/-- On the second term the two rings act alike. -/
theorem leftValue_eq_rightValue (g : Fin 1 ⊕ Fin 1) :
    leftValue K 1 1 1 g = rightValue K 1 1 1 g := by
  have h := squarePoly_relation K 1 1 1
  rcases g with r | r <;> obtain rfl := Subsingleton.elim r 0
  · simp [leftValue, rightValue, leftImage, squarePoly, monicOf]
  · have h0 := congrArg (fun P => P.coeff 0) h
    simp [squarePoly, monicOf] at h0
    simp [leftValue, rightValue, leftImage, squarePoly, monicOf, h0]

/-- The first variable. -/
abbrev firstVar : ColourVar twoOnes := ⟨0, 0⟩

/-- The first variable as a left and as a right variable of the crossing. -/
theorem strandVar_lo :
    leftStrandVar twoOnes 0 firstVar = .inl (.inl 0) ∧
      rightStrandVar twoOnes 0 firstVar = .inl (.inl 0) :=
  ⟨rfl, rfl⟩

/-- Every variable belongs to one of the two strands, in the same way on both sides. -/
theorem strandVar_cases (x : ColourVar twoOnes) :
    ∃ g : Fin 1 ⊕ Fin 1, leftStrandVar twoOnes 0 x = .inl g ∧
      rightStrandVar twoOnes 0 x = .inl g := by
  obtain ⟨s, r⟩ := x
  obtain rfl := Subsingleton.elim r 0
  fin_cases s
  · exact ⟨.inl 0, rfl, rfl⟩
  · exact ⟨.inr 0, rfl, rfl⟩

/-- The second term of the crossing is not zero in degree zero. -/
theorem crossingUnit_one_ne_zero : crossingUnit K 1 ≠ 0 := fun h => by
  let v : MvPolynomial (SquareGen 1 1 1) K →ₐ[K] K := MvPolynomial.aeval 0
  have hker : ∀ p ∈ squareIdeal K 1 1 1, v p = 0 := by
    refine fun p hp => Submodule.span_induction ?_ (map_zero v)
      (fun x y _ _ hx hy => by rw [map_add, hx, hy, add_zero])
      (fun a x _ hx => by rw [smul_eq_mul, map_mul, hx, mul_zero]) hp
    rintro _ ⟨t, rfl⟩
    change v.toRingHom ((squareRelation K 1 1 1).coeff t) = 0
    rw [← Polynomial.coeff_map]
    simp [squareRelation, freePoly, monicOf, v]
  have h1 := congrFun h (1 : Fin 2)
  change Pi.single (M := fun i : Fin (min 1 1 + 1) => SquareRing K 1 1 i) 1 1 1 = 0 at h1
  rw [Pi.single_eq_same] at h1
  have h2 := congrArg (Ideal.Quotient.lift (squareIdeal K 1 1 1) v.toRingHom hker) h1
  rw [map_one, map_zero] at h2
  exact one_ne_zero h2

/-- In bidegree `(-1, 1)` the complex of the word has rank one. -/
theorem finrank_piece_negWord :
    Module.finrank K ↥((braidComplex K twoOnes negWord).piece (-1) 1) = 1 := by
  have hspan : (braidComplex K twoOnes negWord).piece (-1) 1 =
      Submodule.span K {negWordEquiv K (crossingUnit K 1)} := by
    refine le_antisymm (fun y hy => Submodule.mem_span_singleton.2 ?_)
      ((Submodule.span_singleton_le_iff_mem _ _).2 (negWordEquiv_mem K _ _ _ ?_))
    · obtain ⟨r, hr⟩ := (mem_piece_negOne K
        (symm_mem_piece _ (negWordEquiv K) (negWordEquiv_mem K) hy)).2 1 rfl
      exact ⟨r, by rw [← map_smul, ← hr, LinearEquiv.apply_symm_apply]⟩
    · exact Internal.single_mem_placedPiece (i := (1 : Fin (min 1 1 + 1))) (a := (0 : ℤ))
        (SetLike.GradedOne.one_mem (A := squarePiece K 1 1 1))
  rw [(LinearEquiv.ofEq _ _ hspan).finrank_eq, finrank_span_singleton]
  exact fun h0 => crossingUnit_one_ne_zero K ((LinearEquiv.map_eq_zero_iff _).1 h0)

end NegWord

end Soergel.Singular
