/-
Transfer between the quantum group over the field of fractions and the h-adic quantum group:
noncommutative polynomials in the generators, root vectors, braid operators.
-/
import Canon.Lemmas.QuantumGroup.UhBraid.Operator
import Canon.QuantumGroup.RootVector

/-!
# Transfer of identities from `U_q(𝔤)` to `U_h(𝔤)`

Let `k` be a field of characteristic zero, `L` the field of fractions of `k⟦X⟧`, `C` a Cartan
datum of finite type and `t` a power series with nonzero constant coefficient.  The comparison
map `UhB.ofUq : U_q(𝔤) → L ⊗ U_h(𝔤)` sends `E_j`, `F_j`, `K_j`, `K_j⁻¹` to the images of the
elements with the same names, and `U_h(𝔤)` embeds into `L ⊗ U_h(𝔤)`.  So a noncommutative
polynomial over `k⟦X⟧` in four families of symbols that vanishes at the generators of `U_q(𝔤)`
vanishes at the generators of `U_h(𝔤)` (`UhB.lift_eq_zero_of_uq`).

The braid operators are compatible with the comparison map
(`UhB.fracMap_braidHom_ofUq`), and the braid operator `T_i` of `U_h(𝔤)` is the substitution
`braidSubst` on noncommutative polynomials in the generators (`UhB.braidHom_lift`); hence the
root vectors of `U_h(𝔤)` are the iterated images of the generators under the braid operators
(`UhB.posRootVector_eq_foldr_braidHom`, `UhB.negRootVector_eq_foldr_braidHom`), and the
comparison map carries root vectors to root vectors (`UhB.ofUq_posRootVector`,
`UhB.ofUq_negRootVector`).
-/

open PowerSeries TensorProduct

namespace QuantumGroup

namespace UhB

universe u v

variable {I : Type u} [Fintype I] [DecidableEq I] {k : Type v} [Field k] [Algebra ℚ k]
  {C : CartanDatum I} {t : k⟦X⟧}

omit [Fintype I] [DecidableEq I] in
/-- The comparison map on a noncommutative polynomial over `k⟦X⟧` in the generators: its value
at the generators `E_j`, `F_j`, `K_j`, `K_j⁻¹` of `U_q(𝔤)` over the field of fractions goes to
the image of its value at the generators of `U_h(𝔤)`. -/
theorem ofUq_lift (ht : constantCoeff t ≠ 0) (x : FreeAlgebra k⟦X⟧ (I ⊕ I ⊕ I ⊕ I)) :
    ofUq k C t ht (FreeAlgebra.lift (FractionRing k⟦X⟧)
        (Sum.elim (Uq.E (FractionRing k⟦X⟧) (qFrac k t) (RootDatum.rootLattice C))
          (Sum.elim (Uq.F (FractionRing k⟦X⟧) (qFrac k t) (RootDatum.rootLattice C))
            (Sum.elim
              (fun i => Uq.K (FractionRing k⟦X⟧) (qFrac k t) (RootDatum.rootLattice C)
                (Finsupp.single i 1))
              (fun i => Uq.K (FractionRing k⟦X⟧) (qFrac k t) (RootDatum.rootLattice C)
                (Finsupp.single i (-1))))))
        (FreeAlgebra.lift k⟦X⟧ (FreeAlgebra.ι (FractionRing k⟦X⟧)) x)) =
      Hadic.fracMk k (UhB k C t) (FreeAlgebra.lift k⟦X⟧
        (Sum.elim (E k C t) (Sum.elim (F k C t)
          (Sum.elim (fun i => (K k C t i : UhB k C t))
            (fun i => (((K k C t i)⁻¹ : (UhB k C t)ˣ) : UhB k C t))))) x) := by
  rw [← AlgHom.comp_apply, comp_lift_sumElim, ← AlgHom.comp_apply (Hadic.fracMk k (UhB k C t)),
    comp_lift_sumElim, lift_lift_ι, funext (ofUq_E ht), funext (ofUq_F ht),
    funext (ofUq_K_single ht), funext (ofUq_K_single_neg ht)]

/-- **Transfer of polynomial identities.**  A noncommutative polynomial over `k⟦X⟧` in four
families of symbols that vanishes at the generators `E_j`, `F_j`, `K_j`, `K_j⁻¹` of the quantum
group `U_q(𝔤)` over the field of fractions of `k⟦X⟧` vanishes at the elements `E_j`, `F_j`,
`K_j`, `K_j⁻¹` of `U_h(𝔤)`, for a datum of finite type and a parameter with nonzero constant
coefficient. -/
theorem lift_eq_zero_of_uq (hC : C.IsFiniteType) (ht : constantCoeff t ≠ 0)
    (x : FreeAlgebra k⟦X⟧ (I ⊕ I ⊕ I ⊕ I))
    (h : FreeAlgebra.lift (FractionRing k⟦X⟧)
        (Sum.elim (Uq.E (FractionRing k⟦X⟧) (qFrac k t) (RootDatum.rootLattice C))
          (Sum.elim (Uq.F (FractionRing k⟦X⟧) (qFrac k t) (RootDatum.rootLattice C))
            (Sum.elim
              (fun i => Uq.K (FractionRing k⟦X⟧) (qFrac k t) (RootDatum.rootLattice C)
                (Finsupp.single i 1))
              (fun i => Uq.K (FractionRing k⟦X⟧) (qFrac k t) (RootDatum.rootLattice C)
                (Finsupp.single i (-1))))))
        (FreeAlgebra.lift k⟦X⟧ (FreeAlgebra.ι (FractionRing k⟦X⟧)) x) = 0) :
    FreeAlgebra.lift k⟦X⟧
        (Sum.elim (E k C t) (Sum.elim (F k C t)
          (Sum.elim (fun i => (K k C t i : UhB k C t))
            (fun i => (((K k C t i)⁻¹ : (UhB k C t)ˣ) : UhB k C t))))) x = 0 := by
  apply fracMk_injective hC ht
  rw [← ofUq_lift ht, h, map_zero, map_zero]

/-- The comparison map intertwines the braid operator `T_i` of `U_q(𝔤)` over the field of
fractions with the extension of scalars of the braid operator `T_i` of `U_h(𝔤)`. -/
theorem fracMap_braidHom_ofUq (hC : C.IsFiniteType) (ht : constantCoeff t ≠ 0) (i : I)
    (x : Uq (FractionRing k⟦X⟧) (qFrac k t) (RootDatum.rootLattice C)) :
    Hadic.fracMap k (braidHom k C t hC ht i) (ofUq k C t ht x) =
      ofUq k C t ht
        (Uq.braidHom (FractionRing k⟦X⟧) (qFrac k t) hC (qFrac_pow_ne_one k t ht) i x) := by
  have key : (Hadic.fracMap k (braidHom k C t hC ht i)).comp (ofUq k C t ht) =
      (ofUq k C t ht).comp
        (Uq.braidHom (FractionRing k⟦X⟧) (qFrac k t) hC (qFrac_pow_ne_one k t ht) i) := by
    refine Uq.hom_ext_rootLattice (fun j => ?_) (fun j => ?_) (fun j => ?_)
    · rw [AlgHom.comp_apply, AlgHom.comp_apply, ofUq_E, Hadic.fracMap_fracMk, braidHom_E,
        Uq.braidHom_E, ofUq_braidE]
    · rw [AlgHom.comp_apply, AlgHom.comp_apply, ofUq_F, Hadic.fracMap_fracMk, braidHom_F,
        Uq.braidHom_F, ofUq_braidF]
    · rw [AlgHom.comp_apply, AlgHom.comp_apply, ofUq_K_single, Hadic.fracMap_fracMk,
        Uq.braidHom_K, ofUq_K_reflection, ← map_braidHom_K hC ht i j]
      rfl
  exact DFunLike.congr_fun key x

/-- **The braid operator of `U_h(𝔤)` is the substitution.**  On the value at the elements
`E_j`, `F_j`, `K_j`, `K_j⁻¹` of `U_h(𝔤)` of a noncommutative polynomial in four families of
symbols, the braid operator `T_i` is the substitution `braidSubst` of Lusztig's values for the
symbols. -/
theorem braidHom_lift (hC : C.IsFiniteType) (ht : constantCoeff t ≠ 0) (i : I)
    (x : FreeAlgebra k⟦X⟧ (I ⊕ I ⊕ I ⊕ I)) :
    braidHom k C t hC ht i (FreeAlgebra.lift k⟦X⟧
        (Sum.elim (E k C t) (Sum.elim (F k C t)
          (Sum.elim (fun j => (K k C t j : UhB k C t))
            (fun j => (((K k C t j)⁻¹ : (UhB k C t)ˣ) : UhB k C t))))) x) =
      FreeAlgebra.lift k⟦X⟧
        (Sum.elim (E k C t) (Sum.elim (F k C t)
          (Sum.elim (fun j => (K k C t j : UhB k C t))
            (fun j => (((K k C t j)⁻¹ : (UhB k C t)ˣ) : UhB k C t)))))
        (braidSubst k⟦X⟧ (q k t) C i x) := by
  have key : (braidHom k C t hC ht i).comp (FreeAlgebra.lift k⟦X⟧
        (Sum.elim (E k C t) (Sum.elim (F k C t)
          (Sum.elim (fun j => (K k C t j : UhB k C t))
            (fun j => (((K k C t j)⁻¹ : (UhB k C t)ˣ) : UhB k C t)))))) =
      (FreeAlgebra.lift k⟦X⟧
        (Sum.elim (E k C t) (Sum.elim (F k C t)
          (Sum.elim (fun j => (K k C t j : UhB k C t))
            (fun j => (((K k C t j)⁻¹ : (UhB k C t)ˣ) : UhB k C t)))))).comp
        (braidSubst k⟦X⟧ (q k t) C i) := by
    refine FreeAlgebra.hom_ext (funext fun s => ?_)
    simp only [Function.comp_apply, AlgHom.comp_apply, FreeAlgebra.lift_ι_apply, braidSubst]
    rcases s with j | j | j | j
    · simp only [Sum.elim_inl]
      by_cases hji : j = i
      · subst hji
        simp [braidE]
      · rw [if_neg hji, braidHom_E_of_ne hC ht hji]
        simp [map_sum, map_dividedPower_of_commRing]
    · simp only [Sum.elim_inl, Sum.elim_inr]
      by_cases hji : j = i
      · subst hji
        simp [braidF]
      · rw [if_neg hji, braidHom_F_of_ne hC ht hji]
        simp [map_sum, map_dividedPower_of_commRing]
    · simp only [Sum.elim_inl, Sum.elim_inr, map_mul, map_pow, FreeAlgebra.lift_ι_apply]
      exact braidHom_K hC ht i j
    · simp only [Sum.elim_inl, Sum.elim_inr, map_mul, map_pow, FreeAlgebra.lift_ι_apply]
      exact braidHom_K_inv hC ht i j
  exact DFunLike.congr_fun key x

/-- Iterated braid operators of `U_h(𝔤)` are iterated substitutions on noncommutative
polynomials in the generators. -/
theorem foldr_braidHom_lift (hC : C.IsFiniteType) (ht : constantCoeff t ≠ 0) (l : List I)
    (x : FreeAlgebra k⟦X⟧ (I ⊕ I ⊕ I ⊕ I)) :
    l.foldr (fun i y => braidHom k C t hC ht i y) (FreeAlgebra.lift k⟦X⟧
        (Sum.elim (E k C t) (Sum.elim (F k C t)
          (Sum.elim (fun j => (K k C t j : UhB k C t))
            (fun j => (((K k C t j)⁻¹ : (UhB k C t)ˣ) : UhB k C t))))) x) =
      FreeAlgebra.lift k⟦X⟧
        (Sum.elim (E k C t) (Sum.elim (F k C t)
          (Sum.elim (fun j => (K k C t j : UhB k C t))
            (fun j => (((K k C t j)⁻¹ : (UhB k C t)ˣ) : UhB k C t)))))
        (l.foldr (fun i y => braidSubst k⟦X⟧ (q k t) C i y) x) := by
  induction l with
  | nil => rfl
  | cons i l ih => rw [List.foldr_cons, List.foldr_cons, ih, braidHom_lift]

/-- **The root vectors `E_γ` of `U_h(𝔤)` through the braid operators**: the root vector at
position `r` of a word `w` is `T_(w_0) (T_(w_1) (⋯ T_(w_(r-1)) (E_(w_r))))`. -/
theorem posRootVector_eq_foldr_braidHom (hC : C.IsFiniteType) (ht : constantCoeff t ≠ 0)
    (w : List I) (r : Fin w.length) :
    posRootVector k C t w r =
      (w.take r).foldr (fun i y => braidHom k C t hC ht i y) (E k C t (w.get r)) := by
  rw [posRootVector, rootVectorE, ← foldr_braidHom_lift hC ht, FreeAlgebra.lift_ι_apply,
    Sum.elim_inl]

/-- **The root vectors `F_γ` of `U_h(𝔤)` through the braid operators**: the root vector at
position `r` of a word `w` is `T_(w_0) (T_(w_1) (⋯ T_(w_(r-1)) (F_(w_r))))`. -/
theorem negRootVector_eq_foldr_braidHom (hC : C.IsFiniteType) (ht : constantCoeff t ≠ 0)
    (w : List I) (r : Fin w.length) :
    negRootVector k C t w r =
      (w.take r).foldr (fun i y => braidHom k C t hC ht i y) (F k C t (w.get r)) := by
  rw [negRootVector, rootVectorF, ← foldr_braidHom_lift hC ht, FreeAlgebra.lift_ι_apply,
    Sum.elim_inr, Sum.elim_inl]

omit [Fintype I] in
/-- The comparison map carries the root vectors `E_γ` of `U_q(𝔤)` over the field of fractions
to the images of the root vectors `E_γ` of `U_h(𝔤)`. -/
theorem ofUq_posRootVector (ht : constantCoeff t ≠ 0) (w : List I) (r : Fin w.length) :
    ofUq k C t ht (Uq.posRootVector (FractionRing k⟦X⟧) (qFrac k t) C w r) =
      Hadic.fracMk k (UhB k C t) (posRootVector k C t w r) :=
  map_rootVectorE_eq_fracMk k _ _ C (fun i n => isUnit_qFactorial_q_pow k t (C.d i) n)
    (ofUq_E ht) (ofUq_F ht) (ofUq_K_single ht) (ofUq_K_single_neg ht) w r

omit [Fintype I] in
/-- The comparison map carries the root vectors `F_γ` of `U_q(𝔤)` over the field of fractions
to the images of the root vectors `F_γ` of `U_h(𝔤)`. -/
theorem ofUq_negRootVector (ht : constantCoeff t ≠ 0) (w : List I) (r : Fin w.length) :
    ofUq k C t ht (Uq.negRootVector (FractionRing k⟦X⟧) (qFrac k t) C w r) =
      Hadic.fracMk k (UhB k C t) (negRootVector k C t w r) :=
  map_rootVectorF_eq_fracMk k _ _ C (fun i n => isUnit_qFactorial_q_pow k t (C.d i) n)
    (ofUq_E ht) (ofUq_F ht) (ofUq_K_single ht) (ofUq_K_single_neg ht) w r

end UhB

end QuantumGroup
