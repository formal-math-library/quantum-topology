import Canon.Lemmas.Links3.Proofs.QuantumGroup.IncreasingMonomial
import Canon.Lemmas.QuantumGroup.SmallFrobenius.PBWVector
import Canon.Published.QuantumGroup.PlusMinus

/-!
# Lusztig's monomials in the negative part

The monomials `Canon.LusztigSpecialisation.formMonomialF` of the R-matrix multiply the divided
powers of the root vectors `F_γ` of a word in the order of the word.  For a reduced word they are
Lusztig's PBW monomials of the algebra `f`, embedded in the quantum group by `θ_i ↦ F_i`.

## Main result

* `Published3.Links.LusztigMonomial.range_formMonomialF`
-/

namespace Published3.Links.LusztigMonomial

open QuantumGroup
open QuantumGroup.LusztigFree (vParameter)

section Symbols

variable {I : Type*} (k : Type*) [Field k] (v : kˣ) (C : CartanDatum I)

/-- The exchange of the symbols for `E_i` and `F_i`. -/
noncomputable def swapSymbols : FreeAlgebra k (I ⊕ I ⊕ I ⊕ I) →ₐ[k] FreeAlgebra k (I ⊕ I ⊕ I ⊕ I) :=
  FreeAlgebra.lift k (Sum.elim (fun i => FreeAlgebra.ι k (.inr (.inl i)))
    (Sum.elim (fun i => FreeAlgebra.ι k (.inl i)) fun x => FreeAlgebra.ι k (.inr (.inr x))))

variable [DecidableEq I]

/-- The exchange carries the operator `T'_{i,-1}` at `v⁻¹` to the operator `T_i` at `v`. -/
theorem swapSymbols_braidSubstInv (hv : ∀ n : ℕ, n ≠ 0 → v⁻¹ ^ n ≠ 1) (i : I)
    (x : FreeAlgebra k (I ⊕ I ⊕ I ⊕ I)) :
    swapSymbols k (braidSubstInv k v⁻¹ hv C i x) = braidSubst k v C i (swapSymbols k x) := by
  refine DFunLike.congr_fun (f := (swapSymbols k).comp (braidSubstInv k v⁻¹ hv C i))
    (g := (braidSubst k v C i).comp (swapSymbols k)) ?_ x
  refine FreeAlgebra.hom_ext (funext fun y => ?_)
  rcases y with j | j | j | j
  · by_cases hj : j = i
    · simp [swapSymbols, braidSubstInv, braidSubst, hj]
    · simp [swapSymbols, braidSubstInv, braidSubst, hj, map_dividedPower, dividedPower_inv]
  · by_cases hj : j = i
    · simp [swapSymbols, braidSubstInv, braidSubst, hj]
    · simp [swapSymbols, braidSubstInv, braidSubst, hj, map_dividedPower, dividedPower_inv]
  · simp [swapSymbols, braidSubstInv, braidSubst]
  · simp [swapSymbols, braidSubstInv, braidSubst]

omit [DecidableEq I] in
/-- Algebra maps carry root vectors to root vectors. -/
theorem map_rootVectorInv (hv : ∀ n : ℕ, n ≠ 0 → v ^ n ≠ 1) {A B : Type*} [Ring A] [Algebra k A]
    [Ring B] [Algebra k B] (φ : A →ₐ[k] B) (e f g ginv : I → A) (w : List I) (r : Fin w.length) :
    φ (rootVectorInv v hv C e f g ginv w r) =
      rootVectorInv v hv C (φ ∘ e) (φ ∘ f) (φ ∘ g) (φ ∘ ginv) w r := by
  refine DFunLike.congr_fun (f := φ.comp (FreeAlgebra.lift k (Sum.elim e (Sum.elim f
    (Sum.elim g ginv))))) (FreeAlgebra.hom_ext (funext fun y => ?_)) _
  rcases y with j | j | j | j <;> simp

/-- The root vectors of the operators `T'_{i,-1}` at `v⁻¹` are the root vectors `F_γ` at `v`, with
the exchanged families of elements. -/
theorem rootVectorInv_eq_rootVectorF (hv : ∀ n : ℕ, n ≠ 0 → v⁻¹ ^ n ≠ 1) {B : Type*} [Ring B]
    [Algebra k B] (e f g ginv : I → B) (w : List I) (r : Fin w.length) :
    rootVectorInv v⁻¹ hv C f e g ginv w r = rootVectorF v C e f g ginv w r := by
  have h1 (x : FreeAlgebra k (I ⊕ I ⊕ I ⊕ I)) :
      FreeAlgebra.lift k (Sum.elim f (Sum.elim e (Sum.elim g ginv))) x =
        FreeAlgebra.lift k (Sum.elim e (Sum.elim f (Sum.elim g ginv))) (swapSymbols k x) := by
    refine DFunLike.congr_fun (f := FreeAlgebra.lift k (Sum.elim f (Sum.elim e (Sum.elim g ginv))))
      (g := (FreeAlgebra.lift k (Sum.elim e (Sum.elim f (Sum.elim g ginv)))).comp (swapSymbols k))
      (FreeAlgebra.hom_ext (funext fun y => ?_)) x
    rcases y with j | j | j | j <;> simp [swapSymbols]
  have h2 (u : List I) (i : I) :
      swapSymbols k (u.foldr (fun i x => braidSubstInv k v⁻¹ hv C i x) (FreeAlgebra.ι k (.inl i))) =
        u.foldr (fun i x => braidSubst k v C i x) (FreeAlgebra.ι k (.inr (.inl i))) := by
    induction u with
    | nil => simp [swapSymbols]
    | cons j u ih => rw [List.foldr_cons, List.foldr_cons, swapSymbols_braidSubstInv, ih]
  rw [rootVectorInv, rootVectorF, h1, h2]

end Symbols

variable {I : Type*} (C : CartanDatum I)

/-- The images of an element of `f` under `θ_i ↦ E_i` at `q⁻¹` and under `θ_i ↦ F_i` at `q`. -/
theorem swap_toUqPos (x : LusztigAlgebraB C) :
    Uq.invParameterSwap (RatFunc ℚ) (genericParameter ℚ) (RootDatum.rootLattice C)
      (LusztigAlgebraB.toUqPos C x) = Published.QuantumGroup.minusHom (Or.inl rfl) _ x := by
  obtain ⟨a, rfl⟩ := LusztigAlgebraB.mk_surjective C x
  refine DFunLike.congr_fun
    (f := ((Uq.invParameterSwap (RatFunc ℚ) (genericParameter ℚ) (RootDatum.rootLattice C)).comp
      (LusztigAlgebraB.toUqPos C)).comp (LusztigAlgebraB.mk C))
    (g := (Published.QuantumGroup.minusHom (Or.inl rfl) _).comp (LusztigAlgebraB.mk C))
    (FreeAlgebra.hom_ext (funext fun i => ?_)) a
  refine (congrArg _ (FreeAlgebra.lift_ι_apply _ i)).trans ((Uq.invParameterSwap_E ..).trans ?_)
  exact (FreeAlgebra.lift_ι_apply _ i).symm

variable [DecidableEq I]

/-- The exchange of the generators carries Lusztig's ordered product at `q⁻¹` to the monomial of the
proofs. -/
theorem genericEquiv_swap_rootVectorProd (w : List I) (m : Fin w.length → ℕ) :
    Uq.genericEquiv C (Uq.invParameterSwap (RatFunc ℚ) (genericParameter ℚ)
      (RootDatum.rootLattice C) (LusztigAlgebraB.rootVectorProd C w m)) =
      Canon.LusztigSpecialisation.formMonomialF C.toOther w m := by
  rw [IncreasingMonomial.formMonomialF_eq_prod, LusztigAlgebraB.rootVectorProd, map_list_prod,
    List.map_ofFn]
  congr 3
  funext r
  have h (e f g ginv : I → Uq (RatFunc ℚ) (genericParameter ℚ) (RootDatum.rootLattice C)) :
      dividedPowerB (vParameter ^ C.d (w.get r))
          (rootVectorInv vParameter LusztigAlgebraB.inv_mk0_X_pow_ne_one C f e g ginv w r) (m r) =
        dividedPowerB (genericParameter ℚ ^ C.d (w.get r))
          (rootVectorF (genericParameter ℚ) C e f g ginv w r) (m r) := by
    rw [← dividedPower_inv, ← inv_pow]
    exact congrArg (dividedPowerB _ · _) (rootVectorInv_eq_rootVectorF _ _ _ _ _ _ _ _ w r)
  rw [Function.comp_apply, map_dividedPower, map_rootVectorInv, Uq.negRootVector, ← h]
  congr 2
  · exact funext fun _ => Uq.invParameterSwap_E ..
  · exact funext fun _ => Uq.invParameterSwap_F ..
  · exact funext fun _ => Uq.invParameterSwap_K ..
  · exact funext fun _ => Uq.invParameterSwap_K ..

variable {C}

/-- The monomials of the proofs in divided powers of the root vectors of a reduced word are the
images of Lusztig's monomials in `f` under the embedding `θ_i ↦ F_i`. -/
theorem range_formMonomialF [Fintype I] (hC : C.IsFiniteType) {w : List I}
    (hw : C.IsReducedWord w) :
    Set.range (fun m => (Canon.LusztigSpecialisation.formMonomialF C.toOther w m :
        Canon.GenericQuantumGroup C.toOther)) =
      (fun x => Uq.genericEquiv C
        (Published.QuantumGroup.minusHom (Or.inl rfl) (RootDatum.rootLattice C) x)) ''
        LusztigAlgebraB.pbwMonomials C w := by
  ext y
  constructor
  · rintro ⟨m, rfl⟩
    obtain ⟨p, hp, h⟩ := LusztigAlgebraB.exists_mem_pbwMonomials_toUq_eq hC hw m
    refine ⟨p, hp, ?_⟩
    simp only
    rw [← genericEquiv_swap_rootVectorProd, ← h, ← swap_toUqPos]
    rfl
  · rintro ⟨x, ⟨m, hm⟩, rfl⟩
    refine ⟨m, ?_⟩
    simp only
    rw [← genericEquiv_swap_rootVectorProd, ← swap_toUqPos, hm]
    simp [LusztigAlgebraB.rootVectorProd]

end Published3.Links.LusztigMonomial
