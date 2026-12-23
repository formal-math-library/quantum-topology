/-
Root vectors and ordered monomials under algebra maps and under a change of the base ring.
-/
import Canon.QuantumGroup.PBW
import Canon.Lemmas.QuantumGroup.DividedPower
import Canon.Lemmas.QuantumGroup.QNumber

/-!
# Naturality of root vectors

The root vectors of a word and the ordered monomials in their divided powers are built from
four families of elements of an algebra by fixed formulas.  They are therefore carried to
each other by algebra homomorphisms, and they do not change when the base ring is enlarged,
as long as the quantum factorials are units of the smaller ring.
-/

namespace QuantumGroup

variable {I : Type*} [DecidableEq I]

section Map

variable {k : Type*} [CommRing k] {B B' : Type*} [Ring B] [Algebra k B] [Ring B'] [Algebra k B']

omit [DecidableEq I] in
/-- An algebra homomorphism after the evaluation of the free algebra at four families is the
evaluation at the images of the four families. -/
theorem comp_lift_sumElim (φ : B →ₐ[k] B') (e f g ginv : I → B) :
    φ.comp (FreeAlgebra.lift k (Sum.elim e (Sum.elim f (Sum.elim g ginv)))) =
      FreeAlgebra.lift k (Sum.elim (fun i => φ (e i))
        (Sum.elim (fun i => φ (f i)) (Sum.elim (fun i => φ (g i)) (fun i => φ (ginv i))))) := by
  refine FreeAlgebra.hom_ext (funext fun x => ?_)
  rcases x with i | i | i | i <;> simp

/-- An algebra homomorphism over a commutative ring commutes with divided powers. -/
theorem map_dividedPower_of_commRing (φ : B →ₐ[k] B') (v : kˣ) (x : B) (n : ℕ) :
    φ (dividedPowerB v x n) = dividedPowerB v (φ x) n := by
  rw [dividedPowerB, dividedPowerB, map_smul, map_pow]

/-- An algebra homomorphism carries the root vectors `E_γ` of four families to those of their
images. -/
theorem map_rootVectorE (φ : B →ₐ[k] B') (v : kˣ) (C : CartanDatum I) (e f g ginv : I → B)
    (w : List I) (r : Fin w.length) :
    φ (rootVectorE v C e f g ginv w r) =
      rootVectorE v C (fun i => φ (e i)) (fun i => φ (f i)) (fun i => φ (g i))
        (fun i => φ (ginv i)) w r := by
  rw [rootVectorE, rootVectorE, ← comp_lift_sumElim, AlgHom.comp_apply]

/-- An algebra homomorphism carries the root vectors `F_γ` of four families to those of their
images. -/
theorem map_rootVectorF (φ : B →ₐ[k] B') (v : kˣ) (C : CartanDatum I) (e f g ginv : I → B)
    (w : List I) (r : Fin w.length) :
    φ (rootVectorF v C e f g ginv w r) =
      rootVectorF v C (fun i => φ (e i)) (fun i => φ (f i)) (fun i => φ (g i))
        (fun i => φ (ginv i)) w r := by
  rw [rootVectorF, rootVectorF, ← comp_lift_sumElim, AlgHom.comp_apply]

/-- An algebra homomorphism carries the ordered monomials in the divided powers of the root
vectors `E_γ` to those of the images of the four families. -/
theorem map_pbwDividedE (φ : B →ₐ[k] B') (v : kˣ) (C : CartanDatum I) (e f g ginv : I → B)
    (w : List I) (n : Fin w.length → ℕ) :
    φ (pbwDividedE v C e f g ginv w n) =
      pbwDividedE v C (fun i => φ (e i)) (fun i => φ (f i)) (fun i => φ (g i))
        (fun i => φ (ginv i)) w n := by
  rw [pbwDividedE, pbwDividedE, map_list_prod, List.map_reverse, List.map_ofFn]
  congr 3
  funext r
  rw [Function.comp_apply, map_dividedPower_of_commRing, map_rootVectorE]

/-- An algebra homomorphism carries the ordered monomials in the divided powers of the root
vectors `F_γ` to those of the images of the four families. -/
theorem map_pbwDividedF (φ : B →ₐ[k] B') (v : kˣ) (C : CartanDatum I) (e f g ginv : I → B)
    (w : List I) (n : Fin w.length → ℕ) :
    φ (pbwDividedF v C e f g ginv w n) =
      pbwDividedF v C (fun i => φ (e i)) (fun i => φ (f i)) (fun i => φ (g i))
        (fun i => φ (ginv i)) w n := by
  rw [pbwDividedF, pbwDividedF, map_list_prod, List.map_reverse, List.map_ofFn]
  congr 3
  funext r
  rw [Function.comp_apply, map_dividedPower_of_commRing, map_rootVectorF]

end Map

section BaseChange

variable {k k' : Type*} [CommRing k] [CommRing k'] [Algebra k k'] {B : Type*} [Ring B]
  [Algebra k B] [Algebra k' B] [IsScalarTower k k' B]

/-- A ring homomorphism carries the inverse of a unit to the inverse of its image. -/
theorem ringInverse_map_of_isUnit {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) {a : R}
    (ha : IsUnit a) : Ring.inverse (φ a) = φ (Ring.inverse a) := by
  obtain ⟨u, rfl⟩ := ha
  have h : φ (u : R) = ((Units.map (φ : R →* S) u : Sˣ) : S) := rfl
  rw [h, Ring.inverse_unit, Ring.inverse_unit, ← map_inv]
  rfl

/-- The divided powers of an element of an algebra over `k'` computed over a smaller ring `k`
and over `k'` agree, when the quantum factorials are units of `k`. -/
theorem dividedPower_baseChange (u : kˣ) (hu : ∀ n : ℕ, IsUnit (qFactorial u n)) (x : B)
    (n : ℕ) :
    dividedPowerB (k := k') (Units.map (algebraMap k k').toMonoidHom u) x n =
      dividedPowerB (k := k) u x n := by
  have h1 : qFactorial (Units.map (algebraMap k k').toMonoidHom u) n =
      algebraMap k k' (qFactorial u n) := (map_qFactorial u (algebraMap k k') n).symm
  rw [dividedPowerB, dividedPowerB, h1, ringInverse_map_of_isUnit _ (hu n), algebraMap_smul]

variable (k') in
/-- The map of free algebras that enlarges the ring of scalars commutes with the substitutions
of the braid operators, when the quantum factorials at the `v ^ d i` are units of `k`. -/
theorem lift_ι_braidSubst (v : kˣ) (C : CartanDatum I)
    (hv : ∀ (i : I) (n : ℕ), IsUnit (qFactorial (v ^ C.d i) n)) (i : I)
    (x : FreeAlgebra k (I ⊕ I ⊕ I ⊕ I)) :
    FreeAlgebra.lift k (FreeAlgebra.ι k' : I ⊕ I ⊕ I ⊕ I → FreeAlgebra k' (I ⊕ I ⊕ I ⊕ I))
        (braidSubst k v C i x) =
      braidSubst k' (Units.map (algebraMap k k').toMonoidHom v) C i
        (FreeAlgebra.lift k (FreeAlgebra.ι k') x) := by
  have hdp : ∀ (y : FreeAlgebra k (I ⊕ I ⊕ I ⊕ I)) (n : ℕ),
      FreeAlgebra.lift k (FreeAlgebra.ι k' : I ⊕ I ⊕ I ⊕ I → FreeAlgebra k' (I ⊕ I ⊕ I ⊕ I))
          (dividedPowerB (v ^ C.d i) y n) =
        dividedPowerB (Units.map (algebraMap k k').toMonoidHom v ^ C.d i)
          (FreeAlgebra.lift k (FreeAlgebra.ι k') y) n := by
    intro y n
    rw [map_dividedPower_of_commRing, ← dividedPower_baseChange (k' := k') _ (hv i), map_pow]
  have hsc : ∀ (s : ℕ) (z : ℤ) (y : FreeAlgebra k' (I ⊕ I ⊕ I ⊕ I)),
      ((-1 : k) ^ s * (((v ^ C.d i) ^ z : kˣ) : k)) • y =
        ((-1 : k') ^ s * (((Units.map (algebraMap k k').toMonoidHom v ^ C.d i) ^ z : k'ˣ) : k')) •
          y := by
    intro s z y
    rw [← algebraMap_smul k' ((-1 : k) ^ s * (((v ^ C.d i) ^ z : kˣ) : k)) y, map_mul, map_pow,
      map_neg, map_one, ← map_pow, ← map_zpow]
    rfl
  have key : (FreeAlgebra.lift k
      (FreeAlgebra.ι k' : I ⊕ I ⊕ I ⊕ I → FreeAlgebra k' (I ⊕ I ⊕ I ⊕ I))).comp
        (braidSubst k v C i) =
      ((braidSubst k' (Units.map (algebraMap k k').toMonoidHom v) C i).restrictScalars k).comp
        (FreeAlgebra.lift k (FreeAlgebra.ι k')) := by
    refine FreeAlgebra.hom_ext (funext fun x => ?_)
    rcases x with j | j | j | j
    · by_cases hj : j = i
      · simp [braidSubst, hj]
      · simp only [braidSubst, Function.comp_apply, AlgHom.comp_apply, FreeAlgebra.lift_ι_apply,
          Sum.elim_inl, if_neg hj, map_sum, map_smul, map_mul, hdp, AlgHom.restrictScalars_apply,
          hsc]
    · by_cases hj : j = i
      · simp [braidSubst, hj]
      · simp only [braidSubst, Function.comp_apply, AlgHom.comp_apply, FreeAlgebra.lift_ι_apply,
          Sum.elim_inl, Sum.elim_inr, if_neg hj, map_sum, map_smul, map_mul, hdp,
          AlgHom.restrictScalars_apply, hsc]
    · simp [braidSubst]
    · simp [braidSubst]
  exact DFunLike.congr_fun key x

variable (k') in
/-- The map of free algebras that enlarges the ring of scalars commutes with iterated
substitutions of the braid operators, when the quantum factorials at the `v ^ d i` are units
of `k`. -/
theorem lift_ι_foldr_braidSubst (v : kˣ) (C : CartanDatum I)
    (hv : ∀ (i : I) (n : ℕ), IsUnit (qFactorial (v ^ C.d i) n)) (l : List I)
    (x : FreeAlgebra k (I ⊕ I ⊕ I ⊕ I)) :
    FreeAlgebra.lift k (FreeAlgebra.ι k' : I ⊕ I ⊕ I ⊕ I → FreeAlgebra k' (I ⊕ I ⊕ I ⊕ I))
        (l.foldr (fun i x => braidSubst k v C i x) x) =
      l.foldr (fun i x => braidSubst k' (Units.map (algebraMap k k').toMonoidHom v) C i x)
        (FreeAlgebra.lift k (FreeAlgebra.ι k') x) := by
  induction l with
  | nil => rfl
  | cons i l ih => rw [List.foldr_cons, List.foldr_cons, lift_ι_braidSubst k' v C hv, ih]

variable (k') in
/-- Evaluating the free algebra over `k'` after enlarging the ring of scalars is evaluating the
free algebra over `k`. -/
theorem lift_lift_ι {X : Type*} (G : X → B) (x : FreeAlgebra k X) :
    FreeAlgebra.lift k' G (FreeAlgebra.lift k (FreeAlgebra.ι k' : X → FreeAlgebra k' X) x) =
      FreeAlgebra.lift k G x := by
  have key : ((FreeAlgebra.lift k' G).restrictScalars k).comp
      (FreeAlgebra.lift k (FreeAlgebra.ι k' : X → FreeAlgebra k' X)) = FreeAlgebra.lift k G := by
    refine FreeAlgebra.hom_ext (funext fun y => ?_)
    simp
  exact DFunLike.congr_fun key x

/-- The root vectors `E_γ` in an algebra over `k'` computed over a smaller ring `k` and over
`k'` agree, when the quantum factorials at the `v ^ d i` are units of `k`. -/
theorem rootVectorE_baseChange (v : kˣ) (C : CartanDatum I)
    (hv : ∀ (i : I) (n : ℕ), IsUnit (qFactorial (v ^ C.d i) n)) (e f g ginv : I → B)
    (w : List I) (r : Fin w.length) :
    rootVectorE (k := k') (Units.map (algebraMap k k').toMonoidHom v) C e f g ginv w r =
      rootVectorE (k := k) v C e f g ginv w r := by
  rw [rootVectorE, rootVectorE, ← lift_lift_ι (k := k) k', lift_ι_foldr_braidSubst k' v C hv,
    FreeAlgebra.lift_ι_apply]

/-- The root vectors `F_γ` in an algebra over `k'` computed over a smaller ring `k` and over
`k'` agree, when the quantum factorials at the `v ^ d i` are units of `k`. -/
theorem rootVectorF_baseChange (v : kˣ) (C : CartanDatum I)
    (hv : ∀ (i : I) (n : ℕ), IsUnit (qFactorial (v ^ C.d i) n)) (e f g ginv : I → B)
    (w : List I) (r : Fin w.length) :
    rootVectorF (k := k') (Units.map (algebraMap k k').toMonoidHom v) C e f g ginv w r =
      rootVectorF (k := k) v C e f g ginv w r := by
  rw [rootVectorF, rootVectorF, ← lift_lift_ι (k := k) k', lift_ι_foldr_braidSubst k' v C hv,
    FreeAlgebra.lift_ι_apply]

/-- The ordered monomials in the divided powers of the root vectors `E_γ` computed over a
smaller ring `k` and over `k'` agree, when the quantum factorials at the `v ^ d i` are units
of `k`. -/
theorem pbwDividedE_baseChange (v : kˣ) (C : CartanDatum I)
    (hv : ∀ (i : I) (n : ℕ), IsUnit (qFactorial (v ^ C.d i) n)) (e f g ginv : I → B)
    (w : List I) (n : Fin w.length → ℕ) :
    pbwDividedE (k := k') (Units.map (algebraMap k k').toMonoidHom v) C e f g ginv w n =
      pbwDividedE (k := k) v C e f g ginv w n := by
  rw [pbwDividedE, pbwDividedE]
  congr 3
  funext r
  rw [rootVectorE_baseChange v C hv, ← map_pow, dividedPower_baseChange _ (hv _)]

/-- The ordered monomials in the divided powers of the root vectors `F_γ` computed over a
smaller ring `k` and over `k'` agree, when the quantum factorials at the `v ^ d i` are units
of `k`. -/
theorem pbwDividedF_baseChange (v : kˣ) (C : CartanDatum I)
    (hv : ∀ (i : I) (n : ℕ), IsUnit (qFactorial (v ^ C.d i) n)) (e f g ginv : I → B)
    (w : List I) (n : Fin w.length → ℕ) :
    pbwDividedF (k := k') (Units.map (algebraMap k k').toMonoidHom v) C e f g ginv w n =
      pbwDividedF (k := k) v C e f g ginv w n := by
  rw [pbwDividedF, pbwDividedF]
  congr 3
  funext r
  rw [rootVectorF_baseChange v C hv, ← map_pow, dividedPower_baseChange _ (hv _)]

end BaseChange

end QuantumGroup
