/-
The conjugates of a Borel subgroup of a split reductive group are dense.
-/
import Canon.Lemmas.StatementNotions.GenusOne.FlagField
import Canon.Lemmas.StatementNotions.GenusOne.TorusReflections

/-!
# The conjugates of a Borel subgroup are dense

Lemmas only.  The coordinates of the general point with a flag are algebraic over the field that the
point generates.  So this field has as many parameters as the group, and no function on the group
vanishes at the point.

## Main result

* `StatementNotions.GenusOne.flagPt_injective`
-/

noncomputable section

open HopfAlgebra Matrix

universe u

/-- A map from an affine domain to a field is injective if the field is algebraic over the image and
contains the domain in some way. -/
theorem AlgHom.injective_of_isAlgebraic_range {k A E : Type u} [Field k] [CommRing A] [IsDomain A]
    [Algebra k A] [Algebra.FiniteType k A] [Field E] [Algebra k E] (φ ψ : A →ₐ[k] E)
    (hψ : Function.Injective ψ) [Algebra.IsAlgebraic φ.range E] : Function.Injective φ := by
  have : (RingHom.ker φ).IsPrime := RingHom.ker_isPrime φ
  have : Algebra.FiniteType k (A ⧸ RingHom.ker φ) := .of_surjective (Ideal.Quotient.mkₐ k _)
    (Ideal.Quotient.mkₐ_surjective k _)
  obtain ⟨m, hm, hm'⟩ := Algebra.FiniteType.exists_natCast_eq_trdeg_and_ringKrullDim k (A := A)
  obtain ⟨n, hn, hn'⟩ := Algebra.FiniteType.exists_natCast_eq_trdeg_and_ringKrullDim k
    (A := A ⧸ RingHom.ker φ)
  have h1 := trdeg_add_eq k φ.range (A := E)
  rw [trdeg_eq_zero (R := φ.range) (A := E), add_zero,
    ← (Ideal.quotientKerEquivRange φ).trdeg_eq, hn] at h1
  have h2 : (m : ℕ∞) ≤ n := by exact_mod_cast hm ▸ h1 ▸ trdeg_le_of_injective ψ hψ
  have h3 := Algebra.FiniteType.height_add_ringKrullDim_quotient k (RingHom.ker φ)
  rw [hm', hn'] at h3
  have h4 : (RingHom.ker φ).height + n = m := by exact_mod_cast h3
  have h5 := (ENat.add_le_add_iff_right (ENat.natCast_ne_top n)).1
    ((h4.trans_le h2).trans_eq (zero_add _).symm)
  exact (RingHom.injective_iff_ker_eq_bot φ).2
    (Ideal.height_eq_zero_iff_eq_bot.1 (nonpos_iff_eq_zero.1 h5))

namespace StatementNotions.GenusOne

/-- The diagonal of a matrix that keeps a flag consists of roots of the characteristic
polynomial. -/
theorem eval_charpoly_apply_self {R : Type*} [CommRing R] {N : ℕ} {ρ : Fin N → ℤ}
    {U : Matrix (Fin N) (Fin N) R} (hU : U ∈ flagAlgebra R ρ) (i : Fin N) :
    U.charpoly.eval (U i i) = 0 := by
  suffices ∀ p : Polynomial R, Polynomial.aeval U p i i = p.eval (U i i) by
    rw [← this, aeval_self_charpoly, Matrix.zero_apply]
  intro p
  induction p using Polynomial.induction_on with
  | C a => simp [algebraMap_matrix_apply]
  | add p q hp hq => rw [map_add, Matrix.add_apply, hp, hq, Polynomial.eval_add]
  | monomial n a h =>
    rw [pow_succ, ← mul_assoc, map_mul, Polynomial.aeval_X, mul_apply_self_of_mem _ hU, h,
      Polynomial.eval_mul_X]
    exact Algebra.adjoin_le (Set.singleton_subset_iff.2 hU)
      (Polynomial.aeval_mem_adjoin_singleton R U)

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H] {ι Λ Y : Type u}
  [AddCommGroup Λ] [AddCommGroup Y] (D : CellDatum k H ι Λ Y)

/-- The coordinates of a point of the torus over a field are in each subfield over which the point
is defined. -/
theorem apply_mem_of_tor {E : Type u} [Field E] [Algebra k E] {F : IntermediateField k E}
    {t : Multiplicative Λ →* E} (h : ∀ f, (D.tor t).toAlgHom f ∈ F) (x : Multiplicative Λ) :
    t x ∈ F := by
  obtain ⟨-, f, hf, hs⟩ := D.cell
  have h0 (g) : cellEval t 0 (bigCellMap (D.torus : H →ₐ[k] AddMonoidAlgebra k Λ) D.root D.lneg
      D.lpos g) ∈ F := by
    rw [← AlgHom.comp_apply, ← toAlgHom_cellPoint, cellPoint_zero D.isRootHom]
    exact h g
  obtain ⟨q, n, hq⟩ := hs (MvPolynomial.C (AddMonoidAlgebra.single x.toAdd 1))
  have h1 := congrArg (cellEval t 0) hq
  rw [map_mul, map_pow, cellEval_C, AddMonoidAlgebra.lift_single, one_smul] at h1
  rw [← ofAdd_toAdd x, eq_div_of_mul_eq ((hf.map (cellEval (k := k) t 0)).pow n).ne_zero h1]
  exact div_mem (h0 q) (pow_mem (h0 f) n)

/-- The coordinates of the general point of the torus. -/
theorem torusGerm.point_apply (t : Multiplicative Λ →* kˣ) (l : ℕ) (x : Multiplicative Λ) :
    point t l x = algebraMap (AddMonoidAlgebra k Λ) _ (.single (l • x.toAdd) (t x : k)) := by
  refine (expand_single t l x.toAdd 1).trans ?_
  rw [one_mul, ← map_pow, ← ofAdd_nsmul, char_apply,
    IsScalarTower.algebraMap_apply k (AddMonoidAlgebra k Λ) (torusGerm k Λ), ← map_mul]
  congr 1
  simp

variable [CharZero k] [Algebra.FiniteType k H] {b : D.P.Base}
  (hb : ∀ i, i ∈ D.lpos ↔ b.IsPos i) {r : Y} (hr : ∀ i, b.IsPos i → 0 < D.P.root' i r)

include hb hr

/-- The eigenvalues of a point with a flag are algebraic over its coordinates. -/
theorem apply_mem_of_flagPt {E : Type u} [Field E] [Algebra k E] {t : Multiplicative Λ →* E}
    {a : ι → E} {F : IntermediateField k E}
    (hF : ∀ x, IsAlgebraic (D.flagPt t a).toAlgHom.range x → x ∈ F) (x : Multiplicative Λ) :
    t x ∈ F := by
  obtain ⟨n, -, V, hV⟩ := exists_weightRep D.torus
  have hU : V.IsFlagged r (D.borelPt t a) t := by
    have h {l : List ι} (hl : ∀ i ∈ l, b.IsPos i) :
        V.IsFlagged r (l.map fun i => D.x i (a i)).prod 1 := by
      induction l with
      | nil =>
        rw [List.map_nil, List.prod_nil, ← torusPoint_one D.torus]
        exact WeightRep.isFlagged_tor 1
      | cons i l ih =>
        simp only [List.forall_mem_cons] at hl
        simpa using (WeightRep.isFlagged_x hr hl.1 (a i)).mul (ih hl.2)
    simpa [CellDatum.borelPt] using (WeightRep.isFlagged_tor t).mul (h fun i => (hb i).1)
  let M := (of V.c).map (D.flagPt t a).toAlgHom.rangeRestrict
  have hM : (V.mat (D.borelPt t a)).charpoly = M.charpoly.map (algebraMap _ E) := by
    rw [← charpoly_map, show M.map (algebraMap _ E) = V.mat (D.flagPt t a) from rfl,
      CellDatum.flagPt, V.mat_mul, charpoly_mul_comm, V.mat_mul, ← mul_assoc, V.mat_inv_mul,
      one_mul]
  refine apply_mem_of_tor D (fun f => ?_) x
  refine Algebra.adjoin_le (S := F.toSubalgebra.comap (D.tor t).toAlgHom) ?_ (hV ▸ Algebra.mem_top)
  rintro _ ⟨⟨i, j⟩, rfl⟩
  change V.mat (D.tor t) i j ∈ F
  rw [V.mat_tor, diagonal_apply]
  split_ifs
  · refine hF _ ⟨M.charpoly, M.charpoly_monic.ne_zero, ?_⟩
    rw [Polynomial.aeval_def, ← Polynomial.eval_map, ← hM, ← hU.2 i, eval_charpoly_apply_self hU.1]
  · exact zero_mem F

/-- **The conjugates of the Borel subgroup are dense**: no function vanishes at the general point
with a flag. -/
theorem flagPt_injective [Finite ι] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
    (t : Multiplicative Λ →* kˣ) {l : ℕ} (hl : l ≠ 0) :
    Function.Injective (D.flagPt (R := MvPolynomial ι (torusGerm k Λ))
      ((algebraMap (torusGerm k Λ) (MvPolynomial ι (torusGerm k Λ)) : _ →* _).comp
        (torusGerm.point t l)) MvPolynomial.X).toAlgHom := by
  have := torusGerm.isDomain_addMonoidAlgebra (k := k) (Λ := Λ)
  have : IsAddTorsionFree Λ := .of_isTorsionFree ℤ Λ
  have : IsDomain H := D.cell.1.isDomain _
  let A := AddMonoidAlgebra k Λ
  let K := torusGerm k Λ
  let C := MvPolynomial ι K
  let E := FractionRing C
  let j : C →ₐ[k] E := IsScalarTower.toAlgHom k C E
  have hj : Function.Injective j := IsFractionRing.injective C E
  have hA : Function.Injective (algebraMap A K) :=
    IsLocalization.injective K (unitIdeal k Λ).primeCompl_le_nonZeroDivisors
  let T : Multiplicative Λ →* E := (algebraMap K E : _ →* _).comp (torusGerm.point t l)
  have hT : Function.Injective T := by
    refine (FaithfulSMul.algebraMap_injective K E).comp fun x y hxy => ?_
    rw [torusGerm.point_apply, torusGerm.point_apply] at hxy
    obtain ⟨h, -⟩ | ⟨h, -⟩ := (Finsupp.single_eq_single_iff _ _ _ _).1
      (congrArg AddMonoidAlgebra.coeff (hA hxy))
    · exact Multiplicative.toAdd.injective (smul_right_injective _ hl h)
    · exact ((t x).ne_zero h).elim
  let x := D.flagPt T fun i => j (MvPolynomial.X i)
  suffices Function.Injective x.toAlgHom by
    refine .of_comp (f := j) ?_
    convert this
    exact congrArg (fun g : Points k H E => ⇑g.toAlgHom) (D.map_flagPt j _ _)
  let F : IntermediateField k E :=
    { (Subalgebra.algebraicClosure x.toAlgHom.range E).restrictScalars k with
      inv_mem' := fun x hx => IsAlgebraic.inv hx }
  have h1 : ∀ x, T x ∈ F := apply_mem_of_flagPt D hb hr fun _ h => h
  have h2 := coord_mem_of_flagPt D hb hr hT h1 fun f =>
    isAlgebraic_algebraMap (⟨_, f, rfl⟩ : x.toAlgHom.range)
  have h3 (f : A) : algebraMap A E f ∈ F := by
    induction f using AddMonoidAlgebra.induction_linear with
    | zero => exact (map_zero (algebraMap A E)).symm ▸ zero_mem F
    | add f g hf hg => exact (map_add (algebraMap A E) f g).symm ▸ add_mem hf hg
    | single x a =>
      have h : (.single x a : A) ^ l = (a ^ l * (t (.ofAdd x))⁻¹) •
          .single (l • x) (t (.ofAdd x) : k) := by simp [AddMonoidAlgebra.single_pow]
      refine IsAlgebraic.of_pow (Nat.pos_of_ne_zero hl) ?_
      rw [← map_pow, h]
      refine (map_smul (IsScalarTower.toAlgHom k A E) _ _).symm ▸ F.smul_mem ?_
      exact congrArg (algebraMap K E) (torusGerm.point_apply t l (.ofAdd x)) ▸ h1 (.ofAdd x)
  have h4 (f : K) : algebraMap K E f ∈ F := by
    obtain ⟨⟨a, s⟩, h⟩ := IsLocalization.surj (unitIdeal k Λ).primeCompl f
    have h0 := ((IsLocalization.map_units K s).map (algebraMap K E)).ne_zero
    have h := congrArg (algebraMap K E) h
    rw [map_mul] at h
    rw [eq_div_of_mul_eq h0 h]
    exact div_mem (h3 a) (h3 s)
  have h5 (f : C) : j f ∈ F := by
    induction f using MvPolynomial.induction_on with
    | C a => exact h4 a
    | add f g hf hg => exact (map_add j f g).symm ▸ add_mem hf hg
    | mul_X f i hf => exact (map_mul j f _).symm ▸ mul_mem hf (h2 i)
  have : Algebra.IsAlgebraic x.toAlgHom.range E := ⟨fun e => by
    obtain ⟨a, b, -, rfl⟩ := IsFractionRing.div_surjective (A := C) e
    exact div_mem (h5 a) (h5 b)⟩
  exact x.toAlgHom.injective_of_isAlgebraic_range (j.comp
    ((MvPolynomial.mapAlgHom (IsScalarTower.toAlgHom k A K)).comp (bigCellMap _ _ _ _)))
      (hj.comp ((MvPolynomial.map_injective _ hA).comp D.cell.1))

end StatementNotions.GenusOne

end
