import Canon.Lemmas.StatementNotions.WebsterWilliamson.Dual.FrobeniusZeros
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Site.OpenPoints
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Smooth.HomogeneousIdeal
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Uniform.Independent
import Mathlib.FieldTheory.Finite.Trace

/-!
# The zeros of a complex on the stack of a closed braid

The set of the points where a complex has no stalks is stable under the group of the edges and under
the Frobenius map. So if it contains an open subset of the complement of an open part `U` in the
atlas, then it contains an open subset of the complement of `U` in the stack.

Indeed an open subset of the atlas contains the points where a polynomial over the algebraic closure
is not zero. Its coefficients in a basis over the finite field are polynomials over this field, and
a point where one of them is not zero has an image under a power of the Frobenius map in the open
subset. In the same way, a point where a homogeneous component of a polynomial is not zero has a
translate where the polynomial is not zero.

## Main results

* `WebsterWilliamson.braidStack.exists_openPart_isZeroAt`
-/

open CategoryTheory MvPolynomial TensorProduct

noncomputable section

namespace WebsterWilliamson

open QuotientStack

section

variable {k : Type} [Field k] [Fintype k] {F : Type} [Field F] [Algebra k F]
  [Algebra.IsAlgebraic k F]

open Finset in
/-- Elements that are linearly independent over a finite field have no relation that stays true for
all powers of the Frobenius map. -/
theorem eq_zero_of_sum_mul_pow_card {ι : Type*} [Fintype ι] {c : ι → F} (hc : LinearIndependent k c)
    {v : ι → F} (hv : ∀ m : ℕ, ∑ i, c i * v i ^ Fintype.card k ^ m = 0) (i : ι) : v i = 0 := by
  let L := IntermediateField.adjoin k (Set.range v)
  have : FiniteDimensional k L :=
    IntermediateField.finiteDimensional_adjoin fun _ _ ↦ Algebra.IsIntegral.isIntegral _
  have : Finite L := Module.finite_of_finite k
  let u (i : ι) : L := ⟨v i, IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩⟩
  refine congrArg Subtype.val ((traceForm_nondegenerate k L).1 (u i) fun b ↦ ?_)
  refine linearIndependent_iff'.1 hc univ (fun i ↦ Algebra.trace k L (u i * b)) ?_ i (mem_univ i)
  have h (i : ι) : algebraMap k F (Algebra.trace k L (u i * b)) =
      ∑ m ∈ range (Module.finrank k L), v i ^ Fintype.card k ^ m * b ^ Fintype.card k ^ m := by
    have h := congrArg (algebraMap L F) (FiniteField.algebraMap_trace_eq_sum_pow k L (u i * b))
    simpa [mul_pow] using h
  simp_rw [Algebra.smul_def, h, sum_mul]
  rw [sum_comm]
  refine sum_eq_zero fun m _ ↦ ?_
  refine .trans ?_ ((congrArg (· * (b : F) ^ Fintype.card k ^ m) (hv m)).trans (zero_mul _))
  rw [sum_mul]
  exact sum_congr rfl fun i _ ↦ by ring

variable {S : QuotientStack k} {A : Type} [CommRing A] [Algebra k A] [Algebra.FiniteType k A]
  {x : S.Points A}

/-- Let `z` be a function on the chart of an atlas that does not vanish at a point. Then there is a
function `a` on the atlas that does not vanish there, such that where `a` does not vanish, `z` does
not vanish after a power of the Frobenius map. -/
theorem exists_value_atlasPoint_ne_zero (hx : IsSmooth x) {z : F ⊗[k] A} {e₀ : A →ₐ[k] F}
    (h : (atlasPoint F hx e₀).value z ≠ 0) : ∃ a, e₀ a ≠ 0 ∧ ∀ e : A →ₐ[k] F, e a ≠ 0 → ∃ m : ℕ,
      (atlasPoint F hx
        ((FiniteField.frobeniusAlgEquivOfAlgebraic k F ^ m).toAlgHom.comp e)).value z ≠ 0 := by
  obtain ⟨r, c, a, hc, rfl⟩ := exists_sum_tmul_eq z
  have hv (e : A →ₐ[k] F) : (atlasPoint F hx e).value (∑ i, c i ⊗ₜ a i) = ∑ i, c i * e (a i) :=
    (map_sum (atlasPoint F hx e).value _ _).trans
      (Finset.sum_congr rfl fun i _ ↦ value_atlasPoint F hx e (c i) (a i))
  obtain ⟨i, hi⟩ : ∃ i, e₀ (a i) ≠ 0 := by
    by_contra! h'
    exact h ((hv e₀).trans (Finset.sum_eq_zero fun i _ ↦ by rw [h', mul_zero]))
  refine ⟨a i, hi, fun e he ↦ ?_⟩
  by_contra! h'
  refine he (eq_zero_of_sum_mul_pow_card hc (v := fun i ↦ e (a i)) (fun m ↦ ?_) i)
  refine .trans (Finset.sum_congr rfl fun i _ ↦ ?_) ((hv _).symm.trans (h' m))
  exact congrArg (c i * ·) (frobenius_pow_apply F m (e (a i))).symm

/-- The translate of a geometric point by an element of the group has coordinates on an atlas. The
conjugates of the geometric point have maps to the chart of the atlas, which take them to the points
with the conjugate coordinates. -/
theorem QuotientStack.IsAtlas.exists_hom_scheme (hx : IsAtlas x) (P : GeometricPoint S F)
    (t : S.Group F) : ∃ e : A →ₐ[k] F, mapPoint e x = t • P.point ∧ ∀ σ : F ≃ₐ[k] F,
      ∃ f : ((GeometricPoint.conj σ).obj P).scheme ⟶ hx.1.scheme F,
        ((GeometricPoint.conj σ).obj P).value.comp f.algHom =
          (atlasPoint F hx.1 (σ.toAlgHom.comp e)).value := by
  let s := mapGroup P.scheme.structureMap t
  obtain ⟨a, ha⟩ := hx.2 P.scheme.ring (s • P.scheme.point)
  refine ⟨P.value.comp a, ?_, fun σ ↦ ?_⟩
  · rw [mapPoint_comp, ha, mapPoint_smul, ← mapGroup_comp, P.value_comp_structureMap, mapGroup_id]
    rfl
  · let Q := (GeometricPoint.conj σ).obj P
    let g : F ⊗[k] A →ₐ[k] Q.scheme.ring := Algebra.TensorProduct.productMap Q.scheme.structureMap a
    have hg : g.comp Algebra.TensorProduct.includeRight = a :=
      Algebra.TensorProduct.productMap_right ..
    refine ⟨.mk (q := hx.1.scheme F) g (Algebra.TensorProduct.productMap_left ..) s
      (ha.symm.trans ((congrArg (mapPoint · x) hg.symm).trans (mapPoint_comp ..))),
        Algebra.TensorProduct.ext' fun c b ↦ ?_⟩
    refine .trans ?_ (value_atlasPoint F hx.1 (σ.toAlgHom.comp (P.value.comp a)) c b).symm
    refine (congrArg Q.value (Algebra.TensorProduct.productMap_apply_tmul ..)).trans ?_
    rw [map_mul]
    exact congrArg (· * _) congr($Q.value_comp_structureMap c)

end

namespace braidStack

variable {n : ℕ} {w : List (Fin (n - 1) × Bool)} {k : Type} [Field k] {F : Type} [Field F]
  [Algebra k F]

section

variable (w k F) in
/-- The characters of the group of the edges, with values in a field. -/
def edgeCharacterHom (m : Fin (w.length + 1) × Fin n → ℤ) : (braidStack w k).Group F →* F where
  toFun t := edgeCharacter m t
  map_one' := congrArg Units.val (Finset.prod_eq_one fun j _ ↦ one_zpow (m j))
  map_mul' t t' := by
    let t₁ : Fin (w.length + 1) × Fin n → Fˣ := t
    let t₂ : Fin (w.length + 1) × Fin n → Fˣ := t'
    refine (congrArg Units.val ?_).trans (Units.val_mul _ _)
    exact (Finset.prod_congr rfl fun j _ ↦ mul_zpow (t₁ j) (t₂ j) (m j)).trans
      Finset.prod_mul_distrib

variable [Infinite F]

/-- Over an infinite field, different exponents give different characters. -/
theorem injective_edgeCharacterHom : Function.Injective (edgeCharacterHom w k F) := by
  intro m m' h
  funext j
  by_contra hj
  have key (z : Fˣ) : z ^ (m j - m' j).natAbs = 1 := by
    let t : Fin (w.length + 1) × Fin n → Fˣ := Pi.mulSingle j z
    have ht (m : Fin (w.length + 1) × Fin n → ℤ) : edgeCharacterHom w k F m t = (z ^ m j : Fˣ) := by
      refine congrArg Units.val ((Finset.prod_eq_single j (fun i _ hi ↦ ?_) (by simp)).trans ?_)
      · simp [t, Pi.mulSingle_eq_of_ne hi]
      · simp [t]
    rw [pow_natAbs_eq_one, zpow_sub, mul_inv_eq_one]
    exact Units.ext ((ht m).symm.trans (congr($h t).trans (ht m')))
  have h₁ : (Polynomial.X ^ ((m j - m' j).natAbs + 1) : Polynomial F) = Polynomial.X :=
    Polynomial.funext fun x ↦ by
      obtain rfl | hx := eq_or_ne x 0
      · simp
      · have h := congrArg Units.val (key (.mk0 x hx))
        rw [Units.val_pow_eq_pow_val, Units.val_mk0, Units.val_one] at h
        simp [pow_succ, h]
  have h₂ := congrArg Polynomial.natDegree h₁
  rw [Polynomial.natDegree_X_pow, Polynomial.natDegree_X] at h₂
  lia

/-- If a homogeneous component of a polynomial does not vanish at a point, then the polynomial does
not vanish at a translate of the point. -/
theorem exists_aeval_entries_smul_ne_zero {p : MvPolynomial (Place w) k}
    {m : Fin (w.length + 1) × Fin n → ℤ} {y : (braidStack w k).Points F}
    (h : aeval (entries y) (weightedHomogeneousComponent placeWeight m p) ≠ 0) :
    ∃ t : (braidStack w k).Group F, aeval (entries (t • y)) p ≠ 0 := by
  by_contra! h'
  have hm : m ∈ (weightedHomogeneousComponent_finsupp (w := placeWeight) p).toFinset :=
    (Set.Finite.mem_toFinset _).2 fun h₀ ↦ h ((congrArg _ h₀).trans (map_zero _))
  refine h (linearIndependent_iff'.1 ((linearIndependent_monoidHom _ F).comp _
    (injective_edgeCharacterHom (w := w) (k := k))) _
      (fun m ↦ aeval (entries y) (weightedHomogeneousComponent placeWeight m p))
        (funext fun t ↦ ?_) m hm)
  refine .trans ?_ (h' t)
  conv_rhs => rw [← sum_weightedHomogeneousComponent placeWeight p,
    finsum_eq_sum _ (weightedHomogeneousComponent_finsupp p), map_sum]
  rw [Finset.sum_apply]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [aeval_entries_smul (weightedHomogeneousComponent_isWeightedHomogeneous ..), mul_comm]
  rfl

end

variable [Fintype k] [IsAlgClosure k F] {U : OpenPart (braidStack w k)} {ℓ : ℕ} [Fact ℓ.Prime]
  {E : IntermediateField ℚ_[ℓ] (AlgebraicClosure ℚ_[ℓ])} {X : LargeComplex (braidStack w k) F E}
  {hx : IsSmooth (universalPoint w k)} {O : Set (PrimeSpectrum (hx.scheme F).ring)}

/-- **The zeros of a complex are saturated.**  Let an open subset `O` of the atlas contain a point
outside an open part `U`. If a complex has no stalks at the points outside `U` that have a map to
`O`, then there is an open part, not contained in `U`, such that the complex has no stalks at its
points outside `U`. -/
theorem exists_openPart_isZeroAt (hO : IsOpen O) {e : CoordinateRing w k →ₐ[k] F}
    (he : (atlasPoint F hx e).prime ∈ O) (heU : (atlasPoint F hx e).point ∉ U.1 F)
    (h : ∀ (P : GeometricPoint (braidStack w k) F) (f : P.scheme ⟶ hx.scheme F),
      Weil.spectrumMap f P.prime ∈ O → P.point ∉ U.1 F → IsZeroAt P X) :
    ∃ V : OpenPart (braidStack w k), ¬ V.1 ≤ U.1 ∧ ∀ P : GeometricPoint (braidStack w k) F,
      P.point ∈ V.1 F → P.point ∉ U.1 F → IsZeroAt P X := by
  have : IsAlgClosed F := IsAlgClosure.isAlgClosed k
  have : Infinite F := IsAlgClosed.instInfinite
  obtain ⟨_, ⟨_, ⟨z, rfl⟩, rfl⟩, hz, hzO⟩ :=
    PrimeSpectrum.isBasis_basic_opens.exists_subset_of_mem_open he hO
  obtain ⟨a, ha, ha'⟩ := exists_value_atlasPoint_ne_zero hx (z := z) (e₀ := e) hz
  obtain ⟨⟨p, s⟩, hp⟩ := IsLocalization.surj (Submonoid.powers (determinant w k)) a
  have key (e : CoordinateRing w k →ₐ[k] F) :
      aeval (entries (mapPoint e (universalPoint w k))) p ≠ 0 ↔ e a ≠ 0 := by
    rw [← comp_toAlgHom rfl]
    have h₁ := ((IsLocalization.map_units (CoordinateRing w k) s).map e).ne_zero
    have h₂ : e (algebraMap _ _ p) = e a * e (algebraMap _ _ s.1) := by rw [← map_mul, hp]
    exact (congrArg (· ≠ 0) h₂).to_iff.trans (mul_ne_zero_iff_right h₁)
  obtain ⟨m, hm⟩ : ∃ m, aeval (entries (mapPoint e (universalPoint w k)))
      (weightedHomogeneousComponent placeWeight m p) ≠ 0 := by
    by_contra! h'
    refine (key e).2 ha ?_
    rw [← sum_weightedHomogeneousComponent placeWeight p,
      finsum_eq_sum _ (weightedHomogeneousComponent_finsupp p), map_sum]
    exact Finset.sum_eq_zero fun m _ ↦ h' m
  rw [point_atlasPoint] at heU
  refine ⟨(homogeneousFunction
    (weightedHomogeneousComponent_isWeightedHomogeneous m p)).openPart,
      fun h' ↦ heU (h' F _ _ hm.isUnit), fun P hP hPU ↦ ?_⟩
  obtain ⟨t, ht⟩ := exists_aeval_entries_smul_ne_zero hP.ne_zero
  obtain ⟨e', he', hP'⟩ := (isAtlas_universalPoint w k).exists_hom_scheme P t
  obtain ⟨r, hr⟩ := ha' e' ((key e').1 (he' ▸ ht))
  obtain ⟨f, hf⟩ := hP' (FiniteField.frobeniusAlgEquivOfAlgebraic k F ^ r)
  obtain ⟨i⟩ := P.nonempty_iterate_frobeniusPoint_iso r
  refine .of_iterate_frobeniusPoint i (h _ f (hzO ?_) fun h' ↦ hPU ?_)
  · exact fun h' ↦ hr (congr($hf z).symm.trans h')
  · let σ := FiniteField.frobeniusAlgEquivOfAlgebraic k F ^ r
    have h₁ : mapPoint σ.symm.toAlgHom ((GeometricPoint.conj σ).obj P).point = P.point :=
      (mapPoint_comp σ.symm.toAlgHom (σ.toAlgHom.comp P.value) P.scheme.point).symm.trans (congrArg
        (mapPoint · P.scheme.point) (AlgHom.ext fun b ↦ σ.symm_apply_apply (P.value b)))
    exact h₁ ▸ OpenPart.map σ.symm.toAlgHom h'

end braidStack

end WebsterWilliamson
