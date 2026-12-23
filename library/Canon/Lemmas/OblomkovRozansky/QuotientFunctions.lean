import Canon.Lemmas.OblomkovRozansky.LocusFunctions

/-!
# Functions on the charts of the free flag Hilbert scheme

The group `B × T_sc` acts on the regular functions on an intersection of charts by translation, a
rational representation.  As all chart minors have the same character on `B`, the functions on the
quotient by `B` on a smaller intersection of charts are a localisation of those on a larger one
(`isLocalization_quotientFunctions`).
-/

noncomputable section

open MatrixFactorization

namespace OblomkovRozansky

open FreeTriple

variable {n : ℕ} {J K : Finset (ChartIndex n)}

/-! ### The functions on an intersection of charts -/

variable (J) in
/-- The action of `B × T_sc` on the functions on an intersection of charts. -/
def locusRep : Representation ℂ (EquivGroup Unit n 1) (locusFunctions J) where
  toFun h := (locusTranslate J h).toLinearMap
  map_one' := LinearMap.ext fun f => Subtype.ext (funext fun p =>
    congrArg f.1 ((congrArg (· • p) inv_one).trans (one_smul _ p)))
  map_mul' g h := LinearMap.ext fun f => Subtype.ext (funext fun p =>
    congrArg f.1 ((congrArg (· • p) (mul_inv_rev g h)).trans (SemigroupAction.mul_smul _ _ p)))

/-- The functions on an intersection of charts form a rational representation. -/
theorem isRationalRep_locusRep : IsRationalRep unitFunctions (locusRep J) := by
  rintro ⟨a, f, k, hf⟩
  let L : functions n →ₗ[ℂ] locusFunctions J :=
    { toFun := fun g => ⟨fun p => evalAt p.1 g / evalAt p.1 (coverFunction J) ^ k, g, k, fun p =>
        div_mul_cancel₀ _ (pow_ne_zero _ p.2)⟩
      map_add' := fun g g' => Subtype.ext (funext fun p => by
        show evalAt p.1 (g + g') / _ = evalAt p.1 g / _ + evalAt p.1 g' / _
        rw [map_add, add_div])
      map_smul' := fun c g => Subtype.ext (funext fun p => by
        show evalAt p.1 (c • g) / _ = c • (evalAt p.1 g / _)
        rw [map_smul, smul_div_assoc]) }
  have key : ∀ h, locusRep J h ⟨a, f, k, hf⟩ = coverWeight J h ^ k • L (functionRep n h f) :=
    fun h => Subtype.ext (funext fun p => by
      show a (h⁻¹ • p) = coverWeight J h ^ k * (evalAt (h⁻¹ • p.1) f / _)
      rw [← mul_div_assoc, eq_div_iff (pow_ne_zero _ p.2), ← show _ = evalAt (h⁻¹ • p.1) f from
        hf (h⁻¹ • p), show (h⁻¹ • p).1 = h⁻¹ • p.1 from rfl, evalAt_smul_coverFunction, mul_pow,
        mul_left_comm, ← mul_assoc (_ ^ k), ← mul_pow, coverWeight_mul_inv, one_pow, one_mul])
  simp only [key]
  have hw : (fun h => coverWeight J h ^ k) ∈ equivGroupRing unitFunctions n 1 := by
    convert Subalgebra.pow_mem _ (Subalgebra.prod_mem (equivGroupRing unitFunctions n 1)
      fun w (_ : w ∈ J) => chartWeight_mem (ofLex w.1)) k using 1
    funext h
    simp [coverWeight]
  exact smul_mem_regularMaps hw (linearMap_comp_mem_regularMaps L (isRationalRep_functionRep f))

/-- The restriction of functions to a smaller intersection of charts. -/
def locusRestrict (h : J ⊆ K) : locusFunctions J →ₐ[ℂ] locusFunctions K where
  toFun a := ⟨fun p => a.1 (p.restrict h), comp_restrict_mem_locusFunctions h a.2⟩
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl

/-! ### The functions on the quotient -/

theorem overlap_apply (p : LocusPoint J) :
    (overlap J K).1 p =
      evalAt p.1 (coverFunction K) ^ J.card / evalAt p.1 (coverFunction J) ^ K.card :=
  rfl

/-- The function that cuts out the charts of `K` on the quotient is, up to a unit, a power of the
one on the triples. -/
theorem coverFunction_smul_overlap :
    coverFunction J ^ K.card • algebraMap (quotientFunctions J) (locusFunctions J) (overlap J K) =
      algebraMap (functions n) (locusFunctions J) (coverFunction K ^ J.card) :=
  Subtype.ext (funext fun p => by
    show evalAt p.1 (coverFunction J ^ K.card) * (_ / _) = evalAt p.1 (coverFunction K ^ J.card)
    rw [map_pow, map_pow, mul_div_cancel₀ _ (pow_ne_zero _ p.2)])

/-- Outside of the charts of `K` that function vanishes. -/
theorem overlap_apply_eq_zero (hJ : J.Nonempty) {p : LocusPoint J}
    (hp : evalAt p.1 (coverFunction K) = 0) : (overlap J K).1 p = 0 := by
  rw [overlap_apply, hp, zero_pow (Finset.card_ne_zero.2 hJ), zero_div]

/-- A function on a smaller intersection of charts extends to a larger one after multiplication with
a power of the function that cuts it out. -/
theorem exists_locusRestrict_eq (h : J ⊆ K) (hJ : J.Nonempty) (a : locusFunctions K) :
    ∃ (k : ℕ) (x : locusFunctions J),
      ∀ p : LocusPoint K, x.1 (p.restrict h) = (overlap J K).1 (p.restrict h) ^ k * a.1 p := by
  obtain ⟨a, f, k, hf⟩ := a
  refine ⟨k, ⟨fun p => evalAt p.1 f * evalAt p.1 (coverFunction K) ^ (J.card * k - k) /
    evalAt p.1 (coverFunction J) ^ (K.card * k), f * coverFunction K ^ (J.card * k - k),
    K.card * k, fun p => by rw [map_mul, map_pow, div_mul_cancel₀ _ (pow_ne_zero _ p.2)]⟩,
    fun p => ?_⟩
  show evalAt p.1 f * evalAt p.1 (coverFunction K) ^ _ / _ = (_ / _) ^ k * a p
  rw [← hf p, mul_assoc, ← pow_add, Nat.add_sub_cancel' (Nat.le_mul_of_pos_left k hJ.card_pos),
    div_pow, ← pow_mul, ← pow_mul, mul_comm (a p), mul_div_right_comm]
  rfl

/-- A function of the quotient on a smaller intersection of charts extends to a larger one after
multiplication with a power of the function that cuts it out. -/
theorem exists_quotientRestrict_eq (h : J ⊆ K) (hJ : J.Nonempty) (a : quotientFunctions K) :
    ∃ (k : ℕ) (x : quotientFunctions J),
      quotientRestrict h x = quotientRestrict h (overlap J K) ^ k * a := by
  obtain ⟨k, x, hx⟩ := exists_locusRestrict_eq h hJ ⟨a.1, a.2.1⟩
  refine ⟨k + 1, ⟨(overlap J K).1 * x.1, mul_mem (overlap J K).2.1 x.2, fun b p => ?_⟩,
    Subtype.ext (funext fun p => ?_)⟩
  · rw [Pi.mul_apply, Pi.mul_apply, (overlap J K).2.2]
    by_cases hp : evalAt p.1 (coverFunction K) = 0
    · rw [overlap_apply_eq_zero hJ hp, zero_mul, zero_mul]
    · let q : LocusPoint K := ⟨p.1, hp⟩
      refine congrArg _ ((hx (borelElement b • q)).trans (Eq.trans ?_ (hx q).symm))
      exact congrArg₂ (fun c d => c ^ k * d) ((overlap J K).2.2 b p) (a.2.2 b q)
  · refine (congrArg _ (hx p)).trans ((mul_assoc _ _ _).symm.trans ?_)
    rw [← pow_succ', ← map_pow]
    rfl

/-- The functions of the quotient on a smaller intersection of charts are the localisation of
those on a larger one. -/
theorem isLocalization_quotientFunctions (h : J ⊆ K) (hJ : J.Nonempty) :
    let _ := (quotientRestrict h).toRingHom.toAlgebra
    IsLocalization.Away (overlap J K) (quotientFunctions K) := by
  let _ := (quotientRestrict h).toRingHom.toAlgebra
  refine (isLocalization_iff (M := Submonoid.powers (overlap J K)) _).2 ⟨?_, fun a => ?_,
    fun {x y} hxy => ⟨⟨_, 1, rfl⟩, Subtype.ext (funext fun p => ?_)⟩⟩
  · rintro ⟨_, k, rfl⟩
    refine (map_pow (algebraMap _ (quotientFunctions K)) (overlap J K) k).symm ▸
      IsUnit.pow k (IsUnit.of_mul_eq_one (overlap K J) (Subtype.ext (funext fun p => ?_)))
    exact (div_mul_div_comm _ _ _ _).trans ((congrArg (· / _) (mul_comm _ _)).trans
      (div_self (mul_ne_zero (pow_ne_zero _ (p.restrict h).2) (pow_ne_zero _ p.2))))
  · obtain ⟨k, x, hx⟩ := exists_quotientRestrict_eq h hJ a
    rw [mul_comm, ← map_pow] at hx
    exact ⟨(x, ⟨_, k, rfl⟩), hx.symm⟩
  · show (overlap J K ^ 1).1 p * x.1 p = (overlap J K ^ 1).1 p * y.1 p
    rw [pow_one]
    by_cases hp : evalAt p.1 (coverFunction K) = 0
    · rw [overlap_apply_eq_zero hJ hp, zero_mul, zero_mul]
    · exact congrArg _ (congrFun (congrArg Subtype.val hxy) ⟨p.1, hp⟩)

end OblomkovRozansky
