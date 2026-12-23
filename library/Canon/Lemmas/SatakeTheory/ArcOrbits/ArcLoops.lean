import Canon.Lemmas.ClassicalLanglands.BunUnipotent.GradedHopf.Arcs
import Canon.Lemmas.ClassicalLanglands.BunUnipotent.RadicalPresented
import Canon.Lemmas.ClassicalLanglands.Convolution.Orbit.Torus
import Canon.Lemmas.ClassicalLanglands.LoopQuotientSheaf.Descent
import Canon.Lemmas.SatakeTheory.PointWindow.LevelClass

/-!
# Translates of `t^l` by arcs in the unipotent radical

Let `l` be a dominant cocharacter.  Two arcs in the unipotent radical move `t^l` to one point of the
affine Grassmannian exactly when they differ by an arc whose functions of weight `x` vanish to the
order `l x`.

## Main definitions

* `HopfAlgebra.BorelTorus.radicalGrading`: the functions on the unipotent radical by weights.
* `HopfAlgebra.BorelTorus.arcLoop`: the translates of `t^l`.

## Main results

* `HopfAlgebra.BorelTorus.loopTorsorClass_arcLoop_eq_iff`
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry LanglandsStatement PositiveGradedBialgebra

namespace PositiveGradedBialgebra

open HopfAlgebra

variable {k H X : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [AddCommGroup X] {R : Type u}
  [CommRing R] [Algebra k R]

/-- The powers of the coordinate at the characters. -/
def loopCharacter (R : Type u) [CommRing R] (l : X →+ ℤ) : Multiplicative X →* LaurentSeries R where
  toFun x := HahnSeries.single (l x.toAdd) 1
  map_one' := by simp
  map_mul' x y := by simp [HahnSeries.single_mul_single]

/-- The inverse of `t^l`. -/
theorem loopCharacter_mul_neg (l : X →+ ℤ) : loopCharacter R l * loopCharacter R (-l) = 1 :=
  MonoidHom.ext fun x => by simp [loopCharacter, HahnSeries.single_mul_single]

/-- **Deep arcs** are those that remain arcs when they are moved by `t^(-l)`. -/
theorem CharacterAction.isDeep_iff (T : CharacterAction k H X) {l : X →+ ℤ}
    (hl : ∀ x, ∀ a ∈ T.grading x, a ≠ 0 → 0 ≤ l x) {m : Points k H (PowerSeries R)} :
    IsDeep T.grading l m ↔ ∀ a, ∀ i < 0, HahnSeries.coeff (pointHom (T.act (loopCharacter R (-l))
      (pointsMap k H (LaurentSeries.ofPowerSeriesAlgHom k R) m)) a) i = 0 := by
  have key (x : X) (a : H) (i : ℤ) :
      (pointHom (pointsMap k H (LaurentSeries.ofPowerSeriesAlgHom k R) m) a *
        loopCharacter R (-l) (Multiplicative.ofAdd x)).coeff i =
        (HahnSeries.ofPowerSeries ℤ R (pointHom m a)).coeff (i + l x) := by
    have h := HahnSeries.coeff_mul_single_add (r := (1 : R))
      (x := HahnSeries.ofPowerSeries ℤ R (pointHom m a)) (a := i + l x) (b := -l x)
    rwa [mul_one, add_neg_cancel_right] at h
  constructor
  · intro hm a i hi
    rw [T.pointHom_act_apply, Finsupp.sum, HahnSeries.coeff_sum]
    refine Finset.sum_eq_zero fun x hx => ?_
    have := hl x _ (T.coeff_coaction_mem a x) (Finsupp.mem_support_iff.1 hx)
    rw [key, PowerSeries.coeff_coe]
    split_ifs with h
    · rfl
    · exact PowerSeries.X_pow_dvd_iff.1 (hm x _ (T.coeff_coaction_mem a x)) _ (by omega)
  · intro h x a ha
    refine PowerSeries.X_pow_dvd_iff.2 fun i hi => ?_
    have h := h a (i - l x) (by omega)
    rwa [T.pointHom_act_apply, T.mem_grading.1 ha, AddMonoidAlgebra.coeff_single,
      Finsupp.sum_single_index (by rw [map_zero, zero_mul]), key, sub_add_cancel,
      PowerSeries.coeff_coe, if_neg (by omega), Int.natAbs_natCast] at h

end PositiveGradedBialgebra

namespace HopfAlgebra.BorelTorus

variable {k H X : Type u} [Field k] [IsAlgClosed k] [CommRing H] [HopfAlgebra k H]
  [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X] (P : BorelTorus k H X)
  [P.radical.IsHopfIdeal k]

/-- The functions on the unipotent radical, by their weights for the torus. -/
abbrev radicalGrading : X → Submodule k (H ⧸ P.radical) :=
  (CharacterAction.conjugation P.isNormalised_radical).grading

variable {R : CommAlgCat.{u} k}

/-- The loop `n t^l` of an arc `n` in the unipotent radical. -/
def arcLoop (l : X →+ ℤ) (n : Points k (H ⧸ P.radical) (PowerSeries R)) : LoopGroup k H R :=
  ArcGroup.toLoopGroup k H R (subgroupPoints P.radical n) *
    pointsMap k H (LaurentSeries.mapCoeffAlgHom (Algebra.ofId k R)) (P.loopPoint l)

omit [P.radical.IsHopfIdeal k] in
/-- The loop `t^l` as a point of the torus. -/
theorem map_loopPoint (l : X →+ ℤ) :
    pointsMap k H (LaurentSeries.mapCoeffAlgHom (Algebra.ofId k R)) (P.loopPoint l) =
      HopfAlgebra.torusPoint (P.torus : H →ₐ[k] AddMonoidAlgebra k X) (loopCharacter R l) := by
  have h : (LaurentSeries.mapCoeffAlgHom (Algebra.ofId k R)).comp
      ((LaurentPolynomial.toLaurentSeriesAlgHom k).comp
        (AddMonoidAlgebra.mapDomainBialgHom k l : AddMonoidAlgebra k X →ₐ[k] _)) =
      AddMonoidAlgebra.lift k _ X (loopCharacter R l) := algHom_ext_single fun x => by
    change LaurentSeries.mapCoeffAlgHom (Algebra.ofId k R) (LaurentPolynomial.toLaurentSeriesAlgHom
      k (AddMonoidAlgebra.mapDomainBialgHom k l (AddMonoidAlgebra.single x 1))) = _
    rw [toLaurentSeries_mapDomain_single, map_one, one_mul]
    ext n
    rw [LaurentSeries.coeff_mapCoeffAlgHom, HahnSeries.coeff_single, AddMonoidAlgebra.lift_single,
      Algebra.smul_def, map_one, one_mul]
    by_cases hn : n = l x <;> simp [loopCharacter, hn, HahnSeries.coeff_single_of_ne]
  exact Units.ext (WithConv.ofConv_injective
    (congrArg (fun f => f.comp (P.torus : H →ₐ[k] AddMonoidAlgebra k X)) h))

variable {P}

/-- The weights of the functions on the unipotent radical are not negative for a dominant
cocharacter. -/
theorem IsDominant.nonneg_of_mem_radicalGrading (hH : IsReductive k H) [CharZero k]
    [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] {l : X →+ ℤ} (hl : P.IsDominant l)
    {x : X} {a : H ⧸ P.radical} (ha : a ∈ P.radicalGrading x) (h0 : a ≠ 0) : 0 ≤ l x := by
  classical
  obtain ⟨deg, -, hdeg, -, h⟩ := P.exists_isPositiveGrading_radical hH
  by_contra! hx
  let d : X →+ ℤ := (deg x).toNat • l + deg
  have hd (y : X) : d y = (deg x).toNat * l y + deg y := by simp [d]
  have hA := P.isPositiveGrading_radical (deg := d) fun y hy => h y fun hy' => by
    have := hdeg y hy'
    have := mul_nonneg (Int.natCast_nonneg (deg x).toNat) (hl y hy')
    rw [hd] at hy
    omega
  refine (hA.deg_pos (fun e => ?_) ha h0).not_ge ?_
  · rw [e, map_zero] at hx
    exact hx.false
  · rw [hd]
    nlinarith [Int.self_le_toNat (deg x)]

/-- The quotient of two translates of `t^l`. -/
theorem inv_arcLoop_mul (l : X →+ ℤ) (n n' : Points k (H ⧸ P.radical) (PowerSeries R)) :
    (P.arcLoop l n)⁻¹ * P.arcLoop l n' = subgroupPoints P.radical
      ((CharacterAction.conjugation P.isNormalised_radical).act (loopCharacter R (-l))
        (pointsMap k (H ⧸ P.radical) (LaurentSeries.ofPowerSeriesAlgHom k R) (n⁻¹ * n'))) := by
  have h := torusPoint_mul P.torus (loopCharacter R l) (loopCharacter R (-l))
  rw [loopCharacter_mul_neg, torusPoint_one] at h
  rw [CharacterAction.subgroupPoints_act, ← inv_eq_of_mul_eq_one_right h.symm, inv_inv, arcLoop,
    arcLoop, map_loopPoint, ← pointsMap_subgroupPoints, map_mul, map_mul, map_inv, map_inv]
  simp only [mul_inv_rev, mul_assoc]
  rfl

/-- **Arcs move `t^l` to one point** exactly when they differ by a deep arc. -/
theorem loopTorsorClass_arcLoop_eq_iff (hH : IsReductive k H) [CharZero k]
    [Algebra.FinitePresentation k H] [ConnectedSpace (PrimeSpectrum H)] {l : X →+ ℤ}
    (hl : P.IsDominant l) {n n' : Points k (H ⧸ P.radical) (PowerSeries R)} :
    loopTorsorClass k H R (P.arcLoop l n) = loopTorsorClass k H R (P.arcLoop l n') ↔
      IsDeep P.radicalGrading l (n⁻¹ * n') := by
  have h (a : ArcGroup k H R) : P.arcLoop l n * ArcGroup.toLoopGroup k H R a = P.arcLoop l n' ↔
      ArcGroup.toLoopGroup k H R a = (P.arcLoop l n)⁻¹ * P.arcLoop l n' :=
    eq_inv_mul_iff_mul_eq.symm
  simp only [SatakeTheory.OneLabel.loopTorsorClass_eq_iff, h, inv_arcLoop_mul]
  rw [CharacterAction.isDeep_iff _ fun x a ha h0 => hl.nonneg_of_mem_radicalGrading hH ha h0]
  constructor
  · rintro ⟨a, ha⟩ b i hi
    obtain ⟨c, rfl⟩ := Ideal.Quotient.mk_surjective b
    refine (congrArg (fun g => HahnSeries.coeff (g.val.ofConv c) i) ha).symm.trans ?_
    exact (PowerSeries.coeff_coe _ i).trans (if_pos hi)
  · exact fun h => mem_range_toLoopGroup_of_coeff fun b i hi => h _ i hi

end HopfAlgebra.BorelTorus

end
