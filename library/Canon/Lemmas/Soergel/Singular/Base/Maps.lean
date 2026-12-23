import Canon.Lemmas.Soergel.Singular.Base.Rings

/-!
# The crossing of colours `a` and one as a retract of the composite of two smaller crossings

The terms of the crossing of colours `a` and one form the complex `High → Low`, those of the
composite the square

```
both → fst, snd → low
```

where `both` has both crossings at their smaller term, `fst` only the second one and `snd` only
the first one.  The composite maps onto the crossing (`toHigh…`, `toLow`) and the crossing into
the composite (`ofHigh…`, `ofLow`), the first after the second is the identity, and both commute
with the differentials.  All maps are linear over `Q[β]`, with the differentials as in
`Soergel.Singular.squareDown` and the Koszul sign of the first crossing.

## Main results

* `Soergel.Singular.Base.toHigh_comp_ofHigh`, `toLow_comp_ofLow`: the retraction.
* `Soergel.Singular.Base.toLow_comp_diffFstLow`, `toLow_comp_diffSndLow`,
  `toHigh_comp_diffBoth`: the projection is a chain map.
-/

open Polynomial

noncomputable section

namespace Soergel.Singular.Base

variable {Q : Type*} [CommRing Q] (γ δ : Q) (D : Q[X])

/-- The term of degree minus one of the crossing of colours `a` and one. -/
abbrev High : Type _ := Q[X] ⧸ Ideal.span {highTarget δ D}

/-- The term of degree zero of the crossing of colours `a` and one. -/
abbrev Low : Type _ := Q[X] ⧸ Ideal.span {lowTarget γ δ D}

/-- The vertex at which both crossings have their smaller term: `Q[β] / (D β)`. -/
abbrev Both : Type _ := Q[X] ⧸ Ideal.span {D}

/-- The vertex at which only the second crossing has its smaller term. -/
abbrev Fst : Type _ := Q[X] ⧸ Ideal.span {highTarget δ D}

/-- The vertex at which only the first crossing has its smaller term: the quotient of `W` by
`D β`. -/
abbrev Snd : Type _ :=
  TwoValued γ δ ⧸ Ideal.span {algebraMap Q[X] (TwoValued γ δ) D}

/-- The vertex at which neither crossing has its smaller term: the quotient of `W` by
`(β - γ') D β`, for `γ' = γ + δ - α`. -/
abbrev Neither : Type _ :=
  TwoValued γ δ ⧸ Ideal.span {(outer γ δ - middle' γ δ) * algebraMap Q[X] (TwoValued γ δ) D}

/-- The class of an element of `W` at the vertex `Snd`. -/
def sndMk : TwoValued γ δ →ₗ[Q[X]] Snd γ δ D :=
  (Ideal.Quotient.mkₐ Q[X] _).toLinearMap

/-- The class of an element of `W` at the vertex `Neither`. -/
def neitherMk : TwoValued γ δ →ₗ[Q[X]] Neither γ δ D :=
  (Ideal.Quotient.mkₐ Q[X] _).toLinearMap

theorem neitherMk_eq_zero_of_dvd {x : TwoValued γ δ}
    (h : (outer γ δ - middle' γ δ) * algebraMap Q[X] (TwoValued γ δ) D ∣ x) :
    neitherMk γ δ D x = 0 :=
  Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton.2 h)

theorem sndMk_eq_zero_of_dvd {x : TwoValued γ δ}
    (h : algebraMap Q[X] (TwoValued γ δ) D ∣ x) : sndMk γ δ D x = 0 :=
  Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton.2 h)

theorem mk_eq_zero_of_dvd {P x : Q[X]} (h : P ∣ x) :
    Ideal.Quotient.mk (Ideal.span {P}) x = 0 :=
  Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton.2 h)

/-! ### The differentials -/

/-- The differential of the crossing of colours `a` and one: `x ↦ (γ - β) x`. -/
def diffHighLow : High δ D →ₗ[Q[X]] Low γ δ D :=
  descend (highTarget δ D)
    ((Ideal.Quotient.mkₐ Q[X] _).toLinearMap ∘ₗ LinearMap.mulLeft Q[X] (C γ - X)) fun c => by
    exact mk_eq_zero_of_dvd ⟨-c, by simp only [LinearMap.mulLeft_apply, lowTarget]; ring⟩

@[simp]
theorem diffHighLow_mk (x : Q[X]) :
    diffHighLow γ δ D (Ideal.Quotient.mk _ x) = Ideal.Quotient.mk _ ((C γ - X) * x) := rfl

/-- From both to the second only: the differential `x ↦ (δ - β) x` of the first crossing. -/
def diffBothFst : Both D →ₗ[Q[X]] Fst δ D :=
  descend D
    ((Ideal.Quotient.mkₐ Q[X] _).toLinearMap ∘ₗ LinearMap.mulLeft Q[X] (C δ - X)) fun c => by
    exact mk_eq_zero_of_dvd ⟨-c, by simp only [LinearMap.mulLeft_apply, highTarget]; ring⟩

@[simp]
theorem diffBothFst_mk (x : Q[X]) :
    diffBothFst δ D (Ideal.Quotient.mk _ x) = Ideal.Quotient.mk _ ((C δ - X) * x) := rfl

/-- From both to the first only: minus the differential `x ↦ (α - δ) x` of the second
crossing. -/
def diffBothSnd : Both D →ₗ[Q[X]] Snd γ δ D :=
  descend D (-(sndMk γ δ D ∘ₗ
    LinearMap.toSpanSingleton Q[X] _ (middle γ δ - algebraMap Q[X] _ (C δ)))) fun c => by
    rw [LinearMap.neg_apply, LinearMap.comp_apply, LinearMap.toSpanSingleton_apply,
      Algebra.smul_def, map_mul (algebraMap Q[X] (TwoValued γ δ)), neg_eq_zero]
    exact sndMk_eq_zero_of_dvd γ δ D (dvd_mul_of_dvd_left (dvd_mul_left _ _) _)

@[simp]
theorem diffBothSnd_mk (x : Q[X]) :
    diffBothSnd γ δ D (Ideal.Quotient.mk _ x) =
      -sndMk γ δ D (x • (middle γ δ - algebraMap Q[X] _ (C δ))) := rfl

/-- From the second only to neither: the differential `x ↦ (α - δ) x` of the second
crossing. -/
def diffFstLow : Fst δ D →ₗ[Q[X]] Neither γ δ D :=
  descend (highTarget δ D) (neitherMk γ δ D ∘ₗ
    LinearMap.toSpanSingleton Q[X] _ (middle γ δ - algebraMap Q[X] _ (C δ))) fun c => by
    refine neitherMk_eq_zero_of_dvd γ δ D
      ⟨algebraMap Q[X] _ c * (middle γ δ - algebraMap Q[X] _ (C δ)), ?_⟩
    simp only [LinearMap.toSpanSingleton_apply, Algebra.smul_def, map_mul, highTarget, map_sub,
      outer, middle', map_add]
    linear_combination (algebraMap Q[X] _ c * algebraMap Q[X] _ D) *
      -middle_sub_mul_middle_sub γ δ

@[simp]
theorem diffFstLow_mk (x : Q[X]) :
    diffFstLow γ δ D (Ideal.Quotient.mk _ x) =
      neitherMk γ δ D (x • (middle γ δ - algebraMap Q[X] _ (C δ))) := rfl

/-- From the first only to neither: the differential `x ↦ (γ' - β) x` of the first crossing. -/
def diffSndLow : Snd γ δ D →ₗ[Q[X]] Neither γ δ D :=
  descend (algebraMap Q[X] (TwoValued γ δ) D)
    (neitherMk γ δ D ∘ₗ LinearMap.mulLeft Q[X] (middle' γ δ - outer γ δ)) fun c => by
    exact neitherMk_eq_zero_of_dvd γ δ D ⟨-c, by simp only [LinearMap.mulLeft_apply]; ring⟩

@[simp]
theorem diffSndLow_mk (x : TwoValued γ δ) :
    diffSndLow γ δ D (sndMk γ δ D x) =
      neitherMk γ δ D ((middle' γ δ - outer γ δ) * x) := rfl

/-! ### The crossing into the composite -/

/-- The inclusion into the vertex `Snd`: `1 ↦ 1`. -/
def ofHighSnd : High δ D →ₗ[Q[X]] Snd γ δ D :=
  descend (highTarget δ D) (sndMk γ δ D ∘ₗ (Algebra.linearMap Q[X] (TwoValued γ δ))) fun c => by
    rw [LinearMap.comp_apply, Algebra.linearMap_apply, highTarget,
      map_mul (algebraMap Q[X] (TwoValued γ δ)), map_mul (algebraMap Q[X] (TwoValued γ δ))]
    exact sndMk_eq_zero_of_dvd γ δ D (dvd_mul_of_dvd_right (dvd_mul_left _ _) _)

@[simp]
theorem ofHighSnd_mk (x : Q[X]) :
    ofHighSnd γ δ D (Ideal.Quotient.mk _ x) = sndMk γ δ D (algebraMap Q[X] _ x) := rfl

/-- The inclusion in degree zero: `1 ↦ 1`. -/
def ofLow : Low γ δ D →ₗ[Q[X]] Neither γ δ D :=
  descend (lowTarget γ δ D)
    (neitherMk γ δ D ∘ₗ (Algebra.linearMap Q[X] (TwoValued γ δ))) fun c => by
    refine neitherMk_eq_zero_of_dvd γ δ D
      ⟨algebraMap Q[X] _ c * (outer γ δ - middle γ δ), ?_⟩
    rw [Algebra.linearMap_apply, lowTarget, highTarget, ← mul_assoc (X - C γ), map_mul, map_mul,
      ← outer_sub_middle_mul]
    ring

@[simp]
theorem ofLow_mk (x : Q[X]) :
    ofLow γ δ D (Ideal.Quotient.mk _ x) = neitherMk γ δ D (algebraMap Q[X] _ x) := rfl

/-! ### The composite onto the crossing -/

/-- The projection from the vertex `Snd`: `x ↦ (δ - β) r x`. -/
def toHighSnd : Snd γ δ D →ₗ[Q[X]] High δ D :=
  descend (algebraMap Q[X] (TwoValued γ δ) D)
    ((Ideal.Quotient.mkₐ Q[X] _).toLinearMap ∘ₗ LinearMap.mulLeft Q[X] (C δ - X) ∘ₗ
      fstCoeff γ δ) fun c => by
    exact mk_eq_zero_of_dvd ⟨-fstCoeff γ δ c, by
      simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply, mul_comm c,
        fstCoeff_algebraMap_mul, highTarget]
      ring⟩

@[simp]
theorem toHighSnd_mk (x : TwoValued γ δ) :
    toHighSnd γ δ D (sndMk γ δ D x) =
      Ideal.Quotient.mk _ ((C δ - X) * fstCoeff γ δ x) := rfl

/-- The projection in degree zero: `x ↦ r ((α - β) x)`. -/
def toLow : Neither γ δ D →ₗ[Q[X]] Low γ δ D :=
  descend ((outer γ δ - middle' γ δ) * algebraMap Q[X] (TwoValued γ δ) D)
    ((Ideal.Quotient.mkₐ Q[X] _).toLinearMap ∘ₗ fstCoeff γ δ ∘ₗ
      LinearMap.mulLeft Q[X] (middle γ δ - outer γ δ)) fun c => by
    exact mk_eq_zero_of_dvd ⟨-fstCoeff γ δ c, by
      have h : (middle γ δ - outer γ δ) *
          (c * ((outer γ δ - middle' γ δ) * algebraMap Q[X] _ D)) =
          algebraMap Q[X] _ (-lowTarget γ δ D) * c := by
        rw [lowTarget, highTarget, ← mul_assoc (X - C γ), map_neg, map_mul,
          ← outer_sub_middle_mul]
        ring
      simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply, h, fstCoeff_algebraMap_mul]
      ring⟩

@[simp]
theorem toLow_mk (x : TwoValued γ δ) :
    toLow γ δ D (neitherMk γ δ D x) =
      Ideal.Quotient.mk _ (fstCoeff γ δ ((middle γ δ - outer γ δ) * x)) := rfl

/-! ### The identities -/

/-- The composite maps back to the identity in degree minus one; the component at the vertex
`Fst` is the identity both ways. -/
theorem toHigh_comp_ofHigh :
    LinearMap.id + toHighSnd γ δ D ∘ₗ ofHighSnd γ δ D = LinearMap.id := by
  refine LinearMap.ext fun x => ?_
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
  rw [LinearMap.add_apply, LinearMap.comp_apply, ofHighSnd_mk, toHighSnd_mk, fstCoeff_algebraMap,
    mul_zero, map_zero, add_zero]

/-- The composite maps back to the identity in degree zero. -/
theorem toLow_comp_ofLow : toLow γ δ D ∘ₗ ofLow γ δ D = LinearMap.id := by
  refine LinearMap.ext fun x => ?_
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
  rw [LinearMap.comp_apply, ofLow_mk, toLow_mk, mul_comm, fstCoeff_algebraMap_mul, outer,
    fstCoeff_middle_sub, mul_one, LinearMap.id_apply]

/-- The projection is a chain map at the vertex `Fst`. -/
theorem toLow_comp_diffFstLow :
    toLow γ δ D ∘ₗ diffFstLow γ δ D = diffHighLow γ δ D := by
  refine LinearMap.ext fun x => ?_
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
  rw [LinearMap.comp_apply, diffFstLow_mk, toLow_mk, diffHighLow_mk, Algebra.smul_def,
    mul_left_comm, fstCoeff_algebraMap_mul, fstCoeff_middle_sub_outer_mul, mul_comm]

/-- The projection is a chain map at the vertex `Snd`. -/
theorem toLow_comp_diffSndLow :
    toLow γ δ D ∘ₗ diffSndLow γ δ D = diffHighLow γ δ D ∘ₗ toHighSnd γ δ D := by
  refine LinearMap.ext fun y => ?_
  obtain ⟨x, rfl⟩ : ∃ x, sndMk γ δ D x = y := Ideal.Quotient.mk_surjective y
  have h : (middle γ δ - outer γ δ) * ((middle' γ δ - outer γ δ) * x) =
      algebraMap Q[X] _ ((X - C γ) * (X - C δ)) * x := by
    rw [← outer_sub_middle_mul]
    ring
  rw [LinearMap.comp_apply, LinearMap.comp_apply, diffSndLow_mk, toLow_mk, toHighSnd_mk,
    diffHighLow_mk, h, fstCoeff_algebraMap_mul]
  congr 1
  ring

/-- The projection kills the image of the vertex with both smaller terms. -/
theorem toHigh_comp_diffBoth :
    diffBothFst δ D + toHighSnd γ δ D ∘ₗ diffBothSnd γ δ D = 0 := by
  refine LinearMap.ext fun x => ?_
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
  rw [LinearMap.add_apply, LinearMap.comp_apply, diffBothFst_mk, diffBothSnd_mk, map_neg,
    toHighSnd_mk, Algebra.smul_def, fstCoeff_algebraMap_mul, fstCoeff_middle_sub, mul_one,
    add_neg_cancel, LinearMap.zero_apply]

end Soergel.Singular.Base
