/-
The map from the open unit disc to the curve of Fargues and Scholze in mixed characteristic.
-/
import Canon.AlgebraicGeometry.FarguesFontaine.Construction
import Canon.Lemmas.ComplementaryLemmas.Untilt.Openness
import Canon.Lemmas.ComplementaryLemmas.Untilt.WittMap
import Canon.Models.TiltPerfCurve.AdicPoint
import Mathlib.FieldTheory.RatFunc.AsPolynomial

/-!
# The open unit disc and the curve in mixed characteristic

Let `E` be the unramified extension of `ℚ_p` with residue field `k₀`, let `R` be the ring of
integral elements of a perfectoid `k₀`-algebra and `ϖ` a pseudo-uniformizer in `R`. The base change
of the curve `𝒴 = Spa W(R) ∖ V([ϖ])` to the completion of `O_E[p^{1/p^∞}]` is perfectoid, and its
tilt is the perfection of the open unit disc `D = {ϖ ≠ 0} ⊆ Spa R⟦t⟧`, with the coordinate `t`
corresponding to `p` (Fargues–Scholze, *Geometrization of the local Langlands correspondence*,
Proposition II.1.1). On the underlying spaces this gives a continuous map from `D` to `𝒴`.

A point `x` of `D` has a perfect valuation ring `κ`, and the image of `x` is the valuation of `W(R)`
that comes from the valuation ring `W(κ) / (p - [t])`. This makes sense for every `k₀`-algebra `R`
of characteristic `p` and every `ϖ` in `R`, and we define the map in this generality.

## Main definitions

* `Canon.Models.TiltPerfCurve.toY`: the map from `D` to `𝒴`.
* `Canon.Models.TiltPerfCurve.constPoint`: the point `t = 0` of the disc over `𝔽₂[X]`.

## Main results

* `Canon.Models.TiltPerfCurve.toY_vle_iff`: at the image of a point the element `p` has the value of
  `t`, and the Teichmüller element of `a` has the value of `a`.
* `Canon.Models.TiltPerfCurve.continuous_toY`: the map is continuous.
* `Canon.Models.TiltPerfCurve.exists_lift`: the image of a point is the restriction of a valuation
  of the Witt vectors of the perfect closure of `R⟦t⟧` at which `p - [t]` is zero.
-/

open TensorProduct WittVector

namespace Canon.Models.TiltPerfCurve

open FarguesFontaine

attribute [local instance] WittVector.algebraOfAlgebra

/-- A ring map carrying `I` into `J` is continuous for the `I`-adic and the `J`-adic topology. -/
theorem continuous_adic {A B : Type*} [CommRing A] [CommRing B] (f : A →+* B) {I : Ideal A}
    {J : Ideal B} (h : I.map f ≤ J) : @Continuous A B I.adicTopology J.adicTopology f := by
  let := I.adicTopology
  let := J.adicTopology
  rw [continuous_iff_continuousAt]
  intro x
  refine ((Ideal.hasBasis_nhds_adic I x).tendsto_iff (Ideal.hasBasis_nhds_adic J (f x))).2
    fun n _ => ⟨n, trivial, ?_⟩
  rintro _ ⟨y, hy, rfl⟩
  have hn : (I ^ n).map f ≤ J ^ n := by
    rw [Ideal.map_pow]
    exact Ideal.pow_right_mono h n
  exact ⟨f y, hn (Ideal.mem_map_of_mem f hy), (map_add f x y).symm⟩

/-- Every set is open for the adic topology of the zero ideal. -/
theorem isOpen_bot_adic {A : Type*} [CommRing A] (s : Set A) :
    @IsOpen A (⊥ : Ideal A).adicTopology s := by
  let := (⊥ : Ideal A).adicTopology
  rw [isOpen_iff_mem_nhds]
  intro x hx
  refine (Ideal.hasBasis_nhds_adic ⊥ x).mem_iff.2 ⟨1, trivial, ?_⟩
  rintro _ ⟨y, hy, rfl⟩
  rw [pow_one] at hy
  change x + y ∈ s
  rwa [(Submodule.mem_bot A).1 hy, add_zero]

/-- A valuative relation continuous for the `J`-adic topology stays continuous for the `I`-adic
topology after restriction along a ring map carrying `I` into `J`. -/
theorem isContinuous_comap {A B : Type*} [CommRing A] [CommRing B] (f : A →+* B) {I : Ideal A}
    {J : Ideal B} (h : I.map f ≤ J) (v : ValuativeRel B)
    (hv : @ValuativeRel.IsContinuous B _ J.adicTopology v) :
    @ValuativeRel.IsContinuous A _ I.adicTopology (v.comap f) := by
  let := I.adicTopology
  let := J.adicTopology
  intro b
  exact (hv (f b)).preimage (continuous_adic f h)

/-- The power series over a ring of characteristic `p` have characteristic `p`. -/
theorem charP_powerSeries {p : ℕ} {R : Type*} [CommRing R] [CharP R p] :
    CharP (PowerSeries R) p :=
  charP_of_injective_ringHom (f := PowerSeries.C) (fun _ _ h => PowerSeries.C_injective h) p

attribute [local instance] charP_powerSeries

section Map

variable {p : ℕ} [Fact p.Prime] {k₀ : Type} [Field k₀] {R : Type} [CommRing R] [Algebra k₀ R]
  [CharP R p] {ϖ : R}

/-- The open unit disc `D = {ϖ ≠ 0}` in the adic spectrum of `R⟦t⟧`. -/
abbrev Disc (ϖ : R) : Type :=
  SpaLocus (Ideal.span {PowerSeries.X, PowerSeries.C ϖ}) (PowerSeries.C ϖ)

/-- The map of the power series to the perfect valuation ring of a point of the disc. -/
noncomputable abbrev discValue (x : Disc ϖ) : PowerSeries R →+* pointRing p x.1 :=
  toPointRing p x.2.2.1

/-- The coordinate `t` lies in the ideal of definition. -/
theorem X_mem (ϖ : R) : PowerSeries.X ∈ Ideal.span {PowerSeries.X, PowerSeries.C ϖ} :=
  Ideal.subset_span (Set.mem_insert _ _)

/-- The valuation of the Witt vectors of the perfect valuation ring of a point of the disc at which
`p` and `[t]` are equal. -/
@[instance_reducible]
noncomputable def discRel (x : Disc ϖ) : ValuativeRel (WittVector p (pointRing p x.1)) :=
  untiltRel p x.2.2.1 x.2.1 (X_mem ϖ)

/-- The map of `W(R)` to the Witt vectors of the perfect valuation ring of a point of the disc. -/
noncomputable abbrev discWitt (k₀ : Type) [Field k₀] [Algebra k₀ R] (x : Disc ϖ) :
    RamifiedWittVector p k₀ (WittVector p k₀) (p : WittVector p k₀) R →+*
      WittVector p (pointRing p x.1) :=
  ComplementaryLemmas.Untilt.wittMap k₀ ((discValue x).comp PowerSeries.C)

/-- The map from the open unit disc `D = {ϖ ≠ 0} ⊆ Spa R⟦t⟧` to the curve `𝒴 = Spa W(R) ∖ V([ϖ])` in
mixed characteristic, with the coordinate `t` corresponding to `p`: the image of a point with
perfect valuation ring `κ` is the valuation of `W(R)` that comes from the valuation ring `W(κ) / (p
- [t])`. -/
noncomputable def toY (x : Disc ϖ) : YOverOE p k₀ (WittVector p k₀) (p : WittVector p k₀) R ϖ :=
  ⟨(discRel x).comap (discWitt k₀ x), isContinuous_comap_untiltRel p x.2.2.1 x.2.1 (X_mem ϖ) _
      (Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
      (ComplementaryLemmas.Untilt.wittMap_uniformizer k₀ _)
      (ComplementaryLemmas.Untilt.wittMap_teichmuller k₀ _ ϖ),
    fun a => ⟨discWitt k₀ x a, by
      rw [(discWitt k₀ x).map_one, one_mul, sub_self]
      exact dvd_zero _⟩, by
      change ¬(discRel x).vle (discWitt k₀ x _) (discWitt k₀ x 0)
      rw [(discWitt k₀ x).map_zero, ComplementaryLemmas.Untilt.wittMap_teichmuller]
      exact mt (untiltRel_vle_zero_iff p x.2.2.1 x.2.1 (X_mem ϖ) _).1 x.2.2.2⟩

/-- At the image of a point of the disc the element `p` has the value of `t`, and the Teichmüller
element of `a` has the value of `a`. -/
theorem toY_vle_iff (x : Disc ϖ) (a b : R) (i j : ℕ) :
    (toY (k₀ := k₀) x).1.vle (p ^ i * RamifiedWittVector.teichmuller p k₀ (WittVector p k₀)
        (p : WittVector p k₀) R a) (p ^ j * RamifiedWittVector.teichmuller p k₀ (WittVector p k₀)
        (p : WittVector p k₀) R b) ↔
      x.1.vle (PowerSeries.X ^ i * PowerSeries.C a) (PowerSeries.X ^ j * PowerSeries.C b) := by
  change (discRel x).vle (discWitt k₀ x _) (discWitt k₀ x _) ↔ _
  rw [ComplementaryLemmas.Untilt.wittMap_pow_mul_teichmuller,
    ComplementaryLemmas.Untilt.wittMap_pow_mul_teichmuller]
  exact untiltRel_vle_iff p x.2.2.1 x.2.1 (X_mem ϖ) _ _ i j

/-- The uniformizer `p` vanishes at the image of a point of the disc exactly when `t` vanishes at
the point. -/
theorem toY_uniformizer_vle_zero_iff (x : Disc ϖ) :
    (toY (k₀ := k₀) x).1.vle (algebraMap (WittVector p k₀ ⊗[WittVector p k₀] WittVector p R) _
      ((p : WittVector p k₀) ⊗ₜ 1)) 0 ↔ x.1.vle PowerSeries.X 0 := by
  change (discRel x).vle (discWitt k₀ x _) (discWitt k₀ x 0) ↔ _
  rw [(discWitt k₀ x).map_zero, ComplementaryLemmas.Untilt.wittMap_uniformizer]
  exact untiltRel_natCast_vle_zero_iff p x.2.2.1 x.2.1 (X_mem ϖ)

/-- The points of the disc at which `b` is nonzero and divides `a` in the valuation ring form an
open set. -/
theorem isOpen_discValue_dvd (a b : PowerSeries R) :
    IsOpen {x : Disc ϖ | discValue x b ∣ discValue x a ∧ discValue x b ≠ 0} := by
  have h : {x : Disc ϖ | discValue x b ∣ discValue x a ∧ discValue x b ≠ 0} =
      {x | x.1.vle a b ∧ ¬x.1.vle b 0} := Set.ext fun x =>
    and_congr (toPointRing_dvd_iff p x.2.2.1) (not_congr (toPointRing_eq_zero_iff p x.2.2.1))
  rw [h]
  exact TopologicalSpace.isOpen_generateFrom_of_mem (Set.mem_range_self (a, b))

/-- The map from the disc to the curve is continuous. -/
theorem continuous_toY :
    Continuous (toY : Disc ϖ → YOverOE p k₀ (WittVector p k₀) (p : WittVector p k₀) R ϖ) := by
  refine continuous_generateFrom_iff.2 ?_
  rintro _ ⟨⟨F, G⟩, rfl⟩
  refine (congrArg IsOpen (Set.ext fun x => ?_)).mpr
    (ComplementaryLemmas.Untilt.isOpen_setOf_vle (isOpen_discValue_dvd (p := p) (ϖ := ϖ))
      (fun x => not_isUnit_toPointRing p x.2.2.1 x.2.1 (X_mem ϖ))
      (fun x => eq_zero_of_forall_pow_dvd p x.2.2.1 x.2.1 (X_mem ϖ)) k₀ PowerSeries.C F G)
  change _ ∧ ¬(discRel x).vle (discWitt k₀ x G) (discWitt k₀ x 0) ↔ _
  rw [(discWitt k₀ x).map_zero]
  exact Iff.rfl

/-- The image of a point `x` of the disc is the restriction of a valuation of the Witt vectors of
the perfect closure of `R⟦t⟧` at which `p` and `[t]` are equal and the Teichmüller elements have the
values of the point `x`. -/
theorem exists_lift (x : Disc ϖ) :
    ∃ z : ValuativeRel (WittVector p (PerfectClosure (PowerSeries R) p)),
      z.vle (ComplementaryLemmas.Untilt.xi p (PerfectClosure.of _ p PowerSeries.X)) 0 ∧
      (∀ a b, z.vle (WittVector.teichmuller p (PerfectClosure.of _ p a))
        (WittVector.teichmuller p (PerfectClosure.of _ p b)) ↔ x.1.vle a b) ∧
      (toY (k₀ := k₀) x).1 = z.comap (ComplementaryLemmas.Untilt.wittMap k₀
        ((PerfectClosure.of (PowerSeries R) p).comp PowerSeries.C)) := by
  obtain ⟨z, hz, h, hf⟩ := exists_comap_wittMap_eq p x.2.2.1 x.2.1 (X_mem ϖ)
  exact ⟨z, hz, h, hf k₀ PowerSeries.C⟩

end Map

/-- The `X`-adic valuation of the constant coefficient, `f ↦ |f(0)|_X` on `𝔽₂[X]⟦t⟧`. -/
@[instance_reducible]
noncomputable def constVal : ValuativeRel (PowerSeries (Polynomial (ZMod 2))) :=
  (ValuativeRel.ofValuation (Polynomial.idealX (ZMod 2)).intValuation).comap
    PowerSeries.constantCoeff

/-- The constant coefficient carries `(t, X)ⁿ` into `(X)ⁿ`. -/
theorem constantCoeff_mem_pow {c : PowerSeries (Polynomial (ZMod 2))} {n : ℕ}
    (hc : c ∈ Ideal.span {PowerSeries.X, PowerSeries.C (Polynomial.X : Polynomial (ZMod 2))} ^ n) :
    PowerSeries.constantCoeff c ∈ (Polynomial.idealX (ZMod 2)).asIdeal ^ n := by
  have h : (Ideal.span {PowerSeries.X, PowerSeries.C (Polynomial.X : Polynomial (ZMod 2))}).map
      PowerSeries.constantCoeff ≤ (Polynomial.idealX (ZMod 2)).asIdeal := by
    rw [Ideal.map_span, Set.image_pair, PowerSeries.constantCoeff_X, PowerSeries.constantCoeff_C,
      Polynomial.idealX_span, Ideal.span_le]
    rintro _ (rfl | rfl)
    · exact zero_mem _
    · exact Ideal.subset_span rfl
  have hn := Ideal.pow_right_mono h n
  rw [← Ideal.map_pow] at hn
  exact hn (Ideal.mem_map_of_mem _ hc)

/-- The point `f ↦ |f(0)|_X` of `D`. -/
noncomputable def constPoint :
    SpaLocus (Ideal.span {PowerSeries.X, PowerSeries.C (Polynomial.X : Polynomial (ZMod 2))})
      (PowerSeries.C (Polynomial.X : Polynomial (ZMod 2))) :=
  ⟨constVal, fun b => by
    let := (Ideal.span {PowerSeries.X,
      PowerSeries.C (Polynomial.X : Polynomial (ZMod 2))}).adicTopology
    set v := (Polynomial.idealX (ZMod 2)).intValuation
    change IsOpen {a | ¬ v (PowerSeries.constantCoeff b) ≤ v (PowerSeries.constantCoeff a)}
    rw [isOpen_iff_mem_nhds]
    intro a ha
    simp only [not_le, Set.mem_ofPred_eq] at ha
    have hb : v (PowerSeries.constantCoeff b) ≠ 0 := ne_zero_of_lt ha
    obtain ⟨n, hn⟩ : ∃ n : ℕ, WithZero.exp (-(n : ℤ)) < v (PowerSeries.constantCoeff b) := by
      refine ⟨(1 - WithZero.log (v (PowerSeries.constantCoeff b))).toNat, ?_⟩
      conv_rhs => rw [← WithZero.exp_log hb]
      rw [WithZero.exp_lt_exp]
      omega
    refine (Ideal.hasBasis_nhds_adic _ a).mem_iff.2 ⟨n, trivial, ?_⟩
    rintro _ ⟨c, hc, rfl⟩
    have hc' := ((Polynomial.idealX (ZMod 2)).intValuation_le_pow_iff_mem _ n).2
      (constantCoeff_mem_pow hc)
    simp only [not_le, Set.mem_ofPred_eq, map_add]
    exact lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt ha (lt_of_le_of_lt hc' hn)),
  fun a => by
    change (Polynomial.idealX (ZMod 2)).intValuation (PowerSeries.constantCoeff a) ≤
      (Polynomial.idealX (ZMod 2)).intValuation (PowerSeries.constantCoeff 1)
    rw [map_one, Valuation.map_one]
    exact (Polynomial.idealX (ZMod 2)).intValuation_le_one _,
  by
    change ¬ (Polynomial.idealX (ZMod 2)).intValuation (PowerSeries.constantCoeff _) ≤
      (Polynomial.idealX (ZMod 2)).intValuation (PowerSeries.constantCoeff 0)
    rw [map_zero, Valuation.map_zero, PowerSeries.constantCoeff_C, le_zero_iff]
    exact (Polynomial.idealX (ZMod 2)).intValuation_ne_zero _ Polynomial.X_ne_zero⟩

/-- The coordinate `t` vanishes at the point `constPoint`. -/
theorem constPoint_vle_X_zero : constPoint.1.vle PowerSeries.X 0 := by
  change (Polynomial.idealX (ZMod 2)).intValuation (PowerSeries.constantCoeff _) ≤
    (Polynomial.idealX (ZMod 2)).intValuation (PowerSeries.constantCoeff 0)
  rw [PowerSeries.constantCoeff_X, map_zero]
  exact zero_le

end Canon.Models.TiltPerfCurve
