import Canon.Lemmas.SatakeTheory.CoarseFunctor.Higgs.SimpleRoots

/-!
# Forms on arcs in a Lie algebra

A tangent vector of a group with values in an algebra is a combination of tangent vectors over the
field.  So a linear form on the arcs in the Lie algebra that kills deep arcs is determined by its
values on the multiples of tangent vectors over the field by powers of the coordinate.

This is applied to a form on the loops whose values on the arcs are those of a function of the
constant term.  If the form vanishes on a large parabolic subalgebra and the function on a Borel
subalgebra, then the function vanishes on the root vectors of the negative of some simple root.

## Main results

* `HopfAlgebra.exists_eq_sum_tangentBaseChange`: tangent vectors with values in an algebra.
* `SatakeTheory.CoarseFunctor.apply_arc_eq_zero`: forms on arcs.
* `SatakeTheory.CoarseFunctor.exists_simpleRoot_forall_value_eq_zero`: values at constant terms.
-/

noncomputable section

universe u

open HopfAlgebra
open scoped PowerSeries LaurentSeries

namespace HopfAlgebra

variable {k H R : Type*} [Field k] [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  [CommRing R] [Algebra k R]

/-- **Tangent vectors come from the ground field**: those with values in an algebra are combinations
of tangent vectors over the field that vanish where they do. -/
theorem exists_eq_sum_tangentBaseChange (v : tangentSpace k H R) :
    ∃ (n : ℕ) (r : Fin n → LinearMap.range v.1) (e : Fin n → tangentSpace k H k),
      v = ∑ i, (r i : R) • tangentBaseChange (Algebra.ofId k R) (e i) ∧
        ∀ a, v.1 a = 0 → ∀ i, (e i).1 a = 0 := by
  have hv (a b : H) : v.1 (a * b) = Coalgebra.counit (R := k) a • v.1 b +
      Coalgebra.counit (R := k) b • v.1 a := by
    rw [v.2 a b, Algebra.smul_def, Algebra.smul_def, mul_comm (v.1 a)]
  obtain ⟨S, hS⟩ := Algebra.FiniteType.out (R := k) (A := H)
  have hU : LinearMap.range v.1 ≤ Submodule.span k (v.1 '' S) := by
    rintro _ ⟨a, rfl⟩
    induction hS.ge (Algebra.mem_top (x := a)) using Algebra.adjoin_induction with
    | mem x hx => exact Submodule.subset_span ⟨x, hx, rfl⟩
    | algebraMap r =>
      rw [Algebra.algebraMap_eq_smul_one, map_smul, tangentSpace_apply_one, smul_zero]
      exact zero_mem _
    | add x y _ _ hx hy => exact (map_add v.1 x y).symm ▸ add_mem hx hy
    | mul x y _ _ hx hy =>
      exact (hv x y).symm ▸ add_mem (Submodule.smul_mem _ _ hy) (Submodule.smul_mem _ _ hx)
  have : Module.Finite k (Submodule.span k (v.1 '' S)) :=
    .span_of_finite k (S.finite_toSet.image _)
  have : Module.Finite k (LinearMap.range v.1) := Submodule.finiteDimensional_of_le hU
  let b := Module.finBasis k (LinearMap.range v.1)
  refine ⟨_, b, fun i => ⟨b.coord i ∘ₗ v.1.rangeRestrict, fun x y => ?_⟩,
    Subtype.ext (LinearMap.ext fun a => ?_), fun a ha i => ?_⟩
  · have h : v.1.rangeRestrict (x * y) = Coalgebra.counit (R := k) x • v.1.rangeRestrict y +
        Coalgebra.counit (R := k) y • v.1.rangeRestrict x := Subtype.ext (hv x y)
    rw [LinearMap.comp_apply, h, map_add, map_smul, map_smul, LinearMap.comp_apply,
      LinearMap.comp_apply, smul_eq_mul, smul_eq_mul, Algebra.algebraMap_self, RingHom.id_apply,
      RingHom.id_apply, mul_comm (b.coord i _)]
  · have h := congrArg Subtype.val (b.sum_repr (v.1.rangeRestrict a))
    rw [AddSubmonoidClass.coe_finsetSum] at h
    refine h.symm.trans ?_
    simp [tangentBaseChange, Algebra.ofId_apply, Algebra.smul_def, mul_comm]
  · have h : v.1.rangeRestrict a = 0 := Subtype.ext ha
    exact (congrArg (b.coord i) h).trans (map_zero _)

end HopfAlgebra

namespace SatakeTheory.CoarseFunctor

section Arcs

variable {k H F : Type*} [Field k] [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H] [Field F]
  [Algebra k F] {T : tangentSpace k H F⟦X⟧ →+ F}
  (hT : ∀ (a : F) w, T (PowerSeries.C a • w) = a * T w) {n : ℕ}
  (hn : ∀ w : tangentSpace k H F⟦X⟧, (∀ a, PowerSeries.X ^ n ∣ w.1 a) → T w = 0)

include hT hn

omit [Algebra.FiniteType k H] in
/-- A form on arcs that kills deep arcs kills the multiples of a tangent vector by power series if
it kills those by powers of the coordinate. -/
theorem apply_smul_eq_zero {i : ℕ} {e : tangentSpace k H F⟦X⟧}
    (h : ∀ j ≥ i, T ((PowerSeries.X : F⟦X⟧) ^ j • e) = 0) (f : F⟦X⟧) :
    T ((PowerSeries.X ^ i * f) • e) = 0 := by
  have key (m : ℕ) : ∀ j ≥ i, n ≤ j + m → ∀ f : F⟦X⟧, T ((PowerSeries.X ^ j * f) • e) = 0 := by
    induction m with
    | zero =>
      exact fun j _ hj f => hn _ fun a =>
        ((pow_dvd_pow _ hj).trans (dvd_mul_right _ _)).trans (dvd_mul_right _ _)
    | succ m ih =>
      intro j hj hm f
      have hf : PowerSeries.X ^ j * f =
          PowerSeries.C (PowerSeries.constantCoeff f) * PowerSeries.X ^ j +
            PowerSeries.X ^ (j + 1) * PowerSeries.mk fun p => PowerSeries.coeff (p + 1) f := by
        conv_lhs => rw [PowerSeries.eq_X_mul_shift_add_const f]
        ring
      rw [hf, add_smul, map_add, mul_smul, hT, h j hj, mul_zero, zero_add]
      exact ih _ (by omega) (by omega) _
  exact key n i le_rfl (by omega) f

/-- **Forms on arcs** that kill deep arcs. -/
theorem apply_arc_eq_zero {J : Set H}
    (h : ∀ (i : ℕ) (e : tangentSpace k H k), (i = 0 → ∀ a ∈ J, e.1 a = 0) →
      T ((PowerSeries.X : F⟦X⟧) ^ i • tangentBaseChange (Algebra.ofId k F⟦X⟧) e) = 0)
    {w : tangentSpace k H F⟦X⟧} (hw : ∀ a ∈ J, PowerSeries.constantCoeff (w.1 a) = 0) :
    T w = 0 := by
  let ε : F⟦X⟧ →ₐ[k] F := { PowerSeries.constantCoeff with
    commutes' := fun c => PowerSeries.constantCoeff_C _ }
  let ι : F →ₐ[k] F⟦X⟧ := IsScalarTower.toAlgHom k F F⟦X⟧
  let w₀ := tangentBaseChange ε w
  have h₁ : T (tangentBaseChange ι w₀) = 0 := by
    obtain ⟨m, r, e, hr, he⟩ := exists_eq_sum_tangentBaseChange w₀
    have hι : tangentBaseChange ι w₀ = ∑ i, PowerSeries.C (r i : F) •
        (PowerSeries.X : F⟦X⟧) ^ 0 • tangentBaseChange (Algebra.ofId k F⟦X⟧) (e i) := by
      refine Subtype.ext (LinearMap.ext fun a => ?_)
      have h₀ := congrArg (fun v : tangentSpace k H F => ι (v.1 a)) hr
      exact h₀.trans (by
        simp [tangentBaseChange, Algebra.ofId_apply, ι, PowerSeries.algebraMap_apply])
    rw [hι, map_sum]
    exact Finset.sum_eq_zero fun i _ => by
      rw [hT, h 0 (e i) fun _ a ha => he a (hw a ha) i, mul_zero]
  have h₂ : T (w - tangentBaseChange ι w₀) = 0 := by
    obtain ⟨m, r, e, hr, -⟩ := exists_eq_sum_tangentBaseChange (w - tangentBaseChange ι w₀)
    rw [hr, map_sum]
    refine Finset.sum_eq_zero fun i _ => ?_
    obtain ⟨a, ha⟩ := (r i).2
    obtain ⟨f, hf⟩ : PowerSeries.X ∣ (r i : F⟦X⟧) := by
      rw [PowerSeries.X_dvd_iff, ← ha]
      exact (map_sub PowerSeries.constantCoeff _ _).trans
        (sub_eq_zero.2 (PowerSeries.constantCoeff_C _).symm)
    rw [hf, ← pow_one PowerSeries.X]
    exact apply_smul_eq_zero hT hn (fun j hj => h j (e i) fun h => by omega) f
  exact ((sub_eq_zero.1 ((T.map_sub _ _).symm.trans h₂))).trans h₁

end Arcs

/-- Multiples of tangent vectors over the field by powers of the coordinate, over a larger field. -/
theorem tangentBaseChange_mapCoeff_smul {k H K F : Type u} [Field k] [CommRing H] [HopfAlgebra k H]
    [CommRing K] [Algebra k K] [CommRing F] [Algebra k F] (j : K →ₐ[k] F) (i : ℕ)
    (e : tangentSpace k H k) :
    tangentBaseChange (LaurentSeries.mapCoeffAlgHom j)
      (tangentBaseChange (LaurentSeries.ofPowerSeriesAlgHom k K)
        ((PowerSeries.X : K⟦X⟧) ^ i • tangentBaseChange (Algebra.ofId k K⟦X⟧) e)) =
      tangentBaseChange (LaurentSeries.ofPowerSeriesAlgHom k F)
        ((PowerSeries.X : F⟦X⟧) ^ i • tangentBaseChange (Algebra.ofId k F⟦X⟧) e) := by
  have hX : LaurentSeries.mapCoeffAlgHom j (LaurentSeries.ofPowerSeriesAlgHom k K PowerSeries.X) =
      LaurentSeries.ofPowerSeriesAlgHom k F PowerSeries.X := by
    have h₀ {R : Type u} [CommRing R] [Algebra k R] :
        LaurentSeries.ofPowerSeriesAlgHom k R PowerSeries.X = HahnSeries.single 1 1 :=
      HahnSeries.ofPowerSeries_X
    rw [h₀, h₀]
    ext i
    rw [LaurentSeries.coeff_mapCoeffAlgHom, HahnSeries.coeff_single, HahnSeries.coeff_single]
    split_ifs <;> simp
  rw [tangentBaseChange_smul, tangentBaseChange_smul, tangentBaseChange_smul, map_pow, map_pow,
    map_pow, hX]
  exact congrArg (fun f : k →ₐ[k] F⸨X⸩ => _ • tangentBaseChange f e) (Subsingleton.elim
    ((LaurentSeries.mapCoeffAlgHom j).comp ((LaurentSeries.ofPowerSeriesAlgHom k K).comp
      (Algebra.ofId k K⟦X⟧)))
    ((LaurentSeries.ofPowerSeriesAlgHom k F).comp (Algebra.ofId k F⟦X⟧)))

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] {X : Type u}
  [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X] (P : BorelTorus k H X) {H' : Type u}
  [CommRing H'] [HopfAlgebra k H'] {π : H →ₐc[k] H'} {K F : Type u} [CommRing K] [Algebra k K]
  [Field F] [Algebra k F] [IsAlgClosed F]

/-- **Forms on a loop algebra with values at constant terms**: let the values on the arcs be those
of a function of the constant term that vanishes on a Borel subalgebra.  If the form vanishes on a
translate of the loops of a parabolic subgroup which is not a Borel subgroup, then the function
vanishes on the root vectors of the negative of some simple root. -/
theorem exists_simpleRoot_forall_value_eq_zero (hH : IsReductive k H) (hπ : IsParabolic π)
    (hπ' : ¬ Group.IsSolvable (Points k H' k)) {j : K →ₐ[k] F} (hj : Function.Injective j)
    {R : tangentSpace k H F⸨X⸩ →+ F} (hR : ∀ (c : F) v, R (algebraMap F F⸨X⸩ c • v) = c * R v)
    {n : ℕ} (hn : ∀ v : tangentSpace k H F⟦X⟧, (∀ a, PowerSeries.X ^ n ∣ v.1 a) →
      R (tangentBaseChange (LaurentSeries.ofPowerSeriesAlgHom k F) v) = 0) (g : Points k H F⸨X⸩)
    (hg : ∀ (w : tangentSpace k H F⸨X⸩) (v : tangentSpace k H' F⸨X⸩), (∀ a, w.1 a = v.1 (π a)) →
      R (tangentAdjoint g w) = 0) {V : tangentSpace k H K → K}
    (hV : ∀ (w : tangentSpace k H K⟦X⟧) (v : tangentSpace k H K),
      (∀ a, v.1 a = PowerSeries.constantCoeff (w.1 a)) →
        j (V v) = R (tangentBaseChange (LaurentSeries.mapCoeffAlgHom j)
          (tangentBaseChange (LaurentSeries.ofPowerSeriesAlgHom k K) w)))
    (hB : ∀ v, (∀ a ∈ P.borel, v.1 a = 0) → V v = 0) :
    ∃ α ∈ P.simpleRoots, ∀ v : tangentSpace k H K, ∀ e ∈ P.weightSpace (-α),
      (∀ a, v.1 a = algebraMap k K (PointDerivation.toForm k H e a)) → V v = 0 := by
  let T : tangentSpace k H F⟦X⟧ →+ F := .mk' (fun w => R (tangentBaseChange
    (LaurentSeries.ofPowerSeriesAlgHom k F) w)) fun v w => by rw [tangentBaseChange_add, map_add]
  have hT (a : F) (w) : T (PowerSeries.C a • w) = a * T w := by
    refine (congrArg R ?_).trans (hR a _)
    rw [tangentBaseChange_smul]
    exact congrArg (· • _) (HahnSeries.algebraMap_apply' ℤ (R := F) a).symm
  let ε : K⟦X⟧ →ₐ[k] K :=
    { PowerSeries.constantCoeff with commutes' := fun c => PowerSeries.constantCoeff_C _ }
  have hI (i : ℕ) (e : tangentSpace k H k) (he : i = 0 → ∀ a ∈ P.borel, e.1 a = 0) :
      T ((PowerSeries.X : F⟦X⟧) ^ i • tangentBaseChange (Algebra.ofId k F⟦X⟧) e) = 0 := by
    refine (congrArg R (tangentBaseChange_mapCoeff_smul j i e).symm).trans
      ((hV _ (tangentBaseChange ε _) fun _ => rfl).symm.trans
        ((congrArg j (hB _ fun a ha => ?_)).trans (map_zero j)))
    change PowerSeries.constantCoeff (PowerSeries.X ^ i * algebraMap k K⟦X⟧ (e.1 a)) = 0
    obtain rfl | hi := eq_or_ne i 0
    · rw [he rfl a ha, map_zero, mul_zero, map_zero]
    · rw [map_mul, map_pow, PowerSeries.constantCoeff_X, zero_pow hi, zero_mul]
  obtain ⟨α, hα, h⟩ := exists_simpleRoot_forall_eq_zero P hH hπ hπ' hR
    (fun w hw => apply_arc_eq_zero hT hn hI hw) g hg
  refine ⟨α, hα, fun v e he hv => hj ((hV (tangentBaseChange (Algebra.ofId k K⟦X⟧)
    ⟨PointDerivation.toForm k H e, PointDerivation.toForm_mul e⟩) v fun a => (hv a).trans
      (PowerSeries.constantCoeff_C _).symm).trans ((h _ e he fun a => ?_).trans (map_zero j).symm))⟩
  exact ((LaurentSeries.mapCoeffAlgHom j).comp ((LaurentSeries.ofPowerSeriesAlgHom k K).comp
    (Algebra.ofId k K⟦X⟧))).commutes _

end SatakeTheory.CoarseFunctor

end
