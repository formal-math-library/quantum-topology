import Canon.Bridge.Proofs.Braid.Group
import Canon.Bridge.Proofs.KZ.Phi
import Canon.Lemmas.Links3.Proofs.StrandChord.HorizontalSeries
import Canon.Other.Proofs.Lemmas.FiniteType.BraidUniversal.Representation
import Canon.Other.Proofs.Lemmas.FiniteType.KZ.DrinfeldSeries
import Canon.StrandChord.KohnoDrinfeld

/-!
# The Kohno–Drinfeld representation of the braid groups

A series that is a Drinfeld associator gives a homomorphism from the braid group to the pairs of an
invertible series of horizontal chords and a permutation of the strands.  For the
Knizhnik–Zamolodchikov series this is the official Kohno–Drinfeld representation, which has its
values in the crossed product of the completed algebra of horizontal chord diagrams with the
symmetric group: the crossings have the same values there.

## Main results

* `Published3.Links.HorizontalSeries.toCompleted_ofSeries_onThreeStrands`: the series is the
  official associator.
* `Published3.Links.HorizontalSeries.ofSeries_crossing`: the values of a crossing agree.
* `Published3.Links.HorizontalSeries.kohnoDrinfeldRep_eq`: the representations agree.
-/

open StrandChord Canon.FiniteType Canon.FiniteType.StrandBlocks

noncomputable section

namespace Published3.Links.HorizontalSeries

variable {m : ℕ}

/-- The homomorphism of series commutes with the exponential. -/
theorem ofSeries_exp {R : Type*} [CommRing R] [Algebra ℚ R]
    (x : Canon.gradedCompletion (Canon.HorizontalChordAlgebra.degree R m))
    (hx : Canon.GradedCompletion.component 0 x = 0) :
    ofSeries R m (Canon.GradedCompletion.exp x hx) = GradedCompletion.exp (ofSeries R m x) := by
  refine GradedCompletion.ext fun k => ?_
  rw [component_ofSeries, Canon.GradedCompletion.exp, Canon.GradedCompletion.component_evalSeries,
    map_sum]
  refine Eq.trans (Finset.sum_congr rfl fun j _ => ?_) (PowerSeries.coeff_mk k fun d =>
    ∑ n ∈ Finset.range (d + 1), algebraMap ℚ R ((n.factorial : ℚ)⁻¹) •
      PowerSeries.coeff d ((ofSeries R m x : PowerSeries (ChordAlgebra R (Fin m))) ^ n)).symm
  rw [map_smul, ← component_ofSeries, map_pow, PowerSeries.coeff_exp, one_div]
  rfl

/-- In the algebra of all chord diagrams the homomorphism of series commutes with the operations on
strands. -/
theorem toCompleted_ofSeries_strandMapSeries {R : Type*} [CommRing R] {n : ℕ}
    (f : Fin n → Option (Fin m))
    (x : Canon.gradedCompletion (Canon.HorizontalChordAlgebra.degree R m)) :
    CompletedHorizontalAlgebra.toCompleted R (Fin n)
        (ofSeries R n (Canon.HorizontalChordAlgebra.strandMapSeries f x)) =
      CompletedChordAlgebra.pull R f
        (CompletedHorizontalAlgebra.toCompleted R (Fin m) (ofSeries R m x)) := by
  refine GradedCompletion.ext fun k => ?_
  rw [CompletedHorizontalAlgebra.component_toCompleted, component_ofSeries,
    Canon.HorizontalChordAlgebra.strandMapSeries, Canon.GradedCompletion.component_map,
    toChords_strandMap, CompletedChordAlgebra.pull, GradedCompletion.component_map,
    CompletedHorizontalAlgebra.component_toCompleted, component_ofSeries]

/-- The Knizhnik–Zamolodchikov series on three strands is the official associator. -/
theorem toCompleted_ofSeries_onThreeStrands :
    CompletedHorizontalAlgebra.toCompleted ℂ (Fin 3) (ofSeries ℂ 3 (onThreeStrands kzSeries)) =
      StrandChord.kzAssociator := by
  refine GradedCompletion.ext fun k => ?_
  set c := (2 * (Real.pi : ℂ) * Complex.I)⁻¹ with hc
  have h := Bridge.KZ.coeff_eval_phi (c • ChordAlgebra.of ℂ (Fin 3) (Diagram.chord 0 1))
    (c • ChordAlgebra.of ℂ (Fin 3) (Diagram.chord 1 2)) k
  rw [CompletedHorizontalAlgebra.component_toCompleted, component_ofSeries,
    component_onThreeStrands, StrandChord.kzAssociator, CompletedChordAlgebra.evalChords,
    GradedCompletion.component_map]
  refine Eq.trans ?_ h.symm
  rw [kzSeries, Canon.FreeSeries.ofCoeff, Canon.GradedCompletion.component_mk, map_sum, map_sum]
  refine Finset.sum_congr rfl fun f _ => ?_
  have hF : (toChords ℂ 3).comp (FreeAlgebra.lift ℂ ![Canon.chord 0 1, Canon.chord 1 2]) =
      FreeAlgebra.lift ℂ ![ChordAlgebra.of ℂ (Fin 3) (Diagram.chord 0 1),
        ChordAlgebra.of ℂ (Fin 3) (Diagram.chord 1 2)] := by
    refine FreeAlgebra.hom_ext (funext fun j => ?_)
    fin_cases j <;> simp [chordClass_of_ne]
  have hv : ∀ j : Fin 2, ![c • ChordAlgebra.of ℂ (Fin 3) (Diagram.chord 0 1),
      c • ChordAlgebra.of ℂ (Fin 3) (Diagram.chord 1 2)] j =
        c • ![ChordAlgebra.of ℂ (Fin 3) (Diagram.chord 0 1),
          ChordAlgebra.of ℂ (Fin 3) (Diagram.chord 1 2)] j := fun j => by
    fin_cases j <;> rfl
  have hs : ∀ l : List (ChordAlgebra ℂ (Fin 3)),
      (l.map fun a => c • a).prod = c ^ l.length • l.prod := fun l => by
    induction l with
    | nil => simp
    | cons a l ih => simp [ih, pow_succ', smul_smul, mul_comm]
  have hl := hs (List.ofFn fun i => ![ChordAlgebra.of ℂ (Fin 3) (Diagram.chord 0 1),
    ChordAlgebra.of ℂ (Fin 3) (Diagram.chord 1 2)] (f i))
  rw [List.map_ofFn, List.length_ofFn] at hl
  simp only [hv]
  refine Eq.trans ?_ (congrArg (Canon.FiniteType.KZ.coeff (List.ofFn f) • ·) hl.symm)
  rw [map_smul, map_smul, ← AlgHom.comp_apply, hF, Canon.FreeSeries.wordProd, map_list_prod,
    List.map_map, List.map_ofFn, List.length_ofFn, smul_smul, hc, inv_pow, ← div_eq_mul_inv]
  simp [Function.comp_def]

/-- The homomorphism of series commutes with the renumbering of the strands. -/
theorem ofSeries_relabel {R : Type*} [CommRing R] (s : Equiv.Perm (Fin m))
    (x : Canon.gradedCompletion (Canon.HorizontalChordAlgebra.degree R m)) :
    ofSeries R m (relabel s x) = s • ofSeries R m x := by
  refine CompletedHorizontalAlgebra.toCompleted_injective R (Fin m) ?_
  rw [CompletedHorizontalAlgebra.toCompleted_smul, relabel, toCompleted_ofSeries_strandMapSeries]
  rfl

/-- The associator that holds the strands before a crossing in one block. -/
theorem ofSeries_assoc (i : Fin (m - 1)) :
    ofSeries ℂ m (assoc (Finset.Iio (Canon.BraidGroup.left i)) {Canon.BraidGroup.left i}
      {Canon.BraidGroup.right i} kzSeries) = KohnoDrinfeld.phiAt m i := by
  refine CompletedHorizontalAlgebra.toCompleted_injective ℂ (Fin m) ?_
  rw [KohnoDrinfeld.toCompleted_phiAt, assoc, toCompleted_ofSeries_strandMapSeries,
    toCompleted_ofSeries_onThreeStrands]
  congr 2
  funext a
  simp only [blockMap, BraidRep.cab, Finset.mem_Iio, Finset.mem_singleton, Fin.lt_def, Fin.ext_iff]
  rfl

/-- The half-twist of the two strands of a crossing. -/
theorem ofSeries_halfBraid (i : Fin (m - 1)) :
    ofSeries ℂ m (halfBraid {Canon.BraidGroup.left i} {Canon.BraidGroup.right i} 1) =
      GradedCompletion.exp ((2 : ℂ)⁻¹ • GradedCompletion.ofHomogeneous
        (ChordAlgebra.horizontalPart ℂ (Fin m)) 1 (KohnoDrinfeld.chord m i)) := by
  have h2 : algebraMap ℚ ℂ (1 / 2) = (2 : ℂ)⁻¹ := by simp
  rw [halfBraid, expHalf, ofSeries_exp]
  congr 1
  refine GradedCompletion.ext fun k => ?_
  rw [component_ofSeries, pairChord, Finset.sum_singleton, Finset.sum_singleton, Int.cast_one,
    one_smul, map_smul, map_smul, map_smul, Canon.HorizontalChordAlgebra.chordSeries,
    Canon.GradedCompletion.component_of, GradedCompletion.component_ofHomogeneous, h2]
  split_ifs
  · exact congrArg _ ((toChords_chord _ _).trans
      (chordClass_of_ne (KohnoDrinfeld.left_ne_right m i)))
  · rw [map_zero]

/-- A crossing of the braid series of the Knizhnik–Zamolodchikov series is the official value. -/
theorem ofSeries_crossing (i : Fin (m - 1)) :
    ofSeries ℂ m (crossing kzSeries i 1) = kohnoDrinfeldRep.gen m i := by
  obtain ⟨hbc, hAb, hAc⟩ := disjoint_crossing i
  have h1 := congrArg (ofSeries ℂ m) (assoc_mul_rev isDrinfeldSeries_kzSeries hAb hAc hbc)
  have h2 := congrArg (ofSeries ℂ m)
    (assoc_mul_rev isDrinfeldSeries_kzSeries hbc.symm hAc.symm hAb.symm)
  rw [map_mul, map_one, ofSeries_assoc] at h1 h2
  have h3 : ofSeries ℂ m (assoc {Canon.BraidGroup.right i} {Canon.BraidGroup.left i}
      (Finset.Iio (Canon.BraidGroup.left i)) kzSeries) = Ring.inverse (KohnoDrinfeld.phiAt m i) :=
    (Ring.inverse_unit ⟨_, _, h1, h2⟩).symm
  have h4 : assoc (Finset.Iio (Canon.BraidGroup.left i)) {Canon.BraidGroup.right i}
      {Canon.BraidGroup.left i} kzSeries =
      relabel (Equiv.swap (Canon.BraidGroup.left i) (Canon.BraidGroup.right i))
        (assoc (Finset.Iio (Canon.BraidGroup.left i)) {Canon.BraidGroup.left i}
          {Canon.BraidGroup.right i} kzSeries) := by
    rw [relabel_assoc, image_Iio_swap le_rfl]
    simp
  rw [crossing, map_mul, map_mul, h3, ofSeries_halfBraid, h4, ofSeries_relabel, ofSeries_assoc]
  rfl

variable (m) in
/-- An invertible series of horizontal chords with a permutation of the strands, as an element of
the official crossed product. -/
def toCrossedProduct : PermutedSeries ℂ m →*
    SkewMonoidAlgebra (CompletedHorizontalAlgebra ℂ (Fin m)) (Equiv.Perm (Fin m)) where
  toFun x := SkewMonoidAlgebra.single x.right (ofSeries ℂ m x.left.val)
  map_one' := congrArg (SkewMonoidAlgebra.single 1) (map_one (ofSeries ℂ m))
  map_mul' x y := by
    rw [SkewMonoidAlgebra.single_mul_single, SemidirectProduct.mul_left, Units.val_mul, map_mul,
      SemidirectProduct.mul_right, coe_relabelUnits, ofSeries_relabel]

/-- **The Kohno–Drinfeld representation**: its value on a braid is the pair of the series of
horizontal chords and the permutation that the Knizhnik–Zamolodchikov series gives to the braid. -/
theorem kohnoDrinfeldRep_eq (β : Braid.BraidGroup m) :
    kohnoDrinfeldRep m β = toCrossedProduct m
      (representation isDrinfeldSeries_kzSeries (Bridge.Braid.groupEquiv m β)) := by
  have h : (kohnoDrinfeldRep m).toHomUnits = ((toCrossedProduct m).comp
      ((representation isDrinfeldSeries_kzSeries).comp
        (Bridge.Braid.groupEquiv m).toMonoidHom)).toHomUnits := by
    refine Braid.BraidGroup.hom_ext fun i => Units.ext ?_
    rw [MonoidHom.coe_toHomUnits, MonoidHom.coe_toHomUnits, kohnoDrinfeldRep,
      Braid.BraidGroup.liftMonoid_σ, ← ofSeries_crossing]
    simp [representation, generatorValue, toCrossedProduct]
    rfl
  exact congrArg Units.val (DFunLike.congr_fun h β)

end Published3.Links.HorizontalSeries
