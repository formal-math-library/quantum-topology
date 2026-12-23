/-
The canonical bases of the two versions of Lusztig's algebra.
-/
import Canon.Lemmas.Crystal.Global.Comparison
import Canon.Lemmas.Crystal.Global.NegativeFormFree
import Canon.Lemmas.Links3.Proofs.QuantumGroup.LusztigBialgebra
import Canon.Other.Proofs.Lemmas.QuantumGroup.Crystal.GlobalComparison
import Canon.Other.Proofs.Lemmas.QuantumGroup.Crystal.Labelling

/-!
# The canonical bases of the two versions of Lusztig's algebra `f`

The isomorphism `QuantumGroup.LusztigAlgebraB.ofOther` of the two versions of Lusztig's algebra `f`
respects the bar involutions, the weight spaces and the canonical bases.

## Main results

* `Published3.Links.CanonicalBasis.ofOther_bar`: the bar involutions agree.
* `Published3.Links.CanonicalBasis.ofOther_mem_weightSpace_iff`: the weight spaces agree.
* `Published3.Links.CanonicalBasis.mem_canonicalBasis_iff_isCanonical`: the canonical bases agree.
-/

open QuantumGroup QuantumGroup.LusztigAlgebraB
open scoped RatFunc

namespace Published3.Links.CanonicalBasis

variable {I : Type*} (C : CartanDatum I)

/-- The bar involutions of the two versions of `f` agree. -/
theorem ofOther_bar (x : Canon.NegativeHalf C.toOther) :
    ofOther C (Canon.NegativeHalf.bar x) = bar C (ofOther C x) := by
  induction x using LusztigBialgebra.induction_theta_mul with
  | one => simp
  | add a b ha hb => simp only [map_add, ha, hb]
  | smul c a ha =>
    rw [Canon.NegativeHalf.bar_smul, map_smul, map_smul, ha, bar_smul]
    rfl
  | theta_mul i a ha =>
    rw [map_mul, map_mul, map_mul, map_mul, ha, Canon.NegativeHalf.bar_theta, ofOther_theta,
      bar_theta]

/-- The isomorphism of the two versions of `f` takes a monomial to the same monomial. -/
theorem ofOther_word (w : List I) :
    ofOther C (w.map Canon.NegativeHalf.theta).prod = mk C (LusztigFree.word w) := by
  induction w with
  | nil => simp [LusztigFree.word]
  | cons i w ih =>
    rw [List.map_cons, List.prod_cons, map_mul, ih, ofOther_theta, LusztigFree.word_cons, map_mul]
    rfl

/-- The weight spaces of the two versions of `f` agree. -/
theorem map_weightSpace (ν : I →₀ ℕ) :
    (Canon.NegativeHalf.weightSpace ν).map (ofOther C).toLinearMap =
      LusztigAlgebraB.weightSpace C ν := by
  rw [Canon.NegativeHalf.weightSpace, Submodule.map_span, LusztigAlgebraB.weightSpace]
  congr 1
  ext x
  constructor
  · rintro ⟨_, ⟨w, hw, rfl⟩, rfl⟩
    exact ⟨w, hw, ofOther_word C w⟩
  · rintro ⟨w, hw, rfl⟩
    exact ⟨_, ⟨w, hw, rfl⟩, ofOther_word C w⟩

/-- The isomorphism of the two versions of `f` respects the weight spaces. -/
theorem ofOther_mem_weightSpace_iff (ν : I →₀ ℕ) (x : Canon.NegativeHalf C.toOther) :
    ofOther C x ∈ LusztigAlgebraB.weightSpace C ν ↔ x ∈ Canon.NegativeHalf.weightSpace ν := by
  rw [← map_weightSpace]
  refine ⟨fun ⟨y, hy, h⟩ => ?_, fun h => ⟨x, h, rfl⟩⟩
  rwa [← (ofOther C).injective h]

/-- The condition `a ∈ e + q ℤ[[q]]` of the proofs, in the form of the official condition on an
almost orthonormal set. -/
theorem isCongrModQ_iff (a : RatFunc ℚ) (e : ℤ) :
    Canon.NegativeHalf.IsCongrModQ a e ↔ ∃ p : PowerSeries ℤ,
      algebraMap (RatFunc ℚ) (LaurentSeries ℚ) a = (e : LaurentSeries ℚ) +
        HahnSeries.ofPowerSeries ℤ ℚ (PowerSeries.X * PowerSeries.map (Int.castRingHom ℚ) p) := by
  rw [Canon.NegativeHalf.isCongrModQ_iff_coe]
  constructor
  · rintro ⟨f, rfl, hf⟩
    obtain ⟨p, hp⟩ := PowerSeries.X_dvd_iff.2
      (show PowerSeries.constantCoeff (f - PowerSeries.C (PowerSeries.constantCoeff f)) = 0 by simp)
    refine ⟨p, hf.trans ?_⟩
    rw [eq_add_of_sub_eq' hp, map_add, map_add, map_mul (PowerSeries.map _), PowerSeries.map_X]
    simp
  · rintro ⟨p, hp⟩
    refine ⟨(e : PowerSeries ℤ) + PowerSeries.X * p, by simp, hp.trans ?_⟩
    simp

/-- Almost orthonormal sets correspond. -/
theorem isAlmostOrthonormal_image_iff (B : Set (Canon.NegativeHalf C.toOther)) :
    LusztigAlgebraB.IsAlmostOrthonormal C (ofOther C '' B) ↔
      Canon.NegativeHalf.IsAlmostOrthonormal B := by
  classical
  constructor
  · intro h b hb
    refine ⟨?_, fun b' hb' hne => ?_⟩
    · rw [LusztigBialgebra.form_eq, isCongrModQ_iff]
      obtain ⟨p, hp⟩ := h _ ⟨b, hb, rfl⟩ _ ⟨b, hb, rfl⟩
      exact ⟨p, by rw [hp, if_pos rfl, Int.cast_one]⟩
    · rw [LusztigBialgebra.form_eq, isCongrModQ_iff]
      obtain ⟨p, hp⟩ := h _ ⟨b, hb, rfl⟩ _ ⟨b', hb', rfl⟩
      exact ⟨p, by rw [hp, if_neg fun e => hne ((ofOther C).injective e).symm, Int.cast_zero]⟩
  · rintro h _ ⟨b, hb, rfl⟩ _ ⟨b', hb', rfl⟩
    rw [← LusztigBialgebra.form_eq]
    by_cases hbb : b = b'
    · subst hbb
      obtain ⟨p, hp⟩ := (isCongrModQ_iff _ _).1 (h b hb).1
      exact ⟨p, by rw [hp, if_pos rfl, Int.cast_one]⟩
    · obtain ⟨p, hp⟩ := (isCongrModQ_iff _ _).1 ((h b hb).2 b' hb' (Ne.symm hbb))
      exact ⟨p, by rw [hp, if_neg fun e => hbb ((ofOther C).injective e), Int.cast_zero]⟩

/-- The official signed basis consists of the homogeneous elements of the signed basis of the
proofs. -/
theorem ofOther_mem_signedBasis_iff (x : Canon.NegativeHalf C.toOther) :
    ofOther C x ∈ LusztigAlgebraB.signedBasis C ↔
      (∃ ν, x ∈ Canon.NegativeHalf.weightSpace ν) ∧
        x ∈ Canon.NegativeHalf.signedBasis C.toOther := by
  have h : LusztigAlgebraB.IsAlmostOrthonormal C {ofOther C x} ↔
      Canon.NegativeHalf.IsCongrModQ (Canon.NegativeHalf.form C.toOther x x) 1 := by
    rw [← Set.image_singleton, isAlmostOrthonormal_image_iff]
    exact ⟨fun h => (h x rfl).1, by rintro h _ rfl; exact ⟨h, fun _ hb hne => absurd hb hne⟩⟩
  rw [LusztigAlgebraB.signedBasis, Set.mem_ofPred_eq, h, ofOther_mem_integralForm_iff,
    ← ofOther_bar, (ofOther C).injective.eq_iff]
  simp only [ofOther_mem_weightSpace_iff]
  rfl

/-- The canonical basis of the proofs consists of the global elements of `B(∞)`. -/
theorem canonicalBasis_eq_range (D : Canon.CartanDatum I) :
    Canon.NegativeHalf.canonicalBasis D =
      Set.range ((Canon.QuantumGroup.crystalLabelling D).globalVec
        (Canon.QuantumGroup.crystalLabelling_isCompatible D)) :=
  (Canon.QuantumGroup.crystalLabelling D).canonicalBasis_eq_range_globalVec _

/-- The members of the canonical basis of the proofs are homogeneous. -/
theorem exists_mem_weightSpace {D : Canon.CartanDatum I} {x : Canon.NegativeHalf D}
    (hx : x ∈ Canon.NegativeHalf.canonicalBasis D) :
    ∃ ν, x ∈ Canon.NegativeHalf.weightSpace ν := by
  rw [canonicalBasis_eq_range] at hx
  obtain ⟨b, rfl⟩ := hx
  exact ⟨_, ((Canon.QuantumGroup.crystalLabelling D).isGlobal_globalVec
    (Canon.QuantumGroup.crystalLabelling_isCompatible D) b).mem_weightSpace⟩

/-- Every member of the canonical basis of the proofs is in the official canonical basis. -/
theorem ofOther_mem_canonicalBasis {x : Canon.NegativeHalf C.toOther}
    (hx : x ∈ Canon.NegativeHalf.canonicalBasis C.toOther) :
    ofOther C x ∈ LusztigAlgebraB.canonicalBasis C := by
  intro S hS
  induction hx with
  | one => rw [map_one]; exact hS.1
  | leading i n x y hn hx hy hyi hlead ih =>
    refine hS.2 i n _ _ ih ?_ ((ofOther_mem_signedBasis_iff C x).2
      ⟨exists_mem_weightSpace (.leading i n x y hn hx hy hyi hlead), hx⟩) ?_
    · rintro ⟨z, hz⟩
      obtain ⟨z, rfl⟩ := (ofOther C).surjective z
      rw [← ofOther_theta, ← map_mul] at hz
      exact hyi z ((ofOther C).injective hz)
    · obtain ⟨z, hz⟩ := hlead
      refine ⟨ofOther C z, ?_⟩
      rw [← ofOther_dividedPower, ← map_mul, ← map_sub, hz, map_mul, map_pow, ofOther_theta]

/-- The image of the canonical basis of the proofs spans `f`. -/
theorem span_image_canonicalBasis :
    Submodule.span (RatFunc ℚ) (ofOther C '' Canon.NegativeHalf.canonicalBasis C.toOther) = ⊤ := by
  have h := (Canon.QuantumGroup.crystalLabelling C.toOther).span_globalVec_eq_top
    (Canon.QuantumGroup.crystalLabelling_isCompatible C.toOther)
  rw [← canonicalBasis_eq_range] at h
  refine (Submodule.span_image (ofOther C).toLinearMap).trans ?_
  rw [h, Submodule.map_top]
  exact LinearMap.range_eq_top.2 (ofOther C).surjective

/-- **The canonical bases agree**: the isomorphism of the two versions of `f` carries the canonical
basis of the proofs onto the official canonical basis. -/
theorem image_canonicalBasis :
    ofOther C '' Canon.NegativeHalf.canonicalBasis C.toOther =
      LusztigAlgebraB.canonicalBasis C := by
  refine Set.Subset.antisymm ?_ fun b hb => ?_
  · rintro _ ⟨x, hx, rfl⟩
    exact ofOther_mem_canonicalBasis C hx
  · by_contra hn
    have hi : LinearIndepOn (RatFunc ℚ) id (LusztigAlgebraB.canonicalBasis C) := by
      rw [canonicalBasis_eq_globalBasis (IntegrableModule.RootForm.loopOutput C) (globalInv C)]
      exact linearIndependent_ratFunc_globalBasis C
    refine LinearIndepOn.notMem_span_of_insert (hi.mono (Set.insert_subset hb ?_)) hn ?_
    · rintro _ ⟨x, hx, rfl⟩
      exact ofOther_mem_canonicalBasis C hx
    · rw [Set.image_id, span_image_canonicalBasis]
      trivial

/-- The isomorphism of the two versions of `f` respects the canonical bases. -/
theorem ofOther_mem_canonicalBasis_iff (x : Canon.NegativeHalf C.toOther) :
    ofOther C x ∈ LusztigAlgebraB.canonicalBasis C ↔
      x ∈ Canon.NegativeHalf.canonicalBasis C.toOther := by
  rw [← image_canonicalBasis, (ofOther C).injective.mem_set_image]

/-- An element of `f` is in the official canonical basis exactly when it corresponds to a canonical
element of the proofs. -/
theorem mem_canonicalBasis_iff_isCanonical (x : Canon.NegativeHalf C.toOther) :
    ofOther C x ∈ LusztigAlgebraB.canonicalBasis C ↔
      Canon.NegativeHalf.IsCanonical C.toOther x :=
  ofOther_mem_canonicalBasis_iff C x

end Published3.Links.CanonicalBasis
