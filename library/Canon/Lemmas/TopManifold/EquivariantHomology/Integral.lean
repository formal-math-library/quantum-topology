/-
Integral and complex classes of a covering.
-/
import Canon.Lemmas.TopManifold.EquivariantHomology.Generating
import Canon.Lemmas.TopologicalFour.LTwoSignature.PolyTorsionFree

/-!
# Integral and complex classes of a covering

A cycle of a covering with complex coefficients is a combination of integral cycles.  If the group
ring has common left multiples it follows that integral cycles which generate the homology over the
fractions of `ℤ[Γ]` also generate it over the fractions of `ℂ[Γ]`.

## Main results

* `TopManifold.EquivariantHomology.mem_span_complexChain`: complex cycles from integral ones.
* `TopManifold.EquivariantHomology.IsGenerating.complex`: integral generators generate the complex
  classes.
-/

open CategoryTheory Simplicial AlgebraicTopology

noncomputable section

namespace TopManifold.EquivariantHomology

variable {R S : Type} [CommRing R] [CommRing S] {V : Type} [TopologicalSpace V] {Γ : Type} [Group Γ]
  {a : singularCochain V Γ 1} {n k : ℕ}

/-- The chain of the covering whose coefficients are the images under an additive map. -/
def mapCoeff (f : R →+ S) : CoverChain R V Γ n →+ CoverChain S V Γ n :=
  Finsupp.mapRange.addMonoidHom
    { toFun := MonoidAlgebra.map f
      map_zero' := MonoidAlgebra.map_zero f
      map_add' := MonoidAlgebra.map_add f }

@[simp]
theorem mapCoeff_apply (f : R →+ S) (c : CoverChain R V Γ n)
    (σ : (TopCat.toSSet.obj (TopCat.of V)) _⦋n⦌) : mapCoeff f c σ = MonoidAlgebra.map f (c σ) :=
  rfl

@[simp]
theorem mapCoeff_single (f : R →+ S) (σ : (TopCat.toSSet.obj (TopCat.of V)) _⦋n⦌)
    (r : MonoidAlgebra R Γ) :
    mapCoeff f (Finsupp.single σ r) = Finsupp.single σ (MonoidAlgebra.map f r) :=
  Finsupp.mapRange_single (hf := MonoidAlgebra.map_zero f)

/-- The change of the coefficients by an injective map is injective. -/
theorem mapCoeff_injective {f : R →+ S} (hf : Function.Injective f) :
    Function.Injective (mapCoeff f : CoverChain R V Γ n → CoverChain S V Γ n) :=
  Finsupp.mapRange_injective _ (MonoidAlgebra.map_zero f) (MonoidAlgebra.map_injective f hf)

/-- The change of the coefficients commutes with the boundary. -/
theorem mapCoeff_coverBoundary (f : R →+ S) (c : CoverChain R V Γ (n + 1)) :
    mapCoeff f (coverBoundary R a n c) = coverBoundary S a n (mapCoeff f c) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add c c' h h' => rw [map_add, map_add, h, h', map_add, map_add]
  | single σ r =>
    induction r using MonoidAlgebra.induction_linear with
    | zero => simp
    | add r r' h h' => rw [Finsupp.single_add, map_add, map_add, h, h', map_add, map_add]
    | single g t =>
      simp only [coverBoundary, Finsupp.linearCombination_single, simplexBoundary, smul_add,
        Finset.smul_sum, map_add, map_sum, mapCoeff_single, MonoidAlgebra.map_single]
      refine congrArg₂ (· + ·) (by simp) (Finset.sum_congr rfl fun i _ => ?_)
      rw [smul_comm, map_zsmul, smul_comm]
      simp

/-- Some multiple of a rational chain is integral. -/
theorem exists_zsmul_eq_mapCoeff (c : CoverChain ℚ V Γ n) :
    ∃ m : ℤ, m ≠ 0 ∧ ∃ d : CoverChain ℤ V Γ n, m • c = mapCoeff (Int.castAddHom ℚ) d := by
  have hadd : ∀ c c' : CoverChain ℚ V Γ n,
      (∃ m : ℤ, m ≠ 0 ∧ ∃ d : CoverChain ℤ V Γ n, m • c = mapCoeff (Int.castAddHom ℚ) d) →
      (∃ m : ℤ, m ≠ 0 ∧ ∃ d : CoverChain ℤ V Γ n, m • c' = mapCoeff (Int.castAddHom ℚ) d) →
      ∃ m : ℤ, m ≠ 0 ∧ ∃ d : CoverChain ℤ V Γ n, m • (c + c') = mapCoeff (Int.castAddHom ℚ) d := by
    rintro c c' ⟨m, hm, d, hd⟩ ⟨m', hm', d', hd'⟩
    refine ⟨m' * m, mul_ne_zero hm' hm, m' • d + m • d', ?_⟩
    rw [smul_add, mul_smul, hd, mul_comm, mul_smul, hd', map_add, map_zsmul, map_zsmul]
  induction c using Finsupp.induction_linear with
  | zero => exact ⟨1, one_ne_zero, 0, by simp⟩
  | add c c' h h' => exact hadd c c' h h'
  | single σ r =>
    induction r using MonoidAlgebra.induction_linear with
    | zero => exact ⟨1, one_ne_zero, 0, by simp⟩
    | add r r' h h' => simpa only [Finsupp.single_add] using hadd _ _ h h'
    | single g t =>
      refine ⟨t.den, by exact_mod_cast t.den_nz, Finsupp.single σ (.single g t.num), ?_⟩
      rw [mapCoeff_single, MonoidAlgebra.map_single, Finsupp.smul_single, MonoidAlgebra.smul_single]
      congr 2
      simp [mul_comm, Rat.mul_den_eq_num]

/-- **Complex cycles from integral ones**: they are combinations of integral cycles. -/
theorem mem_span_complexChain {c : CoverChain ℂ V Γ (n + 1)} (hc : coverBoundary ℂ a n c = 0) :
    c ∈ Submodule.span ℂ (complexChain '' (coverBoundary ℤ a n).ker) := by
  classical
  let b := Module.Basis.ofVectorSpace ℚ ℂ
  let s := c.support.biUnion fun σ =>
    (c σ).coeff.support.biUnion fun g => (b.repr ((c σ).coeff g)).support
  have hs : c = ∑ i ∈ s,
      b i • mapCoeff (algebraMap ℚ ℂ : ℚ →+ ℂ) (mapCoeff (b.coord i).toAddMonoidHom c) := by
    refine Finsupp.ext fun σ => MonoidAlgebra.coeff_injective (Finsupp.ext fun g => ?_)
    have h : (c σ).coeff g = ∑ i ∈ s, b.repr ((c σ).coeff g) i • b i := by
      conv_lhs => rw [← b.linearCombination_repr ((c σ).coeff g), Finsupp.linearCombination_apply]
      by_cases h0 : (c σ).coeff g = 0
      · simp [h0]
      refine Finsupp.sum_of_support_subset _ (fun i hi => ?_) _ fun i _ => zero_smul _ _
      refine Finset.mem_biUnion.2 ⟨σ, ?_, Finset.mem_biUnion.2 ⟨g, ?_, hi⟩⟩
      · exact Finsupp.mem_support_iff.2 fun h => h0 (by simp [h])
      · exact Finsupp.mem_support_iff.2 h0
    rw [h]
    simp [Finsupp.finsetSum_apply, MonoidAlgebra.coeff_sum, Algebra.smul_def, mul_comm]
  rw [hs]
  refine Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ ?_
  obtain ⟨m, hm, d, hd⟩ := exists_zsmul_eq_mapCoeff (mapCoeff (b.coord i).toAddMonoidHom c)
  have hd0 : coverBoundary ℤ a n d = 0 := by
    refine mapCoeff_injective (f := Int.castAddHom ℚ) Int.cast_injective ?_
    rw [mapCoeff_coverBoundary, ← hd, map_zsmul, ← mapCoeff_coverBoundary, hc, map_zero, map_zero,
      smul_zero]
  have h : complexChain d =
      m • mapCoeff (algebraMap ℚ ℂ : ℚ →+ ℂ) (mapCoeff (b.coord i).toAddMonoidHom c) := by
    rw [← map_zsmul, hd]
    exact Finsupp.ext fun σ => MonoidAlgebra.coeff_injective (Finsupp.ext fun g => by
      simp [complexChain])
  have h' := Submodule.smul_mem _ (m : ℂ)⁻¹ (Submodule.subset_span (R := ℂ)
    (Set.mem_image_of_mem complexChain (LinearMap.mem_ker.2 hd0)))
  rwa [h, ← Int.cast_smul_eq_zsmul ℂ, inv_smul_smul₀ (Int.cast_ne_zero.2 hm)] at h'

/-- **Integral generators.**  If the complex group ring is a domain with common left multiples,
integral cycles that generate the homology over the fractions of `ℤ[Γ]` also generate it over the
fractions of `ℂ[Γ]`. -/
theorem IsGenerating.complex (hΓ : TopologicalFour.HasFolnerSets Γ)
    [NoZeroDivisors (MonoidAlgebra ℂ Γ)] {x : Fin k → CoverChain ℤ V Γ (n + 1)}
    (hx : IsGenerating ℤ a x) : IsGenerating ℂ a fun i => complexChain (x i) := by
  refine ⟨fun i => by rw [coverBoundary_complexChain, hx.1, map_zero], fun c hc => ?_⟩
  have hmem := mem_span_complexChain hc
  clear hc
  induction hmem using Submodule.span_induction with
  | mem c h =>
    obtain ⟨c, h, rfl⟩ := h
    obtain ⟨r, hr, d, w, e⟩ := hx.2 c h
    refine ⟨MonoidAlgebra.mapRingHom Γ (Int.castRingHom ℂ) r, fun h0 => hr ?_,
      fun i => MonoidAlgebra.mapRingHom Γ (Int.castRingHom ℂ) (d i), complexChain w, ?_⟩
    · exact MonoidAlgebra.map_injective (Int.castRingHom ℂ : ℤ →+ ℂ) Int.cast_injective
        (h0.trans (MonoidAlgebra.map_zero _).symm)
    · rw [coverBoundary_complexChain, ← e, map_sub, map_sum]
      simp only [complexChain_smul]
  | zero => exact ⟨1, one_ne_zero, 0, 0, by simp⟩
  | add c c' _ _ h h' =>
    obtain ⟨r, hr, d, w, e⟩ := h
    obtain ⟨r', hr', d', w', e'⟩ := h'
    obtain ⟨s, t, ht, h⟩ := TopologicalFour.exists_mul_eq_mul hΓ r hr'
    refine ⟨t * r, mul_ne_zero ht hr, fun i => t * d i + s * d' i, t • w + s • w', ?_⟩
    rw [map_add, map_smul, map_smul, ← e, ← e', smul_add, mul_smul, h, mul_smul]
    simp only [smul_sub, Finset.smul_sum, add_smul, mul_smul, Finset.sum_add_distrib]
    abel
  | smul t c _ h =>
    obtain ⟨r, hr, d, w, e⟩ := h
    refine ⟨r, hr, fun i => t • d i, t • w, ?_⟩
    rw [LinearMap.map_smul_of_tower, ← e, smul_sub, Finset.smul_sum, smul_comm]
    simp only [smul_assoc]

end TopManifold.EquivariantHomology

end
