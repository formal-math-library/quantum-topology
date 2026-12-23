/-
The moduli algebra over the functions near the representations of a closed surface.
-/
import Canon.Lemmas.ShortProofs.GoodLocus.ClassicalFiniteType
import Canon.Lemmas.StatementNotions.AzumayaFibre.Localization
import Canon.Lemmas.StatementNotions.AzumayaFibre.Module
import Canon.Lemmas.StatementNotions.SurfaceRelations.Dimension

/-!
# The moduli algebra is flat near the representations of a closed surface

Near the representations of the closed surface the moduli algebra is an Azumaya algebra over the
functions, so it is flat there.  Functions that are no zero divisors on the representations, and
relations that are independent, stay so over the moduli algebra.

## Main results

* `StatementNotions.Thickening.flat_localization`: the flatness.
* `StatementNotions.Thickening.mem_span_of_mul_mem`, `StatementNotions.Thickening.mem_span_of_sum_mem`:
  zero divisors and relations.
-/

open TensorProduct QuantumGroup ChainFactorization ClassicalCharacterVariety ShortProofs

noncomputable section

namespace StatementNotions.Thickening

section

variable {R M ι : Type*} [CommRing R] [AddCommGroup M] [Module R M] [Fintype ι] {J J' : Ideal R}
  {t : ι → R} {x : ι → M}

/-- **Relations over a flat module**: elements of a ring that are independent in a weak sense stay
so over a flat module. -/
theorem mem_smul_top_of_sum_mem [Module.Flat R M]
    (ht : ∀ a : ι → R, ∑ i, a i * t i ∈ J' → ∀ i, a i ∈ J)
    (hx : ∑ i, t i • x i ∈ J' • (⊤ : Submodule R M)) (i : ι) : x i ∈ J • (⊤ : Submodule R M) := by
  rw [← Submodule.span_univ, ← Set.image_id Set.univ,
    Submodule.mem_ideal_smul_span_iff_exists_sum'] at hx
  obtain ⟨c, hc, h⟩ := hx
  obtain ⟨l, a, y, hy, ha⟩ := Module.Flat.isTrivialRelation_of_sum_smul_eq_zero
    (f := Sum.elim t fun s : c.support => -c s) (x := Sum.elim x fun s => s.1.1) (by
      rw [Fintype.sum_sum_type, ← sub_eq_zero.2 h.symm, Finsupp.sum]
      simpa [sub_eq_add_neg] using Finset.sum_attach c.support fun s => c s • s.1)
  rw [show x i = _ from hy (.inl i)]
  refine sum_mem fun j _ => Submodule.smul_mem_smul (ht (fun i => a (.inl i) j) ?_ i) trivial
  have h1 := ha j
  simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, neg_mul, Finset.sum_neg_distrib,
    add_neg_eq_zero] at h1
  simp_rw [mul_comm _ (t _), h1]
  exact sum_mem fun s _ => J'.mul_mem_right _ (hc _)

/-- **Relations over a module that is flat near an ideal**. -/
theorem mem_smul_top_of_sum_mem_of_isMaximal (hM : ∀ (m : Ideal R) [m.IsMaximal], J ≤ m →
      Module.Flat R (Localization.AtPrime m ⊗[R] M))
    (ht : ∀ a : ι → R, ∑ i, a i * t i ∈ J' → ∀ i, a i ∈ J)
    (hx : ∑ i, t i • x i ∈ J' • (⊤ : Submodule R M)) (i : ι) : x i ∈ J • (⊤ : Submodule R M) := by
  let N := J • (⊤ : Submodule R M)
  suffices h : N.colon {x i} = ⊤ by
    simpa using Submodule.mem_colon_singleton.1 ((Ideal.eq_top_iff_one _).1 h)
  by_contra h
  obtain ⟨m, hm, hNm⟩ := Ideal.exists_le_maximal _ h
  have hJ : J ≤ m := fun a ha => hNm (Submodule.mem_colon_singleton.2
    (Submodule.smul_mem_smul ha trivial))
  have := hM m hJ
  let f := TensorProduct.mk R (Localization.AtPrime m) M 1
  have h1 : f (x i) ∈ J • (⊤ : Submodule R (Localization.AtPrime m ⊗[R] M)) := by
    refine mem_smul_top_of_sum_mem (x := fun i => f (x i)) ht ?_ i
    simp_rw [← map_smul, ← map_sum]
    exact Submodule.smul_top_le_comap_smul_top J' f hx
  -- back to the module
  obtain ⟨s, hs, z, hz, h3⟩ : ∃ s ∉ m, ∃ z ∈ N, s • f (x i) = f z := by
    refine Submodule.smul_induction_on h1 (fun a ha y _ => ?_) fun y y' h3 h4 => ?_
    · obtain ⟨⟨y, s⟩, hy⟩ := IsLocalizedModule.surj m.primeCompl f y
      exact ⟨s, s.2, a • y, Submodule.smul_mem_smul ha trivial, by
        rw [smul_comm, map_smul]
        exact congrArg (a • ·) hy⟩
    · obtain ⟨s, hs, z, hz, h3⟩ := h3
      obtain ⟨s', hs', z', hz', h4⟩ := h4
      exact ⟨s * s', m.primeCompl.mul_mem hs hs', s' • z + s • z', N.add_mem (N.smul_mem _ hz)
        (N.smul_mem _ hz'), by
          rw [smul_add, map_add, map_smul, map_smul, ← h3, ← h4, smul_smul, smul_smul, mul_comm s]⟩
  obtain ⟨c, h4⟩ :=
    (IsLocalizedModule.eq_iff_exists m.primeCompl f).1 ((map_smul f s (x i)).trans h3)
  refine m.primeCompl.mul_mem c.2 hs (hNm (Submodule.mem_colon_singleton.2 ?_))
  rw [mul_smul]
  exact (show c.1 • s • x i = c.1 • z from h4) ▸ N.smul_mem _ hz

/-- The left ideal that an ideal of central elements generates. -/
theorem mem_smul_top_iff {A : Type*} [Ring A] [Algebra R A] {a : A} :
    a ∈ J • (⊤ : Submodule R A) ↔ a ∈ Ideal.span (algebraMap R A '' J) := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · refine Submodule.smul_induction_on h (fun r hr b _ => ?_) fun b c => add_mem
    rw [Algebra.smul_def, Algebra.commutes]
    exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨r, hr, rfl⟩)
  · induction h using Submodule.span_induction with
    | mem a ha =>
      obtain ⟨r, hr, rfl⟩ := ha
      rw [Algebra.algebraMap_eq_smul_one]
      exact Submodule.smul_mem_smul hr trivial
    | zero => exact zero_mem _
    | add a b _ _ ha hb => exact add_mem ha hb
    | smul c a _ ha => exact Submodule.smul_top_le_comap_smul_top J (LinearMap.mulLeft R c) ha

end

open SmallHopf AzumayaFibre

variable {I : Type} [Fintype I] {Λ : Type} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  {G : ReductiveDatum I Λ} {q : ℂˣ} [hq : Fact (G.IsFrobeniusOrder q)] {D : RibbonDatum G ℂ q}
  {g : ℕ} {Fr : FramedRing (ClassicalFunctions G) g →ₐ[ℂ] moduliAlgebra D g}

/-- The moduli algebra is finite over the functions. -/
theorem moduleFinite_moduliAlgebra (hD : IsFactorisableBraiding D) (hFr : IsFrobeniusMap D g Fr)
    (hc : ∀ f a, Fr.toRingHom f * a = a * Fr.toRingHom f) :
    letI := Fr.toRingHom.toAlgebra' hc
    Module.Finite (FramedRing (ClassicalFunctions G) g) (moduliAlgebra D g) := by
  let _ := Fr.toRingHom.toAlgebra' hc
  let _ := Fr.rangeRestrict.toRingHom.toAlgebra' fun f a => Subtype.ext (hc f a)
  have : IsScalarTower (FramedRing (ClassicalFunctions G) g) Fr.range (moduliAlgebra D g) :=
    ⟨fun _ _ _ => mul_assoc ..⟩
  have : Module.Finite (FramedRing (ClassicalFunctions G) g) Fr.range :=
    .of_surjective (Algebra.linearMap _ _) Fr.rangeRestrict_surjective
  have := moduleFinite_frobeniusRange hq.1 (hD.bicharacter_nsmul_left hq.1) hFr
  exact .trans Fr.range _

/-- **The moduli algebra is flat** over the functions near the representations of the closed
surface. -/
theorem flat_localization (hD : IsFactorisableBraiding D) (hFr : IsFrobeniusMap D g Fr)
    (hc : ∀ f a, Fr.toRingHom f * a = a * Fr.toRingHom f)
    (m : Ideal (FramedRing (ClassicalFunctions G) g)) [m.IsMaximal]
    (hm : relationIdeal (ClassicalFunctions G) g ≤ m) :
    letI := Fr.toRingHom.toAlgebra' hc
    Module.Flat (FramedRing (ClassicalFunctions G) g)
      (Localization.AtPrime m ⊗[FramedRing (ClassicalFunctions G) g] moduliAlgebra D g) := by
  have := ShortProofs.GoodLocus.finiteType_classicalFunctions G
  have := SurfaceRelations.smooth_framedRing (H := ClassicalFunctions G) g
  obtain ⟨χ, hχ⟩ := Unicity.exists_algHom_ker_eq (k := ℂ) m
  obtain ⟨W, _, _, _, _, π, φ, h⟩ := exists_isFibreRep hD hFr χ fun f hf =>
    show f ∈ RingHom.ker χ from hχ ▸ hm hf
  let _ := Fr.toRingHom.toAlgebra' hc
  have : IsScalarTower ℂ (FramedRing (ClassicalFunctions G) g) (moduliAlgebra D g) :=
    .of_algebraMap_eq fun c => (Fr.commutes c).symm
  have : Module.Finite (FramedRing (ClassicalFunctions G) g) (moduliAlgebra D g) := by
    let _ := Fr.rangeRestrict.toRingHom.toAlgebra' fun f a => Subtype.ext (hc f a)
    have : IsScalarTower (FramedRing (ClassicalFunctions G) g) Fr.range (moduliAlgebra D g) :=
      ⟨fun _ _ _ => mul_assoc ..⟩
    have : Module.Finite (FramedRing (ClassicalFunctions G) g) Fr.range :=
      .of_surjective (Algebra.linearMap _ _) Fr.rangeRestrict_surjective
    have := moduleFinite_frobeniusRange hq.1 (hD.bicharacter_nsmul_left hq.1) hFr
    exact .trans Fr.range _
  let b := Module.finBasis ℂ W
  have := isAzumaya_localization_of_fibre (k := ℂ)
    (CharacterVariety.Model.injective_of_isFrobeniusMap hFr) Module.finrank_pos.ne'
    ((algEquivMatrix b).toAlgHom.comp π) ((algEquivMatrix b).surjective.comp h.surjective) χ
    (fun s => (congrArg _ (h.map_frobenius s)).trans ((algEquivMatrix b).commutes _))
    (fun r hr => h.mem_span r ((algEquivMatrix b).injective (hr.trans (map_zero _).symm))) m hχ.ge
  exact .trans _ (Localization.AtPrime m) _

/-- Relations between functions over the moduli algebra. -/
private theorem mem_span_of_sum_mem_span (hD : IsFactorisableBraiding D)
    (hFr : IsFrobeniusMap D g Fr) {ι : Type*} [Fintype ι]
    {J : Ideal (FramedRing (ClassicalFunctions G) g)}
    {t : ι → FramedRing (ClassicalFunctions G) g}
    (ht : ∀ a : ι → FramedRing (ClassicalFunctions G) g,
      ∑ i, a i * t i ∈ J → ∀ i, a i ∈ relationIdeal (ClassicalFunctions G) g)
    {x : ι → moduliAlgebra D g} (hx : ∑ i, Fr (t i) * x i ∈ Ideal.span (Fr '' J)) (i : ι) :
    x i ∈ Ideal.span (Fr '' relationIdeal (ClassicalFunctions G) g) := by
  have hc (f a) : Fr.toRingHom f * a = a * Fr.toRingHom f := (Subalgebra.mem_center_iff.1
    (range_le_center (hD.bicharacter_nsmul_left hq.1) hFr ⟨f, rfl⟩) a).symm
  let _ := Fr.toRingHom.toAlgebra' hc
  refine mem_smul_top_iff.1 (mem_smul_top_of_sum_mem_of_isMaximal
    (fun m _ hm => flat_localization hD hFr hc m hm) ht (mem_smul_top_iff.2 ?_) i)
  simp only [Algebra.smul_def]
  exact hx

/-- Functions that are no zero divisors on the representations of the closed surface are none on the
moduli algebra over them. -/
theorem mem_span_of_mul_mem (hD : IsFactorisableBraiding D) (hFr : IsFrobeniusMap D g Fr)
    {f : FramedRing (ClassicalFunctions G) g}
    (hf : ∀ a, f * a ∈ relationIdeal (ClassicalFunctions G) g →
      a ∈ relationIdeal (ClassicalFunctions G) g) {x : moduliAlgebra D g}
    (hx : Fr f * x ∈ Ideal.span (Fr '' relationIdeal (ClassicalFunctions G) g)) :
    x ∈ Ideal.span (Fr '' relationIdeal (ClassicalFunctions G) g) :=
  mem_span_of_sum_mem_span hD hFr (ι := Unit) (t := fun _ => f) (x := fun _ => x)
    (fun a ha _ => hf _ (by simpa [mul_comm] using ha)) (by simpa using hx) ()

/-- Independent relations stay independent over the moduli algebra. -/
theorem mem_span_of_sum_mem (hD : IsFactorisableBraiding D) (hFr : IsFrobeniusMap D g Fr) {n : ℕ}
    {t : Fin n → FramedRing (ClassicalFunctions G) g}
    (ht : ∀ a : Fin n → FramedRing (ClassicalFunctions G) g,
      ∑ i, a i * t i ∈ relationIdeal (ClassicalFunctions G) g ^ 2 →
        ∀ i, a i ∈ relationIdeal (ClassicalFunctions G) g) {x : Fin n → moduliAlgebra D g}
    (hx : ∑ i, Fr (t i) * x i ∈ Ideal.span (Fr ''
      (relationIdeal (ClassicalFunctions G) g ^ 2 : Ideal (FramedRing (ClassicalFunctions G) g))))
    (i : Fin n) : x i ∈ Ideal.span (Fr '' relationIdeal (ClassicalFunctions G) g) :=
  mem_span_of_sum_mem_span hD hFr ht hx i

end StatementNotions.Thickening

end
