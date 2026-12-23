import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Functor
import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.AlgebraicGeometry.Morphisms.Finite
import Mathlib.AlgebraicGeometry.Morphisms.Proper
import Mathlib.RingTheory.Algebraic.MvPolynomial

universe u

namespace AlgebraicGeometry.ProjMapClosedImmersion

open CategoryTheory HomogeneousLocalization

variable {A B σ τ : Type u} [CommRing A] [SetLike σ A] [AddSubgroupClass σ A]
  [CommRing B] [SetLike τ B] [AddSubgroupClass τ B]
  {𝒜 : ℕ → σ} {ℬ : ℕ → τ} [GradedRing 𝒜] [GradedRing ℬ]

/-- The image of a homogeneous element of degree `i` under a graded map is the image of the
degree-`i` part of any preimage. -/
theorem map_eq_map_decompose (f : 𝒜 →+*ᵍ ℬ) {x : A} {i : ℕ} (hx : f x ∈ ℬ i) :
    f x = f (DirectSum.decompose 𝒜 x i) := by
  rw [GradedRingHom.map_directSumDecompose, DirectSum.decompose_of_mem_same _ hx]

/-- For a surjective graded map, the irrelevant ideal of the target lies in the image of the
irrelevant ideal of the source. -/
theorem irrelevant_le_map (f : 𝒜 →+*ᵍ ℬ) (hsurj : Function.Surjective f) :
    HomogeneousIdeal.irrelevant ℬ ≤ (HomogeneousIdeal.irrelevant 𝒜).map f := by
  rw [HomogeneousIdeal.irrelevant_le]
  intro i hi y hy
  obtain ⟨x, rfl⟩ := hsurj y
  change f x ∈ (HomogeneousIdeal.irrelevant 𝒜).toIdeal.map f
  rw [map_eq_map_decompose f hy]
  exact Ideal.mem_map_of_mem _
    (HomogeneousIdeal.mem_irrelevant_of_mem 𝒜 hi (SetLike.coe_mem _))

/-- For a surjective graded map, the induced map of degree-zero parts of localizations away from
a homogeneous element is surjective. -/
theorem away_map_surjective (f : 𝒜 →+*ᵍ ℬ) (hsurj : Function.Surjective f) (s : A) {d : ℕ}
    (hs : s ∈ 𝒜 d) : Function.Surjective (Away.map f s) := by
  intro z
  obtain ⟨n, y, hy, rfl⟩ := Away.mk_surjective ℬ (f.2 hs) z
  obtain ⟨x, rfl⟩ := hsurj y
  refine ⟨Away.mk 𝒜 hs n (DirectSum.decompose 𝒜 x (n • d)) (SetLike.coe_mem _), ?_⟩
  rw [Away.map_mk]
  congr 1
  exact (map_eq_map_decompose f hy).symm

/-- On the chart `D₊(s)`, the morphism `Proj ℬ ⟶ Proj 𝒜` is `Spec` of `Away.map f s`. -/
theorem resLE_eq (f : 𝒜 →+*ᵍ ℬ)
    (hf : HomogeneousIdeal.irrelevant ℬ ≤ (HomogeneousIdeal.irrelevant 𝒜).map f) (s : A)
    {d : ℕ} (hs : s ∈ 𝒜 d) (hd : 0 < d) :
    (Proj.map f hf).resLE (Proj.basicOpen 𝒜 s) (Proj.basicOpen ℬ (f s))
      (Proj.map_preimage_basicOpen f hf s).ge =
      (Proj.basicOpenIsoSpec ℬ (f s) (f.2 hs) hd).hom ≫
        Spec.map (CommRingCat.ofHom (Away.map f s)) ≫ (Proj.basicOpenIsoSpec 𝒜 s hs hd).inv := by
  rw [← cancel_mono (Proj.basicOpen 𝒜 s).ι, Scheme.Hom.resLE_comp_ι, Category.assoc,
    Category.assoc, Proj.basicOpenIsoSpec_inv_ι, ← Proj.awayι_comp_map f hf hd s hs,
    ← Proj.basicOpenIsoSpec_inv_ι, Category.assoc, Iso.hom_inv_id_assoc]

/-- For a surjective graded map `f : 𝒜 →+*ᵍ ℬ`, the morphism `Proj ℬ ⟶ Proj 𝒜` is a closed
immersion. -/
theorem isClosedImmersion_map (f : 𝒜 →+*ᵍ ℬ) (hsurj : Function.Surjective f) :
    IsClosedImmersion (Proj.map f (irrelevant_le_map f hsurj)) := by
  let ι := {p : ℕ × A // 0 < p.1 ∧ p.2 ∈ 𝒜 p.1}
  refine IsZariskiLocalAtTarget.of_iSup_eq_top (P := @IsClosedImmersion)
    (fun p : ι ↦ Proj.basicOpen 𝒜 p.1.2) ?_ fun p ↦ ?_
  · refine Proj.iSup_basicOpen_eq_top 𝒜 _ ?_
    rw [HomogeneousIdeal.toIdeal_irrelevant_le]
    intro i hi x hx
    exact Ideal.subset_span ⟨⟨(i, x), hi, hx⟩, rfl⟩
  · rw [← Scheme.Hom.resLE_eq_morphismRestrict]
    have := IsClosedImmersion.spec_of_surjective
      (CommRingCat.ofHom (Away.map f p.1.2)) (away_map_surjective f hsurj _ p.2.2)
    change IsClosedImmersion ((Proj.map f _).resLE (Proj.basicOpen 𝒜 p.1.2)
      (Proj.basicOpen ℬ (f p.1.2))
      (Proj.map_preimage_basicOpen _ _ _).ge)
    rw [resLE_eq f _ p.1.2 p.2.2 p.2.1]
    infer_instance

/-- The substitution `x₀ ↦ x₀`, `x₁ ↦ x₁`, `x₂ ↦ 0` from `ℚ[x₀, x₁, x₂]` to `ℚ[x₀, x₁]`. -/
noncomputable def lineSubst : MvPolynomial (Fin 3) ℚ →ₐ[ℚ] MvPolynomial (Fin 2) ℚ :=
  MvPolynomial.aeval ![MvPolynomial.X 0, MvPolynomial.X 1, 0]

/-- The substitution on generators: `x₀ ↦ x₀`, `x₁ ↦ x₁`, `x₂ ↦ 0`. -/
theorem lineSubst_X :
    lineSubst (MvPolynomial.X 0) = MvPolynomial.X 0 ∧
      lineSubst (MvPolynomial.X 1) = MvPolynomial.X 1 ∧ lineSubst (MvPolynomial.X 2) = 0 := by
  simp [lineSubst]

/-- The substitution `x₂ ↦ 0` is surjective: `x₀` and `x₁` are hit. -/
theorem lineSubst_surjective : Function.Surjective lineSubst := by
  intro q
  refine ⟨MvPolynomial.rename Fin.castSucc q, ?_⟩
  have h : lineSubst.comp (MvPolynomial.rename (R := ℚ) (Fin.castSucc : Fin 2 → Fin 3)) =
      AlgHom.id ℚ _ := by
    refine MvPolynomial.algHom_ext fun i ↦ ?_
    fin_cases i <;> simp [lineSubst]
  exact congrArg (fun φ : MvPolynomial (Fin 2) ℚ →ₐ[ℚ] MvPolynomial (Fin 2) ℚ ↦ φ q) h

/-- The substitution `x₂ ↦ 0` preserves homogeneity and degree. -/
theorem lineSubst_mem {n : ℕ} {p : MvPolynomial (Fin 3) ℚ}
    (hp : p ∈ MvPolynomial.homogeneousSubmodule (Fin 3) ℚ n) :
    lineSubst p ∈ MvPolynomial.homogeneousSubmodule (Fin 2) ℚ n := by
  rw [MvPolynomial.mem_homogeneousSubmodule] at hp ⊢
  have := hp.aeval (n := 1) (![MvPolynomial.X 0, MvPolynomial.X 1, 0] :
      Fin 3 → MvPolynomial (Fin 2) ℚ) fun i ↦ by
    fin_cases i
    · exact MvPolynomial.isHomogeneous_X ℚ 0
    · exact MvPolynomial.isHomogeneous_X ℚ 1
    · exact MvPolynomial.isHomogeneous_zero _ _ 1
  simpa [lineSubst] using this

/-- The substitution `x₂ ↦ 0` as a graded ring map for the gradings by total degree. -/
noncomputable def lineGraded :
    letI := MvPolynomial.gradedAlgebra (σ := Fin 3) (R := ℚ)
    letI := MvPolynomial.gradedAlgebra (σ := Fin 2) (R := ℚ)
    MvPolynomial.homogeneousSubmodule (Fin 3) ℚ →+*ᵍ
      MvPolynomial.homogeneousSubmodule (Fin 2) ℚ :=
  letI := MvPolynomial.gradedAlgebra (σ := Fin 3) (R := ℚ)
  letI := MvPolynomial.gradedAlgebra (σ := Fin 2) (R := ℚ)
  { toRingHom := lineSubst.toRingHom
    map_mem := lineSubst_mem }

/-- The line `x₂ = 0` of the projective plane: the morphism `ℙ¹_ℚ ⟶ ℙ²_ℚ`,
`[a : b] ↦ [a : b : 0]`, induced by `x₂ ↦ 0`. -/
noncomputable def lineEmbedding :
    (letI := MvPolynomial.gradedAlgebra (σ := Fin (1 + 1)) (R := ℚ);
      Proj (MvPolynomial.homogeneousSubmodule (Fin (1 + 1)) ℚ)) ⟶
    (letI := MvPolynomial.gradedAlgebra (σ := Fin (2 + 1)) (R := ℚ);
      Proj (MvPolynomial.homogeneousSubmodule (Fin (2 + 1)) ℚ)) :=
  letI := MvPolynomial.gradedAlgebra (σ := Fin 3) (R := ℚ)
  letI := MvPolynomial.gradedAlgebra (σ := Fin 2) (R := ℚ)
  Proj.map lineGraded (irrelevant_le_map lineGraded lineSubst_surjective)

/-- The line `x₂ = 0` is a closed immersion `ℙ¹_ℚ ⟶ ℙ²_ℚ`. -/
theorem isClosedImmersion_lineEmbedding : IsClosedImmersion lineEmbedding :=
  letI := MvPolynomial.gradedAlgebra (σ := Fin 3) (R := ℚ)
  letI := MvPolynomial.gradedAlgebra (σ := Fin 2) (R := ℚ)
  isClosedImmersion_map lineGraded lineSubst_surjective

/-- Any two morphisms from a scheme to `Spec ℚ` agree. -/
theorem hom_to_spec_rat_ext {X : Scheme.{0}} (f g : X ⟶ Spec (.of ℚ)) : f = g :=
  ext_to_Spec (by ext1; exact Subsingleton.elim _ _)

/-- The line misses the chart `x₂ ≠ 0` of the projective plane: no point of `ℙ¹_ℚ` is sent into
`D₊(x₂)`, while `D₊(x₂) ≅ 𝔸²_ℚ` has points. So the closed immersion is not surjective. -/
theorem not_surjective_lineEmbedding : ¬ Function.Surjective lineEmbedding.base := by
  let := MvPolynomial.gradedAlgebra (σ := Fin 3) (R := ℚ)
  let := MvPolynomial.gradedAlgebra (σ := Fin 2) (R := ℚ)
  intro hsurj
  let 𝒜 := MvPolynomial.homogeneousSubmodule (Fin 3) ℚ
  have hx : (MvPolynomial.X 2 : MvPolynomial (Fin 3) ℚ) ∈ 𝒜 1 :=
    (MvPolynomial.mem_homogeneousSubmodule 1 _).2 (MvPolynomial.isHomogeneous_X ℚ 2)
  have hne : (MvPolynomial.X 2 : MvPolynomial (Fin 3) ℚ) ≠ 0 := MvPolynomial.X_ne_zero 2
  have : IsDomain (Localization.Away (MvPolynomial.X 2 : MvPolynomial (Fin 3) ℚ)) :=
    IsLocalization.isDomain_localization (powers_le_nonZeroDivisors_of_noZeroDivisors hne)
  have : Nontrivial (HomogeneousLocalization.Away 𝒜 (MvPolynomial.X 2)) :=
    ⟨⟨0, 1, fun h ↦ zero_ne_one (α := Localization.Away (MvPolynomial.X 2 : MvPolynomial (Fin 3) ℚ))
      (by simpa using congrArg HomogeneousLocalization.val h)⟩⟩
  obtain ⟨p⟩ : Nonempty (PrimeSpectrum (HomogeneousLocalization.Away 𝒜 (MvPolynomial.X 2))) :=
    inferInstance
  have hmem : (Proj.awayι 𝒜 _ hx one_pos).base p ∈ Proj.basicOpen 𝒜 (MvPolynomial.X 2) := by
    rw [← Proj.opensRange_awayι 𝒜 _ hx one_pos]
    exact ⟨p, rfl⟩
  obtain ⟨y, hy⟩ := hsurj ((Proj.awayι 𝒜 _ hx one_pos).base p)
  have hy' : y ∈ lineEmbedding ⁻¹ᵁ Proj.basicOpen 𝒜 (MvPolynomial.X 2) := by
    rw [Scheme.Hom.mem_preimage, hy]
    exact hmem
  change y ∈ Proj.map lineGraded _ ⁻¹ᵁ Proj.basicOpen 𝒜 (MvPolynomial.X 2) at hy'
  rw [Proj.map_preimage_basicOpen] at hy'
  have h0 : lineGraded (MvPolynomial.X (2 : Fin 3)) = 0 := by
    change lineSubst (MvPolynomial.X 2) = 0
    simp [lineSubst]
  rw [h0, Proj.basicOpen_zero] at hy'
  exact hy'

/-- The affine line `𝔸¹_ℚ ⟶ Spec ℚ` is not proper: a proper affine morphism is finite, and
`ℚ[x]` is not a finite-dimensional `ℚ`-vector space, `x` being transcendental. -/
theorem not_isProper_affineLine :
    ¬ IsProper (Spec.map (CommRingCat.ofHom (algebraMap ℚ (MvPolynomial (Fin 1) ℚ)))) := by
  intro h
  have hfin : IsFinite (Spec.map (CommRingCat.ofHom (algebraMap ℚ (MvPolynomial (Fin 1) ℚ)))) :=
    IsFinite.iff_isProper_and_isAffineHom.mpr ⟨h, inferInstance⟩
  rw [IsFinite.SpecMap_iff] at hfin
  have : Module.Finite ℚ (MvPolynomial (Fin 1) ℚ) := RingHom.finite_algebraMap.mp hfin
  exact MvPolynomial.transcendental_X ℚ (0 : Fin 1) (Algebra.IsAlgebraic.isAlgebraic _)

end AlgebraicGeometry.ProjMapClosedImmersion
