/-
Multiplying a character by one trivial on the isotropy groups keeps its signature.
-/
import Canon.Lemmas.TopologicalTheories.CG.Locality.MiddleSignature
import Canon.Lemmas.TopologicalFour.LTwoSignature.Nerve

/-!
# The signatures of twisted eigenspaces

Let a finite commutative group act by orientation preserving isometries of a closed oriented
topological four-manifold, and let `η` be a character trivial on every isotropy group.  Then the
signature of the intersection form on the eigenspace of a character and on that of its product
with `η` agree, each divided by the multiplicity.

## Main results

* `FarTopology.CG.mult_mul_signatureOn_eigenPart`.
* `FarTopology.CG.mult_mul_signatureOn_weighted_sub`: the same for rational weights.
-/

open Matrix Function AlgebraicTopology TopologicalFour.LTwo FarTopology.Rho.Duality TensorProduct
open MonoidAlgebra (eigenMultiplicity)
open scoped ComplexConjugate

noncomputable section

namespace FarTopology.CG

variable {Y : Type} [MetricSpace Y] {G : Type} [CommGroup G] [MulAction G Y]
  [IsIsometricSMul G Y]

/-- The translated cup product pairs complementary degrees. -/
theorem degree_add_of_translatedForm {ε : ℝ} {N : Nerve Y ε} {z : singularChain Y 4} {g : G}
    {i j : Idx N 4} (h : translatedForm (symmetrise (cupMatrix N z)) (translations N) g i j ≠ 0) :
    (i.1 : ℕ) + j.1 = 4 := by
  have hP : ∀ a b, symmetrise (cupMatrix N z) a b ≠ 0 → (a.1 : ℕ) + b.1 = 4 := fun a b hab => by
    by_contra hne
    have h1 : cupMatrix N z a b = 0 := not_not.1 fun h0 => hne (isSupported_cupMatrix a b h0)
    have h2 : cupMatrix N z b a = 0 :=
      not_not.1 fun h0 => hne (by rw [add_comm]; exact isSupported_cupMatrix b a h0)
    simp [symmetrise, h1, h2] at hab
  have hT : ∀ (f : G) a b, translations N f a b ≠ 0 → (a.1 : ℕ) = b.1 := fun f a b hab => by
    by_contra hne
    simp [translations, transport, assemble, diagFam_of_ne _ hne] at hab
  by_contra hne
  refine h ?_
  simp only [translatedForm, Matrix.smul_apply, Matrix.add_apply, Matrix.mul_apply,
    Matrix.transpose_apply, smul_eq_mul]
  rw [Finset.sum_eq_zero fun k _ => ?_, Finset.sum_eq_zero fun k _ => ?_]
  · simp
  · rw [mul_eq_zero]
    by_contra hk
    obtain ⟨hk1, hk2⟩ := not_or.1 hk
    exact hne ((hT _ _ _ hk1).symm ▸ hP _ _ hk2)
  · rw [mul_eq_zero]
    by_contra hk
    obtain ⟨hk1, hk2⟩ := not_or.1 hk
    exact hne ((hT _ _ _ hk2) ▸ hP _ _ hk1)

omit [IsIsometricSMul G Y] [MulAction G Y] [MetricSpace Y] in
/-- The adjoint of a translated form is that at the inverse. -/
theorem transpose_translatedForm {J : Type} [Fintype J] {φ : Matrix J J ℚ}
    (hφ : φᵀ = φ) (T : G → Matrix J J ℚ) (g : G) :
    (translatedForm φ T g)ᵀ = translatedForm φ T g⁻¹ := by
  rw [translatedForm, translatedForm, Matrix.transpose_smul, Matrix.transpose_add,
    Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hφ, inv_inv, add_comm]

variable [Fintype G]

omit [IsIsometricSMul G Y] [MulAction G Y] [MetricSpace Y] in
/-- The translated forms at a character give a Hermitian matrix. -/
theorem isHermitian_sum_translatedForm {J : Type} [Fintype J] {φ : Matrix J J ℚ}
    (hφ : φᵀ = φ) (T : G → Matrix J J ℚ) (χ : G →* Circle) :
    (∑ g, (χ g : ℂ) • (translatedForm φ T g).map (Rat.castHom ℂ)).IsHermitian := by
  refine Matrix.ext fun i j => ?_
  rw [Matrix.conjTranspose_apply, Matrix.sum_apply, Matrix.sum_apply, star_sum]
  refine Fintype.sum_equiv (Equiv.inv G) _ _ fun g => ?_
  have h : translatedForm φ T g⁻¹ i j = translatedForm φ T g j i := by
    rw [← transpose_translatedForm hφ T g, Matrix.transpose_apply]
  rw [Matrix.smul_apply, Matrix.smul_apply, star_smul, Matrix.map_apply, Matrix.map_apply,
    Equiv.inv_apply, h, map_inv, Circle.coe_inv_eq_conj]
  simp

variable [CompactSpace Y] [ContinuousConstSMul G Y] {O : singularChain Y 4 → Y → Prop}

/-- **Multiplying a character by one trivial on the isotropy groups keeps the signature of the
intersection form on its eigenspace**, up to the multiplicities. -/
theorem mult_mul_signatureOn_eigenPart (hO : IsOrientation O)
    (hg : ∀ g : G, MapsOrientation ((Homeomorph.smul g : Y ≃ₜ Y) : C(Y, Y)) O O)
    (η : G →* Circle) (hη : ∀ (g : G) (y : Y), g • y = y → η g = 1)
    {σ : Representation ℝ G (ℝ ⊗[ℚ] singularCohomologyB ℚ Y ℚ 2)}
    (hσ : ∀ g (r : ℝ) x, σ g (r ⊗ₜ x) = r ⊗ₜ cohomologyRep G Y 2 g x) (χ : G →* Circle) :
    (eigenMultiplicity (χ * η) 1 : ℤ) *
        ((Oriented.selfPairing hO (k := 2) rfl).baseChange ℝ).signatureOn
          (LinearMap.BilinForm.eigenPart χ σ 1) =
      (eigenMultiplicity χ 1 : ℤ) *
        ((Oriented.selfPairing hO (k := 2) rfl).baseChange ℝ).signatureOn
          (LinearMap.BilinForm.eigenPart (χ * η) σ 1) := by
  classical
  rcases isEmpty_or_nonempty Y with hY | hY
  · have : IsEmpty ((TopCat.toSSet.obj (TopCat.of Y)).obj
        (Opposite.op (SimplexCategory.mk 2))) :=
      ⟨fun e => hY.false (SingularSimplex.toMap e (stdSimplex.vertex 0))⟩
    have : Subsingleton (singularCohomologyB ℚ Y ℚ 2) := ⟨fun a b => by
      obtain ⟨φ, hφ, rfl⟩ := exists_cocycleClass_eq a
      obtain ⟨ψ, hψ, rfl⟩ := exists_cocycleClass_eq b
      obtain rfl : φ = ψ := funext fun e => isEmptyElim e
      rfl⟩
    have hsub : ∀ x : ℝ ⊗[ℚ] singularCohomologyB ℚ Y ℚ 2, x = 0 := fun x => by
      induction x using TensorProduct.induction_on with
      | zero => rfl
      | tmul r x => rw [Subsingleton.elim x 0, TensorProduct.tmul_zero]
      | add x y hx hy => rw [hx, hy, add_zero]
    have hbot : ∀ A : Submodule ℝ (ℝ ⊗[ℚ] singularCohomologyB ℚ Y ℚ 2), A = ⊥ := fun A =>
      (Submodule.eq_bot_iff A).2 fun x _ => hsub x
    rw [hbot (LinearMap.BilinForm.eigenPart χ σ 1),
      hbot (LinearMap.BilinForm.eigenPart (χ * η) σ 1), LinearMap.BilinForm.signatureOn_bot]
    simp
  have hX : ∀ x : Y, ∃ Φ : OpenPartialHomeomorph Y (EuclideanSpace ℝ (Fin 4)), x ∈ Φ.source :=
    fun x => (hO x).imp fun _ h => h.1
  have hM : TopManifold.IsTopologicalManifold 4 Y :=
    ⟨inferInstance, inferInstance, fun x => Or.inl (hX x)⟩
  have hgO : ∀ g : G, MapsOrientation (translation (X := Y) g) O O := fun g => hg g
  obtain ⟨z, hz⟩ := exists_isOrientedFundamentalChain hO (K := Set.univ) isCompact_univ
  obtain ⟨δ, hδ, h⟩ := exists_radius_nerve_signature_eq hX hO hgO hz η hη
  obtain ⟨N⟩ := exists_nerve hM hδ
  have hmid : ∀ χ' : G →* Circle, (eigenMultiplicity χ' 1 : ℤ) *
      (realForm (∑ g, (χ' g : ℂ) • (translatedForm (symmetrise (cupMatrix N z))
        (translations N) g).map (Rat.castHom ℂ))).signatureOn
          (cycles ((coboundary N 4).map (Rat.castHom ℂ))) =
      2 * ((Oriented.selfPairing hO (k := 2) rfl).baseChange ℝ).signatureOn
        (LinearMap.BilinForm.eigenPart χ' σ 1) := fun χ' => by
    rw [← mult_mul_signatureOn_translated N hO hgO hz hσ χ', signatureOn_cycles_middle
      (isHermitian_sum_translatedForm (transpose_symmetrise _) _ χ') (k := 2) rfl fun i j hij => by
        rw [Matrix.sum_apply] at hij
        obtain ⟨g, -, hg⟩ := Finset.exists_ne_zero_of_sum_ne_zero hij
        refine degree_add_of_translatedForm (z := z) (g := g) fun h0 => hg ?_
        rw [Matrix.smul_apply, Matrix.map_apply, h0, map_zero, smul_zero]]
    congr 3
    exact Matrix.ext fun i j => by simp [Matrix.sum_apply]
  have h2 := hmid (χ * η)
  rw [h δ N hδ le_rfl χ] at h2
  refine mul_left_cancel₀ (two_ne_zero (α := ℤ)) ?_
  linear_combination (eigenMultiplicity χ 1 : ℤ) * h2 -
    (eigenMultiplicity (χ * η) 1 : ℤ) * hmid χ

/-- **The weighted signatures of a character and its twist.** -/
theorem mult_mul_signatureOn_weighted_sub (hO : IsOrientation O)
    (hg : ∀ g : G, MapsOrientation ((Homeomorph.smul g : Y ≃ₜ Y) : C(Y, Y)) O O)
    (η : G →* Circle) (hη : ∀ (g : G) (y : Y), g • y = y → η g = 1) (χ : G →* Circle)
    {q q' : MonoidAlgebra ℚ G} (he : q.mapDomain (·⁻¹) = q) (he' : q'.mapDomain (·⁻¹) = q')
    (hq : ∀ (U : Type) [AddCommGroup U] [Module ℝ U] [FiniteDimensional ℝ U]
      (C : LinearMap.BilinForm ℝ U) (τ : Representation ℝ G U), C.IsSymm →
      (∀ g x y, C (τ g x) (τ g y) = C x y) →
        LinearMap.BilinForm.signatureOn (C.compl₂ (τ.asAlgebraHom
            (MonoidAlgebra.mapRingHom G (Rat.castHom ℝ) q))) ⊤ =
          C.signatureOn ⊤ - 2 * C.signatureOn (LinearMap.BilinForm.eigenPart χ τ 1))
    (hq' : ∀ (U : Type) [AddCommGroup U] [Module ℝ U] [FiniteDimensional ℝ U]
      (C : LinearMap.BilinForm ℝ U) (τ : Representation ℝ G U), C.IsSymm →
      (∀ g x y, C (τ g x) (τ g y) = C x y) →
        LinearMap.BilinForm.signatureOn (C.compl₂ (τ.asAlgebraHom
            (MonoidAlgebra.mapRingHom G (Rat.castHom ℝ) q'))) ⊤ =
          C.signatureOn ⊤ - 2 * C.signatureOn (LinearMap.BilinForm.eigenPart (χ * η) τ 1)) :
    let B := Oriented.selfPairing hO (k := 2) rfl
    let ρ := cohomologyRep G Y 2
    (eigenMultiplicity (χ * η) 1 : ℤ) * ((B.weighted ρ q).signatureOn ⊤ - B.signatureOn ⊤) =
      (eigenMultiplicity χ 1 : ℤ) * ((B.weighted ρ q').signatureOn ⊤ - B.signatureOn ⊤) := by
  intro B ρ
  have := Oriented.finiteDimensional_middle hO (by norm_num) (show 2 + 2 = 4 from rfl)
  obtain ⟨σ, hCs, hCσ, hσ, hw⟩ := LinearMap.BilinForm.exists_realification
    (B := B) (ρ := ρ) (Oriented.selfPairing_isSymm hO rfl even_two)
    fun g => Oriented.selfPairing_cohomologyRep hO hg rfl g
  have h1 := hw 1 (by simp [MonoidAlgebra.one_def, MonoidAlgebra.mapDomain_single])
  rw [LinearMap.BilinForm.weighted_one, map_one, map_one, Module.End.one_eq_id,
    LinearMap.compl₂_id] at h1
  rw [hw q he, hw q' he', h1, hq _ _ σ hCs hCσ, hq' _ _ σ hCs hCσ]
  have key := mult_mul_signatureOn_eigenPart hO hg η hη hσ χ
  linear_combination (-2 : ℤ) * key

end FarTopology.CG

end
