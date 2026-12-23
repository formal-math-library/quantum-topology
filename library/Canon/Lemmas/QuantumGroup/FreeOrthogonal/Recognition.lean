import Canon.Lemmas.QuantumGroup.CompactMatrix.Coefficient
import Canon.Lemmas.QuantumGroup.CompactMatrix.Isomorphism
import Canon.Lemmas.QuantumGroup.FreeOrthogonal.Generated
import Canon.Lemmas.QuantumGroup.FreeOrthogonal.SpinCorep

/-!
# Recognition of free orthogonal quantum groups

Let `v` be a corepresentation of a compact matrix quantum group `G` which is a model of a cup
datum `D` and whose tensor powers span the entries of the fundamental matrix.  Then `v` satisfies
the relations of `O⁺(F)` for the transpose `F` of the matrix of `D`, and the resulting morphism of
coefficient algebras is bijective: the entries of the irreducible pieces of the tensor powers are
linearly independent in `G` and span the coefficient algebra of `O⁺(F)`.

## Main results

* `FreeOrth.isIsomorphic_freeOrthogonal`: `O⁺(F)` is isomorphic to `G`.
-/

noncomputable section

namespace FreeOrth

open Matrix CompactMatrixQuantumGroup QuantumHaar CStarAlgebra

universe u

variable {n m : ℕ}

/-- The transpose of the matrix of a cup datum is admissible with constant `beta`. -/
theorem CupData.transpose_mul_map_star (D : CupData n) :
    D.matᵀ * D.matᵀ.map star = (D.beta : ℂ) • 1 := by
  rw [transpose_map, ← transpose_mul]
  exact (congrArg Matrix.transpose D.conj_mul).trans (by rw [transpose_smul, transpose_one])

/-- The transpose of the matrix of a cup datum has squared norm one. -/
theorem CupData.trace_transpose_mat (D : CupData n) : (D.matᵀᴴ * D.matᵀ).trace = 1 := by
  rw [show D.matᵀᴴ * D.matᵀ = (D.mat * D.matᴴ)ᵀ from (transpose_mul _ _).symm,
    Matrix.trace_transpose, trace_mul_comm, D.trace_eq_one]

/-- The transpose of the matrix of a cup datum is invertible. -/
theorem CupData.isUnit_transpose (D : CupData n) : IsUnit D.matᵀ := by
  refine .of_mul_eq_one ((D.beta : ℂ)⁻¹ • D.matᵀ.map star) ?_
  rw [Matrix.mul_smul, D.transpose_mul_map_star, smul_smul,
    inv_mul_cancel₀ (by exact_mod_cast D.beta_ne), one_smul]

/-- A unitary fixing the vector of a cup datum satisfies the relation `u F = F ū` for the
transpose `F` of its matrix. -/
theorem mul_transpose_of_fixed {A : Type*} [Ring A] [StarRing A] [Algebra ℂ A] [StarModule ℂ A]
    (D : CupData n) {u : Matrix (Fin n) (Fin n) A} (hu : u ∈ unitary (Matrix (Fin n) (Fin n) A))
    (h : ∀ i j, ∑ a, ∑ b, D.mat a b • (u i a * u j b) = algebraMap ℂ A (D.mat i j)) :
    u * scalarMat A D.matᵀ = scalarMat A D.matᵀ * u.map star := by
  have hfix : u * scalarMat A D.mat * uᵀ = scalarMat A D.mat := by
    ext i j
    rw [scalarMat_apply, ← h i j, Matrix.mul_apply, Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Matrix.mul_apply, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [transpose_apply, scalarMat_apply, ← Algebra.commutes, Algebra.smul_def, mul_assoc]
  have h₁ : uᴴ * scalarMat A D.mat = scalarMat A D.mat * uᵀ := by
    conv_lhs => rw [← hfix, ← Matrix.mul_assoc, ← Matrix.mul_assoc]
    rw [← star_eq_conjTranspose, (Unitary.mem_iff.1 hu).1, Matrix.one_mul]
  have h₂ : scalarMat A D.matᴴ * u = u.map star * scalarMat A D.matᴴ := by
    have e := congrArg conjTranspose h₁
    rwa [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose,
      ← scalarMat_conjTranspose, show uᵀᴴ = u.map star from rfl] at e
  have hl : D.matᵀ * D.matᴴ = (D.beta : ℂ) • 1 := D.transpose_mul_conjTranspose
  have hr : D.matᴴ * D.matᵀ = (D.beta : ℂ) • 1 := by
    rw [show D.matᴴ = (D.mat.map star)ᵀ from rfl, ← transpose_mul]
    exact (congrArg Matrix.transpose D.mul_conj).trans (by rw [transpose_smul, transpose_one])
  set S := scalarMat A D.matᵀ
  have e₁ : S * scalarMat A D.matᴴ = (D.beta : ℂ) • 1 := by
    rw [← scalarMat_mul, hl, scalarMat_smul, scalarMat_one]
  have e₂ : scalarMat A D.matᴴ * S = (D.beta : ℂ) • 1 := by
    rw [← scalarMat_mul, hr, scalarMat_smul, scalarMat_one]
  have key : S * (scalarMat A D.matᴴ * u) * S = S * (u.map star * scalarMat A D.matᴴ) * S := by
    rw [h₂]
  rw [← Matrix.mul_assoc S, e₁, Matrix.smul_mul, Matrix.one_mul, Matrix.smul_mul,
    ← Matrix.mul_assoc S, Matrix.mul_assoc (S * u.map star), e₂, Matrix.mul_smul,
    Matrix.mul_one] at key
  exact smul_right_injective _ (by exact_mod_cast D.beta_ne) key

variable {G : CompactMatrixQuantumGroup.{u} m}

/-- The entries of the irreducible pieces of a model are linearly independent. -/
theorem linearIndependent_spinRep {D : CupData n} (hn : 2 ≤ n)
    {v : Matrix (Fin n) (Fin n) G.carrier} (hv : IsCorepMat G v) (hD : IsTLModel D v) :
    LinearIndependent ℂ fun p : Σ k, Fin (spinDim D k) × Fin (spinDim D k) =>
      spinRep D v p.1 p.2.1 p.2.2 := by
  obtain ⟨h, hh, hl⟩ := G.exists_invariantState
  have hd := dense_goodSpan hh hl (v := G.fund) G.comul_fund
    (Unitary.isUnit_coe (U := ⟨_, G.fund_mem_unitary⟩)) G.isUnit_fund_map_star G.dense_adjoin
  have hirr := isIrreducibleFamily_spinRep D hv.unitary hD.le_intertwiners hn hD.intertwiners_le
  have hcorep : ∀ k, IsCorepMat G (spinRep D v k) := fun k =>
    ((hv.wordPow_of k).compress (spinIso_isometry D k)
      (hD.le_intertwiners k k (spinProj_mem_TL D k))).1
  rw [linearIndependent_iff']
  rintro s g hsum ⟨k, b, i⟩ hp
  have hi : IsIrred (spinRep D v k) := ⟨hirr.nonempty k, hirr.eq_smul_one k⟩
  obtain ⟨ℓ, hℓ, hℓ0⟩ := hi.exists_dual hh hl
    (hi.isGood hh hl hd (hcorep k).comul_apply (hcorep k).unitary) b i
  have h0 := congrArg ℓ hsum
  rw [map_sum, map_zero, Finset.sum_eq_single ⟨k, b, i⟩ ?_ fun hn' => absurd hp hn'] at h0
  · simpa [hℓ] using h0
  rintro ⟨l, c, j⟩ _ hne
  rw [map_smul]
  rcases eq_or_ne l k with rfl | hlk
  · rw [hℓ, if_neg fun h' => hne (by obtain ⟨rfl, rfl⟩ := h'; rfl), smul_zero]
  · rw [hℓ0 _ _ (hcorep l).comul_apply (fun T hT => hirr.eq_zero l k hlk T hT) c j, smul_zero]

/-- A morphism that sends the entries of `u` to those of `v` does so for the tensor powers. -/
theorem map_wordPow_apply {A B : Type*} [Ring A] [Algebra ℂ A] [Star A] [Ring B] [Algebra ℂ B]
    [Star B] (π : A →⋆ₐ[ℂ] B) {u : Matrix (Fin n) (Fin n) A} {v : Matrix (Fin n) (Fin n) B}
    (h : ∀ a b, π (u a b) = v a b) {k : ℕ} (I J : Fin k → Fin n) :
    π (wordPow u k I J) = wordPow v k I J := by
  simp [wordPow_apply, map_list_prod, List.map_ofFn, Function.comp_def, h]

/-- A corepresentation `v` that fixes the vector of a cup datum and whose tensor powers span the
entries of the fundamental matrix exhibits `G` as `O⁺(F)`, when the morphism with the entries of
`v` as values is injective on the coefficients of `O⁺(F)`. -/
theorem isIsomorphic_freeOrthogonal_of_injective {D : CupData n}
    {v : Matrix (Fin n) (Fin n) G.carrier} (hv : IsCorepMat G v)
    (hfix : ∀ i j, ∑ a, ∑ b, D.mat a b • (v i a * v j b) = algebraMap ℂ _ (D.mat i j))
    (hgen : ∀ i j, G.fund i j ∈ Submodule.span ℂ
      (Set.range fun p : Σ k, (Fin k → Fin n) × (Fin k → Fin n) => wordPow v p.1 p.2.1 p.2.2))
    {F : GL (Fin n) ℂ} (hF : (F : Matrix (Fin n) (Fin n) ℂ) = D.matᵀ)
    (hinj : ∀ π : (freeOrthogonal F).carrier →⋆ₐ[ℂ] G.carrier,
      (∀ a b, π ((freeOrthogonal F).fund a b) = v a b) →
        ∀ x ∈ (freeOrthogonal F).coefficientAlgebra, π x = 0 → x = 0) :
    IsIsomorphic (freeOrthogonal F) G := by
  set O := freeOrthogonal F
  have hb : ∀ r ∈ FreeOrthogonal.relations F,
      FreeStarAlgebra.eval (fun p : Fin n × Fin n => v p.1 p.2) r = 0 :=
    (FreeOrthogonal.eval_relations_iff F _).2 ⟨hv.unitary, by
      change v * scalarMat G.carrier (F : Matrix (Fin n) (Fin n) ℂ) =
        scalarMat G.carrier (F : Matrix (Fin n) (Fin n) ℂ) * v.map star
      rw [hF]
      exact mul_transpose_of_fixed D hv.unitary hfix⟩
  set π : O.carrier →⋆ₐ[ℂ] G.carrier :=
    UniversalCStarAlgebra.lift (FreeOrthogonal.isBoundedRelations F) _ hb
  have hπ : ∀ a b, π (O.fund a b) = v a b := fun a b =>
    UniversalCStarAlgebra.lift_gen _ _ hb (a, b)
  have hmem : ∀ x : O.coefficientAlgebra, π x ∈ G.coefficientAlgebra := fun x =>
    StarAlgebra.adjoin_le (S := G.coefficientAlgebra.comap π) (by
      rintro _ ⟨p, rfl⟩
      change π (O.fund p.1 p.2) ∈ G.coefficientAlgebra
      rw [hπ]
      exact mem_coefficientAlgebra_of_isCorepMat hv p.1 p.2) x.2
  set φ : O.coefficientAlgebra →⋆ₐ[ℂ] G.coefficientAlgebra :=
    (π.comp O.coefficientAlgebra.subtype).codRestrict G.coefficientAlgebra hmem
  have hsurj : Function.Surjective φ := by
    have hle : G.coefficientAlgebra ≤ O.coefficientAlgebra.map π := by
      refine StarAlgebra.adjoin_le ?_
      rintro _ ⟨p, rfl⟩
      refine (Submodule.span_le (p := (O.coefficientAlgebra.map π).toSubalgebra.toSubmodule)).2 ?_
        (hgen p.1 p.2)
      rintro _ ⟨q, rfl⟩
      exact ⟨_, list_prod_mem fun x hx => by
        obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hx
        exact O.fund_mem_coefficientAlgebra _ _, map_wordPow_apply π hπ _ _⟩
    intro y
    obtain ⟨x, hx, hxy⟩ := hle y.2
    exact ⟨⟨x, hx⟩, Subtype.ext hxy⟩
  have hφ : Function.Injective φ := (injective_iff_map_eq_zero φ).2 fun x hx =>
    Subtype.ext (hinj π hπ x x.2 (congrArg Subtype.val hx))
  refine IsIsomorphic.of_fund (StarAlgEquiv.ofBijective φ ⟨hφ, hsurj⟩) fun i j => ?_
  change G.comul (π (O.fund i j)) =
    ∑ l, CStarMinTensor.tmul (π (O.fund i l)) (π (O.fund l j))
  simp only [hπ]
  exact hv.comul_apply i j

/-- **Recognition of `O⁺(F)`.** -/
theorem isIsomorphic_freeOrthogonal {D : CupData n} (hn : 2 ≤ n)
    {v : Matrix (Fin n) (Fin n) G.carrier} (hv : IsCorepMat G v) (hD : IsTLModel D v)
    (hfix : ∀ i j, ∑ a, ∑ b, D.mat a b • (v i a * v j b) = algebraMap ℂ _ (D.mat i j))
    (hgen : ∀ i j, G.fund i j ∈ Submodule.span ℂ
      (Set.range fun p : Σ k, (Fin k → Fin n) × (Fin k → Fin n) => wordPow v p.1 p.2.1 p.2.2))
    {F : GL (Fin n) ℂ} (hF : (F : Matrix (Fin n) (Fin n) ℂ) = D.matᵀ) :
    IsIsomorphic (freeOrthogonal F) G := by
  have : NeZero n := ⟨by omega⟩
  refine isIsomorphic_freeOrthogonal_of_injective hv hfix hgen hF fun π hπ x hx hx0 => ?_
  have hspin : ∀ k i j, π (spinRep D (freeOrthogonal F).fund k i j) = spinRep D v k i j := by
    intro k i j
    have e : (spinRep D (freeOrthogonal F).fund k).map π = spinRep D v k := by
      rw [spinRep, spinRep, compress, compress, Matrix.map_mul, Matrix.map_mul, map_scalarMat,
        map_scalarMat, show (wordPow (freeOrthogonal F).fund k).map π = wordPow v k from
          Matrix.ext (map_wordPow_apply π hπ)]
    exact congrFun (congrFun e i) j
  have hDF : D.mat = (1 : ℂ) • (F : Matrix (Fin n) (Fin n) ℂ)ᵀ := by
    rw [one_smul, hF, transpose_transpose]
  have hFc : (F : Matrix (Fin n) (Fin n) ℂ) * (F : Matrix (Fin n) (Fin n) ℂ).map star =
      (D.beta : ℂ) • 1 := by rw [hF, D.transpose_mul_map_star]
  have hO := isTLModel_freeOrthogonal D.beta_ne one_ne_zero hFc hDF
  set f := fun p : Σ k, Fin (spinDim D k) × Fin (spinDim D k) =>
    spinRep D (freeOrthogonal F).fund p.1 p.2.1 p.2.2
  have hspan : x ∈ Submodule.span ℂ (Set.range f) := by
    refine Submodule.span_le.2 ?_ (mem_wordSpan_of_mem_adjoin _
      (star_apply_mem_span F.isUnit (freeOrthogonal_fund_mul_scalar F)) hx)
    rintro _ ⟨q, rfl⟩
    exact (isGenerated_spinRep_wordPow D hO.unitary hO.le_intertwiners hn hO.intertwiners_le
      q.1).entry_mem (M := Submodule.span ℂ (Set.range f))
        (fun k i j => Submodule.subset_span ⟨⟨k, i, j⟩, rfl⟩) _ _
  obtain ⟨c, hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1 hspan
  have hc0 : c = 0 := by
    refine linearIndependent_iff.1 (linearIndependent_spinRep hn hv hD) c ?_
    rw [← hx0, ← hc, map_finsuppSum, Finsupp.linearCombination_apply]
    simp [f, hspin]
  rw [← hc, hc0, Finsupp.sum_zero_index]

end FreeOrth
