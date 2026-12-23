/-
The Drinfeld centre of graded vector spaces as the image of graded vector spaces by a unitary
equivalence, and the toric code as the centre of super vector spaces.
-/
import Canon.Lemmas.Matrix.RowGram
import Canon.Lemmas.CategoryTheory.EquivalenceOfChoice
import Canon.Lemmas.TensorCat.VecG.HalfBraidingMatrix
import Canon.Lemmas.TensorCat.VecG.CenterEmbedding
import Canon.Lemmas.TensorCat.VecG.Unitary
import Canon.Lemmas.TensorCat.EquivalenceUnder

/-!
# A unitary equivalence from the Drinfeld centre of graded vector spaces

Let `G` be a commutative group, `H` a group, `φ : H →* G` a homomorphism and
`σ : H →* G →* ℂˣ` a pairing, and let `centerLift φ σ` be the functor from the `H`-graded
vector spaces to the Drinfeld centre of the `G`-graded vector spaces.  Suppose it is an
equivalence, and that for an element `u₀` of `G` the pairing with `u₀` takes the values `1`
and `-1` and, with `φ`, separates the elements of `H`.

An object `X` of the centre carries the matrix `T` of its half-braiding at the line of degree
`u₀`, an involution, and the positive definite matrix `rowGram T`, the square root of `T * Tᴴ`.
These positive matrices are multiplicative for the tensor product of the centre.  Every `X` is
the image of an `H`-graded vector space by an isomorphism that is isometric for `rowGram T`
(`TensorCat.VecG.exists_isometric_iso`), and the inverse of `centerLift φ σ` built from such
isomorphisms has unitary unit and tensor comparison maps for the conjugate transpose of
matrices.

## Main definitions

* `TensorCat.VecG.isometricEquivalence`: the equivalence with functor `centerLift φ σ` whose
  counit isomorphisms are isometric.

## Main results

* `TensorCat.VecG.dagger_μ_isometricEquivalence_inverse`,
  `TensorCat.VecG.dagger_ε_isometricEquivalence_inverse`: the inverse has unitary tensor and
  unit comparison maps.
* `TensorCat.VecG.exists_unitary_equivalence_center_toric`: a braided equivalence from the
  Drinfeld centre of the pointed model of super vector spaces to the toric code, with unitary
  comparison maps, that carries the canonical embedding of super vector spaces in their centre
  to the diagonal embedding in the toric code.
-/

universe v₁ v₂

open CategoryTheory MonoidalCategory

namespace TensorCat

namespace VecG

open groupCohomology DrinfeldCenter Matrix

open scoped ComplexOrder

section Isometric

variable {H : Type v₁} [Group H] {G : Type v₂} [CommGroup G] {ωH : mulCocycles₃ H ℂˣ}
  (φ : CocycleHom ωH (1 : mulCocycles₃ G ℂˣ)) (σ : H →* G →* ℂˣ) (u₀ : G)

/-- A matrix on the basis of an object that commutes with the diagonal matrix of the pairing
with `u₀` and with the diagonal projections on the degrees of the target group preserves the
degrees of the source group, when these are separated by the homomorphism and the pairing
with `u₀`. -/
theorem preservesDeg_of_commute_diagonal [DecidableEq G]
    (hsep : ∀ x y : H, φ.toMonoidHom x = φ.toMonoidHom y → σ x u₀ = σ y u₀ → x = y)
    (A : VecG ℂ ωH) (N : Matrix A.ι A.ι ℂ)
    (hD : N * Matrix.diagonal (fun i => (σ (A.deg i) u₀ : ℂ)) =
      Matrix.diagonal (fun i => (σ (A.deg i) u₀ : ℂ)) * N)
    (hE : ∀ b : G,
      N * Matrix.diagonal (fun i => if φ.toMonoidHom (A.deg i) = b then (1 : ℂ) else 0) =
        Matrix.diagonal (fun i => if φ.toMonoidHom (A.deg i) = b then (1 : ℂ) else 0) * N) :
    PreservesDeg A.deg A.deg N := by
  intro i j hij
  by_cases h1 : φ.toMonoidHom (A.deg i) = φ.toMonoidHom (A.deg j)
  · have h2 : σ (A.deg i) u₀ ≠ σ (A.deg j) u₀ := fun h => hij (hsep _ _ h1 h)
    have h3 := congrFun (congrFun hD i) j
    rw [Matrix.mul_diagonal, Matrix.diagonal_mul] at h3
    have h4 : ((σ (A.deg i) u₀ : ℂ) - (σ (A.deg j) u₀ : ℂ)) * N i j = 0 := by
      rw [sub_mul, ← h3]
      ring
    rcases mul_eq_zero.1 h4 with h5 | h5
    · exact absurd (Units.ext (sub_eq_zero.1 h5)) h2
    · exact h5
  · have h3 := congrFun (congrFun (hE (φ.toMonoidHom (A.deg i))) i) j
    rw [Matrix.mul_diagonal, Matrix.diagonal_mul, if_pos rfl, if_neg (Ne.symm h1), mul_zero,
      one_mul] at h3
    exact h3.symm

/-- Every object `X` of the centre is the image of an object `A` under the functor to the
centre by an isomorphism whose matrix `M` is isometric for the positive matrix of the
half-braiding of `X` at `u₀`: `M * rowGram (halfMat X u₀) * Mᴴ = 1`. -/
theorem exists_isometric_iso
    (hσ : ∀ h : H, (σ h u₀ : ℂ) = 1 ∨ (σ h u₀ : ℂ) = -1)
    (hsep : ∀ x y : H, φ.toMonoidHom x = φ.toMonoidHom y → σ x u₀ = σ y u₀ → x = y)
    [(centerLift φ σ).EssSurj] (X : DrinfeldCenter (VecG ℂ (1 : mulCocycles₃ G ℂˣ))) :
    ∃ (A : VecG ℂ ωH) (η : (centerLift φ σ).obj A ≅ X),
      mat ((forget _).map η.hom) * rowGram (halfMat X u₀) *
        (mat ((forget _).map η.hom))ᴴ = 1 := by
  classical
  obtain ⟨A, ⟨θ⟩⟩ : ∃ A, Nonempty ((centerLift φ σ).obj A ≅ X) :=
    ⟨_, ⟨(centerLift φ σ).objObjPreimageIso X⟩⟩
  obtain ⟨M, hM⟩ : ∃ M : Matrix A.ι ((forget _).obj X).ι ℂ,
      M = mat ((forget _).map θ.hom) := ⟨_, rfl⟩
  obtain ⟨L, hL⟩ : ∃ L : Matrix ((forget _).obj X).ι A.ι ℂ,
      L = mat ((forget _).map θ.inv) := ⟨_, rfl⟩
  have hML : M * L = 1 := by
    have h := congrArg (fun f => mat ((forget _).map f)) θ.hom_inv_id
    rw [hM, hL]
    exact h
  have hLM : L * M = 1 := by
    have h := congrArg (fun f => mat ((forget _).map f)) θ.inv_hom_id
    rw [hM, hL]
    exact h
  obtain ⟨T, hT⟩ : ∃ T : Matrix ((forget _).obj X).ι ((forget _).obj X).ι ℂ,
      T = halfMat X u₀ := ⟨_, rfl⟩
  obtain ⟨D, hD⟩ : ∃ D : Matrix A.ι A.ι ℂ,
      D = Matrix.diagonal (fun i => (σ (A.deg i) u₀ : ℂ)) := ⟨_, rfl⟩
  have hMT : M * T = D * M := by
    have h := mat_mul_halfMat θ.hom u₀
    rw [hM, hT, hD]
    refine h.trans ?_
    congr 1
    exact Matrix.ext fun (i j : A.ι) =>
      (halfMat_liftObj φ σ A u₀ i j).trans (by rw [Matrix.diagonal_apply])
  have hDD : D * D = 1 := by
    rw [hD, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1
    funext i
    rcases hσ (A.deg i) with h | h <;> rw [h] <;> norm_num
  have hDH : Dᴴ = D := by
    rw [hD, Matrix.diagonal_conjTranspose]
    congr 1
    funext i
    change star (σ (A.deg i) u₀ : ℂ) = _
    rcases hσ (A.deg i) with h | h <;> rw [h] <;> simp
  have hTT : T * T = 1 := by
    have h1 : T = L * D * M := by
      rw [Matrix.mul_assoc, ← hMT, ← Matrix.mul_assoc, hLM, Matrix.one_mul]
    calc T * T = L * D * M * (L * D * M) := by rw [← h1]
      _ = L * D * (M * L) * D * M := by simp only [Matrix.mul_assoc]
      _ = L * (D * D) * M := by rw [hML, Matrix.mul_one, Matrix.mul_assoc L D D]
      _ = 1 := by rw [hDD, Matrix.mul_one, hLM]
  have hg : T * rowGram T = rowGram T * Tᴴ := mul_rowGram hTT
  have hK : (M * rowGram T * Mᴴ).PosDef := by
    refine (rowGram_posDef hTT).mul_mul_conjTranspose_same ?_
    intro v w hvw
    have h := congrArg (fun z => Matrix.vecMul z L) hvw
    simpa [Matrix.vecMul_vecMul, hML] using h
  obtain ⟨K, hKdef⟩ : ∃ K : Matrix A.ι A.ι ℂ, K = M * rowGram T * Mᴴ := ⟨_, rfl⟩
  rw [← hKdef] at hK
  have hKD : K * D = D * K := by
    have h1 : Mᴴ * D = Tᴴ * Mᴴ := by
      rw [← hDH, ← Matrix.conjTranspose_mul, ← hMT, Matrix.conjTranspose_mul]
    calc K * D = M * rowGram T * (Mᴴ * D) := by rw [hKdef, Matrix.mul_assoc]
      _ = M * (rowGram T * Tᴴ) * Mᴴ := by rw [h1]; simp only [Matrix.mul_assoc]
      _ = M * T * rowGram T * Mᴴ := by rw [← hg]; simp only [Matrix.mul_assoc]
      _ = D * K := by rw [hMT, hKdef]; simp only [Matrix.mul_assoc]
  obtain ⟨EX, hEX⟩ : ∃ EX : G → Matrix ((forget _).obj X).ι ((forget _).obj X).ι ℂ,
      EX = fun b => Matrix.diagonal
        (fun x => if ((forget _).obj X).deg x = b then (1 : ℂ) else 0) := ⟨_, rfl⟩
  obtain ⟨EA, hEA⟩ : ∃ EA : G → Matrix A.ι A.ι ℂ,
      EA = fun b => Matrix.diagonal
        (fun i => if φ.toMonoidHom (A.deg i) = b then (1 : ℂ) else 0) := ⟨_, rfl⟩
  have hEXH : ∀ b, (EX b)ᴴ = EX b := by
    intro b
    rw [hEX, Matrix.diagonal_conjTranspose]
    congr 1
    funext x
    change star (if ((forget _).obj X).deg x = b then (1 : ℂ) else 0) = _
    split_ifs <;> simp
  have hEAH : ∀ b, (EA b)ᴴ = EA b := by
    intro b
    rw [hEA, Matrix.diagonal_conjTranspose]
    congr 1
    funext i
    change star (if φ.toMonoidHom (A.deg i) = b then (1 : ℂ) else 0) = _
    split_ifs <;> simp
  have hMdeg : ∀ b, M * EX b = EA b * M := by
    intro b
    rw [hEX, hEA]
    refine Matrix.ext fun i x => ?_
    rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
    by_cases h : φ.toMonoidHom (A.deg i) = ((forget _).obj X).deg x
    · rw [h, mul_comm]
    · have h0 : M i x = 0 := by
        rw [hM]
        exact mat_eq_zero ((forget _).map θ.hom) h
      rw [h0, zero_mul, mul_zero]
  have hTdeg : ∀ b, T * EX b = EX b * T := by
    intro b
    rw [hEX]
    refine Matrix.ext fun x x' => ?_
    rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
    by_cases h : ((forget _).obj X).deg x = ((forget _).obj X).deg x'
    · rw [h, mul_comm]
    · rw [hT, halfMat_eq_zero X u₀ h, zero_mul, mul_zero]
  have hTHdeg : ∀ b, Tᴴ * EX b = EX b * Tᴴ := by
    intro b
    have h := congrArg Matrix.conjTranspose (hTdeg b)
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hEXH] at h
    exact h.symm
  have hgdeg : ∀ b, rowGram T * EX b = EX b * rowGram T := by
    intro b
    refine (commute_rowGram (T := T) (E := EX b) ?_).eq
    change T * Tᴴ * EX b = EX b * (T * Tᴴ)
    rw [Matrix.mul_assoc, hTHdeg, ← Matrix.mul_assoc, hTdeg, Matrix.mul_assoc]
  have hKE : ∀ b, K * EA b = EA b * K := by
    intro b
    have h1 : Mᴴ * EA b = EX b * Mᴴ := by
      have h := congrArg Matrix.conjTranspose (hMdeg b)
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hEXH, hEAH] at h
      exact h.symm
    calc K * EA b = M * rowGram T * (Mᴴ * EA b) := by rw [hKdef, Matrix.mul_assoc]
      _ = M * (rowGram T * EX b) * Mᴴ := by rw [h1]; simp only [Matrix.mul_assoc]
      _ = M * EX b * rowGram T * Mᴴ := by rw [hgdeg]; simp only [Matrix.mul_assoc]
      _ = EA b * K := by rw [hMdeg, hKdef]; simp only [Matrix.mul_assoc]
  obtain ⟨C, C', hCC', hC'C, hCK, hcomm⟩ := hK.exists_normalizer
  have hCdeg : PreservesDeg A.deg A.deg C :=
    preservesDeg_of_commute_diagonal φ σ u₀ hsep A C
      (by rw [← hD]; exact (hcomm D hKD).1)
      (fun b => by
        have h := (hcomm (EA b) (hKE b)).1
        rw [hEA] at h
        exact h)
  have hC'deg : PreservesDeg A.deg A.deg C' :=
    preservesDeg_of_commute_diagonal φ σ u₀ hsep A C'
      (by rw [← hD]; exact (hcomm D hKD).2)
      (fun b => by
        have h := (hcomm (EA b) (hKE b)).2
        rw [hEA] at h
        exact h)
  let cIso : A ≅ A :=
    { hom := ofMat C hCdeg
      inv := ofMat C' hC'deg
      hom_inv_id := mat_injective (by rw [mat_comp, mat_ofMat, mat_ofMat, hCC', mat_id])
      inv_hom_id := mat_injective (by rw [mat_comp, mat_ofMat, mat_ofMat, hC'C, mat_id]) }
  refine ⟨A, (centerLift φ σ).mapIso cIso ≪≫ θ, ?_⟩
  have h1 : mat ((forget _).map ((centerLift φ σ).mapIso cIso ≪≫ θ).hom) = C * M := by
    rw [hM]
    rfl
  rw [h1, ← hT]
  calc C * M * rowGram T * (C * M)ᴴ = C * (M * rowGram T * Mᴴ) * Cᴴ := by
        rw [Matrix.conjTranspose_mul]
        simp only [Matrix.mul_assoc]
    _ = 1 := by rw [← hKdef, hCK]

end Isometric

section Inverse

open Functor.LaxMonoidal Functor.OplaxMonoidal
open scoped Kronecker

variable {H : Type v₁} [Group H] {G : Type v₂} [CommGroup G] {ωH : mulCocycles₃ H ℂˣ}
  (φ : CocycleHom ωH (1 : mulCocycles₃ G ℂˣ)) (σ : H →* G →* ℂˣ) (u₀ : G)
  (hσ : ∀ h : H, (σ h u₀ : ℂ) = 1 ∨ (σ h u₀ : ℂ) = -1)
  (hsep : ∀ x y : H, φ.toMonoidHom x = φ.toMonoidHom y → σ x u₀ = σ y u₀ → x = y)
  [(centerLift φ σ).Full] [(centerLift φ σ).EssSurj]

/-- An equivalence with functor `centerLift φ σ` whose counit isomorphisms are isometric for
the positive matrices of the half-braidings at `u₀`. -/
noncomputable def isometricEquivalence :
    VecG ℂ ωH ≌ DrinfeldCenter (VecG ℂ (1 : mulCocycles₃ G ℂˣ)) :=
  (centerLift φ σ).equivalenceOfChoice
    (fun X => (exists_isometric_iso φ σ u₀ hσ hsep X).choose)
    (fun X => (exists_isometric_iso φ σ u₀ hσ hsep X).choose_spec.choose)

/-- The matrix of the counit of the equivalence at `X`. -/
noncomputable def counitMat (X : DrinfeldCenter (VecG ℂ (1 : mulCocycles₃ G ℂˣ))) :
    Matrix ((isometricEquivalence φ σ u₀ hσ hsep).inverse.obj X).ι ((forget _).obj X).ι ℂ :=
  mat ((forget _).map ((isometricEquivalence φ σ u₀ hσ hsep).counitIso.hom.app X))

/-- The counit of the equivalence is isometric. -/
theorem counitMat_isometric (X : DrinfeldCenter (VecG ℂ (1 : mulCocycles₃ G ℂˣ))) :
    counitMat φ σ u₀ hσ hsep X * rowGram (halfMat X u₀) * (counitMat φ σ u₀ hσ hsep X)ᴴ = 1 :=
  (exists_isometric_iso φ σ u₀ hσ hsep X).choose_spec.choose_spec

/-- The positive matrix of the half-braiding of a tensor product is the Kronecker product of
the positive matrices of the factors. -/
theorem rowGram_halfMat_tensorObj (X Y : DrinfeldCenter (VecG ℂ (1 : mulCocycles₃ G ℂˣ)))
    (u : G) :
    (rowGram (halfMat (X ⊗ Y) u) :
        Matrix (((forget _).obj X).ι × ((forget _).obj Y).ι)
          (((forget _).obj X).ι × ((forget _).obj Y).ι) ℂ) =
      rowGram (halfMat X u) ⊗ₖ rowGram (halfMat Y u) := by
  have h : (halfMat (X ⊗ Y) u :
      Matrix (((forget _).obj X).ι × ((forget _).obj Y).ι)
        (((forget _).obj X).ι × ((forget _).obj Y).ι) ℂ) = halfMat X u ⊗ₖ halfMat Y u :=
    Matrix.ext fun p q => halfMat_tensorObj X Y u p q
  exact (congrArg rowGram h).trans (rowGram_kronecker _ _)

/-- The positive matrix of the half-braiding of the unit of the centre is the identity. -/
theorem rowGram_halfMat_unit (u : G) :
    (rowGram (halfMat (𝟙_ (DrinfeldCenter (VecG ℂ (1 : mulCocycles₃ G ℂˣ)))) u) :
      Matrix PUnit PUnit ℂ) = 1 := by
  have h : (halfMat (𝟙_ (DrinfeldCenter (VecG ℂ (1 : mulCocycles₃ G ℂˣ)))) u :
      Matrix PUnit PUnit ℂ) = 1 :=
    Matrix.ext fun (x x' : PUnit) => (halfMat_unit u x x').trans (Matrix.one_apply_eq x).symm
  exact (congrArg rowGram h).trans rowGram_one

/-- The matrix of the tensor comparison of the inverse of the equivalence. -/
noncomputable def tensoratorMat (X Y : DrinfeldCenter (VecG ℂ (1 : mulCocycles₃ G ℂˣ))) :
    Matrix (((isometricEquivalence φ σ u₀ hσ hsep).inverse.obj X).ι ×
        ((isometricEquivalence φ σ u₀ hσ hsep).inverse.obj Y).ι)
      ((isometricEquivalence φ σ u₀ hσ hsep).inverse.obj (X ⊗ Y)).ι ℂ :=
  letI : (isometricEquivalence φ σ u₀ hσ hsep).functor.Monoidal := centerLift_monoidal φ σ
  letI := (isometricEquivalence φ σ u₀ hσ hsep).inverseMonoidal
  mat (μ (isometricEquivalence φ σ u₀ hσ hsep).inverse X Y)

/-- The matrix of the counit of the equivalence at a tensor product, with columns indexed by
pairs. -/
noncomputable def counitMatTensor (X Y : DrinfeldCenter (VecG ℂ (1 : mulCocycles₃ G ℂˣ))) :
    Matrix ((isometricEquivalence φ σ u₀ hσ hsep).inverse.obj (X ⊗ Y)).ι
      (((forget _).obj X).ι × ((forget _).obj Y).ι) ℂ :=
  counitMat φ σ u₀ hσ hsep (X ⊗ Y)

omit [(centerLift φ σ).Full] [(centerLift φ σ).EssSurj] in
/-- The tensor comparison of the functor to the centre is that of the relabelling of
degrees. -/
theorem forget_map_μ_centerLift (A B : VecG ℂ ωH) :
    (forget _).map (μ (centerLift φ σ) A B) = (pushμ φ A B).hom := rfl

omit [(centerLift φ σ).Full] [(centerLift φ σ).EssSurj] in
/-- The unit comparison of the functor to the centre is that of the relabelling of degrees. -/
theorem forget_map_ε_centerLift :
    (forget _).map (ε (centerLift φ σ)) = (pushε φ).hom := rfl

/-- The tensor comparison of the inverse followed by the counit at a tensor product is the
Kronecker product of the counits. -/
theorem tensoratorMat_mul_counitMatTensor
    (X Y : DrinfeldCenter (VecG ℂ (1 : mulCocycles₃ G ℂˣ))) :
    tensoratorMat φ σ u₀ hσ hsep X Y * counitMatTensor φ σ u₀ hσ hsep X Y =
      counitMat φ σ u₀ hσ hsep X ⊗ₖ counitMat φ σ u₀ hσ hsep Y := by
  let _ : (isometricEquivalence φ σ u₀ hσ hsep).functor.Monoidal := centerLift_monoidal φ σ
  let _ := (isometricEquivalence φ σ u₀ hσ hsep).inverseMonoidal
  have := isMonoidal_inverseMonoidal (isometricEquivalence φ σ u₀ hσ hsep)
  have h := (isometricEquivalence φ σ u₀ hσ
    hsep).functor_map_μ_inverse_comp_counitIso_hom_app_tensor X Y
  have h' : μ (isometricEquivalence φ σ u₀ hσ hsep).functor _ _ ≫
      (isometricEquivalence φ σ u₀ hσ hsep).functor.map
        (μ (isometricEquivalence φ σ u₀ hσ hsep).inverse X Y) ≫
      (isometricEquivalence φ σ u₀ hσ hsep).counitIso.hom.app (X ⊗ Y) =
      ((isometricEquivalence φ σ u₀ hσ hsep).counitIso.hom.app X ⊗ₘ
        (isometricEquivalence φ σ u₀ hσ hsep).counitIso.hom.app Y) := by
    rw [h, Functor.Monoidal.μ_δ_assoc]
  have hμ : (forget (VecG ℂ (1 : mulCocycles₃ G ℂˣ))).map
      (μ (isometricEquivalence φ σ u₀ hσ hsep).functor
        ((isometricEquivalence φ σ u₀ hσ hsep).inverse.obj X)
        ((isometricEquivalence φ σ u₀ hσ hsep).inverse.obj Y)) =
      (pushμ φ ((isometricEquivalence φ σ u₀ hσ hsep).inverse.obj X)
        ((isometricEquivalence φ σ u₀ hσ hsep).inverse.obj Y)).hom :=
    forget_map_μ_centerLift φ σ _ _
  have h2 := congrArg (fun f => (forget (VecG ℂ (1 : mulCocycles₃ G ℂˣ))).map f) h'
  simp only [Functor.map_comp] at h2
  rw [hμ] at h2
  refine Matrix.ext fun p q => ?_
  have h3 := congrArg (fun f => mat f p q) h2
  have h4 := mat_pushμ_hom_comp φ (X := (isometricEquivalence φ σ u₀ hσ hsep).inverse.obj X)
    (Y := (isometricEquivalence φ σ u₀ hσ hsep).inverse.obj Y)
    ((forget (VecG ℂ (1 : mulCocycles₃ G ℂˣ))).map
        ((isometricEquivalence φ σ u₀ hσ hsep).functor.map
          (μ (isometricEquivalence φ σ u₀ hσ hsep).inverse X Y)) ≫
      (forget (VecG ℂ (1 : mulCocycles₃ G ℂˣ))).map
        ((isometricEquivalence φ σ u₀ hσ hsep).counitIso.hom.app (X ⊗ Y))) p q
  exact h4.symm.trans h3

/-- The matrix of the unit comparison of the inverse of the equivalence. -/
noncomputable def unitMat :
    Matrix PUnit ((isometricEquivalence φ σ u₀ hσ hsep).inverse.obj
      (𝟙_ (DrinfeldCenter (VecG ℂ (1 : mulCocycles₃ G ℂˣ))))).ι ℂ :=
  letI : (isometricEquivalence φ σ u₀ hσ hsep).functor.Monoidal := centerLift_monoidal φ σ
  letI := (isometricEquivalence φ σ u₀ hσ hsep).inverseMonoidal
  mat (ε (isometricEquivalence φ σ u₀ hσ hsep).inverse)

/-- The matrix of the counit of the equivalence at the unit object, with one column. -/
noncomputable def counitMatUnit :
    Matrix ((isometricEquivalence φ σ u₀ hσ hsep).inverse.obj
      (𝟙_ (DrinfeldCenter (VecG ℂ (1 : mulCocycles₃ G ℂˣ))))).ι PUnit ℂ :=
  counitMat φ σ u₀ hσ hsep (𝟙_ (DrinfeldCenter (VecG ℂ (1 : mulCocycles₃ G ℂˣ))))

/-- The unit comparison of the inverse followed by the counit at the unit object is the
identity. -/
theorem unitMat_mul_counitMatUnit :
    unitMat φ σ u₀ hσ hsep * counitMatUnit φ σ u₀ hσ hsep = 1 := by
  let _ : (isometricEquivalence φ σ u₀ hσ hsep).functor.Monoidal := centerLift_monoidal φ σ
  let _ := (isometricEquivalence φ σ u₀ hσ hsep).inverseMonoidal
  have := isMonoidal_inverseMonoidal (isometricEquivalence φ σ u₀ hσ hsep)
  have h := (isometricEquivalence φ σ u₀ hσ
    hsep).functor_map_ε_inverse_comp_counitIso_hom_app
  have h' : ε (isometricEquivalence φ σ u₀ hσ hsep).functor ≫
      (isometricEquivalence φ σ u₀ hσ hsep).functor.map
        (ε (isometricEquivalence φ σ u₀ hσ hsep).inverse) ≫
      (isometricEquivalence φ σ u₀ hσ hsep).counitIso.hom.app
        (𝟙_ (DrinfeldCenter (VecG ℂ (1 : mulCocycles₃ G ℂˣ)))) = 𝟙 _ := by
    rw [h, Functor.Monoidal.ε_η]
  have hε : (forget (VecG ℂ (1 : mulCocycles₃ G ℂˣ))).map
      (ε (isometricEquivalence φ σ u₀ hσ hsep).functor) = (pushε φ).hom :=
    forget_map_ε_centerLift φ σ
  have h2 := congrArg (fun f => (forget (VecG ℂ (1 : mulCocycles₃ G ℂˣ))).map f) h'
  simp only [Functor.map_comp] at h2
  rw [hε, pushε_hom_eq] at h2
  refine Matrix.ext fun p q => ?_
  have h3 := congrArg (fun f => mat f p q) h2
  have h4 := mat_mono_comp (Equiv.refl PUnit) (degPreserving_pushUnit φ) (fun _ => (1 : ℂ))
    ((forget (VecG ℂ (1 : mulCocycles₃ G ℂˣ))).map
        ((isometricEquivalence φ σ u₀ hσ hsep).functor.map
          (ε (isometricEquivalence φ σ u₀ hσ hsep).inverse)) ≫
      (forget (VecG ℂ (1 : mulCocycles₃ G ℂˣ))).map
        ((isometricEquivalence φ σ u₀ hσ hsep).counitIso.hom.app
          (𝟙_ (DrinfeldCenter (VecG ℂ (1 : mulCocycles₃ G ℂˣ)))))) p q
  rw [one_mul] at h4
  exact h4.symm.trans h3

/-- The matrix of the tensor comparison of the inverse has orthonormal rows. -/
theorem tensoratorMat_mul_conjTranspose
    (X Y : DrinfeldCenter (VecG ℂ (1 : mulCocycles₃ G ℂˣ))) :
    tensoratorMat φ σ u₀ hσ hsep X Y * (tensoratorMat φ σ u₀ hσ hsep X Y)ᴴ = 1 := by
  have hc : counitMatTensor φ σ u₀ hσ hsep X Y *
      (rowGram (halfMat X u₀) ⊗ₖ rowGram (halfMat Y u₀)) *
      (counitMatTensor φ σ u₀ hσ hsep X Y)ᴴ = 1 := by
    rw [← rowGram_halfMat_tensorObj]
    exact counitMat_isometric φ σ u₀ hσ hsep (X ⊗ Y)
  calc tensoratorMat φ σ u₀ hσ hsep X Y * (tensoratorMat φ σ u₀ hσ hsep X Y)ᴴ
      = tensoratorMat φ σ u₀ hσ hsep X Y * (counitMatTensor φ σ u₀ hσ hsep X Y *
          (rowGram (halfMat X u₀) ⊗ₖ rowGram (halfMat Y u₀)) *
          (counitMatTensor φ σ u₀ hσ hsep X Y)ᴴ) *
          (tensoratorMat φ σ u₀ hσ hsep X Y)ᴴ := by rw [hc, Matrix.mul_one]
    _ = (tensoratorMat φ σ u₀ hσ hsep X Y * counitMatTensor φ σ u₀ hσ hsep X Y) *
          (rowGram (halfMat X u₀) ⊗ₖ rowGram (halfMat Y u₀)) *
          (tensoratorMat φ σ u₀ hσ hsep X Y * counitMatTensor φ σ u₀ hσ hsep X Y)ᴴ := by
        rw [Matrix.conjTranspose_mul]
        simp only [Matrix.mul_assoc]
    _ = (counitMat φ σ u₀ hσ hsep X * rowGram (halfMat X u₀) *
          (counitMat φ σ u₀ hσ hsep X)ᴴ) ⊗ₖ
        (counitMat φ σ u₀ hσ hsep Y * rowGram (halfMat Y u₀) *
          (counitMat φ σ u₀ hσ hsep Y)ᴴ) := by
        rw [tensoratorMat_mul_counitMatTensor, Matrix.conjTranspose_kronecker,
          ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul]
    _ = 1 := by
        rw [counitMat_isometric, counitMat_isometric, Matrix.one_kronecker_one]

/-- The matrix of the unit comparison of the inverse has an orthonormal row. -/
theorem unitMat_mul_conjTranspose :
    unitMat φ σ u₀ hσ hsep * (unitMat φ σ u₀ hσ hsep)ᴴ = 1 := by
  have hc : counitMatUnit φ σ u₀ hσ hsep * (counitMatUnit φ σ u₀ hσ hsep)ᴴ = 1 := by
    have h := counitMat_isometric φ σ u₀ hσ hsep
      (𝟙_ (DrinfeldCenter (VecG ℂ (1 : mulCocycles₃ G ℂˣ))))
    have h' : counitMatUnit φ σ u₀ hσ hsep * (1 : Matrix PUnit PUnit ℂ) *
        (counitMatUnit φ σ u₀ hσ hsep)ᴴ = 1 := by
      rw [← rowGram_halfMat_unit u₀]
      exact h
    rwa [Matrix.mul_one] at h'
  calc unitMat φ σ u₀ hσ hsep * (unitMat φ σ u₀ hσ hsep)ᴴ
      = unitMat φ σ u₀ hσ hsep * (counitMatUnit φ σ u₀ hσ hsep *
          (counitMatUnit φ σ u₀ hσ hsep)ᴴ) * (unitMat φ σ u₀ hσ hsep)ᴴ := by
        rw [hc, Matrix.mul_one]
    _ = (unitMat φ σ u₀ hσ hsep * counitMatUnit φ σ u₀ hσ hsep) *
          (unitMat φ σ u₀ hσ hsep * counitMatUnit φ σ u₀ hσ hsep)ᴴ := by
        rw [Matrix.conjTranspose_mul]
        simp only [Matrix.mul_assoc]
    _ = 1 := by
        rw [unitMat_mul_counitMatUnit, Matrix.conjTranspose_one, Matrix.mul_one]

/-- The tensor comparison of the inverse of the equivalence is unitary. -/
theorem dagger_μ_isometricEquivalence_inverse
    (X Y : DrinfeldCenter (VecG ℂ (1 : mulCocycles₃ G ℂˣ))) :
    letI : (isometricEquivalence φ σ u₀ hσ hsep).functor.Monoidal := centerLift_monoidal φ σ
    letI := (isometricEquivalence φ σ u₀ hσ hsep).inverseMonoidal
    DaggerCategory.dagger (μ (isometricEquivalence φ σ u₀ hσ hsep).inverse X Y) =
      δ (isometricEquivalence φ σ u₀ hσ hsep).inverse X Y := by
  let _ : (isometricEquivalence φ σ u₀ hσ hsep).functor.Monoidal := centerLift_monoidal φ σ
  let _ := (isometricEquivalence φ σ u₀ hσ hsep).inverseMonoidal
  have h : μ (isometricEquivalence φ σ u₀ hσ hsep).inverse X Y ≫
      DaggerCategory.dagger (μ (isometricEquivalence φ σ u₀ hσ hsep).inverse X Y) = 𝟙 _ :=
    mat_injective (tensoratorMat_mul_conjTranspose φ σ u₀ hσ hsep X Y)
  calc DaggerCategory.dagger (μ (isometricEquivalence φ σ u₀ hσ hsep).inverse X Y)
      = (δ (isometricEquivalence φ σ u₀ hσ hsep).inverse X Y ≫
          μ (isometricEquivalence φ σ u₀ hσ hsep).inverse X Y) ≫
          DaggerCategory.dagger (μ (isometricEquivalence φ σ u₀ hσ hsep).inverse X Y) := by
        rw [Functor.Monoidal.δ_μ, Category.id_comp]
    _ = δ (isometricEquivalence φ σ u₀ hσ hsep).inverse X Y := by
        rw [Category.assoc, h, Category.comp_id]

/-- The unit comparison of the inverse of the equivalence is unitary. -/
theorem dagger_ε_isometricEquivalence_inverse :
    letI : (isometricEquivalence φ σ u₀ hσ hsep).functor.Monoidal := centerLift_monoidal φ σ
    letI := (isometricEquivalence φ σ u₀ hσ hsep).inverseMonoidal
    DaggerCategory.dagger (ε (isometricEquivalence φ σ u₀ hσ hsep).inverse) =
      η (isometricEquivalence φ σ u₀ hσ hsep).inverse := by
  let _ : (isometricEquivalence φ σ u₀ hσ hsep).functor.Monoidal := centerLift_monoidal φ σ
  let _ := (isometricEquivalence φ σ u₀ hσ hsep).inverseMonoidal
  have h : ε (isometricEquivalence φ σ u₀ hσ hsep).inverse ≫
      DaggerCategory.dagger (ε (isometricEquivalence φ σ u₀ hσ hsep).inverse) = 𝟙 _ :=
    mat_injective (unitMat_mul_conjTranspose φ σ u₀ hσ hsep)
  calc DaggerCategory.dagger (ε (isometricEquivalence φ σ u₀ hσ hsep).inverse)
      = (η (isometricEquivalence φ σ u₀ hσ hsep).inverse ≫
          ε (isometricEquivalence φ σ u₀ hσ hsep).inverse) ≫
          DaggerCategory.dagger (ε (isometricEquivalence φ σ u₀ hσ hsep).inverse) := by
        rw [Functor.Monoidal.η_ε, Category.id_comp]
    _ = η (isometricEquivalence φ σ u₀ hσ hsep).inverse := by
        rw [Category.assoc, h, Category.comp_id]

end Inverse

section Toric

open Functor.LaxMonoidal Functor.OplaxMonoidal

/-- The pairing of the toric code with the fermion degree takes the values `1` and `-1`. -/
theorem toricPairing_zmodTwoGen (h : Multiplicative (ZMod 2 × ZMod 2)) :
    (toricPairing ℂ h zmodTwoGen : ℂ) = 1 ∨ (toricPairing ℂ h zmodTwoGen : ℂ) = -1 := by
  rw [toricPairing_apply]
  split_ifs <;> simp

/-- A degree of the toric code is determined by its second coordinate and its pairing with the
fermion degree. -/
theorem toric_separated_zmodTwoGen (x y : Multiplicative (ZMod 2 × ZMod 2))
    (h1 : toricProj x = toricProj y)
    (h2 : toricPairing ℂ x zmodTwoGen = toricPairing ℂ y zmodTwoGen) : x = y :=
  toric_separated (k := ℂ) two_ne_zero x y h1 fun u => by
    rcases eq_one_or_eq_zmodTwoGen u with rfl | rfl
    · rw [map_one, map_one]
    · exact h2

/-- The Drinfeld centre of the pointed model of super vector spaces is the toric code by a
braided equivalence with unitary unit and tensor comparison maps that carries the canonical
embedding of super vector spaces in their centre to the diagonal embedding in the toric
code. -/
theorem exists_unitary_equivalence_center_toric :
    ∃ (F : DrinfeldCenter (VecG ℂ (mulAbelianCocycles₃.toCocycle (sVecCocycle ℂ))) ⥤
        VecG ℂ (mulAbelianCocycles₃.toCocycle (toricCocycle ℂ))) (_ : F.Braided),
      F.IsEquivalence ∧ F.Additive ∧ F.Linear ℂ ∧
        DaggerCategory.dagger (ε F) = η F ∧
        (∀ X Y, DaggerCategory.dagger (μ F X Y) = δ F X Y) ∧
        ∃ e : DrinfeldCenter.ofBraided
            (VecG ℂ (mulAbelianCocycles₃.toCocycle (sVecCocycle ℂ))) ⋙ F ≅
          pushforward (sVecToToric ℂ).toCocycleHom, NatTrans.IsMonoidal e.hom := by
  have hfull : (centerLift (CocycleHom.ofTrivial toricProj toricCocycle_assoc_eq_one)
      (toricPairing ℂ)).Full :=
    centerLift_toric_full (k := ℂ) two_ne_zero toricCocycle_assoc_eq_one
  have hess : (centerLift (CocycleHom.ofTrivial toricProj toricCocycle_assoc_eq_one)
      (toricPairing ℂ)).EssSurj :=
    centerLift_toric_essSurj (k := ℂ) two_ne_zero toricCocycle_assoc_eq_one
  let e : VecG ℂ (mulAbelianCocycles₃.toCocycle (toricCocycle ℂ)) ≌
      DrinfeldCenter (VecG ℂ (mulAbelianCocycles₃.toCocycle (sVecCocycle ℂ))) :=
    isometricEquivalence (CocycleHom.ofTrivial toricProj toricCocycle_assoc_eq_one)
      (toricPairing ℂ) zmodTwoGen toricPairing_zmodTwoGen toric_separated_zmodTwoGen
  let _ : e.functor.Braided := toricLiftBraided
  let _ := inverseBraided e
  have : e.functor.Additive := toricLift_additive
  have : e.functor.Linear ℂ := toricLift_linear
  let i : pushforward (sVecToToric ℂ).toCocycleHom ⋙ e.functor ≅
      DrinfeldCenter.ofBraided (VecG ℂ (mulAbelianCocycles₃.toCocycle (sVecCocycle ℂ))) :=
    toricLiftDiagIso
  have : NatTrans.IsMonoidal i.hom := isMonoidal_toricLiftDiagIso_hom
  exact ⟨e.inverse, inferInstance, inferInstance, inferInstance, inferInstance,
    dagger_ε_isometricEquivalence_inverse _ _ _ _ _,
    dagger_μ_isometricEquivalence_inverse _ _ _ _ _,
    inverseUnderIso e _ _ i, isMonoidal_inverseUnderIso_hom e _ _ i⟩

end Toric

end VecG

end TensorCat
