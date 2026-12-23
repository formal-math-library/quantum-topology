/-
Constant defects and sectors between trivial nets.
-/
import Canon.ConformalNet.Sector
import Canon.ConformalNet.Trivial
import Canon.Lemmas.VonNeumann.ScalarBimodule
import Canon.Analysis.VonNeumannAlgebra.Subfactor.Bimodule.Sanity

/-!
# Constant defects between trivial nets

A defect between trivial nets is a von Neumann algebra. Here a commutative algebra gives the
constant defect, and two commuting representations of two such algebras give a sector. The fusion
over scalars of a bimodule with `ℂ` is the bimodule itself.

## Main definitions

* `ConformalNet.Constant.defect`, `ConformalNet.Constant.sector`: constant defects and sectors.
* `ConformalNet.Constant.lineDefect`, `ConformalNet.Constant.lineSector`: the identity defect of
  the trivial net and a Hilbert space as a sector from it to itself.
* `ConformalNet.Constant.lineRight`: fusion with `ℂ`.
* `ConformalNet.Constant.diag`: the constant defect `ℂ²`.
-/

open VonNeumannAlgebra VonNeumannAlgebra.ScalarBimodule
open scoped InnerProductSpace ComplexConjugate

noncomputable section

namespace ConformalNet.Constant

attribute [local instance] instElementsAddCommMonoid instElementsModule instElementsMul
  instElementsOne instElementsStar

/-- The algebra of the trivial net is the algebra of scalars. -/
theorem scalarAlgebra_alg : scalarAlgebra.alg = scalar := rfl

/-- A von Neumann algebra with commuting elements. -/
abbrev IsCommutative (M : VonNeumannAlgCat.{0}) : Prop := ∀ x y : M.Elements, x * y = y * x

/-- The value of a scalar. -/
def coeff (x : scalarAlgebra.Elements) : ℂ := (x.1 : ℂ →L[ℂ] ℂ) (1 : ℂ)

/-- The map of scalars into an algebra. -/
def unitMap (M : VonNeumannAlgCat.{0}) : scalarAlgebra.Elements →ₗ[ℂ] M.Elements where
  toFun x := coeff x • (1 : M.Elements)
  map_add' x y := add_smul (coeff x) (coeff y) (1 : M.Elements)
  map_smul' c x := mul_smul c (coeff x) (1 : M.Elements)

/-- The map of scalars preserves products. -/
theorem unitMap_mul (M : VonNeumannAlgCat.{0}) (x y : scalarAlgebra.Elements) :
    unitMap M (x * y) = unitMap M x * unitMap M y := by
  show coeff (x * y : scalarAlgebra.Elements) • (1 : M.Elements) =
    coeff x • (1 : M.Elements) * (coeff y • (1 : M.Elements))
  rw [smul_mul_smul_comm, one_mul]
  congr 1
  exact mul_apply_one x y

/-- The map of scalars is an oriented homomorphism for either orientation. -/
theorem isOrientedHom_unitMap (M : VonNeumannAlgCat.{0}) (p : Prop) :
    IsOrientedHom p (unitMap M) where
  map_one := by
    show (coeff (1 : scalarAlgebra.Elements)) • (1 : M.Elements) = 1
    exact one_smul ℂ _
  map_star x := by
    show (coeff (star x : scalarAlgebra.Elements)) • (1 : M.Elements) =
      star (coeff x • (1 : M.Elements))
    rw [star_smul, star_one]
    congr 1
    exact star_apply_one x
  map_mul _ := unitMap_mul M
  map_mul_rev _ x y := by rw [scalarAlgebra_mul_comm, unitMap_mul]
  normal := by exact isNormalMap_act M.space

/-- The map of scalars as a normal homomorphism. -/
def unitHom (M : VonNeumannAlgCat.{0}) : NormalStarAlgHom scalarAlgebra.alg M.alg where
  toStarAlgHom :=
    { toFun := unitMap M
      map_one' := (isOrientedHom_unitMap M True).map_one
      map_mul' := unitMap_mul M
      map_zero' := map_zero (unitMap M)
      map_add' := map_add (unitMap M)
      commutes' := fun c => by
        rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one]
        exact (map_smul (unitMap M) c 1).trans
          (congrArg (c • ·) (isOrientedHom_unitMap M True).map_one)
      map_star' := (isOrientedHom_unitMap M True).map_star }
  isNormal := by exact isNormalMap_act M.space

/-- A representation of an algebra sends scalars to scalars. -/
theorem rep_unitMap {M : VonNeumannAlgCat.{0}} {E : Type} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E] (π : M.Elements →⋆ₐ[ℂ] (E →L[ℂ] E))
    (x : scalarAlgebra.Elements) : π (unitMap M x) = act E x := by
  show π (coeff x • (1 : M.Elements)) = coeff x • (1 : E →L[ℂ] E)
  rw [map_smul, map_one]

/-- Scalar operators commute with every operator. -/
theorem act_mul_comm {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (x : scalarAlgebra.Elements) (T : E →L[ℂ] E) : act E x * T = T * act E x := by
  show (coeff x • (1 : E →L[ℂ] E)) * T = T * (coeff x • (1 : E →L[ℂ] E))
  rw [smul_mul_assoc, mul_smul_comm, one_mul, mul_one]

/-- The constant defect of a commutative algebra between trivial nets. -/
def defect (M : VonNeumannAlgCat.{0}) (hM : IsCommutative M) :
    BicolouredNet Net.trivial Net.trivial where
  alg _ := M
  map _ := LinearMap.id
  white _ := unitMap M
  black _ := unitMap M
  map_oriented _ := ⟨rfl, fun _ => rfl, fun _ _ _ => rfl, fun _ x y => hM x y,
    (NormalStarAlgHom.id M.alg).isNormal⟩
  white_oriented _ := isOrientedHom_unitMap M _
  black_oriented _ := isOrientedHom_unitMap M _
  map_injective _ _ _ h := h
  map_id _ _ := rfl
  map_comp _ _ _ := rfl
  white_comp _ _ _ := rfl
  black_comp _ _ _ := rfl
  map_white _ _ _ := rfl
  map_black _ _ _ := rfl

/-- Two commuting representations of commutative algebras as a sector between constant defects. -/
def sector {M N : VonNeumannAlgCat.{0}} (hM : IsCommutative M) (hN : IsCommutative N) (E : Type)
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (π : M.Elements →⋆ₐ[ℂ] (E →L[ℂ] E)) (ρ : N.Elements →⋆ₐ[ℂ] (E →L[ℂ] E))
    (hπ : IsNormalMap fun x => π x) (hρ : IsNormalMap fun x => ρ x)
    (h : ∀ x y, π x * ρ y = ρ y * π x) : Sector (defect M hM) (defect N hN) where
  space := E
  white _ _ := act E
  black _ _ := act E
  upper _ _ := π
  lower _ _ := ρ
  white_normal _ _ := isNormalMap_act E
  black_normal _ _ := isNormalMap_act E
  upper_normal _ _ := hπ
  lower_normal _ _ := hρ
  white_incl _ _ _ _ _ := rfl
  black_incl _ _ _ _ _ := rfl
  upper_incl _ _ _ _ _ := rfl
  lower_incl _ _ _ _ _ := rfl
  upper_white _ _ _ x := rep_unitMap π x
  upper_black _ _ _ x := rep_unitMap π x
  lower_white _ _ _ x := rep_unitMap ρ x
  lower_black _ _ _ x := rep_unitMap ρ x
  white_white_comm _ _ _ x _ := act_mul_comm x _
  black_black_comm _ _ _ x _ := act_mul_comm x _
  white_black_comm _ _ x _ := act_mul_comm x _
  white_upper_comm _ _ _ x _ := act_mul_comm x _
  black_upper_comm _ _ _ x _ := act_mul_comm x _
  white_lower_comm _ _ _ x _ := act_mul_comm x _
  black_lower_comm _ _ _ x _ := act_mul_comm x _
  upper_lower_comm _ _ _ _ x y := h x y

/-- The identity defect of the trivial net. -/
abbrev lineDefect : BicolouredNet Net.trivial Net.trivial := BicolouredNet.identity Net.trivial

/-- A Hilbert space as a sector from the identity defect of the trivial net to itself. -/
def lineSector (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E] :
    Sector lineDefect lineDefect where
  space := E
  white _ _ := act E
  black _ _ := act E
  upper _ _ := act E
  lower _ _ := act E
  white_normal _ _ := isNormalMap_act E
  black_normal _ _ := isNormalMap_act E
  upper_normal _ _ := isNormalMap_act E
  lower_normal _ _ := isNormalMap_act E
  white_incl _ _ _ _ _ := rfl
  black_incl _ _ _ _ _ := rfl
  upper_incl _ _ _ _ _ := rfl
  lower_incl _ _ _ _ _ := rfl
  upper_white _ _ _ _ := rfl
  upper_black _ _ _ _ := rfl
  lower_white _ _ _ _ := rfl
  lower_black _ _ _ _ := rfl
  white_white_comm _ _ _ x _ := act_mul_comm x _
  black_black_comm _ _ _ x _ := act_mul_comm x _
  white_black_comm _ _ x _ := act_mul_comm x _
  white_upper_comm _ _ _ x _ := act_mul_comm x _
  black_upper_comm _ _ _ x _ := act_mul_comm x _
  white_lower_comm _ _ _ x _ := act_mul_comm x _
  black_lower_comm _ _ _ x _ := act_mul_comm x _
  upper_lower_comm _ _ _ _ x _ := act_mul_comm x _

/-- The bimodule of a line sector is the space as a bimodule over scalars. -/
theorem toBimodule_lineSector (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] : (lineSector E).toBimodule = ofSpace E := rfl

/-- Every bimodule is unitarily equivalent to itself. -/
theorem isUnitarilyEquivalent_refl {H K : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    {M : VonNeumannAlgebra H} {N : VonNeumannAlgebra K} (X : Bimodule M N) :
    X.IsUnitarilyEquivalent X :=
  ⟨LinearIsometryEquiv.refl ℂ _, fun _ _ => rfl, fun _ _ => rfl⟩

/-- The line is the vacuum sector of the identity defect of the trivial net. -/
theorem isVacuum_lineSector : (lineSector ℂ).IsVacuum :=
  ⟨standard, isUnitarilyEquivalent_refl (ofSpace ℂ)⟩

/-- The value at `1` of a bounded vector over scalars. -/
def value {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {M : VonNeumannAlgebra H} {X : Bimodule M scalar}
    (ξ : standard.boundedVectors X) : X.space :=
  ξ.1 (show standard.space from (1 : ℂ))

/-- The inner product of two bounded vectors over scalars. -/
theorem apply_one_innerN {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {M : VonNeumannAlgebra H} {X : Bimodule M scalar}
    (ξ ξ' : standard.boundedVectors X) :
    ((StandardForm.innerN ξ ξ' : scalar.toStarSubalgebra) : ℂ →L[ℂ] ℂ) 1 =
      ⟪value ξ, value ξ'⟫_ℂ := by
  have h := congrArg (fun A : standard.space →L[ℂ] standard.space => A (show standard.space from (1 : ℂ)))
    (StandardForm.rep_innerN ξ ξ')
  have h1 : ((StandardForm.innerN ξ ξ' : scalar.toStarSubalgebra) : ℂ →L[ℂ] ℂ) 1 • (1 : ℂ) =
      (ContinuousLinearMap.adjoint ξ.1 (value ξ') : standard.space) := h
  refine Eq.trans ?_ (ContinuousLinearMap.adjoint_inner_right ξ.1
    (show standard.space from (1 : ℂ)) (value ξ'))
  rw [← h1]
  show _ = ⟪(1 : ℂ), ((StandardForm.innerN ξ ξ' : scalar.toStarSubalgebra) : ℂ →L[ℂ] ℂ) 1 • (1 : ℂ)⟫_ℂ
  simp

/-- The fusion over scalars of a bimodule with `ℂ` is the bimodule. -/
def lineRight {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {M : VonNeumannAlgebra H} (X : Bimodule M scalar) :
    RelativeTensorProduct standard X (ofSpace ℂ) where
  toBimodule :=
    { space := X.space
      left := X.left
      right := actOp X.space
      left_normal := X.left_normal
      right_normal := isNormalMap_act X.space
      left_right_comm := fun x y => (act_mul_comm y (X.left x)).symm }
  tmul ξ η := (show ℂ from η) • value ξ
  inner_tmul ξ ξ' η η' := by
    show ⟪(show ℂ from η) • value ξ,
        (show ℂ from η') • value ξ'⟫_ℂ =
      ⟪(show ℂ from η), ((StandardForm.innerN ξ ξ' : scalar.toStarSubalgebra) : ℂ →L[ℂ] ℂ) 1 •
        (show ℂ from η')⟫_ℂ
    rw [inner_smul_left, inner_smul_right, apply_one_innerN, RCLike.inner_apply', smul_eq_mul]
    ring
  dense_span := by
    refine dense_iff_closure_eq.2 (Set.eq_univ_of_forall fun x => subset_closure ?_)
    refine Submodule.subset_span
      ⟨(isScalar.vector standard X (1 : ℂ) (show X.space from x), (1 : ℂ)), ?_⟩
    show (1 : ℂ) • ⟪(1 : ℂ), (1 : ℂ)⟫_ℂ • (show X.space from x) = x
    rw [one_smul, RCLike.inner_apply', map_one, one_mul, one_smul]
  left_tmul x ξ ξ' η h := by
    show X.left x ((show ℂ from η) • value ξ) =
      (show ℂ from η) • value ξ'
    rw [show value ξ' = X.left x (value ξ) from
      congrArg (fun A : standard.space →L[ℂ] X.space => A (show standard.space from (1 : ℂ))) h]
    exact map_smul (X.left x) _ _
  tmul_right z ξ η := by
    show (z : ℂ →L[ℂ] ℂ) 1 • ((show ℂ from η) • value ξ) =
      ((z : ℂ →L[ℂ] ℂ) 1 • (show ℂ from η)) • value ξ
    rw [smul_eq_mul, mul_smul]

/-- The algebra `ℂ²` of diagonal operators. -/
def diagAlgebra : VonNeumannAlgCat.{0} := ⟨StandardForm.C2, StandardForm.diagAlg⟩

/-- Diagonal operators commute. -/
theorem isCommutative_diag : IsCommutative diagAlgebra :=
  fun x y => Subtype.ext (StandardForm.diag_comm x y)

/-- The constant defect `ℂ²`. -/
def diag : BicolouredNet Net.trivial Net.trivial := defect diagAlgebra isCommutative_diag

/-- The diagonal operators acting on `ℂ²`. -/
def diagRep : diagAlgebra.Elements →⋆ₐ[ℂ] (StandardForm.C2 →L[ℂ] StandardForm.C2) :=
  StandardForm.diagAlg.toStarSubalgebra.subtype

/-- The vacuum sector of the constant defect `ℂ²`. -/
def diagSector : Sector diag diag :=
  sector isCommutative_diag isCommutative_diag StandardForm.C2 diagRep diagRep
    (StandardForm.diagStd.rep_normal) (StandardForm.diagStd.rep_normal)
    fun x y => StandardForm.diag_comm x y

/-- It is a vacuum sector. -/
theorem isVacuum_diagSector : diagSector.IsVacuum :=
  ⟨StandardForm.diagStd, LinearIsometryEquiv.refl ℂ _, fun _ _ => rfl, fun _ _ => rfl⟩

/-- The exchange of the two coordinates of `ℂ²`. -/
def swapUnitary : StandardForm.C2 ≃ₗᵢ[ℂ] StandardForm.C2 :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (Equiv.swap (0 : Fin 2) 1)

/-- Conjugation by the exchange exchanges the entries of a diagonal operator. -/
theorem conj_swapUnitary_diagOp (d : Fin 2 → ℂ) :
    swapUnitary.conjStarAlgEquiv (StandardForm.diagOp d) =
      StandardForm.diagOp fun i => d (Equiv.swap (0 : Fin 2) 1 i) := by
  refine ContinuousLinearMap.ext fun v => ?_
  rw [LinearIsometryEquiv.conjStarAlgEquiv_apply_apply]
  ext i
  simp [swapUnitary, StandardForm.diagOp_apply]

/-- The automorphism of `ℂ²` that exchanges the two coordinates. -/
def swap : NormalStarAlgHom diagAlgebra.alg diagAlgebra.alg where
  toStarAlgHom :=
    (swapUnitary.conjStarAlgEquiv.toStarAlgHom.comp
      StandardForm.diagAlg.toStarSubalgebra.subtype).codRestrict _ fun x => by
        obtain ⟨d, hd⟩ := StandardForm.exists_eq_diagOp x.2
        show swapUnitary.conjStarAlgEquiv (x.1 : StandardForm.C2 →L[ℂ] StandardForm.C2) ∈ _
        rw [hd, conj_swapUnitary_diagOp]
        exact StandardForm.diagOp_mem _
  isNormal := by
    refine ⟨fun x => ?_, fun x _ => ?_⟩
    · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
        fun (v : StandardForm.C2) => ?_
      exact (swapUnitary.norm_map _).le.trans
        (((x.1 : StandardForm.C2 →L[ℂ] StandardForm.C2).le_opNorm _).trans_eq
          (congrArg (‖(x.1 : StandardForm.C2 →L[ℂ] StandardForm.C2)‖ * ·)
            (swapUnitary.symm.norm_map v)))
    · rw [ContinuousLinearMapWOT.tendsto_iff_forall_dual_apply_tendsto]
      intro v φ
      exact (((ContinuousLinearMapWOT.continuous_dual_apply (σ := RingHom.id ℂ)
        (swapUnitary.symm v) (φ ∘L (swapUnitary : StandardForm.C2 →L[ℂ] StandardForm.C2))).tendsto
          (toWOT x)).comp (Filter.tendsto_comap
            (f := (toWOT : diagAlgebra.Elements → StandardForm.C2 →WOT[ℂ] StandardForm.C2)))).mono_left
              inf_le_left

/-- The exchange applied twice is the identity. -/
theorem swap_swap (x : diagAlgebra.Elements) : swap.toStarAlgHom (swap.toStarAlgHom x) = x := by
  obtain ⟨d, hd⟩ := StandardForm.exists_eq_diagOp x.2
  refine Subtype.ext ?_
  show swapUnitary.conjStarAlgEquiv (swapUnitary.conjStarAlgEquiv x.1) = x.1
  rw [hd, conj_swapUnitary_diagOp, conj_swapUnitary_diagOp]
  simp

/-- The projection on the first coordinate, as an element of `ℂ²`. -/
def firstProjection : diagAlgebra.Elements :=
  ⟨StandardForm.diagOp ![1, 0], StandardForm.diagOp_mem _⟩

/-- The exchange moves the first projection. -/
theorem swap_firstProjection_ne : swap.toStarAlgHom firstProjection ≠ firstProjection := fun h => by
  have h' := congrArg
    (fun z : diagAlgebra.Elements => (show StandardForm.C2 from
      (z.1 : StandardForm.C2 →L[ℂ] StandardForm.C2) (EuclideanSpace.single 0 1)) 0) h
  change swapUnitary.conjStarAlgEquiv (StandardForm.diagOp ![1, 0])
    (EuclideanSpace.single 0 1) 0 = StandardForm.diagOp ![1, 0] (EuclideanSpace.single 0 1) 0 at h'
  rw [conj_swapUnitary_diagOp, StandardForm.diagOp_apply, StandardForm.diagOp_apply] at h'
  simp at h'

/-- The exchange as an automorphism of the constant defect `ℂ²` that fixes the trivial nets. -/
def swapIso : BicolouredNet.Iso diag diag where
  hom _ := swap
  bijective _ := ⟨Function.LeftInverse.injective swap_swap,
    Function.RightInverse.surjective swap_swap⟩
  natural _ _ := rfl
  natural_white _ x := by
    show swap.toStarAlgHom (coeff x • 1) = coeff x • 1
    rw [map_smul, map_one]
  natural_black _ x := by
    show swap.toStarAlgHom (coeff x • 1) = coeff x • 1
    rw [map_smul, map_one]

/-- The identity automorphism of a defect. -/
def refl {A B : Net} (D : BicolouredNet A B) : BicolouredNet.Iso D D where
  hom I := NormalStarAlgHom.id (D.alg I).alg
  bijective _ := Function.bijective_id
  natural _ _ := rfl
  natural_white _ _ := rfl
  natural_black _ _ := rfl

end ConformalNet.Constant

end
