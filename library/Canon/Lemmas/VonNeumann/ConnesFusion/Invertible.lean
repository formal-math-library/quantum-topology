import Canon.Lemmas.VonNeumann.CentralDecomposition
import Canon.Lemmas.VonNeumann.ConnesFusion.BoundedVectors
import Canon.Lemmas.VonNeumann.ConnesFusion.Functoriality
import Canon.Lemmas.VonNeumann.Modular.ConeUniqueness
import Canon.Lemmas.VonNeumann.NormalHom.Basic
import Canon.VonNeumann.Generated

/-!
# Fusion with a standard module

Let `S` be a standard form of `N`. If an `M`-`N`-bimodule `X` is unitarily the standard space of
`N` as a right module, the left action of `M` is that of a normal homomorphism `φ : M → N`, and
the fusion of `X` with an `N`-`P`-bimodule `Y` is `Y` with `M` acting through `φ`. The mirror
statement holds when `Y` is the standard space of `N` as a left module.

## Main results

* `VonNeumannAlgebra.StandardForm.unitaryHom`, `rep_unitaryHom`: the homomorphism.
* `VonNeumannAlgebra.RelativeTensorProduct.ofUnitaryFirst`: the fusion on the space of `Y`.
* `VonNeumannAlgebra.StandardForm.unitaryHomRight`, `right_unitaryHomRight`: mirror homomorphism.
* `VonNeumannAlgebra.RelativeTensorProduct.ofUnitarySecond`: the fusion on the space of `X`.
-/

universe u

open Filter Topology TomitaTakesaki
open scoped InnerProductSpace

noncomputable section

namespace VonNeumannAlgebra

variable {H K L : Type u}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  [NormedAddCommGroup L] [InnerProductSpace ℂ L] [CompleteSpace L]
  {M : VonNeumannAlgebra H} {N : VonNeumannAlgebra K} {P : VonNeumannAlgebra L}

/-- A normal map after a normal map between the algebras is normal. -/
private theorem IsNormalMap.comp_map {E : Type _} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] {f : N.toStarSubalgebra → (E →L[ℂ] E)}
    {φ : M.toStarSubalgebra → N.toStarSubalgebra} (hf : IsNormalMap f)
    (hφ : IsNormalMap fun x => (φ x : K →L[ℂ] K)) : IsNormalMap fun x => f (φ x) := by
  refine ⟨fun x => (hf.1 (φ x)).trans (hφ.1 x), fun x hx => ?_⟩
  refine Tendsto.comp (f := φ) (hf.2 (φ x) ((hφ.1 x).trans hx)) ?_
  refine tendsto_inf.2 ⟨?_, tendsto_principal.2 <| mem_inf_of_right <| mem_principal.2
    fun y hy => (hφ.1 y).trans hy⟩
  exact tendsto_comap_iff.2 (hφ.2 x hx)

namespace Bimodule

/-- A bimodule pulled back along a homomorphism of the algebra that acts from the left. -/
abbrev pullLeft (φ : NormalStarAlgHom M N) (Y : Bimodule N P) : Bimodule M P where
  space := Y.space
  left := Y.left.comp φ.toStarAlgHom
  right := Y.right
  left_normal := IsNormalMap.comp_map (φ := fun x => φ.toStarAlgHom x) Y.left_normal φ.isNormal
  right_normal := Y.right_normal
  left_right_comm x y := Y.left_right_comm (φ x) y

/-- A bimodule pulled back along a homomorphism of the algebra that acts from the right. -/
abbrev pullRight (ψ : NormalStarAlgHom P N) (X : Bimodule M N) : Bimodule M P where
  space := X.space
  left := X.left
  right := X.right.comp ψ.toStarAlgHom
  left_normal := X.left_normal
  right_normal := IsNormalMap.comp_map (f := fun y => (X.right y).unop)
    (φ := fun x => ψ.toStarAlgHom x) X.right_normal ψ.isNormal
  left_right_comm x y := X.left_right_comm x (ψ y)

end Bimodule

namespace StandardForm

variable (S : StandardForm N)

/-- An operator that commutes with the right action lies in the image of the representation. -/
theorem exists_rep_eq_of_commute {A : S.space →L[ℂ] S.space}
    (hA : ∀ y, A ∘L (S.right y).unop = (S.right y).unop ∘L A) : ∃ n, S.rep n = A :=
  S.mem_range_rep A <| Set.mem_centralizer_iff.2 fun g hg => by
    obtain ⟨y, rfl⟩ := (S.mem_commutant g).1 hg
    exact (hA y).symm

/-- Matrix coefficients of the right action are those of the representation at the conjugate
vectors. -/
theorem inner_right (y : N.toStarSubalgebra) (v w : S.space) :
    ⟪w, (S.right y).unop v⟫_ℂ = ⟪S.J v, S.rep y (S.J w)⟫_ℂ := by
  conv_lhs => rw [S.right_apply, ← S.J_J w, inner_map_map_antiunitary, map_star,
    ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_left]

/-- The right action is injective. -/
theorem right_injective : Function.Injective S.right := fun a b h => S.rep_injective <|
  ContinuousLinearMap.ext fun v => ext_inner_left ℂ fun w => by
    rw [← S.J_J v, ← S.J_J w, ← inner_right, ← inner_right, h]

section First

variable {X : Bimodule M N} (U : S.space ≃ₗᵢ[ℂ] X.space)
  (hU : ∀ y v, U ((S.right y).unop v) = (X.right y).unop (U v))

include hU

/-- A bounded vector of `X` is the unitary after a unique element of `N`. -/
theorem exists_coord (ξ : S.boundedVectors X) :
    ∃ n, ∀ v, U (S.rep n v) = (ξ : S.space →L[ℂ] X.space) v := by
  obtain ⟨n, hn⟩ := S.exists_rep_eq_of_commute
    (A := (U.symm : X.space →L[ℂ] S.space) ∘L (ξ : S.space →L[ℂ] X.space)) fun y =>
      ContinuousLinearMap.ext fun v => U.injective <| by
        show U (U.symm (ξ.1 ((S.right y).unop v))) = U ((S.right y).unop (U.symm (ξ.1 v)))
        rw [hU, U.apply_symm_apply, U.apply_symm_apply]
        exact DFunLike.congr_fun (mem_boundedVectors.1 ξ.2 y) v
  exact ⟨n, fun v => by rw [hn]; exact U.apply_symm_apply _⟩

/-- The element of `N` of a bounded vector. -/
def coord (ξ : S.boundedVectors X) : N.toStarSubalgebra := (S.exists_coord U hU ξ).choose

/-- The element of `N` of a bounded vector, applied. -/
theorem apply_coord (ξ : S.boundedVectors X) (v : S.space) :
    U (S.rep (S.coord U hU ξ) v) = (ξ : S.space →L[ℂ] X.space) v :=
  (S.exists_coord U hU ξ).choose_spec v

/-- The element of `N` of a bounded vector is unique. -/
theorem coord_eq {ξ : S.boundedVectors X} {n : N.toStarSubalgebra}
    (h : ∀ v, U (S.rep n v) = (ξ : S.space →L[ℂ] X.space) v) : S.coord U hU ξ = n :=
  S.rep_injective <| ContinuousLinearMap.ext fun v => U.injective <| by
    rw [apply_coord, h]

/-- The left action of `M` is that of an element of `N`. -/
theorem exists_unitaryHom (m : M.toStarSubalgebra) :
    ∃ n, ∀ v, U (S.rep n v) = X.left m (U v) := by
  let ξ : S.boundedVectors X :=
    ⟨X.left m ∘L (U : S.space →L[ℂ] X.space), mem_boundedVectors.2 fun y =>
      ContinuousLinearMap.ext fun v => by
        show X.left m (U ((S.right y).unop v)) = (X.right y).unop (X.left m (U v))
        rw [hU, ← mul_apply_eq_comp, X.left_right_comm, mul_apply_eq_comp]⟩
  exact ⟨S.coord U hU ξ, S.apply_coord U hU ξ⟩

/-- The element of `N` through which `m` acts on `X`. -/
def unitaryElt (m : M.toStarSubalgebra) : N.toStarSubalgebra :=
  (S.exists_unitaryHom U hU m).choose

/-- The element, transported by the unitary, is the left action of `X`. -/
theorem rep_unitaryElt (m : M.toStarSubalgebra) (v : S.space) :
    U (S.rep (S.unitaryElt U hU m) v) = X.left m (U v) :=
  (S.exists_unitaryHom U hU m).choose_spec v

/-- An element with the same action on `X` is the element. -/
theorem unitaryElt_eq {m : M.toStarSubalgebra} {n : N.toStarSubalgebra}
    (h : ∀ v, U (S.rep n v) = X.left m (U v)) : S.unitaryElt U hU m = n :=
  S.rep_injective <| ContinuousLinearMap.ext fun v => U.injective <| by
    rw [rep_unitaryElt, h]

/-- Adjoints go to adjoints. -/
theorem unitaryElt_star (a : M.toStarSubalgebra) :
    S.unitaryElt U hU (star a) = star (S.unitaryElt U hU a) :=
  S.rep_injective <| ContinuousLinearMap.ext fun v => ext_inner_left ℂ fun w => by
    rw [← U.inner_map_map, rep_unitaryElt, map_star, map_star,
      ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.star_eq_adjoint,
      ContinuousLinearMap.adjoint_inner_right, ContinuousLinearMap.adjoint_inner_right,
      ← rep_unitaryElt S U hU, U.inner_map_map]

/-- Matrix coefficients of the element. -/
theorem inner_rep_unitaryElt (m : M.toStarSubalgebra) (v w : S.space) :
    ⟪v, S.rep (S.unitaryElt U hU m) w⟫_ℂ = ⟪U v, X.left m (U w)⟫_ℂ := by
  rw [← rep_unitaryElt S U hU, U.inner_map_map]

/-- The element as a homomorphism of star algebras. -/
def unitaryStarHom : M.toStarSubalgebra →⋆ₐ[ℂ] N.toStarSubalgebra where
  toFun := S.unitaryElt U hU
  map_one' := S.unitaryElt_eq U hU fun v => by simp
  map_mul' a b := S.unitaryElt_eq U hU fun v => by
    simp only [map_mul, mul_apply_eq_comp, rep_unitaryElt]
  map_zero' := S.unitaryElt_eq U hU fun v => by simp
  map_add' a b := S.unitaryElt_eq U hU fun v => by
    simp only [map_add, add_apply, rep_unitaryElt]
  commutes' c := S.unitaryElt_eq U hU fun v => by
    simp only [Algebra.algebraMap_eq_smul_one, map_smul, map_one, smul_apply, one_apply_eq_self]
  map_star' := S.unitaryElt_star U hU

/-- The element has norm at most that of `m`. -/
theorem norm_unitaryElt_le (m : M.toStarSubalgebra) :
    ‖(S.unitaryElt U hU m : K →L[ℂ] K)‖ ≤ ‖(m : H →L[ℂ] H)‖ := by
  rw [← norm_starAlgHom_eq S.rep S.rep_injective]
  refine le_trans ?_ (X.left_normal.1 m)
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg (X.left m)) fun v => ?_
  rw [← U.norm_map, rep_unitaryElt]
  exact ((X.left m).le_opNorm _).trans (le_of_eq (by rw [U.norm_map]))

/-- The element depends normally on `m`. -/
theorem isNormalMap_unitaryElt :
    IsNormalMap fun m => (S.unitaryElt U hU m : K →L[ℂ] K) := by
  refine ⟨S.norm_unitaryElt_le U hU, fun x hx => ?_⟩
  refine tendsto_toWOT_of_injective S.rep S.rep_injective S.rep_normal (r := 1)
    (mem_inf_of_right <| mem_principal.2 fun y hy => (S.norm_unitaryElt_le U hU y).trans hy)
    fun v w => ?_
  simp only [inner_rep_unitaryElt]
  exact ContinuousLinearMapWOT.tendsto_iff_forall_inner_apply_tendsto.1
    (X.left_normal.2 x hx) _ _

/-- The homomorphism `M → N` through which `M` acts on `X`. -/
def unitaryHom : NormalStarAlgHom M N :=
  ⟨S.unitaryStarHom U hU, S.isNormalMap_unitaryElt U hU⟩

/-- The homomorphism, transported by the unitary, is the left action of `X`. -/
theorem rep_unitaryHom (m : M.toStarSubalgebra) (v : S.space) :
    U (S.rep (S.unitaryHom U hU m) v) = X.left m (U v) :=
  S.rep_unitaryElt U hU m v

/-- The coordinate of a translated bounded vector. -/
theorem coord_boundedVectorsComp (m : M.toStarSubalgebra) (ξ ξ' : S.boundedVectors X)
    (h : (ξ' : S.space →L[ℂ] X.space) = X.left m ∘L ξ) :
    S.coord U hU ξ' = S.unitaryHom U hU m * S.coord U hU ξ :=
  S.coord_eq U hU fun v => by
    rw [map_mul, mul_apply_eq_comp, rep_unitaryHom, apply_coord, h]
    rfl

/-- The inner product of two bounded vectors in coordinates. -/
theorem innerN_eq_star_coord_mul (ξ ξ' : S.boundedVectors X) :
    innerN ξ ξ' = star (S.coord U hU ξ) * S.coord U hU ξ' :=
  S.rep_injective <| ContinuousLinearMap.ext fun w => ext_inner_left ℂ fun v => by
    rw [inner_rep_innerN, map_mul, map_star, mul_apply_eq_comp,
      ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right,
      ← U.inner_map_map, apply_coord, apply_coord]

end First

section Second

variable {Y : Bimodule N P} (U : S.space ≃ₗᵢ[ℂ] Y.space)
  (hU : ∀ n v, U (S.rep n v) = Y.left n (U v))

include hU

/-- The right action of `P` is that of an element of `N`. -/
theorem exists_unitaryHomRight (z : P.toStarSubalgebra) :
    ∃ n, ∀ v, U ((S.right n).unop v) = (Y.right z).unop (U v) := by
  obtain ⟨n, hn⟩ := (S.mem_commutant ((U.symm : Y.space →L[ℂ] S.space) ∘L (Y.right z).unop ∘L
    (U : S.space →L[ℂ] Y.space))).1 <| Set.mem_centralizer_iff.2 fun g hg => by
      obtain ⟨x, rfl⟩ := hg
      refine ContinuousLinearMap.ext fun v => U.injective ?_
      show U (S.rep x (U.symm ((Y.right z).unop (U v)))) =
        U (U.symm ((Y.right z).unop (U (S.rep x v))))
      rw [hU, U.apply_symm_apply, U.apply_symm_apply, hU, ← mul_apply_eq_comp,
        Y.left_right_comm, mul_apply_eq_comp]
  exact ⟨n, fun v => by rw [hn]; exact U.apply_symm_apply _⟩

/-- The element of `N` through which `z` acts on `Y`. -/
def unitaryEltRight (z : P.toStarSubalgebra) : N.toStarSubalgebra :=
  (S.exists_unitaryHomRight U hU z).choose

/-- The element, transported by the unitary, is the right action of `Y`. -/
theorem right_unitaryEltRight (z : P.toStarSubalgebra) (v : S.space) :
    U ((S.right (S.unitaryEltRight U hU z)).unop v) = (Y.right z).unop (U v) :=
  (S.exists_unitaryHomRight U hU z).choose_spec v

/-- An element with the same action on `Y` is the element. -/
theorem unitaryEltRight_eq {z : P.toStarSubalgebra} {n : N.toStarSubalgebra}
    (h : ∀ v, U ((S.right n).unop v) = (Y.right z).unop (U v)) : S.unitaryEltRight U hU z = n :=
  S.right_injective <| MulOpposite.unop_injective <| ContinuousLinearMap.ext fun v =>
    U.injective <| by rw [right_unitaryEltRight, h]

/-- Adjoints go to adjoints. -/
theorem unitaryEltRight_star (a : P.toStarSubalgebra) :
    S.unitaryEltRight U hU (star a) = star (S.unitaryEltRight U hU a) :=
  S.right_injective <| MulOpposite.unop_injective <|
    ContinuousLinearMap.ext fun v => ext_inner_left ℂ fun w => by
      rw [← U.inner_map_map, right_unitaryEltRight, map_star, map_star, MulOpposite.unop_star,
        MulOpposite.unop_star, ContinuousLinearMap.star_eq_adjoint,
        ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right,
        ContinuousLinearMap.adjoint_inner_right, ← right_unitaryEltRight S U hU, U.inner_map_map]

/-- Matrix coefficients of the element. -/
theorem inner_rep_unitaryEltRight (z : P.toStarSubalgebra) (v w : S.space) :
    ⟪v, S.rep (S.unitaryEltRight U hU z) w⟫_ℂ = ⟪U (S.J w), (Y.right z).unop (U (S.J v))⟫_ℂ := by
  rw [← right_unitaryEltRight S U hU, U.inner_map_map, inner_right, S.J_J, S.J_J]

/-- The element as a homomorphism of star algebras. -/
def unitaryStarHomRight : P.toStarSubalgebra →⋆ₐ[ℂ] N.toStarSubalgebra where
  toFun := S.unitaryEltRight U hU
  map_one' := S.unitaryEltRight_eq U hU fun v => by simp
  map_mul' a b := S.unitaryEltRight_eq U hU fun v => by
    simp only [map_mul, MulOpposite.unop_mul, mul_apply_eq_comp, right_unitaryEltRight]
  map_zero' := S.unitaryEltRight_eq U hU fun v => by simp
  map_add' a b := S.unitaryEltRight_eq U hU fun v => by
    simp only [map_add, MulOpposite.unop_add, add_apply, right_unitaryEltRight]
  commutes' c := S.unitaryEltRight_eq U hU fun v => by
    simp only [Algebra.algebraMap_eq_smul_one, map_smul, map_one, MulOpposite.unop_smul,
      MulOpposite.unop_one, smul_apply, one_apply_eq_self]
  map_star' := S.unitaryEltRight_star U hU

/-- The element has norm at most that of `z`. -/
theorem norm_unitaryEltRight_le (z : P.toStarSubalgebra) :
    ‖(S.unitaryEltRight U hU z : K →L[ℂ] K)‖ ≤ ‖(z : L →L[ℂ] L)‖ := by
  rw [← norm_starAlgHom_eq S.rep S.rep_injective]
  refine le_trans ?_ (Y.right_normal.1 z)
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun w => ?_
  have h : ∀ v, ‖⟪v, S.rep (S.unitaryEltRight U hU z) w⟫_ℂ‖ ≤
      ‖(Y.right z).unop‖ * ‖w‖ * ‖v‖ := fun v => by
    rw [inner_rep_unitaryEltRight]
    refine (norm_inner_le_norm _ _).trans ?_
    rw [U.norm_map, LinearIsometryEquiv.norm_map, mul_comm ‖(Y.right z).unop‖, mul_assoc]
    refine mul_le_mul_of_nonneg_left (((Y.right z).unop.le_opNorm _).trans ?_) (norm_nonneg _)
    rw [U.norm_map, LinearIsometryEquiv.norm_map]
  have h' := h (S.rep (S.unitaryEltRight U hU z) w)
  rw [inner_self_eq_norm_sq_to_K, norm_pow, RCLike.norm_ofReal, abs_norm] at h'
  nlinarith [norm_nonneg (S.rep (S.unitaryEltRight U hU z) w),
    mul_nonneg (norm_nonneg (Y.right z).unop) (norm_nonneg w)]

/-- The element depends normally on `z`. -/
theorem isNormalMap_unitaryEltRight :
    IsNormalMap fun z => (S.unitaryEltRight U hU z : K →L[ℂ] K) := by
  refine ⟨S.norm_unitaryEltRight_le U hU, fun x hx => ?_⟩
  refine tendsto_toWOT_of_injective S.rep S.rep_injective S.rep_normal (r := 1)
    (mem_inf_of_right <| mem_principal.2 fun y hy =>
      (S.norm_unitaryEltRight_le U hU y).trans hy) fun v w => ?_
  simp only [inner_rep_unitaryEltRight]
  exact ContinuousLinearMapWOT.tendsto_iff_forall_inner_apply_tendsto.1
    (Y.right_normal.2 x hx) _ _

/-- The homomorphism `P → N` through which `P` acts on `Y`. -/
def unitaryHomRight : NormalStarAlgHom P N :=
  ⟨S.unitaryStarHomRight U hU, S.isNormalMap_unitaryEltRight U hU⟩

/-- The mirror homomorphism, transported by the unitary, is the right action of `Y`. -/
theorem right_unitaryHomRight (z : P.toStarSubalgebra) (v : S.space) :
    U ((S.right (S.unitaryHomRight U hU z)).unop v) = (Y.right z).unop (U v) :=
  S.right_unitaryEltRight U hU z v

end Second

end StandardForm

namespace RelativeTensorProduct

open StandardForm

variable {S : StandardForm N} {X : Bimodule M N}

/-- If `X` is the standard space as a right module, its fusion with `Y` is `Y`, with
`(U ∘ n) ⊠ η = n η`. -/
def ofUnitaryFirst (U : S.space ≃ₗᵢ[ℂ] X.space)
    (hU : ∀ y v, U ((S.right y).unop v) = (X.right y).unop (U v)) (Y : Bimodule N P) :
    RelativeTensorProduct S X Y where
  toBimodule := Y.pullLeft (S.unitaryHom U hU)
  tmul ξ η := Y.left (S.coord U hU ξ) η
  inner_tmul ξ ξ' η η' := by
    show ⟪Y.left (S.coord U hU ξ) η, Y.left (S.coord U hU ξ') η'⟫_ℂ = _
    rw [S.innerN_eq_star_coord_mul U hU ξ ξ', map_mul, map_star, mul_apply_eq_comp,
      ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right]
  dense_span := by
    refine Dense.mono (fun η _ => Submodule.subset_span
      ⟨(⟨(U : S.space →L[ℂ] X.space), mem_boundedVectors.2 fun y =>
        ContinuousLinearMap.ext fun v => hU y v⟩, η), ?_⟩) dense_univ
    show Y.left (S.coord U hU _) η = η
    rw [S.coord_eq U hU (n := 1) fun v => by rw [map_one]; rfl, map_one, one_apply_eq_self]
  left_tmul x ξ ξ' η h := by
    show Y.left (S.unitaryHom U hU x) (Y.left (S.coord U hU ξ) η) = Y.left (S.coord U hU ξ') η
    rw [S.coord_boundedVectorsComp U hU x ξ ξ' h, map_mul, mul_apply_eq_comp]
  tmul_right z ξ η := by
    show (Y.right z).unop (Y.left _ η) = Y.left _ ((Y.right z).unop η)
    rw [← mul_apply_eq_comp, ← Y.left_right_comm, mul_apply_eq_comp]

/-- If `Y` is the standard space as a left module, the fusion of `X` with it is `X`, with
`ξ ⊠ U v = ξ v`. -/
def ofUnitarySecond (X : Bimodule M N) {Y : Bimodule N P} (U : S.space ≃ₗᵢ[ℂ] Y.space)
    (hU : ∀ n v, U (S.rep n v) = Y.left n (U v)) : RelativeTensorProduct S X Y where
  toBimodule := X.pullRight (S.unitaryHomRight U hU)
  tmul ξ η := (ξ : S.space →L[ℂ] X.space) (U.symm η)
  inner_tmul ξ ξ' η η' := by
    show ⟪ξ.1 (U.symm η), ξ'.1 (U.symm η')⟫_ℂ = _
    rw [← inner_rep_innerN, ← U.inner_map_map, hU, U.apply_symm_apply, U.apply_symm_apply]
  dense_span := by
    refine Dense.mono ?_ (Submodule.dense_iff_topologicalClosure_eq_top.2
      (topologicalClosure_boundedRange_eq_top S X))
    refine Submodule.span_le.2 ?_
    rintro _ ⟨ξ, v, rfl⟩
    exact Submodule.subset_span ⟨(ξ, U v), congrArg ξ.1 (U.symm_apply_apply v)⟩
  left_tmul x ξ ξ' η h := by
    show X.left x (ξ.1 (U.symm η)) = ξ'.1 (U.symm η)
    rw [h]
    rfl
  tmul_right z ξ η := by
    show (X.right (S.unitaryHomRight U hU z)).unop (ξ.1 (U.symm η)) =
      ξ.1 (U.symm ((Y.right z).unop η))
    rw [← ContinuousLinearMap.comp_apply, ← mem_boundedVectors.1 ξ.2,
      ContinuousLinearMap.comp_apply]
    refine congrArg ξ.1 (U.injective ?_)
    rw [S.right_unitaryHomRight U hU, U.apply_symm_apply, U.apply_symm_apply]

end RelativeTensorProduct

end VonNeumannAlgebra
