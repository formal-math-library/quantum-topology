import Canon.Lemmas.VonNeumann.ConnesFusion.Invertible

/-!
# Fusion with a corner of the standard space

Let `S` be a standard form of `N` and `p` a projection of `N`. If an `M`-`N`-bimodule `X` is the
subspace `p L²N` as a right module, the fusion of `X` with an `N`-`P`-bimodule `Y` is the subspace
`p Y`, on which `M` acts through the elements of `p N p` by which it acts on `X`. For `p = 1` this
is the fusion with a standard module.

## Main results

* `VonNeumannAlgebra.RelativeTensorProduct.ofCorner`: the fusion on `p Y`.
* `VonNeumannAlgebra.RelativeTensorProduct.ofCorner_tmul`: the elementary tensors.
-/

universe u

open scoped InnerProductSpace

noncomputable section

namespace VonNeumannAlgebra

variable {H K L : Type u}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  [NormedAddCommGroup L] [InnerProductSpace ℂ L] [CompleteSpace L]
  {M : VonNeumannAlgebra H} {N : VonNeumannAlgebra K} {P : VonNeumannAlgebra L}

open StandardForm

namespace StandardForm

variable {S : StandardForm N} {X : Bimodule M N} (U : X.space →ₗᵢ[ℂ] S.space)
  (hU : ∀ y v, U ((X.right y).unop v) = (S.right y).unop (U v))

include hU

/-- A bounded vector of a corner is an element of the algebra. -/
theorem exists_cornerCoord (ξ : S.boundedVectors X) :
    ∃ n, ∀ v, S.rep n v = U ((ξ : S.space →L[ℂ] X.space) v) := by
  obtain ⟨n, hn⟩ := S.exists_rep_eq_of_commute
    (A := U.toContinuousLinearMap ∘L (ξ : S.space →L[ℂ] X.space)) fun y =>
      ContinuousLinearMap.ext fun v =>
        (congrArg U (DFunLike.congr_fun (mem_boundedVectors.1 ξ.2 y) v)).trans (hU y _)
  exact ⟨n, fun v => DFunLike.congr_fun hn v⟩

/-- The element of a bounded vector of a corner. -/
def cornerCoord (ξ : S.boundedVectors X) : N.toStarSubalgebra :=
  (exists_cornerCoord U hU ξ).choose

/-- The element of a bounded vector of a corner, applied. -/
theorem rep_cornerCoord (ξ : S.boundedVectors X) (v : S.space) :
    S.rep (cornerCoord U hU ξ) v = U ((ξ : S.space →L[ℂ] X.space) v) :=
  (exists_cornerCoord U hU ξ).choose_spec v

/-- The element of a bounded vector of a corner is unique. -/
theorem cornerCoord_eq {ξ : S.boundedVectors X} {n : N.toStarSubalgebra}
    (h : ∀ v, S.rep n v = U ((ξ : S.space →L[ℂ] X.space) v)) : cornerCoord U hU ξ = n :=
  S.rep_injective <| ContinuousLinearMap.ext fun v => by rw [rep_cornerCoord, h]

/-- The inner product of two bounded vectors of a corner. -/
theorem innerN_eq_star_cornerCoord_mul (ξ ξ' : S.boundedVectors X) :
    innerN ξ ξ' = star (cornerCoord U hU ξ) * cornerCoord U hU ξ' :=
  S.rep_injective <| ContinuousLinearMap.ext fun w => ext_inner_left ℂ fun v => by
    rw [inner_rep_innerN, map_mul, map_star, mul_apply_eq_comp,
      ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right,
      rep_cornerCoord, rep_cornerCoord, U.inner_map_map]

/-- The elements of the corner are fixed by its projection. -/
theorem mul_cornerCoord {p : N.toStarSubalgebra} (hrange : ∀ x, S.rep p (U x) = U x)
    (ξ : S.boundedVectors X) : p * cornerCoord U hU ξ = cornerCoord U hU ξ :=
  S.rep_injective <| ContinuousLinearMap.ext fun v => by
    rw [map_mul, mul_apply_eq_comp, rep_cornerCoord, hrange]

omit hU in
/-- The adjoint of an isometry undoes it. -/
theorem adjoint_apply_isometry {E F : Type u} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    (J : E →ₗᵢ[ℂ] F) (x : E) : ContinuousLinearMap.adjoint J.toContinuousLinearMap (J x) = x :=
  DFunLike.congr_fun ((ContinuousLinearMap.norm_map_iff_adjoint_comp_self
    J.toContinuousLinearMap).1 J.norm_map) x

/-- The adjoint of the isometry onto a corner commutes with the right actions. -/
theorem adjoint_isometry_mem_boundedVectors :
    ContinuousLinearMap.adjoint U.toContinuousLinearMap ∈ S.boundedVectors X :=
  mem_boundedVectors.2 fun y => ContinuousLinearMap.ext fun v => ext_inner_left ℂ fun x => by
    show ⟪x, ContinuousLinearMap.adjoint U.toContinuousLinearMap ((S.right y).unop v)⟫_ℂ =
      ⟪x, (X.right y).unop (ContinuousLinearMap.adjoint U.toContinuousLinearMap v)⟫_ℂ
    have e := congrArg (fun A : S.space →L[ℂ] S.space => A (U x))
      (StandardForm.adjoint_right S.toBimodule y)
    have e' : ContinuousLinearMap.adjoint (S.right y).unop (U x) =
        U ((X.right (star y)).unop x) := e.trans (hU (star y) x).symm
    rw [ContinuousLinearMap.adjoint_inner_right,
      ← ContinuousLinearMap.adjoint_inner_left (X.right y).unop,
      StandardForm.adjoint_right X y, ContinuousLinearMap.adjoint_inner_right]
    show ⟪U x, (S.right y).unop v⟫_ℂ = ⟪U ((X.right (star y)).unop x), v⟫_ℂ
    rw [← e', ContinuousLinearMap.adjoint_inner_left]

end StandardForm

namespace RelativeTensorProduct

variable {S : StandardForm N} {X : Bimodule M N} {Y : Bimodule N P} {Z : Bimodule M P}

/-- **Fusion with a corner.** If `X` is `p L²N` as a right module, the fusion of `X` with `Y` is
any bimodule `Z` that is `p Y`, the left action being that of the elements of the corner. -/
def ofCorner (p : N.toStarSubalgebra) (U : X.space →ₗᵢ[ℂ] S.space)
    (hU : ∀ y v, U ((X.right y).unop v) = (S.right y).unop (U v))
    (hrange : ∀ v, S.rep p v = v ↔ v ∈ Set.range U) (hidem : p * p = p)
    (J : Z.space →ₗᵢ[ℂ] Y.space) (hJ : ∀ z w, J ((Z.right z).unop w) = (Y.right z).unop (J w))
    (hJrange : ∀ v, Y.left p v = v ↔ v ∈ Set.range J)
    (hJleft : ∀ m n, (∀ x, U (X.left m x) = S.rep n (U x)) →
      ∀ w, J (Z.left m w) = Y.left n (J w)) :
    RelativeTensorProduct S X Y where
  toBimodule := Z
  tmul ξ η := ContinuousLinearMap.adjoint J.toContinuousLinearMap
    (Y.left (S.cornerCoord U hU ξ) η)
  inner_tmul ξ ξ' η η' := by
    have hp : ∀ x, S.rep p (U x) = U x := fun x => (hrange _).2 ⟨x, rfl⟩
    have hJ' : ∀ ζ : S.boundedVectors X, ∀ v, J (ContinuousLinearMap.adjoint
        J.toContinuousLinearMap (Y.left (S.cornerCoord U hU ζ) v)) =
          Y.left (S.cornerCoord U hU ζ) v := fun ζ v => by
      obtain ⟨w, hw⟩ := (hJrange (Y.left (S.cornerCoord U hU ζ) v)).1
        (by rw [← mul_apply_eq_comp, ← map_mul, S.mul_cornerCoord U hU hp])
      rw [← hw, StandardForm.adjoint_apply_isometry]
    rw [← J.inner_map_map, hJ', hJ', S.innerN_eq_star_cornerCoord_mul U hU ξ ξ', map_mul, map_star,
      mul_apply_eq_comp, ContinuousLinearMap.star_eq_adjoint,
      ContinuousLinearMap.adjoint_inner_right]
  dense_span := by
    have hpU : ∀ v, S.rep p v = U (ContinuousLinearMap.adjoint U.toContinuousLinearMap
        (S.rep p v)) := fun v => by
      obtain ⟨x, hx⟩ := (hrange (S.rep p v)).1 (by rw [← mul_apply_eq_comp, ← map_mul, hidem])
      rw [← hx, StandardForm.adjoint_apply_isometry]
    let ξ₀ : S.boundedVectors X := ⟨ContinuousLinearMap.adjoint U.toContinuousLinearMap ∘L S.rep p,
      mem_boundedVectors.2 fun y => by
        rw [ContinuousLinearMap.comp_assoc,
          show S.rep p ∘L (S.right y).unop = (S.right y).unop ∘L S.rep p from
            S.toBimodule.left_right_comm p y,
          ← ContinuousLinearMap.comp_assoc,
          mem_boundedVectors.1 (StandardForm.adjoint_isometry_mem_boundedVectors U hU) y,
          ContinuousLinearMap.comp_assoc]⟩
    refine Dense.mono (fun w _ => Submodule.subset_span ⟨(ξ₀, J w), ?_⟩) dense_univ
    show ContinuousLinearMap.adjoint J.toContinuousLinearMap (Y.left _ (J w)) = w
    rw [S.cornerCoord_eq U hU (n := p) hpU, (hJrange _).2 ⟨w, rfl⟩,
      StandardForm.adjoint_apply_isometry]
  left_tmul m ξ ξ' η h := by
    have hc : ∀ y, (U.toContinuousLinearMap ∘L X.left m ∘L
        ContinuousLinearMap.adjoint U.toContinuousLinearMap) ∘L (S.right y).unop =
          (S.right y).unop ∘L (U.toContinuousLinearMap ∘L X.left m ∘L
            ContinuousLinearMap.adjoint U.toContinuousLinearMap) := fun y =>
      ContinuousLinearMap.ext fun v =>
        ((congrArg (fun t => U (X.left m t)) (DFunLike.congr_fun (mem_boundedVectors.1
          (StandardForm.adjoint_isometry_mem_boundedVectors U hU) y) v)).trans
            (congrArg U (DFunLike.congr_fun (X.left_right_comm m y) _))).trans (hU y _)
    obtain ⟨n, hn⟩ := S.exists_rep_eq_of_commute hc
    have hn' : ∀ x, U (X.left m x) = S.rep n (U x) := fun x => by
      rw [hn]
      show U (X.left m x) = U (X.left m
        (ContinuousLinearMap.adjoint U.toContinuousLinearMap (U x)))
      rw [StandardForm.adjoint_apply_isometry]
    have hpc : ∀ v, Y.left p (Y.left (S.cornerCoord U hU ξ) v) =
        Y.left (S.cornerCoord U hU ξ) v := fun v => by
      rw [← mul_apply_eq_comp, ← map_mul,
        S.mul_cornerCoord U hU fun x => (hrange _).2 ⟨x, rfl⟩]
    obtain ⟨w, hw⟩ := (hJrange _).1 (hpc η)
    show Z.left m (ContinuousLinearMap.adjoint J.toContinuousLinearMap _) =
      ContinuousLinearMap.adjoint J.toContinuousLinearMap (Y.left (S.cornerCoord U hU ξ') η)
    rw [S.cornerCoord_eq U hU (ξ := ξ') (n := n * S.cornerCoord U hU ξ) fun v => by
        rw [map_mul, mul_apply_eq_comp, StandardForm.rep_cornerCoord, ← hn', h]
        rfl,
      map_mul, mul_apply_eq_comp, ← hw, StandardForm.adjoint_apply_isometry, ← hJleft m n hn',
      StandardForm.adjoint_apply_isometry]
  tmul_right z ξ η := by
    obtain ⟨w, hw⟩ := (hJrange (Y.left (S.cornerCoord U hU ξ) η)).1
      (by rw [← mul_apply_eq_comp, ← map_mul,
        S.mul_cornerCoord U hU fun x => (hrange _).2 ⟨x, rfl⟩])
    show (Z.right z).unop (ContinuousLinearMap.adjoint J.toContinuousLinearMap _) = _
    rw [← mul_apply_eq_comp (Y.left _) (Y.right z).unop, Y.left_right_comm, mul_apply_eq_comp,
      ← hw, StandardForm.adjoint_apply_isometry, ← hJ, StandardForm.adjoint_apply_isometry]

/-- The elementary tensors of a fusion with a corner. -/
theorem ofCorner_tmul (p : N.toStarSubalgebra) (U : X.space →ₗᵢ[ℂ] S.space) (hU) (hrange) (hidem)
    (J : Z.space →ₗᵢ[ℂ] Y.space) (hJ) (hJrange) (hJleft) (ξ : S.boundedVectors X) (η : Y.space) :
    J ((ofCorner p U hU hrange hidem J hJ hJrange hJleft).tmul ξ η) =
      Y.left (S.cornerCoord U hU ξ) η := by
  obtain ⟨w, hw⟩ := (hJrange (Y.left (S.cornerCoord U hU ξ) η)).1
    (by rw [← mul_apply_eq_comp, ← map_mul,
      S.mul_cornerCoord U hU fun x => (hrange _).2 ⟨x, rfl⟩])
  show J (ContinuousLinearMap.adjoint J.toContinuousLinearMap _) = _
  rw [← hw, StandardForm.adjoint_apply_isometry]

end RelativeTensorProduct

end VonNeumannAlgebra
