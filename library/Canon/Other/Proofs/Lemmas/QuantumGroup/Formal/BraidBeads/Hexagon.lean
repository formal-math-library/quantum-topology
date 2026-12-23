import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.CoreAxioms.Upsilon
import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.RootLegs.Beads
import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.TwistedRMatrix

/-!
# The hexagons in the completed tensor powers of `U_√ℏ`

The comultiplication in one leg of the square goes down to the powers of `U_√ℏ`. The hexagon
identities there say that it takes the R-matrix to a product of two beads.

## Main definitions

* `Canon.FormalQuantumGroup.IsStandardData.rootComulFirst`, `rootComulSecond`: the
  comultiplication in one leg.

## Main statements

* `Canon.FormalQuantumGroup.rootComulFirst_rootRMatrix`, `rootComulSecond_rootRMatrix`.
-/

open scoped TensorProduct
open PowerSeries

noncomputable section

namespace Canon.FormalQuantumGroup

variable {I : Type*} {k : Type*} [CommRing k] [Algebra ℚ k] {a : I → I → ℤ} {d : I → kˣ}

/-- A map of constants respecting the relations, on the classes of series in `√ℏ`. -/
def rootExtendConst (φ : (⨂[k] _ : Fin 2, Free I k) →ₐ[k] PowerSeries (⨂[k] _ : Fin 3, Free I k))
    (hφ : ∀ u ∈ relationIdeal d a 2, HAdic.extend φ u ∈ relationIdeal d a 3) :
    RootPower a d 2 →ₐ[PowerSeries k] RootPower a d 3 :=
  let ψ := (HAdic.squareParameter (k := k)).comp φ
  let f : RootPower a d 2 →ₐ[k] RootPower a d 3 :=
    (rootRelationIdeal a d 2).ringCon.liftₐ ((rootMk a d 3).comp (HAdic.extend ψ))
      fun x y hxy ↦ by
        refine rootMk_eq_rootMk_iff.2 ?_
        simp only [RingHom.coe_coe]
        rw [← map_sub]
        refine HAdic.map_mem_closedSpan (HAdic.extend ψ).toRingHom (HAdic.extend_X _) ?_
          ((TwoSidedIdeal.rel_iff _ _ _).1 hxy)
        rintro _ ⟨_, ⟨i, r, hr, rfl⟩, rfl⟩
        change HAdic.extend ψ (HAdic.squareParameter (k := k) (legSeries (k := k) i r)) ∈
          rootRelationIdeal a d 3
        rw [HAdic.extend_squareParameter, mem_rootRelationIdeal_iff,
          HAdic.evenPart_squareParameter, HAdic.oddPart_squareParameter]
        exact ⟨hφ _ (HAdic.subset_closedSpan _ ⟨i, r, hr, rfl⟩), TwoSidedIdeal.zero_mem _⟩
  { f.toRingHom with
    commutes' := fun r ↦ by
      change rootMk a d 3 (HAdic.extend ψ (scalarSeries r)) = rootMk a d 3 (scalarSeries r)
      rw [HAdic.extend_scalarSeries] }

/-- The extension on the classes of series in `ℏ`. -/
theorem rootExtendConst_squareParameter
    (φ : (⨂[k] _ : Fin 2, Free I k) →ₐ[k] PowerSeries (⨂[k] _ : Fin 3, Free I k))
    (hφ : ∀ u ∈ relationIdeal d a 2, HAdic.extend φ u ∈ relationIdeal d a 3)
    (u : PowerSeries (⨂[k] _ : Fin 2, Free I k)) :
    rootExtendConst φ hφ (rootMk a d 2 (HAdic.squareParameter (k := k) u)) =
      rootMk a d 3 (HAdic.squareParameter (k := k) (HAdic.extend φ u)) :=
  congrArg (rootMk a d 3) (HAdic.extend_squareParameter φ u)

/-- Congruent series have equal classes in `√ℏ`. -/
theorem rootMk_squareParameter_eq {n : ℕ} {u v : PowerSeries (⨂[k] _ : Fin n, Free I k)}
    (h : u - v ∈ relationIdeal d a n) :
    rootMk a d n (HAdic.squareParameter (k := k) u) =
      rootMk a d n (HAdic.squareParameter (k := k) v) := by
  rw [rootMk_eq_rootMk_iff, ← map_sub, mem_rootRelationIdeal_iff, HAdic.evenPart_squareParameter,
    HAdic.oddPart_squareParameter]
  exact ⟨h, TwoSidedIdeal.zero_mem _⟩

variable [Fintype I] [DecidableEq I] {D : CartanDatum I} {w : List I} (h : IsStandardData D d w)

/-- The comultiplication in the first leg of the square of `U_√ℏ`. -/
def IsStandardData.rootComulFirst :
    RootPower D.a d 2 →ₐ[PowerSeries k] RootPower D.a d 3 :=
  rootExtendConst (comulFirst (comul d)) fun _ ↦
    extend_comulFirst_mem h.symmetric D.a_self fun _ _ hij ↦ D.a_nonpos hij

/-- The comultiplication in the second leg of the square of `U_√ℏ`. -/
def IsStandardData.rootComulSecond :
    RootPower D.a d 2 →ₐ[PowerSeries k] RootPower D.a d 3 :=
  rootExtendConst (comulSecond (comul d)) fun _ ↦
    extend_comulSecond_mem h.symmetric D.a_self fun _ _ hij ↦ D.a_nonpos hij

omit [Fintype I] [DecidableEq I] in
/-- The first comultiplication on the first leg. -/
theorem rootComulFirst_singleLeg_zero (x : RootPower D.a d 1) :
    h.rootComulFirst (rootPlace D.a d (singleLeg 0) x) =
      rootPlace D.a d (pairLeg (show (0 : Fin 3) ≠ 1 by decide)) (h.rootComul x) :=
  DFunLike.congr_fun (rootPower_algHom_ext
    (φ := h.rootComulFirst.comp (rootPlace D.a d (singleLeg 0)))
    (ψ := (rootPlace D.a d (pairLeg (show (0 : Fin 3) ≠ 1 by decide))).comp h.rootComul)
    fun i y ↦ by
      obtain ⟨u, rfl⟩ := RingCon.mk'_surjective (c := (definingIdeal D.a d).ringCon) y
      obtain rfl : i = 0 := Subsingleton.elim i 0
      change h.rootComulFirst (rootPlace D.a d (singleLeg 0)
          (rootLeg D.a d 0 (FormalQuantumGroup.mk D.a d u))) =
        rootPlace D.a d (pairLeg _)
          (h.rootComul (rootLeg D.a d 0 (FormalQuantumGroup.mk D.a d u)))
      rw [rootPlace_rootLeg, h.rootComul_rootLeg, rootPlace_rootMk,
        HAdic.mapAlgHom_squareParameter, rootLeg_mk, IsStandardData.rootComulFirst,
        rootExtendConst_squareParameter]
      congr 2
      rw [show singleLeg (0 : Fin 2) (0 : Fin 1) = 0 from rfl, legSeries, HAdic.extend_map_right,
        comulFirst_comp_zero, HAdic.extend_map_left]
      rfl) x

omit [Fintype I] [DecidableEq I] in
/-- The first comultiplication on the second leg. -/
theorem rootComulFirst_singleLeg_one (x : RootPower D.a d 1) :
    h.rootComulFirst (rootPlace D.a d (singleLeg 1) x) = rootPlace D.a d (singleLeg 2) x :=
  DFunLike.congr_fun (rootPower_algHom_ext
    (φ := h.rootComulFirst.comp (rootPlace D.a d (singleLeg 1)))
    (ψ := rootPlace D.a d (singleLeg (2 : Fin 3))) fun i y ↦ by
      obtain ⟨u, rfl⟩ := RingCon.mk'_surjective (c := (definingIdeal D.a d).ringCon) y
      change h.rootComulFirst (rootPlace D.a d (singleLeg 1)
          (rootLeg D.a d i (FormalQuantumGroup.mk D.a d u))) =
        rootPlace D.a d (singleLeg 2) (rootLeg D.a d i (FormalQuantumGroup.mk D.a d u))
      rw [rootPlace_rootLeg, rootPlace_rootLeg, rootLeg_mk, rootLeg_mk,
        IsStandardData.rootComulFirst, rootExtendConst_squareParameter]
      congr 2
      rw [show singleLeg (1 : Fin 2) i = 1 from rfl, show singleLeg (2 : Fin 3) i = 2 from rfl,
        legSeries, HAdic.extend_map_right, comulFirst_comp_one, legSeries, HAdic.extend_map_left,
        ← AlgHom.comp_id (constSeries k (Free I k)), HAdic.extend_constSeries_comp]
      ext; simp [mapAlgHom_apply]) x

/-- The beads from leg to leg. -/
theorem rootComulFirst_rootRMatrix :
    h.rootComulFirst (rootRMatrix h) =
      (legBead h (0 : Fin 3) 2 : RootPower D.a d 3) * legBead h (1 : Fin 3) 2 := by
  have hR := ((isStandardRMatrix_rMatrixSeries h).isUniversalRMatrix h.isFiniteType).comul_first
  rw [coe_rootRMatrix, IsStandardData.rootComulFirst, rootExtendConst_squareParameter,
    coe_legBead_of_ne h (show (0 : Fin 3) ≠ 2 by decide),
    coe_legBead_of_ne h (show (1 : Fin 3) ≠ 2 by decide), coe_rootRMatrix, rootPlace_rootMk,
    rootPlace_rootMk, HAdic.mapAlgHom_squareParameter, HAdic.mapAlgHom_squareParameter, ← map_mul,
    ← map_mul]
  exact rootMk_squareParameter_eq hR

/-- The beads from leg to leg, for the second leg. -/
theorem rootComulSecond_rootRMatrix :
    h.rootComulSecond (rootRMatrix h) =
      (legBead h (0 : Fin 3) 2 : RootPower D.a d 3) * legBead h (0 : Fin 3) 1 := by
  have hR := ((isStandardRMatrix_rMatrixSeries h).isUniversalRMatrix h.isFiniteType).comul_second
  rw [coe_rootRMatrix, IsStandardData.rootComulSecond, rootExtendConst_squareParameter,
    coe_legBead_of_ne h (show (0 : Fin 3) ≠ 2 by decide),
    coe_legBead_of_ne h (show (0 : Fin 3) ≠ 1 by decide), coe_rootRMatrix, rootPlace_rootMk,
    rootPlace_rootMk, HAdic.mapAlgHom_squareParameter, HAdic.mapAlgHom_squareParameter, ← map_mul,
    ← map_mul]
  exact rootMk_squareParameter_eq hR

omit [Fintype I] [DecidableEq I] in
/-- The second comultiplication on the first leg. -/
theorem rootComulSecond_singleLeg_zero (x : RootPower D.a d 1) :
    h.rootComulSecond (rootPlace D.a d (singleLeg 0) x) = rootPlace D.a d (singleLeg 0) x :=
  DFunLike.congr_fun (rootPower_algHom_ext
    (φ := h.rootComulSecond.comp (rootPlace D.a d (singleLeg 0)))
    (ψ := rootPlace D.a d (singleLeg (0 : Fin 3))) fun i y ↦ by
      obtain ⟨u, rfl⟩ := RingCon.mk'_surjective (c := (definingIdeal D.a d).ringCon) y
      change h.rootComulSecond (rootPlace D.a d (singleLeg 0)
          (rootLeg D.a d i (FormalQuantumGroup.mk D.a d u))) =
        rootPlace D.a d (singleLeg 0) (rootLeg D.a d i (FormalQuantumGroup.mk D.a d u))
      rw [rootPlace_rootLeg, rootPlace_rootLeg, rootLeg_mk, rootLeg_mk,
        IsStandardData.rootComulSecond, rootExtendConst_squareParameter]
      congr 2
      rw [show singleLeg (0 : Fin 2) i = 0 from rfl, show singleLeg (0 : Fin 3) i = 0 from rfl,
        legSeries, HAdic.extend_map_right, comulSecond_comp_zero, legSeries, HAdic.extend_map_left,
        ← AlgHom.comp_id (constSeries k (Free I k)), HAdic.extend_constSeries_comp]
      ext; simp [mapAlgHom_apply]) x

omit [Fintype I] [DecidableEq I] in
/-- The second comultiplication on the second leg. -/
theorem rootComulSecond_singleLeg_one (x : RootPower D.a d 1) :
    h.rootComulSecond (rootPlace D.a d (singleLeg 1) x) =
      rootPlace D.a d (pairLeg (show (1 : Fin 3) ≠ 2 by decide)) (h.rootComul x) :=
  DFunLike.congr_fun (rootPower_algHom_ext
    (φ := h.rootComulSecond.comp (rootPlace D.a d (singleLeg 1)))
    (ψ := (rootPlace D.a d (pairLeg (show (1 : Fin 3) ≠ 2 by decide))).comp h.rootComul)
    fun i y ↦ by
      obtain ⟨u, rfl⟩ := RingCon.mk'_surjective (c := (definingIdeal D.a d).ringCon) y
      obtain rfl : i = 0 := Subsingleton.elim i 0
      change h.rootComulSecond (rootPlace D.a d (singleLeg 1)
          (rootLeg D.a d 0 (FormalQuantumGroup.mk D.a d u))) =
        rootPlace D.a d (pairLeg _)
          (h.rootComul (rootLeg D.a d 0 (FormalQuantumGroup.mk D.a d u)))
      rw [rootPlace_rootLeg, h.rootComul_rootLeg, rootPlace_rootMk,
        HAdic.mapAlgHom_squareParameter, rootLeg_mk, IsStandardData.rootComulSecond,
        rootExtendConst_squareParameter]
      congr 2
      rw [show singleLeg (1 : Fin 2) (0 : Fin 1) = 1 from rfl, legSeries, HAdic.extend_map_right,
        comulSecond_comp_one, HAdic.extend_map_left]
      rfl) x

omit [Fintype I] [DecidableEq I] in
/-- The comultiplication in the second leg is the one in the first, the legs exchanged. -/
theorem rootComulFirst_swap (z : RootPower D.a d 2) :
    h.rootComulFirst (rootPlace D.a d (pairLeg (show (1 : Fin 2) ≠ 0 by decide)) z) =
      rootPlace D.a d (⟨![2, 0, 1], by decide⟩ : Fin 3 ↪ Fin 3) (h.rootComulSecond z) := by
  refine LinearMap.congr_fun (linearMap_ext_pair
    (F := h.rootComulFirst.toLinearMap ∘ₗ
      (rootPlace D.a d (pairLeg (show (1 : Fin 2) ≠ 0 by decide))).toLinearMap)
    (G := (rootPlace D.a d (⟨![2, 0, 1], by decide⟩ : Fin 3 ↪ Fin 3)).toLinearMap ∘ₗ
      h.rootComulSecond.toLinearMap) fun x y ↦ ?_) z
  simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, map_mul, rootPlace_rootPlace,
    show (singleLeg (0 : Fin 2)).trans (pairLeg (show (1 : Fin 2) ≠ 0 by decide)) = singleLeg 1
      from Function.Embedding.ext fun _ ↦ rfl,
    show (singleLeg (1 : Fin 2)).trans (pairLeg (show (1 : Fin 2) ≠ 0 by decide)) = singleLeg 0
      from Function.Embedding.ext fun _ ↦ rfl,
    rootComulFirst_singleLeg_zero, rootComulFirst_singleLeg_one,
    rootComulSecond_singleLeg_zero, rootComulSecond_singleLeg_one]
  rw [show (singleLeg (0 : Fin 3)).trans (⟨![2, 0, 1], by decide⟩ : Fin 3 ↪ Fin 3) = singleLeg 2
      from Function.Embedding.ext fun _ ↦ rfl,
    show (pairLeg (show (1 : Fin 3) ≠ 2 by decide)).trans
        (⟨![2, 0, 1], by decide⟩ : Fin 3 ↪ Fin 3) = pairLeg (show (0 : Fin 3) ≠ 1 by decide) from
      Function.Embedding.ext fun i ↦ by fin_cases i <;> rfl]

end Canon.FormalQuantumGroup

end
