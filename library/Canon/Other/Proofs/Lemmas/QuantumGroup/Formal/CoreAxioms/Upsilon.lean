import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.CoreAxioms.LegAction
import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.RootLegs.Project

/-!
# The map `Υ` of two elements of `U_√ℏ`

`Υ (u, c) = ∑ u' c' S (u'') S (c'')` can be grouped as `∑ (u ▷ c') S (c'')` and as
`∑ u' (c ▷ S (u''))`. So it takes the core subalgebra and anything into the core subalgebra, in
either order, when the core is closed under products and stable under the antipode, the
comultiplication and the adjoint action.

## Main definitions

* `Canon.FormalQuantumGroup.sandwichLeg`: a pair of legs acting on one leg by `z ↦ u z S (v)`.
* `Canon.FormalQuantumGroup.upsilon`: the map `Υ`.

## Main statements

* `Canon.FormalQuantumGroup.sandwichLeg_sandwichLeg_pair`, `sandwichLeg_pair_sandwichLeg`:
  the two groupings.
* `Canon.FormalQuantumGroup.IsStandardData.upsilon_mem_of_left`, `upsilon_mem_of_right`: bounds.
-/

open PowerSeries

noncomputable section

namespace Canon.FormalQuantumGroup

variable {k : Type*} [CommRing k] [Algebra ℚ k] {I : Type*} [Fintype I] [DecidableEq I]
  {D : CartanDatum I} {d : I → kˣ} {w : List I} (h : IsStandardData D d w) {M N : ℕ}

theorem sandwich_injective (p : Fin M) :
    ∀ i j : Fin 2, i ≠ j → (fun _ : Fin 2 ↦ p) i ≠ (fun _ : Fin 2 ↦ p) j ∨
      ![false, true] i ≠ ![false, true] j := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp_all

/-- A pair of legs acting on the leg `p` by `z ↦ u z S (v)`. -/
def sandwichLeg (p : Fin M) :
    RootPower D.a d 2 →ₐ[PowerSeries k] Module.End (PowerSeries k) (RootPower D.a d M) :=
  legAction h (sandwich_injective p)

/-- The antipode of `U_√ℏ`, as a linear map. -/
def rootAntipode : RootPower D.a d 1 →ₗ[PowerSeries k] RootPower D.a d 1 :=
  (legAction h (N := 1) (M := 1) (σ := id) (side := fun _ ↦ true)
    fun i j hij ↦ absurd (Subsingleton.elim i j) hij).toLinearMap.flip 1

omit [Fintype I] [DecidableEq I] in
/-- Placing the only leg in its place changes nothing. -/
theorem rootPlace_singleLeg_zero {a : I → I → ℤ} (x : RootPower a d 1) :
    rootPlace a d (singleLeg (0 : Fin 1)) x = x :=
  DFunLike.congr_fun (rootPower_algHom_ext (φ := rootPlace a d (singleLeg 0))
    (ψ := AlgHom.id _ _) fun i y ↦ by
      rw [rootPlace_rootLeg, AlgHom.id_apply, Subsingleton.elim (singleLeg (0 : Fin 1) i) i]) x

variable {σ : Fin N → Fin M} {side : Fin N → Bool}
  (hinj : ∀ i j, i ≠ j → σ i ≠ σ j ∨ side i ≠ side j)

/-- A placed element in a left leg multiplies from the left. -/
theorem legAction_singleLeg_left {i : Fin N} (hi : side i = false) (x : RootPower D.a d 1)
    (z : RootPower D.a d M) :
    legAction h hinj (rootPlace D.a d (singleLeg i) x) z =
      rootPlace D.a d (singleLeg (σ i)) x * z := by
  have e : (legAction h hinj).comp (rootPlace D.a d (singleLeg i)) =
      (Algebra.lmul (PowerSeries k) (RootPower D.a d M)).comp
        (rootPlace D.a d (singleLeg (σ i))) := rootPower_actionHom_ext fun j y ↦ by
    refine LinearMap.ext fun z ↦ ?_
    rw [AlgHom.comp_apply, AlgHom.comp_apply, rootPlace_rootLeg, rootPlace_rootLeg]
    exact legAction_rootLeg_left h hinj hi y z
  exact LinearMap.congr_fun (DFunLike.congr_fun e x) z

/-- A placed element in a right leg multiplies from the right with its antipode. -/
theorem legAction_singleLeg_right {i : Fin N} (hi : side i = true) (x : RootPower D.a d 1)
    (z : RootPower D.a d M) :
    legAction h hinj (rootPlace D.a d (singleLeg i) x) z =
      z * rootPlace D.a d (singleLeg (σ i)) (rootAntipode h x) := by
  refine LinearMap.congr_fun (rootPower_linearMap_ext
    (L := (((legAction h hinj).comp (rootPlace D.a d (singleLeg i))).toLinearMap).flip z)
    (L' := LinearMap.mulLeft (PowerSeries k) z ∘ₗ
      (rootPlace D.a d (singleLeg (σ i))).toLinearMap ∘ₗ rootAntipode h) fun b ↦ ?_) x
  induction b using PiTensorProduct.induction_on with
  | add x y hx hy => rw [map_add, map_add, map_add, map_add, hx, hy]
  | smul_tprod c f =>
    rw [← smul_constant, map_smul, LinearMap.map_smul_of_tower, LinearMap.map_smul_of_tower]
    congr 1
    rw [rootMk_C_tprod, List.ofFn_succ, List.ofFn_zero, List.prod_cons, List.prod_nil, mul_one]
    change legAction h hinj (rootPlace D.a d (singleLeg i)
      (rootLeg D.a d 0 (FormalQuantumGroup.mk D.a d (C (f 0))))) z =
      z * rootPlace D.a d (singleLeg (σ i))
        (legAction h _ (rootLeg D.a d (0 : Fin 1) (FormalQuantumGroup.mk D.a d (C (f 0)))) 1)
    rw [rootPlace_rootLeg, show singleLeg i (0 : Fin 1) = i from rfl,
      legAction_rootLeg_right h hinj hi,
      legAction_rootLeg_right h _ (i := (0 : Fin 1)) rfl, one_mul, rootPlace_rootLeg]
    rfl

/-- The antipode of `U_√ℏ` reverses products. -/
theorem rootAntipode_mul (x y : RootPower D.a d 1) :
    rootAntipode h (x * y) = rootAntipode h y * rootAntipode h x := by
  have key : ∀ z, (legAction h (N := 1) (M := 1) (σ := id) (side := fun _ ↦ true)
      fun i j hij ↦ absurd (Subsingleton.elim i j) hij) x z = z * rootAntipode h x := fun z ↦ by
    conv_lhs => rw [← rootPlace_singleLeg_zero x]
    rw [legAction_singleLeg_right h _ (i := (0 : Fin 1)) rfl, id, rootPlace_singleLeg_zero]
  rw [rootAntipode, LinearMap.flip_apply, AlgHom.toLinearMap_apply, map_mul, Module.End.mul_apply,
    key]
  rfl

/-- A pure pair of legs acts by `z ↦ x z S (y)`. -/
theorem sandwichLeg_pair (p : Fin M) (x y : RootPower D.a d 1) (z : RootPower D.a d M) :
    sandwichLeg h p (rootPlace D.a d (singleLeg 0) x * rootPlace D.a d (singleLeg 1) y) z =
      rootPlace D.a d (singleLeg p) x *
        (z * rootPlace D.a d (singleLeg p) (rootAntipode h y)) := by
  rw [map_mul, Module.End.mul_apply, sandwichLeg,
    legAction_singleLeg_left h (sandwich_injective p) (i := 0) rfl,
    legAction_singleLeg_right h (sandwich_injective p) (i := 1) rfl]

/-- Sandwiching commutes with multiplying by a central element. -/
theorem sandwichLeg_central_mul {c : RootPower D.a d 1} (hc : ∀ z, Commute c z)
    (W : RootPower D.a d 2) (z : RootPower D.a d 1) :
    sandwichLeg h (0 : Fin 1) W (c * z) = c * sandwichLeg h (0 : Fin 1) W z := by
  refine LinearMap.congr_fun (linearMap_ext_pair
    (F := (sandwichLeg h (0 : Fin 1)).toLinearMap.flip (c * z))
    (G := LinearMap.mulLeft (PowerSeries k) c ∘ₗ (sandwichLeg h (0 : Fin 1)).toLinearMap.flip z)
    fun x y ↦ ?_) W
  simp only [LinearMap.flip_apply, AlgHom.toLinearMap_apply, LinearMap.comp_apply,
    LinearMap.mulLeft_apply, sandwichLeg_pair, rootPlace_singleLeg_zero]
  rw [mul_assoc c, ← mul_assoc x c, ← (hc x).eq, mul_assoc]

/-- Sandwiching the first leg of a pure pair leaves the second alone. -/
theorem sandwichLeg_zero_pair (W : RootPower D.a d 2) (x y : RootPower D.a d 1) :
    sandwichLeg h 0 W (rootPlace D.a d (singleLeg (0 : Fin 2)) x *
        rootPlace D.a d (singleLeg 1) y) =
      rootPlace D.a d (singleLeg (0 : Fin 2)) (sandwichLeg h (0 : Fin 1) W x) *
        rootPlace D.a d (singleLeg 1) y := by
  refine LinearMap.congr_fun (linearMap_ext_pair
    (F := (sandwichLeg h (0 : Fin 2)).toLinearMap.flip _)
    (G := LinearMap.mulRight (PowerSeries k) (rootPlace D.a d (singleLeg (1 : Fin 2)) y) ∘ₗ
      (rootPlace D.a d (singleLeg (0 : Fin 2))).toLinearMap ∘ₗ
        (sandwichLeg h (0 : Fin 1)).toLinearMap.flip x) fun p q ↦ ?_) W
  simp only [LinearMap.flip_apply, AlgHom.toLinearMap_apply, LinearMap.comp_apply,
    LinearMap.mulRight_apply]
  rw [sandwichLeg_pair, sandwichLeg_pair]
  simp only [rootPlace_singleLeg_zero, map_mul, mul_assoc]
  rw [(commute_rootPlace (show singleLeg (1 : Fin 2) 0 ≠ singleLeg 0 0 by decide) _ _).eq]

/-- The map `Υ (u, c) = ∑ u' c' S (u'') S (c'')` of two elements of `U_√ℏ`. -/
def upsilon :
    RootPower D.a d 1 →ₗ[PowerSeries k] RootPower D.a d 1 →ₗ[PowerSeries k] RootPower D.a d 1 :=
  LinearMap.mk₂ (PowerSeries k)
    (fun u c ↦ sandwichLeg h (0 : Fin 1)
      (sandwichLeg h (0 : Fin 2) (h.rootComul u) (h.rootComul c)) 1)
    (fun u u' c ↦ by simp [map_add, LinearMap.add_apply])
    (fun r u c ↦ by simp [map_smul])
    (fun u c c' ↦ by simp [map_add, LinearMap.add_apply])
    (fun r u c ↦ by simp [map_smul])

/-- Sandwiching a pure pair and multiplying out gives `(u ▷ x) S (y)`. -/
theorem sandwichLeg_sandwichLeg_pair (W : RootPower D.a d 2) (x y : RootPower D.a d 1) :
    sandwichLeg h (0 : Fin 1) (sandwichLeg h (0 : Fin 2) W
        (rootPlace D.a d (singleLeg 0) x * rootPlace D.a d (singleLeg 1) y)) 1 =
      sandwichLeg h (0 : Fin 1) W x * rootAntipode h y := by
  rw [sandwichLeg_zero_pair, sandwichLeg_pair, rootPlace_singleLeg_zero, rootPlace_singleLeg_zero,
    one_mul]

/-- Sandwiching by a pure pair and multiplying out gives `x (Z ▷ S (y))`. -/
theorem sandwichLeg_pair_sandwichLeg (x y : RootPower D.a d 1) (Z : RootPower D.a d 2) :
    sandwichLeg h (0 : Fin 1) (sandwichLeg h (0 : Fin 2)
        (rootPlace D.a d (singleLeg 0) x * rootPlace D.a d (singleLeg 1) y) Z) 1 =
      x * sandwichLeg h (0 : Fin 1) Z (rootAntipode h y) := by
  refine LinearMap.congr_fun (linearMap_ext_pair
    (F := (sandwichLeg h (0 : Fin 1)).toLinearMap.flip 1 ∘ₗ sandwichLeg h (0 : Fin 2)
      (rootPlace D.a d (singleLeg 0) x * rootPlace D.a d (singleLeg 1) y))
    (G := LinearMap.mulLeft (PowerSeries k) x ∘ₗ
      (sandwichLeg h (0 : Fin 1)).toLinearMap.flip (rootAntipode h y)) fun p q ↦ ?_) Z
  simp only [LinearMap.flip_apply, AlgHom.toLinearMap_apply, LinearMap.comp_apply,
    LinearMap.mulLeft_apply]
  rw [sandwichLeg_pair h (0 : Fin 2), show rootPlace D.a d (singleLeg (0 : Fin 2)) x *
      (rootPlace D.a d (singleLeg 0) p * rootPlace D.a d (singleLeg 1) q *
        rootPlace D.a d (singleLeg 0) (rootAntipode h y)) =
      rootPlace D.a d (singleLeg (0 : Fin 2)) (x * (p * rootAntipode h y)) *
        rootPlace D.a d (singleLeg 1) q by
    simp only [map_mul, mul_assoc]
    rw [(commute_rootPlace (show singleLeg (1 : Fin 2) 0 ≠ singleLeg 0 0 by decide) _ _).eq],
    sandwichLeg_pair, sandwichLeg_pair]
  simp only [rootPlace_singleLeg_zero, one_mul, mul_assoc]

namespace IsStandardData

variable (hmul : ∀ x ∈ coreTensorPower D d w h 1, ∀ y ∈ coreTensorPower D d w h 1,
    x * y ∈ coreTensorPower D d w h 1)
  (hS : ∀ x ∈ coreTensorPower D d w h 1, rootAntipode h x ∈ coreTensorPower D d w h 1)
  (hΔ : ∀ x ∈ coreTensorPower D d w h 1, h.rootComul x ∈ coreTensorPower D d w h 2)
  (had : ∀ u, ∀ x ∈ coreTensorPower D d w h 1,
    sandwichLeg h (0 : Fin 1) (h.rootComul u) x ∈ coreTensorPower D d w h 1)

/-- A rescaled monomial of the square is a pure pair. -/
theorem coreTensorBasis_two (J : Fin 2 → PBWIndex w) :
    coreTensorBasis D d w h J =
      rootPlace D.a d (singleLeg 0) (coreTensorBasis D d w h fun _ : Fin 1 ↦ J 0) *
        rootPlace D.a d (singleLeg 1) (coreTensorBasis D d w h fun _ : Fin 1 ↦ J 1) := by
  rw [h.coreTensorBasis_eq_prod]
  simp [List.ofFn_succ]

include hmul hS hΔ had in
/-- `Υ` takes anything and the core into the core. -/
theorem upsilon_mem_of_right (u : RootPower D.a d 1) {c : RootPower D.a d 1}
    (hc : c ∈ coreTensorPower D d w h 1) : upsilon h u c ∈ coreTensorPower D d w h 1 := by
  refine h.map_mem_coreTensorPower
    ((sandwichLeg h (0 : Fin 1)).toLinearMap.flip 1 ∘ₗ sandwichLeg h (0 : Fin 2) (h.rootComul u))
    (fun J ↦ ?_) (hΔ c hc)
  rw [h.coreTensorBasis_two, LinearMap.comp_apply, LinearMap.flip_apply, AlgHom.toLinearMap_apply,
    sandwichLeg_sandwichLeg_pair]
  exact hmul _ (had u _ (h.coreTensorBasis_mem_coreTensorPower _)) _
    (hS _ (h.coreTensorBasis_mem_coreTensorPower _))

include hmul hS hΔ had in
/-- `Υ` takes the core and anything into the core. -/
theorem upsilon_mem_of_left {u : RootPower D.a d 1} (c : RootPower D.a d 1)
    (hu : u ∈ coreTensorPower D d w h 1) : upsilon h u c ∈ coreTensorPower D d w h 1 := by
  refine h.map_mem_coreTensorPower
    (((sandwichLeg h (0 : Fin 1)).toLinearMap.flip 1) ∘ₗ
      (sandwichLeg h (0 : Fin 2)).toLinearMap.flip (h.rootComul c))
    (fun J ↦ ?_) (hΔ u hu)
  rw [h.coreTensorBasis_two, LinearMap.comp_apply, LinearMap.flip_apply, LinearMap.flip_apply,
    AlgHom.toLinearMap_apply, AlgHom.toLinearMap_apply, sandwichLeg_pair_sandwichLeg]
  exact hmul _ (h.coreTensorBasis_mem_coreTensorPower _) _
    (had c _ (hS _ (h.coreTensorBasis_mem_coreTensorPower _)))

end IsStandardData

end Canon.FormalQuantumGroup

end
