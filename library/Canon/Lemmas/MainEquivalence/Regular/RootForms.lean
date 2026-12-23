import Canon.Lemmas.ClassicalLanglands.ReductiveGroup.SplitStructure.Relation
import Canon.Lemmas.ClassicalLanglands.Schubert.SplitLoop.RootMoves
import Canon.Lemmas.MainEquivalence.Nilpotency.Residue
import Canon.Lemmas.MainEquivalence.Nilpotency.TangentSpan
import Canon.Lemmas.MainEquivalence.Regular.BorelTangent

/-!
# Linear forms on the root coordinates and their contraction

Let `A` be an algebra over the ground field and `ℓ i` a linear form on `A` for each positive root.
Over a ring of constants `R` with an element `r` the linear form `∑ r ^ (2 ht i - 2) ℓ i (x i)` of
the root coordinates `x i` of tangent vectors is, for a unit `r`, the one for `1` after the adjoint
action of the torus, up to the factor `r ^ 2`. For `r = 0` only the simple roots are left.

## Main definitions

* `HopfAlgebra.CellDatum.rootForm`: additive functions of the root coordinates.
* `HopfAlgebra.CellDatum.contractedForm`: the linear form for `r`.
* `HopfAlgebra.CellDatum.levelPoint`: the point of the torus.

## Main results

* `HopfAlgebra.CellDatum.contractedForm_levelPoint`
* `HopfAlgebra.CellDatum.exists_polynomial_eq_conj`: this torus contracts negative unipotent points.
-/

noncomputable section

open TensorProduct
open Multiplicative (ofAdd)

universe u

namespace HopfAlgebra

section

variable {k H A A' : Type*} [CommRing k] [CommRing H] [HopfAlgebra k H] [CommRing A] [Algebra k A]
  [CommRing A'] [Algebra k A'] (φ : A →ₐ[k] A')

/-- The map of tangent vectors along a map of algebras. -/
def tangentHom : tangentSpace k H A →+ tangentSpace k H A' :=
  .mk' (tangentBaseChange φ) fun v w ↦ Subtype.ext (LinearMap.ext fun f ↦ by
    simp [tangentBaseChange])

@[simp]
theorem tangentHom_apply (v : tangentSpace k H A) : tangentHom φ v = tangentBaseChange φ v :=
  rfl

end

namespace CellDatum

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H] {ι X Y : Type*}
  [AddCommGroup X] [AddCommGroup Y] (D : CellDatum k H ι X Y)

section Torus

variable (b : D.P.Base) {R : Type*} (A : Type*) {A' : Type*} [CommRing R] [Algebra k R] [CommRing A]
  [Algebra k A] [CommRing A'] [Algebra k A']

/-- The point of the torus at the sum of the positive coroots. -/
def levelPoint (u : Rˣ) : Points k H (R ⊗[k] A) :=
  D.tor (cocharacterPoint (D.level b).toIntLinearMap
    (Units.map (algebraMap R (R ⊗[k] A) : R →* R ⊗[k] A) u))

variable {A}

/-- This point is natural. -/
theorem pointsMap_levelPoint (i : A →ₐ[k] A') (u : Rˣ) :
    pointsMap k H ((Algebra.TensorProduct.map (AlgHom.id R R) i).restrictScalars k)
      (D.levelPoint b A u) = D.levelPoint b A' u := by
  rw [levelPoint, D.map_tor, comp_cocharacterPoint]
  congr 2
  ext
  simp

end Torus

variable [Fintype ι]

section

variable {R S M M' : Type*} [CommRing R] [Algebra k R] [CommRing S] [Algebra k S] [AddCommGroup M]
  [AddCommGroup M']

/-- The sum of additive functions of the coordinates at the roots. -/
def rootForm (ℓ : ι → R →+ M) : tangentSpace k H R →+ M :=
  (∑ i, (ℓ i).comp ((Pi.evalAddMonoidHom _ i).comp (AddMonoidHom.snd _ _))).comp
    (LinearEquiv.ofBijective _ (bigCellTangent_bijective D.isRootHom D.lneg_nodup D.lpos_nodup
      D.mem_lneg_iff D.cell)).symm.toAddEquiv.toAddMonoidHom

/-- Its values. -/
@[simp]
theorem rootForm_bigCellTangent (ℓ : ι → R →+ M) (c : X →+ R) (a : ι → R) :
    D.rootForm ℓ (bigCellTangent D.isRootHom (c, a)) = ∑ i, ℓ i (a i) := by
  have h : (LinearEquiv.ofBijective _ (bigCellTangent_bijective D.isRootHom D.lneg_nodup
      D.lpos_nodup D.mem_lneg_iff D.cell)).symm (bigCellTangent D.isRootHom (c, a)) = (c, a) :=
    LinearEquiv.ofBijective_symm_apply_apply _ _
  simp [rootForm, h]

/-- These functions are natural. -/
theorem rootForm_tangentBaseChange (φ : R →ₐ[k] S) {ℓ : ι → R →+ M} {ℓ' : ι → S →+ M'} {f : M →+ M'}
    (h : ∀ i a, ℓ' i (φ a) = f (ℓ i a)) (v : tangentSpace k H R) :
    D.rootForm ℓ' (tangentBaseChange φ v) = f (D.rootForm ℓ v) := by
  obtain ⟨c, a, rfl⟩ := D.exists_bigCellTangent_eq v
  simp [tangentMap_bigCellTangent, h]

/-- Their values on multiples of tangent vectors. -/
theorem rootForm_smul {r : R} {ℓ : ι → R →+ M} {f : M →+ M} (h : ∀ i a, ℓ i (r * a) = f (ℓ i a))
    (v : tangentSpace k H R) : D.rootForm ℓ (r • v) = f (D.rootForm ℓ v) := by
  obtain ⟨c, a, rfl⟩ := D.exists_bigCellTangent_eq v
  rw [← map_smul, Prod.smul_mk]
  simp [h]

/-- The torus multiplies the coordinates by the roots. -/
theorem rootForm_tangentAdjoint_tor (ℓ : ι → R →+ M) (t : Multiplicative X →* R)
    (v : tangentSpace k H R) : D.rootForm ℓ (tangentAdjoint (D.tor t) v) =
      D.rootForm (fun i ↦ (ℓ i).comp (.mulLeft (t (ofAdd (D.P.root i))))) v := by
  obtain ⟨c, a, rfl⟩ := D.exists_bigCellTangent_eq v
  rw [tor, tangentAdjoint_torusPoint_bigCellTangent]
  simp

end

variable (b : D.P.Base) {R R' A : Type u} [CommRing R] [Algebra k R] [CommRing R'] [Algebra k R']
  [CommRing A] [Algebra k A] (ℓ : ι → Module.Dual k A)

/-- The sum of linear forms on the coordinates at the roots, each with a power of `r`. -/
def contractedForm (r : R) : tangentSpace k H (R ⊗[k] A) →+ R :=
  D.rootForm fun i ↦
    (r ^ (2 * (b.height i - 1)).toNat • (ℓ i).baseChange R : R ⊗[k] A →ₗ[R] R).toAddMonoidHom

/-- These forms are natural. -/
theorem contractedForm_tangentBaseChange (f : R →ₐ[k] R') (r : R)
    (v : tangentSpace k H (R ⊗[k] A)) : D.contractedForm b ℓ (f r)
      (tangentBaseChange (Algebra.TensorProduct.map f (AlgHom.id k A)) v) =
        f (D.contractedForm b ℓ r v) := by
  refine D.rootForm_tangentBaseChange _ (f := (f : R →+ R')) (fun i a ↦ ?_) v
  induction a with
  | zero => simp
  | add a a' ha ha' => simp only [map_add, ha, ha']
  | tmul c a => simp [Module.Dual.baseChange_apply_tmul]

/-- These forms are linear over the constants. -/
theorem contractedForm_smul (r c : R) (v : tangentSpace k H (R ⊗[k] A)) :
    D.contractedForm b ℓ r ((c ⊗ₜ[k] (1 : A)) • v) = c * D.contractedForm b ℓ r v := by
  refine D.rootForm_smul (f := .mulLeft c) (fun i a ↦ ?_) v
  have h : (c ⊗ₜ[k] (1 : A)) * a = c • a := by
    rw [Algebra.smul_def]
    rfl
  rw [h]
  exact map_smul (r ^ _ • (ℓ i).baseChange R : R ⊗[k] A →ₗ[R] R) c a

variable {ℓ}

/-- **The form for a unit** is the one for `1` after the action of the torus, up to a factor. -/
theorem contractedForm_levelPoint (hℓ : ∀ i, ¬ b.IsPos i → ℓ i = 0) (u : Rˣ)
    (v : tangentSpace k H (R ⊗[k] A)) :
    D.contractedForm b ℓ (1 : R) (tangentAdjoint (D.levelPoint b A u) v) =
      u ^ 2 * D.contractedForm b ℓ (u : R) v := by
  rw [contractedForm, levelPoint, D.rootForm_tangentAdjoint_tor]
  refine D.rootForm_tangentBaseChange (AlgHom.id k _) (f := .mulLeft ((u : R) ^ 2)) (fun i a ↦ ?_) v
  by_cases hi : b.IsPos i
  · have hi' : 0 < b.height i := hi
    obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (a := b.height i - 1) (by omega)
    have hu : cocharacterPoint (D.level b).toIntLinearMap
        (Units.map (algebraMap R (R ⊗[k] A) : R →* R ⊗[k] A) u) (ofAdd (D.P.root i)) =
          algebraMap R (R ⊗[k] A) (u ^ (2 * n + 2)) := by
      rw [cocharacterPoint_apply, AddMonoidHom.coe_toIntLinearMap, D.level_root,
        show 2 * b.height i = ((2 * n + 2 : ℕ) : ℤ) by push_cast; omega, zpow_natCast]
      simp
    have h2 : (2 * (b.height i - 1)).toNat = 2 * n := by omega
    refine (congrArg (fun z ↦ ((1 : R) ^ _ • (ℓ i).baseChange R : R ⊗[k] A →ₗ[R] R) (z * a))
      hu).trans ?_
    change _ = (u : R) ^ 2 * ((u : R) ^ _ • (ℓ i).baseChange R : R ⊗[k] A →ₗ[R] R) a
    rw [h2, one_pow, one_smul, ← Algebra.smul_def, map_smul, LinearMap.smul_apply, smul_eq_mul,
      smul_eq_mul]
    ring
  · simp [hℓ i hi]

/-- **The torus contracts negative unipotent points.** -/
theorem exists_polynomial_eq_conj {m : Points k H (k ⊗[k] A)}
    (hm : m ∈ D.rootSubgroup {i | ¬ b.IsPos i}) : ∃ z : Points k H (Polynomial k ⊗[k] A),
      pointsMap k H (Algebra.TensorProduct.map (Polynomial.aeval (0 : k)) (AlgHom.id k A)) z = 1 ∧
      ∀ (R : Type u) [CommRing R] [Algebra k R] (f : Polynomial k →ₐ[k] R) (u : Rˣ), f .X = u →
        pointsMap k H (Algebra.TensorProduct.map f (AlgHom.id k A)) z = (D.levelPoint b A u)⁻¹ *
          pointsMap k H (Algebra.TensorProduct.map (Algebra.ofId k R) (AlgHom.id k A)) m *
            D.levelPoint b A u := by
  induction hm using Subgroup.closure_induction with
  | mem m hm =>
    obtain ⟨i, hi, a, rfl⟩ := hm
    have hi' : ¬ 0 < b.height i := hi
    have hi'' := b.height_ne_zero i
    obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (a := -(2 * b.height i)) (by omega)
    refine ⟨D.x i ((.X ^ n : Polynomial k) ⊗ₜ 1 * Algebra.TensorProduct.map
      (Algebra.ofId k (Polynomial k)) (AlgHom.id k A) a), ?_, fun R _ _ f u hu ↦ ?_⟩
    · rw [D.map_x, ← D.x_zero i]
      congr 1
      simp [show n ≠ 0 by omega]
    · rw [D.map_x, D.map_x]
      have h1 : Algebra.TensorProduct.map f (AlgHom.id k A) ((.X ^ n : Polynomial k) ⊗ₜ 1 *
          Algebra.TensorProduct.map (Algebra.ofId k (Polynomial k)) (AlgHom.id k A) a) =
            algebraMap R (R ⊗[k] A) (u ^ n) *
              Algebra.TensorProduct.map (Algebra.ofId k R) (AlgHom.id k A) a := by
        rw [map_mul, Algebra.TensorProduct.map_tmul, map_pow, hu, map_one]
        refine congrArg (_ * ·)
          ((DFunLike.congr_fun (Algebra.TensorProduct.map_comp ..) a).symm.trans ?_)
        rw [AlgHom.comp_id]
        congr 2
        exact AlgHom.ext f.commutes
      have h2 := D.tor_x (cocharacterPoint (D.level b).toIntLinearMap
        (Units.map (algebraMap R (R ⊗[k] A) : R →* R ⊗[k] A) u)) i
          (algebraMap R (R ⊗[k] A) (u ^ n) *
            Algebra.TensorProduct.map (Algebra.ofId k R) (AlgHom.id k A) a)
      have h3 : cocharacterPoint (D.level b).toIntLinearMap
          (Units.map (algebraMap R (R ⊗[k] A) : R →* R ⊗[k] A) u) (ofAdd (D.P.root i)) *
            algebraMap R (R ⊗[k] A) (u ^ n) = 1 := by
        rw [cocharacterPoint_apply, AddMonoidHom.coe_toIntLinearMap, D.level_root,
          show 2 * b.height i = -(n : ℤ) by omega, zpow_neg, zpow_natCast, ← map_pow]
        exact Units.inv_mul (Units.map (algebraMap R (R ⊗[k] A) : R →* R ⊗[k] A) (u ^ n))
      rw [← mul_assoc, h3, one_mul] at h2
      rw [h1, levelPoint, ← h2]
      group
  | one => exact ⟨1, map_one _, fun R _ _ f u _ ↦ by simp⟩
  | mul m m' _ _ h h' =>
    obtain ⟨z, hz, hz'⟩ := h
    obtain ⟨w, hw, hw'⟩ := h'
    exact ⟨z * w, by rw [map_mul, hz, hw, one_mul], fun R _ _ f u hu ↦ by
      rw [map_mul, hz' R f u hu, hw' R f u hu, map_mul]; group⟩
  | inv m _ h =>
    obtain ⟨z, hz, hz'⟩ := h
    exact ⟨z⁻¹, by rw [map_inv, hz, inv_one], fun R _ _ f u hu ↦ by
      rw [map_inv, hz' R f u hu, map_inv]; group⟩

end CellDatum

end HopfAlgebra
