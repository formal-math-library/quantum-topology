/-
The groups of torus semi-bundles of Sol type.
-/
import Canon.Lemmas.LowDimensionalTopology.Fibred.Sol.Bundle
import Canon.Lemmas.LowDimensionalTopology.Fibred.Vertical.Basic

/-!
# Semi-bundle groups of Sol type

Two twisted interval bundles over the Klein bottle glued by a matrix `φ` without zero entries
have a Sol extension of the infinite dihedral group as fundamental group.  Two such groups are
isomorphic exactly when the matrices, or one and the inverse of the other, differ by signs of
rows and columns, and no such group is that of a torus bundle of Sol type.

## Main results

* `LowDimensionalTopology.Sol.exists_semiExtension`: the extension.
* `LowDimensionalTopology.Sol.nonempty_semi_iso_iff`: the classification, decided by `semiTest`.
* `LowDimensionalTopology.Sol.isEmpty_bundle_semi_iso`: bundles and semi-bundles differ.
-/

open Matrix Multiplicative NormalSurfaces.Conjugacy DihedralGroup
open FreeGroup (mk invRev)

namespace LowDimensionalTopology.Sol

/-- The gluing is invertible and has no zero entry, so that no fibre is carried to a fibre. -/
def IsSemiData (a : Quad) : Prop :=
  ((matrixOf a).det = 1 ∨ (matrixOf a).det = -1) ∧
    (a.1 ≠ 0 ∧ a.2.1 ≠ 0 ∧ a.2.2.1 ≠ 0 ∧ a.2.2.2 ≠ 0)

/-- The relations of the group of a semi-bundle: two Klein bottle groups and the gluing. -/
structure SemiRelations {H : Type*} [Group H] (φ : Matrix (Fin 2) (Fin 2) ℤ) (a b c d : H) :
    Prop where
  /-- The first Klein bottle. -/
  left : a * b * a⁻¹ = b⁻¹
  /-- The second Klein bottle. -/
  right : c * d * c⁻¹ = d⁻¹
  /-- The square of the second one-sided curve. -/
  square : c * c = (a * a) ^ φ 0 0 * b ^ φ 1 0
  /-- The second two-sided curve. -/
  side : d = (a * a) ^ φ 0 1 * b ^ φ 1 1

/-- The presentation of the group of a semi-bundle. -/
def semiPresentation (a : Quad) : Presentation :=
  (4, [[(0, true), (1, true), (0, false), (1, true)],
    [(2, true), (3, true), (2, false), (3, true)],
    [(2, true), (2, true)] ++
      invRev (powWord [(0, true), (0, true)] a.1 ++ powWord [(1, true)] a.2.2.1),
    [(3, true)] ++
      invRev (powWord [(0, true), (0, true)] a.2.1 ++ powWord [(1, true)] a.2.2.2)])

variable {a b : Quad}

/-- The relators of the presentation mean the relations. -/
theorem semi_relators_iff {H : Type*} [Group H] (f : ℕ → H) :
    (∀ r ∈ (semiPresentation a).2, eval f r = 1) ↔
      SemiRelations (matrixOf a) (f 0) (f 1) (f 2) (f 3) := by
  simp only [semiPresentation, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff,
    implies_true, and_true, eval_cons, eval_append, eval_invRev, eval_powWord, eval_nil, mul_one,
    cond_true, cond_false, mul_inv_eq_one]
  simp only [← mul_assoc, mul_eq_one_iff_eq_inv]
  exact ⟨fun ⟨h1, h2, h3, h4⟩ =>
      ⟨h1, h2, by simpa [matrixOf] using h3, by simpa [matrixOf] using h4⟩,
    fun ⟨h1, h2, h3, h4⟩ =>
      ⟨h1, h2, by simpa [matrixOf] using h3, by simpa [matrixOf] using h4⟩⟩

/-- The generators satisfy the relations. -/
theorem semiRelations_gen :
    SemiRelations (matrixOf a) (gen (semiPresentation a) 0) (gen (semiPresentation a) 1)
      (gen (semiPresentation a) 2) (gen (semiPresentation a) 3) :=
  (semi_relators_iff _).1 fun _ => eval_gen_relator

/-- Elements with the relations give a homomorphism. -/
theorem exists_semiHom {H : Type*} [Group H] {x y u w : H}
    (h : SemiRelations (matrixOf a) x y u w) :
    ∃ φ : listedGroup (semiPresentation a) →* H, φ (gen (semiPresentation a) 0) = x ∧
      φ (gen (semiPresentation a) 1) = y ∧ φ (gen (semiPresentation a) 2) = u ∧
      φ (gen (semiPresentation a) 3) = w := by
  obtain ⟨φ, hφ⟩ := exists_hom_of_eval (P := semiPresentation a)
    (fun k => if k = 0 then x else if k = 1 then y else if k = 2 then u else
      if k = 3 then w else 1)
    (fun k hk => by
      have hk4 : 4 ≤ k := hk
      simp [show k ≠ 0 by omega, show k ≠ 1 by omega, show k ≠ 2 by omega, show k ≠ 3 by omega])
    ((semi_relators_iff _).2 (by simpa using h))
  exact ⟨φ, by simpa using hφ 0, by simpa using hφ 1, by simpa using hφ 2, by simpa using hφ 3⟩

/-- The linear part of the deck map of a Klein bottle. -/
def reflMat : Matrix (Fin 2) (Fin 2) ℤ := !![1, 0; 0, -1]

/-- It is an involution. -/
theorem reflMat_sq : reflMat * reflMat = 1 := by decide

/-- Its determinant is `-1`. -/
theorem det_reflMat : reflMat.det = -1 := by simp [reflMat, det_fin_two]

/-- The inverse of a matrix of determinant `±1`. -/
def signedInverse (φ : Matrix (Fin 2) (Fin 2) ℤ) : Matrix (Fin 2) (Fin 2) ℤ :=
  φ.det • φ.adjugate

/-- It is an inverse. -/
theorem signedInverse_spec {φ : Matrix (Fin 2) (Fin 2) ℤ} (h : φ.det = 1 ∨ φ.det = -1) :
    signedInverse φ * φ = 1 ∧ φ * signedInverse φ = 1 := by
  rcases h with h | h <;>
    simp [signedInverse, h, adjugate_mul, mul_adjugate]

/-- The linear part of the deck map of the second Klein bottle, in the first basis. -/
def secondRefl (φ : Matrix (Fin 2) (Fin 2) ℤ) : Matrix (Fin 2) (Fin 2) ℤ :=
  φ * reflMat * signedInverse φ

/-- It is an involution. -/
theorem secondRefl_sq {φ : Matrix (Fin 2) (Fin 2) ℤ} (h : φ.det = 1 ∨ φ.det = -1) :
    secondRefl φ * secondRefl φ = 1 := by
  calc secondRefl φ * secondRefl φ
      = φ * (reflMat * (signedInverse φ * φ) * reflMat) * signedInverse φ := by
        simp only [secondRefl, mul_assoc]
    _ = 1 := by
      rw [(signedInverse_spec h).1, mul_one, reflMat_sq, mul_one, (signedInverse_spec h).2]

/-- The product of the two reflections is hyperbolic. -/
theorem isHyperbolic_product (ha : IsSemiData a) :
    (reflMat * secondRefl (matrixOf a)).det = 1 ∧
      2 < |(reflMat * secondRefl (matrixOf a)).trace| := by
  obtain ⟨hd, hx, hy, hz, hw⟩ := ha
  obtain ⟨x, y, z, w⟩ := a
  have hinv := congrArg det (signedInverse_spec hd).1
  rw [det_mul, det_one] at hinv
  refine ⟨?_, ?_⟩
  · rw [secondRefl, det_mul, det_mul, det_mul, det_reflMat]
    linear_combination hinv
  · have htr : (reflMat * secondRefl (matrixOf (x, y, z, w))).trace =
        2 * (x * w - y * z) * (x * w + y * z) := by
      simp [secondRefl, signedInverse, reflMat, matrixOf, trace_fin_two, det_fin_two,
        adjugate_fin_two]
      ring
    simp only [matrixOf, det_fin_two] at hd
    simp at hd
    have h1 : x * w ≠ 0 := mul_ne_zero hx hw
    have h2 : y * z ≠ 0 := mul_ne_zero hy hz
    rw [htr]
    rcases hd with hd | hd <;> rw [hd, lt_abs] <;> omega

/-- **The group of a semi-bundle of Sol type is a Sol extension of the infinite dihedral
group.** -/
theorem exists_semiExtension (ha : IsSemiData a) :
    ∃ (ι : Multiplicative Vec →* listedGroup (semiPresentation a))
      (π : listedGroup (semiPresentation a) →* DihedralGroup 0)
      (act : DihedralGroup 0 →* Matrix (Fin 2) (Fin 2) ℤ),
      IsSolExtension ι π act ∧ act (sr 0) = reflMat ∧
        act (sr 1) = secondRefl (matrixOf a) ∧
        ι (ofAdd ![1, 0]) = gen (semiPresentation a) 0 * gen (semiPresentation a) 0 ∧
        ι (ofAdd ![0, 1]) = gen (semiPresentation a) 1 ∧
        π (gen (semiPresentation a) 0) = sr 0 ∧ π (gen (semiPresentation a) 2) = sr 1 := by
  set φ := matrixOf a with hφdef
  set P := semiPresentation a
  have hd := ha.1
  obtain ⟨hab, hcd, hcc, hside⟩ := semiRelations_gen (a := a)
  have hxy : Commute (gen P 0 * gen P 0) (gen P 1) := by
    have h2 : gen P 0 * gen P 0 * gen P 1 * (gen P 0 * gen P 0)⁻¹ = gen P 1 := by
      rw [show gen P 0 * gen P 0 * gen P 1 * (gen P 0 * gen P 0)⁻¹ =
        gen P 0 * (gen P 0 * gen P 1 * (gen P 0)⁻¹) * (gen P 0)⁻¹ by group, hab, ← conj_inv, hab,
        inv_inv]
    exact mul_inv_eq_iff_eq_mul.1 h2
  let ι := latticeHom (gen P 0 * gen P 0) (gen P 1) hxy
  have hι0 : ι (ofAdd ![1, 0]) = gen P 0 * gen P 0 := by simp [ι, latticeHom]
  have hι1 : ι (ofAdd ![0, 1]) = gen P 1 := by simp [ι, latticeHom]
  obtain ⟨hc0, hc1⟩ := mulVec_basis φ
  have hιc : ι (ofAdd (φ *ᵥ ![1, 0])) = gen P 2 * gen P 2 := by
    rw [hc0, hcc]; simp [ι, latticeHom, φ]; rfl
  have hιd : ι (ofAdd (φ *ᵥ ![0, 1])) = gen P 3 := by
    rw [hc1, hside]; simp [ι, latticeHom, φ]; rfl
  let Us : (Matrix (Fin 2) (Fin 2) ℤ)ˣ := ⟨reflMat, reflMat, reflMat_sq, reflMat_sq⟩
  let Ut : (Matrix (Fin 2) (Fin 2) ℤ)ˣ :=
    ⟨secondRefl φ, secondRefl φ, secondRefl_sq hd, secondRefl_sq hd⟩
  have hUs : Us * Us = 1 := Units.ext reflMat_sq
  have hUt : Ut * Ut = 1 := Units.ext (secondRefl_sq hd)
  obtain ⟨ρ₀, hρ0, hρ1, hρ2, hρ3⟩ := exists_semiHom (a := a)
    (x := Us) (y := 1) (u := Ut) (w := 1) ⟨by simp, by simp, by simp [hUs, hUt], by simp [hUs]⟩
  let ρ := (Units.coeHom (Matrix (Fin 2) (Fin 2) ℤ)).comp ρ₀
  obtain ⟨π, hπ0, hπ1, hπ2, hπ3⟩ := exists_semiHom (a := a)
    (x := (sr 0 : DihedralGroup 0)) (y := 1) (u := sr 1) (w := 1)
    ⟨by simp, by simp, by simp, by simp⟩
  let α : Equiv.Perm Vec := affinePerm reflMat reflMat reflMat_sq reflMat_sq ![1, 0]
  let γ : Equiv.Perm Vec := affinePerm (secondRefl φ) (secondRefl φ) (secondRefl_sq hd)
    (secondRefl_sq hd) (φ *ᵥ ![1, 0])
  have hs0 : reflMat *ᵥ ![1, 0] = ![1, 0] := by decide
  have hs1 : reflMat *ᵥ ![0, 1] = -![0, 1] := by decide
  have ht0 : ∀ v : Vec, secondRefl φ *ᵥ (φ *ᵥ v) = φ *ᵥ (reflMat *ᵥ v) := fun v => by
    rw [mulVec_mulVec, mulVec_mulVec, secondRefl, mul_assoc, (signedInverse_spec hd).1, mul_one]
  have hαα : α * α = translation ((2 : ℤ) • ![1, 0]) := Equiv.ext fun v => by
    simp only [Equiv.Perm.mul_apply, α, affinePerm_apply, translation_apply, mulVec_add,
      mulVec_mulVec, reflMat_sq, one_mulVec, hs0]
    module
  have hγγ : γ * γ = translation ((2 : ℤ) • φ *ᵥ ![1, 0]) := Equiv.ext fun v => by
    show secondRefl φ *ᵥ (secondRefl φ *ᵥ v + φ *ᵥ ![1, 0]) + φ *ᵥ ![1, 0] =
      v + (2 : ℤ) • φ *ᵥ ![1, 0]
    rw [mulVec_add, ht0, hs0, mulVec_mulVec, secondRefl_sq hd, one_mulVec]
    module
  obtain ⟨σ, hσ0, hσ1, -, -⟩ := exists_semiHom (a := a) (x := α)
    (y := translation ((2 : ℤ) • ![0, 1])) (u := γ)
    (w := translation ((2 : ℤ) • φ *ᵥ ![0, 1])) <| by
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [mul_inv_eq_iff_eq_mul, ← _root_.zpow_neg_one, translation_zpow]
        ext1 v
        simp only [Equiv.Perm.mul_apply, α, affinePerm_apply, translation_apply, mulVec_add,
          mulVec_smul, hs1]
        module
      · rw [mul_inv_eq_iff_eq_mul, ← _root_.zpow_neg_one, translation_zpow]
        ext1 v
        simp only [Equiv.Perm.mul_apply, γ, affinePerm_apply, translation_apply, mulVec_add,
          mulVec_smul, ht0, hs1, mulVec_neg]
        module
      all_goals
        first
        | rw [hγγ, hαα, hc0]
        | rw [hαα, hc1]
        rw [translation_zpow, translation_zpow, translation_mul]
        congr 1
        ext i
        fin_cases i <;> simp [φ] <;> ring
  have hρι : ∀ v : Vec, ρ (ι (ofAdd v)) = 1 := fun v => by
    simp [ρ, ι, latticeHom, hρ0, hρ1, hUs, P]
  have hπι : ∀ v : Vec, π (ι (ofAdd v)) = 1 := fun v => by
    simp [ι, latticeHom, hπ0, hπ1, P]
  have hσι : ∀ v : Vec, σ (ι (ofAdd v)) 0 = (2 : ℤ) • v := fun v => by
    simp only [ι, latticeHom, MonoidHom.mk'_apply, toAdd_ofAdd, map_mul, map_zpow, P, hσ0, hσ1,
      hαα, translation_zpow, translation_mul, translation_apply, zero_add]
    ext i
    fin_cases i <;> simp [mul_comm]
  have hfac : ρ₀ = (Fibred.dihedralLift Us Ut hUs hUt).comp π := hom_ext_gen fun k hk => by
    have hk4 : k < 4 := hk
    interval_cases k <;>
      simp [hρ0, hρ1, hρ2, hρ3, hπ0, hπ1, hπ2, hπ3, Fibred.dihedralLift_sr_zero,
        Fibred.dihedralLift_sr_one]
  have hsurj : Function.Surjective π := by
    rw [← MonoidHom.range_eq_top, eq_top_iff]
    rintro (i | i) -
    all_goals
      have h01 : (r 1 : DihedralGroup 0) ∈ π.range :=
        ⟨gen P 0 * gen P 2, by rw [map_mul, hπ0, hπ2, sr_mul_sr]; simp⟩
      have hi : (r i : DihedralGroup 0) ∈ π.range := by
        have := Subgroup.zpow_mem _ h01 (show ℤ from i)
        rw [r_one_zpow] at this
        exact this
    · exact hi
    · have := Subgroup.mul_mem _ (show (sr 0 : DihedralGroup 0) ∈ π.range from ⟨_, hπ0⟩) hi
      simpa using this
  have hconj2 : ∀ v : Vec, gen P 2 * ι (ofAdd v) * (gen P 2)⁻¹ =
      ι (ofAdd (secondRefl φ *ᵥ v)) := fun v => by
    have h := conj_ext (ι := ι.comp (mulVecHom φ)) (ι' := ι.comp (mulVecHom φ)) (gen P 2) reflMat
      (by simp [hs0, hιc, mul_assoc])
      (by
        rw [hs1]
        simp only [MonoidHom.comp_apply, mulVecHom_apply, ofAdd_neg, map_inv, hιd]
        exact hcd) (signedInverse φ *ᵥ v)
    simp only [MonoidHom.comp_apply, mulVecHom_apply] at h
    rw [mulVec_mulVec, (signedInverse_spec hd).2, one_mulVec] at h
    rw [h, secondRefl, mulVec_mulVec, mulVec_mulVec]
  obtain ⟨act, hext, hact⟩ := exists_isSolExtension (ρ := ρ) π hsurj (closure_gen P)
    (fun g ⟨k, hk, e⟩ v => by
      subst e
      have hk4 : k < 4 := hk
      interval_cases k
      all_goals simp only [ρ, MonoidHom.comp_apply, P, hρ0, hρ1, hρ2, hρ3, Units.coeHom_apply,
        Units.val_one, one_mulVec]
      · refine conj_ext _ _ ?_ ?_ v
        · rw [hs0, hι0, ← mul_assoc]
          exact mul_inv_cancel_right _ _
        · rw [hs1, ofAdd_neg, map_inv, hι1]; exact hab
      · rw [← hι1, mul_inv_eq_iff_eq_mul]; exact (Commute.all _ _).map ι
      · exact hconj2 v
      · rw [← hιd, mul_inv_eq_iff_eq_mul]; exact (Commute.all _ _).map ι)
    hρι hπι σ 2 two_ne_zero hσι
    (fun {_} => by
      have hsq : ∀ x : listedGroup P, x * x ∈ ι.range →
          (QuotientGroup.mk x * QuotientGroup.mk x : listedGroup P ⧸ ι.range) = 1 := fun x hx => by
        rw [← QuotientGroup.mk_mul, QuotientGroup.eq_one_iff]; exact hx
      refine ⟨Fibred.dihedralLift _ _ (hsq _ ⟨_, hι0⟩) (hsq _ ⟨_, hιc⟩), fun g ⟨k, hk, e⟩ => ?_⟩
      subst e
      have hk4 : k < 4 := hk
      interval_cases k
      · rw [hπ0, Fibred.dihedralLift_sr_zero]
      · rw [hπ1, map_one, eq_comm, QuotientGroup.eq_one_iff]; exact ⟨_, hι1⟩
      · rw [hπ2, Fibred.dihedralLift_sr_one]
      · rw [hπ3, map_one, eq_comm, QuotientGroup.eq_one_iff]; exact ⟨_, hιd⟩)
    (fun g hg => by
      obtain ⟨hdA, htA⟩ := isHyperbolic_product ha
      have hU : Us * Ut = unitOfDet _ hdA := Units.ext rfl
      rw [show ρ g = ((Fibred.dihedralLift Us Ut hUs hUt (π g) : (Matrix (Fin 2) (Fin 2) ℤ)ˣ) :
        Matrix (Fin 2) (Fin 2) ℤ) by simp [ρ, hfac]]
      generalize hq : π g = q at hg
      obtain i | i := q
      · have hv : Fibred.dihedralLift Us Ut hUs hUt (r i) = (Us * Ut) ^ (show ℤ from i) := rfl
        rw [hv, hU]
        exact (sq_sub_one_ne_zero hdA htA fun e => hg (congrArg DihedralGroup.r e)).2
      · have hv : Fibred.dihedralLift Us Ut hUs hUt (sr i) = Us * (Us * Ut) ^ (show ℤ from i) :=
          rfl
        set W := Fibred.dihedralLift Us Ut hUs hUt (sr i) with hWdef
        have hsq : (W : Matrix (Fin 2) (Fin 2) ℤ) * (W : Matrix (Fin 2) (Fin 2) ℤ) = 1 := by
          rw [← Units.val_mul, hWdef, ← map_mul, sr_mul_self, map_one, Units.val_one]
        have hdet : ((W : (Matrix (Fin 2) (Fin 2) ℤ)ˣ) : Matrix (Fin 2) (Fin 2) ℤ).det = -1 := by
          have hone : Units.map detMonoidHom (Us * Ut) = 1 := Units.ext hdA
          have hpow : ((((Us * Ut) ^ (show ℤ from i) : (Matrix (Fin 2) (Fin 2) ℤ)ˣ)) :
              Matrix (Fin 2) (Fin 2) ℤ).det = 1 := by
            have e := map_zpow (Units.map (detMonoidHom (n := Fin 2) (R := ℤ))) (Us * Ut)
              (show ℤ from i)
            rw [hone, _root_.one_zpow] at e
            exact congrArg Units.val e
          rw [hv, Units.val_mul, det_mul, hpow]
          simp [Us, det_reflMat]
        intro h
        have h2 : (2 : ℤ) • (W : Matrix (Fin 2) (Fin 2) ℤ) = (2 : ℤ) • 1 := by
          simp only [sub_mul, mul_sub, one_mul, mul_one, hsq, sub_eq_zero] at h
          rw [two_smul, two_smul]
          linear_combination (norm := abel) -h
        have hW1 : (W : Matrix (Fin 2) (Fin 2) ℤ) = 1 :=
          smul_right_injective (Matrix (Fin 2) (Fin 2) ℤ) (two_ne_zero (α := ℤ)) h2
        rw [hW1] at hdet
        simp at hdet)
  exact ⟨ι, π, act, hext, by rw [← hπ0, hact]; simp [ρ, hρ0, Us],
    by rw [← hπ2, hact]; simp [ρ, hρ2, Ut], hι0, hι1, hπ0, hπ2⟩

end LowDimensionalTopology.Sol
