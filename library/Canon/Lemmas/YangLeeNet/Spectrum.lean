import Canon.Lemmas.LinearAlgebra.CommutingIdempotents
import Canon.Lemmas.YangLeeNet.NonHermitian
import Canon.Lemmas.YangLeeNet.TorusCommute
import Canon.Lemmas.YangLeeNet.TorusNets
import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# The Hamiltonian of a string net on a honeycomb torus

The operator `P_f = (1 + d B_f) / (1 + d²)` of a face `f` is given by its matrix on the admissible
labellings, with `B_f` the loop of the face. When the loops commute these are commuting
idempotents, so `H = -∑ f, P_f` is diagonalisable with eigenvalues `-k`, `k` at most the number
of faces, and its eigenspace for minus that number is the space of ground states.

* `plaquetteMatrix`, `hamiltonianMatrix`: the matrices of `P_f` and `H`.
* `plaquetteMatrix_mul_self`, `plaquetteMatrix_comm`: commuting idempotents.
* `iSup_eigenspace_hamiltonianMatrix`, `exists_nat_of_hasEigenvalue_hamiltonianMatrix`,
  `finrank_eigenspace_hamiltonianMatrix`: the spectrum of `H`.
* `not_isHermitian_plaquetteMatrix`, `not_isHermitian_hamiltonianMatrix`: for imaginary `s`
  neither is Hermitian.
-/

namespace YangLeeNet

variable {a b : ℕ} [NeZero a] [NeZero b]

section Field

variable {K : Type*} [Field K] (p : Param K) (ha : a ≠ 1) (hb : b ≠ 1)

/-- In characteristic zero `1 + d²` is not zero. -/
theorem one_add_d_sq_ne_zero [CharZero K] : (1 + p.d ^ 2 : K) ≠ 0 := fun h => by
  have : p.d = -2 := by linear_combination h - p.d_sq
  rw [this] at h
  norm_num at h

/-- The restriction of a string net to the admissible labellings, as an equivalence. -/
noncomputable def netEquiv :
    stringNets a b K ≃ₗ[K] ({c : TorusEdge a b → Bool // IsAdmissible c} → K) where
  toFun φ c := φ.1 c.1
  invFun v := ⟨fun c => if h : IsAdmissible c then v ⟨c, h⟩ else 0, fun _ h => dif_neg h⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv φ := Subtype.ext (funext fun c => by
    by_cases h : IsAdmissible c
    · exact dif_pos h
    · exact (dif_neg h).trans (φ.2 c h).symm)
  right_inv v := funext fun c => dif_pos c.2

/-- The matrix of the operator `(1 + d B) / (1 + d²)` of a face on the admissible labellings,
`B` its loop. -/
noncomputable def plaquetteMatrix (f : ZMod a × ZMod b) :
    Matrix {c : TorusEdge a b → Bool // IsAdmissible c}
      {c : TorusEdge a b → Bool // IsAdmissible c} K :=
  (1 + p.d ^ 2)⁻¹ • (1 + p.d • entryMatrix p ha hb f)

/-- The matrix of minus the sum of the operators of all faces. -/
noncomputable def hamiltonianMatrix :
    Matrix {c : TorusEdge a b → Bool // IsAdmissible c}
      {c : TorusEdge a b → Bool // IsAdmissible c} K :=
  -∑ f, plaquetteMatrix p ha hb f

/-- The matrix of a loop acts as the loop on string nets. -/
theorem entryMatrix_mulVec (f : ZMod a × ZMod b) {φ : (TorusEdge a b → Bool) → K}
    (hφ : φ ∈ stringNets a b K) (c : {c : TorusEdge a b → Bool // IsAdmissible c}) :
    (entryMatrix p ha hb f).mulVec (fun c' => φ c'.1) c = (face ha hb f).loop p φ c.1 := by
  classical
  have hφ' : φ = ∑ c' : {c : TorusEdge a b → Bool // IsAdmissible c},
      φ c'.1 • (fun e => if e = c'.1 then (1 : K) else 0) := by
    funext e
    rw [Finset.sum_apply]
    simp only [Pi.smul_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
    by_cases he : IsAdmissible e
    · rw [Finset.sum_eq_single ⟨e, he⟩ (fun c' _ hne => if_neg fun h => hne (Subtype.ext h.symm))
        (by simp), if_pos rfl]
    · rw [hφ e he]
      exact (Finset.sum_eq_zero fun c' _ => if_neg fun h => he (by rw [h]; exact c'.2)).symm
  calc (entryMatrix p ha hb f).mulVec (fun c' => φ c'.1) c
      = ∑ c' : {c : TorusEdge a b → Bool // IsAdmissible c},
          φ c'.1 * entry p ha hb f c.1 c'.1 :=
        Finset.sum_congr rfl fun c' _ => mul_comm _ _
    _ = (∑ c' : {c : TorusEdge a b → Bool // IsAdmissible c},
          φ c'.1 • (face ha hb f).loop p (fun e => if e = c'.1 then (1 : K) else 0)) c.1 := by
        rw [Finset.sum_apply]
        refine Finset.sum_congr rfl fun c' _ => ?_
        rw [Pi.smul_apply, smul_eq_mul, entry]
        refine congrArg _ (congrFun (congrArg _ (funext fun e => ?_)) _)
        split_ifs <;> rfl
    _ = _ := by simp only [← map_smul, ← map_sum, ← hφ']

/-- The matrix of a face acts as `(1 + d²)⁻¹ (1 + d B)` on string nets. -/
theorem plaquetteMatrix_mulVec (f : ZMod a × ZMod b) {φ : (TorusEdge a b → Bool) → K}
    (hφ : φ ∈ stringNets a b K) (c : {c : TorusEdge a b → Bool // IsAdmissible c}) :
    (plaquetteMatrix p ha hb f).mulVec (fun c' => φ c'.1) c =
      (1 + p.d ^ 2)⁻¹ * (face ha hb f).fixing p φ c.1 := by
  simp [plaquetteMatrix, Matrix.smul_mulVec, Matrix.add_mulVec, entryMatrix_mulVec p ha hb f hφ,
    Hexagon.fixing_apply, mul_add]

/-- The matrix of a face sends the values of a string net to those of its scaled projection. -/
theorem toLin'_plaquetteMatrix (f : ZMod a × ZMod b) (φ : stringNets a b K) :
    Matrix.toLin' (plaquetteMatrix p ha hb f) (netEquiv φ) =
      netEquiv ((1 + p.d ^ 2)⁻¹ •
        (⟨_, (isFixed_fixing p ha hb f φ.2).1⟩ : stringNets a b K)) :=
  funext fun c => by
    rw [Matrix.toLin'_apply]
    exact plaquetteMatrix_mulVec p ha hb f φ.2 c

variable [CharZero K]

/-- The matrix of a face is idempotent. -/
theorem plaquetteMatrix_mul_self (f : ZMod a × ZMod b) :
    plaquetteMatrix p ha hb f * plaquetteMatrix p ha hb f = plaquetteMatrix p ha hb f := by
  refine Matrix.toLin'.injective (LinearMap.ext fun v => ?_)
  obtain ⟨φ, rfl⟩ := (netEquiv (a := a) (b := b) (K := K)).surjective v
  rw [Matrix.toLin'_mul, LinearMap.comp_apply, toLin'_plaquetteMatrix, toLin'_plaquetteMatrix]
  refine congrArg netEquiv (Subtype.ext ?_)
  simp only [SetLike.val_smul, map_smul, smul_smul]
  rw [Hexagon.fixing_apply _ _ ((face ha hb f).fixing p _), (isFixed_fixing p ha hb f φ.2).2]
  have h := one_add_d_sq_ne_zero p
  ext c
  simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul]
  field_simp

variable (hc : LoopsCommute p ha hb)
include hc

omit [CharZero K] in
/-- The matrices of two faces commute. -/
theorem plaquetteMatrix_comm (f g : ZMod a × ZMod b) :
    Commute (plaquetteMatrix p ha hb f) (plaquetteMatrix p ha hb g) := by
  refine Matrix.toLin'.injective (LinearMap.ext fun v => ?_)
  obtain ⟨φ, rfl⟩ := (netEquiv (a := a) (b := b) (K := K)).surjective v
  simp only [Matrix.toLin'_mul, LinearMap.comp_apply, toLin'_plaquetteMatrix]
  refine congrArg netEquiv (Subtype.ext ?_)
  simp only [SetLike.val_smul, map_smul]
  refine congrArg _ (congrArg _ ?_)
  simp only [Hexagon.fixing_apply, map_add, map_smul, hc f g φ.1 φ.2]
  module

/-- The idempotents of the faces as endomorphisms. -/
theorem toLin'_plaquetteMatrix_spec :
    (∀ f, IsIdempotentElem (Matrix.toLin' (plaquetteMatrix p ha hb f))) ∧
      ∀ f g, Commute (Matrix.toLin' (plaquetteMatrix p ha hb f))
        (Matrix.toLin' (plaquetteMatrix p ha hb g)) :=
  ⟨fun f => by
      rw [IsIdempotentElem, Module.End.mul_eq_comp, ← Matrix.toLin'_mul,
        plaquetteMatrix_mul_self],
    fun f g => by
      rw [Commute, SemiconjBy, Module.End.mul_eq_comp, Module.End.mul_eq_comp,
        ← Matrix.toLin'_mul, ← Matrix.toLin'_mul, (plaquetteMatrix_comm p ha hb hc f g).eq]⟩

/-- The Hamiltonian is diagonalisable: its eigenvectors span. -/
theorem iSup_eigenspace_hamiltonianMatrix :
    ⨆ μ : K, Module.End.eigenspace (Matrix.toLin' (hamiltonianMatrix p ha hb)) μ = ⊤ := by
  obtain ⟨h1, h2⟩ := toLin'_plaquetteMatrix_spec p ha hb hc
  rw [hamiltonianMatrix, map_neg, map_sum]
  exact Module.End.iSup_eigenspace_neg_sum_idempotent h1 h2

/-- An eigenvalue of the Hamiltonian is `-k` for a natural `k` at most the number of faces. -/
theorem exists_nat_of_hasEigenvalue_hamiltonianMatrix {μ : K}
    (hμ : Module.End.HasEigenvalue (Matrix.toLin' (hamiltonianMatrix p ha hb)) μ) :
    ∃ k : ℕ, k ≤ a * b ∧ μ = -(k : K) := by
  obtain ⟨h1, h2⟩ := toLin'_plaquetteMatrix_spec p ha hb hc
  rw [hamiltonianMatrix, map_neg, map_sum] at hμ
  simpa using Module.End.exists_nat_of_hasEigenvalue_neg_sum_idempotent h1 h2 hμ

/-- The values of a string net are fixed by every face exactly when it is a ground state. -/
theorem mem_eigenspace_hamiltonianMatrix_iff (φ : stringNets a b K) :
    netEquiv φ ∈ Module.End.eigenspace (Matrix.toLin' (hamiltonianMatrix p ha hb))
        (-((a * b : ℕ) : K)) ↔ φ.1 ∈ groundStates p ha hb := by
  obtain ⟨h1, h2⟩ := toLin'_plaquetteMatrix_spec p ha hb hc
  have hcard : Fintype.card (ZMod a × ZMod b) = a * b := by simp
  rw [hamiltonianMatrix, map_neg, map_sum, ← hcard,
    Module.End.eigenspace_neg_sum_idempotent_card h1 h2, Submodule.mem_iInf, mem_groundStates]
  simp only [LinearMap.mem_ker, LinearMap.sub_apply, Module.End.one_apply, sub_eq_zero,
    toLin'_plaquetteMatrix, EmbeddingLike.apply_eq_iff_eq]
  refine ⟨fun h => ⟨φ.2, fun f => ?_⟩, fun h f => Subtype.ext ?_⟩
  · have hf := congrArg Subtype.val (h f)
    simp only [SetLike.val_smul] at hf
    rw [Hexagon.IsFixed]
    conv_lhs => rw [← hf]
    rw [map_smul, (isFixed_fixing p ha hb f φ.2).2, smul_comm, hf]
  · have hd := one_add_d_sq_ne_zero p
    simp only [SetLike.val_smul, Hexagon.fixing_apply]
    ext c
    have hf := congrFun (h.2 f) c
    simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul] at hf ⊢
    rw [hf]
    field_simp

/-- The eigenspace of the Hamiltonian for minus the number of faces has the rank of the space of
ground states. -/
theorem finrank_eigenspace_hamiltonianMatrix :
    Module.finrank K (Module.End.eigenspace (Matrix.toLin' (hamiltonianMatrix p ha hb))
        (-((a * b : ℕ) : K))) =
      Module.finrank K (groundStates p ha hb) := by
  let G : Submodule K (stringNets a b K) := (groundStates p ha hb).comap (stringNets a b K).subtype
  have hG : Module.End.eigenspace (Matrix.toLin' (hamiltonianMatrix p ha hb))
      (-((a * b : ℕ) : K)) = G.map (netEquiv (a := a) (b := b) (K := K)).toLinearMap := by
    ext v
    obtain ⟨φ, rfl⟩ := (netEquiv (a := a) (b := b) (K := K)).surjective v
    rw [mem_eigenspace_hamiltonianMatrix_iff p ha hb hc, Submodule.mem_map_equiv,
      LinearEquiv.symm_apply_apply]
    rfl
  rw [hG, LinearEquiv.finrank_map_eq]
  exact (Submodule.comapSubtypeEquivOfLe inf_le_left).finrank_eq

end Field

omit [NeZero a] [NeZero b] in
/-- On a torus with at least three cells in both directions the loops commute on string nets. -/
theorem loopsCommute_of_three_le {K : Type*} [CommRing K] (p : Param K) (ha : 3 ≤ a) (hb : 3 ≤ b) :
    LoopsCommute p (a := a) (b := b) (by omega) (by omega) :=
  fun f g φ _ => loop_face_comm p ha hb f g φ

section Complex

variable (q : Param ℂ) (hs : (starRingEnd ℂ) q.s = -q.s)
include hs

/-- For imaginary `s` the dimension `d = s²` is real. -/
theorem conj_d : (starRingEnd ℂ) q.d = q.d := by simp [Param.d, hs]

/-- A Hermitian combination `r • (1 + d • M)`, with real `r` and `d` not zero, has Hermitian
`M`. -/
theorem isHermitian_of_affine {n : Type*} [DecidableEq n] {M : Matrix n n ℂ} {r : ℂ}
    (hr : (starRingEnd ℂ) r = r) (hr0 : r ≠ 0) (h : (r • (1 + q.d • M)).IsHermitian) :
    M.IsHermitian := by
  have hd0 : q.d ≠ 0 := q.isUnit_d.ne_zero
  rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, Matrix.conjTranspose_add,
    Matrix.conjTranspose_one, Matrix.conjTranspose_smul,
    show star r = r from hr, show star q.d = q.d from conj_d q hs] at h
  exact smul_right_injective _ hd0 (add_left_cancel (smul_right_injective _ hr0 h))

/-- The real number `(1 + d²)⁻¹`. -/
theorem conj_inv_one_add_d_sq : (starRingEnd ℂ) (1 + q.d ^ 2)⁻¹ = (1 + q.d ^ 2)⁻¹ := by
  simp [conj_d q hs]

/-- The matrix of a face is not Hermitian. -/
theorem not_isHermitian_plaquetteMatrix (ha : a ≠ 1) (hb : b ≠ 1) (f : ZMod a × ZMod b) :
    ¬ (plaquetteMatrix q ha hb f).IsHermitian := fun h =>
  not_isHermitian_entryMatrix q hs ha hb f <|
    isHermitian_of_affine q hs (conj_inv_one_add_d_sq q hs)
      (inv_ne_zero (one_add_d_sq_ne_zero q)) h

/-- The Hamiltonian is not Hermitian. -/
theorem not_isHermitian_hamiltonianMatrix (ha : a ≠ 1) (hb : b ≠ 1) :
    ¬ (hamiltonianMatrix q ha hb).IsHermitian := fun h => by
  refine not_isHermitian_sum_entryMatrix q hs ha hb ?_
  have hd0 : q.d ≠ 0 := q.isUnit_d.ne_zero
  have key : hamiltonianMatrix q ha hb = (-(1 + q.d ^ 2)⁻¹) •
      ((Fintype.card (ZMod a × ZMod b) : ℂ) • 1 + q.d • ∑ g, entryMatrix q ha hb g) := by
    simp only [hamiltonianMatrix, plaquetteMatrix, smul_add, Finset.sum_add_distrib,
      Finset.smul_sum, Finset.sum_const, Finset.card_univ, neg_smul, neg_add,
      Finset.sum_neg_distrib, ← Nat.cast_smul_eq_nsmul ℂ, smul_comm (Fintype.card _ : ℂ)]
  rw [key, Matrix.IsHermitian, Matrix.conjTranspose_smul, Matrix.conjTranspose_add,
    Matrix.conjTranspose_smul, Matrix.conjTranspose_one, Matrix.conjTranspose_smul,
    star_neg, show star (1 + q.d ^ 2)⁻¹ = _ from conj_inv_one_add_d_sq q hs,
    show star q.d = q.d from conj_d q hs, star_natCast] at h
  exact smul_right_injective _ hd0 (add_left_cancel
    (smul_right_injective _ (neg_ne_zero.2 (inv_ne_zero (one_add_d_sq_ne_zero q))) h))

end Complex

end YangLeeNet
