/-
The R-matrix of two legs of a quantum group, as an element of an algebra: intertwining property,
the two coproduct identities, functoriality.
-/
import Canon.Lemmas.QuantumGroup.RepFd.Hexagon
import Canon.Lemmas.QuantumGroup.Hopf

/-!
# The R-matrix of two legs of a quantum group

Let `U = Uq k q R` be the quantum group of a root datum of finite type at a parameter that is not
a root of unity, and let `ψ₁`, `ψ₂` be algebra maps from `U` to an algebra `T` with commuting
images, the legs. When almost all parts of their quasi-R-matrix `Θ` vanish and `D` is an
invertible element that moves the generators past each other as the Cartan part `q ^ (H ⊗ H)`
does, `R = D Θ⁻¹` has the properties of a universal R-matrix. For `T = End W ⊗ U` with the legs
`π ⊗ 1` and `1 ⊗ id` this gives the L-operators of a module `W`.

## Main definitions

* `Uq.IsLegDiagonal ψ₁ ψ₂ D`: the relations of the diagonal factor with the generators.
* `Uq.legRMatrix ψ₁ ψ₂ D`: the element `D Θ⁻¹`.

## Main results

* `Uq.legRMatrix_mul_lift_comul`: `R Δ(u) = Δᵒᵖ(u) R`.
* `Uq.legRMatrix_comul_fst`, `Uq.legRMatrix_comul_snd`: `(Δ ⊗ 1) R = R₁₃ R₂₃` and
  `(1 ⊗ Δ) R = R₁₃ R₁₂`.
* `Uq.map_legRMatrix`: algebra maps carry R-matrices to R-matrices.
* `Uq.commute_legRMatrix`: what commutes with the legs and the diagonal factor commutes with `R`.
-/

open scoped TensorProduct

namespace QuantumGroup

namespace Uq

variable {I : Type*} [Fintype I] [DecidableEq I] {Λ : Type*} [AddCommGroup Λ] {k : Type*}
  [Field k] {q : kˣ} {C : CartanDatum I} {R : LatticeDatum C Λ} {T : Type*} [Ring T] [Algebra k T]

section nilpotent

variable {ψ₁ ψ₂ : Uq k q R →ₐ[k] T}

/-- Two legs are nilpotent from `N` on if the words of length at least `N` vanish in the
`ψ₁ (E_i)`, or those in the `ψ₂ (F_i)` do. -/
def IsLegNilpotent (ψ₁ ψ₂ : Uq k q R →ₐ[k] T) (N : ℕ) : Prop :=
  (∀ w : List I, N ≤ w.length → (w.map fun i => ψ₁ (E k q R i)).prod = 0) ∨
    ∀ w : List I, N ≤ w.length → (w.map fun i => ψ₂ (F k q R i)).prod = 0

omit [Fintype I] [DecidableEq I] in
/-- Nilpotency is kept by algebra maps. -/
theorem IsLegNilpotent.map {N : ℕ} (h : IsLegNilpotent ψ₁ ψ₂ N) {T' : Type*} [Ring T']
    [Algebra k T'] (Φ : T →ₐ[k] T') : IsLegNilpotent (Φ.comp ψ₁) (Φ.comp ψ₂) N := by
  refine h.imp (fun h w hw => ?_) (fun h w hw => ?_) <;>
  · have h' := congrArg Φ (h w hw)
    rw [map_zero, map_list_prod, List.map_map] at h'
    exact h'

/-- For commuting legs the quasi-R-matrix can be computed with the legs exchanged: if the long
words vanish in either family, the parts of high degree vanish. -/
theorem IsLegNilpotent.legQuasi_eq_zero (hC : C.IsFiniteType) (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1)
    (hcomm : ∀ x y, Commute (ψ₁ x) (ψ₂ y)) {N : ℕ} (h : IsLegNilpotent ψ₁ ψ₂ N) {m : ℕ}
    (hm : N ≤ m) : legQuasi ψ₁ ψ₂ m = 0 := by
  rcases h with h | h
  · exact Uq.legQuasi_eq_zero hcomm h hm
  · rw [legQuasi, Words.quasiLevel_comm (fun _ _ => hcomm _ _)
      (fun _ hy => evalRev_map_E_eq_zero_of_mem_radical hC hq ψ₁ hy)
      (fun _ hy => evalRev_map_F_eq_zero_of_mem_radical hC hq ψ₂ hy)]
    exact Words.quasiLevel_eq_zero_of_prod_eq_zero (fun _ _ => (hcomm _ _).symm) h hm

/-- The quasi-R-matrix of nilpotent legs is invertible. -/
theorem IsLegNilpotent.isUnit_legQuasiSum (hC : C.IsFiniteType)
    (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1) (hcomm : ∀ x y, Commute (ψ₁ x) (ψ₂ y)) {N : ℕ}
    (h : IsLegNilpotent ψ₁ ψ₂ N) : IsUnit (legQuasiSum ψ₁ ψ₂) := by
  rcases h with h | h
  · exact Uq.isUnit_legQuasiSum hcomm h
  · have e : legQuasiSum ψ₁ ψ₂ = ∑ᶠ m, Words.quasiLevel q C
        (fun i => ψ₂ (F k q R i)) (fun i => ψ₁ (E k q R i)) m :=
      finsum_congr fun m => Words.quasiLevel_comm (fun _ _ => hcomm _ _)
        (fun _ hy => evalRev_map_E_eq_zero_of_mem_radical hC hq ψ₁ hy)
        (fun _ hy => evalRev_map_F_eq_zero_of_mem_radical hC hq ψ₂ hy) m
    rw [e]
    exact Words.isUnit_finsum_quasiLevel (fun _ _ => (hcomm _ _).symm) h

/-- Algebra maps carry the quasi-R-matrix of nilpotent legs to that of the images. -/
theorem IsLegNilpotent.map_legQuasiSum (hC : C.IsFiniteType) (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1)
    (hcomm : ∀ x y, Commute (ψ₁ x) (ψ₂ y)) {N : ℕ} (h : IsLegNilpotent ψ₁ ψ₂ N) {T' : Type*}
    [Ring T'] [Algebra k T'] (Φ : T →ₐ[k] T') :
    Φ (legQuasiSum ψ₁ ψ₂) = legQuasiSum (Φ.comp ψ₁) (Φ.comp ψ₂) := by
  rw [legQuasiSum, map_finsum_of_eventually_zero Φ fun m hm => h.legQuasi_eq_zero hC hq hcomm hm,
    legQuasiSum]
  exact finsum_congr fun m => Words.map_quasiLevel Φ _ _ m

end nilpotent

/-- An element `D` is a diagonal factor for two legs if it is invertible and moves the generators
as the Cartan part of the R-matrix does: `D (E_i ⊗ 1) = (E_i ⊗ K_i) D`,
`D (1 ⊗ E_i) = (K_i ⊗ E_i) D`, `D (F_i ⊗ 1) = (F_i ⊗ K_i⁻¹) D`,
`D (1 ⊗ F_i) = (K_i⁻¹ ⊗ F_i) D`, and it commutes with the `K_μ` of both legs. -/
structure IsLegDiagonal (ψ₁ ψ₂ : Uq k q R →ₐ[k] T) (D : T) : Prop where
  /-- `D` is invertible. -/
  isUnit : IsUnit D
  /-- `D` and the `E_i` of the first leg. -/
  mul_fst_E : ∀ i, D * ψ₁ (E k q R i) = ψ₁ (E k q R i) * ψ₂ (K k q R (R.root i)) * D
  /-- `D` and the `E_i` of the second leg. -/
  mul_snd_E : ∀ i, D * ψ₂ (E k q R i) = ψ₁ (K k q R (R.root i)) * ψ₂ (E k q R i) * D
  /-- `D` and the `F_i` of the first leg. -/
  mul_fst_F : ∀ i, D * ψ₁ (F k q R i) = ψ₁ (F k q R i) * ψ₂ (K k q R (-R.root i)) * D
  /-- `D` and the `F_i` of the second leg. -/
  mul_snd_F : ∀ i, D * ψ₂ (F k q R i) = ψ₁ (K k q R (-R.root i)) * ψ₂ (F k q R i) * D
  /-- `D` commutes with the torus of the first leg. -/
  commute_fst_K : ∀ μ, Commute D (ψ₁ (K k q R μ))
  /-- `D` commutes with the torus of the second leg. -/
  commute_snd_K : ∀ μ, Commute D (ψ₂ (K k q R μ))

/-- The R-matrix `D Θ⁻¹` of two legs with the diagonal factor `D`. -/
noncomputable def legRMatrix (ψ₁ ψ₂ : Uq k q R →ₐ[k] T) (D : T) : T :=
  D * Ring.inverse (legQuasiSum ψ₁ ψ₂)

variable (hC : C.IsFiniteType) (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1)
include hC hq

section properties

variable {ψ₁ ψ₂ : Uq k q R →ₐ[k] T} {D : T} (hcomm : ∀ x y, Commute (ψ₁ x) (ψ₂ y)) {N : ℕ}
  (hN : IsLegNilpotent ψ₁ ψ₂ N)
include hcomm hN

/-- The R-matrix of two legs is invertible. -/
theorem isUnit_legRMatrix (hD : IsUnit D) : IsUnit (legRMatrix ψ₁ ψ₂ D) :=
  hD.mul (isUnit_ringInverse.mpr (hN.isUnit_legQuasiSum hC hq hcomm))

/-- Algebra maps carry the R-matrix of two legs to that of the images. -/
theorem map_legRMatrix {T' : Type*} [Ring T'] [Algebra k T'] (Φ : T →ₐ[k] T') :
    Φ (legRMatrix ψ₁ ψ₂ D) = legRMatrix (Φ.comp ψ₁) (Φ.comp ψ₂) (Φ D) := by
  rw [legRMatrix, map_mul, map_ringInverse Φ (hN.isUnit_legQuasiSum hC hq hcomm),
    hN.map_legQuasiSum hC hq hcomm Φ, legRMatrix]

/-- An element that commutes with the generators of both legs and with the diagonal factor
commutes with the R-matrix. -/
theorem commute_legRMatrix {z : T} (h₁ : ∀ i, Commute z (ψ₁ (E k q R i)))
    (h₂ : ∀ i, Commute z (ψ₂ (F k q R i))) (hD : Commute z D) :
    Commute z (legRMatrix ψ₁ ψ₂ D) := by
  refine hD.mul_right ?_
  have hΘ : Commute z (legQuasiSum ψ₁ ψ₂) := by
    rw [legQuasiSum, finsum_eq_sum_range fun m hm => hN.legQuasi_eq_zero hC hq hcomm hm]
    refine Commute.sum_right _ _ _ fun m _ => ?_
    unfold legQuasi Words.quasiLevel Words.quasiR Words.canonSum
    exact Commute.sum_right _ _ _ fun ν _ => Commute.smul_right
      (Commute.sum_right _ _ _ fun s _ =>
        (Words.commute_evalRev h₁ _).mul_right (Words.commute_evalRev h₂ _)) _
  obtain ⟨u, hu⟩ := hN.isUnit_legQuasiSum hC hq hcomm
  rw [← hu] at hΘ ⊢
  rw [Ring.inverse_unit]
  exact hΘ.units_inv_right

/-- **`R Δ(u) = Δᵒᵖ(u) R`** for the R-matrix of two legs. -/
theorem legRMatrix_mul_lift_comul (hD : IsLegDiagonal ψ₁ ψ₂ D) (u : Uq k q R) :
    legRMatrix ψ₁ ψ₂ D * Algebra.TensorProduct.lift ψ₁ ψ₂ hcomm (comul k q R u) =
      Algebra.TensorProduct.lift ψ₁ ψ₂ hcomm
          (TensorProduct.comm k (Uq k q R) (Uq k q R) (comul k q R u)) *
        legRMatrix ψ₁ ψ₂ D := by
  set L := Algebra.TensorProduct.lift ψ₁ ψ₂ hcomm with hL
  have hvan := fun m (hm : N ≤ m) => hN.legQuasi_eq_zero hC hq hcomm hm
  have hΘ := hN.isUnit_legQuasiSum hC hq hcomm
  induction u using Uq.induction_on with
  | algebraMap r =>
    have h : comul k q R (algebraMap k (Uq k q R) r) = algebraMap k _ r := AlgHom.commutes _ r
    rw [h, AlgHom.commutes]
    have h' : TensorProduct.comm k (Uq k q R) (Uq k q R) (algebraMap k _ r) =
        algebraMap k (Uq k q R ⊗[k] Uq k q R) r :=
      AlgEquiv.commutes (Algebra.TensorProduct.comm k (Uq k q R) (Uq k q R)) r
    rw [h', AlgHom.commutes, Algebra.commutes]
  | E i =>
    have hK : ψ₂ (K k q R (R.root i)) * ψ₂ (K k q R (-R.root i)) = 1 := by
      rw [← map_mul, K_mul_K, add_neg_cancel, K_zero, map_one]
    have h1 := ringInverse_mul_eq_mul_ringInverse hΘ
      (add_mul_finsum_eq_finsum_mul_add hvan (by rw [legQuasi_zero, mul_one, one_mul])
        fun m => map_E_mul_legQuasi_succ hC hq hcomm i m :
        (ψ₂ (E k q R i) + ψ₁ (E k q R i) * ψ₂ (K k q R (R.root i))) * legQuasiSum ψ₁ ψ₂ =
          legQuasiSum ψ₁ ψ₂ *
            (ψ₂ (E k q R i) + ψ₁ (E k q R i) * ψ₂ (K k q R (-R.root i))))
    have h2 : L (comul k q R (E k q R i)) =
        ψ₂ (E k q R i) + ψ₁ (E k q R i) * ψ₂ (K k q R (R.root i)) := by
      simp [hL, add_comm]
    have h3 : L (TensorProduct.comm k (Uq k q R) (Uq k q R) (comul k q R (E k q R i))) =
        ψ₁ (K k q R (R.root i)) * ψ₂ (E k q R i) + ψ₁ (E k q R i) := by
      simp [hL, add_comm]
    rw [h2, h3, legRMatrix, mul_assoc, h1, ← mul_assoc, mul_add, hD.mul_snd_E, ← mul_assoc,
      hD.mul_fst_E, mul_assoc (ψ₁ (E k q R i) * _), (hD.commute_snd_K _).eq, ← mul_assoc,
      mul_assoc (ψ₁ (E k q R i)), hK, mul_one, ← add_mul, mul_assoc]
  | F i =>
    have hK : ψ₁ (K k q R (R.root i)) * ψ₁ (K k q R (-R.root i)) = 1 := by
      rw [← map_mul, K_mul_K, add_neg_cancel, K_zero, map_one]
    have h1 := ringInverse_mul_eq_mul_ringInverse hΘ
      (add_mul_finsum_eq_finsum_mul_add hvan (by rw [legQuasi_zero, mul_one, one_mul])
        fun m => by rw [← neg_sub, legQuasi_succ_mul_map_F hC hq hcomm i m, neg_sub] :
        (ψ₁ (F k q R i) + ψ₁ (K k q R (-R.root i)) * ψ₂ (F k q R i)) * legQuasiSum ψ₁ ψ₂ =
          legQuasiSum ψ₁ ψ₂ *
            (ψ₁ (F k q R i) + ψ₁ (K k q R (R.root i)) * ψ₂ (F k q R i)))
    have h2 : L (comul k q R (F k q R i)) =
        ψ₁ (F k q R i) + ψ₁ (K k q R (-R.root i)) * ψ₂ (F k q R i) := by
      simp [hL]
    have h3 : L (TensorProduct.comm k (Uq k q R) (Uq k q R) (comul k q R (F k q R i))) =
        ψ₁ (F k q R i) * ψ₂ (K k q R (-R.root i)) + ψ₂ (F k q R i) := by
      simp [hL, add_comm]
    rw [h2, h3, legRMatrix, mul_assoc, h1, ← mul_assoc, mul_add, hD.mul_fst_F, ← mul_assoc,
      (hD.commute_fst_K _).eq, mul_assoc (ψ₁ (K k q R (R.root i))), hD.mul_snd_F, ← mul_assoc,
      ← mul_assoc, hK, one_mul, ← add_mul, mul_assoc]
  | K μ =>
    have h1 : ψ₁ (K k q R μ) * ψ₂ (K k q R μ) * legQuasiSum ψ₁ ψ₂ =
        legQuasiSum ψ₁ ψ₂ * (ψ₁ (K k q R μ) * ψ₂ (K k q R μ)) := by
      rw [legQuasiSum, finsum_eq_sum_range hvan, Finset.mul_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun m _ => map_K_mul_map_K_mul_legQuasi hcomm μ m
    have h2 : L (comul k q R (K k q R μ)) = ψ₁ (K k q R μ) * ψ₂ (K k q R μ) := by simp [hL]
    have h3 : L (TensorProduct.comm k (Uq k q R) (Uq k q R) (comul k q R (K k q R μ))) =
        ψ₁ (K k q R μ) * ψ₂ (K k q R μ) := by simp [hL]
    rw [h2, h3, legRMatrix, mul_assoc, ringInverse_mul_eq_mul_ringInverse hΘ h1, ← mul_assoc,
      ((hD.commute_fst_K μ).mul_right (hD.commute_snd_K μ)).eq, mul_assoc]
  | add x y hx hy => simp only [map_add, mul_add, add_mul, hx, hy]
  | mul x y hx hy =>
    have h : TensorProduct.comm k (Uq k q R) (Uq k q R) (comul k q R x * comul k q R y) =
        TensorProduct.comm k (Uq k q R) (Uq k q R) (comul k q R x) *
          TensorProduct.comm k (Uq k q R) (Uq k q R) (comul k q R y) :=
      map_mul (Algebra.TensorProduct.comm k (Uq k q R) (Uq k q R)) _ _
    rw [map_mul, map_mul, h, map_mul, ← mul_assoc, hx, mul_assoc, hy, ← mul_assoc]

end properties

omit hC hq [Fintype I] [DecidableEq I] in
/-- Conjugation by a unit, as an algebra map. -/
private def conjHom (p : Tˣ) : T →ₐ[k] T where
  toFun x := p * x * ↑p⁻¹
  map_one' := by simp
  map_mul' x y := by simp [mul_assoc]
  map_zero' := by simp
  map_add' x y := by simp [mul_add, add_mul]
  commutes' r := by
    rw [← Algebra.commutes r (p : T), mul_assoc, Units.mul_inv, mul_one]

omit hC hq in
/-- A unit that carries two families to two others carries the parts of their quasi-R-matrix to
those of the others. -/
private theorem units_mul_quasiLevel {p : Tˣ} {a a' b b' : I → T}
    (ha : ∀ i, (p : T) * a i = b i * p) (ha' : ∀ i, (p : T) * a' i = b' i * p) (m : ℕ) :
    (p : T) * Words.quasiLevel q C a a' m = Words.quasiLevel q C b b' m * p := by
  have h := Words.map_quasiLevel (q := q) (C := C) (conjHom p) a a' m
  have e : ∀ x y : T, (p : T) * x = y * p → conjHom (k := k) p x = y := fun x y hxy => by
    change (p : T) * x * ↑p⁻¹ = y
    rw [hxy, mul_assoc, Units.mul_inv, mul_one]
  simp only [e _ _ (ha _), e _ _ (ha' _)] at h
  change (p : T) * _ * ↑p⁻¹ = _ at h
  rw [← h, mul_assoc, Units.inv_mul, mul_one]

section hexagon

variable {ψ₁ ψ₂ ψ₃ : Uq k q R →ₐ[k] T} (h₁₂ : ∀ x y, Commute (ψ₁ x) (ψ₂ y))
  (h₁₃ : ∀ x y, Commute (ψ₁ x) (ψ₃ y)) (h₂₃ : ∀ x y, Commute (ψ₂ x) (ψ₃ y)) {N : ℕ}

include h₁₂ h₁₃ h₂₃

/-- **`(Δ ⊗ 1) R = R₁₃ R₂₃`** for the R-matrices of legs: the R-matrix of the sum of the legs
`ψ₁`, `ψ₂` and of `ψ₃`, with diagonal factor `D₁₃ D₂₃`, is the product of the two R-matrices. -/
theorem legRMatrix_comul_fst {D₁₃ D₂₃ : T} (hN₁₃ : IsLegNilpotent ψ₁ ψ₃ N)
    (hN₂₃ : IsLegNilpotent ψ₂ ψ₃ N) (hD : IsLegDiagonal ψ₂ ψ₃ D₂₃)
    (hD' : ∀ i, Commute D₂₃ (ψ₁ (E k q R i))) :
    legRMatrix ((Algebra.TensorProduct.lift ψ₁ ψ₂ h₁₂).comp (comul k q R)) ψ₃ (D₁₃ * D₂₃) =
      legRMatrix ψ₁ ψ₃ D₁₃ * legRMatrix ψ₂ ψ₃ D₂₃ := by
  obtain ⟨p, hp⟩ := hD.isUnit
  subst hp
  have hK : ∀ i, ψ₂ (K k q R (R.root i)) * ψ₂ (K k q R (-R.root i)) = 1 := fun i => by
    rw [← map_mul, K_mul_K, add_neg_cancel, K_zero, map_one]
  have hP₂ : ∀ i, (p : T) * (ψ₂ (K k q R (R.root i)) * ψ₃ (F k q R i)) =
      ψ₃ (F k q R i) * p := fun i => by
    rw [← mul_assoc, (hD.commute_fst_K _).eq, mul_assoc, hD.mul_snd_F, ← mul_assoc, ← mul_assoc,
      hK, one_mul]
  have hlev : ∀ m, (p : T) * Words.quasiLevel q C
      (fun i => ψ₁ (E k q R i) * ψ₂ (K k q R (R.root i))) (fun i => ψ₃ (F k q R i)) m =
      legQuasi ψ₁ ψ₃ m * p := fun m => by
    have hmove := Words.quasiLevel_mul_left_eq_mul_right (q := q) (C := C)
      (g := fun μ : Λ => ψ₂ (K k q R μ)) (a := fun i => ψ₁ (E k q R i))
      (a' := fun i => ψ₃ (F k q R i)) (by rw [K_zero, map_one])
      (fun μ ν => by rw [← map_mul, K_mul_K]) (fun μ j => (h₁₂ _ _).symm)
      (fun μ j => h₂₃ _ _) R.root m
    have hcomm : (fun i => ψ₁ (E k q R i) * ψ₂ (K k q R (R.root i))) =
        fun i => ψ₂ (K k q R (R.root i)) * ψ₁ (E k q R i) := funext fun i => (h₁₂ _ _).eq
    rw [hcomm, hmove]
    exact units_mul_quasiLevel (fun i => (hD' i).eq) hP₂ m
  have hvan : ∀ m, N ≤ m → Words.quasiLevel q C
      (fun i => ψ₁ (E k q R i) * ψ₂ (K k q R (R.root i))) (fun i => ψ₃ (F k q R i)) m = 0 :=
    fun m hm => p.isUnit.mul_right_eq_zero.mp
      (by rw [hlev, hN₁₃.legQuasi_eq_zero hC hq h₁₃ hm, zero_mul])
  set S := ∑ᶠ m, Words.quasiLevel q C
    (fun i => ψ₁ (E k q R i) * ψ₂ (K k q R (R.root i))) (fun i => ψ₃ (F k q R i)) m with hS
  have hsum : legQuasiSum ((Algebra.TensorProduct.lift ψ₁ ψ₂ h₁₂).comp (comul k q R)) ψ₃ =
      legQuasiSum ψ₂ ψ₃ * S := by
    refine (finsum_congr fun m => ?_).trans (finsum_eq_finsum_mul_finsum
      (c := fun m => Words.quasiLevel q C
        (fun i => ψ₂ (E k q R i) + ψ₁ (E k q R i) * ψ₂ (K k q R (R.root i)))
        (fun i => ψ₃ (F k q R i)) m)
      (fun m hm => hN₂₃.legQuasi_eq_zero hC hq h₂₃ hm) hvan
      fun m => quasiLevel_legs_fst hC hq ψ₁ ψ₂ ψ₃ h₁₂ h₁₃ h₂₃ m)
    rw [legQuasi]
    congr 1
    funext i
    simp [add_comm]
  have hPS : (p : T) * S = legQuasiSum ψ₁ ψ₃ * p := by
    rw [hS, finsum_eq_sum_range hvan, legQuasiSum,
      finsum_eq_sum_range fun m hm => hN₁₃.legQuasi_eq_zero hC hq h₁₃ hm, Finset.mul_sum,
      Finset.sum_mul]
    exact Finset.sum_congr rfl fun m _ => hlev m
  rw [legRMatrix, legRMatrix, legRMatrix]
  exact mul_ringInverse_eq_of_factor p.isUnit (hN₁₃.isUnit_legQuasiSum hC hq h₁₃)
    (hN₂₃.isUnit_legQuasiSum hC hq h₂₃) hsum hPS

/-- **`(1 ⊗ Δ) R = R₁₃ R₁₂`** for the R-matrices of legs: the R-matrix of `ψ₁` and of the sum of
the legs `ψ₂`, `ψ₃`, with diagonal factor `D₁₃ D₁₂`, is the product of the two R-matrices. -/
theorem legRMatrix_comul_snd {D₁₂ D₁₃ : T} (hN₁₂ : IsLegNilpotent ψ₁ ψ₂ N)
    (hN₁₃ : IsLegNilpotent ψ₁ ψ₃ N) (hD : IsLegDiagonal ψ₁ ψ₂ D₁₂)
    (hD' : ∀ i, Commute D₁₂ (ψ₃ (F k q R i))) :
    legRMatrix ψ₁ ((Algebra.TensorProduct.lift ψ₂ ψ₃ h₂₃).comp (comul k q R)) (D₁₃ * D₁₂) =
      legRMatrix ψ₁ ψ₃ D₁₃ * legRMatrix ψ₁ ψ₂ D₁₂ := by
  obtain ⟨p, hp⟩ := hD.isUnit
  subst hp
  have hK : ∀ i, ψ₂ (K k q R (-R.root i)) * ψ₂ (K k q R (R.root i)) = 1 := fun i => by
    rw [← map_mul, K_mul_K, neg_add_cancel, K_zero, map_one]
  have hP₁ : ∀ i, (p : T) * (ψ₂ (K k q R (-R.root i)) * ψ₁ (E k q R i)) =
      ψ₁ (E k q R i) * p := fun i => by
    rw [← mul_assoc, (hD.commute_snd_K _).eq, mul_assoc, hD.mul_fst_E, ← mul_assoc, ← mul_assoc,
      (h₁₂ _ _).symm.eq, mul_assoc (ψ₁ (E k q R i)), hK, mul_one]
  have hlev : ∀ m, (p : T) * Words.quasiLevel q C (fun i => ψ₁ (E k q R i))
      (fun i => ψ₂ (K k q R (-R.root i)) * ψ₃ (F k q R i)) m = legQuasi ψ₁ ψ₃ m * p := fun m => by
    have hmove := Words.quasiLevel_mul_left_eq_mul_right (q := q) (C := C)
      (g := fun μ : Λ => ψ₂ (K k q R μ)) (a := fun i => ψ₁ (E k q R i))
      (a' := fun i => ψ₃ (F k q R i)) (by rw [K_zero, map_one])
      (fun μ ν => by rw [← map_mul, K_mul_K]) (fun μ j => (h₁₂ _ _).symm)
      (fun μ j => h₂₃ _ _) (fun i => -R.root i) m
    rw [← hmove]
    exact units_mul_quasiLevel hP₁ (fun i => (hD' i).eq) m
  have hvan : ∀ m, N ≤ m → Words.quasiLevel q C (fun i => ψ₁ (E k q R i))
      (fun i => ψ₂ (K k q R (-R.root i)) * ψ₃ (F k q R i)) m = 0 :=
    fun m hm => p.isUnit.mul_right_eq_zero.mp
      (by rw [hlev, hN₁₃.legQuasi_eq_zero hC hq h₁₃ hm, zero_mul])
  set S := ∑ᶠ m, Words.quasiLevel q C (fun i => ψ₁ (E k q R i))
    (fun i => ψ₂ (K k q R (-R.root i)) * ψ₃ (F k q R i)) m with hS
  have hsum : legQuasiSum ψ₁ ((Algebra.TensorProduct.lift ψ₂ ψ₃ h₂₃).comp (comul k q R)) =
      legQuasiSum ψ₁ ψ₂ * S := by
    refine (finsum_congr fun m => ?_).trans (finsum_eq_finsum_mul_finsum
      (c := fun m => Words.quasiLevel q C (fun i => ψ₁ (E k q R i))
        (fun i => ψ₂ (F k q R i) + ψ₂ (K k q R (-R.root i)) * ψ₃ (F k q R i)) m)
      (fun m hm => hN₁₂.legQuasi_eq_zero hC hq h₁₂ hm) hvan
      fun m => quasiLevel_legs_snd hC hq ψ₁ ψ₂ ψ₃ h₁₂ h₁₃ h₂₃ m)
    rw [legQuasi]
    congr 1
    funext i
    simp
  have hPS : (p : T) * S = legQuasiSum ψ₁ ψ₃ * p := by
    rw [hS, finsum_eq_sum_range hvan, legQuasiSum,
      finsum_eq_sum_range fun m hm => hN₁₃.legQuasi_eq_zero hC hq h₁₃ hm, Finset.mul_sum,
      Finset.sum_mul]
    exact Finset.sum_congr rfl fun m _ => hlev m
  rw [legRMatrix, legRMatrix, legRMatrix]
  exact mul_ringInverse_eq_of_factor p.isUnit (hN₁₃.isUnit_legQuasiSum hC hq h₁₃)
    (hN₁₂.isUnit_legQuasiSum hC hq h₁₂) hsum hPS

end hexagon

end Uq

end QuantumGroup
