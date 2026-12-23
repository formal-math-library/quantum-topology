import Canon.AlgebraicTopology.TQFT.SymmetryType.ReflectionLift
import Canon.Lemmas.StableHomotopy.PlacedCoordinates
import Canon.Lemmas.SymmetryType.CoordinateTurns
import Canon.Lemmas.SymmetryType.JoinRetraction

/-!
# Conjugation onto the stabiliser of the auxiliary direction

An element of `H_{n+j+4}` over a matrix that moves the last `n + j` coordinates to the first ones
conjugates the image of `H_{n+j}` onto the stabiliser `lowerGroup (j + 1)` of the auxiliary
direction in the next stage, and a lift of the reflection gives such elements in every stage.

## Main definitions

* `SymmetryType.Stabilization.inclFour T j`: the composite `H_{n+j} → H_{n+j+4}`.
* `SymmetryType.Stabilization.MovesToFront T j h`: the element `h` moves the coordinates to the
  front; `MovesToFront.lowerConjugate`: the conjugation by it onto `lowerGroup (j + 1)`.

## Main statements

* `SymmetryType.Stabilization.MovesToFront.bijective_lowerConjugate`
* `SymmetryType.Stabilization.ReflectionLift.exists_movesToFront`
-/

open Matrix StiefelThom

noncomputable section

namespace SymmetryType.Stabilization

variable {m : ℕ} {H : Type} [Group H] [TopologicalSpace H] {S : SymmetryType (m + 1) H}
  (T : S.Stabilization)

/-- The position of a coordinate of `ℝ^{n+j}` in `ℝ^{n+j+4}` after four stabilisations. -/
def frontShift (j : ℕ) (i : Fin (m + 1 + j)) : Fin (m + 1 + (j + 4)) :=
  i.succ.succ.succ.succ

theorem val_frontShift (j : ℕ) (i : Fin (m + 1 + j)) : (frontShift j i : ℕ) = i + 4 :=
  rfl

/-- The composite of four stabilisations. -/
def inclFour (j : ℕ) : T.group j →* T.group (j + 4) :=
  (T.incl (j + 3)).comp ((T.incl (j + 2)).comp ((T.incl (j + 1)).comp (T.incl j)))

theorem continuous_inclFour (j : ℕ) : Continuous (T.inclFour j) :=
  (T.continuous_incl (j + 3)).comp ((T.continuous_incl (j + 2)).comp
    ((T.continuous_incl (j + 1)).comp (T.continuous_incl j)))

theorem inclFour_injective (j : ℕ) : Function.Injective (T.inclFour j) :=
  (T.incl_injective (j + 3)).comp ((T.incl_injective (j + 2)).comp
    ((T.incl_injective (j + 1)).comp (T.incl_injective j)))

theorem coe_ρ_incl_eq_placeMatrix (k : ℕ) (g : T.group k) :
    (T.ρ (k + 1) (T.incl k g)).1 = placeMatrix Fin.succ (T.ρ k g).1 :=
  (T.coe_ρ_incl k g).trans (succDiag_eq_placeMatrix _)

theorem coe_ρ_inclFour (j : ℕ) (g : T.group j) :
    (T.ρ (j + 4) (T.inclFour j g)).1 = placeMatrix (frontShift j) (T.ρ j g).1 := by
  show (T.ρ (j + 3 + 1) (T.incl (j + 3) _)).1 = _
  rw [coe_ρ_incl_eq_placeMatrix, MonoidHom.comp_apply, coe_ρ_incl_eq_placeMatrix,
    MonoidHom.comp_apply, coe_ρ_incl_eq_placeMatrix, coe_ρ_incl_eq_placeMatrix,
    placeMatrix_placeMatrix, placeMatrix_placeMatrix, placeMatrix_placeMatrix]
  rfl

/-- An element whose matrix is placed after the first coordinate comes from the group below. -/
theorem exists_incl_eq_of_placeMatrix {k n : ℕ} (σ : Fin n → Fin (m + 1 + k))
    {B : Matrix (Fin n) (Fin n) ℝ} {g : T.group (k + 1)}
    (hg : (T.ρ (k + 1) g).1 = placeMatrix (Fin.succ ∘ σ) B) :
    ∃ g', T.incl k g' = g ∧ (T.ρ k g').1 = placeMatrix σ B := by
  obtain ⟨g', rfl⟩ : g ∈ Set.range (T.incl k) := by
    rw [T.mem_range_incl_iff]
    exact (congrFun (congrFun hg 0) 0).trans ((placeMatrix_apply_of_notMem B
      (Or.inl fun ⟨i, hi⟩ => Fin.succ_ne_zero (σ i) hi)).trans (if_pos rfl))
  refine ⟨g', rfl, succDiag_injective ((T.coe_ρ_incl k g').symm.trans ?_)⟩
  rw [hg, ← placeMatrix_placeMatrix]
  exact (succDiag_eq_placeMatrix _).symm

/-- An element whose matrix is placed by four stabilisations comes from `H_{n+j}`. -/
theorem exists_inclFour_eq (j : ℕ) {B : Matrix (Fin (m + 1 + j)) (Fin (m + 1 + j)) ℝ}
    {g : T.group (j + 4)} (hg : (T.ρ (j + 4) g).1 = placeMatrix (frontShift j) B) :
    ∃ g', T.inclFour j g' = g := by
  obtain ⟨g₃, h₃, e₃⟩ := T.exists_incl_eq_of_placeMatrix (k := j + 3)
    (fun i : Fin (m + 1 + j) => i.succ.succ.succ) (g := g) hg
  obtain ⟨g₂, h₂, e₂⟩ := T.exists_incl_eq_of_placeMatrix (k := j + 2)
    (fun i : Fin (m + 1 + j) => i.succ.succ) (g := g₃) e₃
  obtain ⟨g₁, h₁, e₁⟩ := T.exists_incl_eq_of_placeMatrix (k := j + 1)
    (fun i : Fin (m + 1 + j) => i.succ) (g := g₂) e₂
  obtain ⟨g₀, h₀, -⟩ := T.exists_incl_eq_of_placeMatrix (k := j) (fun i => i) (g := g₁) e₁
  exact ⟨g₀, by rw [← h₃, ← h₂, ← h₁, ← h₀]; rfl⟩

/-- The element `h` moves the coordinates of `H_{n+j}` in `H_{n+j+4}` to the first ones. -/
def MovesToFront (j : ℕ) (h : T.group (j + 4)) : Prop :=
  ∀ i : Fin (m + 1 + j), (T.ρ (j + 4) h).1 *ᵥ Pi.single (frontShift j i) 1 =
    Pi.single (Fin.castLE (by omega) i) 1

section Conjugate

variable {T} {j : ℕ} {h : T.group (j + 4)} (hh : T.MovesToFront j h)
include hh

theorem MovesToFront.mul_embedMatrix :
    (T.ρ (j + 4) h).1 * embedMatrix (frontShift j) =
      embedMatrix (Fin.castLE (by omega : m + 1 + j ≤ m + 1 + (j + 4))) :=
  mul_embedMatrix_eq hh

theorem MovesToFront.coe_ρ_conj (g : T.group j) :
    (T.ρ (j + 4) (h * T.inclFour j g * h⁻¹)).1 =
      placeMatrix (Fin.castLE (by omega : m + 1 + j ≤ m + 1 + (j + 4))) (T.ρ j g).1 := by
  rw [map_mul, map_mul, map_inv, Submonoid.coe_mul, Submonoid.coe_mul, T.coe_ρ_inclFour]
  exact mul_placeMatrix_mul ((mem_orthogonalGroup_iff _ ℝ).1 (T.ρ (j + 4) h).2)
    hh.mul_embedMatrix _

omit hh in
/-- The matrix `diag(ρ g, 1)` of the stage above. -/
def placedRep (g : T.group j) : orthogonalGroup (Fin (m + 1 + (j + 1))) ℝ :=
  ⟨placeMatrix (Fin.castLE (by omega : m + 1 + j ≤ m + 1 + (j + 1))) (T.ρ j g).1,
    (mem_orthogonalGroup_iff' _ ℝ).2 (by
      rw [transpose_placeMatrix, ← placeMatrix_mul (Fin.castLE_injective _),
        (mem_orthogonalGroup_iff' _ ℝ).1 (T.ρ j g).2, placeMatrix_one])⟩

theorem MovesToFront.mem_extendedGroup (g : T.group j) :
    ((h * T.inclFour j g * h⁻¹, 1, placedRep g) :
      T.group (j + 1 + 3) × ℤˣ × orthogonalGroup (Fin (m + 1 + (j + 1))) ℝ) ∈
      T.extendedGroup (j + 1) := by
  refine Subtype.ext ((hh.coe_ρ_conj g).trans ?_)
  show _ = blockDiagThree (placedRep g).1 ((1 : ℤˣ) : ℤ)
  have e : ∀ A : Matrix (Fin (m + 1 + (j + 1))) (Fin (m + 1 + (j + 1))) ℝ,
      blockDiagThree A 1 = placeMatrix (Fin.castAdd 3) A := fun A => by
    refine eq_placeMatrix (Fin.castAdd_injective _ _) A
      (fun a b => blockDiagThree_castAdd_castAdd A 1 a b) ?_
    intro a b hab
    induction a using Fin.addCases with
    | left a =>
      induction b using Fin.addCases with
      | left b => exact absurd hab (not_or.2 ⟨not_not.2 ⟨a, rfl⟩, not_not.2 ⟨b, rfl⟩⟩)
      | right b => rw [blockDiagThree_castAdd_natAdd, if_neg (by simp [Fin.ext_iff]; omega)]
    | right a =>
      induction b using Fin.addCases with
      | left b => rw [blockDiagThree_natAdd_castAdd, if_neg (by simp [Fin.ext_iff]; omega)]
      | right b => rw [blockDiagThree_natAdd_natAdd]; simp [Fin.ext_iff]
  rw [Units.val_one, Int.cast_one, e, placedRep, placeMatrix_placeMatrix]
  rfl

/-- Conjugation by `h` as a map to the stabiliser of the auxiliary direction. -/
def MovesToFront.lowerConjugate : T.group j →ₜ* T.lowerGroup (j + 1) where
  toFun g := ⟨⟨(h * T.inclFour j g * h⁻¹, 1, placedRep g), hh.mem_extendedGroup g⟩, rfl,
    fun a b hab => by
      refine placeMatrix_apply_of_notMem _ (hab.imp (fun ha ⟨i, hi⟩ => ?_) fun hb ⟨i, hi⟩ => ?_)
      · have := congrArg Fin.val hi
        simp only [Fin.val_castLE] at this
        omega
      · have := congrArg Fin.val hi
        simp only [Fin.val_castLE] at this
        omega⟩
  map_one' := Subtype.ext (Subtype.ext (Prod.ext
    (by simp only [map_one, mul_one, mul_inv_cancel]; rfl) (Prod.ext rfl (Subtype.ext
      (by simp [placedRep, placeMatrix_one])))))
  map_mul' a b := Subtype.ext (Subtype.ext (Prod.ext
    (by simp only [map_mul, Subgroup.coe_mul, Prod.fst_mul, mul_assoc, inv_mul_cancel_left])
    (Prod.ext (one_mul 1).symm (Subtype.ext (by
      simp only [placedRep, map_mul, Submonoid.coe_mul, Prod.snd_mul, Subgroup.coe_mul]
      exact placeMatrix_mul (Fin.castLE_injective _) _ _)))))
  continuous_toFun := by
    have := T.isTopologicalGroup (j + 4)
    refine Continuous.subtype_mk (Continuous.subtype_mk (Continuous.prodMk
      ((continuous_const.mul (T.continuous_inclFour j)).mul continuous_const)
      (continuous_const.prodMk (Continuous.subtype_mk ?_ _))) _) _
    have hc : Continuous fun g : T.group j => (T.ρ j g).1 :=
      continuous_subtype_val.comp (T.continuous_ρ j)
    exact ((continuous_const.matrix_mul hc).matrix_mul continuous_const).add continuous_const

theorem MovesToFront.lowerToGroup_lowerConjugate (g : T.group j) :
    T.extendedFst (j + 1) (hh.lowerConjugate g).1 = h * T.inclFour j g * h⁻¹ :=
  rfl

theorem MovesToFront.lowerRep_lowerConjugate (g : T.group j) :
    (T.lowerRep (j + 1) (hh.lowerConjugate g)).1 =
      (T.ρ j g).1.submatrix (Fin.cast (by omega)) (Fin.cast (by omega)) := by
  ext a b
  exact placeMatrix_apply_apply (Fin.castLE_injective _) (T.ρ j g).1 (Fin.cast (by omega) a)
    (Fin.cast (by omega) b)

theorem MovesToFront.bijective_lowerConjugate : Function.Bijective hh.lowerConjugate := by
  refine ⟨fun a b e => T.inclFour_injective j ?_, fun x => ?_⟩
  · have := congrArg (fun y : T.lowerGroup (j + 1) => T.extendedFst (j + 1) y.1) e
    simp only [hh.lowerToGroup_lowerConjugate] at this
    exact mul_left_cancel (mul_right_cancel this)
  · let B : Matrix (Fin (m + 1 + j)) (Fin (m + 1 + j)) ℝ :=
      ((T.extendedHom (j + 1) x.1).2 :
        Matrix (Fin (m + 1 + (j + 1))) (Fin (m + 1 + (j + 1))) ℝ).submatrix
          (Fin.castLE (by omega)) (Fin.castLE (by omega))
    have hx : (T.ρ (j + 4) (T.extendedFst (j + 1) x.1)).1 =
        placeMatrix (Fin.castLE (by omega : m + 1 + j ≤ m + 1 + (j + 4))) B := by
      have h' : SupportedBelow (m + (j + 1)) (T.ρ (j + 1 + 3) (T.extendedFst (j + 1) x.1)).1 := by
        rw [T.ρ_extendedFst, coe_signBlock, x.2.1]
        simpa using supportedBelow_blockDiagThree x.2.2
      refine eq_placeMatrix (Fin.castLE_injective _) B (fun a b => ?_) fun a b hab => ?_
      · show (T.ρ (j + 1 + 3) (T.extendedFst (j + 1) x.1)).1
          (Fin.castAdd 3 (Fin.castLE (by omega : m + 1 + j ≤ m + 1 + (j + 1)) a))
          (Fin.castAdd 3 (Fin.castLE (by omega : m + 1 + j ≤ m + 1 + (j + 1)) b)) = _
        rw [T.ρ_extendedFst, coe_signBlock, blockDiagThree_castAdd_castAdd]
        rfl
      · refine h' a b (hab.imp (fun ha => ?_) fun hb => ?_)
        · by_contra hlt
          exact ha ⟨⟨(a : ℕ), (Nat.lt_of_not_le hlt).trans_eq (by omega)⟩, rfl⟩
        · by_contra hlt
          exact hb ⟨⟨(b : ℕ), (Nat.lt_of_not_le hlt).trans_eq (by omega)⟩, rfl⟩
    have hR := (mem_orthogonalGroup_iff' _ ℝ).1 (T.ρ (j + 4) h).2
    have hRJ : (T.ρ (j + 4) h).1ᵀ *
        embedMatrix (Fin.castLE (by omega : m + 1 + j ≤ m + 1 + (j + 4))) =
          embedMatrix (frontShift j) := by
      rw [← hh.mul_embedMatrix]
      exact (Matrix.mul_assoc _ _ _).symm.trans
        ((congrArg (· * _) hR).trans (Matrix.one_mul _))
    obtain ⟨g, hg⟩ := T.exists_inclFour_eq j (B := B)
      (g := h⁻¹ * T.extendedFst (j + 1) x.1 * h) (by
        rw [map_mul, map_mul, map_inv, Submonoid.coe_mul, Submonoid.coe_mul, hx]
        refine Eq.trans ?_ (mul_placeMatrix_mul (R := (T.ρ (j + 4) h).1ᵀ)
          (by rw [transpose_transpose]; exact hR) hRJ B)
        rw [transpose_transpose]
        rfl)
    refine ⟨g, Subtype.ext (T.extendedFst_injective (j + 1) ?_)⟩
    rw [hh.lowerToGroup_lowerConjugate, hg]
    group

/-- The conjugation has a continuous inverse. -/
theorem MovesToFront.exists_inverse :
    ∃ ψ : T.lowerGroup (j + 1) →ₜ* T.group j,
      (∀ g, ψ (hh.lowerConjugate g) = g) ∧ ∀ x, hh.lowerConjugate (ψ x) = x := by
  have := T.compactSpace j
  have := T.t2Space_extendedGroup (j + 1)
  let e := MulEquiv.ofBijective hh.lowerConjugate.toMonoidHom hh.bijective_lowerConjugate
  have hc := Continuous.continuous_symm_of_equiv_compact_to_t2 (f := e.toEquiv)
    hh.lowerConjugate.continuous_toFun
  exact ⟨⟨e.symm.toMonoidHom, hc⟩, e.symm_apply_apply, e.apply_symm_apply⟩

end Conjugate

namespace ReflectionLift

variable {T} (L : T.ReflectionLift)

include L in
/-- The next element of a compatible choice: the stabilised one times the inverse of a three-cycle
on coordinates that `H_{n+j}` fixes. -/
theorem exists_next {j : ℕ} {h : T.group (j + 4)} (hh : T.MovesToFront j h)
    (hj : Joined (T.ρ (j + 4) h) 1) :
    ∃ h' : T.group (j + 1 + 4), T.MovesToFront (j + 1) h' ∧ Joined (T.ρ (j + 1 + 4) h') 1 ∧
      ∀ g, h' * T.inclFour (j + 1) (T.incl j g) * h'⁻¹ =
        T.incl (j + 4) (h * T.inclFour j g * h⁻¹) := by
  let a : Fin (m + 1 + (j + 2 + 3)) := ⟨0, by omega⟩
  let b : Fin (m + 1 + (j + 2 + 3)) := ⟨1, by omega⟩
  let c : Fin (m + 1 + (j + 2 + 3)) := ⟨4, by omega⟩
  obtain ⟨z, hza, hzo, hzj, hzc⟩ := L.exists_lift_threeCycle (j + 2) (a := a) (b := b) (c := c)
    (by simp [a, b]) (by simp [b, c, Fin.ext_iff]) (by simp [a, c, Fin.ext_iff])
  change T.group (j + 4 + 1) at z
  refine ⟨T.incl (j + 4) h * z⁻¹, fun i => ?_, ?_, fun g => ?_⟩
  · show (T.ρ (j + 4 + 1) _).1 *ᵥ _ = _
    rw [map_mul, Submonoid.coe_mul, ← mulVec_mulVec]
    have hzinv : ∀ u v : Fin (m + 1 + (j + 4 + 1)),
        (T.ρ (j + 4 + 1) z).1 *ᵥ Pi.single u 1 = Pi.single v 1 →
          (T.ρ (j + 4 + 1) z⁻¹).1 *ᵥ Pi.single v 1 = Pi.single u 1 := fun u v e => by
      rw [← e, mulVec_mulVec, ← Submonoid.coe_mul, ← map_mul, inv_mul_cancel, map_one,
        OneMemClass.coe_one, one_mulVec]
    have hincl : ∀ u : Fin (m + 1 + (j + 4)),
        (T.ρ (j + 4 + 1) (T.incl (j + 4) h)).1 *ᵥ Pi.single u.succ 1 =
          Fin.cons (α := fun _ => ℝ) 0 ((T.ρ (j + 4) h).1 *ᵥ Pi.single u 1) := fun u => by
      rw [T.coe_ρ_incl]
      funext r
      induction r using Fin.cases <;> simp
    induction i using Fin.cases with
    | zero =>
      rw [show frontShift (j + 1) 0 = c from rfl, hzinv a c hza, T.coe_ρ_incl]
      funext r
      induction r using Fin.cases <;> simp [a]
    | succ i =>
      rw [show frontShift (j + 1) i.succ = (frontShift j i).succ from rfl,
        hzinv (frontShift j i).succ _ (hzo _
          (Fin.ne_of_val_ne (show (i : ℕ) + 4 + 1 ≠ 0 by omega))
          (Fin.ne_of_val_ne (show (i : ℕ) + 4 + 1 ≠ 1 by omega))
          (Fin.ne_of_val_ne (show (i : ℕ) + 4 + 1 ≠ 4 by omega))),
        hincl, hh i]
      funext r
      induction r using Fin.cases with
      | zero =>
        rw [Fin.cons_zero, Pi.single_apply, if_neg]
        intro e
        exact Nat.succ_ne_zero (i : ℕ) (congrArg Fin.val e).symm
      | succ r =>
        rw [Fin.cons_succ, Pi.single_apply, Pi.single_apply]
        exact if_congr ⟨fun e => Fin.ext (congrArg (· + 1) (congrArg Fin.val e)), fun e =>
          Fin.ext (Nat.add_right_cancel (congrArg Fin.val e))⟩ rfl rfl
  · show Joined (T.ρ (j + 4 + 1) _) 1
    rw [map_mul, map_inv, T.ρ_incl]
    obtain ⟨γ⟩ := hj
    obtain ⟨δ⟩ := hzj
    exact ⟨((γ.map (orthogonalGroup.continuous_succEmbedding _)).mul
      (δ.map continuous_inv)).cast rfl (by simp)⟩
  · show T.incl (j + 4) h * z⁻¹ * T.incl (j + 4) (T.inclFour j g) * (T.incl (j + 4) h * z⁻¹)⁻¹ = _
    have hfix := hzc (T.incl (j + 4) (T.inclFour j g)) fun i hi => by
      show (T.ρ (j + 4 + 1) _).1 *ᵥ _ = _
      rw [T.coe_ρ_incl_eq_placeMatrix, T.coe_ρ_inclFour, placeMatrix_placeMatrix]
      funext r
      rw [mulVec_single_one, col_apply, placeMatrix_apply_of_notMem _ (Or.inr ?_), Pi.single_apply]
      rintro ⟨u, hu⟩
      have := congrArg Fin.val hu
      rcases hi with rfl | rfl | rfl <;> simp [a, b, c, val_frontShift] at this
    rw [map_mul, map_mul, map_inv, _root_.mul_inv_rev, inv_inv]
    have hcomm : z⁻¹ * T.incl (j + 4) (T.inclFour j g) * z = T.incl (j + 4) (T.inclFour j g) := by
      calc _ = z⁻¹ * (T.incl (j + 4) (T.inclFour j g) * z *
            (T.incl (j + 4) (T.inclFour j g))⁻¹) * T.incl (j + 4) (T.inclFour j g) := by group
        _ = _ := by rw [hfix]; group
    calc _ = T.incl (j + 4) h * (z⁻¹ * T.incl (j + 4) (T.inclFour j g) * z) *
          (T.incl (j + 4) h)⁻¹ := by group
      _ = _ := by rw [hcomm]

include L in
/-- Some element of `H_{n+4}` over the component of `1` moves the coordinates of `H_n` to the
first ones. -/
theorem exists_first : ∃ h : T.group 4, T.MovesToFront 0 h ∧ Joined (T.ρ 4 h) 1 := by
  suffices key : ∀ r ≤ m + 1, ∃ h : T.group 4, Joined (T.ρ 4 h) 1 ∧
      ∀ i : Fin (m + 1 + 0), (T.ρ 4 h).1 *ᵥ Pi.single (frontShift 0 i) 1 =
        if (i : ℕ) < r then Pi.single (Fin.castLE (by omega) i) 1
        else Pi.single (frontShift 0 i) 1 by
    obtain ⟨h, hj, hh⟩ := key (m + 1) le_rfl
    exact ⟨h, fun i => (hh i).trans (if_pos (by omega)), hj⟩
  intro r
  induction r with
  | zero => exact fun _ => ⟨1, by rw [map_one], fun i => by
      rw [map_one, OneMemClass.coe_one, one_mulVec, if_neg (Nat.not_lt_zero _)]⟩
  | succ r ih =>
    intro hr
    obtain ⟨h, hj, hh⟩ := ih (by omega)
    let u : Fin (m + 1 + (1 + 3)) := ⟨r + 4, by omega⟩
    let v : Fin (m + 1 + (1 + 3)) := ⟨r, by omega⟩
    have huv : u ≠ v := by simp [u, v, Fin.ext_iff]
    obtain ⟨x, -, hx⟩ := L.exists_lift_quarterTurnIn 1 huv
    change T.group 4 at x
    refine ⟨x * h, ?_, fun i => ?_⟩
    · rw [map_mul]
      obtain ⟨γ⟩ := hj
      obtain ⟨δ⟩ := joined_of_coe_eq_quarterTurnIn huv hx
      exact ⟨(δ.mul γ).cast rfl (one_mul _).symm⟩
    · rw [map_mul, Submonoid.coe_mul, ← mulVec_mulVec, hh i,
        show (T.ρ 4 x).1 = quarterTurnIn u v from hx]
      rcases lt_trichotomy (i : ℕ) r with hlt | heq | hgt
      · rw [if_pos hlt, if_pos (by omega), quarterTurnIn_mulVec_of_ne
          (by simp [u, Fin.ext_iff]; omega) (by simp [v, Fin.ext_iff]; omega)]
      · rw [if_neg (by omega), if_pos (by omega),
          show frontShift 0 i = u from Fin.ext (by simp [u, val_frontShift, heq]),
          quarterTurnIn_mulVec_self huv]
        exact congrArg (fun w => Pi.single w (1 : ℝ)) (Fin.ext (by simp [v, heq]))
      · rw [if_neg (by omega), if_neg (by omega), quarterTurnIn_mulVec_of_ne
          (by simp [u, Fin.ext_iff, val_frontShift]; omega)
          (by simp [v, Fin.ext_iff, val_frontShift]; omega)]

include L in
/-- Every stage has an element that moves its coordinates to the front. -/
theorem exists_movesToFront : ∀ j, ∃ h : T.group (j + 4),
    T.MovesToFront j h ∧ Joined (T.ρ (j + 4) h) 1
  | 0 => L.exists_first
  | j + 1 => by
    obtain ⟨h, hh, hj⟩ := exists_movesToFront j
    obtain ⟨h', hh', hj', -⟩ := L.exists_next hh hj
    exact ⟨h', hh', hj'⟩

end ReflectionLift

end SymmetryType.Stabilization
