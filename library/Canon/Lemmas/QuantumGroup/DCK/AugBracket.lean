/-
The bracket of the l-centre vanishes at the identity.
-/
import Canon.Lemmas.QuantumGroup.DCK.LCenterCoordinates
import Canon.Lemmas.QuantumGroup.Classical.RootSpaces

/-!
# The bracket of `Z₀` vanishes at the identity

The coordinates `x_r = E_β ^ l`, `y_r = ω (E_β) ^ l` are eigenvectors of the brackets with the
`K_(lν)`, with the root `± β` as eigenvalue; so their brackets vanish at the identity unless the
roots are opposite, where `{E_β ^ l, F_β ^ l}` is a multiple of `K_(lβ) - K_(-lβ)`.

## Main definitions

* `Uq.rootCoordinate`: the coordinates `x_r`, `y_r`.
* `Uq.rootCoordinateWeight`: their roots `β_r`, `-β_r`.

## Main results

* `Uq.bracket_rootCoordinate_torus`: the eigenvalues.
* `Uq.exists_bracket_pos_neg`: `{x_r, y_r} = c (K_(lβ) - K_(-lβ))` with `c ≠ 0`.
* `Uq.aug_lCenterBracket`: the bracket vanishes at the identity.
-/

noncomputable section

open AddMonoidAlgebra LaurentCotangent

namespace QuantumGroup

namespace Uq

universe u v

variable {I : Type u} {k : Type v} [Field k] {C : CartanDatum I} {w : List I}

variable (k w) in
/-- The coordinate of a root and a sign: `x_r` or `y_r`. -/
def rootCoordinate : Fin w.length ⊕ Fin w.length →
    AddMonoidAlgebra k ((Fin w.length → ℕ) × (I →₀ ℤ) × (Fin w.length → ℕ))
  | .inl r => single (0, 0, Pi.single r 1) 1
  | .inr r => single (Pi.single r 1, 0, 0) 1

variable (C w) in
/-- The root of a coordinate. -/
def rootCoordinateWeight : Fin w.length ⊕ Fin w.length → I →₀ ℤ
  | .inl r => C.wordRoot w r
  | .inr r => -C.wordRoot w r

/-- The coordinates of the roots vanish at the identity. -/
theorem aug_rootCoordinate (p : Fin w.length ⊕ Fin w.length) :
    aug k (Fin w.length) I (Fin w.length) (rootCoordinate k w p) = 0 := by
  cases p <;> simp [rootCoordinate, aug_single]

variable (C) in
/-- The root lattice has no nonzero element orthogonal to everything. -/
theorem exists_latticeForm_ne_zero (hw : C.IsLongestWord w) {δ : I →₀ ℤ} (hδ : δ ≠ 0) :
    ∃ ν, C.latticeForm δ ν ≠ 0 := by
  by_contra h
  refine hδ (QuantumGroup.Classical.eq_zero_of_simpleCoroot_eq_zero hw δ fun j => ?_)
  have h1 := not_not.1 fun hne => h ⟨Finsupp.single j 1, hne⟩
  rw [C.latticeForm_single_right, one_mul, mul_eq_zero] at h1
  exact h1.resolve_left (by have := C.d_pos j; omega)

variable [Fintype I] [DecidableEq I] [CharZero k] {ζ : kˣ} {l : ℕ} (hC : C.IsFiniteType)
  (hl : 1 < l) (hodd : Odd l) (hd : ∀ i, l.Coprime (C.d i))
  (hζ : IsPrimitiveRoot (ζ : k) l) (hw : C.IsLongestWord w)
include hC hl hodd hd hζ hw

omit [CharZero k] in
omit hw in
/-- The multiples of `ω (E_β) ^ l` are those of `F_β ^ l`. -/
theorem exists_chevalleySpec_pow_eq_smul (r : Fin w.length) :
    ∃ c : k, c ≠ 0 ∧
      chevalleySpec k C ζ (deConciniKacSpecialization.posRootVector k C ζ w r) ^ l =
        c • deConciniKacSpecialization.negRootVector k C ζ w r ^ l := by
  obtain ⟨c, hc, e⟩ := exists_negRootVector_eq_smul hC
    (isGoodValue_of_isPrimitiveRoot hC hl hodd hd hζ) w r
  exact ⟨(c ^ l)⁻¹, inv_ne_zero (pow_ne_zero l hc),
    by rw [e, smul_pow, inv_smul_smul₀ (pow_ne_zero l hc)]⟩

/-- **The coordinates of the roots are eigenvectors of the brackets with the torus.** -/
theorem bracket_rootCoordinate_torus (p : Fin w.length ⊕ Fin w.length) (ν : I →₀ ℤ) :
    (lCenterBracket hC hl hodd hd hζ hw).bracket (rootCoordinate k w p) (single (0, ν, 0) 1) =
      (-(((l : ℤ) * l * C.latticeForm (rootCoordinateWeight C w p) ν : ℤ) : k) *
          ((ζ⁻¹ : kˣ) : k)) •
        (rootCoordinate k w p * single (0, ν, 0) 1) := by
  refine (lCenterEquiv hC hl hodd hd hζ hw).injective (Subtype.ext ?_)
  rw [coe_lCenterEquiv_bracket, map_smul, map_mul, Subalgebra.coe_smul, Subalgebra.coe_mul,
    coe_lCenterEquiv_torus]
  rcases p with r | r <;> simp only [rootCoordinate, rootCoordinateWeight]
  · rw [coe_lCenterEquiv_pos]
    exact (centreBracket_rootVector_pow_K hC hl hodd hd hζ w r ν).1
  · obtain ⟨c, -, e⟩ := exists_chevalleySpec_pow_eq_smul hC hl hodd hd hζ r
    rw [coe_lCenterEquiv_neg, e, centreBracket_smul_left _
      (lCenter_le_center hC hl hodd hd hζ w (rootVector_pow_mem_lCenter_self w r).2)
      (lCenter_le_center hC hl hodd hd hζ w (K_smul_mem_lCenter
        (isGoodValue_of_isPrimitiveRoot hC hl hodd hd hζ) w ν)),
      (centreBracket_rootVector_pow_K hC hl hodd hd hζ w r ν).2, map_neg, AddMonoidHom.neg_apply,
      mul_neg, Int.cast_neg, neg_neg, smul_mul_assoc, smul_comm]

/-- The torus coordinates commute. -/
theorem bracket_torus_torus (μ ν : I →₀ ℤ) :
    (lCenterBracket hC hl hodd hd hζ hw).bracket (single (0, μ, 0) 1) (single (0, ν, 0) 1) = 0 := by
  refine (lCenterEquiv hC hl hodd hd hζ hw).injective (Subtype.ext ?_)
  rw [coe_lCenterEquiv_bracket, coe_lCenterEquiv_torus, coe_lCenterEquiv_torus, map_zero,
    ZeroMemClass.coe_zero, centreBracket_K_K hC hl hodd hd hζ]

/-- **`{x_r, y_r}` is a multiple of `K_(lβ) - K_(-lβ)`.** -/
theorem exists_bracket_pos_neg (r : Fin w.length) :
    ∃ c : k, c ≠ 0 ∧
      (lCenterBracket hC hl hodd hd hζ hw).bracket (rootCoordinate k w (.inl r))
          (rootCoordinate k w (.inr r)) =
        c • (single (0, C.wordRoot w r, 0) 1 - single (0, -C.wordRoot w r, 0) 1) := by
  obtain ⟨c, hc0, hc⟩ :=
    exists_centreBracket_posRootVector_negRootVector hC hl hodd hd hζ (w := w) r
  obtain ⟨c', hc0', e⟩ := exists_chevalleySpec_pow_eq_smul hC hl hodd hd hζ r
  refine ⟨c' * c, mul_ne_zero hc0' hc0,
    (lCenterEquiv hC hl hodd hd hζ hw).injective (Subtype.ext ?_)⟩
  have hpos := lCenter_le_center hC hl hodd hd hζ w
    (rootVector_pow_mem_lCenter_self (k := k) (C := C) (ζ := ζ) (l := l) w r).1
  have hneg := lCenter_le_center hC hl hodd hd hζ w
    (rootVector_pow_mem_lCenter_self (k := k) (C := C) (ζ := ζ) (l := l) w r).2
  simp only [rootCoordinate]
  rw [coe_lCenterEquiv_bracket, coe_lCenterEquiv_pos, coe_lCenterEquiv_neg, e,
    centreBracket_swap (Subalgebra.smul_mem _ hneg c') hpos, centreBracket_smul_left _ hneg hpos,
    centreBracket_swap hpos hneg, smul_neg, neg_neg, hc, map_smul, map_sub,
    Subalgebra.coe_smul, Subalgebra.coe_sub, coe_lCenterEquiv_torus, coe_lCenterEquiv_torus,
    smul_smul]

/-- The linear map `f ↦ {f, g} (1)` is a derivation at the identity. -/
theorem aug_bracket_mul (f f' g :
      AddMonoidAlgebra k ((Fin w.length → ℕ) × (I →₀ ℤ) × (Fin w.length → ℕ))) :
    aug k (Fin w.length) I (Fin w.length)
        ((lCenterBracket hC hl hodd hd hζ hw).bracket g (f * f')) =
      aug k (Fin w.length) I (Fin w.length) f • aug k (Fin w.length) I (Fin w.length)
          ((lCenterBracket hC hl hodd hd hζ hw).bracket g f') +
        aug k (Fin w.length) I (Fin w.length) f' • aug k (Fin w.length) I (Fin w.length)
          ((lCenterBracket hC hl hodd hd hζ hw).bracket g f) := by
  rw [PoissonAlgebra.leibniz, map_add, map_mul, map_mul, smul_eq_mul, smul_eq_mul]
  ring

/-- **The bracket of `Z₀` vanishes at the identity.** -/
theorem aug_lCenterBracket (f g :
      AddMonoidAlgebra k ((Fin w.length → ℕ) × (I →₀ ℤ) × (Fin w.length → ℕ))) :
    aug k (Fin w.length) I (Fin w.length)
      ((lCenterBracket hC hl hodd hd hζ hw).bracket f g) = 0 := by
  set P := lCenterBracket hC hl hodd hd hζ hw with hP
  set ε := aug k (Fin w.length) I (Fin w.length) with hε
  have hswap := fun f g => bracket_swap P f g
  have hz : ∀ ν g, ε (P.bracket (single (0, ν, 0) 1) g) = 0 := fun ν g => by
    refine eq_zero_of_coordinates (ε.toLinearMap ∘ₗ P.bracket (single (0, ν, 0) 1))
      (fun a b => aug_bracket_mul hC hl hodd hd hζ hw a b _) (fun r => ?_) (fun i => ?_)
      (fun r => ?_) g
    · show ε (P.bracket _ (rootCoordinate k w (.inr r))) = 0
      rw [hswap, bracket_rootCoordinate_torus hC hl hodd hd hζ hw, map_neg, map_smul, map_mul,
        aug_rootCoordinate, zero_mul, smul_zero, neg_zero]
    · show ε (P.bracket _ _) = 0
      rw [bracket_torus_torus hC hl hodd hd hζ hw, map_zero]
    · show ε (P.bracket _ (rootCoordinate k w (.inl r))) = 0
      rw [hswap, bracket_rootCoordinate_torus hC hl hodd hd hζ hw, map_neg, map_smul, map_mul,
        aug_rootCoordinate, zero_mul, smul_zero, neg_zero]
  have hpq : ∀ p q, ε (P.bracket (rootCoordinate k w p) (rootCoordinate k w q)) = 0 := by
    intro p q
    by_cases hwt : rootCoordinateWeight C w p + rootCoordinateWeight C w q = 0
    · have hdiag : ∀ r, ε (P.bracket (rootCoordinate k w (.inl r))
          (rootCoordinate k w (.inr r))) = 0 := fun r => by
        obtain ⟨c, -, e⟩ := exists_bracket_pos_neg hC hl hodd hd hζ hw r
        rw [e, map_smul, map_sub, hε, aug_single, aug_single, if_pos ⟨rfl, rfl⟩, sub_self,
          smul_zero]
      have hne : ∀ r s, C.wordRoot w r + C.wordRoot w s ≠ 0 := fun r s h => by
        refine C.wordRoot_ne_zero w r (le_antisymm ?_ (hw.1.wordRoot_nonneg C r))
        rw [eq_neg_of_add_eq_zero_left h]
        exact neg_nonpos.2 (hw.1.wordRoot_nonneg C s)
      rcases p with r | r <;> rcases q with s | s <;> simp only [rootCoordinateWeight] at hwt
      · exact absurd hwt (hne r s)
      · rw [add_neg_eq_zero] at hwt
        obtain rfl := hw.1.wordRoot_injective C hwt
        exact hdiag r
      · rw [neg_add_eq_zero] at hwt
        obtain rfl := hw.1.wordRoot_injective C hwt
        rw [hswap, map_neg, hdiag, neg_zero]
      · exact absurd (by rw [← neg_add, neg_eq_zero] at hwt; exact hwt) (hne r s)
    · obtain ⟨ν, hν⟩ := exists_latticeForm_ne_zero C hw hwt
      -- the Jacobi identity with `K_(lν)`
      set z := (single ((0 : Fin w.length → ℕ), ν, (0 : Fin w.length → ℕ)) (1 : k))
      have hz1 : ε z = 1 := by rw [hε, aug_single, if_pos ⟨rfl, rfl⟩]
      have he : ∀ x y, ε (P.bracket (rootCoordinate k w x) (rootCoordinate k w y * z)) =
          ε (P.bracket (rootCoordinate k w x) (rootCoordinate k w y)) := fun x y => by
        rw [P.leibniz, map_add, map_mul, map_mul, hz1, hε, aug_rootCoordinate, zero_mul, mul_one,
          add_zero]
      have hj := congrArg ε (P.jacobi (rootCoordinate k w p) (rootCoordinate k w q) z)
      rw [bracket_rootCoordinate_torus hC hl hodd hd hζ hw q,
        bracket_rootCoordinate_torus hC hl hodd hd hζ hw p, map_smul, map_smul, map_add, map_smul,
        map_smul, he, he, hswap z, map_neg, hz, neg_zero, zero_add,
        hswap (rootCoordinate k w p) (rootCoordinate k w q), map_neg, smul_eq_mul, smul_eq_mul]
        at hj
      have key : ((C.latticeForm (rootCoordinateWeight C w p + rootCoordinateWeight C w q) ν : ℤ) :
          k) * (((l : ℤ) * l : ℤ) : k) * ((ζ⁻¹ : kˣ) : k) *
            ε (P.bracket (rootCoordinate k w p) (rootCoordinate k w q)) = 0 := by
        rw [map_add, AddMonoidHom.add_apply]
        push_cast at hj ⊢
        linear_combination -hj
      refine (mul_eq_zero.1 key).resolve_left (mul_ne_zero (mul_ne_zero ?_ ?_) (Units.ne_zero _))
      · exact Int.cast_ne_zero.2 hν
      · exact Int.cast_ne_zero.2 (by positivity)
  have hroot : ∀ p g, ε (P.bracket (rootCoordinate k w p) g) = 0 := fun p g => by
    refine eq_zero_of_coordinates (ε.toLinearMap ∘ₗ P.bracket (rootCoordinate k w p))
      (fun a b => aug_bracket_mul hC hl hodd hd hζ hw a b _) (fun r => hpq p (.inr r))
      (fun i => ?_) (fun r => hpq p (.inl r)) g
    show ε (P.bracket _ _) = 0
    rw [hswap, map_neg, hz, neg_zero]
  refine eq_zero_of_coordinates (ε.toLinearMap ∘ₗ P.bracket f)
    (fun a b => aug_bracket_mul hC hl hodd hd hζ hw a b _) (fun r => ?_) (fun i => ?_)
    (fun r => ?_) g
  · show ε (P.bracket f (rootCoordinate k w (.inr r))) = 0
    rw [hswap, map_neg, hroot, neg_zero]
  · show ε (P.bracket f _) = 0
    rw [hswap, map_neg, hz, neg_zero]
  · show ε (P.bracket f (rootCoordinate k w (.inl r))) = 0
    rw [hswap, map_neg, hroot, neg_zero]

end Uq

end QuantumGroup
