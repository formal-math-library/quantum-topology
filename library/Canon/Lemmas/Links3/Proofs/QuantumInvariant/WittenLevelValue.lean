import Canon.Bridge.Proofs.Export.Invariant.LevelValue
import Canon.Bridge.Proofs.QuantumLie.LevelScalar
import Canon.Bridge.Proofs.QuantumLie.TypeA
import Canon.Lemmas.Links3.QuantumInvariant.LevelRank
import Canon.Lemmas.QuantumInvariant.LevelRankOne
import Canon.Lemmas.Tilting.LowRank.CartanData
import Canon.Published3.QuantumInvariant.WittenLevelValue

/-!
# Witten's `SU(n)` invariant: two versions that agree

A proof in the library computes the invariant of a closed oriented 3-manifold for `SU(n)` at the
level `k` from framed links of space (`Canon.ClosedOrientedManifold.IsWittenSUInvariant`), with the
number `𝒟⁻¹` called `Canon.CartanDatum.levelScale`. The official version computes it from closed
braids, for every simple Lie algebra (`Published3.IsWittenLevelValue`), with the rank `𝒟` called
`Published3.levelRank`. For `n ≥ 2` the two agree. For `n ≤ 1` the datum of type `A` has no nodes
and is not simple: the official relation is empty, and the official rank is zero.

## Main results

* `Published3.Links.WittenLevelValue.levelScale_eq`: the number `𝒟⁻¹` is the inverse of the rank.
* `Published3.Links.WittenLevelValue.isWittenSUInvariant_iff`: the invariants have the same values.
-/

open scoped Manifold ContDiff
open QuantumGroup QuantumInvariant QuantumInvariant.IsLinkValue WRT.Lie

noncomputable section

namespace Published3.Links.WittenLevelValue

section ColourValue

variable {I : Type*} [Fintype I] {D : Canon.CartanDatum I} {ζ : ℂˣ} {J : Type*} [Fintype J] {n : ℕ}
  {β : Canon.BraidGroup n} {f : Fin n → J} {Ω : J → Canon.CartanDatum.Colour I ℂ} {x y : ℂ}

/-- A closed braid has one value in given colours. -/
theorem isColourValue_unique (hD : D.IsFiniteType) (hx : D.IsColourValue ζ β f Ω x)
    (hy : D.IsColourValue ζ β f Ω y) : x = y := by
  obtain ⟨-, v, hv, rfl⟩ := hx
  obtain ⟨-, v', hv', rfl⟩ := hy
  exact Finset.sum_congr rfl fun g hg => congrArg _ ((hv g hg).unique hD (hv' g hg))

end ColourValue

section Rank

variable {I : Type} [Fintype I] [DecidableEq I] {C : CartanDatum I}

/-- The square of the rank is the value of the unknot in the colour of the alcove. -/
theorem levelRank_sq_eq_sum (hC : C.IsSimple) (k : ℕ) :
    (levelRank C k : ℂ) ^ 2 = (C.toOther.alcoveColour k).sum fun w a => a *
      C.toOther.weylQuantumDimension (C.toOther.quantumParameter (C.toOther.shiftedLevelRoot k))
        w := by
  obtain ⟨N, ρ, col, w₀, hρ⟩ := exists_isModule_of_isSimple hC k
  have hD := C.isFiniteType_toOther hC.1
  have h := Export.isColourValue_value hρ.1 hρ.2.1 hC.2.2
    (Export.colourMatches_alcoveColour hC hρ.1 hρ.2.2 hρ.1 hρ.2.1 hρ.2.2)
    ([] : List (Fin (1 - 1) × Bool))
  rw [← Export.param_eq_shiftedLevelRoot hC, ← Export.linkValue_eq_value,
    LevelRank.linkValue_nil_one hC k hρ, Canon.BraidGroup.ofWord_nil] at h
  let e : ReshetikhinTuraev.Component ([] : List (Fin (1 - 1) × Bool)) ≃ Unit :=
    ⟨fun _ => (), fun _ => ReshetikhinTuraev.Component.mk _ 0, fun c => by
      obtain ⟨a, rfl⟩ := ReshetikhinTuraev.Component.mk_surjective _ c
      rw [Subsingleton.elim a 0], fun _ => rfl⟩
  exact isColourValue_unique hD (h.rename hD e) (Canon.CartanDatum.isColourValue_unknot hD _ _)

end Rank

open Canon.CartanDatum (levelScale levelColour suLevelRoot suQuantumDimension suTwistValue)

/-- **The number `𝒟⁻¹` of `SU(n)` at a level is the inverse of the rank**, for `n ≥ 2`. -/
theorem levelScale_eq {n : ℕ} (hn : 2 ≤ n) (k : ℕ) :
    levelScale n k = (levelRank (CartanDatum.typeA (n - 1)) k)⁻¹ := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have : NeZero m := ⟨by omega⟩
  have hC := CartanDatum.isSimple_typeA (n := m) (by omega)
  have h := levelRank_sq_eq_sum hC k
  rw [CartanDatum.toOther_typeA, Canon.CartanDatum.alcoveColour_typeA,
    Canon.CartanDatum.shiftedLevelRoot_typeA, levelColour,
    ← Finsupp.sum_finsetSum_index (by simp) (by intros; ring),
    Finset.sum_congr rfl fun a _ => Finsupp.sum_single_index (zero_mul _)] at h
  have h' : (levelRank (CartanDatum.typeA m) k : ℂ) ^ 2 = ((levelScale (m + 1) k : ℝ) : ℂ)⁻¹ ^ 2 :=
    h.trans ((Finset.sum_congr rfl fun a _ => (sq (suQuantumDimension (m + 1) k a)).symm).trans
      Canon.CartanDatum.sum_suQuantumDimension_sq)
  have h0 : 0 ≤ levelScale (m + 1) k := inv_nonneg.2 (Real.sqrt_nonneg _)
  rw [Nat.add_sub_cancel, (sq_eq_sq₀ (LevelRank.levelRank_pos hC k).le (inv_nonneg.2 h0)).1
    (by exact_mod_cast h'), inv_inv]

section Kink

open Canon Canon.CartanDatum

variable {m k : ℕ} [NeZero m]

/-- The values of the unknots framed `1` and `-1` in the colour of a level of `SU(n)` have the
product `𝒟 ^ 2`. -/
theorem sum_twist_mul_sum_twist :
    (∑ a ∈ levelWeights (m + 1) k,
        suTwistValue (m + 1) k a ^ ((1 : ℤˣ) : ℤ) * suQuantumDimension (m + 1) k a ^ 2) *
      ∑ a ∈ levelWeights (m + 1) k,
        suTwistValue (m + 1) k a ^ ((-1 : ℤˣ) : ℤ) * suQuantumDimension (m + 1) k a ^ 2 =
      ((levelScale (m + 1) k : ℝ) : ℂ)⁻¹ ^ 2 := by
  rw [sum_twist_mul_dimension_sq_eq, sum_twist_mul_dimension_sq_eq, Canon.CartanDatum.levelScale_eq]
  set r := k + (m + 1) with hr
  set δ := staircaseWeight (m + 1) with hδ
  set D₀ := levelPairing r δ δ with hD₀
  have hD₀' : D₀ ≠ 0 := levelPairing_staircase_self_ne_zero
  have hconj : (starRingEnd ℂ) D₀ =
      (Equiv.Perm.sign (Fin.revPerm : Equiv.Perm (Fin (m + 1))) : ℂ) * D₀ := by
    rw [hD₀, conj_levelPairing, ← levelPairing_comp_perm, levelPairing_comm,
      levelPairing_comm _ δ (δ ∘ _), ← levelPairing_add_const r (δ ∘ _) δ (-(m : ℤ))]
    congr 1
    funext i
    simp only [hδ, staircaseWeight, Pi.neg_apply, Pi.add_apply, Function.comp_apply,
      Fin.revPerm_apply, Fin.val_rev]
    have := i.isLt
    omega
  set s : ℂ := (Equiv.Perm.sign (Fin.revPerm : Equiv.Perm (Fin (m + 1))) : ℂ) with hs
  have hs2 : s * s = 1 := by
    rw [hs, ← Int.cast_mul, ← Units.val_mul, Int.units_mul_self, Units.val_one, Int.cast_one]
  have hnorm : ((‖D₀‖ : ℝ) : ℂ) ^ 2 = s * D₀ ^ 2 := by
    rw [← Complex.ofReal_pow, ← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, hconj]
    ring
  have he : Complex.exp (Real.pi * Complex.I / 4 * (((1 : ℤˣ) : ℤ) * m : ℤ)) *
      Complex.exp (Real.pi * Complex.I / 4 * (((-1 : ℤˣ) : ℤ) * m : ℤ)) = 1 := by
    rw [← Complex.exp_add, ← mul_add, ← Int.cast_add]
    simp
  have hE : expPiI (-(3 * (((1 : ℤˣ) : ℤ) : ℚ) * tracelessForm δ δ) / r) *
      expPiI (-(3 * (((-1 : ℤˣ) : ℤ) : ℚ) * tracelessForm δ δ) / r) = 1 := by
    rw [← AddChar.map_add_eq_mul, ← add_div]
    simp
  rw [if_pos rfl, if_neg (by decide), Complex.ofReal_div, inv_div, div_pow, hnorm]
  generalize Complex.exp (Real.pi * Complex.I / 4 * (((1 : ℤˣ) : ℤ) * m : ℤ)) = e₁ at he ⊢
  generalize Complex.exp (Real.pi * Complex.I / 4 * (((-1 : ℤˣ) : ℤ) * m : ℤ)) = e₂ at he ⊢
  generalize expPiI (-(3 * (((1 : ℤˣ) : ℤ) : ℚ) * tracelessForm δ δ) / r) = E₁ at hE ⊢
  generalize expPiI (-(3 * (((-1 : ℤˣ) : ℤ) : ℚ) * tracelessForm δ δ) / r) = E₂ at hE ⊢
  have hs0 : s ≠ 0 := left_ne_zero_of_mul_eq_one hs2
  rw [div_mul_div_comm, div_eq_div_iff (mul_ne_zero hD₀' hD₀')
    (mul_ne_zero hs0 (pow_ne_zero 2 hD₀')), Complex.ofReal_mul, Complex.ofReal_pow]
  linear_combination ((√(m + 1 : ℕ) : ℝ) : ℂ) ^ 2 * ((√(r : ℕ) : ℝ) : ℂ) ^ (m * 2) * D₀ ^ 2 *
    (E₁ * E₂ * s ^ 2 * he + s ^ 2 * hE + hs2)

variable {N : ℕ}
  {ρ : Uq (RatFunc ℂ) (ratParam ^ (QuantumGroup.CartanDatum.typeA m).index)
    (RootDatum.rootLattice (QuantumGroup.CartanDatum.typeA m)) →ₐ[RatFunc ℂ]
    Matrix (Fin N) (Fin N) (RatFunc ℂ)}
  {col : Fin N → Fin m → ℤ} {w₀ : List (Fin m)}

/-- The values of the unknots framed `1` and `-1` at a level of `SU(n)`. -/
theorem linkValue_kink (hρ : IsLevelValue.IsModule (QuantumGroup.CartanDatum.typeA m) k ρ col w₀)
    (ε : ℤˣ) :
    IsLevelValue.linkValue (QuantumGroup.CartanDatum.typeA m) k ⊤ ρ col
        (braiding (QuantumGroup.CartanDatum.typeA m) ratParam ρ ρ w₀)
        ([(0, decide (ε = 1))] : List (Fin (2 - 1) × Bool)) =
      ∑ a ∈ levelWeights (m + 1) k,
        suTwistValue (m + 1) k a ^ (ε : ℤ) * suQuantumDimension (m + 1) k a ^ 2 := by
  have hC := QuantumGroup.CartanDatum.isSimple_typeA (n := m) (Nat.pos_of_neZero m)
  have h := Export.isColourValue_value_kink hρ.1 hρ.2.1 hC.2.2
    (Export.colourMatches_alcoveColour hC hρ.1 hρ.2.2 hρ.1 hρ.2.1 hρ.2.2) ε
  rw [← Export.param_eq_shiftedLevelRoot hC, ← Export.linkValue_eq_value,
    QuantumGroup.CartanDatum.toOther_typeA, alcoveColour_typeA, shiftedLevelRoot_typeA] at h
  exact isColourValue_unique TypeA.isFiniteType h (isColourValue_curl_levelColour ε)

end Kink

section Formula

variable {I : Type*} [Fintype I] [DecidableEq I] {C : CartanDatum I} {k N n : ℕ}
  {ρ : Uq (RatFunc ℂ) (ratParam ^ C.index) (RootDatum.rootLattice C) →ₐ[RatFunc ℂ]
    Matrix (Fin N) (Fin N) (RatFunc ℂ)}
  {col : Fin N → I → ℤ} {c : Matrix (Fin N × Fin N) (Fin N × Fin N) (RatFunc ℂ)}

/-- When the values of the unknots framed `1` and `-1` have the product `𝒟 ^ 2`, Witten's
normalisation is `𝒟 ^ (-1 - b)` times the one by the 3-sphere, with `b` the nullity of the linking
matrix. -/
theorem surgeryValue_eq (hC : C.IsSimple)
    (h : IsLevelValue.linkValue C k ⊤ ρ col c ([(0, true)] : List (Fin (2 - 1) × Bool)) *
      IsLevelValue.linkValue C k ⊤ ρ col c ([(0, false)] : List (Fin (2 - 1) × Bool)) =
        (levelRank C k : ℂ) ^ 2) (w : List (Fin (n - 1) × Bool)) {b : ℕ}
    (hb : ((ReshetikhinTuraev.linkingMatrix w).map (Int.cast : ℤ → ℝ)).posInertia +
      ((ReshetikhinTuraev.linkingMatrix w).map (Int.cast : ℤ → ℝ)).negInertia + b =
        Fintype.card (ReshetikhinTuraev.Component w)) :
    IsWittenLevelValue.surgeryValue C k ρ col c w =
      ((levelRank C k)⁻¹ : ℂ) ^ (1 + b) * IsLevelValue.formula C k ⊤ ρ col c w := by
  have hD : (levelRank C k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (LevelRank.levelRank_pos hC k).ne'
  rw [IsWittenLevelValue.surgeryValue, IsLevelValue.formula, ← hb, Matrix.signature]
  generalize IsLevelValue.linkValue C k ⊤ ρ col c ([(0, true)] : List (Fin (2 - 1) × Bool)) = x
    at h
  generalize IsLevelValue.linkValue C k ⊤ ρ col c ([(0, false)] : List (Fin (2 - 1) × Bool)) = y
    at h
  generalize ((ReshetikhinTuraev.linkingMatrix w).map (Int.cast : ℤ → ℝ)).posInertia = p
  generalize ((ReshetikhinTuraev.linkingMatrix w).map (Int.cast : ℤ → ℝ)).negInertia = q
  have hxy : x * y ≠ 0 := h ▸ pow_ne_zero 2 hD
  have hy := right_ne_zero_of_mul hxy
  have hx := left_ne_zero_of_mul hxy
  have hp : x ^ p * y ^ p = ((levelRank C k : ℂ) ^ p) ^ 2 := by rw [← mul_pow, h, pow_right_comm]
  rw [show -((p : ℤ) - q) - ((p + q + b : ℕ) : ℤ) - 1 = -((p + p + (1 + b) : ℕ) : ℤ) by
    push_cast; ring]
  simp only [zpow_sub₀ hy, zpow_neg, zpow_natCast, pow_add, inv_pow]
  field_simp
  linear_combination IsLevelValue.linkValue C k ⊤ ρ col c w * hp

end Formula

/-- **Witten's `SU(n)` invariant of a closed oriented 3-manifold at a level**, for `n ≥ 2`: the
values of the proof's version are those of the official one for the datum of type `A_{n-1}`. -/
theorem isWittenSUInvariant_iff {n : ℕ} (hn : 2 ≤ n) (k : ℕ) (M : BordismB.ClosedOrientedManifold 3)
    (z : ℂ) : M.toOther.IsWittenSUInvariant n k z ↔
      IsWittenLevelValue (CartanDatum.typeA (n - 1)) k M.carrier M.orientation z := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have : NeZero m := ⟨by omega⟩
  have hC := CartanDatum.isSimple_typeA (n := m) (by omega)
  have key : ∀ z, IsWittenLevelValue (CartanDatum.typeA m) k M.carrier M.orientation z →
      M.toOther.IsWittenSUInvariant (m + 1) k z := by
    rintro z ⟨-, N, ρ, col, w₀, l, w, hρ, hs, rfl⟩
    obtain ⟨F, hF, hcomp, hpos, hneg, hy⟩ := Export.exists_isKirbyColourValue_formula hC hρ hs
      (T := M.toOther) ⟨Diffeomorph.refl _ _ _, M.orientation.preserves_diffeomorph_refl⟩
    rw [CartanDatum.toOther_typeA, Canon.CartanDatum.alcoveColour_typeA,
      Canon.CartanDatum.shiftedLevelRoot_typeA] at hy
    convert hF.isWittenSUInvariant hn hy using 1
    have hle : F.sigmaPos + F.sigmaNeg ≤ F.numComponents := by
      rw [hcomp, hpos, hneg]
      exact Matrix.posInertia_add_negInertia_le _
    rw [surgeryValue_eq hC (b := F.numComponents - (F.sigmaPos + F.sigmaNeg)) _ w (by omega),
      Canon.SpatialFramedLink.wittenSUFactor, levelScale_eq hn, Complex.ofReal_inv]
    · rfl
    · have h₁ := linkValue_kink hρ 1
      have h₂ := linkValue_kink hρ (-1)
      have h₃ := sum_twist_mul_sum_twist (m := m) (k := k)
      rw [← h₁, ← h₂, levelScale_eq hn, Complex.ofReal_inv, inv_inv] at h₃
      exact h₃
  refine ⟨fun h => ?_, key z⟩
  have := Canon.ClosedOrientedManifold.IsPresentedBy.connectedSpace h.1.choose_spec.choose_spec.1
  have : ConnectedSpace M.carrier := this
  obtain ⟨N, ρ, col, w₀, l, w, hρ, hs⟩ := Export.exists_isModule_isClosureSurgery hC k M.orientation
  have hw : IsWittenLevelValue (CartanDatum.typeA m) k M.carrier M.orientation _ :=
    ⟨hC, N, ρ, col, w₀, l, w, hρ, hs, rfl⟩
  exact ((M.toOther.existsUnique_isWittenSUInvariant hn k).unique h (key _ hw)) ▸ hw

end Published3.Links.WittenLevelValue

end
