import Canon.Lemmas.Soergel.Rasmussen.Balanced
import Canon.Lemmas.Soergel.Rasmussen.ChainShear

/-!
# Grading shifts and the bigraded filtered complex

The Koszul chains of a grading shift `M.shift a b` of a complex of graded bimodules are those of
`M`, with the same Koszul differential and the same exterior multiplication by the operators
`π_i`; the differential of the shift is `(-1)^b` times that of `M`. So the identity of the
chains, composed with the sign twist when `b` is odd, is a homogeneous chain map of degree
`(0, -a, -b)` that commutes with the two operators of the deformed Koszul complex, and it is
invertible. Hence the bigraded filtered complex of `M.shift a b` is that of `M` with the
degrees shifted, up to the equivalence `E2Equiv`.

* `Soergel.BimoduleComplex.shiftOutHom`, `shiftInHom`: the identity of the chains, between the
  Koszul complexes of a complex and of its shift.
* `Soergel.BimoduleComplex.e2Equiv_rasBFC_shift`: the bigraded filtered complex of a shift.
-/

noncomputable section

open KhovanovRozansky.Rasmussen

namespace Soergel

namespace BimoduleComplex

variable {k : Type} [CommRing k] {n : ℕ} (M : BimoduleComplex k n) (a b : ℤ)

/-- The identity of the chains, as a homogeneous chain map from the Koszul complex of the shift
`M.shift a b` to that of `M`, of degree `(0, -a, -b)`. -/
def shiftOutHom : ChainHom (M.shift a b) M 0 (-a) (-b) where
  toFun := LinearMap.id
  mem i p c f hf := by
    rw [mem_koszulChains] at hf ⊢
    rw [add_zero, ← sub_eq_add_neg, ← sub_eq_add_neg]
    exact hf
  comm _ := rfl

/-- The identity of the chains, as a homogeneous chain map from the Koszul complex of `M` to
that of the shift `M.shift a b`, of degree `(0, a, b)`. -/
def shiftInHom : ChainHom M (M.shift a b) 0 a b where
  toFun := LinearMap.id
  mem i p c f hf := by
    rw [mem_koszulChains] at hf ⊢
    rw [add_zero]
    intro I
    refine ⟨fun hI => ?_, (hf I).2⟩
    show f I ∈ M.piece (p + a - a) (c + b - b)
    rw [add_sub_cancel_right, add_sub_cancel_right]
    exact (hf I).1 hI
  comm _ := rfl

/-- The differential of the shift is `(-1)^b` times the differential of the complex, on
chains. -/
theorem shiftOutHom_vert (f : Finset (Fin n) → (M.shift a b).carrier) :
    (M.shiftOutHom a b).toFun ((M.shift a b).vert f) =
      ((b.negOnePow : ℤ) : k) • M.vert ((M.shiftOutHom a b).toFun f) :=
  rfl

/-- The signed differential of the shift is `(-1)^b` times that of the complex. -/
theorem shiftOutHom_vertSigned (f : Finset (Fin n) → (M.shift a b).carrier) :
    (M.shiftOutHom a b).toFun ((M.shift a b).vertSigned f) =
      ((b.negOnePow : ℤ) : k) • M.vertSigned ((M.shiftOutHom a b).toFun f) := by
  funext I
  have h1 : (M.shiftOutHom a b).toFun ((M.shift a b).vertSigned f) I =
      ((-1 : ℤ) ^ I.card) • (((b.negOnePow : ℤ) : k) • M.d (f I)) :=
    (M.shift a b).vertSigned_apply f I
  have h2 : M.vertSigned ((M.shiftOutHom a b).toFun f) I = ((-1 : ℤ) ^ I.card) • M.d (f I) :=
    M.vertSigned_apply _ I
  rw [h1, Pi.smul_apply, h2, smul_comm]

/-- The exterior multiplication by the operators `π_i` of the shift is that of the complex. -/
theorem shiftOutHom_dMinus (N : ℕ) (f : Finset (Fin n) → (M.shift a b).carrier) :
    (M.shiftOutHom a b).toFun ((M.shift a b).dMinus N f) =
      M.dMinus N ((M.shiftOutHom a b).toFun f) :=
  rfl

/-- The identity of the chains, from the shift to the complex, induces isomorphisms on triply
graded homology. -/
theorem shiftOutHom_isTripleIso : (M.shiftOutHom a b).IsTripleIso := by
  refine (M.shiftOutHom a b).isTripleIso_of_inverse (M.shiftInHom a b) (add_zero 0)
    (neg_add_cancel a) (neg_add_cancel b)
    (Units.map (Int.castRingHom k : ℤ →* k) b.negOnePow) (fun g => ?_) (fun _ => rfl)
    fun _ => rfl
  show M.vert g = ((b.negOnePow : ℤ) : k) • (((b.negOnePow : ℤ) : k) • M.vert g)
  rw [smul_smul, ← Int.cast_mul, ← Units.val_mul, Int.units_mul_self, Units.val_one,
    Int.cast_one, one_smul]

/-- **Grading shifts.** The bigraded filtered complex of the shift `M.shift a b` of a balanced
complex is equivalent to that of `M` with the degrees shifted: the homological shift `b` moves
the first degree and the internal shift `a` the second one. -/
theorem e2Equiv_rasBFC_shift (N : ℕ) (hM : M.IsBalanced N) (t₀ u₀ q₀ : ℤ) :
    BFC.E2Equiv ((M.shift a b).rasBFC N (hM.shift a b) t₀ u₀ q₀)
      (M.rasBFC N hM (t₀ - b) (u₀ - a) q₀) := by
  rcases Int.even_or_odd b with hb | hb
  · -- an even shift does not change the differential: the identity of the chains
    have hsign : ((b.negOnePow : ℤ) : k) = 1 := by
      rw [Int.negOnePow_even b hb, Units.val_one, Int.cast_one]
    have h := (M.shiftOutHom a b).e2Equiv_rasBFC N (hM.shift a b) hM
      (M.shiftOutHom_dMinus a b N)
      (fun f => by rw [shiftOutHom_vertSigned, hsign, one_smul])
      (M.shiftOutHom_isTripleIso a b) t₀ u₀ q₀
    have e1 : t₀ + -b + 0 = t₀ - b := by ring
    have e2 : u₀ + -a - 2 * (N : ℤ) * 0 = u₀ - a := by ring
    have e3 : q₀ + 2 * 0 = q₀ := by ring
    rwa [e1, e2, e3] at h
  · -- an odd shift changes the sign of the differential: the sign twist
    have hsign : ((b.negOnePow : ℤ) : k) = -1 := by
      rw [Int.negOnePow_odd b hb, Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one]
    have hiso : (M.signHom.comp (M.shiftOutHom a b)).IsTripleIso :=
      M.signHom_isTripleIso.comp (M.shiftOutHom_isTripleIso a b) (-1) (-1)
        (fun f => by
          rw [shiftOutHom_vert, hsign, Units.val_neg, Units.val_one])
        (fun f => by
          rw [signHom_vert, Units.val_neg, Units.val_one, neg_smul, one_smul])
    have h := (M.signHom.comp (M.shiftOutHom a b)).e2Equiv_rasBFC N (hM.shift a b) hM
      (fun f => by
        show M.signHom.toFun ((M.shiftOutHom a b).toFun ((M.shift a b).dMinus N f)) =
          M.dMinus N (M.signHom.toFun ((M.shiftOutHom a b).toFun f))
        rw [shiftOutHom_dMinus, signHom_dMinus])
      (fun f => by
        show M.signHom.toFun ((M.shiftOutHom a b).toFun ((M.shift a b).vertSigned f)) =
          M.vertSigned (M.signHom.toFun ((M.shiftOutHom a b).toFun f))
        rw [shiftOutHom_vertSigned, hsign, neg_smul, one_smul, map_neg, signHom_vertSigned,
          neg_neg])
      hiso t₀ u₀ q₀
    have e1 : t₀ + (-b + 0) + (0 + 0) = t₀ - b := by ring
    have e2 : u₀ + (-a + 0) - 2 * (N : ℤ) * (0 + 0) = u₀ - a := by ring
    have e3 : q₀ + 2 * (0 + 0) = q₀ := by ring
    rwa [e1, e2, e3] at h

end BimoduleComplex

end Soergel
