/-
The chain of a prefix, a loop and a joining curve.
-/
import Canon.Lyubashenko.Proofs.MappingClass.Induction

/-!
# The chain relation at a handle

The fourth power of the chain made of a prefix, the loop along the last handle and the next joining
curve is the next prefix times the curve that the product there and back through the next loop
makes of it. It is carried from the chain with a meridian by the half twist of the block.

## Main results

* `Lyubashenko.MappingClass.HandleData.IsHandleTwists.chain_side`
-/

namespace Lyubashenko.MappingClass.HandleData

variable {G : Type*} [Group G] {T : HandleData G} {g : ℕ}

/-- The mover of the next prefix to the other circle of the chain at the handle `m`. -/
def sideMover (T : HandleData G) (m : ℕ) : G :=
  T.b (m + 1) * (T.a m * (T.b m * (T.e m * T.e m) * T.b m) * T.a m) * T.b (m + 1)

namespace IsHandleTwists

variable (h : T.IsHandleTwists g)
include h

omit h in
/-- The other side commutes with what the joining curve, the block and the prefixes commute
with. -/
theorem skipSide_commute {m : ℕ} {x : G} (ha : Commute x (T.a m))
    (hz : Commute x (T.z m)) (he : Commute x (T.e m)) (hd : Commute x (T.d m))
    (hd' : Commute x (T.d (m + 1))) (he' : Commute x (T.e (m + 1))) :
    Commute x (T.skipSide m) :=
  (ha.inv_right.mul_right hz.inv_right).mul_right ((he.mul_right hd).mul_right
    (hd'.mul_right he'))

/-- A meridian and the other side commute. -/
theorem d_skipSide {m : ℕ} (hm : 1 ≤ m) (hm' : m < g) : Commute (T.d m) (T.skipSide m) :=
  skipSide_commute (h.d_a hm (by omega) hm hm') (h.d_z hm (by omega) (by omega))
    (h.d_e hm (by omega) hm (by omega)) (Commute.refl _)
    (h.d_d hm (by omega) (by omega) (by omega)) (h.d_e hm (by omega) (by omega) (by omega))

/-- The next prefix and the other side commute. -/
theorem e_succ_skipSide {m : ℕ} (hm : 1 ≤ m) (hm' : m < g) :
    Commute (T.e (m + 1)) (T.skipSide m) :=
  skipSide_commute (h.e_a (by omega) (by omega) hm hm')
    (h.e_z (by omega) (by omega) (by omega)) (h.e_e (by omega) (by omega) hm (by omega))
    (h.d_e hm (by omega) (by omega) (by omega)).symm
    (h.d_e (by omega) (by omega) (by omega) (by omega)).symm (Commute.refl _)

/-- **The chain at a handle**, with the other circle named by a word. -/
theorem chain_side {m : ℕ} (hm : 1 ≤ m) (hm' : m < g) :
    (T.e m * T.b m * T.a m) ^ 4 =
      T.e (m + 1) * (T.sideMover m * T.e (m + 1) * (T.sideMover m)⁻¹) := by
  have hd := h.d_braid hm hm'.le
  obtain ⟨hsd, -, hsq, hsb⟩ := h.swap hm hm'.le
  obtain ⟨hγb, hγd, hγL, hγe⟩ := h.γ_commute hm hm'
  have hRd := h.d_skipSide hm hm'
  have hRe := h.e_succ_skipSide hm hm'
  have hLd : Commute (T.d m * T.d m) (T.zL m) :=
    (h.d_zL hm hm'.le).mul_left (h.d_zL hm hm'.le)
  have hbe : Commute (T.b m) (T.e (m + 1)) :=
    h.b_e hm hm'.le (by omega) (by omega) (by omega)
  have hde : Commute (T.d m) (T.e (m + 1)) := h.d_e hm hm'.le (by omega) (by omega)
  have hde2 : Commute (T.d m * T.d m) (T.e (m + 1)) := hde.mul_left hde
  -- the chain with a meridian
  set M := T.b m * (T.d m * T.d m) * T.b m with hM
  have hMR : M * T.skipSide m = T.flipSkip m * M := by
    refine move (h.skipSide_braid hm hm') (h.flipSkip_braid hm hm') (hRd.mul_left hRd) ?_
    rw [flipSkip, show ((T.skipSide m)⁻¹ * (T.zL m)⁻¹ * (T.d m * T.d m) *
        (T.γ m * T.e (m + 1)))⁻¹ * (T.skipSide m)⁻¹ * (T.d m * T.d m) =
        (T.γ m * T.e (m + 1))⁻¹ * ((T.d m * T.d m)⁻¹ * T.zL m * (T.d m * T.d m)) by group,
      mul_assoc _ (T.zL m), ← hLd.eq, inv_mul_cancel_left]
    exact (hγb.mul_left hbe.symm).inv_left.mul_left (h.b_zL hm hm'.le hm hm'.le).symm
  have key : T.skipSide m * T.flipSkip m =
      (T.zL m)⁻¹ * (T.d m * T.d m) * (T.γ m * T.e (m + 1)) := by rw [flipSkip]; group
  have hMgen : ∀ {x}, Commute (T.b m) x → Commute (T.d m * T.d m) x → Commute M x :=
    fun hb hd => (hb.mul_left hd).mul_left hb
  have hMe : Commute M (T.e (m + 1)) := hMgen hbe hde2
  have hMkey : Commute M ((T.zL m)⁻¹ * (T.d m * T.d m)) :=
    (hMgen (h.b_zL hm hm'.le hm hm'.le) hLd).inv_right.mul_right
      ((commute_thereBack hd).mul_right (commute_thereBack hd))
  have hchain : (T.d m * T.b m * T.skipSide m) ^ 4 = T.γ m * T.e (m + 1) := by
    rw [chain_three hd (h.skipSide_braid hm hm').symm hRd hMR, key, h.pow_six hm hm'.le,
      show T.zL m * (T.d m * T.d m)⁻¹ * ((T.zL m)⁻¹ * (T.d m * T.d m) *
        (T.γ m * T.e (m + 1))) = T.zL m * ((T.d m * T.d m)⁻¹ * (T.zL m)⁻¹) *
          (T.d m * T.d m) * (T.γ m * T.e (m + 1)) by group, hLd.inv_inv.eq]
    · group
    · rw [key]
      exact hMkey.mul_right ((hMgen hγb.symm (hγd.symm.mul_left hγd.symm)).mul_right hMe)
  -- the other circle of that chain
  have hmove : T.b (m + 1) * (T.skipSide m * M * T.skipSide m) * T.b (m + 1) * T.e (m + 1) =
      T.γ m * (T.b (m + 1) * (T.skipSide m * M * T.skipSide m) * T.b (m + 1)) := by
    refine move (h.e_braid (by omega) (by omega)) (h.γ_braid hm hm')
      ((hRe.symm.mul_left hMe).mul_left hRe.symm) ?_
    have hc : Commute ((T.zL m)⁻¹ * (T.d m * T.d m)) (T.γ m * T.e (m + 1)) :=
      (hγL.symm.mul_right (h.e_zL hm hm').symm).inv_left.mul_left
        ((hγd.symm.mul_left hγd.symm).mul_right hde2)
    have hb : Commute (T.b (m + 1)) M :=
      ((h.b_b (by omega) (by omega) hm hm'.le (by omega)).mul_right
        ((h.b_d (by omega) (by omega) hm hm'.le (by omega)).mul_right
          (h.b_d (by omega) (by omega) hm hm'.le (by omega)))).mul_right
        (h.b_b (by omega) (by omega) hm hm'.le (by omega))
    rw [mul_assoc (T.skipSide m) M, hMR, ← mul_assoc (T.skipSide m), key, hc.eq,
      ← mul_inv_rev, ← hγe.eq, ← mul_assoc, inv_mul_cancel_left]
    exact ((((h.b_zL (by omega) (by omega) hm hm'.le).inv_right.mul_right
      ((h.b_d (by omega) (by omega) hm hm'.le (by omega)).mul_right
        (h.b_d (by omega) (by omega) hm hm'.le (by omega))))).mul_right hb).symm
  -- carried by the half twist
  set Ψ := (T.z m)⁻¹ * T.blockHalf m with hΨ
  have hz : Commute (T.blockHalf m) (T.z m) := by
    rw [← hsq]; exact (Commute.refl _).mul_right (Commute.refl _)
  have hJd : T.blockHalf m * T.d m = T.e m * T.blockHalf m := by
    rw [blockHalf, mul_assoc, ((h.d_e hm hm'.le hm hm'.le).symm.mul_left (Commute.refl _)).eq,
      ← mul_assoc, hsd, mul_assoc]
  have hJa : T.blockHalf m * T.a m = T.skipSide m * T.blockHalf m := by
    rw [blockHalf, mul_assoc, ((h.e_a hm hm'.le hm hm').mul_left (h.d_a hm hm'.le hm hm')).eq,
      ← mul_assoc, h.thereBack_mul_a hm hm', mul_assoc]
  have hJR : T.blockHalf m * T.skipSide m = T.z m * T.a m * (T.z m)⁻¹ * T.blockHalf m := by
    rw [← hsq, show T.skipSide m = T.blockHalf m * T.a m * (T.blockHalf m)⁻¹ from
      (conj_eq_of_mul_eq hJa).symm]
    group
  have fd : Ψ * T.d m * Ψ⁻¹ = T.e m := by
    refine conj_eq_of_mul_eq ?_
    rw [hΨ, mul_assoc, hJd, ← mul_assoc, ← (h.e_z hm hm'.le hm'.le).inv_right.eq, mul_assoc]
  have fR : Ψ * T.skipSide m * Ψ⁻¹ = T.a m := by
    refine conj_eq_of_mul_eq ?_
    rw [hΨ, mul_assoc, hJR]; group
  have fix : ∀ {x}, Commute (T.z m) x → Commute (T.blockHalf m) x → Ψ * x * Ψ⁻¹ = x :=
    fun hx hx' => conj_eq_self (hx.inv_left.mul_left hx')
  have fb : Ψ * T.b m * Ψ⁻¹ = T.b m := fix (h.b_z hm hm'.le hm'.le).symm hsb
  have fe : Ψ * T.e (m + 1) * Ψ⁻¹ = T.e (m + 1) :=
    fix (h.e_z (by omega) (by omega) hm'.le).symm
      ((h.thereBack_e hm (by omega) (by omega)).mul_left
        ((h.e_e hm hm'.le (by omega) (by omega)).mul_left hde))
  have fb' : Ψ * T.b (m + 1) * Ψ⁻¹ = T.b (m + 1) :=
    fix (h.b_z (by omega) (by omega) hm'.le).symm
      ((h.thereBack_b hm (by omega) (by omega)).mul_left
        ((h.b_e (by omega) (by omega) hm hm'.le (by omega)).symm.mul_left
          (h.b_d (by omega) (by omega) hm hm'.le (by omega)).symm))
  let f := (MulAut.conj Ψ).toMonoidHom
  have ed : f (T.d m) = T.e m := fd
  have eR : f (T.skipSide m) = T.a m := fR
  have eb : f (T.b m) = T.b m := fb
  have ee : f (T.e (m + 1)) = T.e (m + 1) := fe
  have eb' : f (T.b (m + 1)) = T.b (m + 1) := fb'
  have hc' := congrArg f hchain
  have hm'' := congrArg f hmove
  simp only [hM, map_mul, map_pow, ed, eR, eb, ee, eb'] at hc' hm''
  rw [← sideMover] at hm''
  rw [hc', conj_eq_of_mul_eq hm'', ← ee, (hγe.map f).eq]

end IsHandleTwists

end Lyubashenko.MappingClass.HandleData
