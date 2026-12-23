/-
Homomorphisms on the germs of functions on a torus that are translations on the class functions.
-/
import Canon.Lemmas.StatementNotions.GenusOne.TorusOrbits
import Mathlib.RingTheory.AdicCompletion.Basic

/-!
# A twist of the germs at a point of a torus

A finite group `W` acts on a torus, and an element `v` of `W` fixes the image of the point `s` in a
quotient of the torus by finitely many points that `W` fixes.  So `v` acts on the germs at `s` that
the stabiliser of `s` fixes, and on the expansions of `W`-invariant functions it is a translation.
A map that is this translation on these expansions is the action of `v`.

## Main results

* `StatementNotions.GenusOne.smul_mem_stableGerms`
* `StatementNotions.GenusOne.apply_eq_of_forall_expandInvariants`
-/

noncomputable section

open AddMonoidAlgebra Multiplicative IsLocalRing

namespace StatementNotions.GenusOne

variable {k M : Type*} [Field k] [AddCommGroup M] {W : Subgroup (M ≃ₗ[ℤ] M)} {L : AddSubgroup M}
  {s : Multiplicative M →* kˣ} {v : M ≃ₗ[ℤ] M}

/-- The group fixes the quotient of the point and its image. -/
private theorem movePoint_div (hW : ∀ w ∈ W, ∀ x, w x - x ∈ L) (hv : v ∈ W)
    (hvs : ∀ x ∈ L, s (ofAdd (v x)) = s (ofAdd x)) {w : M ≃ₗ[ℤ] M} (hw : w ∈ W) :
    movePoint w (movePoint v s / s) = movePoint v s / s := by
  have h1 (y) (hy : y ∈ L) : (movePoint v s / s) (ofAdd y) = 1 := by
    have h2 := L.add_mem (hW v⁻¹ (W.inv_mem hv) y) hy
    rw [sub_add_cancel] at h2
    have h3 := hvs _ h2
    rw [show v (v⁻¹ y) = y from v.apply_symm_apply y] at h3
    rw [MonoidHom.div_apply, div_eq_one, h3]
    rfl
  refine MonoidHom.ext fun x => ?_
  rw [← div_eq_one]
  exact (map_div _ _ _).symm.trans (h1 _ (hW w⁻¹ (W.inv_mem hw) x.toAdd))

/-- The element acts on the germs that the stabiliser of the point fixes. -/
theorem smul_mem_stableGerms (hW : ∀ w ∈ W, ∀ x, w x - x ∈ L) (hv : v ∈ W)
    (hvs : ∀ x ∈ L, s (ofAdd (v x)) = s (ofAdd x)) {z : torusGerm k M}
    (hz : z ∈ stableGerms W s) : v • z ∈ stableGerms W s := by
  rintro ⟨w, hw, hws⟩
  have h0 : movePoint v s = movePoint v s / s * s :=
    MonoidHom.ext fun x => (div_mul_cancel _ _).symm
  have h1 : movePoint (v⁻¹ * w * v) s = s := by
    rw [mul_assoc, movePoint_mul, movePoint_mul, h0]
    change movePoint v⁻¹ (movePoint w (movePoint v s / s) * movePoint w s) = s
    rw [movePoint_div hW hv hvs hw, hws, ← h0, ← movePoint_mul, inv_mul_cancel, movePoint_one]
  have h2 : (v⁻¹ * w * v) • z = z := hz ⟨_, W.mul_mem (W.mul_mem (W.inv_mem hv) hw) hv, h1⟩
  rw [mul_assoc, mul_smul, inv_smul_eq_iff, mul_smul] at h2
  exact h2

private theorem coeff_translate (c : Multiplicative M →* kˣ) (f : AddMonoidAlgebra k M) (y : M) :
    (torusGerm.translate c f).coeff y = f.coeff y * c (ofAdd y) := by
  induction f using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add f g hf hg => simp [hf, hg, add_mul]
  | single x a =>
    rw [torusGerm.translate_single]
    obtain rfl | h := eq_or_ne x y
    · simp
    · simp [h]

private theorem expand_translate (c : Multiplicative M →* kˣ) (m : ℕ) (f : AddMonoidAlgebra k M) :
    torusGerm.expand s m (torusGerm.translate c f) = torusGerm.expand (c * s) m f := by
  induction f using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add f g hf hg => rw [map_add, map_add, map_add, hf, hg]
  | single x a =>
    rw [torusGerm.translate_single, torusGerm.expand_single, torusGerm.expand_single, MonoidHom.mul_apply,
      Units.val_mul, mul_assoc]

private theorem domCongr_translate {c : Multiplicative M →* kˣ} {w : M ≃ₗ[ℤ] M}
    (hc : movePoint w c = c) (f : AddMonoidAlgebra k M) :
    AddMonoidAlgebra.domCongr k k w.toAddEquiv (torusGerm.translate c f) =
      torusGerm.translate c (AddMonoidAlgebra.domCongr k k w.toAddEquiv f) := by
  induction f using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add f g hf hg => rw [map_add, map_add, map_add, map_add, hf, hg]
  | single x a =>
    have h := DFunLike.congr_fun hc (ofAdd (w x))
    rw [movePoint_apply, toAdd_ofAdd, w.symm_apply_apply] at h
    simp [torusGerm.translate_single, h]

variable [CharZero k] [Module.Free ℤ M] [Module.Finite ℤ M] [Finite W]

/-- **A twist of the germs at a point** that is a translation on the expansions of invariant
functions is the action of an element of the group. -/
theorem apply_eq_of_forall_expandInvariants (hW : ∀ w ∈ W, ∀ x, w x - x ∈ L) (hv : v ∈ W)
    (hvs : ∀ x ∈ L, s (ofAdd (v x)) = s (ofAdd x)) {m : ℕ} (hm : m ≠ 0) {S : Type*} [CommRing S]
    {J : Ideal S} [IsHausdorff J S] {h h' : stableGerms W s →+* S}
    (hh : ∀ y ∈ maximalIdeal (stableGerms W s), h y ∈ J ∧ h' y ∈ J)
    (H : ∀ f f' : torusInvariants k W,
      (∀ y, f'.1.coeff y * s (ofAdd (v y)) = f.1.coeff y * s (ofAdd y)) →
        h' (expandInvariants W s m f) = h (expandInvariants W s m f'))
    {y y' : stableGerms W s} (hy : (y' : torusGerm k M) = v • (y : torusGerm k M)) :
    h' y = h y' := by
  have h0 : movePoint v s = movePoint v s / s * s :=
    MonoidHom.ext fun x => (div_mul_cancel _ _).symm
  let σ : stableGerms W s →+* stableGerms W s :=
    ((MulSemiringAction.toRingHom _ (torusGerm k M) v).comp
      (stableGerms W s).val.toRingHom).codRestrict (stableGerms W s) fun z =>
        smul_mem_stableGerms hW hv hvs z.2
  have hσ : maximalIdeal (stableGerms W s) ≤ (maximalIdeal (stableGerms W s)).comap σ := by
    intro z hz h
    refine hz (isUnit_of_map_unit (algebraMap _ (torusGerm k M)) z ?_)
    have h1 := (h.map (algebraMap _ (torusGerm k M))).map
      (MulSemiringAction.toRingHom _ (torusGerm k M) v⁻¹)
    rwa [MulSemiringAction.toRingHom_apply, show algebraMap _ (torusGerm k M) (σ z) =
      v • (z : torusGerm k M) from rfl, inv_smul_smul] at h1
  have hJ (g : stableGerms W s →+* S) (hg : ∀ y ∈ maximalIdeal (stableGerms W s), g y ∈ J) (n : ℕ)
      {z} (hz : z ∈ maximalIdeal (stableGerms W s) ^ n) : g z ∈ J ^ n :=
    Ideal.le_comap_pow g n (Ideal.pow_right_mono hg n hz)
  obtain rfl : y' = σ y := Subtype.ext hy
  rw [← sub_eq_zero]
  refine IsHausdorff.haus ‹_› _ fun n => ?_
  rw [smul_eq_mul, Ideal.mul_top, SModEq.zero]
  obtain ⟨f, hf⟩ := exists_sub_expandInvariants_mem W (s := s) hm n y
  let f' : torusInvariants k W := ⟨torusGerm.translate (movePoint v s / s) f, fun w hw => by
    rw [domCongr_translate (movePoint_div hW hv hvs hw), f.2 w hw]⟩
  have h1 : σ (expandInvariants W s m f) = expandInvariants W s m f' := Subtype.ext <| by
    change v • torusGerm.expand s m f.1 = torusGerm.expand s m (torusGerm.translate _ f.1)
    rw [expand_translate, ← h0, torusGerm.smul_expand, f.2 v hv]
  have h2 : h' y - h (σ y) = h' (y - expandInvariants W s m f) -
      h (σ (y - expandInvariants W s m f)) := by
    rw [map_sub, map_sub, map_sub, h1, H f f' fun x => ?_]
    · ring
    · have h2 := DFunLike.congr_fun (movePoint_div hW hv hvs (W.inv_mem hv)) (ofAdd x)
      have h3 : (movePoint v s / s) (ofAdd x) * s (ofAdd (v x)) = s (ofAdd x) := by
        rw [← h2]
        change s (ofAdd (v⁻¹ (v x))) / s (ofAdd (v x)) * _ = _
        rw [div_mul_cancel, show v⁻¹ (v x) = x from v.symm_apply_apply x]
      rw [coeff_translate, mul_assoc, ← Units.val_mul, h3]
  rw [h2]
  exact sub_mem (hJ h' (fun y hy => (hh y hy).2) n hf) (hJ h (fun y hy => (hh y hy).1) n
    (Ideal.le_comap_pow σ n (Ideal.pow_right_mono hσ n hf)))

end StatementNotions.GenusOne

end
