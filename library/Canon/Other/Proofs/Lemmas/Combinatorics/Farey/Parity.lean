import Canon.Other.Proofs.Lemmas.Combinatorics.Farey.Cover

/-!
# Developing darts with the parity of boundary turns

A boundary dart is turned onto itself, so developing darts alone does not tell on which side of a
boundary edge one is. Developing also the parity of such turns does.
-/

noncomputable section

namespace Canon.TriangleGluing

open ModularWord
open Fin.NatCast

variable {E F : Type*} (G : TriangleGluing E F)

open Classical in
/-- The involution of darts with a parity which changes on boundary darts. -/
def parityFlip : Equiv.Perm ((F × Fin 3) × ZMod 2) :=
  Function.Involutive.toPerm
    (fun x => (G.oppDart x.1, x.2 + if G.oppDart x.1 = x.1 then 1 else 0)) fun x => by
    by_cases h : G.oppDart x.1 = x.1
    · simp [h, add_assoc, show (1 : ZMod 2) + 1 = 0 from rfl]
    · simp [h, Ne.symm h]

/-- The passage to the previous side, keeping the parity. -/
def parityRot : Equiv.Perm ((F × Fin 3) × ZMod 2) :=
  Equiv.prodCongr dartRot (Equiv.refl _)

lemma parityFlip_sq : G.parityFlip ^ 2 = 1 := by
  ext1 x
  simp only [pow_two, Equiv.Perm.mul_apply, Equiv.Perm.one_apply]
  exact Function.Involutive.toPerm_involutive _ x

lemma parityRot_cube : parityRot (F := F) ^ 3 = 1 := by
  ext1 ⟨p, c⟩
  have := Equiv.congr_fun (dartRot_cube (F := F)) p
  simpa [parityRot, pow_three, Equiv.Perm.mul_apply] using this

/-- The action of the free product on darts with parities. -/
def parityHom : ModularWord →* Equiv.Perm ((F × Fin 3) × ZMod 2) :=
  ModularWord.lift G.parityFlip parityRot G.parityFlip_sq parityRot_cube

/-- The dart and parity developed along a word from the dart `d` with parity zero. -/
def developParity (d : F × Fin 3) (g : ModularWord) : (F × Fin 3) × ZMod 2 :=
  (G.parityHom g)⁻¹ (d, 0)

/-- The parity developed along a product. -/
lemma developParity_mul (d : F × Fin 3) (g h : ModularWord) :
    G.developParity d (g * h) = (G.parityHom h)⁻¹ (G.developParity d g) := by
  simp [developParity, Equiv.Perm.mul_apply]

/-- Rotations keep the parity. -/
lemma developParity_mul_rotGen_pow (d : F × Fin 3) (g : ModularWord) (k : ℕ) {f : F} {j : Fin 3}
    {c : ZMod 2} (h : G.developParity d g = ((f, j), c)) :
    G.developParity d (g * rotGen ^ k) = ((f, j + (k : Fin 3)), c) := by
  induction k with
  | zero => simpa using h
  | succ k ih =>
    rw [pow_succ, ← mul_assoc, developParity_mul, ih, parityHom, lift_rotGen,
      Equiv.Perm.inv_eq_iff_eq]
    simp [parityRot, dartRot, ← add_assoc]

open Classical in
/-- A turn changes the parity exactly on boundary darts. -/
lemma developParity_mul_flipGen (d : F × Fin 3) (g : ModularWord) :
    G.developParity d (g * flipGen) = (G.oppDart (G.developParity d g).1,
      (G.developParity d g).2 +
        if G.oppDart (G.developParity d g).1 = (G.developParity d g).1 then 1 else 0) := by
  rw [developParity_mul, parityHom, lift_flipGen]
  rfl

/-- The dart developed with its parity is the developed dart. -/
lemma fst_developParity (d : F × Fin 3) (g : ModularWord) :
    (G.developParity d g).1 = G.develop d g := by
  let H : Subgroup ModularWord :=
    { carrier := {g | ∀ x, (G.parityHom g x).1 = G.dartHom g x.1}
      one_mem' := fun x => by simp
      mul_mem' := fun {a b} ha hb x => by simp [Equiv.Perm.mul_apply, ha _, hb _]
      inv_mem' := fun {a} ha x => by
        have h := ha ((G.parityHom a)⁻¹ x)
        rw [Equiv.Perm.coe_inv, Equiv.apply_symm_apply] at h
        rw [map_inv, map_inv, Equiv.Perm.eq_inv_iff_eq]
        exact h.symm }
  have hf : flipGen ∈ H := fun x => by
    simp only [parityHom, dartHom, lift_flipGen]
    rfl
  have hr : rotGen ∈ H := fun x => by
    simp only [parityHom, dartHom, lift_rotGen]
    rfl
  have key : ∀ g, g ∈ H := fun g => by
    induction g using Monoid.CoprodI.induction_on with
    | one => exact H.one_mem
    | of i m =>
      obtain ⟨k, hk⟩ := ZMod.intCast_surjective (Multiplicative.toAdd m)
      cases i with
      | true =>
        have hm : (Monoid.CoprodI.of m : ModularWord) = rotGen ^ k := by
          rw [rotGen, ← map_zpow, ← ofAdd_zsmul]
          congr 1
          rw [zsmul_one, hk, ofAdd_toAdd]
        exact hm ▸ H.zpow_mem hr k
      | false =>
        have hm : (Monoid.CoprodI.of m : ModularWord) = flipGen ^ k := by
          rw [flipGen, ← map_zpow, ← ofAdd_zsmul]
          congr 1
          rw [zsmul_one, hk, ofAdd_toAdd]
        exact hm ▸ H.zpow_mem hf k
    | mul x y hx hy => exact H.mul_mem hx hy
  have h := key g⁻¹ (d, 0)
  rwa [map_inv, map_inv] at h

end Canon.TriangleGluing

end
