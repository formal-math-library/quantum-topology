/-
The conjugate of a twisted group algebra is a twisted group algebra.
-/
import Canon.Lemmas.TensorCat.GroupTheoretical.TwistedAlgebraIso
import Canon.TensorCat.VecG.ConjugateCochain
import Mathlib.Tactic.Abel

/-!
# The conjugate of a twisted group algebra

* `CategoryTheory.conjugateMul_eq`: the product of a conjugate algebra as a composite of
  associativity isomorphisms, the evaluation and the product.
* `TensorCat.RightAction.IsTwistedGroupAlgebra.conjugate`: the conjugate of `A(L, ψ)` by `δ_g`
  is a twisted group algebra of `g⁻¹ L g` for the cochain `conjugateProductCochain`, the product
  of its basis vectors.
* `TensorCat.VecG.isTwistedCochain_conjugateCochain`: the conjugate cochain trivializes `ω` again.
* `TensorCat.RightAction.IsTwistedGroupAlgebra.conjugateCochain_mul_algebraShift`: the conjugate
  cochain differs from that product by the coboundary of `algebraShift`.
-/

universe u v

open CategoryTheory MonoidalCategory groupCohomology
open scoped MonObj

namespace CategoryTheory

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] (X Y : C) [ExactPairing X Y] (A : C)
  [MonObj A]

/-- The product of the conjugate algebra, with its associativity isomorphisms written out. -/
theorem conjugateMul_eq :
    conjugateMul X Y A = (α_ (X ⊗ A) Y ((X ⊗ A) ⊗ Y)).hom ≫
      (X ⊗ A) ◁ (Y ◁ (α_ X A Y).hom ≫ (α_ Y X (A ⊗ Y)).inv ≫ ε_ X Y ▷ (A ⊗ Y) ≫
        (λ_ (A ⊗ Y)).hom) ≫
      (α_ X A (A ⊗ Y)).hom ≫ X ◁ ((α_ A A Y).inv ≫ μ[A] ▷ Y) ≫ (α_ X A Y).inv := by
  unfold conjugateMul
  monoidal

end CategoryTheory

namespace TensorCat

namespace VecG

/-- The conjugate of a cochain with coboundary the restricted cocycle has again that coboundary. -/
theorem isTwistedCochain_conjugateCochain {k : Type u} [Field k] {G : Type} [Group G]
    (ω : groupCohomology.mulCocycles₃ G kˣ) {L L' : Subgroup G} (g : G) {ψ : L → L → kˣ}
    (hψ : IsTwistedCochain ω L ψ) (hL : L' ≤ L.map (MulAut.conj g⁻¹).toMonoidHom) :
    IsTwistedCochain ω L' (conjugateCochain ω g ψ hL) := by
  intro a b c
  have h0 := hψ ⟨g * a * g⁻¹, conj_mem hL a⟩ ⟨g * b * g⁻¹, conj_mem hL b⟩
    ⟨g * c * g⁻¹, conj_mem hL c⟩
  have hm : ∀ x y : L', (⟨g * x * g⁻¹, conj_mem hL x⟩ : L) * ⟨g * y * g⁻¹, conj_mem hL y⟩ =
      ⟨g * (x * y : L') * g⁻¹, conj_mem hL (x * y)⟩ := fun x y => Subtype.ext (by simp [mul_assoc])
  rw [hm, hm] at h0
  let F : G → G → G → Additive kˣ := fun a b c => Additive.ofMul (ω.1 a b c)
  have hR : ∀ a b c d : G,
      F (a * b) c d + F a b (c * d) - (F a b c + F a (b * c) d + F b c d) = 0 := fun a b c d => by
    have := groupCohomology.mem_mulCocycles₃.1 ω.2 a b c d
    apply_fun Additive.ofMul at this
    simp only [ofMul_mul] at this
    simp only [F]
    grind
  apply Additive.ofMul.injective
  apply_fun Additive.ofMul at h0
  simp only [conjugateCochain, ofMul_mul, ofMul_inv, Subgroup.coe_mul] at h0 ⊢
  have r1 := hR (g * a * g⁻¹) (g * b * g⁻¹) (g * c * g⁻¹) g
  have r2 := hR (g * a * g⁻¹) (g * b * g⁻¹) g c
  have r3 := hR (g * a * g⁻¹) g b c
  have r4 := hR g a b c
  simp only [F, mul_assoc, inv_mul_cancel_left, inv_mul_cancel, mul_one] at h0 r1 r2 r3 r4 ⊢
  grind

end VecG

namespace RightAction

open VecG

variable {k : Type u} [Field k] {G : Type} [Group G]
  {ω : groupCohomology.mulCocycles₃ G kˣ}

namespace IsTwistedGroupAlgebra

variable {A : Mon (VecG k ω)} {L L' : Subgroup G} {ψ : L → L → kˣ} {e : L ≃ A.X.ι}

variable (ω) in
/-- The scalar by which conjugation by `g` changes the product `δ_x δ_y` of a twisted group
algebra. -/
def conjugateProductFactor (g x y : G) : kˣ :=
  ω.1 (g⁻¹ * x) g (g⁻¹ * y * g) * ω.1 g⁻¹ y g * (ω.1 g g⁻¹ (y * g))⁻¹ * evLScalar ω g *
    (ω.1 1 1 (y * g))⁻¹ * ω.1 g⁻¹ x (y * g) * (ω.1 x y g)⁻¹ * (ω.1 g⁻¹ (x * y) g)⁻¹

variable (ω) in
/-- The product of two basis vectors of the conjugate of a twisted group algebra. -/
def conjugateProductCochain (g : G) (ψ : L → L → kˣ)
    (hL : L' ≤ L.map (MulAut.conj g⁻¹).toMonoidHom) : L' → L' → kˣ :=
  fun a b => ψ ⟨g * a * g⁻¹, conj_mem hL a⟩ ⟨g * b * g⁻¹, conj_mem hL b⟩ *
    conjugateProductFactor ω g (g * a * g⁻¹) (g * b * g⁻¹)

/-- The basis of the conjugate algebra, indexed by `g⁻¹ L g`. -/
def conjugateEquiv (e : L ≃ A.X.ι) (g : G) (hL : L' = L.map (MulAut.conj g⁻¹).toMonoidHom) :
    L' ≃ ((dual (single k ω g) ⊗ A.X) ⊗ single k ω g).ι where
  toFun a := ((PUnit.unit, e ⟨g * a * g⁻¹, conj_mem hL.le a⟩), PUnit.unit)
  invFun q := ⟨g⁻¹ * e.symm q.1.2 * g, by
    rw [hL]
    exact ⟨_, (e.symm q.1.2).2, by simp⟩⟩
  left_inv a := Subtype.ext (by
    change g⁻¹ * (e.symm (e _) : G) * g = a
    rw [e.symm_apply_apply]
    simp [mul_assoc])
  right_inv q := Prod.ext (Prod.ext rfl ((Equiv.eq_symm_apply e).mp (Subtype.ext (by
    change g * (g⁻¹ * (e.symm q.1.2 : G) * g) * g⁻¹ = _
    simp [mul_assoc])))) rfl

/-- The conjugate of a twisted group algebra by `δ_g` is a twisted group algebra for the
product cochain. -/
theorem conjugate (hA : IsTwistedGroupAlgebra A.X L ψ e) (g : G)
    (hL : L' = L.map (MulAut.conj g⁻¹).toMonoidHom) :
    IsTwistedGroupAlgebra (conjugateAlgebra g A).X L' (conjugateProductCochain ω g ψ hL.le)
      (conjugateEquiv e g hL) where
  deg_eq a := by
    change g⁻¹ * A.X.deg (e ⟨g * a * g⁻¹, conj_mem hL.le a⟩) * g = a
    rw [hA.deg_eq]
    simp [mul_assoc]
  mat_mul a b := by
    let := exactPairingLeft (single k ω g)
    change mat (conjugateMul (dual (single k ω g)) (single k ω g) A.X)
      ((((PUnit.unit, e ⟨g * a * g⁻¹, conj_mem hL.le a⟩), PUnit.unit),
        ((PUnit.unit, e ⟨g * b * g⁻¹, conj_mem hL.le b⟩), PUnit.unit)) :
          ((PUnit × A.X.ι) × PUnit) × ((PUnit × A.X.ι) × PUnit))
      (((PUnit.unit, e ⟨g * ((a * b : L') : G) * g⁻¹, conj_mem hL.le (a * b)⟩), PUnit.unit) :
        (PUnit × A.X.ι) × PUnit) = _
    have hm : (⟨g * ((a * b : L') : G) * g⁻¹, conj_mem hL.le (a * b)⟩ : L) =
        ⟨g * a * g⁻¹, conj_mem hL.le a⟩ * ⟨g * b * g⁻¹, conj_mem hL.le b⟩ :=
      Subtype.ext (by simp [mul_assoc])
    rw [hm, conjugateProductCochain]
    generalize ha : (⟨g * a * g⁻¹, conj_mem hL.le a⟩ : L) = a'
    generalize hb : (⟨g * b * g⁻¹, conj_mem hL.le b⟩ : L) = b'
    rw [show (g * (a : G) * g⁻¹) = (a' : G) from congrArg Subtype.val ha,
      show (g * (b : G) * g⁻¹) = (b' : G) from congrArg Subtype.val hb]
    rw [conjugateMul_eq, mat_associator_hom_comp, mat_comp_apply]
    erw [Finset.sum_eq_single (((PUnit.unit, e a'), (e b', PUnit.unit)) :
      (PUnit × A.X.ι) × (A.X.ι × PUnit))]
    rotate_left
    · rintro ⟨p, q₁, l⟩ - hp
      cases l
      rw [mat_whiskerLeft]
      split_ifs with h1
      · rw [mat_comp_apply]
        erw [Finset.sum_eq_single ((PUnit.unit, PUnit.unit, e b', PUnit.unit) :
          PUnit × PUnit × A.X.ι × PUnit)]
        · rw [mat_whiskerLeft, if_pos rfl, mat_associator_inv_comp, mat_comp_leftUnitor_hom,
            mat_whiskerRight, if_neg (fun h2 => hp (Prod.ext h1.symm h2.symm))]
          simp
        · rintro ⟨r₁, r₂, r₃, r₄⟩ - hr
          cases r₁
          cases r₂
          cases r₄
          rw [mat_whiskerLeft, if_pos rfl, mat_associator_hom, if_neg, zero_mul]
          intro h2
          have h3 : e b' = r₃ := congrArg (fun t : PUnit.{1} × A.X.ι × PUnit.{1} => t.2.1) h2
          exact hr (by rw [← h3])
        · exact fun h' => absurd (Finset.mem_univ _) h'
      · rw [zero_mul]
    · exact fun h' => absurd (Finset.mem_univ _) h'
    rw [mat_whiskerLeft, if_pos rfl, mat_comp_apply]
    erw [Finset.sum_eq_single ((PUnit.unit, PUnit.unit, e b', PUnit.unit) :
      PUnit × PUnit × A.X.ι × PUnit)]
    rotate_left
    · rintro ⟨r₁, r₂, r₃, r₄⟩ - hr
      cases r₁
      cases r₂
      cases r₄
      rw [mat_whiskerLeft, if_pos rfl, mat_associator_hom, if_neg, zero_mul]
      intro h2
      have h3 : e b' = r₃ := congrArg (fun t : PUnit.{1} × A.X.ι × PUnit.{1} => t.2.1) h2
      exact hr (by rw [← h3])
    · exact fun h' => absurd (Finset.mem_univ _) h'
    rw [mat_whiskerLeft, if_pos rfl, mat_associator_hom, if_pos rfl, mat_associator_inv_comp,
      mat_comp_leftUnitor_hom, mat_whiskerRight, if_pos rfl]
    rw [mat_associator_hom_comp, mat_comp_associator_inv, mat_whiskerLeft, if_pos rfl,
      mat_associator_inv_comp, mat_whiskerRight, if_pos rfl, hA.mat_mul]
    have hev : ∀ (p : PUnit.{1} × PUnit.{1}) (u : PUnit.{1}),
        mat (ε_ (dual (single k ω g)) (single k ω g)) p u = (evLScalar ω g : k) := fun p u => by
      change mat (evL (single k ω g)) p u = _
      rw [mat_evL, if_pos (Subsingleton.elim (α := PUnit.{1}) _ _)]
    rw [hev]
    simp only [tensor_deg]
    simp only [show ∀ u, (dual (single k ω g)).deg u = g⁻¹ from fun _ => rfl,
      show ∀ u, (single k ω g).deg u = g from fun _ => rfl]
    rw [hA.deg_eq, hA.deg_eq, hA.deg_eq, Subgroup.coe_mul]
    simp only [conjugateProductFactor, Units.val_mul]
    ring

/-- The product of the basis vectors of the conjugate algebra differs from the conjugate cochain
by the coboundary of `algebraShift`. -/
theorem conjugateCochain_mul_algebraShift (hω : IsNormalizedMulCocycle₃ ω.1)
    (ψ : L → L → kˣ) (g : G) (hL : L' ≤ L.map (MulAut.conj g⁻¹).toMonoidHom) (a b : L') :
    conjugateProductCochain ω g ψ hL a b * algebraShift ω.1 g ((a * b : L') : G) =
      conjugateCochain ω g ψ hL a b * (algebraShift ω.1 g a * algebraShift ω.1 g b) := by
  have h := algebraCorrection_eq (g := g) hω (a : G) (b : G)
  have e1 : conjugateProductFactor ω g (g * a * g⁻¹) (g * b * g⁻¹) =
      ω.1 (a * g⁻¹) g b * ω.1 g⁻¹ (g * b * g⁻¹) g * (ω.1 g g⁻¹ (g * b))⁻¹ *
        (ω.1 g⁻¹ g g⁻¹)⁻¹ * ω.1 g⁻¹ (g * a * g⁻¹) (g * b) *
        (ω.1 (g * a * g⁻¹) (g * b * g⁻¹) g)⁻¹ *
        (ω.1 g⁻¹ (g * (a * b) * g⁻¹) g)⁻¹ := by
    simp [conjugateProductFactor, evLScalar, hω.2, mul_assoc]
  rw [conjugateProductCochain, conjugateCochain, e1, Subgroup.coe_mul, mul_assoc, h, fixCorrection]
  exact (mul_assoc _ _ _).symm

end IsTwistedGroupAlgebra

end RightAction

end TensorCat
