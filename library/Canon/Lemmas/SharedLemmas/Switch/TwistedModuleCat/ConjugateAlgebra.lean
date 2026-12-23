/-
The conjugate of a twisted group algebra is the twisted group algebra of the conjugate cochain.
-/
import Canon.Lemmas.TensorCat.GroupTheoretical.TwistedAlgebraIso
import Canon.TensorCat.VecG.ConjugateCochain

/-!
# The conjugate of a twisted group algebra

Let `A(L, ψ)` be a twisted group algebra in `Vec_G^ω`, with `ω` normalised. The algebra
`δ_g^* ⊗ A(L, ψ) ⊗ δ_g` has one basis vector in each degree of `g⁻¹ L g`.

* `SharedLemmas.isTwistedGroupAlgebra_conjugateAlgebra`: the products of these basis vectors are the
  conjugate cochain `TensorCat.VecG.conjugateCochain` times the coboundary of
  `groupCohomology.algebraShift`.
* `SharedLemmas.isTwistedCochain_conjugateCochain`: the conjugate cochain trivializes `ω` again.
* `SharedLemmas.nonempty_iso_conjugateAlgebra_iff`: a twisted group algebra of `g⁻¹ L g` is
  isomorphic to the conjugate algebra exactly when its cochain is cohomologous to the conjugate
  cochain.
-/

universe u v

open CategoryTheory MonoidalCategory groupCohomology
open scoped MonObj

namespace SharedLemmas

section Monoidal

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

end Monoidal

open TensorCat TensorCat.VecG TensorCat.RightAction

variable {k : Type u} [Field k] {G : Type} [Group G] {ω : mulCocycles₃ G kˣ}

/-- The conjugate of a cochain with coboundary the restricted cocycle has again that coboundary. -/
theorem isTwistedCochain_conjugateCochain {L L' : Subgroup G} (g : G) {ψ : L → L → kˣ}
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

variable {A : Mon (VecG k ω)} {L L' : Subgroup G} {ψ : L → L → kˣ} {e : L ≃ A.X.ι}

/-- The basis of the conjugate algebra, indexed by `g⁻¹ L g`. -/
def conjugateBasis (e : L ≃ A.X.ι) (g : G) (hL : L' = L.map (MulAut.conj g⁻¹).toMonoidHom) :
    L' ≃ (conjugateAlgebra g A).X.ι where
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

/-- The conjugate of a twisted group algebra `A(L, ψ)` by `δ_g` is a twisted group algebra of
`g⁻¹ L g` for the conjugate cochain, up to the coboundary of `algebraShift`. -/
theorem isTwistedGroupAlgebra_conjugateAlgebra (hω : IsNormalizedMulCocycle₃ ω.1)
    (hA : IsTwistedGroupAlgebra A.X L ψ e) (g : G)
    (hL : L' = L.map (MulAut.conj g⁻¹).toMonoidHom) :
    IsTwistedGroupAlgebra (conjugateAlgebra g A).X L'
      (fun a b => conjugateCochain ω g ψ hL.le a b *
        (algebraShift ω.1 g a * algebraShift ω.1 g b / algebraShift ω.1 g ((a * b : L') : G)))
      (conjugateBasis e g hL) where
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
    have hc := eq_mul_inv_of_mul_eq (algebraCorrection_eq (g := g) hω (a : G) (b : G))
    have hψ : conjugateCochain ω g ψ hL.le a b *
        (algebraShift ω.1 g a * algebraShift ω.1 g b / algebraShift ω.1 g ((a * b : L') : G)) =
        ψ ⟨g * a * g⁻¹, conj_mem hL.le a⟩ ⟨g * b * g⁻¹, conj_mem hL.le b⟩ *
          (ω.1 (a * g⁻¹) g b * ω.1 g⁻¹ (g * b * g⁻¹) g * (ω.1 g g⁻¹ (g * b))⁻¹ *
            (ω.1 g⁻¹ g g⁻¹)⁻¹ * ω.1 g⁻¹ (g * a * g⁻¹) (g * b) *
            (ω.1 (g * a * g⁻¹) (g * b * g⁻¹) g)⁻¹ * (ω.1 g⁻¹ (g * (a * b) * g⁻¹) g)⁻¹) := by
      rw [hc, conjugateCochain, Subgroup.coe_mul, div_eq_mul_inv, fixCorrection]
      simp only [mul_assoc]
    rw [hm, hψ]
    generalize ha : (⟨g * a * g⁻¹, conj_mem hL.le a⟩ : L) = a'
    generalize hb : (⟨g * b * g⁻¹, conj_mem hL.le b⟩ : L) = b'
    have ha' : (a' : G) = g * a * g⁻¹ := (congrArg Subtype.val ha).symm
    have hb' : (b' : G) = g * b * g⁻¹ := (congrArg Subtype.val hb).symm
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
    rw [hA.deg_eq, hA.deg_eq, hA.deg_eq, Subgroup.coe_mul, ha', hb']
    simp only [evLScalar, hω.2, mul_assoc, inv_mul_cancel, mul_one, inv_mul_cancel_left, inv_one,
      Units.val_mul, Units.val_one]
    ring

/-- Multiplying a cochain by the coboundary of a function does not change its class. -/
theorem isCohomologousCochain_mul_coboundary_iff {H M : Type*} [Group H] [CommGroup M]
    (ψ φ : H → H → M) (s : H → M) :
    IsCohomologousCochain (fun a b => ψ a b * (s a * s b / s (a * b))) φ ↔
      IsCohomologousCochain ψ φ := by
  constructor
  · rintro ⟨c, hc⟩
    refine ⟨fun a => c a * s a, fun a b => ?_⟩
    rw [← mul_assoc, hc]
    calc c a * c b * (ψ a b * (s a * s b / s (a * b))) * s (a * b) =
        c a * c b * (ψ a b * (s a * s b / s (a * b) * s (a * b))) := by ac_rfl
      _ = c a * s a * (c b * s b) * ψ a b := by
        rw [div_mul_cancel]
        ac_rfl
  · rintro ⟨c, hc⟩
    refine ⟨fun a => c a / s a, fun a b => ?_⟩
    rw [← mul_div_assoc, hc]
    simp only [div_eq_mul_inv]
    calc c a * c b * ψ a b * (s (a * b))⁻¹ =
        c a * (s a)⁻¹ * (s a) * (c b * (s b)⁻¹ * s b) * ψ a b * (s (a * b))⁻¹ := by
          rw [inv_mul_cancel_right, inv_mul_cancel_right]
      _ = _ := by ac_rfl

/-- A twisted group algebra of `g⁻¹ L g` is isomorphic to the conjugate `δ_g^* ⊗ A(L, ψ) ⊗ δ_g`
exactly when its cochain is cohomologous to the conjugate cochain of `ψ`. -/
theorem nonempty_iso_conjugateAlgebra_iff (hω : IsNormalizedMulCocycle₃ ω.1)
    (hA : IsTwistedGroupAlgebra A.X L ψ e) (g : G)
    (hL : L' = L.map (MulAut.conj g⁻¹).toMonoidHom) {B : Mon (VecG k ω)} {φ : L' → L' → kˣ}
    {e' : L' ≃ B.X.ι} (hB : IsTwistedGroupAlgebra B.X L' φ e') :
    Nonempty (B ≅ conjugateAlgebra g A) ↔
      IsCohomologousCochain (conjugateCochain ω g ψ hL.le) φ :=
  (hB.nonempty_iso_iff hω (isTwistedGroupAlgebra_conjugateAlgebra hω hA g hL)).trans
    (isCohomologousCochain_mul_coboundary_iff _ φ fun a : L' => algebraShift ω.1 g a)

end SharedLemmas
