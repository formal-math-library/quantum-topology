import Canon.ClassicalLanglands.WeilPairing.Proofs
import Canon.Lemmas.ClassicalLanglands.DetCohomology.Weil.Instance.Unit
import Canon.Lemmas.ClassicalLanglands.SquareRoot.BunDualClass
import Canon.Lemmas.ClassicalLanglands.SquareRoot.BunNormalised
import Canon.Lemmas.ClassicalLanglands.SquareRoot.BunRepClass
import Canon.Lemmas.ClassicalLanglands.SquareRoot.BunTrivialClass
import Canon.Lemmas.ClassicalLanglands.SquareRoot.BunTwistClass
import Canon.Lemmas.Comodule.TrivialInvariant

/-!
# Determinants of a sum of a representation and its dual

Let `θ` be a square root of the canonical bundle of a curve and let `V ≅ M ⊕ N ⊕ N^∨` be a
representation.  Then the normalised determinant bundle of `V` is that of `M` times the square of
that of `N` twisted by `θ`.

## Main results

* `MainEquivalence.LeviTwist.class_normalisedDet_eq_mul`.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry ClassicalLanglands AlgebraicGeometry.DetCohomology
open scoped TensorProduct

namespace MainEquivalence.LeviTwist

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] {C : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve C.hom]

/-- The constant part of a normalised determinant bundle. -/
theorem constClass_trivialDet {L : C.left.Modules} (hL : L.IsVectorBundle)
    (V : FDComod.{u, u} k H) :
    StackModule.constClass (Bun.toBase (C := C)
        (G := (Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k))))
        (Bun.isLocallyFreeOfRank_trivialDet V hL) =
      Bun.repClass C hL (FDComod.trivialRep (k := k) H k) ^ Module.finrank k V := by
  obtain ⟨-, -, ⟨μ, hμ⟩, -⟩ := detCohomology_weilPairing_proved C.hom
  let W := FDComod.trivialRep (k := k) H (Fin (Module.finrank k V) → k)
  have hW : ∀ x : W, W.coact x = x ⊗ₜ[k] 1 := fun x => rfl
  have hd : Module.finrank k W = Module.finrank k V := Module.finrank_fin_fun k
  refine (Bun.repClass_trivial hL V W hW hd).symm.trans ?_
  exact (FDComod.eq_pow_finrank_of_trivial (Bun.repClass C hL) (Bun.repClass_eq_mul hL hμ) W
    hW).trans (congrArg (_ ^ ·) hd)

/-- The identity of the next theorem in a commutative group. -/
theorem div_eq_mul_mul {A : Type*} [CommGroup A] {v m w n o t : A} {a b d : ℕ} (hv : v = m * w)
    (ha : a = b + 2 * d) (hw : n * n * o ^ (2 * d) = w * t ^ (2 * d)) :
    v * (o ^ a)⁻¹ = m * (o ^ b)⁻¹ * (n * (t ^ d)⁻¹ * (n * (t ^ d)⁻¹)) := by
  rw [hv, ha, pow_add, mul_inv, mul_mul_mul_comm, mul_mul_mul_comm n, ← mul_inv, ← pow_add,
    ← two_mul, ← div_eq_mul_inv w, ← div_eq_mul_inv (n * n)]
  exact congrArg _ (div_eq_div_iff_mul_eq_mul.2 hw.symm)

/-- The normalised determinant bundle of `M ⊕ N ⊕ N^∨` is that of `M` times the square of that of
`N` twisted by a square root of the canonical bundle. -/
theorem class_normalisedDet_eq_mul {V M N N' : FDComod.{u, u} k H}
    (e : V ≅ FDComod.prod M (FDComod.prod N N')) (e' : N' ≅ FDComod.dual N)
    (hO : (Scheme.Modules.structureModule C.left).IsVectorBundle) {θ : C.left.Modules}
    (hθ : Scheme.Modules.IsLocallyFreeOfRank 1 θ)
    (hθω : Nonempty (Scheme.Modules.tensorObj θ θ ≅ Scheme.canonicalBundle C.hom)) :
    (Bun.isLineBundle_normalisedDet V hO).class = (Bun.isLineBundle_normalisedDet M hO).class *
      ((Bun.isLineBundle_normalisedDet N hθ.isVectorBundle).class *
        (Bun.isLineBundle_normalisedDet N hθ.isVectorBundle).class) := by
  obtain ⟨-, -, ⟨μ, hμ⟩, ⟨ν, hν⟩, ⟨τ, hτ⟩⟩ := detCohomology_weilPairing_proved C.hom
  have hD := Bun.repClass_eq_mul (C := C) (H := H) hO hμ
  have hDθ := Bun.repClass_eq_mul (C := C) (H := H) hθ.isVectorBundle hμ
  have h₁ := hD _ (FDComod.shortExact_prod N (FDComod.dual N))
  have h₂ := hDθ _ (FDComod.shortExact_prod N (FDComod.dual N))
  have h₃ := Bun.repClass_twist rfl hO hθ hτ N
  have h₄ : Bun.repClass C hO V = Bun.repClass C hO M *
      Bun.repClass C hO (FDComod.prod N (FDComod.dual N)) := by
    rw [Bun.repClass_congr hO e, hD _ (FDComod.shortExact_prod M _),
      hD _ (FDComod.shortExact_prod N N'), Bun.repClass_congr hO e', h₁]
  have hdim : Module.finrank k V = Module.finrank k M + 2 * Module.finrank k N := by
    have hd₁ : Module.finrank k (FDComod.prod M (FDComod.prod N N')) =
        Module.finrank k M + Module.finrank k (FDComod.prod N N') :=
      FDComod.finrank_of_shortExact (FDComod.shortExact_prod M _)
    have hd₂ : Module.finrank k (FDComod.prod N N') =
        Module.finrank k N + Module.finrank k N' :=
      FDComod.finrank_of_shortExact (FDComod.shortExact_prod N N')
    have hd₃ : Module.finrank k (FDComod.dual N) = Module.finrank k N := Subspace.dual_finrank_eq
    rw [FDComod.finrank_eq_of_iso e, hd₁, hd₂, FDComod.finrank_eq_of_iso e', hd₃, two_mul]
  rw [h₂, Bun.repClass_dual hθ hθω hν N] at h₃
  refine (Bun.class_normalisedDet V hO).trans (Eq.trans ?_ (congrArg₂ (· * ·)
    (Bun.class_normalisedDet M hO).symm (congrArg₂ (· * ·)
      (Bun.class_normalisedDet N hθ.isVectorBundle).symm
      (Bun.class_normalisedDet N hθ.isVectorBundle).symm)))
  rw [constClass_trivialDet hO V, constClass_trivialDet hO M,
    constClass_trivialDet hθ.isVectorBundle N]
  exact div_eq_mul_mul h₄ hdim h₃

end MainEquivalence.LeviTwist
