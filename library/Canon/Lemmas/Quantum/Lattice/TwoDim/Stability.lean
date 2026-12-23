/-
Cone data along symmetric automorphisms and unitary equivalences.
-/
import Canon.Lemmas.Quantum.Lattice.TwoDim.IndexData

/-!
# Stability of the cocycle

Composing a representation with an automorphism commuting with the action and with the
automorphisms of the cones, followed by automorphisms of wider cones, carries cone data to cone
data with the same unitaries, hence with the same cocycle.  So does a unitary equivalence.

## Main results

* `Quantum.Lattice.IsConeData.comp`: the data of the composite.
* `Quantum.Lattice.IsConeData.conj`: the data of an equivalent representation.
-/

universe u v w

namespace StarAlgHom

variable {B : Type*} [CStarAlgebra B] {H : Type v} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] {π π' : B →⋆ₐ[ℂ] (H →L[ℂ] H)} {f : B ≃⋆ₐ[ℂ] B}

/-- An implementer conjugated by an equivalence implements in the equivalent representation. -/
theorem IsImplementer.conj {u y : unitary (H →L[ℂ] H)} (h : π.IsImplementer f u)
    (hy : ∀ a, π' a = (y : H →L[ℂ] H) * π a * star (y : H →L[ℂ] H)) :
    π'.IsImplementer f (y * u * y⁻¹) := fun a => by
  rw [hy, h, hy, ← Unitary.star_eq_inv]
  simp only [Submonoid.coe_mul, Unitary.coe_star, star_mul, star_star, ← mul_assoc]
  rw [mul_assoc (y * u : H →L[ℂ] H) (star (y : H →L[ℂ] H)) y,
    Unitary.star_mul_self_of_mem y.2, mul_one,
    mul_assoc (y * u * π a : H →L[ℂ] H) (star (y : H →L[ℂ] H)) y,
    Unitary.star_mul_self_of_mem y.2, mul_one]

end StarAlgHom

namespace Quantum.Lattice.IsConeData

open TwistedConjugation

variable {V : Type*} [DecidableEq V] {d : V → ℕ} {A : Type u} [CStarAlgebra A]
  {ι : ∀ X : Finset V, VolumeOp d X →⋆ₐ[ℂ] A} {hι : IsQuasiLocalAlgebra d ι}
  {H : Type v} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {π : A →⋆ₐ[ℂ] (H →L[ℂ] H)} {G : Type*} [Group G] {L R L' R' : Set V}
  {β : G →* (A ≃⋆ₐ[ℂ] A)} {ηL ηR : G → A ≃⋆ₐ[ℂ] A} {W : G → unitary (H →L[ℂ] H)}
  {u : G → G → unitary (H →L[ℂ] H)}

/-- The automorphisms of the wider cone after composing with `γ`. -/
def movedAut (β : G →* (A ≃⋆ₐ[ℂ] A)) (η : G → A ≃⋆ₐ[ℂ] A) (γ : A ≃⋆ₐ[ℂ] A) (g : G) :
    A ≃⋆ₐ[ℂ] A :=
  γ⁻¹ * η g * ((β g)⁻¹ * γ * β g)

/-- The twists of the moved automorphisms are the conjugated twists. -/
theorem coneTwist_movedAut (γ : A ≃⋆ₐ[ℂ] A) (g h : G) :
    coneTwist β (movedAut β ηR γ) g h = γ⁻¹ * coneTwist β ηR g h * γ := by
  simp only [coneTwist, movedAut, map_mul]
  group

variable (hD : IsConeData hι π L R β ηL ηR W) {F γL γR : A ≃⋆ₐ[ℂ] A}
  (hdis : Disjoint L' R') (hL : L ⊆ L') (hR : R ⊆ R')
  (hF : ∀ g, Commute F (β g)) (hFL : ∀ f ∈ hι.supportedAut L, Commute F f)
  (hFR : ∀ f ∈ hι.supportedAut R, Commute F f)
  (hγL : γL ∈ hι.supportedAut L') (hγR : γR ∈ hι.supportedAut R')

include hD hdis hL hR hF hFL hFR hγL hγR

/-- **Cone data of the composite.** -/
theorem comp : IsConeData hι ((π.comp (F : A →⋆ₐ[ℂ] A)).comp ((γL * γR : A ≃⋆ₐ[ℂ] A) :
    A →⋆ₐ[ℂ] A)) L' R' β (movedAut β ηL γL) (movedAut β ηR γR) W := by
  have hcL : ∀ g, movedAut β ηL γL g ∈ hι.supportedAut L' := fun g =>
    mul_mem (mul_mem (inv_mem hγL) (hι.supportedAut_mono hL (hD.left_mem g)))
      (hD.conj_mem hγL)
  have hcR : ∀ g, movedAut β ηR γR g ∈ hι.supportedAut R' := fun g =>
    mul_mem (mul_mem (inv_mem hγR) (hι.supportedAut_mono hR (hD.right_mem g)))
      (hD.conj_mem hγR)
  refine ⟨hcL, hcR, hD.preserving, fun g => ?_⟩
  set f := β g * (ηL g * ηR g)⁻¹
  have hc : Commute F f :=
    (hF g).mul_right (((hFL _ (hD.left_mem g)).mul_right (hFR _ (hD.right_mem g))).inv_right)
  have key : ((π.comp (F : A →⋆ₐ[ℂ] A)).comp ((γL * γR : A ≃⋆ₐ[ℂ] A) : A →⋆ₐ[ℂ] A)).IsImplementer
      ((γL * γR)⁻¹ * f * (γL * γR)) (W g) := fun a => by
    show π (F ((γL * γR) ((γL * γR).symm (f ((γL * γR) a))))) = _
    rw [StarAlgEquiv.apply_symm_apply, ← StarAlgEquiv.mul_apply F f, hc.eq, StarAlgEquiv.mul_apply]
    exact hD.implements g _
  have c1 : Commute ((β g)⁻¹ * γL * β g)⁻¹ ((γR)⁻¹ * ηR g)⁻¹ :=
    (hι.commute_of_supportedAut (hD.conj_mem hγL)
      (mul_mem (inv_mem hγR) (hι.supportedAut_mono hR (hD.right_mem g))) hdis).inv_inv
  have c2 : Commute γL γR := hι.commute_of_supportedAut hγL hγR hdis
  have c3 : Commute (ηL g)⁻¹ γR :=
    hι.commute_of_supportedAut (inv_mem (hι.supportedAut_mono hL (hD.left_mem g))) hγR hdis
  have e : (γL * γR)⁻¹ * f * (γL * γR) =
      β g * (movedAut β ηL γL g * movedAut β ηR γR g)⁻¹ := by
    calc _ = (γL * γR)⁻¹ * β g * (ηR g)⁻¹ * ((ηL g)⁻¹ * γR) * γL := by
          conv_lhs => arg 2; rw [c2.eq]
          simp only [f]; group
      _ = β g * (((β g)⁻¹ * γR * β g)⁻¹ * (((β g)⁻¹ * γL * β g)⁻¹ * ((γR)⁻¹ * ηR g)⁻¹) *
            (ηL g)⁻¹ * γL) := by
          rw [c3.eq]; group
      _ = _ := by rw [c1.eq]; simp only [movedAut]; group
  rwa [e] at key

omit hL hF hFL in
/-- The implementers of the twists are those of the moved twists. -/
theorem isImplementer_movedAut (hu : ∀ g h, π.IsImplementer (coneTwist β ηR g h) (u g h))
    (g h : G) : ((π.comp (F : A →⋆ₐ[ℂ] A)).comp ((γL * γR : A ≃⋆ₐ[ℂ] A) :
      A →⋆ₐ[ℂ] A)).IsImplementer (coneTwist β (movedAut β ηR γR) g h) (u g h) := by
  have hm := hD.coneTwist_mem g h
  have hc : Commute γL (γR⁻¹ * coneTwist β ηR g h * γR) :=
    hι.commute_of_supportedAut hγL
      (mul_mem (mul_mem (inv_mem hγR) (hι.supportedAut_mono hR hm)) hγR) hdis
  rw [coneTwist_movedAut]
  intro a
  show π (F (γL (γR ((γR⁻¹ * coneTwist β ηR g h * γR) a)))) = _
  rw [← StarAlgEquiv.mul_apply γR, show γR * (γR⁻¹ * coneTwist β ηR g h * γR) =
      coneTwist β ηR g h * γR by group, StarAlgEquiv.mul_apply,
    ← StarAlgEquiv.mul_apply γL, (hι.commute_of_supportedAut hγL
      (hι.supportedAut_mono hR hm) hdis).eq, StarAlgEquiv.mul_apply,
    ← StarAlgEquiv.mul_apply F, (hFR _ hm).eq, StarAlgEquiv.mul_apply]
  exact hu g h _

omit hdis hL hR hF hFL hFR hγL hγR

/-- **Cone data of an equivalent representation.** -/
theorem conj {π' : A →⋆ₐ[ℂ] (H →L[ℂ] H)} {y : unitary (H →L[ℂ] H)}
    (hy : ∀ a, π' a = (y : H →L[ℂ] H) * π a * star (y : H →L[ℂ] H)) :
    IsConeData hι π' L R β ηL ηR fun g => y * W g * y⁻¹ :=
  ⟨hD.left_mem, hD.right_mem, hD.preserving, fun g => (hD.implements g).conj hy⟩

end Quantum.Lattice.IsConeData
