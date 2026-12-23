/-
Cone data along symmetric automorphisms.
-/
import Canon.Lemmas.SharedLemmas.Switch.PlanarIndex.IndexData

/-!
# Stability of the cocycle

Composing a representation with an automorphism commuting with the action and with the
automorphisms of the cones, followed by automorphisms of wider cones, carries cone data to cone
data with the same unitaries, hence with the same cocycle.

## Main results

* `SharedLemmas.Quantum.Lattice.IsConeData.comp`: the data of the composite.
* `SharedLemmas.Quantum.Lattice.IsConeData.implements_movedAut`: the implementers of their twists.
-/

open SharedLemmas Quantum.Lattice SharedLemmas.Quantum.Lattice.IsQuasiLocalAlgebra

universe u v

namespace SharedLemmas.Quantum.Lattice.IsConeData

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
  have e : ∀ g, (γL * γR)⁻¹ * (β g * (ηL g * ηR g)⁻¹) * (γL * γR) =
      β g * (movedAut β ηL γL g * movedAut β ηR γR g)⁻¹ := fun g => by
    have c1 : Commute ((β g)⁻¹ * γL * β g)⁻¹ ((γR)⁻¹ * ηR g)⁻¹ :=
      (hι.commute_of_supportedAut (hD.conj_mem hγL)
        (mul_mem (inv_mem hγR) (hι.supportedAut_mono hR (hD.right_mem g))) hdis).inv_inv
    have c2 : Commute γL γR := hι.commute_of_supportedAut hγL hγR hdis
    have c3 : Commute (ηL g)⁻¹ γR :=
      hι.commute_of_supportedAut (inv_mem (hι.supportedAut_mono hL (hD.left_mem g))) hγR hdis
    calc _ = (γL * γR)⁻¹ * β g * (ηR g)⁻¹ * ((ηL g)⁻¹ * γR) * γL := by
          conv_lhs => arg 2; rw [c2.eq]
          group
      _ = β g * (((β g)⁻¹ * γR * β g)⁻¹ * (((β g)⁻¹ * γL * β g)⁻¹ * ((γR)⁻¹ * ηR g)⁻¹) *
            (ηL g)⁻¹ * γL) := by
          rw [c3.eq]; group
      _ = _ := by rw [c1.eq]; simp only [movedAut]; group
  refine ⟨hcL, hcR, hD.preserving, ?_⟩
  simp only [← e]
  exact (implements_comp_iff _).2 ((implements_comp_iff_of_commute fun g => (hF g).mul_right
    ((hFL _ (hD.left_mem g)).mul_right (hFR _ (hD.right_mem g))).inv_right).2 hD.implements)

omit hL hF hFL hγR in
/-- The implementers of the twists are those of the moved twists. -/
theorem implements_movedAut {g : G} (hu : hι.Implements Set.univ (coneTwist β ηR g)
      (π.comp (hι.regionAlgebra Set.univ).subtype) (u g)) :
    hι.Implements Set.univ (coneTwist β (movedAut β ηR γR) g)
      (((π.comp (F : A →⋆ₐ[ℂ] A)).comp ((γL * γR : A ≃⋆ₐ[ℂ] A) : A →⋆ₐ[ℂ] A)).comp
        (hι.regionAlgebra Set.univ).subtype) (u g) := by
  have e : (fun h => (γL * γR)⁻¹ * coneTwist β ηR g h * (γL * γR)) =
      coneTwist β (movedAut β ηR γR) g := funext fun h => by
    have hc := hι.commute_of_supportedAut hγL
      (hι.supportedAut_mono hR (hD.coneTwist_mem g h)) hdis
    rw [coneTwist_movedAut, mul_assoc, ← mul_assoc _ γL, ← hc.eq]
    group
  rw [← e]
  exact (implements_comp_iff _).2
    ((implements_comp_iff_of_commute fun h => hFR _ (hD.coneTwist_mem g h)).2 hu)

end SharedLemmas.Quantum.Lattice.IsConeData
