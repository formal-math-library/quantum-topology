import Canon.Lemmas.Algebra.LeadingKoszul.Dimension
import Canon.Lemmas.Hopf.GlobalDimension
import Canon.Lemmas.QuantumGroup.DCK.KoszulInstance
import Canon.Lemmas.QuantumGroup.DCK.SpecialisationAntipode

/-!
# The global dimension of `U_ζ`

## Main definitions

* `Uq.specHopfAlgebra`: the Hopf algebra `U_ζ` at a good value of the parameter.

## Main results

* `Uq.hasProjectiveDimensionLT_spec`: every module over `U_ζ` has a projective dimension at most
  the number of roots plus the rank.
-/

noncomputable section

open CategoryTheory

namespace QuantumGroup.Uq

variable {I : Type} [Fintype I] [DecidableEq I] {C : CartanDatum I} {k : Type} [Field k] {ζ : kˣ}
  (hC : C.IsFiniteType) (hζ : IsGoodValue C ζ)

/-- The two antipode laws of `U_ζ`. -/
theorem antipode_comulSpec (a : deConciniKacSpecialization k C ζ) :
    LinearMap.mul' k _ ((Hopf.antiHomLinear
        (deConciniKacSpecialization.exists_antipode k C ζ).choose).rTensor _
          (comulSpec hC hζ a)) = algebraMap k _ (counitSpec k C ζ a) ∧
      LinearMap.mul' k _ ((Hopf.antiHomLinear
        (deConciniKacSpecialization.exists_antipode k C ζ).choose).lTensor _
          (comulSpec hC hζ a)) = algebraMap k _ (counitSpec k C ζ a) := by
  obtain ⟨hE, hF, hK⟩ := (deConciniKacSpecialization.exists_antipode k C ζ).choose_spec
  obtain ⟨h0, hadd⟩ := deConciniKacSpecialization.K_relations k C ζ
  have hr : ∀ i, (RootDatum.rootLattice C).root i = Finsupp.single i 1 := fun _ => rfl
  have ha : a ∈ (⊤ : Subalgebra k (deConciniKacSpecialization k C ζ)) := trivial
  rw [← deConciniKacSpecialization.adjoin_eq_top] at ha
  induction ha using Algebra.adjoin_induction with
  | mem x hx =>
    obtain (⟨i, rfl⟩ | ⟨i, rfl⟩) | ⟨μ, rfl⟩ := hx
    · simp [hE, hK, hr, mul_assoc, hadd, h0]
    · simp [hF, hK, hr, ← mul_assoc, hadd, h0]
    · simp [hK, hadd, h0]
  | algebraMap r =>
    exact ⟨Hopf.antipode_left_algebraMap _ _ _ r, Hopf.antipode_right_algebraMap _ _ _ r⟩
  | add x y _ _ hx hy => simp only [map_add, hx, hy, and_self]
  | mul x y _ _ hx hy =>
    exact ⟨Hopf.antipode_left_mul _ _ _ hx.1 hy.1, Hopf.antipode_right_mul _ _ _ hx.2 hy.2⟩

/-- **The Hopf algebra `U_ζ`**, with `S E_i = -E_i K_i⁻¹`, `S F_i = -K_i F_i` and
`S K_μ = K_{-μ}`. -/
@[implicit_reducible]
def specHopfAlgebra : HopfAlgebra k (deConciniKacSpecialization k C ζ) :=
  { Bialgebra.ofAlgHom (comulSpec hC hζ) (counitSpec k C ζ) (comulSpec_coassoc hC hζ)
      (counitSpec_rTensor hC hζ) (counitSpec_lTensor hC hζ) with
    antipode := Hopf.antiHomLinear (deConciniKacSpecialization.exists_antipode k C ζ).choose
    mul_antipode_rTensor_comul := LinearMap.ext fun a => (antipode_comulSpec hC hζ a).1
    mul_antipode_lTensor_comul := LinearMap.ext fun a => (antipode_comulSpec hC hζ a).2 }

include hC hζ in
/-- **`U_ζ` has finite global dimension**, at most the number of roots plus the rank. -/
theorem hasProjectiveDimensionLT_spec {w : List I} (hw : C.IsLongestWord w) (M : Type)
    [AddCommGroup M] [Module (deConciniKacSpecialization k C ζ) M] :
    HasProjectiveDimensionLT (ModuleCat.of (deConciniKacSpecialization k C ζ) M)
      (2 * w.length + Fintype.card I + 1) := by
  let := specHopfAlgebra hC hζ
  have h := (specLeadingPBW hC hζ hw).hasProjectiveDimensionLT_augmentationModule
    (counitSpec k C ζ) fun _ => counitSpec_K _
  rw [Fintype.card_fin, ← two_mul] at h
  exact Hopf.hasProjectiveDimensionLT_of_counit (k := k) h M

end QuantumGroup.Uq

end
