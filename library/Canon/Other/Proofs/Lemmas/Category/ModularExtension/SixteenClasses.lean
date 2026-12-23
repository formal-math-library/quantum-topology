import Canon.Other.Proofs.Lemmas.Category.ModularExtension.GluingLocal
import Canon.Other.Proofs.Lemmas.Category.ModularExtension.OddBoson
import Canon.Other.Proofs.Lemmas.Category.ModularExtension.SixteenFoldExtension
import Canon.Other.Proofs.Lemmas.Category.ModularExtension.Transitivity

/-!
# The central charge determines an extension

Two minimal modular extensions with positive dimensions of a super-modular category are equivalent
when their central charges agree. With stackings of unitary extensions there are thus sixteen
classes of unitary extensions once there is one.
-/

noncomputable section

open CategoryTheory MonoidalCategory

namespace Canon

universe v u v' u'

variable {B : Type u} [Category.{v} B] [Abelian B] [Linear ℂ B] [MonoidalCategory B]
  [MonoidalPreadditive B] [MonoidalLinear ℂ B] [RigidCategory B] [BraidedCategory B]
  [RibbonCategory B] [IsFusionCategory ℂ B]

/-- Two extensions with positive dimensions of a super-modular category are equivalent when their
central charges agree. -/
theorem MinimalModularExtension.isEquivalent_of_charge (hpos : HasPositiveDimensions B)
    (hB : HasSuperVectorMuegerCentre B) (M' M : MinimalModularExtension B)
    (hM' : letI := M'.ribbon; HasPositiveDimensions M'.carrier)
    (hM : letI := M.ribbon; HasPositiveDimensions M.carrier)
    (heq : (letI := M'.ribbon; multiplicativeCentralCharge M'.carrier) =
      (letI := M.ribbon; multiplicativeCentralCharge M.carrier)) : M'.IsEquivalent M := by
  obtain ⟨f, hf, hfc, hall⟩ := hB
  obtain ⟨Q, _, _, _, _, _, _, _, _, _, _, J', _, _, _, _, _, J, _, _, _, _, _, e, L, _, _, _, t,
      h⟩ :=
    M'.exists_isGluing M hpos hM' hM
  obtain ⟨θ, -, -, hb⟩ := h.exists_charge_ratio hf hfc hall hM' hM
  obtain ⟨p, hp', hp, b, ⟨r⟩⟩ := hb heq
  exact h.isEquivalent_of_boson hf hfc hall hM' hM p hp' hp b r

variable {E : Type u'} [Category.{v'} E] [Abelian E] [Linear ℂ E] [MonoidalCategory E]
  [MonoidalPreadditive E] [MonoidalLinear ℂ E] [RigidCategory E] [BraidedCategory E]
  [IsFusionCategory ℂ E]

/-- Any two unitary extensions of a super-modular category differ by a stacking with an extension
of super vector spaces, if such stackings exist. -/
theorem MinimalModularExtension.exists_isStacking_eq (hE : IsSuperVectorCategory E)
    (hB : IsSuperModular B)
    (hstack : ∀ (M : {M : MinimalModularExtension B // M.IsUnitaryExtension})
      (N : {M : MinimalModularExtension E // M.IsUnitaryExtension}),
      ∃ P : {M : MinimalModularExtension B // M.IsUnitaryExtension}, M.1.IsStacking N.1 P.1)
    (M M' : {M : MinimalModularExtension B // M.IsUnitaryExtension}) :
    ∃ N : {M : MinimalModularExtension E // M.IsUnitaryExtension}, M.1.IsStacking N.1 M'.1 := by
  obtain ⟨-, -, hpos, hsv⟩ := hB
  obtain ⟨f, hf, hfc, hall⟩ := id hsv
  obtain ⟨θ, hθ, hξ⟩ := M'.1.exists_charge_ratio hpos hf hfc hall M.1 M'.2.2 M.2.2
  obtain ⟨N, hN, hNθ⟩ := hE.exists_extension (θ := θ)
    (mul_self_eq_one_iff.1 (by rw [← hθ]; ring))
  obtain ⟨P, hP⟩ := hstack M ⟨N, hN⟩
  refine ⟨⟨N, hN⟩, hP.of_isEquivalent (P.1.isEquivalent_of_charge hpos hsv M'.1 P.2.2 M'.2.2 ?_)⟩
  rw [hP.multiplicativeCentralCharge_eq M.2.2 hN.2 P.2.2, hξ, hNθ, mul_comm]

/-- A super-modular category with stackings of unitary extensions has sixteen classes of them
once it has one. -/
theorem MinimalModularExtension.card_unitaryMext_of_stacking (hE : IsSuperVectorCategory E)
    (hB : IsSuperModular B)
    (hstack : ∀ (M : {M : MinimalModularExtension B // M.IsUnitaryExtension})
      (N : {M : MinimalModularExtension E // M.IsUnitaryExtension}),
      ∃ P : {M : MinimalModularExtension B // M.IsUnitaryExtension}, M.1.IsStacking N.1 P.1)
    (hext : ∃ M : MinimalModularExtension B, M.IsUnitaryExtension) :
    Nat.card (UnitaryMext B) = 16 := by
  obtain ⟨-, -, hpos, hsv⟩ := hB
  refine card_unitaryMext_eq_sixteen_of_charge (E := E) (fun θ hθ => ?_) hstack (fun M M' => ?_)
    (fun M M' h => M'.1.isEquivalent_of_charge hpos hsv M.1 M'.2.2 M.2.2 h) hext
  · refine hE.exists_extension ?_
    exact mul_self_eq_one_iff.1 (by rw [← hθ]; ring)
  · obtain ⟨f, hf, hfc, hall⟩ := hsv
    exact M'.1.exists_charge_ratio hpos hf hfc hall M.1 M'.2.2 M.2.2

end Canon
