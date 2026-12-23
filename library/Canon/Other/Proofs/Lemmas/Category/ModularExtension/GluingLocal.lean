import Canon.Other.Proofs.Lemmas.Category.ModularExtension.GluingSectors
import Canon.Other.Proofs.Lemmas.Category.ModularExtension.LocalSector
import Canon.Other.Proofs.Lemmas.Category.ModularExtension.StackingTorsor

/-!
# Central charges of two glued extensions

A gluing of two minimal modular extensions of a super-modular category satisfies the conditions on
local modules: the central charges differ by a sixteenth root of unity, and when they agree some
pair of odd objects carries a local boson.
-/

noncomputable section

open CategoryTheory MonoidalCategory Limits

namespace Canon

universe v u v₁ u₁

open CentralAlgebra (centralOf)

variable {B : Type u} [Category.{v} B] [Abelian B] [Linear ℂ B] [MonoidalCategory B]
  [MonoidalPreadditive B] [MonoidalLinear ℂ B] [RigidCategory B] [BraidedCategory B]
  [IsFusionCategory ℂ B] {f : B}
  {M' M : MinimalModularExtension B} {Q : Type u₁} [Category.{v₁} Q] [Abelian Q]
  [Linear ℂ Q] [MonoidalCategory Q] [MonoidalPreadditive Q] [MonoidalLinear ℂ Q] [RigidCategory Q]
  [BraidedCategory Q] [RibbonCategory Q] [IsFusionCategory ℂ Q]
  {J' : M'.carrier ⥤ Q} [J'.Braided] [J'.Additive]
  {J : M.carrier ⥤ Q} [J.Monoidal] [J.Additive] [J.Faithful]
  {e : SimpleClass M'.carrier × SimpleClass M.carrier ≃ SimpleClass Q} {L : Q} [MonObj L]
  [IsCommMonObj L] [ExactPairing L L] {t : L ⟶ 𝟙_ Q}

/-- In a gluing of two extensions with positive dimensions of a super-modular category, their
central charges differ by a sixteenth root of unity, the twist of a local module on a pair of odd
objects; when they agree, such a pair carries a local boson. -/
theorem IsGluing.exists_charge_ratio
    (h : letI := M'.ribbon; letI := M.ribbon; IsGluing M'.incl M.incl J' J e L t)
    (hf : IsFermion f) (hfc : muegerCentre B f)
    (hall : ∀ X : B, Simple X → muegerCentre B X → Nonempty (X ≅ 𝟙_ B) ∨ Nonempty (X ≅ f))
    (hM' : letI := M'.ribbon; HasPositiveDimensions M'.carrier)
    (hM : letI := M.ribbon; HasPositiveDimensions M.carrier) :
    letI := M'.ribbon; letI := M.ribbon
    ∃ θ : ℂ, θ ^ 16 = 1 ∧
      multiplicativeCentralCharge M'.carrier = θ * multiplicativeCentralCharge M.carrier ∧
      (multiplicativeCentralCharge M'.carrier = multiplicativeCentralCharge M.carrier →
        ∃ p : SimpleClass M'.carrier × SimpleClass M.carrier,
          ¬ M'.incl.essImage p.1.rep ∧ ¬ M.incl.essImage p.2.rep ∧
          ∃ b : BosonData (LocalModules L),
            Nonempty (Retract b.obj.obj
              ((ModuleCompletion.free (centralOf L)).obj (e p).rep))) := by
  classical
  let := M'.ribbon
  let := M.ribbon
  have : Finite (SimpleClass B) := IsMultifusionCategory.finite_simpleClass (k := ℂ)
  let := Fintype.ofFinite (SimpleClass B)
  have hfM := M.isFermion_incl_obj hf (have := hf.simple; finrank_endomorphism_simple_eq_one ℂ f)
  obtain ⟨p, hp1, hp2, he, hξ⟩ := M'.exists_local_idempotent_and_charge_ratio M J' J e h.rep_iso L
    h.twist_algebra hf hfc hall hM hM' h.twist_eq h.separable h.evaluation_eq h.hopfLink_eq
    h.essImage_of_multiplicity_ne_zero h.nonempty_free_iso
  obtain ⟨h16, hbos⟩ := M'.exists_local_twist_pow_sixteen M J' J e h.rep_iso L
    (fun q hq => (h.eq_unitClass_iff q hq).1) h.finrank_hom_unit hf hall
    (h.centralizes_algebra hfc).2 (h.centralizes_algebra hfc).1
    (h.monodromy_fermion_right M' M hf hfc hall hM) (h.monodromy_fermion_left M' M hf hfc hall hM')
    h.nonempty_free_iso (fun d _ hd => h.muegerCentre_of_centralizes hd)
    (h.braiding_self_eq_neg hfM.braiding_self) h.separable h.twist_algebra h.pos p hp2 he
  refine ⟨_, h16, hξ, fun heq => ⟨p, hp1, hp2, hbos ?_⟩⟩
  refine mul_right_cancel₀ (M.multiplicativeCentralCharge_ne_zero hM) ?_
  rw [← hξ, heq, one_mul]

/-- The central charges of two extensions with positive dimensions of a super-modular category
differ by a sixteenth root of unity. -/
theorem MinimalModularExtension.exists_charge_ratio [RibbonCategory B]
    (hpos : HasPositiveDimensions B) (hf : IsFermion f) (hfc : muegerCentre B f)
    (hall : ∀ X : B, Simple X → muegerCentre B X → Nonempty (X ≅ 𝟙_ B) ∨ Nonempty (X ≅ f))
    (M' M : MinimalModularExtension B) (hM' : letI := M'.ribbon; HasPositiveDimensions M'.carrier)
    (hM : letI := M.ribbon; HasPositiveDimensions M.carrier) :
    letI := M'.ribbon; letI := M.ribbon
    ∃ θ : ℂ, θ ^ 16 = 1 ∧
      multiplicativeCentralCharge M'.carrier = θ * multiplicativeCentralCharge M.carrier := by
  obtain ⟨Q, _, _, _, _, _, _, _, _, _, _, J', _, _, _, _, _, J, _, _, _, _, _, e, L, _, _, _, t,
    h⟩ :=
    M'.exists_isGluing M hpos hM' hM
  obtain ⟨θ, h1, h2, -⟩ := h.exists_charge_ratio hf hfc hall hM' hM
  exact ⟨θ, h1, h2⟩

end Canon
