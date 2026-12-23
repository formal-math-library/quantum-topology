/-
Classification of the centered structures on the regular bimodule category of a central
algebra.
-/
import Canon.Lemmas.PrTensor.CenteredTwist
import Canon.Lemmas.PrTensor.HalfBraidingTwist

/-!
# Centered structures on the regular bimodule category

Let `C` be an `A`–`B`-central algebra with central functor `F_C`. The centered structures on
`C` as a bimodule category over itself are the twists of the identity centered bimodule
category `CenteredBimod.regular C`, whose centered structure is given by the half-braidings
of `F_C`, by the monoidal natural automorphisms `θ` of `F_C`, and different automorphisms
give different centered structures. In particular the identity centered bimodule category is
the only one of them whose automorphism is the identity.

## Main results

* `PrTensor.CenteredBimod.exists_eq_regular_twist`: every centered bimodule category on the
  regular bimodule category is a twist of `CenteredBimod.regular C`.
* `PrTensor.CenteredBimod.regular_twist_injective`: the twist determines the automorphism.
* `PrTensor.CenteredBimod.existsUnique_eq_regular_twist`: both together.
* `PrTensor.CenteredBimod.regular_twist_eq_regular_iff`: the twist by `θ` is
  `CenteredBimod.regular C` only for the identity automorphism.
-/

namespace PrTensor

open CategoryTheory MonoidalCategory

universe u

variable {k : Type u} [Field k] {A B : BrTensCat k}

namespace CenteredBimod

/-- Every centered bimodule category whose underlying bimodule category is the regular
bimodule category of a central algebra `C` is the identity centered bimodule category of `C`
twisted by a monoidal natural automorphism of the central functor. -/
theorem exists_eq_regular_twist (C : CentralAlg A B) (M : CenteredBimod C C)
    (hM : M.toBimodCatB = BimodCatB.regular C.toTensCat) :
    ∃ (θ : C.functor ≅ C.functor) (_ : NatTrans.IsMonoidal θ.hom),
      M = (regular C).twist θ := by
  obtain ⟨Mb, cent, hnat, hleft, hright, htensor⟩ := M
  dsimp only at hM
  subst hM
  obtain ⟨θ, hθ, h⟩ := PrTensorLemmas.exists_iso_eq_whiskerRight_comp_halfBraiding C.functor
    cent (fun f g => hnat f g) (fun p c m => hleft p c m) (fun p m d => hright p m d)
    (fun p q m => htensor p q m)
  refine ⟨θ, hθ, ?_⟩
  unfold twist regular
  congr 1
  funext p m
  apply Iso.ext
  exact h p m

/-- Twists of the identity centered bimodule category of a central algebra by different
monoidal natural automorphisms of the central functor are different. -/
theorem regular_twist_injective (C : CentralAlg A B) (θ θ' : C.functor ≅ C.functor)
    [NatTrans.IsMonoidal θ.hom] [NatTrans.IsMonoidal θ'.hom]
    (h : (regular C).twist θ = (regular C).twist θ') : θ = θ' := by
  apply Iso.ext
  apply PrTensorLemmas.natTrans_ext_of_whiskerRight_comp_halfBraiding
  intro p
  have h1 : HEq ((regular C).twist θ).centering ((regular C).twist θ').centering :=
    congr_arg_heq (fun M => M.centering) h
  have h2 : ((regular C).twist θ).centering p (𝟙_ C.carrier) =
      ((regular C).twist θ').centering p (𝟙_ C.carrier) :=
    congrFun (congrFun (eq_of_heq h1) p) (𝟙_ C.carrier)
  exact congrArg Iso.hom h2

/-- Classification of the centered structures on the regular bimodule category of a central
algebra `C`: each of them is the twist of the identity centered bimodule category of `C` by
exactly one monoidal natural automorphism of the central functor. -/
theorem existsUnique_eq_regular_twist (C : CentralAlg A B) (M : CenteredBimod C C)
    (hM : M.toBimodCatB = BimodCatB.regular C.toTensCat) :
    ∃! θ : C.functor ≅ C.functor, ∃ _ : NatTrans.IsMonoidal θ.hom,
      M = (regular C).twist θ := by
  obtain ⟨θ, hθ, h⟩ := exists_eq_regular_twist C M hM
  refine ⟨θ, ⟨hθ, h⟩, ?_⟩
  rintro θ' ⟨hθ', h'⟩
  exact regular_twist_injective C θ' θ (h'.symm.trans h)

/-- The twist of the identity centered bimodule category of a central algebra by a monoidal
natural automorphism `θ` of the central functor is the identity centered bimodule category
only when `θ` is the identity. -/
theorem regular_twist_eq_regular_iff (C : CentralAlg A B) (θ : C.functor ≅ C.functor)
    [NatTrans.IsMonoidal θ.hom] :
    (regular C).twist θ = regular C ↔ θ = Iso.refl C.functor := by
  have hrefl : ∀ (θ₀ : C.functor ≅ C.functor) [NatTrans.IsMonoidal θ₀.hom],
      θ₀ = Iso.refl C.functor → (regular C).twist θ₀ = regular C := by
    intro θ₀ _ h₀
    subst h₀
    unfold twist regular
    congr 1
    funext p m
    apply Iso.ext
    exact (congrArg (fun t => t ≫ ((C.functor.obj p).2.β m).hom)
      (MonoidalCategory.id_whiskerRight (C.functor.obj p).1 m)).trans (Category.id_comp _)
  constructor
  · intro h
    have inst : NatTrans.IsMonoidal (Iso.refl C.functor).hom :=
      (inferInstance : NatTrans.IsMonoidal (𝟙 C.functor))
    exact regular_twist_injective C θ (Iso.refl C.functor)
      (h.trans (hrefl (Iso.refl C.functor) rfl).symm)
  · exact hrefl θ

end CenteredBimod

end PrTensor
