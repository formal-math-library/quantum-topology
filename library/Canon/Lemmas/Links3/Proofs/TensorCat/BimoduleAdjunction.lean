import Canon.BraidedDualizability.RigidBrTens.Proofs.TwoAdjunctions
import Canon.Lemmas.Links3.Proofs.TensorCat.LeftZigzagData
import Canon.Lemmas.Links3.Proofs.TensorCat.RightZigzagData
import Canon.Lemmas.Links3.Proofs.TensorCat.UnitConstraint

/-!
# Adjunctions of centred bimodules

An adjunction of two centred bimodule categories can be given by presented composites with a unit
and a counit whose zigzags, built from unit constraints, associativity equivalences and induced
functors, are isomorphic to identities. It can also be given by balanced functors on generators with
twelve coherence laws for each zigzag. The two agree over every field.

## Main results

* `Published3.Links.BimoduleAdjunction.nonempty_centeredBimoduleAdjunction`: an adjunction inside
  any sub-4-category is one on generators.
* `Published3.Links.BimoduleAdjunction.nonempty_bimoduleAdjunction_iff_centered`: two centred
  bimodule categories are adjoint in one sense exactly when they are in the other. Every centred
  bimodule of the second kind between these central algebras is of the form `centered _`
  (`BraidedDualizability.BimoduleAdjoints.exists_centered_eq`).
-/

open CategoryTheory MonoidalCategory PrTensor BraidedDualizability

open Functor.LaxRightLinear Functor.OplaxRightLinear

open scoped MonoidalLeftAction MonoidalRightAction

open Canon.Bridge.PrTensorCells

universe u

namespace Published3.Links.BimoduleAdjunction

attribute [local instance] PrTensor.sectLMonoidal PrTensor.sectRMonoidal brBraided
  bimoduleCategory carrier_monoidalPreadditive carrier_monoidalLinear leftFunctorMonoidal
  rightFunctorMonoidal algLeftMonoidal algRightMonoidal

variable {k : Type u} [Field k] {A B : BrTensCat k} {C D E : CentralAlg A B}

/-- The balanced functor that presents a composite carries the centred structures. -/
theorem carriesCentering_bimodComposite {M : CenteredBimod C D} {N : CenteredBimod D E}
    {Q : CenteredBimod C E} (c : CenteredBimod.Composite M N Q) :
    (bimodComposite c.toComposite).CarriesCentering (centered M).centeredLeft
        (centered N).centeredLeft (centered Q).centeredLeft ∧
      (bimodComposite c.toComposite).CarriesCentering (centered M).centeredRight
        (centered N).centeredRight (centered Q).centeredRight := by
  have h (p : A.carrier × B.bop.carrier) (m : M.carrier) (n : N.carrier) :=
    congrArg (· ≫ μᵣ (c.toComposite.functor.functor.obj m) n (E.functor.obj p).1)
      (c.centering_eq p m n)
  simp only [Category.assoc] at h
  constructor
  · intro (a : A.carrier) (m : M.carrier) (n : N.carrier)
    refine (h (a, 𝟙_ B.bop.carrier) m n).trans ?_
    erw [Functor.RightLinear.δᵣ_comp_μᵣ, Category.comp_id]
    rfl
  · intro (b : B.bop.carrier) (m : M.carrier) (n : N.carrier)
    refine (h (𝟙_ A.carrier, b) m n).trans ?_
    erw [Functor.RightLinear.δᵣ_comp_μᵣ, Category.comp_id]
    rfl

/-- An adjunction inside a sub-4-category gives balanced functors on generators with the laws of
both zigzags. -/
theorem nonempty_centeredBimoduleAdjunction {S : SubBrTens k} {X Y : S.Obj} {C D : S.One X Y}
    {M : S.Two C D} {N : S.Two D C} (h : BimoduleAdjunction S M N) :
    Nonempty (Canon.CenteredBimoduleAdjunction (centered M.1) (centered N.1)) := by
  obtain ⟨MN, cMN, NM, cNM, η, ε, hl, hr⟩ := h
  refine ⟨{ unitTarget := centered MN.1
            counitSource := centered NM.1
            unitBalanced := bimodComposite cMN.toComposite
            unitBalanced_universal := isBalancedDeligneKellyProduct_bimodComposite _
            unitBalanced_left := (carriesCentering_bimodComposite cMN).1
            unitBalanced_right := (carriesCentering_bimodComposite cMN).2
            counitBalanced := bimodComposite cNM.toComposite
            counitBalanced_universal := isBalancedDeligneKellyProduct_bimodComposite _
            counitBalanced_left := (carriesCentering_bimodComposite cNM).1
            counitBalanced_right := (carriesCentering_bimodComposite cNM).2
            unit := centeredHom η.1
            counit := centeredHom ε.1
            left_triangle := ?_
            right_triangle := ?_ }⟩
  · obtain ⟨l, r, P, Q, cP, cQ, h₁, a, h₂, hl, hr, hh₁, ha, -, -, hh₂, ⟨θ⟩⟩ := hl
    exact exists_bimoduleZigzagLeftData
      (isInducedFunctor_of_source (isInducedFunctor_id_symm (isInducedFunctor_ofLeftAction hl)) hh₁)
      ha (isInducedFunctor_of_target (isInducedFunctor_ofRightAction hr) hh₂)
      ⟨θ.hom, θ.inv, θ.hom_inv_id, θ.inv_hom_id⟩
  · obtain ⟨r, l, P, Q, cP, cQ, h₁, a, h₂, hr, hl, hh₁, ha, -, -, hh₂, ⟨θ⟩⟩ := hr
    let e : a.hom ≫ a.inv ≫ h₂.1 ≅ h₂.1 :=
      (Bicategory.associator a.hom a.inv h₂.1).symm ≪≫
        Bicategory.whiskerRightIso a.unit.symm h₂.1 ≪≫ Bicategory.leftUnitor h₂.1
    refine exists_bimoduleZigzagRightData
      (isInducedFunctor_of_source (isInducedFunctor_id_symm (isInducedFunctor_ofRightAction hr))
        hh₁) ha (h₂ := (a.inv ≫ h₂.1).toHom) ?_ ⟨θ.hom, θ.inv, θ.hom_inv_id, θ.inv_hom_id⟩
    exact TensorCat.IsInducedFunctor.of_iso ⟨e.inv, e.hom, e.inv_hom_id, e.hom_inv_id⟩
      (isInducedFunctor_of_target (isInducedFunctor_ofLeftAction hl) hh₂)

/-- **The two notions of an adjunction of centred bimodules agree**: one exists by zigzags of
composites exactly when one exists by balanced functors on generators. -/
theorem nonempty_bimoduleAdjunction_iff_centered (M : CenteredBimod C D) (N : CenteredBimod D C) :
    Nonempty (BimoduleAdjunction (⊤ : SubBrTens k) (X := ⟨A, trivial⟩) (Y := ⟨B, trivial⟩)
        (C := ⟨C, trivial⟩) (D := ⟨D, trivial⟩) ⟨M, trivial⟩ ⟨N, trivial⟩) ↔
      Nonempty (Canon.CenteredBimoduleAdjunction (centered M) (centered N)) := by
  refine ⟨fun ⟨h⟩ => nonempty_centeredBimoduleAdjunction h, fun ⟨h⟩ => ?_⟩
  obtain ⟨d⟩ := RigidCells.nonempty_data h
  refine exists_bimoduleAdjunction_of_data d ⟨trivial, trivial, trivial, trivial⟩
    (fun _ => ⟨trivial, trivial⟩) (fun P Q cP cQ h₁ a h₂ hh₁ ha hh₂ => ?_)
    fun P Q cP cQ h₁ a h₂ hh₁ ha hh₂ => ?_
  · obtain ⟨z, hz⟩ := d.left_triangle
    exact nonempty_left_zigzag z hz cP cQ hh₁ ha hh₂
  · obtain ⟨z, hz⟩ := d.right_triangle
    exact nonempty_right_zigzag z hz cP cQ hh₁ ha hh₂

end Published3.Links.BimoduleAdjunction
