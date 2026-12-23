import Canon.Lemmas.MainEquivalence.Push.DivisorSteps
import Canon.Lemmas.MainEquivalence.Push.Untwist
import Canon.Lemmas.MainEquivalence.VacuumCharacter.CentralPoints

/-!
# The lines of the simple roots and central pushes

The simple roots are trivial on the centre of the Borel subgroup. So a torus bundle and its push
along a section of a line for a central cocharacter have the same lines of the simple roots.

## Main results

* `MainEquivalence.comp_characterMap_of_isCentralPoint`: simple roots and central cocharacters.
* `MainEquivalence.TypePush.nonempty_associatedBundle_iso`: the lines of a push.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry Opposite
open BunUnipotent ClassicalLanglands HopfAlgebra HopfAlgebra.BorelTorus LanglandsTheory.BunPicard
open LanglandsStatement
open AlgebraicGeometry.Scheme (LineClass)
open AlgebraicGeometry.SchemeTorsor (IsCentralPoint)
open SatakeTheory.Tori (lineClassAlong power)
open scoped TensorProduct

attribute [local instance] StatementNotions.isAffineHom_asOver StatementNotions.flat_asOver
  StatementNotions.locallyOfFinitePresentation_asOver HopfAlgebra.finiteType_addMonoidAlgebra

namespace MainEquivalence

/-- A contraction compatible with a trivial one along a split homomorphism is trivial. -/
theorem Contraction.IsCompatible.act_eq_snd {k : Type u} [CommRing k]
    {P M : Over (Spec (CommRingCat.of k))} [GrpObj P] [GrpObj M] {c : Contraction P}
    {c' : Contraction M} {π : P ⟶ M} (h : c.IsCompatible c' π) {σ : M ⟶ P} (hσ : σ ≫ π = 𝟙 M)
    (hc : c.act = snd _ _) : c'.act = snd _ _ := by
  have h' := lineMonoid k ◁ σ ≫= h.act_comp
  rw [hc, whiskerLeft_snd_assoc, hσ, ← MonoidalCategory.whiskerLeft_comp_assoc, hσ,
    MonoidalCategory.whiskerLeft_id, Category.id_comp] at h'
  exact h'.symm.trans (Category.comp_id _)

variable {k H Λ : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] (hH : IsReductive k H)
  [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]

include hH

/-- The cocharacter of a trivial contraction of the Borel subgroup lies in the torus. -/
theorem Contraction.IsCompatible.cocharacter_comp_torusInclusion {P : BorelTorus k H Λ}
    {r : AddMonoidAlgebra k Λ →ₐc[k] H ⧸ P.borel} (hr : ∀ f, P.productHom (r f) = f ⊗ₜ[k] 1)
    {c : Contraction P.borelGroup} {c' : Contraction P.torusGroup}
    (h : c.IsCompatible c' (groupMap r)) (hc : c.act = snd _ _) :
    c'.cocharacter ≫ P.torusInclusion = c.cocharacter := by
  rw [← h.cocharacter_comp, Category.assoc]
  exact borelProjection_comp_torusInclusion hH hr (c.isCentralPoint hc)

variable {P : Pinning k H Λ} {α : Λ} {ξ a : H ⧸ P.borel} (h : IsSimpleRootCoordinate P α ξ a)

include h

/-- **The simple roots are trivial on the central cocharacters** of the Borel subgroup. -/
theorem comp_characterMap_of_isCentralPoint {μ : lineUnits k ⟶ P.toBorelTorus.torusGroup}
    (hμ : IsCentralPoint (μ ≫ P.toBorelTorus.torusInclusion)) :
    μ ≫ characterMap k α = power k 0 := by
  let t : Multiplicative Λ →* AddMonoidAlgebra k ℤ :=
    (AddMonoidAlgebra.lift k _ Λ).symm (algHomEquivSpec.symm μ)
  have ht : charPoint (A := .of k (AddMonoidAlgebra k ℤ)) t = μ := (congrArg algHomEquivSpec
    (Equiv.apply_symm_apply _ _)).trans (algHomEquivSpec.apply_symm_apply _)
  have h₁ : t (.ofAdd α) = 1 := h.eq_one_of_isCentralPoint hH
    (A := .of k (AddMonoidAlgebra k ℤ)) (by rwa [ht])
  rw [← ht]
  refine (algHomEquivSpec_comp _ _).symm.trans (congrArg algHomEquivSpec ?_)
  refine AddMonoidAlgebra.algHom_ext' (MonoidHom.ext_mint ?_) (Subsingleton.elim _ _)
  simp [h₁, AddMonoidAlgebra.one_def, -LaurentPolynomial.single_eq_C_mul_T]

/-- **The lines of a simple root do not change under central pushes.** -/
theorem TypePush.nonempty_associatedBundle_iso {r : AddMonoidAlgebra k Λ →ₐc[k] H ⧸ P.borel}
    (hr : ∀ f, P.toBorelTorus.productHom (r f) = f ⊗ₜ[k] 1)
    {c : Contraction P.toBorelTorus.borelGroup} {c' : Contraction P.toBorelTorus.torusGroup}
    (hc : c.IsCompatible c' (groupMap r)) (hc₀ : c.act = snd _ _)
    {X : Over (Spec (CommRingCat.of k))} {F F₁ : SchemeTorsor P.toBorelTorus.torusGroup X}
    (t : TypePush c' (constantType F) (constantType F₁)) :
    Nonempty (F.associatedBundle (FDComod.character k α) ≅
      F₁.associatedBundle (FDComod.character k α)) := by
  let e : X ⟶ X ⊗ (algSpec (.of k)).obj (op (.of k k)) :=
    lift (𝟙 X) ((isTerminalAlgSpec (A := .of k k) Function.bijective_id).from X)
  have he : e ≫ fst _ _ = 𝟙 X := lift_fst _ _
  have hμ : c'.cocharacter ≫ characterMap k α = power k 0 :=
    comp_characterMap_of_isCentralPoint hH h <| by
      rw [hc.cocharacter_comp_torusInclusion hH hr hc₀]
      exact c.isCentralPoint hc₀
  have h₁ := congrArg (LineClass.along e) (along_lineClassAlong_of_pushMap
    (hc.act_eq_snd (torusInclusion_borelProjection hr) hc₀) t.map (characterMap k α) hμ)
  rw [zpow_zero, mul_one, along_lineClassAlong_pullback_fst, along_lineClassAlong_pullback_fst,
    whiskerLeft_fst, LineClass.along_along, he] at h₁
  exact ⟨(nonempty_characterLine_iso F α).some.symm ≪≫ (LineClass.mk_eq_mk_iff.1
    ((LineClass.pullback_id _).symm.trans (h₁.symm.trans (LineClass.pullback_id _)))).some ≪≫
      (nonempty_characterLine_iso F₁ α).some⟩

end MainEquivalence

end
