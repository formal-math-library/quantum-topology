import Canon.Lemmas.ModularExtension.Minimal.Classes
import Canon.Lemmas.ModularExtension.Minimal.Model
import Canon.Lemmas.ModularExtension.Minimal.Ratio
import Canon.Lemmas.ModularExtension.Minimal.DiagonalProduct
import Canon.Lemmas.ModularExtension.Mext.SVecEmbedding
import Canon.Lemmas.TensorCat.VecG.SVecBridge

/-!
# The classes of minimal extensions of a slightly degenerate category as a torsor

A relative product over `sVec` of a minimal extension of a slightly degenerate category `C` and
one of `sVec` is again a minimal extension of `C`, one exists, and the phase of the Gauss sum is
multiplicative.  As the phase separates the classes of `C` and those of `sVec`, and the quotient
of two phases of extensions of `C` is a sixteenth root of unity, the relative product is a free
transitive action of the group of classes of `sVec` on the classes of `C`.

* `TensorCat.MinimalMext.phase`: the phase as a function of classes.
* `TensorCat.MinimalExtension.exists_isCondensable_relative`,
  `TensorCat.MinimalExtension.exists_isRelativeProductOverSVec_of_isSlightlyDegenerate`: the
  algebra and the existence of relative products.
* `TensorCat.IsRelativeProductOverSVec.isMinimalExtension`,
  `TensorCat.IsRelativeProductOverSVec.gaussPhase_eq_mul`: the properties of relative products.
* `TensorCat.MinimalExtension.exists_mulAction`: the free transitive action.
-/

universe u u₁ u₂ u₃

namespace TensorCat

open CategoryTheory MonoidalCategory Limits

variable {C : Type u} [Category.{0} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [BraidedCategory C]

/-- The phase of the Gauss sum as a function of classes of minimal extensions. -/
noncomputable def MinimalMext.phase : MinimalMext C → ℂ :=
  Quot.lift (fun E : MinimalExtension C => gaussPhase E.carrier)
    fun _ _ h => h.isBraidedEquivalent.gaussPhase_eq

/-- A slightly degenerate category has an embedding of super vector spaces onto its Müger
centre. -/
theorem IsSlightlyDegenerate.exists_embedding_sVec [IsFusion ℂ C]
    (h : IsSlightlyDegenerate ℂ C) :
    ∃ (η : SVec.1 ⥤ C) (_ : η.Braided), η.Additive ∧ η.Linear ℂ ∧ η.Full ∧ η.Faithful ∧
      mugerCenter C = η.essImage :=
  SVec.exists_embedding_of_isBraidedEquivalent (h.trans VecG.isBraidedEquivalent_sVec)

section Unbundled

variable [IsFusion ℂ C]
  {M : Type u₁} [Category.{0} M] [Preadditive M] [Linear ℂ M] [MonoidalCategory M]
  [BraidedCategory M]
  {K : Type u₂} [Category.{0} K] [Preadditive K] [Linear ℂ K] [MonoidalCategory K]
  [BraidedCategory K]
  {Z : Type u₃} [Category.{0} Z] [Preadditive Z] [Linear ℂ Z] [MonoidalCategory Z]
  [BraidedCategory Z]
  {ι : C ⥤ M} [ι.Braided] {ι' : SVec.1 ⥤ K} [ι'.Braided] {j : C ⥤ Z} [j.Braided]

/-- A relative product over `sVec` of minimal extensions is a minimal extension. -/
theorem IsRelativeProductOverSVec.isMinimalExtension [ι.Additive] [ι.Linear ℂ] [ι.Full]
    [ι.Faithful] [ι'.Additive] [ι'.Linear ℂ] [ι'.Full] [ι'.Faithful] (hι : IsMinimalExtension ι)
    (hι' : IsMinimalExtension ι') (h : IsRelativeProductOverSVec ι ι' j) :
    IsMinimalExtension j := by
  obtain ⟨η, _, _, _, _, _, hη, hd⟩ := h
  obtain ⟨hψm, -, ⟨eψ⟩, hψ⟩ := SVec.fermion_of_embedding η hη
  exact hd.isMinimalExtension_of_transparent hι hι' hψm eψ hψ

omit [IsFusion ℂ C] in
/-- The phase of a relative product over `sVec` is the product of the phases. -/
theorem IsRelativeProductOverSVec.gaussPhase_eq_mul [ι.Additive] [ι.Linear ℂ] [ι.Full]
    [ι.Faithful] [ι'.Additive] [ι'.Linear ℂ] [ι'.Full] [ι'.Faithful] [IsFusion ℂ M] [IsFusion ℂ K]
    [IsFusion ℂ Z] (hM : HasTrivialMugerCenter M) (hK : HasTrivialMugerCenter K)
    (h : IsRelativeProductOverSVec ι ι' j) : gaussPhase Z = gaussPhase M * gaussPhase K := by
  obtain ⟨η, _, _, _, _, _, -, hd⟩ := h
  exact hd.gaussPhase_eq_mul hM hK

end Unbundled

namespace MinimalExtension

variable [IsFusion ℂ C]

/-- The algebra on `𝟙 ⊕ T (ι ψ, κ f)` for a minimal extension `(M, ι)` of `C` and one `(N, κ)`
of `sVec`. -/
theorem exists_isCondensable_relative (E₁ : MinimalExtension C)
    (E₂ : MinimalExtension SVec.1) (η : SVec.1 ⥤ C) [η.Braided] [η.Additive] [η.Linear ℂ]
    [η.Full] [η.Faithful] (hη : mugerCenter C = η.essImage) {P : Type u₃} [Category.{0} P]
    [Preadditive P] [Linear ℂ P] [MonoidalCategory P] [BraidedCategory P] [MonoidalPreadditive P]
    [MonoidalLinear ℂ P] {T : E₁.carrier × E₂.carrier ⥤ P} [T.Monoidal]
    (hT : IsDeligneProduct ℂ T) (hT' : IsProdBraided T) :
    ∃ (A : P) (_ : MonObj A) (_ : IsCommMonObj A), IsCondensable ℂ A ∧
      (∃ (b : BinaryBicone (𝟙_ P) (T.obj (E₁.ι.obj (η.obj SVec.fermion),
            E₂.ι.obj SVec.fermion))) (e : A ≅ b.pt), Nonempty b.IsBilimit ∧
          MonObj.one (X := A) ≫ e.hom = b.inl ∧
          ∃ φ : T.obj (E₁.ι.obj (η.obj SVec.fermion), E₂.ι.obj SVec.fermion) ⊗
              T.obj (E₁.ι.obj (η.obj SVec.fermion), E₂.ι.obj SVec.fermion) ≅ 𝟙_ P,
            ((b.inr ≫ e.inv) ⊗ₘ (b.inr ≫ e.inv)) ≫ MonObj.mul (X := A) =
              φ.hom ≫ MonObj.one (X := A)) ∧
      ∀ c : C, Centralize (T.obj (E₁.ι.obj c, 𝟙_ E₂.carrier)) A := by
  obtain ⟨hψm, hβ, ⟨eψ⟩, -⟩ := SVec.fermion_of_embedding η hη
  obtain ⟨ey⟩ := nonempty_map_fermion_tensor_iso_unit E₂.ι
  exact hT.exists_isCondensable_map_fermion hT' (IsFusion.unit_end (k := ℂ) (C := E₁.carrier))
    (IsFusion.unit_end (k := ℂ) (C := E₂.carrier)) E₁.ι hψm hβ eψ
    (hom_unit_obj_eq_zero_of_full E₁.ι
      (hom_unit_obj_eq_zero_of_full η SVec.hom_unit_fermion_eq_zero))
    ey (braiding_map_fermion E₂.ι)

attribute [local instance] matCompletionLinear

open DeligneProduct

/-- A minimal extension of a slightly degenerate category and one of `sVec` have a relative
product over `sVec`. -/
theorem exists_isRelativeProductOverSVec_of_isSlightlyDegenerate
    (hC : IsSlightlyDegenerate ℂ C) (E₁ : MinimalExtension C) (E₂ : MinimalExtension SVec.1) :
    ∃ E₃ : MinimalExtension C, IsRelativeProductOverSVec E₁.ι E₂.ι E₃.ι := by
  obtain ⟨η, _, hηa, hηl, hηf, hηff, hη⟩ := hC.exists_embedding_sVec
  have := IsMultitensor.monoidalPreadditiveB (k := ℂ) (C := E₁.carrier)
  have := IsMultitensor.monoidalLinear (k := ℂ) (C := E₁.carrier)
  have := IsMultitensor.monoidalPreadditiveB (k := ℂ) (C := E₂.carrier)
  have := IsMultitensor.monoidalLinear (k := ℂ) (C := E₂.carrier)
  let _ := DeligneProduct.isFusion E₁.carrier E₂.carrier
  have := IsMultitensor.monoidalPreadditiveB (k := ℂ)
    (C := DeligneProduct ℂ E₁.carrier E₂.carrier)
  have := IsMultitensor.monoidalLinear (k := ℂ) (C := DeligneProduct ℂ E₁.carrier E₂.carrier)
  have := IsMultitensor.hasCoequalizers ℂ (DeligneProduct ℂ E₁.carrier E₂.carrier)
  have := IsMultitensor.preservesColimits_tensorLeft ℂ
    (C := DeligneProduct ℂ E₁.carrier E₂.carrier)
  have := IsMultitensor.preservesColimits_tensorRight ℂ
    (C := DeligneProduct ℂ E₁.carrier E₂.carrier)
  have hT := isDeligneProduct_box ℂ E₁.carrier E₂.carrier
  have hT' := isProdBraided_box ℂ E₁.carrier E₂.carrier
  obtain ⟨hψm, -, ⟨eψ⟩, hψ⟩ := SVec.fermion_of_embedding η hη
  obtain ⟨A, _, _, hA, ⟨b, e, ⟨hb⟩, hone, φ, hφ⟩, h⟩ :=
    exists_isCondensable_relative E₁ E₂ η hη hT hT'
  let _ := Functor.constUnitMonoidalB C (D := E₂.carrier)
  let _ := prodConstCompBraided E₁.ι (box ℂ E₁.carrier E₂.carrier) hT'
  have hj := E₁.isMinimalExtension.freeFunctor_diagonal E₂.isMinimalExtension hψm eψ hψ hT hT'
    A h hA b hb e hone φ hφ
  obtain ⟨E, hE⟩ := hj.exists_minimalExtension_isEquivalentExtension
  exact ⟨E, η, inferInstance, hηa, hηl, hηf, hηff, hη,
    (IsDiagonalCondensation.of_localMod E₂.ι _ hT hT' A hA b hb e φ h).of_isEquivalentExtension
      hE⟩

/-- The phase of a minimal extension of `sVec` is the inverse of its invariant root. -/
theorem phase_eq_inv_classEquiv (g : MinimalMext SVec.1) :
    MinimalMext.phase g = (((classEquiv g : ℂˣ) : ℂ))⁻¹ := by
  induction g using Quot.ind with | _ E => ?_
  exact E.isMinimalExtension.gaussPhase_eq_inv E.isInvariant_invariantRoot

variable [RightRigidCategory C]

/-- **The torsor.**  For a slightly degenerate category `C` and a group law on the classes of
`sVec` given by relative products, the relative product is a free transitive action of that
group on the classes of `C`. -/
theorem exists_mulAction (hC : IsSlightlyDegenerate ℂ C) [CommGroup (MinimalMext SVec.1)]
    (hG : ∀ (x y : MinimalMext SVec.1) (E₁ E₂ E₃ : MinimalExtension SVec.1), Quot.mk _ E₁ = x →
      Quot.mk _ E₂ = y → IsRelativeProductOverSVec E₁.ι E₂.ι E₃.ι → x * y = Quot.mk _ E₃) :
    ∃ _ : MulAction (MinimalMext SVec.1) (MinimalMext C),
      (∀ (g : MinimalMext SVec.1) (x : MinimalMext C) (E₁ E₃ : MinimalExtension C)
          (E₂ : MinimalExtension SVec.1), Quot.mk _ E₁ = x → Quot.mk _ E₂ = g →
        IsRelativeProductOverSVec E₁.ι E₂.ι E₃.ι → g • x = Quot.mk _ E₃) ∧
      ∀ x y : MinimalMext C, ∃! g : MinimalMext SVec.1, g • x = y := by
  have hinj : ∀ x y : MinimalMext C, x.phase = y.phase → x = y := by
    intro x y h
    induction x using Quot.ind with | _ E => ?_
    induction y using Quot.ind with | _ E' => ?_
    exact Quot.sound (IsMinimalExtension.isEquivalentExtension_of_gaussPhase_eq hC
      E.isMinimalExtension E'.isMinimalExtension h)
  have hmul : ∀ g g' : MinimalMext SVec.1, (g * g').phase = g.phase * g'.phase := by
    intro g g'
    induction g using Quot.ind with | _ E₁ => ?_
    induction g' using Quot.ind with | _ E₂ => ?_
    obtain ⟨E₃, h₃⟩ := exists_isRelativeProductOverSVec E₁ E₂
    rw [hG _ _ E₁ E₂ E₃ rfl rfl h₃]
    exact h₃.gaussPhase_eq_mul E₁.isMinimalExtension.hasTrivialMugerCenter
      E₂.isMinimalExtension.hasTrivialMugerCenter
  have hne : ∀ g : MinimalMext SVec.1, g.phase ≠ 0 := by
    intro g
    induction g using Quot.ind with | _ E => ?_
    exact gaussPhase_ne_zero E.isMinimalExtension.hasTrivialMugerCenter
  have hone : (1 : MinimalMext SVec.1).phase = 1 :=
    (mul_eq_right₀ (hne 1)).1 (by rw [← hmul, one_mul])
  have hex : ∀ (g : MinimalMext SVec.1) (x : MinimalMext C),
      ∃ y : MinimalMext C, y.phase = x.phase * g.phase := by
    intro g x
    induction g using Quot.ind with | _ E₂ => ?_
    induction x using Quot.ind with | _ E₁ => ?_
    obtain ⟨E₃, h₃⟩ := exists_isRelativeProductOverSVec_of_isSlightlyDegenerate hC E₁ E₂
    exact ⟨Quot.mk _ E₃, h₃.gaussPhase_eq_mul E₁.isMinimalExtension.hasTrivialMugerCenter
      E₂.isMinimalExtension.hasTrivialMugerCenter⟩
  choose act hact using hex
  let A : MulAction (MinimalMext SVec.1) (MinimalMext C) :=
    { smul := act
      one_smul := fun x => hinj _ _ ((hact 1 x).trans (by rw [hone, mul_one]))
      mul_smul := fun g g' x => hinj _ _ (by
        change (act (g * g') x).phase = (act g (act g' x)).phase
        rw [hact, hact, hact, hmul]
        ring) }
  refine ⟨A, fun g x E₁ E₃ E₂ hx hg h => hinj _ _ ?_, fun x y => ?_⟩
  · refine (hact g x).trans ?_
    subst hx hg
    exact (h.gaussPhase_eq_mul E₁.isMinimalExtension.hasTrivialMugerCenter
      E₂.isMinimalExtension.hasTrivialMugerCenter).symm
  · obtain ⟨ξ, hξ, hy⟩ : ∃ ξ : ℂ, ξ ^ 16 = 1 ∧ y.phase = ξ * x.phase := by
      induction x using Quot.ind with | _ E => ?_
      induction y using Quot.ind with | _ E' => ?_
      obtain ⟨ξ, hξ, h, -⟩ := IsMinimalExtension.exists_gaussPhase_eq_mul_and hC
        E.isMinimalExtension E'.isMinimalExtension
      exact ⟨ξ, hξ, h⟩
    have hξ0 : x.phase ≠ 0 := by
      induction x using Quot.ind with | _ E => ?_
      exact gaussPhase_ne_zero E.isMinimalExtension.hasTrivialMugerCenter
    let g : MinimalMext SVec.1 :=
      classEquiv.symm (rootsOfUnity.mkOfPowEq ξ⁻¹ (by rw [inv_pow, hξ, inv_one]))
    have hg : g.phase = ξ := by
      rw [phase_eq_inv_classEquiv, Equiv.apply_symm_apply, rootsOfUnity.coe_mkOfPowEq, inv_inv]
    refine ⟨g, hinj _ _ ((hact g x).trans (by rw [hg, hy, mul_comm])), fun g' hg' => ?_⟩
    have h' : g'.phase = g.phase := mul_left_cancel₀ hξ0 ((hact g' x).symm.trans
      ((congrArg MinimalMext.phase hg').trans (hy.trans (by rw [hg, mul_comm]))))
    rw [phase_eq_inv_classEquiv, phase_eq_inv_classEquiv, inv_inj] at h'
    exact classEquiv.injective (Subtype.ext (Units.ext h'))

end MinimalExtension

end TensorCat
