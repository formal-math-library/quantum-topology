import Canon.AlgebraicGeometry.AbelianVariety.GroupVariety
import Canon.Lemmas.ClassicalLanglands.DetCohomology.Geometry.BundleLine
import Canon.Lemmas.ClassicalLanglands.Mukai.Vanishing.Trivial
import Canon.Lemmas.SatakeTheory.RankOne.ClassicalLanglands.Mukai.Vanishing

/-!
# Cohomology of non-trivial line bundles on abelian varieties pulled back to exterior squares

A non-trivial line bundle `L` on an integral abelian variety over a field with
`m^* L ≅ p^* L ⊗ q^* L` has no cohomology: it has no sections, since `L ⊗ (-1)^* L` is trivial,
and the general vanishing theorem applies.

## Main results

* `AlgebraicGeometry.forall_section_eq_zero_of_iso_exteriorTensor`
* `AlgebraicGeometry.forall_openCohomology_eq_zero_of_not_trivial`
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonObj GrpObj TopologicalSpace
  Opposite

noncomputable section

namespace SatakeTheory.RankOne.AlgebraicGeometry

open SatakeTheory.RankOne _root_.AlgebraicGeometry
open _root_.AlgebraicGeometry.Scheme Modules SatakeTheory.RankOne.AlgebraicGeometry.Scheme.Modules

set_option backward.isDefEq.respectTransparency false

set_option backward.isDefEq.respectTransparency.types false

namespace Scheme.Modules

variable {X : Scheme.{u}}

/-- A line bundle on a scheme with at most one point is trivial. -/
theorem IsInvertible.nonempty_iso_unit_of_subsingleton [Subsingleton X] {L : X.Modules}
    (hL : L.IsInvertible) : Nonempty (L ≅ SheafOfModules.unit X.ringCatSheaf) := by
  cases isEmpty_or_nonempty X with
  | inl h =>
    exact ⟨((isGenerator_of_locally (z := (0 : Γ(L, ⊤))) fun x ↦ h.elim x).exists_iso_unit).choose⟩
  | inr h =>
    obtain ⟨x⟩ := h
    obtain ⟨U, hxU, e, he⟩ := hL.exists_isGenerator x
    obtain rfl : U = ⊤ := top_le_iff.1 fun y _ ↦ by rwa [Subsingleton.elim y x]
    exact ⟨he.exists_iso_unit.choose⟩

/-- A non-zero section stays non-zero under an isomorphism of schemes. -/
theorem pullbackSection_ne_zero {Y : Scheme.{u}} (g : X ⟶ Y) [IsIso g] {L : Y.Modules}
    {s : Γ(L, ⊤)} (hs : s ≠ 0) :
    pullbackSectionHom g L (show (⊤ : X.Opens) ≤ g ⁻¹ᵁ ⊤ from le_rfl) s ≠ 0 := fun h ↦
  hs ((bijective_pullbackSection_of_isOpenImmersion g L (show (⊤ : X.Opens) ≤ g ⁻¹ᵁ ⊤ from le_rfl)
    (by rw [Scheme.Hom.image_top_eq_opensRange, Scheme.Hom.opensRange_of_isIso])).1
    (h.trans (map_zero _).symm))

end Scheme.Modules

variable {k : Type u} [Field k] {A : Over (Spec (CommRingCat.of k))} [GrpObj A]

/-- The product of an abelian variety with itself through multiplication and second projection. -/
theorem isPullback_mul_snd : IsPullback (μ[A]).left (snd A A).left A.hom A.hom := by
  let θ : A ⊗ A ≅ A ⊗ A :=
    { hom := lift μ (snd A A)
      inv := lift (fst A A * (snd A A)⁻¹) (snd A A)
      hom_inv_id := by
        ext
        · simp [MonObj.comp_mul, GrpObj.comp_inv, MonObj.mul_eq_mul]
        · simp
      inv_hom_id := by
        ext
        · simp [MonObj.comp_mul, MonObj.mul_eq_mul]
        · simp }
  have h₁ : θ.hom ≫ fst A A = μ := lift_fst _ _
  have h₂ : θ.hom ≫ snd A A = snd A A := lift_snd _ _
  have H : IsPullback (fst A A).left (snd A A).left A.hom A.hom :=
    IsPullback.of_hasPullback A.hom A.hom
  rw [← h₁, ← h₂, Over.comp_left, Over.comp_left]
  exact H.of_iso ((Over.forget _).mapIso θ).symm (Iso.refl _) (Iso.refl _) (Iso.refl _)
    (by simp) (by simp) (by simp) (by simp)

variable [IsAbelianVariety A] [AlgebraicGeometry.IsIntegral A.left] {L : A.left.Modules}
    (hL : L.IsInvertible)
  (φ : (Scheme.Modules.pullback (μ[A]).left).obj L ≅
    exteriorTensor (fst A A).left (snd A A).left L L)
  (hnt : ¬ Nonempty (L ≅ SheafOfModules.unit A.left.ringCatSheaf))

include hL φ hnt in
/-- A non-trivial such line bundle has no global sections. -/
theorem forall_section_eq_zero_of_iso_exteriorTensor (s : Γ(L, ⊤)) : s = 0 := by
  by_contra hs
  let σ : A.left ⟶ (A ⊗ A).left := (lift (𝟙 A) ι[A]).left
  let i : A.left ⟶ A.left := (ι[A]).left
  have : IsIso i := inferInstanceAs (IsIso ((Over.forget _).map ι[A]))
  have : IsProper A.hom := IsAbelianVariety.toIsProper
  have : Subsingleton (𝟙_ (Over (Spec (CommRingCat.of k)))).left :=
    inferInstanceAs (Subsingleton (PrimeSpectrum k))
  have h₁ : σ ≫ (fst A A).left = 𝟙 _ := by rw [← Over.comp_left, lift_fst, Over.id_left]
  have h₂ : σ ≫ (snd A A).left = i := by rw [← Over.comp_left, lift_snd]
  have h₀ : σ ≫ (μ[A]).left = A.hom ≫ (η[A]).left := by
    rw [← Over.comp_left, right_inv, Over.comp_left, Over.toUnit_left]
  obtain ⟨t⟩ := (hL.pullback (η[A]).left).nonempty_iso_unit_of_subsingleton
  have := IsVectorBundle.isIso_tensorPullback σ (hL.pullback (fst A A).left).isVectorBundle
    (hL.pullback (snd A A).left).isVectorBundle
  let T := SheafOfModules.unit A.left.ringCatSheaf
  let e : Modules.tensorObj L ((Scheme.Modules.pullback i).obj L) ≅ T :=
    (tensorMapIso
        ((pullbackComp σ (fst A A).left).app L ≪≫ (pullbackCongr h₁).app L ≪≫
          (pullbackId _).app L)
        ((pullbackComp σ (snd A A).left).app L ≪≫ (pullbackCongr h₂).app L)).symm ≪≫
      (asIso (tensorPullback σ _ _)).symm ≪≫ (Scheme.Modules.pullback σ).mapIso φ.symm ≪≫
        (pullbackComp σ (μ[A]).left).app L ≪≫ (pullbackCongr h₀).app L ≪≫
          ((pullbackComp A.hom (η[A]).left).app L).symm ≪≫
            (Scheme.Modules.pullback A.hom).mapIso t ≪≫ pullbackUnitIso A.hom
  exact hnt (nonempty_iso_unit_of_tensorObj_iso_unit A.hom hL (hL.pullback i) e hs
    (pullbackSection_ne_zero i hs))

include hL φ hnt in
/-- **Mukai's vanishing.** A non-trivial line bundle on an abelian variety with pullback by the
multiplication its exterior square has no cohomology. -/
theorem forall_openCohomology_eq_zero_of_not_trivial (n : ℕ)
    (α : openCohomology (⊤ : A.left.Opens) L n) : α = 0 := by
  have : IsProper A.hom := IsAbelianVariety.toIsProper
  have := hL.isQuasicoherent
  have : A.left.IsSeparated :=
    ⟨by rw [← Limits.terminal.comp_from A.hom]; infer_instance⟩
  have : CompactSpace A.left := QuasiCompact.compactSpace_of_compactSpace A.hom
  refine forall_openCohomology_eq_zero_of_iso_exteriorTensor
    (MulEquiv.isField (Field.toIsField k)
      (Scheme.ΓSpecIso (CommRingCat.of k)).commRingCatIsoToRingEquiv.toMulEquiv)
    (IsPullback.of_hasPullback A.hom A.hom) isPullback_mul_snd (e := (η[A]).left) (Over.w η[A])
    φ (forall_section_eq_zero_of_iso_exteriorTensor hL φ hnt) n α

end SatakeTheory.RankOne.AlgebraicGeometry
