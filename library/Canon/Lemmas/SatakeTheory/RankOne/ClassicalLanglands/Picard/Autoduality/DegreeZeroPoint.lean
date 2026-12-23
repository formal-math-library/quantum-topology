import Canon.Lemmas.ClassicalLanglands.Picard.Autoduality.DegreeZeroSection
import Canon.Lemmas.SatakeTheory.RankOne.ClassicalLanglands.Picard.Autoduality.DetPushforward.PointTwist

/-!
# The line bundle of a point of the curve and its section

The inclusion of an invertible ideal sheaf into the functions, read as a section of the dual line
bundle, generates exactly away from the closed subscheme. For a rational point of a smooth
projective curve this is the canonical section of the bundle of the point; pulled back, it
generates exactly off the preimage of the point.

## Main results

* `AlgebraicGeometry.Scheme.Modules.exists_section_dual_idealModule`.
* `ClassicalLanglands.Picard.exists_pointSection`.
-/

universe u

open CategoryTheory TopologicalSpace Opposite

noncomputable section

namespace SatakeTheory.RankOne.AlgebraicGeometry.Scheme.Modules

open _root_.AlgebraicGeometry _root_.AlgebraicGeometry.Scheme.Modules

set_option backward.isDefEq.respectTransparency false

set_option backward.isDefEq.respectTransparency.types false

/-- The dual of an invertible ideal sheaf has a section generating exactly away from the closed
subscheme. -/
theorem exists_section_dual_idealModule {Z Y : Scheme.{u}} (i : Z ⟶ Y) [IsClosedImmersion i]
    (hI : (idealModule i).IsInvertible) :
    ∃ σ : Γ(Scheme.Modules.dual (idealModule i), ⊤), ∀ y : Y,
      (∃ W : Y.Opens, y ∈ W ∧ IsGenerator (Scheme.Modules.dual (idealModule i))
        ((Scheme.Modules.dual (idealModule i)).res (le_top : W ≤ ⊤) σ)) ↔ y ∉ Set.range i := by
  let φ : functionals (idealModule i) ⊤ :=
    ⟨fun V ↦
      { toFun := fun m ↦ (idealModuleι i).app V.1 m
        map_add' := fun m m' ↦ map_add ((idealModuleι i).app V.1).hom m m'
        map_smul' := fun r m ↦ (idealModuleι i).app_smul r m },
    fun V W _ h m ↦ res_app (idealModuleι i) h m⟩
  refine ⟨(show Γ(Scheme.Modules.dual (idealModule i), ⊤) from φ), fun y ↦ ?_⟩
  obtain ⟨U, hyU, e, he⟩ := hI.exists_isGenerator y
  have hf := isGenerator_iff_isFrame.1 he
  let a : Γ(Y, U) := (idealModuleι i).app U e
  have hd : IsGenerator (Scheme.Modules.dual (idealModule i))
      (show Γ(Scheme.Modules.dual (idealModule i), U) from hf.dualFrame 0) := by
    refine isGenerator_iff_isFrame.2 ?_
    convert hf.isFrame_dualFrame using 1
    exact funext fun j ↦ congrArg (fun l ↦ (show Γ(Scheme.Modules.dual (idealModule i), U) from
      hf.dualFrame l)) (Subsingleton.elim 0 j)
  have ha : a • (show Γ(Scheme.Modules.dual (idealModule i), U) from hf.dualFrame 0) =
      (Scheme.Modules.dual (idealModule i)).res (le_top : U ≤ ⊤)
        (show Γ(Scheme.Modules.dual (idealModule i), ⊤) from φ) := by
    refine Subtype.ext (funext fun V ↦ (hf.basis V.2).ext fun j ↦ ?_)
    rw [hf.basis_apply]
    change resRing V.2 a * (hf.dualFrame 0).1 V (sectionRes (idealModule i) V.2 e) =
      (idealModuleι i).app V.1 (sectionRes (idealModule i) V.2 e)
    rw [hf.dualFrame_apply 0 0 V, if_pos rfl, mul_one]
    exact res_app (idealModuleι i) V.2 e
  rw [hd.exists_isGenerator_res_iff ha hyU]
  constructor
  · rintro hy ⟨t, rfl⟩
    have h0 : i.app U a = 0 := (mem_range_idealModuleι_app i a).1 ⟨e, rfl⟩
    have ht : t ∈ i ⁻¹ᵁ Y.basicOpen a := hy
    rw [Scheme.preimage_basicOpen, h0, Scheme.basicOpen_zero] at ht
    exact ht
  · intro hy
    let W : Y.Opens := U ⊓ ⟨(Set.range i)ᶜ, i.isClosedEmbedding.isClosed_range.isOpen_compl⟩
    have hW : i ⁻¹ᵁ W = ⊥ := eq_bot_iff.2 fun t ht ↦ ht.2 ⟨t, rfl⟩
    have : Subsingleton Γ(Z, i ⁻¹ᵁ W) := by rw [hW]; infer_instance
    obtain ⟨m, hm⟩ :=
      (mem_range_idealModuleι_app i (1 : Γ(Y, W))).2 (Subsingleton.elim _ _)
    obtain ⟨r, rfl⟩ := (he W inf_le_left).2 m
    have h1 : r * Y.presheaf.map (homOfLE (inf_le_left : W ≤ U)).op a = 1 := by
      refine Eq.trans ?_ hm
      refine Eq.trans ?_ ((idealModuleι i).app_smul r _).symm
      exact congrArg (r * ·) (res_app (idealModuleι i) inf_le_left e)
    have h := Y.basicOpen_of_isUnit (IsUnit.of_mul_eq_one r ((mul_comm _ _).trans h1))
    rw [Scheme.basicOpen_res] at h
    exact (h.ge (show y ∈ W from ⟨hyU, hy⟩)).2

end SatakeTheory.RankOne.AlgebraicGeometry.Scheme.Modules

namespace SatakeTheory.RankOne.ClassicalLanglands.Picard

open _root_.AlgebraicGeometry SatakeTheory.RankOne.AlgebraicGeometry
  _root_.AlgebraicGeometry.Scheme.Modules SatakeTheory.RankOne.AlgebraicGeometry.Scheme.Modules

variable {k : Type u} [Field k] [IsAlgClosed k] {X : Scheme.{u}} {f : X ⟶ Spec (.of k)}
  [IsSmoothProjectiveCurve f] {x : Spec (.of k) ⟶ X}

/-- The line bundle of a rational point of a smooth projective curve has a section which, pulled
back along any morphism, generates exactly off the preimage of the point. -/
theorem exists_pointSection (hx : x ≫ f = 𝟙 _) :
    (Scheme.Modules.dual (idealModule x)).IsInvertible ∧
    ∃ σ : Γ(Scheme.Modules.dual (idealModule x), ⊤),
      (∀ y : X, (∃ W : X.Opens, y ∈ W ∧ IsGenerator (Scheme.Modules.dual (idealModule x))
        ((Scheme.Modules.dual (idealModule x)).res (le_top : W ≤ ⊤) σ)) ↔ y ≠ x default) ∧
      ∀ {Z : Scheme.{u}} (p : Z ⟶ X) (z : Z), (∃ W : Z.Opens, z ∈ W ∧
        IsGenerator ((Scheme.Modules.pullback p).obj (Scheme.Modules.dual (idealModule x)))
          (((Scheme.Modules.pullback p).obj (Scheme.Modules.dual (idealModule x))).res
            (le_top : W ≤ ⊤) (pullbackSectionHom p _ (show (⊤ : Z.Opens) ≤ p ⁻¹ᵁ ⊤ from le_rfl) σ)))
            ↔
        p z ≠ x default := by
  have := DetCohomology.isClosedImmersion_point hx
  have hI := DetCohomology.isInvertible_idealModule_point hx
  obtain ⟨σ, hσ⟩ := exists_section_dual_idealModule x hI
  have hσ' : ∀ y : X, (∃ W : X.Opens, y ∈ W ∧ IsGenerator (Scheme.Modules.dual (idealModule x))
      ((Scheme.Modules.dual (idealModule x)).res (le_top : W ≤ ⊤) σ)) ↔ y ≠ x default := fun y ↦ by
    rw [hσ, Set.range_unique, Set.mem_singleton_iff]
  exact ⟨hI.dual, σ, hσ', fun p z ↦
    (exists_isGenerator_res_pullbackSection_iff hI.dual p σ z).trans (hσ' _)⟩

end SatakeTheory.RankOne.ClassicalLanglands.Picard

end
