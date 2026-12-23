import Canon.Lemmas.ClassicalLanglands.BunUnipotent.ChartFrame
import Canon.Lemmas.ClassicalLanglands.SquareRoot.DualPullback
import Canon.Lemmas.LanglandsStatement.Whittaker.CharacterPullback
import Canon.Lemmas.MainEquivalence.VacuumCharacter.Evaluation

/-!
# Values of sections of the line of a character

Let `F` be a torus torsor with a section `t` over a chart `Spec R`. The sections over the chart of
the line associated with a character `α` are functions on `F`, and their values at `t` identify
them with `R`. If the section is changed by a point `τ` of the torus, the values are divided by
`α (τ)`.

## Main results

* `LanglandsStatement.bijective_pointValue_lineFunction`: sections are given by their values.
* `LanglandsStatement.pointValue_lineFunction_act`: the values at another section.
-/

noncomputable section

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory TopologicalSpace Opposite
open AlgebraicGeometry ClassicalLanglands HopfAlgebra BunUnipotent BunUnipotent.Cospan
open BeilinsonDrinfeldGrassmannian
open scoped TensorProduct MonObj

namespace LanglandsStatement

variable {k : Type u} [Field k] [IsAlgClosed k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  {X : Type u} [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X]
  {P : BorelTorus k H X} {C : Over (Spec (CommRingCat.of k))} {F : SchemeTorsor P.torusGroup C}
  {R : CommAlgCat.{u} k} {j : affineBase R ⟶ C} {t : affineBase R ⟶ F.tot} (ht : t ≫ F.proj = j)
  {U : C.left.Opens} (hU : ⊤ ≤ j.left ⁻¹ᵁ U)

include ht hU in
theorem le_preimage_proj : ⊤ ≤ t.left ⁻¹ᵁ (F.proj.left ⁻¹ᵁ U) := by
  subst ht
  exact hU

/-- A section of the line of a character over a chart is given by its value at a section of the
torsor. -/
theorem bijective_pointValue_lineFunction [IsOpenImmersion j.left] (hj : U ≤ j.left.opensRange)
    (α : X) : Function.Bijective
      fun s : Γ(F.associatedBundle (FDComod.character k α), U) =>
        F.pointValue t (le_preimage_proj ht hU) (lineFunction s) := by
  have hr : Set.range U.ι ⊆ Set.range j.left := by
    rw [Scheme.Opens.range_ι]
    exact hj
  let ρ : openOver U ⟶ affineBase R := Over.homMk (IsOpenImmersion.lift j.left U.ι hr) (by
    rw [← Over.w j, ← Category.assoc, IsOpenImmersion.lift_fac]
    rfl)
  have hρ : ρ ≫ j = openι U := Over.OverMorphism.ext (IsOpenImmersion.lift_fac _ _ _)
  have hσ : (ρ ≫ t) ≫ F.proj = openι U := by rw [Category.assoc, ht, hρ]
  obtain ⟨g, hg, -⟩ := SplitTorus.existsUnique_translation_section F _ hσ
  let L := F.associatedBundle (FDComod.character k α)
  let e : Γ(L, U) := ⟨_, SplitTorus.frameFun_tmul_mem F hσ hg α⟩
  have he : L.IsTrivializingSection e := SplitTorus.isTrivializingSection_frame F hσ hg α
  have hV := le_preimage_proj ht hU
  have h₁ : openRestrict t hV ≫ g = 1 := by
    let a : openOver (W := affineBase R) ⊤ ⟶ F.tot := openι ⊤ ≫ t
    refine (F.existsUnique_translation a a rfl).unique ?_ (F.action.act_one_point a)
    have := openRestrict t hV ≫= hg
    rw [comp_lift_assoc, openRestrict_openι] at this
    have hj' : (openRestrict t hV ≫ openRestrict F.proj le_rfl) ≫ ρ = openι ⊤ := by
      have : Mono j := Over.mono_of_mono_left j
      rw [← cancel_mono j, Category.assoc, hρ, Category.assoc, openRestrict_openι,
        openRestrict_openι_assoc, ht]
    rwa [← Category.assoc, ← Category.assoc, hj'] at this
  have h₂ : F.pointValue t hV (SplitTorus.frameFun F g (-α)) = 1 := by
    refine (BunG.bijective_toSpecSections_algebra (k := k)).1 ?_
    refine (BunG.toSpecSections_specPullback _).trans ?_
    refine (SplitTorus.charFun_openRestrict t hV g (Multiplicative.ofAdd (-α))).symm.trans ?_
    rw [h₁, map_one, map_one]
    rfl
  have h₃ (o : Γ(C.left, U)) : F.pointValue t hV (lineFunction (o • e)) =
      BunG.specPullback j.left (Over.w j) hU o := by
    rw [lineFunction_smul, map_mul, lineFunction_eq (a := SplitTorus.frameFun F g (-α)) rfl, h₂,
      mul_one]
    have e₁ : SquareRoot.toTotal C.hom F.proj.left U o =
        overMap F.proj.left (z := C.hom) rfl (le_refl (F.proj.left ⁻¹ᵁ U)) o :=
      congrArg (fun φ => φ.hom o) (Scheme.Hom.app_eq_appLE F.proj.left (U := U))
    rw [e₁]
    refine (BunG.specPullback_overMap _).trans ?_
    subst ht
    rfl
  have h₄ : Function.Bijective fun o : Γ(C.left, U) => o • e := by
    have := he U le_rfl
    rwa [show L.presheaf.map (homOfLE (le_refl U)).op e = e from
      Scheme.Modules.sectionRes_self L e] at this
  have : IsOpenImmersion (show Spec (.of R) ⟶ C.left from j.left) := ‹_›
  have h₅ : Function.Bijective (BunG.specPullback j.left (Over.w j) hU) :=
    BunG.bijective_specPullback (g := (show Spec (.of R) ⟶ C.left from j.left)) hj
  exact (Function.Bijective.of_comp_iff _ h₄).1 ((funext h₃ : _ ∘ _ = _) ▸ h₅)

omit ht hU in
/-- The value at a translate by a point of the torus. -/
theorem pointValue_lineFunction_act {α : X} (s : Γ(F.associatedBundle (FDComod.character k α), U))
    (hV : ⊤ ≤ t.left ⁻¹ᵁ (F.proj.left ⁻¹ᵁ U)) (τ : Multiplicative X →* R)
    {t' : affineBase R ⟶ F.tot} (ht' : lift t (charPoint τ) ≫ F.act = t')
    (hV' : ⊤ ≤ t'.left ⁻¹ᵁ (F.proj.left ⁻¹ᵁ U)) :
    F.pointValue t hV (lineFunction s) =
      τ (Multiplicative.ofAdd α) * F.pointValue t' hV' (lineFunction s) := by
  have hs := (SplitTorus.mem_equivariantSections_lineVector_iff F U α (lineFunction s)).1
    (tmul_lineFunction s ▸ (show equivariantSections C.hom F.proj.left F.schemeAct
      F.schemeAct_proj (FDComod.character k α) U from s).2)
  have hf : F.IsCrossed (AddMonoidAlgebra.single α 1) 0 U (lineFunction s) := by
    refine Eq.trans ?_ hs.symm
    rw [map_zero, add_zero]
  have := hf.pointValue_act t (AddMonoidAlgebra.lift k R X τ) hV ht' hV'
  rw [map_zero, add_zero] at this
  rw [← this, mul_comm]
  simp

end LanglandsStatement
