import Canon.Lemmas.ClassicalLanglands.Connection.GlobalGenerator
import Canon.Lemmas.ClassicalLanglands.DetCohomology.Weil.Sheaf.LineGenerators
import Canon.Lemmas.ClassicalLanglands.Picard.Autoduality.DetPushforward.IdealPullback
import Canon.Lemmas.MainEquivalence.Zeros.ExistsZeros
import Canon.Lemmas.MainEquivalence.Zeros.SectionIdeal

/-!
# The line of a divisor and its ideal

A section of a `𝔾ₘ`-torsor over a scheme `Y` is, over an affine part of `Y`, a function times a
generator of the attached line, and the function is an equation of the zeros of the section. If the
ideal of the zeros is invertible, then it is therefore inverse to the line, for the tensor product.

## Main results

* `MainEquivalence.SectionOfLine.span_eq_ideal`: the function is an equation of the zeros.
* `MainEquivalence.SectionOfLine.nonempty_tensorObj_idealModule_iso`: the line and the ideal of the
  zeros are inverse to each other.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules ClassicalLanglands

namespace MainEquivalence.SectionOfLine

variable {k : Type u} [Field k] {Y : Over (Spec (CommRingCat.of k))}
  {L : SchemeTorsor (lineUnits k) Y} {s : SectionOfLine L} {Z : Scheme.{u}} {i : Z ⟶ Y.left}

/-- Over an affine part of the base, a section is a generator of the line times an equation of the
zeros of the section. -/
theorem span_eq_ideal {J : Y.left.IdealSheafData}
    (h : J.comap L.proj.left = (lineZero k).comap s.toFun.left) {σ : Γ(L.characterLine, ⊤)}
    (hσ : L.lineFun σ = coordinateOfMap s.toFun) {U : Y.left.affineOpens}
    {e : Γ(L.characterLine, U.1)} (he : IsGenerator L.characterLine e) {r : Γ(Y.left, U.1)}
    (hr : r • e = L.characterLine.res le_top σ) : Ideal.span {r} = J.ideal U := by
  have : IsAffineHom (lineUnits k).hom := inferInstanceAs (IsAffineHom (Spec.map _))
  have := L.isAffineHom_proj
  have := L.flat
  have := L.surjective
  let φ := L.proj.left.appLE U.1 (L.proj.left ⁻¹ᵁ U.1) le_rfl
  let _ := φ.hom.toAlgebra
  have : Module.FaithfullyFlat Γ(Y.left, U.1) Γ(L.tot.left, L.proj.left ⁻¹ᵁ U.1) :=
    faithfullyFlat_appLE L.proj.left U.2
  have hmap : (Ideal.span {r}).map φ.hom = (J.ideal U).map φ.hom := by
    rw [← Scheme.IdealSheafData.ideal_comap_eq_map J L.proj.left U
      ⟨_, U.2.preimage L.proj.left⟩ le_rfl, h, ideal_comap_lineZero, Ideal.map_span,
      Set.image_singleton]
    have h₁ := (L.lineFun_smul r e).symm.trans ((congrArg L.lineFun hr).trans
      ((L.lineFun_map le_top σ).trans (overMap_res _ _)))
    rw [hσ] at h₁
    refine (Ideal.span_singleton_mul_right_unit (L.isUnit_lineFun he) _).symm.trans ?_
    refine congrArg (fun b => Ideal.span {b}) (Eq.trans ?_ h₁)
    exact congrArg (· * _) (congr($(L.proj.left.app_eq_appLE) r)).symm
  exact (Ideal.comap_map_eq_self_of_faithfullyFlat
    (B := Γ(L.tot.left, L.proj.left ⁻¹ᵁ U.1)) _).symm.trans ((congrArg _ hmap).trans
      (Ideal.comap_map_eq_self_of_faithfullyFlat _))

/-- **A line with a section is inverse to the ideal of its zeros**, when these form a subscheme with
an invertible ideal. -/
theorem nonempty_tensorObj_idealModule_iso [QuasiCompact i] (hI : (idealModule i).IsInvertible)
    (h : i.ker.comap L.proj.left = (lineZero k).comap s.toFun.left) :
    Nonempty (tensorObj L.characterLine (idealModule i) ≅
      SheafOfModules.unit Y.left.ringCatSheaf) := by
  obtain ⟨σ, hσ⟩ := s.exists_lineFun_eq
  have hM : L.characterLine.IsInvertible := isInvertible_of_isGenerator fun y =>
    have ⟨U, e, hy, he, _⟩ := L.exists_isUnit_lineFun y
    ⟨U, hy, e, he⟩
  have loc (y : Y.left) : ∃ V, y ∈ V ∧ ∃ z : Γ(tensorObj L.characterLine (idealModule i), V),
      IsGenerator _ z ∧ (twistHom i L.characterLine).app V z = L.characterLine.res le_top σ := by
    obtain ⟨V, hyV, e, a, he, ha, hea⟩ := exists_isGenerator_twist hM hI y
    obtain ⟨U, hU, hy, hUV⟩ := exists_isAffineOpen_mem_and_subset hyV
    change U ≤ V at hUV
    obtain ⟨r, hr⟩ := (he U hUV).2 (L.characterLine.res le_top σ)
    have hJ := span_eq_ideal h hσ (U := ⟨U, hU⟩) (he.res hUV) hr
    rw [Scheme.Hom.ker_apply] at hJ
    obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.1
      (hJ.ge (app_idealFun i ((idealModule i).res hUV a)))
    obtain ⟨x, hx⟩ := (mem_range_idealModuleι_app i r).2
      (hJ.le (Ideal.mem_span_singleton_self r))
    obtain ⟨d, rfl⟩ := (ha U hUV).2 x
    replace hx := (idealFun_smul_res hUV d a).symm.trans hx
    rw [← hx] at hc
    have hd : IsUnit d := isUnit_iff_exists_inv'.2 ⟨c, ha.eq_of_mul_idealFun_eq hUV
      ((mul_assoc _ _ _).trans (hc.trans ((idealFun_res hUV a).trans (one_mul _).symm)))⟩
    refine ⟨U, hy, _, (hea.res hUV).smul hd, ?_⟩
    rw [Hom.app_smul, ← res_app, twistHom_tmul, res_smul, smul_smul, hx]
    exact hr
  choose V hyV z hz hzσ using loc
  obtain ⟨φ, -⟩ := existsUnique_iso_of_generators (M := structureModule Y.left)
    (top_le_iff.1 fun y _ => TopologicalSpace.Opens.mem_iSup.2 ⟨y, hyV y⟩)
    (fun y => isGenerator_one (V y)) hz fun y y' x hx => by
      refine ⟨V y ⊓ V y', le_rfl, 1, hx, ?_, twistHom_app_injective hM hI _ ?_⟩
      · rw [one_smul]
        exact (map_one (Y.left.presheaf.map (homOfLE inf_le_left).op).hom).trans
          (map_one (Y.left.presheaf.map (homOfLE inf_le_right).op).hom).symm
      · rw [one_smul, ← res_app, ← res_app, hzσ, hzσ, res_res, res_res]
  exact ⟨φ.symm⟩

end MainEquivalence.SectionOfLine

end
