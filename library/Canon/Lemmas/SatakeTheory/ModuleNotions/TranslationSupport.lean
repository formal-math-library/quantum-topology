import Canon.Lemmas.ClassicalLanglands.DModule.FiniteLength
import Canon.Lemmas.LanglandsSatake.VectorFieldCalculus
import Canon.Lemmas.SatakeTheory.DModuleFoundations.VectorFields
import Canon.Lemmas.SatakeTheory.ModuleNotions.TranslationInvariant
import Canon.Lemmas.SatakeCategory.SmoothDifferentiallySimple

/-!
# The support of a translation invariant D-module

A horizontal section of a D-module on an integral smooth affine scheme vanishes if it vanishes on a
non-empty open. So a D-module on a connected affine algebraic group which is invariant under
translations and vanishes on a non-empty open is zero; the modules supported at a point are not
invariant.

## Main results

* `SatakeTheory.eq_zero_of_isHorizontalSection`
* `SatakeTheory.isZero_of_isInvariantAlong_of_isZeroOn`
-/

universe u

noncomputable section

open AlgebraicGeometry CategoryTheory ClassicalLanglands DerivedGeometry Opposite TopologicalSpace
open MonoidalCategory CartesianMonoidalCategory MonObj

namespace SatakeTheory

attribute [local instance] sectionsAlgebra

variable {k : Type u} [Field k] [CharZero k]

/-- A horizontal section on an integral affine scheme vanishes if it vanishes on a non-empty
open. -/
theorem eq_zero_of_isHorizontalSection {X : Over (Spec (CommRingCat.of k))} [Smooth X.hom]
    [IsAffine X.left] [AlgebraicGeometry.IsIntegral X.left]
    {M : SheafOfModules.{u} (differentialOperatorSheaf X)} (hM : isQuasicoherentDModule X M)
    {n : Γ((forgetAction X).obj M, ⊤)} (hn : IsHorizontalSection M n) {U : X.left.Opens}
    (hU : U ≠ ⊥) (h0 : restrictDSection M (le_top : U ≤ ⊤) n = 0) : n = 0 := by
  have : ((forgetAction X).obj M).IsQuasicoherent := hM
  have hX : IsAffineOpen (⊤ : X.left.Opens) := isAffineOpen_top _
  have : Algebra.Smooth k Γ(X.left, ⊤) := smooth_sections (k := k) hX
  let I : Ideal Γ(X.left, ⊤) := LinearMap.ker (LinearMap.toSpanSingleton _ _ n)
  have hI : I = ⊤ := by
    refine SatakeCategory.eq_top_of_derivation_mem (k := k) I (fun hI => ?_) fun D a ha => ?_
    · obtain ⟨x, hx⟩ := (Opens.ne_bot_iff_nonempty U).1 hU
      obtain ⟨g, hg, hxg⟩ := hX.exists_basicOpen_le ⟨x, hx⟩ trivial
      have hr : restrictDSection M (X.left.basicOpen_le g) n = 0 :=
        (restrictDSection_restrictDSection (M := M) le_top hg n).symm.trans
          ((congrArg (restrictDSection M hg) h0).trans (map_zero _))
      obtain ⟨m, hm⟩ := (Scheme.Modules.isLocalizingOn_of_isAffineOpen
        (M := (forgetAction X).obj M) hX).exists_torsion g n hr
      have hgm : g ^ m ∈ I := hm
      rw [hI, Ideal.mem_bot] at hgm
      have hg0 : g = 0 := eq_zero_of_pow_eq_zero hgm
      rw [hg0, Scheme.basicOpen_zero] at hxg
      exact hxg
    · let θ := (vectorFieldsEquivDerivation hX).symm D
      have hθ : θ.1.1 ⟨⊤, le_rfl⟩ a = D a :=
        DFunLike.congr_fun ((vectorFieldsEquivDerivation hX).apply_symm_apply D) a
      have hres : restrictDSection M (le_refl ⊤) n = n :=
        ConcreteCategory.congr_hom (M.val.presheaf.map_id _) n
      have hθn : operatorSMul M θ.1 n = 0 :=
        (congrArg (operatorSMul M θ.1) hres.symm).trans (hn ⊤ θ)
      have ha' : functionSMul M a n = 0 := ha
      have hz : ∀ P : differentialOperatorsOn X ⊤, operatorSMul M P 0 = 0 := fun P =>
        smul_zero (A := M.val.obj (op ⊤)) (show (differentialOperatorSheaf X).obj.obj (op ⊤) from P)
      have hz' : functionSMul M a 0 = 0 := hz (mulOn X ⊤ a)
      have h := LanglandsSatake.operatorSMul_functionSMul (M := M) θ.2 a n
      rw [ha', hθn, hθ, hz, hz', add_zero] at h
      exact h.symm
  have h1 : (1 : Γ(X.left, ⊤)) ∈ I := hI ▸ Submodule.mem_top
  simpa [I] using h1

/-- **A translation invariant D-module which vanishes on a non-empty open is zero.** -/
theorem isZero_of_isInvariantAlong_of_isZeroOn {G : Over (Spec (CommRingCat.of k))} [MonObj G]
    [Smooth G.hom] [IsAffine G.left] [AlgebraicGeometry.IsIntegral G.left]
    {M : SheafOfModules.{u} (differentialOperatorSheaf G)} (hM : isQuasicoherentDModule G M)
    (h : IsInvariantAlong μ[G] (snd G G) M) {U : G.left.Opens} (hU : U ≠ ⊥) (h0 : IsZeroOn M U) :
    Limits.IsZero M := by
  have hs := span_isHorizontalSection_of_isInvariantAlong hM h
  have hz : Submodule.span Γ(G.left, ⊤)
      {n : Γ((forgetAction G).obj M, ⊤) | IsHorizontalSection M n} = ⊥ :=
    Submodule.span_eq_bot.2 fun n hn =>
      eq_zero_of_isHorizontalSection hM hn hU ((h0 U le_rfl).elim _ _)
  have hn : ∀ n : Γ((forgetAction G).obj M, ⊤), n = 0 := fun n =>
    (Submodule.mem_bot _).1 (hz.le (hs.ge (Submodule.mem_top (x := n))))
  exact isZero_of_subsingleton_dSections hM (fun _ : Unit => (⊤ : G.left.Opens))
    (fun _ => isAffineOpen_top _) iSup_const fun _ => subsingleton_of_forall_eq 0 hn

end SatakeTheory

end
