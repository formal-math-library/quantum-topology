import Canon.Lemmas.ClassicalLanglands.DModule.ConnectionEnd
import Canon.Lemmas.ClassicalLanglands.DModule.SimpleOffBoundary
import Canon.Lemmas.SatakeTheory.Package.ClassicalLanglands.DModule.OperatorRing
import Mathlib.Tactic.Clean

/-!
# The functions on an irreducible smooth scheme are a simple D-module

## Main results

* `ClassicalLanglands.isSimpleModule_dSections_structureModule`
* `ClassicalLanglands.isSimpleDModule_structureModule`
-/

universe u

noncomputable section

open AlgebraicGeometry CategoryTheory DerivedGeometry Opposite TopologicalSpace

namespace SatakePackage.ClassicalLanglands

open _root_.ClassicalLanglands

attribute [local instance] sectionsAlgebra opRing

attribute [local instance 2000] opModule

attribute [local instance low] SubmonoidClass.instPow OneMemClass.one ZeroMemClass.zero
  AddSubgroupClass.sub

variable {k : Type u} [Field k] [CharZero k] {Z : Over (Spec (CommRingCat.of k))} [Smooth Z.hom]

/-- On an affine open with coordinates and functions forming a domain the functions are a simple
module over the operators. -/
theorem isSimpleModule_dSections_structureModule {U : Z.left.Opens} (hU : IsAffineOpen U) {n : ℕ}
    (c : CoordinateSystem k Γ(Z.left, U) (Fin n)) [IsDomain Γ(Z.left, U)] :
    IsSimpleModule (differentialOperatorsOn Z U) (dSections (structureModule Z) U) := by
  have : Algebra.Smooth k Γ(Z.left, U) := smooth_sections hU
  have : Nontrivial (dSections (structureModule Z) U) :=
    inferInstanceAs (Nontrivial Γ(Z.left, U))
  let ν : Γ(Z.left, U) → dSections (structureModule Z) U := fun b => b
  have hsmul : ∀ a b : Γ(Z.left, U), mulOn Z U a • ν b = ν (a * b) := fun a b =>
    congrArg (fun x : Γ(Z.left, U) => x * b) (restrictSections_self Z _ a)
  rw [isSimpleModule_iff]
  refine ⟨fun N => ?_⟩
  let I : Ideal Γ(Z.left, U) :=
    { carrier := {a | ν a ∈ N}
      zero_mem' := N.zero_mem
      add_mem' := fun ha hb => N.add_mem ha hb
      smul_mem' := fun a b hb => by
        exact show ν (a * b) ∈ N from hsmul a b ▸ N.smul_mem (mulOn Z U a) hb }
  rcases eq_or_ne I ⊥ with hI | hI
  · exact Or.inl ((Submodule.eq_bot_iff N).2 fun s hs =>
      (hI.le (show (s : Γ(Z.left, U)) ∈ I from hs) : (s : Γ(Z.left, U)) = 0))
  refine Or.inr ?_
  have htop : I = ⊤ := SatakeCategory.eq_top_of_derivation_mem I hI fun D a ha => by
    rw [c.derivation_eq_sum D, ← Derivation.coeFnAddMonoidHom_apply, map_sum, Finset.sum_apply]
    refine Submodule.sum_mem _ fun i _ => ?_
    rw [Derivation.coeFnAddMonoidHom_apply, Derivation.smul_apply]
    refine I.smul_mem _ ?_
    have h := N.smul_mem ((differentialFrameOn Z hU c).op i)
      (show ν a ∈ N from ha)
    rw [← differentialFrameOn_op_apply Z hU c i a]
    exact h
  refine eq_top_iff.2 fun (s : Γ(Z.left, U)) _ => ?_
  exact htop.ge (Submodule.mem_top (x := s))

variable (Z) in
/-- **The functions on an irreducible smooth scheme are simple.** -/
theorem isSimpleDModule_structureModule [IrreducibleSpace Z.left] :
    IsSimpleDModule (structureModule Z) := zeta% clean% by
  have : IsIntegral Z.left := isIntegral_of_smooth (X := Z)
  choose U hxU hU n c using fun z : Z.left => exists_isAffineOpen_coordinateSystem Z z
  have hnt : ∀ V : Z.left.Opens, (V : Set Z.left).Nonempty →
      Nontrivial (sectionsModule Z (structureModule Z) V) := fun V hV =>
    have : Nonempty V := hV.to_subtype
    inferInstanceAs (Nontrivial Γ(Z.left, V))
  refine isSimpleDModule_of_cover (DModule.structureSheaf Z).property (W := ⊤) U hU
    (fun _ => le_top) (fun z _ => Opens.mem_iSup.2 ⟨z, hxU z⟩) (fun z _ => ?_) (fun z z' _ _ => ?_)
    ⟨Classical.arbitrary _, hnt _ ⟨_, hxU _⟩⟩ fun N _ hN0 => ?_
  · have : Nonempty (U z) := ⟨⟨z, hxU z⟩⟩
    have : IsDomain Γ(Z.left, U z) := IsIntegral.component_integral (U z)
    exact isSimpleModule_dSections_structureModule (hU z) (c z).some
  · exact ⟨_, le_rfl, hnt _ (nonempty_preirreducible_inter (U z).isOpen (U z').isOpen ⟨z, hxU z⟩
      ⟨z', hxU z'⟩)⟩
  · have hN : Limits.IsZero N := (Limits.IsZero.iff_id_eq_zero N).2 (SheafOfModules.hom_ext
      (PresheafOfModules.hom_ext fun V => by
        ext s
        exact (hN0 V.unop le_top).elim _ _))
    exact ⟨fun f => hN.eq_of_src f 0, fun g => hN.eq_of_tgt g 0⟩

end SatakePackage.ClassicalLanglands

end
