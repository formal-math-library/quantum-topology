import Canon.InfinityCat.TensorPairing.Proofs.UniversalArrows
import Canon.Lemmas.ComplementaryLemmas.Spectral.InitialAlgebra
import Canon.Lemmas.AdditionalLemmas.GlobalSections.RegularModuleMaps
import Canon.Lemmas.FurtherTheory.InfinityCat.ModuleForgetConservative
import Canon.Lemmas.FurtherTheory.InfinityCat.ModuleRestrictionCartesian
import Canon.Lemmas.InfinityCat.FamilyMemberTransport
import Canon.Lemmas.InfinityCat.InverseOverBase
import Canon.Lemmas.InfinityCat.Proofs.UniversalArrowModels
import Canon.Lemmas.InfinityCat.UnitObjects
import Canon.Lemmas.InfinityCat.UniversalArrowIsomorphism
import Canon.Lemmas.RefinedNotions.FamilyRestriction.Proofs.Universal

/-!
# Transport from a trivial algebra is universal

A trivial commutative algebra is initial and its modules are the objects.  So a coCartesian edge
from one of its modules to a module over `A` is, on underlying objects, a universal arrow for the
functor that forgets the action of `A`: extension of scalars is left adjoint to restriction.

## Main results

* `RefinedNotions.isUniversalArrow_map_allForget`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open InfinityCat InfinityCat.commutativeModules AdditionalLemmas
open SSet.Truncated (HomotopyCategory)

noncomputable section

namespace RefinedNotions

variable {C : SymmetricMonoidalInfinityCategory.{u}}

/-- The underlying object of a module over any commutative algebra. -/
def allForget : (allModules C : SSet.{u}) ⟶ (underlying C.proj : SSet.{u}) :=
  Subcomplex.lift ((allModules C).ι ≫ commutativeModules.forget C.proj)
    (range_le_fibre _ _ _ (by rw [Category.assoc, forget_comp_proj, fibre_ι_comp]))

/-- A map of underlying objects is invertible if it is so in the total space. -/
theorem isInvertibleEdge_map_allForget {x y : (allModules C : SSet.{u}) _⦋0⦌} (e : Edge x y)
    (h : IsInvertibleEdge (Edge.mk' ((commutativeModules.forget C.proj).app _ e.edge.1))) :
    IsInvertibleEdge (e.map allForget) := by
  have : Quasicategory NFin.{u} := inferInstanceAs (Quasicategory (nerve _))
  refine isInvertibleEdge_of_edge_eq (f := Edge.mk' (e.map allForget).edge) rfl
    (Straightening.isInvertibleEdge_fibre C.isSymmetricMonoidal.isCoCartesianFibration _ ?_)
  exact isCoCartesianEdge_of_isInvertibleEdge C.isSymmetricMonoidal.isCoCartesianFibration.1 _
    ((isInvertibleEdge_iff_edge _).1 h)

variable {A₀ A : (commutativeAlgebras C.proj) _⦋0⦌}

/-- The underlying objects of the modules over a trivial algebra are an equivalence. -/
theorem isEquivalence_fibre_allForget
    (hA₀ : ∀ e, IsCoCartesianEdge C.proj ((algebraSection C.proj A₀).app _ e)) :
    IsEquivalence ((fibre (pointToAlgebras C.proj) A₀).ι ≫ allForget) := by
  have := C.isSymmetricMonoidal
  have : InnerFibration C.proj := C.isSymmetricMonoidal.isCoCartesianFibration.1
  have : InnerFibration (pointToAlgebras C.proj) :=
    _root_.FurtherTheory.innerFibration_fibre_toAlgebras
  have : Quasicategory (underlying C.proj : SSet.{u}) := quasicategory_fibre _ _
  have := quasicategory_fibre (pointToAlgebras C.proj) A₀
  let e : (fibre (pointToAlgebras C.proj) A₀ : SSet.{u}) ≅
      underlying (commutativeModulesOver.proj C.proj A₀) :=
    fibreFibreIso (toAlgebras C.proj) (toFinPointed C.proj) A₀ (NFin.pt 1)
  have he : (fibre (pointToAlgebras C.proj) A₀).ι ≫ allForget = e.hom ≫ moduleForget C.proj A₀ :=
    (cancel_mono (underlying C.proj).ι).1 rfl
  rw [he]
  refine isEquivalence_of_trivialFibration _ fun n => ?_
  have := FurtherNotions.trivialFibrations_moduleForget (hA₀ (NFin.fold 0).edge) (∂Δ[n].ι)
    (MorphismProperty.monomorphisms.infer_property _)
  infer_instance

/-- **Restriction of modules to a trivial algebra**, with its Cartesian edges; these are invertible
on underlying objects. -/
theorem exists_restriction_trivialAlgebra
    (hA₀ : ∀ e, IsCoCartesianEdge C.proj ((algebraSection C.proj A₀).app _ e)) :
    ∃ (U : (allModules C : SSet.{u}) ⟶ (fibre (pointToAlgebras C.proj) A₀ : SSet.{u}))
      (H : (allModules C : SSet.{u}) ⊗ Δ[1] ⟶ allModules C),
      ι₀ ≫ H = U ≫ (fibre (pointToAlgebras C.proj) A₀).ι ∧ ι₁ ≫ H = 𝟙 _ ∧
        (∀ x, SSet.IsCartesianEdge (pointToAlgebras C.proj) (homotopyTrace H x)) ∧
          IsInvertibleTransformation (H ≫ allForget) := by
  have := C.isSymmetricMonoidal
  have hs₀ := ComplementaryLemmas.isStronglyInitial_of_isCoCartesianEdge hA₀
  let p := pointToAlgebras C.proj
  have : InnerFibration C.proj := C.isSymmetricMonoidal.isCoCartesianFibration.1
  have : InnerFibration p := _root_.FurtherTheory.innerFibration_fibre_toAlgebras
  have := LanglandsSpectral.innerFibration_lift_point (p := p)
  obtain ⟨U, H, hU, hH₁, -, hH⟩ := LanglandsSpectral.exists_cartesian_coreflection (p := p)
    (q := stdSimplex.isTerminalObj₀.from _) hs₀ (fun e => SSet.IsCartesianEdge p e ∧
      IsInvertibleEdge (Edge.mk' ((commutativeModules.forget C.proj).app _ e.1))) fun x => by
    obtain ⟨f⟩ := hs₀.nonempty_edge (p.app _ x)
    obtain ⟨R, hR⟩ := exists_isModuleRestriction f
    let M : (underlying (commutativeModulesOver.proj C.proj (p.app _ x)) : SSet.{u}) _⦋0⦌ :=
      (fibreFibreIso (toAlgebras C.proj) (toFinPointed C.proj) (p.app _ x) (NFin.pt 1)).hom.app _
        ⟨x, (vertex_mem_fibre_iff _ _ _).2 rfl⟩
    obtain ⟨ν, hνa, hνp, hνi⟩ := hR.exists_edge M
    let e : (allModules C : SSet.{u}) _⦋1⦌ :=
      ⟨ν.edge, mem_fibre_of_app_eq (SimplexCategory.σ 0) hνp⟩
    have hi : IsInvertibleEdge (Edge.mk' ((commutativeModules.forget C.proj).app _ e.1)) :=
      isInvertibleEdge_of_edge_eq (f := ν.map (commutativeModules.forget C.proj)) rfl hνi
    have hc := isCartesianEdge_of_isInvertibleEdge_forget C.proj e hi
    refine ⟨e, ?_, Subtype.ext ν.tgt_eq, ?_, LanglandsSpectral.isCartesianEdge_lift_fromPoint hc,
      hc, hi⟩
    · exact (δ_naturality_apply p 1 e).trans ((congrArg _ hνa).trans f.src_eq)
    · exact SSet.yonedaEquiv.symm.injective (stdSimplex.isTerminalObj₀.hom_ext _ _)
  refine ⟨U, H, hU, hH₁, fun x => (hH x).2.1, fun x => isInvertibleEdge_of_edge_eq ?_
    (isInvertibleEdge_map_allForget (Edge.mk' (homotopyTrace H x)) (hH x).2.2)⟩
  exact (SSet.yonedaEquiv_comp (lift (SSet.const x) (𝟙 Δ[1]) ≫ H) allForget).symm.trans
    (congrArg SSet.yonedaEquiv (Category.assoc _ _ _))

/-- **A coCartesian edge out of a module over a trivial algebra is a universal arrow** on underlying
objects. -/
theorem isUniversalArrow_map_allForget
    (hA₀ : ∀ e, IsCoCartesianEdge C.proj ((algebraSection C.proj A₀).app _ e))
    {m₀ : (underlying (commutativeModulesOver.proj C.proj A₀) : SSet.{u}) _⦋0⦌}
    {m : (underlying (commutativeModulesOver.proj C.proj A) : SSet.{u}) _⦋0⦌}
    (η : Edge ((toAllModules A₀).app _ m₀) ((toAllModules A).app _ m))
    (hη : IsCoCartesianEdge (pointToAlgebras C.proj) η.edge) :
    IsUniversalArrow (moduleForget C.proj A) (c := (moduleForget C.proj A₀).app _ m₀) (d := m)
      (η.map allForget) := by
  have := C.isSymmetricMonoidal
  have hs₀ := ComplementaryLemmas.isStronglyInitial_of_isCoCartesianEdge hA₀
  let p := pointToAlgebras C.proj
  have : InnerFibration C.proj := C.isSymmetricMonoidal.isCoCartesianFibration.1
  have : InnerFibration p := _root_.FurtherTheory.innerFibration_fibre_toAlgebras
  have : Quasicategory (commutativeAlgebras C.proj : SSet.{u}) :=
    quasicategory_inf_fullSubcomplex _ _
  have : Quasicategory (allModules C : SSet.{u}) := quasicategory_of_innerFibration p
  have : Quasicategory (underlying C.proj : SSet.{u}) := quasicategory_fibre _ _
  have := quasicategory_fibre p A₀
  have := quasicategory_fibre p A
  obtain ⟨U, H, hU, hH₁, hH, hHi⟩ := exists_restriction_trivialAlgebra hA₀
  let ψ : (fibre p A₀ : SSet.{u}) ⟶ (underlying C.proj : SSet.{u}) := (fibre p A₀).ι ≫ allForget
  have h₀ : ι₀ ≫ H ≫ allForget = U ≫ ψ := by
    rw [← Category.assoc, hU, Category.assoc]
  have h₁ : ι₁ ≫ H ≫ allForget = allForget := by
    rw [← Category.assoc, hH₁, Category.id_comp]
  let κ := MapEdge.component (H ≫ allForget) h₀ h₁
  have hκ : ∀ x, IsIso (HomotopyCategory.homMk (κ x).toTruncated) :=
    (MapEdge.isInvertibleTransformation_iff _ h₀ h₁).1 hHi
  let c : (fibre p A₀ : SSet.{u}) _⦋0⦌ := ⟨(toAllModules A₀).app _ m₀,
    (vertex_mem_fibre_iff _ _ _).2 ((vertex_mem_fibre_iff _ _ _).1 m₀.1.2)⟩
  let d : (fibre p A : SSet.{u}) _⦋0⦌ := ⟨(toAllModules A).app _ m,
    (vertex_mem_fibre_iff _ _ _).2 ((vertex_mem_fibre_iff _ _ _).1 m.1.2)⟩
  -- the restricted edge is universal, and so is its composite with the comparison
  have hu := (isUniversalArrow_map_coreflection hs₀ hU hH₁ hH (c := c) (d := d)
    (η := η) hη).map_of_isEquivalence (isEquivalence_fibre_allForget hA₀)
  obtain ⟨e', he'⟩ := TwoCells.exists_homMk_eq (E := (underlying C.proj : SSet.{u}))
    (HomotopyCategory.homMk (η.map (U ≫ ψ)).toTruncated ≫
      HomotopyCategory.homMk (κ ((toAllModules A).app _ m)).toTruncated)
  have hu' : IsUniversalArrow ((fibre p A).ι ≫ allForget) (d := d) e' := by
    refine hu.of_isInvertibleTransformation (G' := (fibre p A).ι ≫ allForget)
      (h := (fibre p A).ι ▷ Δ[1] ≫ H ≫ allForget) ?_ ?_ (hHi.restrict _) (η := κ d.1) ?_ he'.symm
    · rw [ι₀_comp_assoc, h₀]
      rfl
    · rw [ι₁_comp_assoc, h₁]
    · rw [lift_whiskerRight_assoc, const_comp]
      rfl
  -- the comparison at the source is invertible
  obtain ⟨g, hg⟩ := TwoCells.exists_homMk_eq (E := (underlying C.proj : SSet.{u}))
    (inv (HomotopyCategory.homMk (κ ((toAllModules A₀).app _ m₀)).toTruncated))
  have : IsIso (HomotopyCategory.homMk g.toTruncated) := hg ▸ inferInstance
  have hv : IsUniversalArrow ((fibre p A).ι ≫ allForget) (d := d) (η.map allForget) := by
    refine hu'.precomp_of_isIso g ?_
    refine (congrArg₂ (· ≫ ·) hg (he'.trans (homMk_component_square _ h₀ h₁ η).symm)).trans ?_
    exact IsIso.inv_hom_id_assoc _ _
  let i : (fibre p A : SSet.{u}) ≅ underlying (commutativeModulesOver.proj C.proj A) :=
    fibreFibreIso (toAlgebras C.proj) (toFinPointed C.proj) A (NFin.pt 1)
  have hi : i.hom ≫ moduleForget C.proj A = ((fibre p A).ι ≫ allForget) ≫ (Iso.refl _).hom :=
    (cancel_mono (underlying C.proj).ι).1 rfl
  have := quasicategory_of_iso i
  exact IsUniversalArrow.of_isos (G := (fibre p A).ι ≫ allForget) (G' := moduleForget C.proj A) i
    (Iso.refl _) hi hv (η.map allForget) rfl

end RefinedNotions
