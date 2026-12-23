import Canon.Lemmas.DerivedGeometry.ClassifyingStack.Sections.Exists
import Canon.Lemmas.LanglandsTheory.Tori.Proofs.LocalSystemsProduct
import Canon.Lemmas.LanglandsSpectral.LS.Nilp.Proofs.InducedPoints
import Canon.Lemmas.LanglandsSpectral.RK1.ClassifyingRestriction
import Canon.Lemmas.MainEquivalence.LeviDatum.InnerMaps
import Canon.Lemmas.MainEquivalence.LeviDatum.RadicalCoroots
import Canon.Lemmas.MainEquivalence.LocalSystems.Proofs.Dictionary
import Canon.Lemmas.MainEquivalence.Slice.ParabolicConjugates
import Canon.Lemmas.SatakeTheory.Tori.Proofs.InducedClasses
import Canon.MainEquivalence.IrreducibleLocalSystem

/-!
# Reducible local systems and standard maximal parabolic subgroups

A local system of a reductive group over a field is reducible only if over a larger field it comes
from a local system of a standard maximal parabolic subgroup.

## Main results

* `MainEquivalence.exists_maximal_cocharacter`: standard maximal parabolic subgroups exist.
* `SatakeTheory.MainEquivalence.exists_point_of_reduction`: reductions are local systems of the
  smaller group.
* `SatakeTheory.MainEquivalence.exists_point_of_not_isIrreducible`: reducible local systems.
-/

noncomputable section

universe u

open CategoryTheory Limits Simplicial Opposite AlgebraicGeometry ClassicalLanglands DerivedGeometry
  DerivedGeometry.Prestack InfinityCat InfinityCat.mappingFibration LanglandsStatement
  LanglandsSpectral HopfAlgebra PositiveGradedBialgebra SatakeTheory.Parabolic SSet
open SSet.ArrowRetraction
open MainEquivalence (ParabolicFunctions)
open LanglandsTheory (exists_inducedMap)
open SatakeTheory.Tori (isInducedClassifyingMap_comp)

/-- **Standard maximal parabolic subgroups** exist: there are cocharacters that are positive on a
given simple root and vanish on the others. -/
theorem MainEquivalence.exists_maximal_cocharacter {k H Λ : Type u} [Field k] [IsAlgClosed k]
    [CharZero k] [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
    [ConnectedSpace (PrimeSpectrum H)] [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
    (hH : IsReductive k H) (B : BorelTorus k H Λ) {α : Λ} (hα : α ∈ B.simpleRoots) :
    ∃ l, B.IsDominant l ∧ 0 < l α ∧ ∀ β ∈ B.simpleRoots, β ≠ α → l β = 0 := by
  obtain ⟨ι, _, R, _, _, ⟨F⟩⟩ := hH.exists_rootDecomposition B.torus_surjective fun _ hξ =>
    IsReductive.mem_range_torusLieHom_of_forall_lie_eq_zero B.torus_surjective B.isMaximalTorus
      hH hξ
  obtain ⟨b, hb⟩ := F.exists_base_borel_eq
  obtain ⟨i, hi, rfl⟩ := F.simpleRoots_eq hb ▸ hα
  obtain ⟨l, hl⟩ := exists_face b {j | j ≠ i}
  refine ⟨l, ?_, (hl i hi).1.lt_of_ne' fun h => (hl i hi).2.1 h rfl, fun β hβ h => ?_⟩
  · intro β hβ
    obtain ⟨j, hj, rfl⟩ := F.positiveRoots_eq hb ▸ hβ
    refine RootPairing.Base.IsPos.induction_on_add hj (fun j hj => (hl j hj).1)
      fun j m n h hj hm => ?_
    rw [h, map_add]
    exact add_nonneg hj (hl m hm).1
  · obtain ⟨j, hj, rfl⟩ := F.simpleRoots_eq hb ▸ hβ
    exact (hl j hj).2.2 fun hij => h (congrArg _ hij)

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
  {X : Over (Spec (CommRingCat.of k))} [IsSeparated X.hom] [SmoothOfRelativeDimension 1 X.hom]
  {H : Type u} [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  [ConnectedSpace (PrimeSpectrum H)] (hH : IsReductive k H) {BG : Prestack k}
  {η : classifyingPoints k H ⟶ BG.obj} (hη : IsClassifyingStack k H η)
  {f : Over.mk (nerveMap (localSystemAlgebras X H) ≫ animatedAlgebras.ofAlgebraFunctor k) ⟶
    (localSystems X BG).obj} (hf : IsLocalSystemDictionary η f)

include hH hη hf

/-- **A local system with a reduction** to a smaller group comes from a local system of this
group. -/
theorem exists_point_of_reduction {H' : Type u} [CommRing H'] [HopfAlgebra k H']
    [Algebra.FiniteType k H'] {π : H →ₐc[k] H'} {Z : Prestack k}
    {η' : classifyingPoints k H' ⟶ Z.obj} (hη' : IsClassifyingStack k H' η') {p : Z ⟶ BG}
    (hp : IsInducedClassifyingMap π η' η p)
    (a : Reduction π X) (ha : IsField a.bundle.toBunPoint.algebra) :
    ∃ z : DiscretePoint (localSystems X Z).proj, z.R = a.bundle.toBunPoint.algebra ∧
      Nonempty (hoObj (localSystemPoint f a.bundle).pt ≅
        hoObj ((Hom.points (localSystemsMap X p)).app _ z.pt)) := by
  have := animatedAlgebras.quasicategory k
  have : Algebra.Smooth k H := smooth_of_charZero
  obtain ⟨μ, hμ⟩ := hH.exists_isNormalizedIntegral
  obtain ⟨⟨ψ, ρ, hρ, hψ, hρc, hf⟩, -⟩ := hf
  obtain ⟨ψ', hψ', hψ'₁⟩ := exists_torsorsMap_fibrewise (isEquivalence_toAnimated k) hη'
    (isInitialOver_torsorArrows_of_finiteType hη')
  obtain ⟨g', hg', -⟩ := exists_classifyingFamily_connectionTorsors (X := X) (fieldBundles X H') ψ'
    hψ'₁ ρ hρ hρc
  let i := ObjectProperty.ιOfLE (le_top : fieldBundles X H ≤ ⊤)
  obtain ⟨K, h₀, h₁, hK⟩ := exists_homotopy_fieldReductions hμ hη hp hψ hψ' hρc
    (isClassifyingFamily_comp hf i) hg'
  let b : (fieldReductions π X).FullSubcategory := ⟨a, ha⟩
  let A := LocalSystemPoint.toBunPoint a.bundle
  let z : DiscretePoint (localSystems X Z).proj :=
    ⟨g'.left.app _ (nerveEquiv.symm ((reductionSmall π X).obj b)), A.algebra,
      congrArg (fun h => h.app (op ⦋0⦌) (nerveEquiv.symm ((reductionSmall π X).obj b))) (Over.w g')⟩
  let c := MapEdge.component K h₀ h₁ (ComposableArrows.mk₀ b)
  have e₀ : (nerveMap (reductionSmall π X) ≫ g'.left ≫ (localSystemsMap X p).hom.left).app (op ⦋0⦌)
      (ComposableArrows.mk₀ b) = (Hom.points (localSystemsMap X p)).app _ z.pt :=
    congrArg (fun v => (localSystemsMap X p).hom.left.app _ (g'.left.app (op ⦋0⦌) v))
      (ComposableArrows.ext₀ rfl)
  have e₁ : (nerveMap (reductionBundle π X) ≫
      (restrictionMap (localSystemAlgebras X H) i ≫ f).left).app (op ⦋0⦌)
      (ComposableArrows.mk₀ b) = (localSystemPoint f a.bundle).pt :=
    congrArg (f.left.app (op ⦋0⦌)) (ComposableArrows.ext₀ rfl)
  let d : Edge ((Hom.points (localSystemsMap X p)).app _ z.pt) (localSystemPoint f a.bundle).pt :=
    c.ofEq e₀ e₁
  have hd : (localSystems X BG).proj.app _ d.edge = (animatedAlgebras k).σ 0
      ((localSystems X BG).proj.app _ ((Hom.points (localSystemsMap X p)).app _ z.pt)) :=
    (proj_component h₀ h₁ hK b).trans (congrArg _ (congrArg _ e₀))
  have hzd : (localSystems X BG).proj.app _ ((Hom.points (localSystemsMap X p)).app _ z.pt) =
      (localSystems X BG).proj.app _ (localSystemPoint f a.bundle).pt :=
    (congrArg (fun h => h.app (op ⦋0⦌) z.pt) (Hom.points_proj (localSystemsMap X p))).trans
      (z.3.trans (localSystemPoint f a.bundle).3.symm)
  have : IsIso (imageClass (localSystems X BG).proj (edgeClass d)) := by
    rw [imageClass_of_edge_over hzd d hd]
    infer_instance
  have : Quasicategory (localSystems X BG).points := quasicategory_points _
  have hi := isIso_of_isIso_imageClass (localSystems X BG).property (edgeClass d)
  exact ⟨z, rfl, ⟨(@asIso _ _ _ _ _ hi).symm⟩⟩

/-- **A reducible local system** comes, over a larger field, from a local system of a standard
maximal parabolic subgroup. -/
theorem exists_point_of_not_isIrreducible {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ]
    [Module.Finite ℤ Λ] (B : BorelTorus k H Λ)
    {A : LocalSystemPoint X ((Spec (.of H)).asOver (Spec (.of k)))} (hA : ¬ A.IsIrreducible) :
    ∃ α ∈ B.simpleRoots, ∃ l : Λ →+ ℤ, B.radicalCoroots l = l ∧ 0 < l α ∧
      (∀ β ∈ B.simpleRoots, β ≠ α → l β = 0) ∧
      ∀ {BP : Prestack k} {η' : classifyingPoints k (ParabolicFunctions B.torus l) ⟶ BP.obj}
        {p : BP ⟶ BG}, IsClassifyingStack k _ η' → IsInducedClassifyingMap
          (Bialgebra.Quotient.mkBialgHom (R := k) (attractorIdeal (innerAction B.torus) l)) η' η p →
        ∃ z : DiscretePoint (localSystems X BP).proj, IsField z.R ∧
          Nonempty (hoObj (localSystemPoint f A).pt ⟶
            hoObj ((Hom.points (localSystemsMap X p)).app _ z.pt)) := by
  simp only [LocalSystemPoint.IsIrreducible, not_forall] at hA
  obtain ⟨C, hC, m, H', _, _, π, hπ, Q, c, w, hw, hinj⟩ := hA
  obtain ⟨α, hα, g, hg⟩ := _root_.MainEquivalence.exists_simpleRoot_of_not_injective hH B hπ hinj
  obtain ⟨l, hl, hl', hlα, hlβ⟩ : ∃ l, B.IsDominant l ∧ B.radicalCoroots l = l ∧ 0 < l α ∧
      ∀ β ∈ B.simpleRoots, β ≠ α → l β = 0 := by
    obtain ⟨l, hl, hlα, hlβ⟩ := _root_.MainEquivalence.exists_maximal_cocharacter hH B hα
    have h {β} (hβ) := BorelTorus.apply_radicalCoroots hH hl (α := β) hβ
    have h₀ := h (B.simpleRoots_subset hα)
    exact ⟨_, fun β hβ => (h hβ).1, BorelTorus.radicalCoroots_radicalCoroots hH hl,
      h₀.1.lt_of_ne' fun h => hlα.ne' (h₀.2.1 h),
      fun β hβ hβα => (h (B.simpleRoots_subset hβ)).2.2 (hlβ β hβ hβα)⟩
  refine ⟨α, hα, l, hl', hlα, hlβ, fun {BP η' p} hη' hp => ?_⟩
  have : Algebra.FiniteType k H' := .of_surjective (π : H →ₐ[k] H') hπ.1
  obtain ⟨BQ, η₁, -, hη₁, -⟩ := exists_classifyingStack_point k H' (isEquivalence_toAnimated k)
  let ψ := quotientHom (π.comp (pointConjugationHom g)) (hg l hl hlβ)
  obtain ⟨q, hq⟩ := exists_inducedMap hη₁ hη' ψ
  have e : (ψ.comp (Bialgebra.Quotient.mkBialgHom (R := k) _)).comp
      (pointConjugationHom (pointInv g)) = π :=
    BialgHom.ext fun a => congrArg π (pointConjugation_pointInv g a)
  have hqp := _root_.MainEquivalence.isInducedClassifyingMap_comp_pointConjugationHom
    (isInducedClassifyingMap_comp hq hp) (pointInv g)
  rw [e] at hqp
  obtain ⟨z, hz, ⟨i⟩⟩ := exists_point_of_reduction hH hη hf hη₁ hqp ⟨C, Q, c, w, hw⟩ hC
  refine ⟨⟨(Hom.points (localSystemsMap X q)).app _ z.pt, z.R, (congrArg
    (fun h => h.app (op ⦋0⦌) z.pt) (Hom.points_proj (localSystemsMap X q))).trans z.3⟩, hz ▸ hC,
    ⟨edgeClass ((nerve.edgeMk (ObjectProperty.homMk m)).map f.left) ≫ i.hom ≫
      eqToHom (congrArg hoObj ?_)⟩⟩
  exact congrArg (fun h : localSystems X BQ ⟶ localSystems X BG => (Hom.points h).app _ z.pt)
    (localSystemsMap_comp X q p)

end SatakeTheory.MainEquivalence
