import Canon.Lemmas.FoundationalLemmas.FixedPoints.Component
import Canon.Lemmas.Supplements.TheorySpaces.ConnectedFamilies

/-!
# Maps to spectra without homotopy in positive degrees

The infinite loop space of a spectrum without homotopy in positive degrees has contractible
components. So a map to the spectrum from the suspension spectrum of a simplicial set is zero as
soon as it is zero on the vertices.

## Main definitions

* `Supplements.TheorySpaces.zeroMap W K`: the constant map from `K` to the infinite loop space.

## Main results

* `Supplements.TheorySpaces.eq_zero_of_vertices`: the statement.
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite HigherCat SSet
open CobordismProgram FurtherNotions.CharacterDual SequentialSpectrum FurtherTheory.FreeSuspension
open FoundationalLemmas.FixedPoints (componentIncl bijective_componentIncl)
open scoped Topology

noncomputable section

namespace Supplements.TheorySpaces

/-- Let the homotopy groups of a space at `x₀` be trivial in positive degrees. Then maps from a cell
complex to the path component of `x₀` are homotopic. -/
theorem mk_eq_mk_of_mem_pathComponent {T : TopCat.{0}} {x₀ : T} {K : SSet.{0}}
    (hπ : ∀ k : ℕ, 0 < k → Subsingleton (HomotopyGroup (Fin k) T x₀)) {f g : toTop.obj K ⟶ T}
    (hf : ∀ p, f p ∈ pathComponent x₀) (hg : ∀ p, g p ∈ pathComponent x₀) :
    HomotopyClass.mk (sSetTopAdj.homEquiv K T f) =
      HomotopyClass.mk (sSetTopAdj.homEquiv K T g) := by
  let C : TopCat.{0} := TopCat.of (pathComponent x₀)
  let i : C ⟶ T := TopCat.ofHom (componentIncl x₀)
  let c₀ : pathComponent x₀ := ⟨x₀, mem_pathComponent_self x₀⟩
  have hC := isWeakEquivalence_toUnit_toSSet (T := C) fun y k hk => by
    have : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
    have : Subsingleton (HomotopyGroup (Fin k) T (componentIncl x₀ c₀)) := hπ k hk
    exact HomotopyGroup.subsingleton_of_joined (PathConnectedSpace.joined c₀ y)
      (bijective_componentIncl x₀ k c₀).1.subsingleton
  have : SSet.KanComplex (TopCat.toSSet.obj C) := TopCat.kanComplex_toSSet_obj _
  have key (a b : K ⟶ TopCat.toSSet.obj C) : HomotopyClass.mk a = HomotopyClass.mk b :=
    (bijective_postcomp_of_isWeakEquivalence (K := K) hC).1
      (congrArg HomotopyClass.mk (toUnit_unique (a ≫ toUnit _) (b ≫ toUnit _)))
  let r (f : toTop.obj K ⟶ T) (hf : ∀ p, f p ∈ pathComponent x₀) : toTop.obj K ⟶ C :=
    TopCat.ofHom ⟨fun p => ⟨f p, hf p⟩, f.hom.continuous.subtype_mk _⟩
  have hr (f : toTop.obj K ⟶ T) (hf : ∀ p, f p ∈ pathComponent x₀) :
      sSetTopAdj.homEquiv K C (r f hf) ≫ TopCat.toSSet.map i = sSetTopAdj.homEquiv K T f :=
    (sSetTopAdj.homEquiv_naturality_right (r f hf) i).symm
  rw [← hr f hf, ← hr g hg]
  exact congrArg (HomotopyClass.postcomp K (TopCat.toSSet.map i)) (key _ _)

variable {W : SequentialSpectrum.{0}} (hW : ∀ k : ℕ, 0 < k → Subsingleton (W.homotopyGroup k))
  {K : SSet.{0}}

variable (W) in
/-- The base vertex of the infinite loop space of a spectrum. -/
def baseVertex : ((simplicialStabilisation.obj W).X 0) _⦋0⦌ :=
  CoherentSpectrumMap.baseAt (simplicialStabilisation.obj W) 0 (op ⦋0⦌)

include hW in
/-- Maps to the component of the base vertex are homotopic. -/
theorem mk_eq_mk_of_level {f g : K ⟶ (simplicialStabilisation.obj W).X 0}
    (hf : ∀ v : K _⦋0⦌, SSet.π₀.mk (f.app _ v) = SSet.π₀.mk (baseVertex W))
    (hg : ∀ v : K _⦋0⦌, SSet.π₀.mk (g.app _ v) = SSet.π₀.mk (baseVertex W)) :
    HomotopyClass.mk f = HomotopyClass.mk g := by
  let X := (simplicialStabilisation.obj W).X 0
  let R := spectrumRealisation.obj (simplicialStabilisation.obj W)
  have hb : R.base 0 = X.toTopVertex (baseVertex W) :=
    (congrArg (toTopSimplexMap (baseVertex W)) (Subsingleton.elim _ _)).trans
      (toTopVertex_eq (baseVertex W)).symm
  have key (f : K ⟶ X) (hf : ∀ v : K _⦋0⦌, SSet.π₀.mk (f.app _ v) = SSet.π₀.mk (baseVertex W))
      (p) : toTop.map f p ∈ pathComponent (R.base 0) := by
    obtain ⟨v, hv⟩ := exists_joined_toTopVertex p
    have h := hv.map (toTop.map f).hom.continuous
    rw [hb]
    refine Joined.trans ((joined_toTopVertex_iff _ _).2 (hf v).symm) ?_
    rwa [← toTop_map_toTopVertex]
  have : SSet.KanComplex ((𝟭 SSet.{0}).obj X) :=
    coherentMapsSpace.kanComplex_simplicialStabilisation W 0
  have : SSet.KanComplex ((toTop ⋙ TopCat.toSSet).obj X) := TopCat.kanComplex_toSSet_obj _
  refine (bijective_postcomp_of_isWeakEquivalence (K := K)
    (Realization.isWeakEquivalence_sSetTopAdj_unit X)).1 ?_
  have h := mk_eq_mk_of_mem_pathComponent (K := K)
    (fun k hk => subsingleton_realisation_level (hW k hk)) (key f hf) (key g hg)
  have e (f : K ⟶ X) : sSetTopAdj.homEquiv K _ (toTop.map f) = f ≫ sSetTopAdj.unit.app X := by
    rw [Adjunction.homEquiv_unit]
    exact (sSetTopAdj.unit.naturality f).symm
  rw [e, e] at h
  exact h

variable (W K) in
/-- The constant map to the infinite loop space. -/
def zeroMap : K ⟶ infiniteLoop W :=
  SpectrumSmash.ofVertex (coherentMapsSpace.ofHom (wedge.zero _ _))

variable (W K) in
/-- Its class is the zero map of spectra. -/
theorem classesEquiv_zeroMap : classesEquiv K W (HomotopyClass.mk (zeroMap W K)) = 0 := by
  have h : coherentMapsSpace.homotopyMap
      (SpectrumSmash.classEquiv.symm (HomotopyClass.mk (zeroMap W K))) = 0 := by
    refine (congrArg (fun v => coherentMapsSpace.homotopyMap (SSet.π₀.mk v))
      (SpectrumSmash.toVertex_ofVertex _)).trans ?_
    rw [coherentMapsSpace.homotopyMap_ofHom, realisationHo_map_zero, Limits.zero_comp]
  exact (congrArg (fun w => toHomotopyCategory.map (inv (comparison K)) ≫ w) h).trans
    Limits.comp_zero

include hW in
/-- **Spectra without homotopy in positive degrees**: a map to such a spectrum from the suspension
spectrum of a simplicial set is zero if it is zero on all vertices. -/
theorem eq_zero_of_vertices (u : HomotopyClasses (suspensionSpectrum (Plus K) (.inr .unit)) W)
    (hu : ∀ v : Δ[0] ⟶ K, toHomotopyCategory.map (plusMap v) ≫ u = 0) : u = 0 := by
  obtain ⟨c, rfl⟩ := (classesEquiv K W).surjective u
  obtain ⟨f, rfl⟩ := HomotopyClass.mk_surjective c
  have hL := coherentMapsSpace.kanComplex_simplicialStabilisation W
  have : SSet.KanComplex (infiniteLoop W) := coherentMapsSpace.kanComplex hL _
  have : SSet.KanComplex ((simplicialStabilisation.obj W).X 0) := hL 0
  have key (v : K _⦋0⦌) :
      SSet.π₀.mk ((f ≫ evalLevel _ 0).app _ v) = SSet.π₀.mk (baseVertex W) := by
    let i : Δ[0] ⟶ K := SSet.yonedaEquiv.symm v
    have h₁ : HomotopyClass.mk (i ≫ f) = HomotopyClass.mk (zeroMap W Δ[0]) :=
      (classesEquiv Δ[0] W).injective ((classesEquiv_precomp W i (HomotopyClass.mk f)).trans
        ((hu i).trans (classesEquiv_zeroMap W _).symm))
    have h₂ := (mk_eq_mk_iff_of_point (SSet.yonedaEquiv (𝟙 _))).1
      (congrArg (HomotopyClass.postcomp Δ[0] (evalLevel _ 0)) h₁)
    exact (congrArg (fun w => SSet.π₀.mk ((f ≫ evalLevel _ 0).app _ w))
      (SSet.yonedaEquiv.apply_symm_apply v).symm).trans h₂
  rw [← classesEquiv_zeroMap W K]
  exact congrArg (classesEquiv K W) ((bijective_postcomp_of_isWeakEquivalence (K := K)
    (isWeakEquivalence_evalLevel hL 0)).1 (mk_eq_mk_of_level hW key fun _ => rfl))

end Supplements.TheorySpaces
