import Canon.Lemmas.DerivedGeometry.BaseChange.DiscretePiZero
import Canon.Lemmas.DerivedGeometry.SmoothDescent.AtlasPair
import Canon.Lemmas.DerivedGeometry.SmoothPoints.FiniteType
import Canon.Lemmas.LanglandsSpectral.LS.Nilp.ChartsOverCharts
import Mathlib.RingTheory.Smooth.AdicCompletion

/-!
# Points over complete local algebras lie in smooth charts

A smooth algebra over a complete local ring with algebraically closed residue field has a section
as soon as its special fibre is not empty.  Hence a point of a stack over such a ring comes from a
member of each smooth atlas.

## Main results

* `SatakeTheory.MainEquivalence.exists_algHom_of_smooth`: the section.
* `SatakeTheory.MainEquivalence.exists_edge_of_isSmoothAtlas`: the member of the atlas.
* `SatakeTheory.MainEquivalence.exists_smoothPoint_of_isSmoothAtlas`: the chart, with evaluation.
-/

universe u

open CategoryTheory Simplicial Opposite SSet InfinityCat DerivedGeometry DerivedGeometry.Prestack
open IsLocalRing (ResidueField maximalIdeal closedPoint)
open CommDGAlgCat (zeroHomology)
open LanglandsSpectral (constantVertex exists_iso_discreteVertex exists_isEvaluationAlong)
open SSet (edgeClass hoObj)
open scoped TensorProduct

noncomputable section

namespace SatakeTheory.MainEquivalence

/-- **A smooth algebra over a complete local ring** with algebraically closed residue field has a
section if its special fibre is not empty. -/
theorem exists_algHom_of_smooth {D B : Type u} [CommRing D] [CommRing B] [Algebra D B]
    [Algebra.Smooth D B] [IsLocalRing D] [IsAdicComplete (maximalIdeal D) D]
    [IsAlgClosed (ResidueField D)]
    (h : closedPoint D ∈ Set.range (PrimeSpectrum.comap (algebraMap D B))) :
    Nonempty (B →ₐ[D] D) := by
  have : Nontrivial (ResidueField D ⊗[D] B) := by
    obtain ⟨q, hq⟩ := h
    let a : ResidueField D →ₐ[D] B ⧸ q.asIdeal :=
      Ideal.Quotient.liftₐ (maximalIdeal D) (Algebra.ofId D (B ⧸ q.asIdeal)) fun d hd =>
        Ideal.Quotient.eq_zero_iff_mem.2
          ((congrArg (fun r => d ∈ r) (congrArg PrimeSpectrum.asIdeal hq)).mpr hd)
    exact (Algebra.TensorProduct.lift a (IsScalarTower.toAlgHom D B (B ⧸ q.asIdeal))
      fun _ _ => .all _ _).toRingHom.domain_nontrivial
  obtain ⟨M, hM⟩ := Ideal.exists_maximal (ResidueField D ⊗[D] B)
  let := Ideal.Quotient.field M
  have : Module.Finite (ResidueField D) ((ResidueField D ⊗[D] B) ⧸ M) :=
    finite_of_finite_type_of_isJacobsonRing _ _
  let e : (ResidueField D) ≃ₐ[ResidueField D] (ResidueField D ⊗[D] B) ⧸ M :=
    AlgEquiv.ofBijective (Algebra.ofId _ _) IsAlgClosed.algebraMap_bijective_of_isIntegral
  let f : B →ₐ[D] D ⧸ maximalIdeal D :=
    ((e.symm.toAlgHom.comp (Ideal.Quotient.mkₐ (ResidueField D) M)).restrictScalars D).comp
      Algebra.TensorProduct.includeRight
  obtain ⟨g, -⟩ := Algebra.FormallySmooth.exists_mkₐ_comp_eq_of_isAdicComplete f
  exact ⟨g⟩

variable {k : Type u} [CommRing k]

/-- A smooth map out of an algebra isomorphic to a complete local one has a retraction if it sees
the closed point. -/
private theorem exists_retraction_of_smooth {A B D : CommAlgCat.{u} k} (i : A ≅ D) {M : A ⟶ B}
    (hM : M.hom.toRingHom.Smooth) [IsLocalRing D] [IsAdicComplete (maximalIdeal D) D]
    [IsAlgClosed (ResidueField D)] (h : PrimeSpectrum.comap i.hom.hom.toRingHom (closedPoint D) ∈
      Set.range (PrimeSpectrum.comap M.hom.toRingHom)) : ∃ τ : B ⟶ D, M ≫ τ = i.hom := by
  let := (i.inv ≫ M).hom.toRingHom.toAlgebra
  have : IsScalarTower k D B := .of_algebraMap_eq fun r => ((i.inv ≫ M).hom.commutes r).symm
  have : Algebra.Smooth D B := RingHom.Smooth.comp
    (.of_bijective (ConcreteCategory.bijective_of_isIso i.inv)) hM
  obtain ⟨q, hq⟩ := h
  have hq' : PrimeSpectrum.comap (algebraMap D B) q = closedPoint D :=
    (congrArg (PrimeSpectrum.comap i.inv.hom.toRingHom) hq).trans (PrimeSpectrum.ext
      (Ideal.ext fun d => Iff.of_eq (congrArg (fun f : D ⟶ D => f.hom d ∈ maximalIdeal D)
        i.inv_hom_id)))
  obtain ⟨τ⟩ := exists_algHom_of_smooth ⟨q, hq'⟩
  refine ⟨CommAlgCat.ofHom (τ.restrictScalars k), (cancel_epi i.inv).1 ?_⟩
  exact (CommAlgCat.hom_ext (AlgHom.ext τ.commutes)).trans i.inv_hom_id.symm

variable {Y : Prestack k} {ι : Type (u + 1)} {v : ι → Y.points _⦋0⦌}

/-- **A point over a complete local algebra** with algebraically closed residue field comes from a
member of each smooth atlas. -/
theorem exists_edge_of_isSmoothAtlas (hv : IsSmoothAtlas Y v) (s : DiscretePoint Y.proj)
    [IsLocalRing s.R] [IsAdicComplete (maximalIdeal s.R) s.R] [IsAlgClosed (ResidueField s.R)] :
    ∃ i, Nonempty (Edge (v i) s.pt) := by
  have := animatedAlgebras.quasicategory k
  have : Quasicategory Y.points := quasicategory_of_leftFibrations Y.2
  choose c hc hcs using fun i => (hv.1 i).exists_initial s.pt
  obtain ⟨i, hi⟩ := seenPrimes_slicePointEdge_of_isJointlySurjective hv.2 hc
    (PrimeSpectrum.comap s.ringIso.hom.hom.toRingHom (closedPoint s.R))
  let γ := slicePointEdge (c i).1.2
  obtain ⟨τ, hτ⟩ := exists_retraction_of_smooth s.ringIso
    (nerve_homEquiv_of_edge (C := CommAlgCat.{u} k)
      (P := fun {R S : CommAlgCat.{u} k} (f : R ⟶ S) ↦ f.hom.toRingHom.Smooth)
      (γ.map (Y.proj ≫ animatedAlgebras.piZero k)) (hcs i).2) hi
  obtain ⟨z, hz, e, he⟩ := exists_edge_discretePoint Y.2 _ τ
  obtain ⟨f, hf⟩ := TwoCells.exists_homMk_eq (edgeClass γ ≫ edgeClass e)
  obtain ⟨t⟩ := (TwoCells.nonempty_compStruct_iff γ e f).2 hf.symm
  let z' : DiscretePoint Y.proj := ⟨z, s.R, hz⟩
  have hf₁ : DiscretePoint.hom (x := s) (y := z') f = 𝟙 _ :=
    (Iso.inv_comp_eq _).2 ((congrArg (· ≫ z'.ringIso.hom)
      (AffineOpenPoints.pointMap_comp _ Y.proj t).symm).trans ((Category.assoc _ _ _).trans
        ((congrArg (_ ≫ ·) he).trans (hτ.trans (Category.comp_id _).symm))))
  have : IsIso (DiscretePoint.hom (x := s) (y := z') f) := hf₁ ▸ inferInstance
  obtain ⟨f', -, -⟩ := exists_inverse_edge (DiscretePoint.isInvertibleEdge Y.2 (x := s) (y := z') f)
  let η := (slicePointEdge (c i).1.1).ofEq rfl (c i).2
  obtain ⟨g, -⟩ := TwoCells.exists_homMk_eq (edgeClass η ≫ edgeClass e ≫ edgeClass f')
  exact ⟨i, ⟨g⟩⟩

/-- **A point over a complete local algebra lies in a smooth chart**: it is a value of an affine
smooth over the stack. -/
theorem exists_smoothPoint_of_isSmoothAtlas {k : Type u} [Field k] [CharZero k] {Y : Prestack k}
    {v : ι → Y.points _⦋0⦌} (hT : InfinityCat.IsEquivalence (toAnimated k)) (hv : IsSmoothAtlas Y v)
    {D : CommAlgCat.{u} k} [IsLocalRing D] [IsAdicComplete (maximalIdeal D) D]
    [IsAlgClosed (ResidueField D)] {σ : Y.points _⦋0⦌} (hσ : Y.proj.app _ σ = constantVertex D) :
    ∃ (y : (smoothPoints Y : SSet.{u + 1}) _⦋0⦌) (h : hoObj y.1.1.1 ⟶ hoObj σ)
      (θ : zeroHomology (algebraOf ((dgPoints.algebra Y).app _ y.1)).1 →ₐ[k] D),
      dgPoints.IsEvaluationAlong h θ := by
  have := animatedAlgebras.quasicategory k
  have : Quasicategory Y.points := quasicategory_of_leftFibrations Y.2
  obtain ⟨j, hj⟩ := exists_iso_discreteVertex _ hσ
  obtain ⟨s, e, hs, he⟩ := Y.2.exists_edge_lift σ j
  have hei : InfinityCat.IsInvertibleEdge e := (isInvertibleEdge_iff_edge e).2
    (Y.2.isInvertibleEdge_of_map ((isInvertibleEdge_iff_edge _).1
      (isInvertibleEdge_of_edge_eq (f := j) (f' := e.map Y.proj) he.symm hj)))
  obtain ⟨e', -, -⟩ := exists_inverse_edge hei
  obtain ⟨i, ⟨a⟩⟩ := exists_edge_of_isSmoothAtlas hv ⟨s, D, hs⟩
  obtain ⟨w, b, hb⟩ := exists_dgPoint_model hT (v i)
  obtain ⟨b', -, -⟩ := exists_inverse_edge hb
  obtain ⟨θ, hθ⟩ := exists_isEvaluationAlong hσ (edgeClass b' ≫ edgeClass a ≫ edgeClass e')
  exact ⟨⟨w, mem_smoothPoints_of_isSmoothPoint
    (IsSmoothPoint.of_isInvertibleEdge (hv.1 i) b hb)⟩, _, θ, hθ⟩

end SatakeTheory.MainEquivalence

end
