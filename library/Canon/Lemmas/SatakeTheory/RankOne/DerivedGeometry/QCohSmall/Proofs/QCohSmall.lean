import Canon.DerivedGeometry.QuasiCompactScheme
import Canon.DerivedGeometry.UnderlyingScheme
import Canon.Lemmas.DerivedGeometry.EtaleLift.ToAnimatedPiZero
import Canon.Lemmas.DerivedGeometry.IndCoherent.CoherentRetract
import Canon.Lemmas.DerivedGeometry.QCohSmall.BasicOpens
import Canon.Lemmas.DerivedGeometry.QCohSmall.DGPointOpens
import Canon.Lemmas.DerivedGeometry.QCohSmall.Proofs.FibreSmall
import Canon.Lemmas.DerivedGeometry.QuasiSmooth.Charts.Algebra
import Canon.Lemmas.DerivedGeometry.QuasiSmooth.Charts.Homotopy
import Canon.Lemmas.DerivedGeometry.ZariskiRestriction.LocalHomology
import Canon.Lemmas.DerivedGeometry.ZariskiRestriction.PointRing
import Canon.Lemmas.InfinityCat.HomotopyLocallySmall
import Canon.Lemmas.InfinityCat.SectionsSmall.SubsetUnion
import Canon.Lemmas.InfinityCat.SectionsSmall.TotalSpace

/-!
# Quasi-coherent sheaves on schemes almost of finite type have small fillers

A scheme almost of finite type is covered by finitely many affine opens with Noetherian `π₀`.
Modules over one algebra have essentially small mapping spaces, hence so do sheaves over a basic
open, and, by descent along basic covers, over every open inside an affine one and over their
finite unions.  So quasi-coherent sheaves on the scheme have small fillers, and their homotopy
category is locally small.
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite SSet InfinityCat
open InfinityCat.LeftLocalization
open InfinityCat.MarkedPair

noncomputable section

namespace SatakeTheory.RankOne.InfinityCat.MarkedPair

/-- Sections over the empty set of vertices have small fillers. -/
theorem hasSmallFillers_sectionsOver_empty {Y S K : SSet.{u + 1}} (q : Y ⟶ S) (v : K ⟶ S) :
    HasSmallFillers.{u}
      (sectionsOver q ((InfinityCat.fullSubcomplex K (∅ : Set (K _⦋0⦌))).ι ≫ v)) := by
  refine hasSmallFillers_of_small fun d => ?_
  suffices Subsingleton ((sectionsOver q
      ((InfinityCat.fullSubcomplex K (∅ : Set (K _⦋0⦌))).ι ≫ v)).obj d) from inferInstance
  obtain ⟨⟨m⟩⟩ := d
  refine ⟨fun a b => SSet.yonedaEquiv.symm.injective (sectionsAt_hom_ext ?_)⟩
  ext d ⟨x, z⟩
  exact absurd (x.2 (SimplexCategory.const ⦋0⦌ d.unop 0)) (Set.notMem_empty _)

end SatakeTheory.RankOne.InfinityCat.MarkedPair

namespace SatakeTheory.RankOne.DerivedGeometry

open _root_.DerivedGeometry

variable {k : Type u} [Field k] [Algebra ℚ k]

/-- `π₀` of the animated algebra of a dg algebra. -/
abbrev piZeroDG (k : Type u) [CommRing k] : DGAlgebra k ⟶ nerve (CommAlgCat.{u} k) :=
  toAnimated k ≫ animatedAlgebras.piZero k

/-- The dg algebras, at the one point set. -/
abbrev atOne (k : Type u) [CommRing k] : DGAlgebra k ⟶ DGAlgebra k ⊗ NFin.{u + 1} :=
  lift (𝟙 (DGAlgebra k)) (SSet.const (NFin.pt.{u + 1} 1))

namespace Prestack

open _root_.DerivedGeometry.Prestack

variable {k : Type u} [Field k] [Algebra ℚ k] {Z : Prestack k}

omit [Algebra ℚ k] in
/-- The ring of a dg point is that of the point under it. -/
theorem pointRing_dgPoints (z : (dgPoints Z : SSet.{u + 1}) _⦋0⦌) :
    pointRing (piZeroDG k) (dgPoints.algebra Z) z =
      pointRing (animatedAlgebras.piZero k) Z.proj z.1.1 :=
  congrArg (fun A => nerveEquiv ((animatedAlgebras.piZero k).app _ A))
    (show Z.proj.app _ z.1.1 = (toAnimated k).app _ z.1.2 from z.2).symm

omit [Algebra ℚ k] in
/-- A quasi-compact scheme is covered by finitely many opens, each of which has a dg point as
its initial point. -/
theorem exists_dg_affine_cover (hT : InfinityCat.IsEquivalence (toAnimated k))
    (hcov : HasFiniteAffineOpenCover (animatedAlgebras.piZero k) Z.proj) :
    ∃ (n : ℕ) (c : Fin n → AffineChart Z) (P : Fin n → Set (Z.points _⦋0⦌)),
      (∀ i, IsZariskiOpen (animatedAlgebras.piZero k) Z.proj (P i) ∧
        ∃ h : (c i).1.1.1 ∈ (InfinityCat.fullSubcomplex Z.points (P i)).obj (op ⦋0⦌),
          IsStronglyInitial (X := (InfinityCat.fullSubcomplex Z.points (P i) : SSet.{u + 1}))
            ⟨(c i).1.1.1, h⟩) ∧
      ∀ x, IsField (pointRing (animatedAlgebras.piZero k) Z.proj x) → ∃ i, x ∈ P i := by
  obtain ⟨-, hq, -⟩ := isEquivalence_dgPoints_fst hT Z
  obtain ⟨n, P, hP, hmem⟩ := hcov
  choose x hx using fun i => (hP i).2
  have hopen : ∀ i, IsAffineOpenPoint Z (x i).1 := fun i => ⟨P i, (hP i).1, (x i).2, hx i⟩
  choose c e he using fun i => exists_chart_of_isAffineOpenPoint hT (hopen i)
  choose P' hP' hc hinit using fun i => (c i).2
  refine ⟨n, c, P', fun i => ⟨hP' i, hc i, hinit i⟩, fun z hz => ?_⟩
  obtain ⟨i, hi⟩ := hmem z hz
  obtain ⟨I⟩ := (he i).nonempty_invStruct
  obtain ⟨a⟩ := nonempty_edge_of_mem (hx i) hi
  exact ⟨i, (hP' i).mem_of_edge a
    ((hP' i).mem_of_edge I.inv ((vertex_mem_fullSubcomplex_iff _).1 (hc i)))⟩

variable (hT : InfinityCat.IsEquivalence (toAnimated k))
  (hdesc : ∀ (s : (DGAlgebra k) _⦋0⦌) (n : ℕ)
      (f : Fin n → pointRing (piZeroDG k) (𝟙 (DGAlgebra k)) s),
    Ideal.span (Set.range f) = ⊤ → Descends (moduleFamilyProj k) (sliceEnd s ≫ atOne k)
      (InfinityCat.fullSubcomplex (LeftLocalization.slice s) (unitArrows (piZeroDG k) f)).ι)

include hT hdesc

/-- Sheaves, as sections over the dg points, have small fillers when finitely many opens contain
the points with values in fields and belong to a class of opens that is closed under intersection
and on each of which sheaves have small fillers. -/
theorem hasSmallFillers_sectionsOver_dgPoints_of_class {n : ℕ}
    {P : Fin n → Set (Z.points _⦋0⦌)}
    (hP : ∀ i, IsZariskiOpen (animatedAlgebras.piZero k) Z.proj (P i))
    (hmem : ∀ x, IsField (pointRing (animatedAlgebras.piZero k) Z.proj x) → ∃ i, x ∈ P i)
    (𝒞 : Set (Set ((dgPoints Z : SSet.{u + 1}) _⦋0⦌)))
    (hedge : ∀ V ∈ 𝒞, ∀ {a b : (dgPoints Z : SSet.{u + 1}) _⦋0⦌}, Edge a b → a ∈ V → b ∈ V)
    (hinter : ∀ V ∈ 𝒞, ∀ V' ∈ 𝒞, V ∩ V' ∈ 𝒞)
    (hsmallC : ∀ V ∈ 𝒞, HasSmallFillers.{u} (sectionsOver (moduleFamilyProj k)
      ((InfinityCat.fullSubcomplex (dgPoints Z : SSet.{u + 1}) V).ι ≫
        dgPoints.algebra Z ≫ atOne k)))
    (hmemC : ∀ i, {z : (dgPoints Z : SSet.{u + 1}) _⦋0⦌ | z.1.1 ∈ P i} ∈ 𝒞) :
    HasSmallFillers.{u} (sectionsOver (moduleFamilyProj k) (dgPoints.algebra Z ≫ atOne k)) := by
  have := innerFibration_moduleFamilyProj k
  let Q : Fin n → Set ((dgPoints Z : SSet.{u + 1}) _⦋0⦌) := fun i => {z | z.1.1 ∈ P i}
  have hQ : ∀ i, IsZariskiOpen (piZeroDG k) (dgPoints.algebra Z) (Q i) := fun i =>
    IsZariskiOpen.dgPoints (hP i)
  refine (descends_iUnion_of_isZariskiOpen hT hdesc (X := (dgPoints Z : SSet.{u + 1}))
    (p := dgPoints.algebra Z) (leftFibrations_algebra Z) Q hQ
    (fun z hz => hmem z.1.1 (pointRing_dgPoints z ▸ hz))).hasSmallFillers_sectionsOver ?_
  obtain hn | hn := isEmpty_or_nonempty (Fin n)
  · rw [Set.iUnion_of_empty]
    exact InfinityCat.MarkedPair.hasSmallFillers_sectionsOver_empty _ _
  have hsmall := hasSmallFillers_sectionsOver_iUnion (q := moduleFamilyProj k)
    (dgPoints.algebra Z ≫ atOne k) 𝒞 hedge hinter hsmallC Finset.univ_nonempty Q
    fun i _ => hmemC i
  have hU : (⋃ i ∈ (Finset.univ : Finset (Fin n)), Q i) = ⋃ i, Q i :=
    Set.iUnion_congr fun j => Set.ext fun x => by simp
  rwa [hU] at hsmall

omit hT hdesc in
/-- Sheaves have small fillers when sections of modules over the dg points have. -/
theorem hasSmallFillers_qcoh_of_sectionsOver (h : HasSmallFillers.{u}
      (sectionsOver (moduleFamilyProj k) (dgPoints.algebra Z ≫ atOne k))) :
    HasSmallFillers.{u} (QCoh Z : SSet.{u + 1}) := by
  have hb : baseAt (dgPoints.algebra Z ▷ NFin.{u + 1}) (NFin.pt.{u + 1} 1) =
      dgPoints.algebra Z ≫ atOne k := by
    rw [baseAt, lift_whiskerRight, Category.id_comp, comp_lift, Category.comp_id, comp_const]
  obtain ⟨F, hF⟩ := exists_restrict (q := moduleFamilyProj k)
    (g := dgPoints.algebra Z ▷ NFin.{u + 1}) (t := NFin.pt.{u + 1} 1)
    (g' := fst (dgPoints Z : SSet.{u + 1}) Δ[0] ≫ dgPoints.algebra Z ≫ atOne k)
    (t' := stdSimplex.obj₀Equiv.symm 0) (𝟙 _) (by rw [Category.id_comp, hb, baseAt_fst])
  have hiso : IsIso F := isIso_of_restrict_id (by rw [hb, baseAt_fst]) hF
  exact HasSmallFillers.of_iso (@asIso _ _ _ _ F hiso) h

end Prestack

end SatakeTheory.RankOne.DerivedGeometry

end
