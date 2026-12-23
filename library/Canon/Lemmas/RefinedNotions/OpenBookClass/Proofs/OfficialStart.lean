/-
Every open book has a turned two-handle between canonical systems with a homogeneous class.
-/
import Canon.Lemmas.RefinedNotions.OpenBookClass.Proofs.BasedSystems
import Canon.Lemmas.RefinedNotions.OpenBookClass.Proofs.BookWinding
import Canon.Lemmas.RefinedNotions.OpenBookClass.Proofs.JoinedTriple
import Canon.Lemmas.RefinedNotions.OpenBookClass.Proofs.TripleValue
import Canon.Lemmas.RefinedNotions.OpenBookClass.Proofs.TripleValues
import Canon.Lemmas.RefinedNotions.SignedNaturality.OfficialVertices.Proofs.AbsoluteCanonical
import Canon.Lemmas.RefinedNotions.SignedTwoHandle.Proofs.AbsoluteMaps

/-!
# The first value of an open book

The class of an open book over the integers is defined by all its values, for systems of
orientations that are canonical on both manifolds.  There is a value: the wound triple of the book,
wound further in the directions of all periodic domains, has canonical systems on both sides.

## Main result

* `RefinedNotions.OpenBookClass.exists_image`: the value.
-/

open scoped Manifold ContDiff Polynomial
open Set HeegaardFloer Manifold3 FloerAnalysis RefinedNotions.SignedNaturality
open FarFloer.ContactIndependence FurtherProofs.ContactClass
open FloerTheory.TwistedInfinity (exists_chernVector)
open FloerAnalysis.TurnedTwoHandleTriple (reversed)
open FurtherProofs.FloerNaturality (markedMulti)

noncomputable section

namespace RefinedNotions.OpenBookClass

variable {X : BasedThreeManifold} {K : Knot.Link (𝓡 3) X.carrier 1} {ρ : X.carrier → ℂ}
  {α : (x : X.carrier) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}

/-- **The first value of an open book**: some triple of the surgery on its binding, turned around,
has canonical systems on both sides and a homogeneous class to carry. -/
theorem exists_image (hK : IsSupportingOpenBook X.orientation α K ρ) (S : BindingSurgery X K ρ)
    (hg : IsCobordismClass.HasHighGenus ↥{q | S.fibration q = 1}) {s : X.SpinClass}
    (hs : IsContactSpinClass X.orientation α s) :
    ∃ (n₀ : FloerVertex (reversed S.result) .hat S.canonicalClass)
      (o₀ : n₀.diagram.Orientations) (n : FloerVertex (reversed X) .hat s)
      (o : n.diagram.Orientations)
      (σ : TurnedTwoHandleTriple S.isTwoHandle n₀.diagram n₀.path n.diagram n.path)
      (m : n₀.diagram.integralHomology o₀ n₀.path .hat univ →ₗ[ℤ[X]]
        n.diagram.integralHomology o n.path .hat univ) (c₀ : StatementNotions.integralGroup n₀ o₀)
      (a : n₀.diagram.integralHomology o₀ n₀.path .hat univ),
      n₀.diagram.IsCanonicalOrientation o₀ S.canonicalClass ∧
      n.diagram.IsCanonicalOrientation o s ∧
      n₀.diagram.IsHomogeneousGenerator o₀ n₀.path
        (n₀.diagram.spinGenerators S.canonicalClass) c₀ ∧
      IsOpenBookClass.IsInSummand n₀ o₀ c₀ a ∧ IsIntegralTwoHandleMap σ o₀ o m := by
  obtain ⟨B⟩ := nonempty_bookFrame hK.2.1 S
  obtain ⟨g, hg1, hgS⟩ := id hg
  obtain ⟨g', h, hgS'⟩ := B.exists_isOfType_fibration
  have : NeZero B.number := ⟨by rw [h, ← hgS.genus_eq_of_punctured hgS' rfl]; omega⟩
  have hρ : ContMDiffOn (𝓡 3) 𝓘(ℝ, ℂ) ∞ ρ (⋃ j, range (K j))ᶜ := fun x hx =>
    (hK.2.1.1 x hx).1.contMDiffWithinAt
  obtain ⟨F, hF, htip⟩ := B.exists_isFrame hρ one_pos
  obtain ⟨A, c, hAρ, hA⟩ := B.exists_angle hρ
  have hA := (hA F hF).1
  -- the wound triple on a surface without spheres
  obtain ⟨T, _, _, _, _, φ, hφ, -, hgen⟩ :=
    exists_isGeneric_transport F (n := 3) (by omega) finite_empty
  have hw := (F.transport φ hφ).bumpPoint_notMem (n := 3) (j := 1) (by omega)
  have hF' := isFrame_carriedBook B φ hφ hF
  have htip' := hasTipsBeside_transport htip φ hφ
  have hA' := hA.transport φ hφ
  obtain ⟨Δ⟩ := ((F.transport φ hφ).bumpTriple 3 hw).nonempty_multiAnalyticData
  -- wound further, until both manifolds have canonical systems
  obtain ⟨v₀, hv₀⟩ := exists_chernVector
    (woundDiagram hF' htip' one_pos hA' one_pos (by omega) (hgen _ hw) Δ) S.canonicalClass
  obtain ⟨v, hv⟩ := exists_chernVector
    (coreDiagram hF' htip' one_pos hA' one_pos (by omega) (hgen _ hw) Δ) s
  have : NeZero (carriedBook B φ hφ).number := this
  obtain ⟨k, W, w, hWl, hj, hW₀, hW, hbd₀, hbd, hμK, hμ⟩ := exists_windFrame_of_book hK hF' htip'
    one_pos hA' (by omega) (hgen _ hw) Δ hs hv₀ hv
  obtain ⟨h₁, h₂, h₃, -⟩ := hF'.isTurnedTriple_bump htip' one_pos hA' one_pos (by omega) hw
  obtain ⟨D, e, hD, hDs, hDK, H⟩ := exists_joinedTriple h₁ h₂ h₃ (hgen _ hw) Δ hv₀ hv hWl hj hW₀ hW
    hbd₀ hbd (((F.transport φ hφ).bumpTriple 3 hw).curve_isSmoothEmbedding 2 (Fin.last _)) hμK hμ
  obtain ⟨U, e, hD, hU, hXU, hDK, hb, H⟩ := exists_basedTriple S.isTwoHandle.2.1 hD h₂ h₃ hDK H
  obtain ⟨Y, hY⟩ := exists_isGeneric hD.one
  obtain ⟨Δ'⟩ := (markedMulti D Y).nonempty_multiAnalyticData
  obtain ⟨⟨o₁, ho₁⟩, o₂, ho₂⟩ := H hY Δ'
  let D₀ := surgeredDiagram hD hU hY Δ'
  let D₁ := baseDiagram hD hXU hY Δ'
  have hb (i) : e (Y.map.symm (Y.map (D.w i))) = S.result.basepoint :=
    (congrArg e (Y.map.symm_apply_apply _)).trans (hb i)
  -- generic paths and the map
  obtain ⟨J₀, hJ₀⟩ := FloerTheory.GenericPaths.nonempty_genericPaths D₀
  obtain ⟨J, hJ⟩ := FloerTheory.GenericPaths.nonempty_genericPaths D₁
  let σ := turnedTwoHandleTriple hD hU hXU hY Δ' S.isTwoHandle (carriedBook B φ hφ).outEnd_eq hDs
    hDK hJ₀.1 hJ.1
  have hd := pos_of_turnedTwoHandle σ
  have hd' := pos_of_turnedTwoHandle' σ
  let n₀ : FloerVertex (reversed S.result) .hat S.canonicalClass :=
    ⟨D₀, J₀, hb _, isAdmissibleFor_hat (isAdmissible_turned σ).1 _, hJ₀⟩
  let n : FloerVertex (reversed X) .hat s := ⟨D₁, J,
    (congrArg B.dual.toBase (hb _)).trans B.dual.toBase_basepoint,
    isAdmissibleFor_hat (isAdmissible_turned σ).2 _, hJ⟩
  obtain ⟨o₀, o, m, ho₀, ho, hm⟩ := exists_isIntegralTwoHandleMap σ
    (FloerTheory.GenericPaths.isRegular_of_mem hd hJ₀)
    (FloerTheory.GenericPaths.isRegular_of_mem hd' hJ)
  obtain ⟨c₀, hc₀⟩ := exists_isHomogeneousGenerator_vertex (hasCyclicPlusGroup hK.2.1 S hg) n₀ o₀
  obtain ⟨ι, hι⟩ := exists_hasCoefficients_inclusion (X := reversed S.result) o₀ J₀ S.canonicalClass
  exact ⟨n₀, o₀, n, o, σ, m, c₀, ι c₀, isCanonicalOrientation_of_isAbsoluteFor hd ho₁ (ho₀ _),
    isCanonicalOrientation_of_isAbsoluteFor hd' ho₂ (ho _), hc₀, ⟨ι, hι, rfl⟩, hm⟩

end RefinedNotions.OpenBookClass

end
