import Canon.Lemmas.ClassicalLanglands.ReductiveGroup.Distribution.Smooth
import Canon.Lemmas.DerivedGeometry.Covectors.Restriction
import Canon.Lemmas.SatakeTheory.HiggsCovectors.Proofs.GerbeCharts
import Canon.Lemmas.SatakeTheory.HiggsCovectors.Proofs.GerbeExtensions
import Canon.Lemmas.SatakeTheory.HiggsCovectors.Proofs.LimitCovectors
import Canon.Lemmas.SatakeTheory.HiggsCovectors.Proofs.TransitionForms

/-!
# Limits of covectors on two charts

The residue forms of the covectors of a crystal are defined over a smaller algebra if the transition
and the values of the form are.  Over a complete ring they specialise to the constants.

## Main results

* `SatakeTheory.MainEquivalence.IsTransitionForm.of_injective`
* `SatakeTheory.MainEquivalence.IsTransitionForm.exists_specialisation`
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory AlgebraicGeometry ClassicalLanglands HopfAlgebra
open LanglandsStatement DerivedGeometry DerivedGeometry.ClassicalPrestack SatakeTheory.CoarseFunctor
open ClassicalLanglands.Picard (TwoChartCover)

namespace SatakeTheory.MainEquivalence.IsTransitionForm

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [Algebra.FinitePresentation k H]
  [∀ (R : Type u) [CommRing R] [Algebra k R],
    HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {L : StackLine (bunStack X (hopfGroup k H))} {M : HoHalfTwisted L} {K : Type u} [CommRing K]
  [Algebra k K] {α : K →ₐ[k] End ((onGerbe L).obj M)} {D : TwoChartCover X.hom}
  {R R' : CommAlgCat.{u} k} {g : Points k H (overlapAlg D R)}
  {θ : tangentSpace k H (overlapAlg D R) →+ R}

/-- **Descent to a smaller algebra**: a residue form with values in the smaller algebra, at a bundle
with a transition over it. -/
theorem of_injective {φ : R ⟶ R'} (hφ : Function.Injective φ.hom)
    {θ' : tangentSpace k H (overlapAlg D R') →+ R'}
    (h : IsTransitionForm α D (pointsMap k H (overlapMap D φ).hom g) θ')
    (hθ : ∀ v, φ.hom (θ v) = θ' (tangentBaseChange (overlapMap D φ).hom v)) :
    IsTransitionForm α D g θ := by
  obtain ⟨E', s', η', ⟨y, m, ζ, hm, hη, hζ⟩, rfl⟩ := h
  obtain ⟨E, ⟨s⟩⟩ := nonempty_chartFrames D g
  obtain ⟨e, -, he⟩ := s.exists_mapOver s' φ rfl
  have := smooth_of_charZero (k := k) (H := H)
  obtain ⟨η, hext⟩ := Covector.exists_isExtension_of_injective (m := bunHom φ e) hφ η'
    fun w f δ δ' hδ => by
      obtain ⟨v, hv⟩ := s.exists_forall_toFun_eq f δ
      exact ⟨θ v, (hθ v).trans (hv s' φ e he η' δ' hδ).symm⟩
  refine ⟨E, s, η, ⟨y, bunHom φ e ≫ m, ζ, ?_, hext.comp hη, hζ⟩, ?_⟩
  · rw [Functor.map_comp]
    exact hm.comp hφ
  · exact AddMonoidHom.ext fun v => hφ ((s.form_map η s' φ e he
      (fun _ n => hext (bunHom _ n)) v).symm.trans (hθ v).symm)

/-- **Specialisation**: the residue forms over a complete ring specialise to the constants. -/
theorem exists_specialisation [IsNoetherianRing K] [ConnectedSpace (PrimeSpectrum H)]
    (hG : IsReductive k H)
    (hα : ∀ ⦃y : (squareRootGerbe L).obj⦄ (ξ : Covector y), IsCovectorOf α ξ → ξ.IsIsotropic)
    (h : IsTransitionForm α D g θ) (p : R ⟶ .of k k)
    (hp : IsAdicComplete (RingHom.ker p.hom.toRingHom) R) :
    ∃ θ₀ : tangentSpace k H (overlapAlg D (.of k k)) →+ k,
      IsTransitionForm α D (pointsMap k H (overlapMap D p).hom g) θ₀ ∧
      ∀ v, θ₀ (tangentBaseChange (overlapMap D p).hom v) = p.hom (θ v) := by
  obtain ⟨E, s, η, ⟨y, m, ζ, hm, hη, hζ⟩, rfl⟩ := h
  obtain ⟨E₀, ⟨s₀⟩⟩ := nonempty_chartFrames D (pointsMap k H (overlapMap D p).hom g)
  obtain ⟨e₀, -, he₀⟩ := s.exists_mapOver s₀ p rfl
  have : (RingHom.ker p.hom.toRingHom).IsMaximal :=
    RingHom.ker_isMaximal_of_surjective _ fun a => ⟨algebraMap k R a, p.hom.commutes a⟩
  have hR : IsLocalRing R := isLocalRing_of_isAdicComplete_maximal (RingHom.ker p.hom.toRingHom)
  have hE : IsLocalRing ((bunStack X (hopfGroup k H)).p.obj (bunPoint R E)) := hR
  obtain ⟨hy, hy', -⟩ := id hζ
  obtain ⟨e, he, μ, rfl⟩ := SquareRootPoint.exists_hom_of_isAlgClosed (w := bunPoint R E) hy hy' m
  let z : (squareRootGerbe L).obj := SquareRootPoint.ofGenerator (bunPoint (.of k k) E₀) _
    (SquareRootPoint.span_map_eq_top (bunHom p e₀) he)
  let x : (squareRootGerbe L).obj := SquareRootPoint.ofGenerator (bunPoint R E) e he
  obtain ⟨π, hπ⟩ : ∃ π : x ⟶ z, π.point = bunHom p e₀ :=
    SquareRootPoint.exists_hom_map (bunHom p e₀) he
  have hp' : (squareRootGerbe L).p.map π = p := congrArg (bunStack X (hopfGroup k H)).p.map hπ
  have hz : IsField ((squareRootGerbe L).p.obj z) := Field.toIsField k
  obtain ⟨w, hw, _, ⟨g₀⟩⟩ := hasChartAt_squareRootGerbe hG L hz
    (letI := hz.toField; IsAlgClosed.of_ringEquiv k _ (RingEquiv.refl k))
  obtain ⟨w', a, g', n, c, -, ha, hw'⟩ := exists_coordinates_near hz g₀
  have := smooth_of_smooth_map ha
  obtain ⟨ξ, ⟨-, y', m', ζ', hext', hζ'⟩, hext⟩ := exists_isExtension_of_isAdicComplete
    (hasFibreProducts_squareRootGerbe_bunStack L) hα (hw' hw) c hζ hm
    (hη.pullback (squareRootGerbeProj L) (x := x)) π Function.bijective_id (hp'.symm ▸ hp) g'
  obtain ⟨η₀, rfl⟩ := exists_pullback_eq hz ξ
  obtain ⟨ζ₀, rfl⟩ := exists_pullback_eq hζ'.1 ζ'
  have hk : IsLocalRing ((bunStack X (hopfGroup k H)).p.obj z.point) :=
    inferInstanceAs (IsLocalRing k)
  have hx : IsLocalRing ((bunStack X (hopfGroup k H)).p.obj x.point) := hR
  have h := isExtension_of_pullback (x := x) hext
  rw [hπ] at h
  refine ⟨s₀.form η₀, ⟨E₀, s₀, η₀, ⟨y', m'.point, ζ₀, ?_, isExtension_of_pullback hext', hζ'⟩, rfl⟩,
    fun v => ?_⟩
  · have : Nontrivial ((bunStack X (hopfGroup k H)).p.obj y'.point) := hζ'.1.nontrivial
    let f : k →+* (bunStack X (hopfGroup k H)).p.obj y'.point :=
      ((bunStack X (hopfGroup k H)).p.map m'.point).hom.toRingHom
    exact f.injective
  · exact s.form_map η s₀ p e₀ he₀ (fun N n => h (bunHom _ n)) v

end SatakeTheory.MainEquivalence.IsTransitionForm

end
