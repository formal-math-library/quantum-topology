import Canon.Lemmas.ComplementaryLemmas.PointValues.Coverings
import Canon.Lemmas.MainEquivalence.Covectors.Proofs.ModifyingLoops
import Canon.Lemmas.MainEquivalence.Higgs.DiscFrames
import Canon.Lemmas.MainEquivalence.Nilpotency.BoundedLoops
import Canon.Lemmas.MainEquivalence.Nilpotency.Modification

/-!
# Nilpotent covectors of half-twisted crystals

A covector of a crystal that is not nilpotent at a point singles out a modification `t ^ l` of a
bundle with a covector, along which the covector has a value on the motion of the point.  So the
covectors are nilpotent if these values are zero.

## Main results

* `SatakeTheory.MainEquivalence.isNilpotentCoadjoint_of_velocity`: algebraically closed fields.
* `SatakeTheory.MainEquivalence.isNilpotentAt_of_velocity`: all fields.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry DerivedGeometry LanglandsStatement ClassicalLanglands
  MonoidalCategory CartesianMonoidalCategory HopfAlgebra LaurentSeries Opposite
open ComplementaryLemmas (exists_coadjointValue_eq_loopForm isNilpotentAt_of_faithfullyFlat)
open DerivedGeometry.ClassicalPrestack (Covector isIso_of_isIso_map)
open scoped LaurentSeries TensorProduct

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
  [∀ (R : Type u) [CommRing R] [Algebra k R],
    HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {H : Type u} [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  [ConnectedSpace (PrimeSpectrum H)] {Λ : Type u} [AddCommGroup Λ] [Module.Finite ℤ Λ]
  {L : StackLine (bunStack X (hopfGroup k H))}
  (hG : HopfAlgebra.IsReductive k H) {ι : Type u} [Finite ι] {D : CellDatum k H ι Λ (Λ →+ ℤ)}
  [D.P.IsReduced] {b : D.P.Base} (hD : Function.Surjective D.torus)
  {N : StableHomotopy (isStableCategory_halfTwisted L)} {A : Type u} [CommRing A] [Algebra k A]
  {α : A →ₐ[k] End ((ofHalfTwisted L).obj N)}
  {x : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X} {t : X.left.presheaf.stalk (ratPointImage x)}
  {ht : IsUniformizerAt x t}
  (hvel : ∀ {K : Type u} [Field K] [IsAlgClosed K] [Algebra k K] {χ : A →ₐ[k] K}
    {T : SchemeTorsor (hopfGroup k H) (X ⊗ (algSpec (.of k)).obj (op (.of k K)))}
    (r : DiscFrame ht ⟨.of k K, T⟩)
    {ξ : Covector (X := bunStack X (hopfGroup k H)) (⟨.of k K, T⟩ : BunPoint X (hopfGroup k H))}
    {l : Λ →+ ℤ}, b.IsDominantCoweight l → D.power l ∈ modifyingLoopsFor α χ r ξ →
    (∀ g ∈ modifyingLoopsFor α χ r ξ, g ∈ D.boundedLoops b l →
      loopForm r ξ (velocity (derivationT k K) g) =
        loopForm r ξ (velocity (derivationT k K) (D.power l)) →
          (D.power l)⁻¹ * g ∈ (ArcGroup.toLoopGroup k H K).range) →
    loopForm r ξ (velocity (derivationT k K) (D.power l)) = 0)

include hG hD hvel

/-- **Covectors over algebraically closed fields** are nilpotent if their values along modifications
that they single out are zero. -/
theorem isNilpotentCoadjoint_of_velocity {K : Type u} [Field K] [IsAlgClosed K] [Algebra k K]
    {χ : A →ₐ[k] K} {T : SchemeTorsor (hopfGroup k H) (X ⊗ (algSpec (.of k)).obj (op (.of k K)))}
    {ξ : Covector (X := bunStack X (hopfGroup k H)) (⟨.of k K, T⟩ : BunPoint X (hopfGroup k H))}
    (hξ : IsCovectorFor (x := (⟨.of k K, T⟩ : BunPoint X (hopfGroup k H))) α χ ξ)
    (r : DiscFrame ht ⟨.of k K, T⟩) {s : K ⊗[k] Module.Dual k (PointDerivation k H)}
    (hs : ∀ v : PointDerivation k H, coadjointValue s v =
      loopForm r ξ (pole (tangentBaseChange (Algebra.ofId k K) (toTangent v)))) :
    IsNilpotentCoadjoint s := by
  by_contra hnil
  obtain ⟨c, l, hl, h1, h2, h3⟩ := exists_modification D b hG hD (θ := loopForm r ξ)
    ((Glueing.ofFrame (C := pointCover ht) (⟨.of k K, T⟩ : BunPoint X (hopfGroup k H)) r.hom
      r.hom_proj).loopForm_smul ξ)
    ((Glueing.ofFrame (C := pointCover ht) (⟨.of k K, T⟩ : BunPoint X (hopfGroup k H)) r.hom
      r.hom_proj).loopForm_integral ξ) hs hnil
  obtain ⟨e, he⟩ : ∃ e, e = ArcGroup.toLoopGroup k H K c * (D.power l)⁻¹ := ⟨_, rfl⟩
  have he' : e * D.power l ∈ (ArcGroup.toLoopGroup k H K).range := ⟨c, by
    rw [he, inv_mul_cancel_right]⟩
  simp only [← he] at h1 h2 h3
  have : Algebra.Smooth k H := hG.1
  obtain ⟨F₁⟩ := Glueing.nonempty (r.offPoint.move (loopSection k H (.of k K) e))
  obtain ⟨ξ₁, hξ₁⟩ := exists_isMoved r ξ e F₁ h1
  refine h2 ((hξ₁ _).symm.trans (hvel (χ := χ) (T := F₁.torsor) (discFrame F₁) hl ?_ ?_))
  · obtain ⟨F₂⟩ := Glueing.nonempty ((discFrame F₁).offPoint.move
      (loopSection k H (.of k K) (D.power l)))
    obtain ⟨ξ₂, u, h₂, hu, hu'⟩ := hξ₁.exists_isMoved_of_mul_mem hG he' F₂
    have : IsIso ((bunStack X (hopfGroup k H)).p.map u) := by
      show IsIso u.map
      rw [hu]
      infer_instance
    have := isIso_of_isIso_map (X := bunStack X (hopfGroup k H)) u
    have e' : ((bunStack X (hopfGroup k H)).p.map u).hom.comp χ = χ :=
      AlgHom.ext fun a => congrArg (fun f => f.hom (χ a)) hu
    exact ⟨F₂, ξ₂, h₂, e' ▸ hξ.of_isIso hu'⟩
  · rintro g ⟨F₂, ξ₂, h₂, -⟩ ⟨m, h, h', hm, hml, rfl⟩ hg
    refine h3 m h h' hm hml (fun v => ?_) ((hξ₁ _).symm.trans (hg.trans (hξ₁ _)))
    rw [tangentAdjoint_mul_apply]
    exact (hξ₁ _).symm.trans (h₂.loopForm_eq_zero v)

/-- **Covectors are nilpotent** if their values along modifications that they single out are
zero. -/
theorem isNilpotentAt_of_velocity [IsNoetherianRing A] {E : BunPoint X (hopfGroup k H)}
    (hE : IsField E.algebra) {ξ : Covector (X := bunStack X (hopfGroup k H)) E}
    (hξ : IsCovectorOf α ξ) : IsNilpotentAt ht ξ := by
  obtain ⟨K, _, _, _, f, χ, hf⟩ := hξ.exists_isCovectorFor hG
  have : Algebra.Smooth k H := hG.1
  obtain ⟨μ, hμ⟩ := hG.exists_isNormalizedIntegral
  let u : E ⟶ ⟨.of k K, E.torsor.pullback (X ◁ (algSpec (.of k)).map (CommAlgCat.ofHom f).op)⟩ :=
    { map := CommAlgCat.ofHom f, torsor := .ofPullback _ _ }
  have hu : f.toRingHom.FaithfullyFlat := by
    let := hE.toField
    let := f.toRingHom.toAlgebra
    exact inferInstanceAs (Module.FaithfullyFlat E.algebra K)
  obtain ⟨ξ₁, h₁, h₂⟩ := hf u rfl
  obtain ⟨r⟩ := nonempty_discFrame_field ht
    (E.torsor.pullback (X ◁ (algSpec (.of k)).map (CommAlgCat.ofHom f).op))
  obtain ⟨s, hs⟩ := exists_coadjointValue_eq_loopForm r ξ₁
  exact isNilpotentAt_of_faithfullyFlat hμ (u := u) hu h₁ hs
    (isNilpotentCoadjoint_of_velocity hG hD hvel h₂ r hs)

end SatakeTheory.MainEquivalence

end
