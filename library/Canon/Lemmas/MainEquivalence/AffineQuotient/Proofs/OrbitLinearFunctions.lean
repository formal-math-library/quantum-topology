import Canon.Lemmas.MainEquivalence.AffineQuotient.Proofs.FaithfulPullback
import Canon.Lemmas.MainEquivalence.AffineQuotient.Proofs.LinearCoordinates
import Canon.Lemmas.MainEquivalence.AffineQuotient.Proofs.LinearRepresentation
import Canon.Lemmas.MainEquivalence.Deformations.Proofs.FaithfulSheaves
import Canon.Lemmas.MainEquivalence.Deformations.Proofs.FullSheaves
import Canon.Lemmas.MainEquivalence.LinearFunctions.IndependentCoordinates
import Canon.Lemmas.MainEquivalence.LinearFunctions.Proofs.PairedFunctions
import Canon.Lemmas.MainEquivalence.LinearFunctions.Proofs.RepresentedFunctions

/-!
# Linear functions on an affine space with a dense orbit

A group acts on an affine space, such that the coordinates are a basis of a representation and the
orbit of a point is dense.  The linear functions on the quotient stack are those of the
representation.  On the orbit, the classifying stack of the stabiliser, their value is the
evaluation at the point.

## Main results

* `MainEquivalence.comp_restrictFunctions`: restriction of functions is natural.
* `MainEquivalence.IsAffineQuotient.exists_linearFunctions`
-/

universe u

open CategoryTheory Limits MonoidalCategory DerivedGeometry DerivedGeometry.Prestack FDComod
  HopfAlgebra LanglandsSpectral SatakeTheory SatakeTheory.DerivedFoundations
  SatakeTheory.MainEquivalence Functor.LaxMonoidal Functor.OplaxMonoidal
open scoped TensorProduct

noncomputable section

namespace MainEquivalence

variable {k : Type u} [Field k] [CharZero k]

/-- **Restriction of functions** is natural in the sheaf. -/
theorem comp_restrictFunctions {R' R Y T : Prestack k} {m : R' ⟶ R} {r : R ⟶ Y} {g : R' ⟶ T}
    {s : T ⟶ Y} (w : m ≫ r = g ≫ s) {M M' : sheafColours Y} (φ : M ⟶ M')
    (α : (colourPullback r).obj M' ⟶ 𝟙_ _) :
    (colourPullback g).map ((colourPullback s).map φ) ≫ restrictFunctions w α =
      restrictFunctions w ((colourPullback r).map φ ≫ α) := by
  have e : colourPullback s ⋙ colourPullback g = colourPullback r ⋙ colourPullback m :=
    (SatakeTheory.MainEquivalence.colourPullback_eq_comp w.symm).symm.trans
      (SatakeTheory.MainEquivalence.colourPullback_eq_comp rfl)
  have h := (eqToHom e).naturality φ
  rw [eqToHom_app, eqToHom_app] at h
  simp only [restrictFunctions, Functor.map_comp, Category.assoc]
  exact (reassoc_of% h) ((colourPullback m).map α ≫ η (colourPullback m))

variable {B BP Z : Prestack k} {H P : Type u} [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [CommRing P] [HopfAlgebra k P] {η₀ : classifyingPoints k H ⟶ B.obj}
  {ηP : classifyingPoints k P ⟶ BP.obj} {π : H →ₐc[k] P} {f : Z ⟶ B} {I : Type} [Fintype I]
  {c : AffineCoaction k H (MvPolynomial I k)}
  {ζ : (ClassicalPrestack.quotient (affineAction c)).animatedPoints ⟶ Z.obj}
  {v : MvPolynomial I k →ₐ[k] k} {J : FDComod.{u, u} k H} {b : Module.Basis I k J} {w : I → I → H}
  (hb : ∀ p, J.coact (b p) = ∑ q, b q ⊗ₜ w q p)
  (hc : ∀ p, c.coact (.X p) = ∑ q, antipode k (w q p) ⊗ₜ .X q)
  {ξ : (corestrict π.toCoalgHom).obj J ⟶ 𝟙_ _} (hξ : ∀ p, (Hom.toLinearMap ξ (b p) : k) = v (.X p))
  (hJ : ∀ ξ' : (corestrict π.toCoalgHom).obj J ⟶ 𝟙_ _,
    ∃ s : J ⟶ J, (corestrict π.toCoalgHom).map s ≫ ξ = ξ')
  (hv : Function.Injective (orbitMap c v))
  (hπ : (π : H →ₐ[k] P).comp (orbitMap c v) = (Algebra.ofId k P).comp v)

include hb hc hξ hJ hv hπ

attribute [local instance] additiveColours additive_colourPullback in
/-- **Linear functions** on an affine space, with their values on a dense orbit. -/
theorem IsAffineQuotient.exists_linearFunctions [IsAlgClosed k] [ConnectedSpace (PrimeSpectrum H)]
    [Algebra.FiniteType k P] (hH : HopfAlgebra.IsReductive k H) (hη : IsClassifyingStack k H η₀)
    (h : IsAffineQuotient η₀ c ζ f) {G : _} (hG : IsRealisation η₀ G) {G' : _}
    (hG' : IsRealisation ηP G') {d : BP ⟶ B}
    (e : hG.sheaves ⋙ colourPullback d ≅ corestrict π.toCoalgHom ⋙ hG'.sheaves) {g : BP ⟶ Z}
    (hgf : g ≫ f = d) (hg : ∀ {V : FDComod.{u, u} k H} {E : sheafColours B},
      IsRepresentationClass η₀ (degreeZero V) (toSkeleton E) →
        ∀ κ κ' : 𝟙_ _ ⟶ (colourPullback f).obj E,
          (colourPullback g).map κ = (colourPullback g).map κ' → κ = κ') :
    let p := pointSlice.toBase B (η₀.left.app _ (trivialTorsor k H))
    let q := strictPullback.fst p f h.leftFibrations_points
    ∃ (α : (colourPullback f).obj (hG.sheaves.obj J) ⟶ 𝟙_ _)
      (a : I → (𝟙_ _ ⟶ (colourPullback p).obj (hG.sheaves.obj J))),
      eqToHom (colourPullback_obj_of_comp hgf _) ≫ (colourPullback g).map α ≫ η (colourPullback g) =
          e.hom.app J ≫ hG'.sheaves.map ξ ≫ η hG'.sheaves ∧
        Nonempty (IsColimit (Cofan.mk _ a)) ∧ HasCoordinates (colourPullback q) fun j =>
          ε (colourPullback q) ≫ (colourPullback q).map (a j) ≫
            restrictFunctions (strictPullback.condition p f h.leftFibrations_points).symm α := by
  intro p q
  obtain ⟨w, hw, hw'⟩ := exists_hom_functionComodule_of_injective_orbitMap hb hc hξ hJ hv hπ
  obtain ⟨α₀, a₀, ⟨ha₀⟩, hα₀⟩ := h.exists_coordinates_of_factors hη (e := b) hw hw'
    (hG.isRepresentationClass_sheaves J)
  have := hG'.full_sheaves
  -- the value of `α₀` comes from a covector
  obtain ⟨ξ', hξ'⟩ := hG'.sheaves.map_surjective (e.inv.app J ≫
    eqToHom (colourPullback_obj_of_comp hgf _) ≫ (colourPullback g).map α₀ ≫
      η (colourPullback g) ≫ ε hG'.sheaves)
  obtain ⟨s, hs⟩ := hJ ξ'
  have hα₀' {K : FDComod.{u, u} k H} (φ : K ⟶ J) : eqToHom (colourPullback_obj_of_comp hgf _) ≫
      (colourPullback g).map ((colourPullback f).map (hG.sheaves.map φ) ≫ α₀) ≫
        η (colourPullback g) = e.hom.app K ≫
          hG'.sheaves.map ((corestrict π.toCoalgHom).map φ ≫ ξ') ≫ η hG'.sheaves := by
    have h₁ := (eqToHom (SatakeTheory.MainEquivalence.colourPullback_eq_comp hgf)).naturality
      (hG.sheaves.map φ)
    have h₂ := e.hom.naturality φ
    rw [eqToHom_app, eqToHom_app] at h₁
    simp only [Functor.comp_map] at h₁ h₂
    simp only [Functor.map_comp, Category.assoc, hξ', ← reassoc_of% h₁, ← reassoc_of% h₂]
    simp
  have : IsIso s := by
    have := hG.additive_sheaves
    have := hG'.additive_sheaves
    have := hG.faithful_sheaves
    have := faithful_colourPullback_trivialTorsor hH hη
    have : Mono s := by
      refine Preadditive.mono_of_cancel_zero _ fun {K} i hi => ?_
      have h₁ : (colourPullback f).map (hG.sheaves.map i) ≫ α₀ = 0 := by
        refine injective_map_linearFunctions hη hg (hG.isRepresentationClass_sheaves K) ?_
        refine (cancel_epi (eqToHom (colourPullback_obj_of_comp hgf _))).1
          ((cancel_mono (η (colourPullback g))).1 ?_)
        rw [Category.assoc, Category.assoc, hα₀', ← hs, ← Functor.map_comp_assoc, hi,
          show (corestrict π.toCoalgHom).map (0 : K ⟶ J) = 0 from rfl]
        simp
      have h₂ : (colourPullback p).map (hG.sheaves.map i) = 0 := by
        refine hα₀.injective_comp ⟨ha₀⟩ _ ?_
        have h₂ := comp_restrictFunctions
          (strictPullback.condition p f h.leftFibrations_points).symm (hG.sheaves.map i) α₀
        dsimp only
        rw [Functor.map_zero, zero_comp]
        refine h₂.trans ?_
        rw [h₁]
        simp [restrictFunctions]
      exact hG.sheaves.map_injective ((colourPullback p).map_injective (by simpa using h₂))
    exact isIso_of_mono_end s
  refine ⟨(colourPullback f).map (hG.sheaves.map (inv s)) ≫ α₀,
    fun j => a₀ j ≫ (colourPullback p).map (hG.sheaves.map s), ?_, ?_, ?_⟩
  · rw [hα₀', ← hs, ← Functor.map_comp_assoc, IsIso.inv_hom_id]
    simp
  · exact ⟨ha₀.ofIsoColimit (Cofan.ext ((hG.sheaves ⋙ colourPullback p).mapIso (asIso s))
      fun j => rfl)⟩
  · refine cast (congrArg (HasCoordinates _) (funext fun j => ?_)) hα₀
    refine Eq.symm ((matrixFunction_comp (strictPullback.condition p f h.leftFibrations_points)
      (a₀ j ≫ (colourPullback p).map (hG.sheaves.map s)) (hG.sheaves.map (inv s)) α₀).trans
        (congrArg (matrixFunction (strictPullback.condition p f h.leftFibrations_points) · α₀) ?_))
    simp

end MainEquivalence

end
