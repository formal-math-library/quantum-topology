import Canon.Lemmas.FurtherTheory.FusionTwo.MonoidalEquivalenceTrans
import Canon.Lemmas.HigherFusion.FusionTwo.MonoidalEquivalenceRefl
import Canon.Lemmas.HigherFusion.FusionTwo.MonoidalEquivalenceSymm
import Canon.Lemmas.FurtherProofs.EmergentFermions.Dense.DatumHomomorphism
import Canon.Lemmas.FurtherProofs.EmergentFermions.Matching.ComparisonClass
import Canon.Lemmas.FurtherProofs.EmergentFermions.Matching.FusionTwoCategories
import Canon.Lemmas.FurtherProofs.EmergentFermions.Matching.PullbackDatum
import Canon.Lemmas.FurtherProofs.EmergentFermions.Model.IsingMonodromy
import Canon.Lemmas.FurtherProofs.EmergentFermions.PointParticles.PresentedFermion
import Canon.Lemmas.FurtherProofs.EmergentFermions.PointParticles.Presentation
import Canon.Lemmas.FurtherProofs.EmergentFermions.Recognition.Point
import Canon.Lemmas.FurtherProofs.EmergentFermions.Recognition.Presentation
import Canon.Lemmas.FurtherProofs.EmergentFermions.Uniqueness.Data
import Canon.FurtherNotions.FermionicBoundary

/-!
# Supercohomology classifies fermionic strongly fusion 2-categories

The maps of superspaces from the classifying spaces of finite supergroups `(G, ε)` with `ε ≠ 1` to
`Σ⁴SH` are, up to homotopy and isomorphisms of supergroups, the fermionic strongly fusion
2-categories. The source deduces this from its definition of `Σ⁴SH` as the component of super vector
spaces in the Witt space over them; here it is proved for the explicit cocycles.

## Main definitions

* `StatementNotions.ClassifiesFermionicFusion X`: the maps to the superspace `X` are these
  2-categories.

## Main results

* `StatementNotions.classifiesFermionicFusion`: the superspace `Σ⁴SH` classifies them.
* `StatementNotions.exists_fermionicFusionTwoCategory_of_class`: the same for the groups `SH⁴`.
* `StatementNotions.nonempty_supercohomologyFour_equiv`: the bijection.
-/

open CategoryTheory Bicategory MonoidalCategory Opposite HigherFusion FurtherNotions
open FurtherProofs.EmergentFermions

namespace StatementNotions

/-- A superspace `X` **classifies fermionic strongly fusion 2-categories** if every map to it from
the classifying space of a finite supergroup `(G, ε)` with `ε ≠ 1` has such a 2-category, so that
* all of them arise, up to monoidal equivalence;
* two maps have equivalent 2-categories exactly when an isomorphism of the supergroups carries one
  map to the other, up to homotopy;
* a homomorphism of supergroups gives a functor from the 2-category of the restricted map;
* the point particles of the Drinfeld centre are the representations of `(G, ε)`. -/
def ClassifiesFermionicFusion (X : Superspace.{0}) [SSet.KanComplex X.X] : Prop :=
  ∃ Φ : (S : FiniteSupergroup.{0}) → S.IsFermionic →
      SSet.π₀ (Superspace.mapSpace (classifyingSuperspace S) X) → FermionicFusionTwoCategory,
    (∀ C : FermionicFusionTwoCategory, ∃ S hS f,
      AreMonoidallyEquivalent ℂ C.monoidal (Φ S hS f).monoidal) ∧
    (∀ S hS f T hT g, AreMonoidallyEquivalent ℂ (Φ S hS f).monoidal (Φ T hT g).monoidal ↔
      ∃ e : FiniteSupergroup.Iso S T,
        SSet.mapπ₀ (Superspace.mapSpacePre (classifyingMap e.toHom) X) g = f) ∧
    (∀ S hS T hT (p : FiniteSupergroup.Hom S T) g, ∃ L : MonoidalHomomorphism
      (Φ S hS (SSet.mapπ₀ (Superspace.mapSpacePre (classifyingMap p) X) g)).monoidal
      (Φ T hT g).monoidal, L.toPseudofunctor.IsLinear ℂ) ∧
    ∀ S hS f (A : TopologicalOrder), IsLinearDrinfeldCentre A.braiding ℂ (Φ S hS f).monoidal →
      HasPointParticles ℂ A.monoidal S

/-- **The superspace `Σ⁴SH` classifies fermionic strongly fusion 2-categories.** -/
theorem classifiesFermionicFusion : ClassifiesFermionicFusion supercohomologySpace := by
  obtain ⟨M, _, _, _, _, _, F, ⟨P⟩, _, σ, hσ', hσ, -, hall⟩ := exists_lineCrossing_monodromy
  have : MonoidalPreadditive M := TensorCat.IsMultitensor.monoidalPreadditiveB (k := ℂ)
  have : MonoidalLinear ℂ M := TensorCat.IsMultitensor.monoidalLinear (k := ℂ)
  have hF : F.IsIsing := ⟨σ, hσ', hσ, hall⟩
  have h (S : FiniteSupergroup.{0}) (hS : S.IsFermionic)
      (f : SSet.π₀ (Superspace.mapSpace (classifyingSuperspace S) supercohomologySpace)) :
      ∃ (C : FermionicFusionTwoCategory) (γ : _) (x : GroupCocycle S γ) (d : FermionDatum),
        x.cls = f ∧ Matches x.val d.cochain d.scalar ∧ Nonempty (d.Presentation P C.monoidal) := by
    obtain ⟨γ, ⟨x₀⟩⟩ := nonempty_groupCocycle hS
    obtain ⟨x, rfl⟩ := x₀.exists_cls_eq hS f
    obtain ⟨d, hd⟩ := x.isInvariant.exists_matches hS
    obtain ⟨D, _, _, _, MD, hD, ⟨p⟩⟩ := exists_fusionTwoCategory P d hF
    exact ⟨⟨D, MD, hD, p.hasPointParticles hF hD⟩, γ, x, d, rfl, hd, ⟨p⟩⟩
  choose Φ γ x d hx hd hΦ using h
  -- the 2-category of a map that is restricted along a homomorphism of supergroups
  have hΦ' {S T : FiniteSupergroup.{0}} (hS : S.IsFermionic) (hT : T.IsFermionic)
      (p : FiniteSupergroup.Hom S T) (g) {d₁ : FermionDatum}
      (h₁ : Matches (Supersimplex.pullback p.1 (x T hT g).val) d₁.cochain d₁.scalar) :
      Nonempty (d₁.Presentation P (Φ S hS (SSet.mapπ₀ (Superspace.mapSpacePre (classifyingMap p)
        supercohomologySpace) g)).monoidal) := by
    obtain ⟨y, hy, hy'⟩ := exists_cls_comap p (x T hT g)
    exact (nonempty_presentation_iff_of_cls_eq hF (Φ S hS _).isFusionTwoCategory hS
      ((hx S hS _).trans ((congrArg _ (hx T hT g).symm).trans hy'.symm)) (hd S hS _)
      (hy ▸ h₁)).1 (hΦ S hS _)
  refine ⟨Φ, fun C => ?_, fun S hS f T hT g => ⟨fun h => ?_, ?_⟩, fun S hS T hT p g => ?_,
    fun S hS f A hA => ?_⟩
  · have hC := C.isFusionTwoCategory
    obtain ⟨θ, hθ, hs⟩ := exists_isFermion_of_hasPointParticles C.hasPointParticles
      (show (-1 : ℤˣ) ≠ 1 by decide) (by simp)
    obtain ⟨d₀, hp⟩ := exists_presentation P hF hC hθ hs
    obtain ⟨S, hS, γ', y, d', hy, h⟩ := d₀.exists_groupCocycle
    obtain ⟨p⟩ := (nonempty_presentation_iff_of_cls_eq hF hC hS (hx S hS y.cls) (hd S hS _) hy).2
      ((nonempty_presentation_iff_of_eqvGen hF hC
        (Relation.EqvGen.reflTransGen_le_eqvGen _ _ _ h)).1 hp)
    obtain ⟨q⟩ := hΦ S hS y.cls
    exact ⟨S, hS, y.cls,
      areMonoidallyEquivalent_of_presentation hC (Φ S hS y.cls).isFusionTwoCategory p q⟩
  · obtain ⟨p⟩ := hΦ S hS f
    obtain ⟨q⟩ := hΦ T hT g
    obtain ⟨p'⟩ := p.nonempty_of_areMonoidallyEquivalent h
    obtain ⟨E, -⟩ := FermionDatum.exists_comparison_areTensorEquivalent hF
      (Φ T hT g).isFusionTwoCategory p' q
    obtain ⟨e, he⟩ := E.exists_iso (hd S hS f) (hd T hT g)
    exact ⟨e, (congrArg _ (hx T hT g).symm).trans (he.trans (hx S hS f))⟩
  · rintro ⟨e, rfl⟩
    obtain ⟨p⟩ := hΦ' hS hT e.toHom g ((hd T hT g).pullback e)
    obtain ⟨q⟩ := hΦ T hT g
    exact areMonoidallyEquivalent_of_presentation (Φ S hS _).isFusionTwoCategory
      (Φ T hT g).isFusionTwoCategory p q
  · obtain ⟨d₁, ⟨E⟩, h₁⟩ := (hd T hT g).exists_hom (x T hT g).isInvariant p
    obtain ⟨q⟩ := hΦ' hS hT p g h₁
    obtain ⟨q'⟩ := hΦ T hT g
    exact E.exists_homomorphism (Φ S hS _).isFusionTwoCategory (Φ T hT g).isFusionTwoCategory q q'
  · obtain ⟨p⟩ := hΦ S hS f
    exact hasPointParticles_of_presentation hF (x S hS f) (hd S hS f) (Φ S hS f).isFusionTwoCategory
      p A hA

/-- **Supercohomology classifies fermionic strongly fusion 2-categories**: up to monoidal
equivalence they are pairs of a finite supergroup `(G, ε)` with `ε ≠ 1` and a class in `SH⁴(G, ε)`,
up to isomorphisms of supergroups. -/
theorem exists_fermionicFusionTwoCategory_of_class :
    ∃ Φ : (S : FiniteSupergroup.{0}) → S.IsFermionic →
        supercohomologyFour.obj (op (classifyingSuperspace S)) → FermionicFusionTwoCategory,
      (∀ C : FermionicFusionTwoCategory, ∃ S hS ω,
        AreMonoidallyEquivalent ℂ C.monoidal (Φ S hS ω).monoidal) ∧
      ∀ S hS ω T hT ω', AreMonoidallyEquivalent ℂ (Φ S hS ω).monoidal (Φ T hT ω').monoidal ↔
        ∃ e : FiniteSupergroup.Iso S T,
          (supercohomologyFour.map (classifyingMap e.toHom).op).hom ω' = ω :=
  let ⟨Φ, h, h', _⟩ := classifiesFermionicFusion
  ⟨Φ, h, h'⟩

/-- **The bijection between supercohomology classes and fermionic strongly fusion 2-categories.**
The classes in `SH⁴(G, ε)`, for all finite supergroups `(G, ε)` with `ε ≠ 1` and up to isomorphisms
of supergroups, are the fermionic strongly fusion 2-categories up to monoidal equivalence. -/
theorem nonempty_supercohomologyFour_equiv :
    Nonempty (Quot (fun a b : Σ S : {S : FiniteSupergroup.{0} // S.IsFermionic},
        supercohomologyFour.obj (op (classifyingSuperspace S.1)) =>
          ∃ e : FiniteSupergroup.Iso a.1.1 b.1.1,
            (supercohomologyFour.map (classifyingMap e.toHom).op).hom b.2 = a.2) ≃
      Quot fun C D : FermionicFusionTwoCategory =>
        AreMonoidallyEquivalent ℂ C.monoidal D.monoidal) := by
  obtain ⟨Φ, h, h'⟩ := exists_fermionicFusionTwoCategory_of_class
  let R (C D : FermionicFusionTwoCategory) := AreMonoidallyEquivalent ℂ C.monoidal D.monoidal
  have hR {C D} (h : Relation.EqvGen R C D) : R C D := by
    induction h with
    | rel _ _ h => exact h
    | refl C => exact areMonoidallyEquivalent_refl ℂ C.monoidal
    | symm _ D _ ih =>
      have := D.isFusionTwoCategory.isLinear.toLocallyLinear
      exact areMonoidallyEquivalent_symm ℂ ih
    | trans _ _ _ _ _ ih ih' => exact FurtherTheory.areMonoidallyEquivalent_trans ih ih'
  refine ⟨.ofBijective (Quot.map (fun a => Φ a.1.1 a.1.2 a.2) fun a b => (h' ..).2) ⟨?_, ?_⟩⟩
  · rintro ⟨a⟩ ⟨b⟩ hab
    exact Quot.sound ((h' ..).1 (hR (Quot.eqvGen_exact hab)))
  · rintro ⟨C⟩
    obtain ⟨S, hS, ω, hC⟩ := h C
    exact ⟨Quot.mk _ ⟨⟨S, hS⟩, ω⟩, (Quot.sound hC).symm⟩

end StatementNotions
