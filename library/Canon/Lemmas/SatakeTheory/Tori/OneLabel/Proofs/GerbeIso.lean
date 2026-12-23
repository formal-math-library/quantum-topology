import Canon.Lemmas.SatakeTheory.Tori.OneLabel.Proofs.GerbeSection
import Canon.Lemmas.SatakeTheory.Tori.OneLabel.Proofs.ReachedVanishing

/-!
# Universal arrows on a gerbe that are isomorphisms at a point

Let `W'` have the D-modules of a gerbe of square roots over `W`, and let `T` be a morphism out of
`W`.  An arrow universal to pullback from the target along `W' ⟶ W`, out of a D-module fixed by the
sign of the gerbe, is an isomorphism at a point whose image has clopen lifts, if the D-module
vanishes where the identifications of that image do not lift.

## Main results

* `SatakeTheory.Tori.isIso_map_of_gerbe`
-/

universe u

open CategoryTheory Simplicial Opposite Limits SSet InfinityCat DerivedGeometry LanglandsSpectral
open DerivedGeometry.ClassicalPrestack LanglandsStatement SatakeTheory.OneLabel
open DerivedGeometry.Prestack (sheafPullback sheafPullback_comp qcohHo)

noncomputable section

namespace SatakeTheory.Tori

variable {k : Type u} [Field k] [CharZero k] {W' W V : ClassicalPrestack k}
variable {L : StackLine W} {Ψ : W'.toBasedCategory ⥤ᵇ (squareRootGerbe L).toBasedCategory}
  (hΨ : IsEquivalence (dmodPullback Ψ))
  (hW : ∀ x : W.obj, IsReduced (W.p.obj x) → ∃ w : W.obj, Nonempty (w ⟶ x) ∧
    Algebra.FiniteType k (W.p.obj w) ∧ IsReduced (W.p.obj w))
  [Quasicategory (Prestack.QCoh W'.deRham : SSet.{u + 1})]
  {z : W'.baseCenter} (hz : ∀ P, Ψ.map (z.1.app P) = (gerbeCentre L).1.app (Ψ.obj P))
  {Φ : W'.toBasedCategory ⥤ᵇ W.toBasedCategory}
  (hΦ : deRhamMap Ψ ≫ deRhamMap (squareRootGerbeProj L) = deRhamMap Φ)
  {T : W.toBasedCategory ⥤ᵇ V.toBasedCategory}
  (hT : Prestack.IsUniversallyLeftAdjointable (deRhamMap T)) {π : W'.deRham ⟶ V.deRham}
  (hπ : π = deRhamMap Φ ≫ deRhamMap T)
  {M : qcohHo.obj (op (deRham W'))} (hM : (W'.hoCentre z).app M = 𝟙 M)
  {N : qcohHo.obj (op (deRham V))} {η : M ⟶ (sheafPullback π).obj N}
  (hη : (sheafPullback π).IsUniversalArrowTo η)
  {a : W'.obj} (hc : HasClopenLifts T (Φ.obj a))
  (hf : ∀ b, IsReduced (W.p.obj b) → Nontrivial (W.p.obj b) →
    Function.Injective (T.map : (Φ.obj a ⟶ b) → _))
  (hr : HoldsSmoothLocally (reached Φ))
  (hoff : ∀ {Z : ClassicalPrestack k} (G : Z.toBasedCategory ⥤ᵇ W'.toBasedCategory),
    (∀ z, ∃ m : T.obj (Φ.obj a) ⟶ T.obj (Φ.obj (G.obj z)),
      offSection T (Φ.obj a) ⟨Φ.obj (G.obj z), m⟩) → IsZero ((sheafPullback (deRhamMap G)).obj M))

include hΨ hW hz hΦ hT hπ hM hη hc hf hr hoff in
/-- **A universal arrow on a gerbe at a point with clopen lifts is an isomorphism** when its source
vanishes off the section. -/
theorem isIso_map_of_gerbe :
    IsIso ((sheafPullback (deRhamMap (elementsProj W' (coyoneda.obj (op a))))).map η) := by
  have : (sheafPullback (deRhamMap Ψ)).IsEquivalence := isEquivalence_hoFunctor_map hΨ
  obtain ⟨M₀, j, η₀, hη₀, rfl⟩ := LanglandsTheory.exists_descended_of_gerbeEquivalence Ψ hW z hz hΦ hπ
    hM hη
  let p := elementsProj W (T.toFunctor ⋙ coyoneda.obj (op (T.obj (Φ.obj a))))
  let q := (sectionPieceMap T (Φ.obj a) false).comp p
  have h₁ : IsZero ((sheafPullback (deRhamMap q)).obj M₀) := by
    refine isZero_obj_sheafPullback_of_reached hr q
      ((hoff (fiberProductFst Φ q) fun x => ?_).of_iso
        ((sheafPullback (deRhamMap (fiberProductFst Φ q))).mapIso j.symm))
    let y : (restrictPoints _ (offSection T (Φ.obj a)) offSection_of_hom).obj := x.snd
    let i : Φ.obj x.fst ≅ y.obj.1 := x.iso
    exact ⟨y.obj.2 ≫ T.map i.inv, offSection_of_hom (a := y.obj)
      (CategoryOfElements.homMk _ _ i.inv rfl) y.property⟩
  have h₀ : IsZero ((sheafPullback (deRhamMap (sectionPieceMap T (Φ.obj a) false))).obj
      ((sheafPullback (deRhamMap p)).obj M₀)) := by
    exact h₁.of_iso ((eqToIso (sheafPullback_deRhamMap_comp _ p)).symm.app M₀)
  have := isIso_map_of_hasClopenLifts hT hη₀ hc hf h₀
  have : IsIso ((sheafPullback (deRhamMap Φ) ⋙
      sheafPullback (deRhamMap (elementsProj W' (coyoneda.obj (op a))))).map η₀) := by
    rw [sheafPullback_elementsProj_comp]
    exact inferInstanceAs (IsIso ((sheafPullback (deRhamMap (elementsImage Φ a))).map
      ((sheafPullback (deRhamMap (elementsProj W (coyoneda.obj (op (Φ.obj a)))))).map η₀)))
  have : IsIso ((sheafPullback (deRhamMap (elementsProj W' (coyoneda.obj (op a))))).map
      ((sheafPullback (deRhamMap Φ)).map η₀)) := this
  rw [Functor.map_comp, Functor.map_comp]
  infer_instance

end SatakeTheory.Tori

end
