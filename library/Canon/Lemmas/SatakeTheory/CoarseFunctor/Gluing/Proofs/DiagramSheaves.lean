import Canon.Bridge.Proofs.DerivedGeometry.IndProper.QCohExact
import Canon.DerivedGeometry.PointsFamily
import Canon.Lemmas.DerivedGeometry.IndProper.AdjointableCalculus
import Canon.Lemmas.DerivedGeometry.SmoothCrystals.Points.ReductionPoints
import Canon.Lemmas.LanglandsSpectral.CF.SectionsPullback
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Gluing.Proofs.RestrictedSections
import Canon.Lemmas.SatakeTheory.Tori.Characters.SheafMaps

/-!
# Sheaves with isomorphic pullbacks along a diagram of prestacks

Let a prestack `S` be the colimit of a diagram of prestacks, in the sense that coCartesian sections
over its dg points descend to the diagram.  Two quasi-coherent sheaves on `S` are isomorphic as soon
as their pullbacks along the diagram are, compatibly, and these pullbacks have no maps into negative
shifts.  The isomorphisms are compatible if they are determined by their values at one point.

## Main results

* `SatakeTheory.CoarseFunctor.nonempty_iso_of_pullbacks`
* `SatakeTheory.CoarseFunctor.nonempty_iso_of_liftsUniquely`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite InfinityCat
  DerivedGeometry
open DerivedGeometry.Prestack (qcohHo sheafPullback isStableCategory_qcoh)
open InfinityCat.MarkedPair (sectionsOver restriction familyOver Descends)
open InfinityCat.replacement

noncomputable section

namespace SatakeTheory.CoarseFunctor

section Sheaves

variable {k : Type u} [CommRing k] [Algebra ℚ k]

/-- Sheaves are the coCartesian sections over the points of a prestack. -/
theorem exists_isIso_sheafSections (S : Prestack k)
    {v : (Prestack.dgPoints S : SSet.{u + 1}) ⟶ DGAlgebra k ⊗ NFin.{u + 1}}
    (hv : v = lift (Prestack.dgPoints.algebra S) (SSet.const (NFin.pt 1))) :
    ∃ c : (Prestack.QCoh S : SSet.{u + 1}) ⟶ sectionsOver (moduleFamilyProj k) v, IsIso c ∧
      (Prestack.dgPoints S : SSet.{u + 1}) ◁ c ≫ familyOver _ v =
        sectionsEvaluation (moduleFamilyProj k) (Prestack.dgPoints.algebra S) := by
  subst hv
  have hb : MarkedPair.baseAt (Prestack.dgPoints.algebra S ▷ NFin.{u + 1}) (NFin.pt 1) =
      lift (Prestack.dgPoints.algebra S) (SSet.const (NFin.pt.{u + 1} 1)) :=
    (lift_whiskerRight _ _ _).trans (by rw [Category.id_comp])
  obtain ⟨c, hc⟩ := MarkedPair.exists_restrict (q := moduleFamilyProj k)
    (g' := fst _ Δ[0] ≫ lift (Prestack.dgPoints.algebra S) (SSet.const (NFin.pt.{u + 1} 1)))
    (t' := stdSimplex.obj₀Equiv.symm 0)
    (g := Prestack.dgPoints.algebra S ▷ NFin.{u + 1}) (t := NFin.pt 1) (𝟙 _)
    (by rw [Category.id_comp, hb, MarkedPair.baseAt_fst])
  exact ⟨c, MarkedPair.isIso_of_restrict_id (by rw [hb, MarkedPair.baseAt_fst]) hc,
    hc.trans ((congrArg (· ≫ _) (id_whiskerRight _ _)).trans (Category.id_comp _))⟩

/-- Pullback of sheaves is restriction of sections. -/
theorem underlyingPullback_sheafSections {S T : Prestack k} (f : T ⟶ S)
    {v : (Prestack.dgPoints S : SSet.{u + 1}) ⟶ DGAlgebra k ⊗ NFin.{u + 1}}
    {w : (Prestack.dgPoints T : SSet.{u + 1}) ⟶ DGAlgebra k ⊗ NFin.{u + 1}}
    (h : Prestack.dgPointsMap f ≫ v = w)
    {c : (Prestack.QCoh S : SSet.{u + 1}) ⟶ sectionsOver (moduleFamilyProj k) v}
    (hc : (Prestack.dgPoints S : SSet.{u + 1}) ◁ c ≫ familyOver _ v =
      sectionsEvaluation (moduleFamilyProj k) (Prestack.dgPoints.algebra S))
    {d : (Prestack.QCoh T : SSet.{u + 1}) ⟶ sectionsOver (moduleFamilyProj k) w}
    (hd : (Prestack.dgPoints T : SSet.{u + 1}) ◁ d ≫ familyOver _ w =
      sectionsEvaluation (moduleFamilyProj k) (Prestack.dgPoints.algebra T)) :
    Prestack.underlyingPullback f ≫ d =
      c ≫ restriction (moduleFamilyProj k) (Prestack.dgPointsMap f) h := by
  refine MarkedPair.sectionsAt_hom_ext ?_
  rw [MonoidalCategory.whiskerLeft_comp, Category.assoc, hd, MonoidalCategory.whiskerLeft_comp,
    Category.assoc, MarkedPair.restriction_family, whisker_exchange_assoc, hc]
  exact LanglandsSpectral.sectionsEvaluation_restrict (moduleFamilyProj k)
    (Prestack.underlyingPullback f) rfl

end Sheaves

/-- An arrow that is determined by its value under a functor is the image of one with that value
under the composite. -/
theorem arrowMk_map_eq {𝒜 ℬ 𝒞 : Type*} [Category* 𝒜] [Category* ℬ] [Category* 𝒞] {D : 𝒜 ⥤ ℬ}
    {V : ℬ ⥤ 𝒞} {V' : 𝒜 ⥤ 𝒞} (hV : D ⋙ V = V') {K L : 𝒜} {K' L' : ℬ} (hK : D.obj K = K')
    (hL : D.obj L = L') {f : K ⟶ L} {f' : K' ⟶ L'} (h : Arrow.mk (V'.map f) = Arrow.mk (V.map f'))
    (hinj : ∀ a b : K' ⟶ L', V.map a = V.map b → a = b) : Arrow.mk (D.map f) = Arrow.mk f' := by
  subst hV hK hL
  exact congrArg Arrow.mk (hinj _ _ (Arrow.mk_injective _ _ h))

section Diagram

variable {k : Type u} [Field k] [CharZero k] {J : Type (u + 1)} [SmallCategory J]
  {S : Prestack k} {R : Jᵒᵖ ⥤ Prestack k} (r : R ⟶ (Functor.const Jᵒᵖ).obj S)

/-- The dg points of a diagram of prestacks lie over those of a prestack under the diagram. -/
def toDgPoints : R ⋙ Prestack.dgPointsFunctor k ⟶ (Functor.const Jᵒᵖ).obj
    (Prestack.dgPoints S : SSet.{u + 1}) :=
  Functor.whiskerRight r (Prestack.dgPointsFunctor k) ≫ (Functor.constComp _ _ _).hom

variable {r} [iH : ∀ T : Prestack k, HasShift (qcohHo.obj (op T)) ℤ]
  (hψ : ∀ T : Prestack k,
    letI : HasShift (hoFunctor.obj (Prestack.QCoh T : SSet.{u + 1})) ℤ := iH T
    Nonempty (InfinityFoundations.SuspensionIso (Prestack.QCoh T : SSet.{u + 1})
      (shiftFunctor (hoFunctor.obj (Prestack.QCoh T : SSet.{u + 1})) (1 : ℤ))))
  (hd : ∀ v, Descends (moduleFamilyProj k) v (desc (toDgPoints r)))

include hψ hd in
/-- **Sheaves with isomorphic restrictions** along a diagram of prestacks are isomorphic, if there
are no maps between these restrictions into negative shifts. -/
theorem nonempty_iso_of_pullbacks {M M' : qcohHo.obj (op S)}
    (e : ∀ j, (sheafPullback (r.app (op j))).obj M ≅ (sheafPullback (r.app (op j))).obj M')
    (he : ∀ {i j : J} (f : i ⟶ j),
      Arrow.mk ((sheafPullback (R.map f.op)).map (e i).hom) = Arrow.mk (e j).hom)
    (hneg : ∀ (j : J) (m : ℤ), m < 0 → Subsingleton
      ((sheafPullback (r.app (op j))).obj M ⟶ ((sheafPullback (r.app (op j))).obj M')⟦m⟧)) :
    Nonempty (M ≅ M') := by
  have := quasicategory_dgAlgebra k
  have := quasicategory_tensor_NFin (DGAlgebra k)
  have hq := (isCoCartesianFamily_moduleFamilyProj k).1
  let ε := toDgPoints r
  let v := lift (Prestack.dgPoints.algebra S) (SSet.const (NFin.pt.{u + 1} 1))
  have hl (j : J) : levelBase ε v j =
      lift (Prestack.dgPoints.algebra (R.obj (op j))) (SSet.const (NFin.pt 1)) :=
    (comp_lift _ _ _).trans
      (congrArg₂ lift (Prestack.dgPointsMap_algebra _) (SSet.comp_const _ _))
  obtain ⟨c, hc, hc'⟩ := exists_isIso_sheafSections S (v := v) rfl
  choose d hdi hd' using fun j => exists_isIso_sheafSections _ (hl j)
  have hr (j) : Prestack.underlyingPullback (r.app (op j)) ≫ d j =
      c ≫ restriction (moduleFamilyProj k) (ε.app (op j)) rfl :=
    underlyingPullback_sheafSections _ rfl hc' (hd' j)
  have hD {i j} (f : i ⟶ j) : Prestack.underlyingPullback (R.map f.op) ≫ d j =
        d i ≫ (sectionsDiagram (moduleFamilyProj k) v ε).map f :=
    underlyingPullback_sheafSections _ (map_op_levelBase f) (hd' i) (hd' j)
  have := (isStableCategory_qcoh S).quasicategory
  have := MarkedPair.quasicategory_sectionsOver hq.1 v
  have hE (j) : IsEquivalence (d j) :=
    have := (isStableCategory_qcoh (R.obj (op j))).quasicategory
    have := MarkedPair.quasicategory_sectionsOver hq.1 (levelBase ε v j)
    isEquivalence_of_isIso _
  let _ (j : J) : HasShift (hoFunctor.obj (Prestack.QCoh (R.obj (op j)) : SSet.{u + 1})) ℤ := iH _
  exact nonempty_iso_of_values hq (hd v) (isEquivalence_of_isIso c) hE hr hD
    (fun j => isStableCategory_qcoh _) (fun j => (hψ _).some)
    (ℛ := fun j => sheafPullback (r.app (op j))) (fun j => rfl)
    (𝒯 := fun f => sheafPullback (R.map f.op)) (fun f => rfl) e he hneg

include hψ hd in
/-- **Sheaves with isomorphic values at a point** are isomorphic, if this isomorphism comes from a
unique map of the restrictions along a diagram of prestacks, and these have no maps into negative
shifts. -/
theorem nonempty_iso_of_liftsUniquely {B : Prestack k} {t : ∀ j, B ⟶ R.obj (op j)}
    (ht : ∀ {i j : J} (f : i ⟶ j), t j ≫ R.map f.op = t i) {M M' : qcohHo.obj (op S)}
    (φ : Arrow (qcohHo.obj (op B)))
    (h : ∀ j, ∃ ψ, Arrow.mk ψ = φ ∧ Tori.LiftsUniquely (K := (sheafPullback (r.app (op j))).obj M)
      (L := (sheafPullback (r.app (op j))).obj M') (sheafPullback (t j)) ψ) :
    Nonempty (M ≅ M') := by
  choose ψ hφ hL using h
  choose f hf hf' using fun j => (hL j).exists_isIso
  have hr (M : qcohHo.obj (op S)) {i j : J} (g : i ⟶ j) :
      (sheafPullback (R.map g.op)).obj ((sheafPullback (r.app (op i))).obj M) =
        (sheafPullback (r.app (op j))).obj M :=
    congrArg (fun F : qcohHo.obj (op S) ⥤ qcohHo.obj (op (R.obj (op j))) => F.obj M)
      ((Prestack.sheafPullback_comp _ _).symm.trans
        (congrArg sheafPullback ((r.naturality g.op).trans (Category.comp_id _))))
  exact nonempty_iso_of_pullbacks hψ hd (fun j => @asIso _ _ _ _ (f j) (hf j))
    (fun g => arrowMk_map_eq (by rw [← Prestack.sheafPullback_comp, ht]) (hr M g) (hr M' g)
      ((congrArg Arrow.mk (hf' _)).trans ((hφ _).trans ((hφ _).symm.trans
        (congrArg Arrow.mk (hf' _)).symm))) (hL _).injective) fun j => (hL j).subsingleton

end Diagram

end SatakeTheory.CoarseFunctor

end
