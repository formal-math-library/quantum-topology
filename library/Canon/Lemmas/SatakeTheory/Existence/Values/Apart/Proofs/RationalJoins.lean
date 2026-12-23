import Canon.Lemmas.SatakeTheory.Existence.Disjoint.Proofs.SeparateTransport
import Canon.Lemmas.SatakeTheory.Existence.Values.Apart.Proofs.ApartGrassmannian
import Canon.Lemmas.SatakeTheory.Existence.Values.Apart.RationalPoints

/-!
# Rational chains with isomorphic joins

Over an algebraically closed field roots of a rational chain move along every map of chains.  Maps
of chains whose steps lie at disjoint labels are those of their joins.  So steps at disjoint labels
are isomorphic when their joins are.

## Main results

* `SatakeTheory.exists_hom_of_chainMap`: maps of rational chains lift to roots.
* `SatakeTheory.LocalHecke.nonempty_iso_of_apartJoin`: rational steps with isomorphic joins.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry DerivedGeometry InfinityCat ClassicalLanglands
  LanglandsStatement SSet LanglandsSpectral LanglandsTheory LanglandsTheory.Hecke
open LanglandsStatement.FactorisationOperation (heckeInputs)
open SatakeTheory.LocalHecke (localFibre localTransport)
open DerivedGeometry.ClassicalPrestack (elementsPrestack)

namespace SatakeTheory

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] (hL : leftFibrations (nerveMap (RootedChainPoint.toBase k H X)))
  (hH : HopfAlgebra.IsReductive k H)

omit [IsAlgClosed k] [CharZero k] in
/-- Rational points with elements are isomorphic when their images are, if maps of the elements of
the images come from maps of the points. -/
theorem nonempty_iso_of_elementsTransport {Q P : ClassicalPrestack k}
    {T : Q.toBasedCategory ⥤ᵇ P.toBasedCategory} {G : Q.obj ⥤ Type u} {K : P.obj ⥤ Type u}
    (θ : G ⟶ T.toFunctor ⋙ K) (hθ : ∀ a, Function.Injective (θ.app a))
    {b b' : (elementsPrestack Q G).obj} (e : Q.p.obj b.1 ≅ CommAlgCat.of k k)
    (hT : (Q.p.obj b'.1 ≅ CommAlgCat.of k k) → ∀ i : T.obj b.1 ⟶ T.obj b'.1,
      ∃ m : b.1 ⟶ b'.1, K.map (T.map m) = K.map i)
    (i : (elementsTransport T θ).obj b ≅ (elementsTransport T θ).obj b') : Nonempty (b ≅ b') := by
  let e' : Q.p.obj b'.1 ≅ CommAlgCat.of k k := eqToIso (T.w_obj b'.1).symm ≪≫
    (elementsPrestack P K).p.mapIso i.symm ≪≫ eqToIso (T.w_obj b.1) ≪≫ e
  obtain ⟨m, hm⟩ := hT e' i.hom.1
  let g : b ⟶ b' := CategoryOfElements.homMk b b' m (hθ b'.1
    ((NatTrans.naturality_apply θ m b.2).trans ((ConcreteCategory.congr_hom hm _).trans i.hom.2)))
  have hg : (elementsPrestack Q G).p.map g = e.hom ≫ e'.inv :=
    (cancel_epi e.inv).1 ((cancel_mono e'.hom).1 (CommAlgCat.hom_ext (Subsingleton.elim _ _)))
  have : IsIso ((elementsPrestack Q G).p.map g) := hg ▸ inferInstanceAs (IsIso (e ≪≫ e'.symm).hom)
  have := LanglandsTheory.RootedBack.isIso_of_isIso_map (elementsPrestack Q G) g
  exact ⟨asIso g⟩

include hH in
/-- **Maps to a rational chain** come from maps of chains with roots. -/
theorem exists_hom_of_chainMap {ρ : FactorisationOperation.{u + 1}} {w y : (localFibre hL ρ).obj}
    (e : (localFibre hL ρ).p.obj y ≅ CommAlgCat.of k k) (χ : (chainMaps hL w).obj y) :
    ∃ m : w ⟶ y, (RootedChainPoint.toChain k H X).map m.1 = χ.1 := by
  have : Nontrivial ((localFibre hL ρ).p.obj y) :=
    (CommAlgCat.algEquivOfIso e).toEquiv.nontrivial
  obtain ⟨p⟩ : Nonempty (PrimeSpectrum ((localFibre hL ρ).p.obj y)) := inferInstance
  have (a : heckeInputs ρ) : ∃ t : (inputImage hL a).obj w ⟶ (inputImage hL a).obj y,
      (RootedChainPoint.toChain k H X).map t =
        ((chainImage hL (toInputPart a) w).app y χ).1 := by
    have := subsingleton_rootSet_inputImage hL a w
    obtain ⟨z, m, l, hl, hm, q, -⟩ := exists_smooth_rootMap hH (inputImage hL a) (inputAlgebra hL a)
      (fun z => operation_inputImage hL a z ▸ nonempty_rootSet_of_hom_eq_id _ _ a.2.1)
      (subsingleton_rootSet_inputImage hL a) y p (A := (inputImage hL a).obj w)
      ((chainImage hL (toInputPart a) w).app y χ).1
    have : Nontrivial ((localFibre hL ρ).p.obj z) := q.nontrivial
    obtain ⟨r, hr⟩ := exists_comp_eq_id_of_smooth e hm
    let F := inputImage hL a ⋙ RootedChainPoint.toChain k H X
    have hF : F.map m ≫ F.map r = 𝟙 (F.obj y) :=
      (F.map_comp m r).symm.trans ((congrArg F.map hr).trans (F.map_id y))
    exact ⟨l ≫ (inputImage hL a).map r, (Functor.map_comp _ _ _).trans ((congrArg (· ≫ _) hl).trans
      ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) hF).trans (Category.comp_id _))))⟩
  choose t ht using this
  obtain ⟨m, ⟨hm, -⟩, -⟩ := existsUnique_hom_inputs hH hL χ t ht
  exact ⟨m, hm⟩

namespace LocalHecke

omit [IsAlgClosed k] [CharZero k] [ConnectedSpace (PrimeSpectrum H)] in
/-- Frames move along the maps of chains. -/
theorem firstFrames_map_congr {σ : FactorisationOperation.{u + 1}} (hσ : IsParallel σ)
    {a b : (localFibre hL σ).obj} {φ ψ : a ⟶ b}
    (h : RootedChainPoint.Hom.chain φ.1 = RootedChainPoint.Hom.chain ψ.1) :
    (firstFrames hL hσ).map φ = (firstFrames hL hσ).map ψ :=
  ConcreteCategory.hom_ext _ _ fun s => congrFun (pushFirstFrame_congr h
    (isParallel_of_fibre hL hσ a) (isParallel_of_fibre hL hσ b).isHecke) s

include hH in
/-- **Rational chains with a frame are isomorphic** when their parts with joined steps are. -/
theorem nonempty_iso_of_joinsApart {ρ σ : FactorisationOperation.{u + 1}} (hρ : IsParallel ρ)
    (hσ : IsParallel σ) {o : ρ ⟶ σ} (ho : JoinsApart o) {b b' : (firstChains hL hρ).obj}
    (e : (firstChains hL hρ).p.obj b ≅ CommAlgCat.of k k)
    (i : (firstTransport hL hρ hσ o).obj b ≅ (firstTransport hL hρ hσ o).obj b') :
    Nonempty (b ≅ b') := by
  refine nonempty_iso_of_elementsTransport (firstFramesMap hL hρ hσ o)
    (fun a => (bijective_firstFramesMap_of_surjective hL hρ hσ ho.surjective a).1) e
      (fun e' ψ => ?_) i
  obtain ⟨χ, hχ⟩ := (ho.bijective_chainImage hL b.1 b'.1).2
    ⟨(RootedChainPoint.toChain k H X).map ψ.1, fiber_map_fst (RootedChainPoint.toBase k H X) ψ⟩
  obtain ⟨m, hm⟩ := exists_hom_of_chainMap hL hH e' χ
  exact ⟨m, firstFrames_map_congr hL hσ
    ((toChain_map_localTransport hL o m hm).trans (congrArg Subtype.val hχ))⟩

/-- **Rational steps at disjoint labels are isomorphic** when their joins are. -/
theorem nonempty_iso_of_apartJoin (n : ℕ) {b b' : (firstChains hL (isParallel_apartSteps n)).obj}
    (hb : Nonempty ((firstChains hL (isParallel_apartSteps n)).p.obj b ≅ CommAlgCat.of k k))
    (h : Nonempty ((apartJoin hL hH n).obj b ≅ (apartJoin hL hH n).obj b')) :
    Nonempty (b ≅ b') := by
  obtain ⟨e⟩ := hb
  obtain ⟨i⟩ := h
  have hE := (exists_labelsGrassmannian hL hH n).choose_spec.1.bijective_map
  have : (labelsGrassmannian hL hH n).Faithful := ⟨fun {a b} _ _ h => (hE a b).1 h⟩
  have : (labelsGrassmannian hL hH n).Full := ⟨fun {a b} f => (hE a b).2 f⟩
  exact nonempty_iso_of_joinsApart hL hH _ (isParallel_colourIdentity _ _ rfl)
    (joinsApart_toOutputPart (ρ := apartSteps n) fun ha hb => eq_of_meets_apartSteps n ha hb) e
      ((labelsGrassmannian hL hH n).preimageIso i)

end LocalHecke

end SatakeTheory

end
