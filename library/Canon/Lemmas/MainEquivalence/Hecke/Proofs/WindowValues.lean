import Canon.Lemmas.MainEquivalence.Crystals.Proofs.ImageValues
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Proofs.CoveredSupport
import Canon.Lemmas.SatakeTheory.Tori.OneLabel.Proofs.CurveFactor
import Canon.Lemmas.SatakeTheory.Unique.Values.Proofs.OpenTwists

/-!
# Values of a kernel that comes from a lattice ambient

A crystal on the affine Grassmannian over an open of the curve may come, at the loops of a level,
from a crystal on the lattice ambient.  At a point whose class is that of a loop of the level its
value is then, smooth locally, that of the crystal on the lattice ambient at the class.

## Main definition and results

* `SatakeTheory.MainEquivalence.HasWindowValue`: the value at a point comes from the lattice ambient.
* `SatakeTheory.MainEquivalence.exists_hasWindowValue`: it does so smooth locally.
* `SatakeTheory.MainEquivalence.zeroOver_openGrassmannian`: zero values off the level.
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry ClassicalLanglands LanglandsStatement InfinityCat
  DerivedGeometry SSet LanglandsTheory LanglandsTheory.Hecke
open DerivedGeometry.ClassicalPrestack (restrictPointsι ofFunctorMap)
open LanglandsStatement.FactorisationOperation (identity)
open LanglandsTheory.Kashiwara (avoiding zeroCrystals)
open SatakeTheory.Tori SatakeTheory.CoarseFunctor SatakeTheory.OpenWindow SatakeTheory.OneLabel
open SatakeTheory.LocalHecke
open SatakeTheory.CoarseFunctor.Joint (chartRestriction)

namespace SatakeTheory.MainEquivalence

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [Algebra.FinitePresentation k H]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {V : X.left.Opens} {t : Γ(X.left, V)} (hV : IsAffineOpen V) (ht : IsCoordinate X.hom t)
  (hL : leftFibrations (nerveMap (RootedChainPoint.toBase k H X)))
  (J : HoCrystals (localFibre hL (identity (heckeColour.{u} 0))))
  {ρ : MatrixRealisation k H} {N : ℕ} (K : SchemeCrystals (ρ.latticeAmbient N k))

/-- The chain of a point of the Grassmannian. -/
abbrev openPointChain (a : (openGrassmannian H V).obj) :
    (localFibre hL (identity (heckeColour.{u} 0))).obj :=
  (grassmannianChains hL 0).obj a.obj

/-- The value at the point is that of a crystal on the lattice ambient at the class of the point. -/
def HasWindowValue : ObjectProperty (openGrassmannian H V).obj := fun a =>
  ∃ hc : IsLoopClass ρ N ((movingClass hV ht).cls a),
    Nonempty ((chartRestriction (openPointChain hL a)).obj J ≅
      (schemeInverse (classWindow hc)).obj K)

/-- Such values have images of the same kind. -/
theorem hasWindowValue_of_hom {a b : (openGrassmannian H V).obj} (f : a ⟶ b)
    (h : HasWindowValue hV ht hL J K a) : HasWindowValue hV ht hL J K b := by
  obtain ⟨hc, ⟨i⟩⟩ := h
  have hc' := (movingClass hV ht).level_of_hom f hc
  let m : openPointChain hL a ⟶ openPointChain hL b := (grassmannianChains hL 0).map f.hom
  obtain ⟨j⟩ := nonempty_chartRestriction_map_iso m
  have e : pointSpecMap m ≫ classWindow hc = classWindow hc' :=
    (map_classWindow hc _).trans ((classWindow_eq_iff _ hc').2 ((movingClass hV ht).map_cls f))
  exact ⟨hc', ⟨(j.app J).symm ≪≫ (schemeInverse (pointSpecMap m)).mapIso i ≪≫
    eqToIso ((Functor.congr_obj (schemeInverse_comp _ _) K).symm.trans
      (congrArg (fun q => (schemeInverse q).obj K) e))⟩⟩

variable [ConnectedSpace (PrimeSpectrum H)] (hH : HopfAlgebra.IsReductive k H) (𝒜 : HalfFormAtlas X)
  (F : AdjointForm k H) {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  (T : HopfAlgebra.BorelTorus k H Λ) (hρ : IsSelfDual ρ)
  (i : (hoPullback (windowChains hV ht hH 𝒜 F T hL hρ N)).obj J ≅
    (hoPullback (openSchemeWindow hV ht hH 𝒜 F T hρ N).toScheme).obj
      ((hoPullback (ofFunctorMap ((Scheme.schemePoints (.of k)).map
        (prod.snd : openAmbient V ρ N ⟶ _)))).obj K))

include i

/-- The points of the window. -/
theorem hasWindowValue_of_source (a : ((chartedMovingClass hV ht hH 𝒜 F).levelPart ρ N).obj)
    (r : (openLevelRoots hV ht hH 𝒜 F ρ N).obj a) : HasWindowValue hV ht hL J K a.obj.obj :=
  ⟨a.property, nonempty_schemeValue_iso (windowChains hV ht hH 𝒜 F T hL hρ N)
    (openSchemeWindow hV ht hH 𝒜 F T hρ N).toScheme prod.snd
    (⟨a, r⟩ : (openSchemeWindow hV ht hH 𝒜 F T hρ N).source.obj) i (𝟙 _)
    ((Category.comp_id _).trans rfl) ((Category.id_comp _).trans (prod.lift_snd _ _))⟩

/-- **Values at the loops of the level** come, smooth locally, from the lattice ambient. -/
theorem exists_hasWindowValue {a : (openGrassmannian H V).obj}
    (ha : IsReduced ((openGrassmannian H V).p.obj a))
    (hc : IsLoopClass ρ N ((movingClass hV ht).cls a))
    (p : PrimeSpectrum ((openGrassmannian H V).p.obj a)) :
    ∃ (b : (openGrassmannian H V).obj) (m : a ⟶ b), HasWindowValue hV ht hL J K b ∧
      ((openGrassmannian H V).p.map m).hom.toRingHom.Smooth ∧
        p ∈ Set.range (PrimeSpectrum.comap ((openGrassmannian H V).p.map m).hom.toRingHom) := by
  obtain ⟨b, m, hb, hm, q, rfl⟩ := holdsSmoothLocally_isChartedIn (𝒜 := 𝒜) (F := F) hH a p
  let b' : ((chartedMovingClass hV ht hH 𝒜 F).levelPart ρ N).obj :=
    ⟨⟨b, hb⟩, (movingClass hV ht).level_of_hom m hc⟩
  obtain ⟨c, n, ⟨r⟩, hn, q, rfl⟩ :=
    (openSchemeWindow hV ht hH 𝒜 F T hρ N).isDoubleCover.exists_smooth b' q
      (isReduced_of_smoothHom hm ha)
  refine ⟨c.obj.obj, m ≫ n.hom.hom, hasWindowValue_of_source hV ht hL J K hH 𝒜 F T hρ i c r,
    ?_, q, ?_⟩
  · rw [Functor.map_comp]
    exact hm.comp hn
  · rw [Functor.map_comp]
    rfl

omit i

/-- **Zero values off the level** on the charted points are zero values on the Grassmannian. -/
theorem zeroOver_openGrassmannian
    (h : ((hoPullback (openChains hL hH 𝒜 F)).obj ((hoPullback (chainsInι hL V)).obj J)).as.as ∈
      zeroCrystals _ (avoiding _ {a | (chartedMovingClass hV ht hH 𝒜 F).level ρ N a})) :
    ZeroOver (avoiding (openGrassmannian H V) {a | (movingClass hV ht).level ρ N a})
      ((OneLabel.crystalPullback
        ((openGrassmannianι H V).comp (grassmannianChains hL 0))).obj J) := by
  refine ZeroOver.of_coversLocus (Φ := restrictPointsι _ _ (isChartedIn.map hH))
    (S' := {a | (chartedMovingClass hV ht hH 𝒜 F).level ρ N a}) ⟨fun _ _ => trivial,
      fun a _ _ p => ?_⟩ (fun _ he => he) (mem_zeroCrystals_iff.1 h)
  obtain ⟨b, m, hb, hm⟩ := holdsSmoothLocally_isChartedIn (𝒜 := 𝒜) (F := F) hH a p
  exact ⟨⟨b, hb⟩, m, hm⟩

end SatakeTheory.MainEquivalence

end
