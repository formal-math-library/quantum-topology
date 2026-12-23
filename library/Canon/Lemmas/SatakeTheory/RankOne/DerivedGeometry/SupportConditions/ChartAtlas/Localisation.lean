import Canon.Lemmas.DerivedGeometry.AnimatedDG.ResolvedPoints
import Canon.Lemmas.DerivedGeometry.EtaleLift.ToAnimatedPiZero
import Canon.Lemmas.DerivedGeometry.MappingPrestack.CoverModels
import Canon.Lemmas.SatakeTheory.RankOne.DerivedGeometry.SupportConditions.ChartAtlas.DiscreteAlgebras

/-!
# Localisations of discrete algebras among animated algebras

When semifree algebras model animated algebras, the map of discrete algebras of a localisation at
one element is coCartesian over `π₀`.  So it is initial among all maps of animated algebras out of
the discrete algebra that invert the element.
-/

universe u

open CategoryTheory Simplicial Opposite SSet InfinityCat

set_option synthInstance.maxHeartbeats 100000

noncomputable section

namespace SatakeTheory.RankOne.DerivedGeometry

open _root_.DerivedGeometry

variable {k : Type u} [CommRing k]

/-- Universal inversion passes along isomorphisms of maps. -/
theorem InvertsUniversally.of_square {A A' B B' : CommAlgCat.{u} k} {f : A ⟶ B} {f' : A' ⟶ B'}
    {κ : A ⟶ A'} {κ' : B ⟶ B'} [IsIso κ] [IsIso κ'] (sq : f ≫ κ' = κ ≫ f') {x : A}
    (h : InvertsUniversally f x) : InvertsUniversally f' (κ.hom x) := by
  refine ⟨?_, fun T g hg ↦ ?_⟩
  · have e := congrArg (fun F : A ⟶ B' ↦ F.hom x) sq
    exact e ▸ h.1.map κ'.hom
  · obtain ⟨l, hl, hu⟩ := h.2 T (κ ≫ g) hg
    refine ⟨inv κ' ≫ l, ?_, fun l' hl' ↦ ?_⟩
    · beta_reduce
      rw [← cancel_epi κ, ← reassoc_of% sq, IsIso.hom_inv_id_assoc, hl]
    · beta_reduce at hl' hu
      rw [← hu (κ' ≫ l') (by rw [reassoc_of% sq, hl']), IsIso.inv_hom_id_assoc]

/-- The map on `π₀` of a composite is the composite. -/
theorem edgeMap_comp {B : SSet.{u + 1}} (π : B ⟶ nerve (CommAlgCat.{u} k)) {x y z : B _⦋0⦌}
    {e : Edge x y} {e' : Edge y z} {e'' : Edge x z} (t : Edge.CompStruct e e' e'') :
    edgeMap π e ≫ edgeMap π e' = edgeMap π e'' :=
  nerve.homEquiv_comp (t.map (𝟙 B ≫ π))

/-- A natural family of identifications commutes with the maps of algebras of edges. -/
theorem edgeMap_natural {B B' : SSet.{u + 1}} (p : B ⟶ nerve (CommAlgCat.{u} k)) (T : B ⟶ B')
    (q : B' ⟶ nerve (CommAlgCat.{u} k))
    (θ : ∀ x, pointRing p (𝟙 _) x ≅ pointRing q (𝟙 _) (T.app _ x))
    (h : ∀ {x y : B _⦋0⦌} (e : Edge x y),
      nerve.homEquiv (e.map p) ≫ (θ y).hom = (θ x).hom ≫ nerve.homEquiv (e.map (T ≫ q)))
    {x y : B _⦋0⦌} (e : Edge x y) :
    edgeMap p e ≫ (θ y).hom = (θ x).hom ≫ edgeMap q (e.map T) :=
  h e

/-- Universal inversion passes along a natural family of identifications. -/
theorem InvertsUniversally.map_natural {B B' : SSet.{u + 1}}
    (p : B ⟶ nerve (CommAlgCat.{u} k)) (T : B ⟶ B') (q : B' ⟶ nerve (CommAlgCat.{u} k))
    (θ : ∀ x, pointRing p (𝟙 _) x ≅ pointRing q (𝟙 _) (T.app _ x))
    (h : ∀ {x y : B _⦋0⦌} (e : Edge x y),
      nerve.homEquiv (e.map p) ≫ (θ y).hom = (θ x).hom ≫ nerve.homEquiv (e.map (T ≫ q)))
    {x y : B _⦋0⦌} (e : Edge x y) {r : pointRing p (𝟙 _) x}
    (hr : InvertsUniversally (edgeMap p e) r) :
    InvertsUniversally (edgeMap q (e.map T)) ((θ x).hom.hom r) :=
  InvertsUniversally.of_square (edgeMap_natural p T q θ h e) hr

/-- An invertible edge gives an isomorphism on `π₀`. -/
theorem isIso_edgeMap {B : SSet.{u + 1}} [Quasicategory B] (π : B ⟶ nerve (CommAlgCat.{u} k))
    {x y : B _⦋0⦌} {e : Edge x y} (he : InfinityCat.IsInvertibleEdge e) : IsIso (edgeMap π e) := by
  obtain ⟨g, g', ⟨s⟩, ⟨s'⟩⟩ := he
  have h₁ : edgeMap π e ≫ edgeMap π g = 𝟙 _ := by
    rw [edgeMap_comp π s]
    exact (congrArg nerve.homEquiv (Edge.map_id _ _)).trans (nerve.homEquiv_id _)
  have h₂ : edgeMap π g' ≫ edgeMap π e = 𝟙 _ := by
    rw [edgeMap_comp π s']
    exact (congrArg nerve.homEquiv (Edge.map_id _ _)).trans (nerve.homEquiv_id _)
  exact ⟨edgeMap π g, h₁, by
    rw [← show edgeMap π g' = edgeMap π g by
      rw [← Category.comp_id (edgeMap π g'), ← h₁, reassoc_of% h₂]]
    exact h₂⟩

variable [Algebra ℚ k]

/-- The localisation of a semifree algebra at a cycle inverts its class universally among
animated algebras. -/
theorem invertsUniversally_map_localisation (X : (semifreeAlgebras k).Obj) (a : X.1.zeroCycles) :
    InvertsUniversally (edgeMap (animatedAlgebras.piZero k)
        ((dgEdge (Y := Localisation.obj X a) (Localisation.incl a)).map (toAnimated k)))
      ((toAnimatedPiZeroIso (dgVertex X)).hom.hom
        ((constantsClass X ≫ eqToHom (pointRing_dgVertex X).symm).hom
          (CommDGAlgCat.toZeroHomology X.1 a))) := by
  obtain ⟨G⟩ := FreeGenerators.nonempty_of_isSemifree X.2
  have h := Localisation.existsUnique_of_isUnit X a (E := Localisation.obj X a)
    (Localisation.incl a) (Localisation.isLocalization_zeroMap a G)
  exact InvertsUniversally.map_natural (dgAlgebraPiZero k) (toAnimated k)
    (animatedAlgebras.piZero k) toAnimatedPiZeroIso
    (fun e ↦ naturalOnEdges_toAnimatedPiZeroIso e)
    (dgEdge (Y := Localisation.obj X a) (Localisation.incl a)) h

omit [Algebra ℚ k] in
/-- `π₀` of a discrete algebra. -/
theorem pointRing_discreteVertex (R : CommAlgCat.{u} k) :
    pointRing (animatedAlgebras.piZero k) (𝟙 _) (discreteVertex R) = (discretePiZero k).obj R :=
  congrArg (fun m : nerve (CommAlgCat.{u} k) ⟶ nerve (CommAlgCat.{u} k) ↦
      (m.app (op ⦋0⦌) (nerveEquiv.symm R) : ComposableArrows (CommAlgCat.{u} k) 0).obj 0)
    (ofAlgebraFunctor_piZero_eq k)

/-- `π₀` of a discrete algebra is the algebra. -/
def discreteRingIso (R : CommAlgCat.{u} k) :
    pointRing (animatedAlgebras.piZero k) (𝟙 _) (discreteVertex R) ≅ R :=
  eqToIso (pointRing_discreteVertex R) ≪≫ (discretePiZeroIso k).app R

omit [Algebra ℚ k] in
/-- The map on `π₀` of a map of discrete algebras is the map. -/
theorem edgeMap_discreteEdge {R S : CommAlgCat.{u} k} (φ : R ⟶ S) :
    edgeMap (animatedAlgebras.piZero k) (discreteEdge φ) ≫ (discreteRingIso S).hom =
      (discreteRingIso R).hom ≫ φ := by
  have h : ((discreteEdge φ).map (𝟙 (animatedAlgebras k) ≫ animatedAlgebras.piZero k)).edge =
      ComposableArrows.mk₁ ((discretePiZero k).map φ) := by
    refine Eq.trans ?_ (nerveMap_app_mk₁ (discretePiZero k) φ)
    exact congrArg (fun m : nerve (CommAlgCat.{u} k) ⟶ nerve (CommAlgCat.{u} k) ↦
      m.app (op ⦋1⦌) (ComposableArrows.mk₁ φ)) (ofAlgebraFunctor_piZero_eq k)
  obtain ⟨_, _, h'⟩ := (InfinityCat.mk₁_eq_mk₁_iff _ _).1 ((nerve.mk₁_homEquiv_apply
    ((discreteEdge φ).map (𝟙 (animatedAlgebras k) ≫ animatedAlgebras.piZero k))).trans
      ((ComposableArrows.mk₁_hom _).trans h))
  have h'' : edgeMap (animatedAlgebras.piZero k) (discreteEdge φ) =
      eqToHom (pointRing_discreteVertex R) ≫ (discretePiZero k).map φ ≫
        eqToHom (pointRing_discreteVertex S).symm := h'
  simp [h'', discreteRingIso]

omit [Algebra ℚ k] in
/-- Homotopic edges give one map on `π₀`. -/
theorem edgeMap_eq_of_homMk_eq {B : SSet.{u + 1}} [Quasicategory B]
    (π : B ⟶ nerve (CommAlgCat.{u} k)) {x y : B _⦋0⦌} {e e' : Edge x y}
    (h : Truncated.HomotopyCategory.homMk (V := (truncation 2).obj B) e.toTruncated =
      Truncated.HomotopyCategory.homMk e'.toTruncated) : edgeMap π e = edgeMap π e' := by
  obtain ⟨t⟩ := (TwoCells.nonempty_compStruct_iff e (Edge.id y) e').2 (by
    rw [h]
    refine (congrArg (_ ≫ ·) (Truncated.HomotopyCategory.homMk_id _)).trans ?_
    exact Category.comp_id _)
  have h₂ := edgeMap_comp π t
  rwa [show edgeMap π (Edge.id y) = 𝟙 _ from
    (congrArg nerve.homEquiv (Edge.map_id _ _)).trans (nerve.homEquiv_id _),
    Category.comp_id] at h₂

end SatakeTheory.RankOne.DerivedGeometry
