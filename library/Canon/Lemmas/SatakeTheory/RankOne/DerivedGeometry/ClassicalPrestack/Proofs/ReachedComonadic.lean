import Canon.Lemmas.DerivedGeometry.ClassicalPrestack.ClopenCover
import Canon.Lemmas.SatakeTheory.RankOne.InfinityCat.Monadicity.Proofs.SectionsComonadic
import Canon.Lemmas.SatakeTheory.RankOne.LanglandsStatement.Whittaker.Proofs.ChartDescent

/-!
# Pullback of D-modules to a smooth local cover of the points is comonadic

Let `G : Z ⟶ X` be a morphism of prestacks in groupoids such that every point of `X` over a
reduced algebra is, smooth locally, isomorphic to a point of `Z`, as for `Z × B𝔾ₘ` and `Z`.
D-modules on `X` are the coCartesian sections over the dg points that `Z` reaches, and each of
these is isomorphic to the image of one of `Z`.  So pullback to `Z` is conservative and preserves
the totalisations of the cosimplicial objects that it splits, as comonadicity asks.

See more: Lurie, *Higher algebra*, Theorem 4.7.3.5; Gaitsgory and Rozenblyum, *A study in
derived algebraic geometry*, I.3.1.

## Main results

* `DerivedGeometry.ClassicalPrestack.exists_edge_dgPointsMap`
* `DerivedGeometry.ClassicalPrestack.isConservative_dmodPullback_of_reached`
* `DerivedGeometry.ClassicalPrestack.hasPreservedTotalization_dmodPullback_of_reached`
-/

universe u

open CategoryTheory Limits SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open InfinityCat SatakeTheory.RankOne.InfinityCat

noncomputable section

namespace SatakeTheory.RankOne.DerivedGeometry.ClassicalPrestack

open SatakeTheory.RankOne _root_.DerivedGeometry _root_.DerivedGeometry.ClassicalPrestack

variable {k : Type u} [CommRing k] {X Z : ClassicalPrestack k}
  (G : Z.toBasedCategory ⥤ᵇ X.toBasedCategory)

/-- A point that receives a morphism from the image of a point is isomorphic over its algebra to
the image of one. -/
theorem exists_vertical_hom {z : Z.obj} {b : X.obj} (g : G.obj z ⟶ b) :
    ∃ (z' : Z.obj) (θ : G.obj z' ⟶ b) (h : X.p.obj (G.obj z') = X.p.obj b),
      Z.p.obj z' = X.p.obj b ∧ X.p.map θ = eqToHom h := by
  let f : Z.p.obj z ⟶ X.p.obj b := eqToHom (G.w_obj z).symm ≫ X.p.map g
  obtain ⟨z', χ, hχ⟩ := Z.exists_lift z f
  have hz' : Z.p.obj z' = X.p.obj b := IsHomLift.codomain_eq Z.p f χ
  have hχ' : Z.p.map χ = f ≫ eqToHom hz'.symm := by simpa using IsHomLift.fac' Z.p f χ
  have hG := Functor.congr_hom G.w χ
  simp only [Functor.comp_map] at hG
  obtain ⟨θ, ⟨hθ, -⟩, -⟩ := X.existsUnique_factor (G.map χ) g
    (eqToHom ((G.w_obj z').trans hz')) (by simp [hG, hχ', f])
  exact ⟨z', θ, (G.w_obj z').trans hz', hz', hθ⟩

omit [CommRing k] in
/-- A map of nerves sends an arrow over an identity to a degenerate edge. -/
theorem nerveMap_app_edgeMk_of_eqToHom {C D : Type (u + 1)} [Category.{u} C] [Category.{u} D]
    (F : C ⥤ D) {x y : C} (θ : x ⟶ y) (h : F.obj x = F.obj y) (hθ : F.map θ = eqToHom h) :
    (nerveMap F).app _ (nerve.edgeMk θ).edge =
      (nerve D).σ 0 ((nerveMap F).app _ (nerveEquiv.symm x)) := by
  rw [show (nerveMap F).app (op ⦋0⦌) (nerveEquiv.symm x) = nerveEquiv.symm (F.obj x) from
    ComposableArrows.ext₀ rfl, nerve.σ_zero_nerveEquiv_symm]
  refine ComposableArrows.ext₁ rfl h.symm ?_
  change F.map θ = eqToHom rfl ≫ 𝟙 (F.obj x) ≫ eqToHom h.symm.symm
  rw [hθ, eqToHom_refl, Category.id_comp, Category.id_comp]

omit [CommRing k] in
/-- In a fibre product two vertices with the same second component are joined by an edge as soon
as their first components are joined by one that the base does not see. -/
theorem nonempty_edge_of_isPullback {P A B S : SSet.{u + 1}} {p₁ : P ⟶ A} {p₂ : P ⟶ B}
    {r₁ : A ⟶ S} {r₂ : B ⟶ S} (sq : IsPullback p₁ p₂ r₁ r₂) {x y : P _⦋0⦌}
    (a : Edge (p₁.app _ x) (p₁.app _ y)) (h₂ : p₂.app _ x = p₂.app _ y)
    (ha : r₁.app _ a.edge = S.σ 0 (r₁.app _ (p₁.app _ x))) : Nonempty (Edge x y) := by
  obtain ⟨e, he₁, he₂⟩ := Types.exists_of_isPullback (sq.map ((evaluation _ _).obj (op ⦋1⦌)))
    a.edge (B.σ 0 (p₂.app _ x)) (by
      refine ha.trans (Eq.trans ?_ (σ_naturality_apply r₂ 0 _).symm)
      exact congrArg (S.σ 0) (ConcreteCategory.congr_hom (NatTrans.congr_app sq.w _) x))
  have sq₀ := sq.map ((evaluation _ _).obj (op ⦋0⦌))
  have he₁' : p₁.app _ e = a.edge := he₁
  have he₂' : p₂.app _ e = B.σ 0 (p₂.app _ x) := he₂
  refine ⟨Edge.mk e (Types.ext_of_isPullback sq₀ ?_ ?_) (Types.ext_of_isPullback sq₀ ?_ ?_)⟩
  · show p₁.app _ (P.δ 1 e) = p₁.app _ x
    rw [δ_naturality_apply, he₁', a.src_eq]
  · show p₂.app _ (P.δ 1 e) = p₂.app _ x
    rw [δ_naturality_apply, he₂']
    exact δ_comp_σ_succ_apply (i := (0 : Fin 1)) (p₂.app _ x)
  · show p₁.app _ (P.δ 0 e) = p₁.app _ y
    rw [δ_naturality_apply, he₁', a.tgt_eq]
  · show p₂.app _ (P.δ 0 e) = p₂.app _ y
    rw [δ_naturality_apply, he₂', ← h₂]
    exact δ_comp_σ_self_apply (i := (0 : Fin 1)) (p₂.app _ x)

/-- **A dg point that the morphism reaches receives an edge from the image of a dg point.** -/
theorem exists_edge_dgPointsMap (y : (Prestack.dgPoints X.deRham : SSet.{u + 1}) _⦋0⦌)
    {z : Z.obj} (g : G.obj z ⟶ classicalPointAt y) :
    ∃ z₀, Nonempty (Edge ((Prestack.dgPointsMap (deRhamMap G)).app _ z₀) y) := by
  obtain ⟨z', θ, hθ, hz', hmap⟩ := exists_vertical_hom G g
  have hv : X.p.obj (classicalPointAt y) = nerveEquiv ((ClosedSupport.dgReducedPiZero k).app _
      ((Prestack.dgPoints.algebra X.deRham).app _ y)) := obj_classicalPointAt rfl
  obtain ⟨z₀, hz₀, hz₀v⟩ := Types.exists_of_isPullback
    ((isPullback_classicalPoints Z).map ((evaluation _ _).obj (op ⦋0⦌)))
    (show Z.points _⦋0⦌ from nerveEquiv.symm z') ((Prestack.dgPoints.algebra X.deRham).app _ y)
    (show Z.pointsProjection.app (op ⦋0⦌) (nerveEquiv.symm z' : (nerve Z.obj) _⦋0⦌) =
        (ClosedSupport.dgReducedPiZero k).app (op ⦋0⦌) _ from
      ComposableArrows.ext₀ (hz'.trans hv))
  have hx : (ClassicalPrestack.classicalPoints X).app _
    ((Prestack.dgPointsMap (deRhamMap G)).app _ z₀) =
      nerveEquiv.symm (G.obj z') := by
    have hz : (ClassicalPrestack.classicalPoints Z).app (op ⦋0⦌) z₀ =
        (nerveEquiv.symm z' : (nerve Z.obj) _⦋0⦌) := hz₀
    refine (ConcreteCategory.congr_hom (NatTrans.congr_app (dgPointsMap_classicalPoints G) _)
      z₀).trans ?_
    change (ClassicalPrestack.pointsMap G).app (op ⦋0⦌)
      ((ClassicalPrestack.classicalPoints Z).app (op ⦋0⦌) z₀) = _
    rw [hz]
    exact ComposableArrows.ext₀ rfl
  refine ⟨z₀, nonempty_edge_of_isPullback (isPullback_classicalPoints X)
    ((nerve.edgeMk θ).ofEq hx.symm (nerveEquiv.symm_apply_apply _)) ?_ ?_⟩
  · rw [← NatTrans.comp_app_apply, Prestack.dgPointsMap_algebra]
    exact hz₀v
  · refine (nerveMap_app_edgeMk_of_eqToHom X.p θ hθ hmap).trans ?_
    exact congrArg (fun w => (nerve _).σ 0 ((nerveMap X.p).app _ w)) hx.symm

/-- The base of the family of modules over the dg points, at one module. -/
theorem dgPointsMap_comp_baseAt :
    Prestack.dgPointsMap (deRhamMap G) ≫
        MarkedPair.baseAt (Prestack.dgPoints.algebra X.deRham ▷ NFin.{u + 1})
          (NFin.pt.{u + 1} 1) =
      MarkedPair.baseAt (Prestack.dgPoints.algebra Z.deRham ▷ NFin.{u + 1})
        (NFin.pt.{u + 1} 1) := by
  rw [MarkedPair.baseAt, MarkedPair.baseAt, lift_whiskerRight, lift_whiskerRight, comp_lift,
    Category.id_comp, Category.id_comp, comp_const, Prestack.dgPointsMap_algebra]

/-- The dg points that the morphism reaches. -/
theorem range_dgPointsMap_le :
    Subcomplex.range (Prestack.dgPointsMap (deRhamMap G)) ≤
      InfinityCat.fullSubcomplex _ (X.reachedPoints (fun z : Z.obj => G.obj z)) := by
  refine range_le_fullSubcomplex _ fun z₀ => ⟨classicalPointAt z₀, ⟨eqToHom ?_⟩⟩
  exact congrArg nerveEquiv
    (ConcreteCategory.congr_hom (NatTrans.congr_app (dgPointsMap_classicalPoints G) _) z₀).symm

/-- Every reached dg point receives an edge from the image, among the reached ones. -/
theorem exists_edge_lift
    (w : (InfinityCat.fullSubcomplex _ (X.reachedPoints (fun z : Z.obj => G.obj z)) :
      SSet.{u + 1}) _⦋0⦌) :
    ∃ z₀, Nonempty (Edge ((Subcomplex.lift _ (range_dgPointsMap_le G)).app _ z₀) w) := by
  obtain ⟨z, ⟨g⟩⟩ := (vertex_mem_fullSubcomplex_iff w.1).1 w.2
  obtain ⟨z₀, ⟨e⟩⟩ := exists_edge_dgPointsMap G w.1 g
  have h := (vertex_mem_fullSubcomplex_iff _).1
    ((Subcomplex.lift _ (range_dgPointsMap_le G)).app _ z₀).2
  exact ⟨z₀, ⟨Edge.mk ⟨e.edge, mem_fullSubcomplex_of_edge e h
    ((vertex_mem_fullSubcomplex_iff w.1).1 w.2)⟩ (Subtype.ext e.src_eq) (Subtype.ext e.tgt_eq)⟩⟩

end SatakeTheory.RankOne.DerivedGeometry.ClassicalPrestack

namespace SatakeTheory.RankOne.DerivedGeometry.ClassicalPrestack

open SatakeTheory.RankOne _root_.DerivedGeometry _root_.DerivedGeometry.ClassicalPrestack

variable {k : Type u} [Field k] [CharZero k] {X Z : ClassicalPrestack k}
  (G : Z.toBasedCategory ⥤ᵇ X.toBasedCategory)
  (hG : ∀ x : X.obj, IsReduced (X.p.obj x) → ∀ p : PrimeSpectrum (X.p.obj x),
    ∃ (z : Z.obj) (b : X.obj) (m : x ⟶ b), Nonempty (G.obj z ⟶ b) ∧
      (X.p.map m).hom.toRingHom.Smooth ∧
      p ∈ Set.range (PrimeSpectrum.comap (X.p.map m).hom.toRingHom))

include hG

/-- **Pullback of D-modules to a smooth local cover of the points is conservative.** -/
theorem isConservative_dmodPullback_of_reached : IsConservative (dmodPullback G) := by
  have := quasicategory_dgAlgebra k
  have := quasicategory_tensor_NFin (DGAlgebra k)
  exact MarkedPair.isConservative_of_descends (isCoCartesianFamily_moduleFamilyProj k).1
    (dgPointsMap_comp_baseAt G) (Prestack.whiskerLeft_underlyingPullback_family (deRhamMap G))
    _ _ (Subcomplex.lift_ι _ (range_dgPointsMap_le G))
    (X.descends_reachedPoints (fun z : Z.obj => G.obj z) hG) (exists_edge_lift G)

/-- **Pullback of D-modules to a smooth local cover of the points preserves the totalisations of
the cosimplicial objects that it splits.** -/
theorem hasPreservedTotalization_dmodPullback_of_reached
    (V : CosimplicialObjectIn (Prestack.QCoh X.deRham : SSet.{u + 1}))
    (hV : IsFSplit (dmodPullback G) V) : HasPreservedTotalization (dmodPullback G) V := by
  have := quasicategory_dgAlgebra k
  have := quasicategory_tensor_NFin (DGAlgebra k)
  exact MarkedPair.hasPreservedTotalization_of_descends
    (isCoCartesianFamily_moduleFamilyProj k).1 (dgPointsMap_comp_baseAt G)
    (Prestack.whiskerLeft_underlyingPullback_family (deRhamMap G))
    _ _ (Subcomplex.lift_ι _ (range_dgPointsMap_le G))
    (X.descends_reachedPoints (fun z : Z.obj => G.obj z) hG) (exists_edge_lift G) V hV

end SatakeTheory.RankOne.DerivedGeometry.ClassicalPrestack

end
