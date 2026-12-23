import Canon.Lemmas.DerivedGeometry.EtaleLift.CellCriterion
import Canon.Lemmas.DerivedGeometry.EtaleLift.FlatComposition
import Canon.Lemmas.DerivedGeometry.FlatDescent.CopowerHomology
import Canon.Lemmas.DerivedGeometry.QuasiSmooth.Tangent.Compatibility
import Canon.Lemmas.InfinityCat.FreeLinear.CoCartesianLift
import Canon.Lemmas.InfinityCat.MonoidNerveEdges
import Canon.Lemmas.MainEquivalence.EtaleSections.NullTests

/-!
# Étale maps of dg algebras from injective transport

A left fibration over points of dg algebras whose transports along nil-thickenings are injective is
étale: an edge from a point to its universal lift lies over a flat map that is étale on `H₀`, if the
map is of finite presentation there.

## Main results

* `MainEquivalence.isFlatMap_and_etale_of_isTransportInjective`
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Simplicial Opposite
open SimplicialCategory SSet InfinityCat CoherentNerve CommDGAlgCat DerivedGeometry

noncomputable section

namespace MainEquivalence

/-- The arrow of the object under a vertex given by an edge is the edge. -/
theorem ihomEdge_toArrowsUnder_ofEdge {S H : SSet.{u}} {f : H ⟶ S} {s : S _⦋0⦌} {d : H _⦋0⦌}
    (e : Edge s (f.app _ d)) :
    ihomEdge ((underObjects.toArrowsUnder f s ≫ underArrow s).app _ (underObjects.ofEdge e)) =
      e.edge := by
  have h : underObjects.toArrowsUnder f s ≫ underArrow s = Limits.pullback.fst _ _ := by
    rw [underObjects.toArrowsUnder, underObjects.mk, Limits.pullback.lift_fst,
      underObjects.homotopy, ← Category.assoc, comp_lift, lift_fst, lift_snd, lift_fst_snd,
      Category.id_comp, curry_uncurry, Category.id_comp]
  rw [h, ihomEdge_app, ← SSet.yonedaEquiv.apply_symm_apply e.edge]
  refine congrArg SSet.yonedaEquiv ?_
  have h' := congrArg (lift (stdSimplex.isTerminalObj₀.from Δ[1]) (𝟙 Δ[1]) ≫ ·)
    (underObjects.homotopy_const_ofEdge e Δ[0])
  simp only [underObjects.homotopy, lift_snd_assoc, Category.id_comp] at h'
  rw [← h', uncurry_natural_left, ← Category.assoc, ← Category.assoc, comp_lift, lift_fst, lift_snd,
    lift_whiskerLeft, comp_const]

/-- The arrow of a strict arrow is its edge. -/
theorem ihomEdge_strictArrows {C : Type (u + 1)} [Category.{u} C] [SimplicialCategory C]
    (a : Arrow C) : ihomEdge ((strictArrows C).app (op ⦋0⦌) (ComposableArrows.mk₀ a)) =
      (ofNerve C).app (op ⦋1⦌) (ComposableArrows.mk₁ a.hom) := by
  refine (ihomEdge_app _ _).trans ?_
  rw [strictArrows, uncurry_curry, ← Category.assoc, SSet.yonedaEquiv_comp]
  refine congrArg ((ofNerve C).app (op ⦋1⦌)) (ComposableArrows.ext₁ rfl rfl ?_)
  refine Eq.trans (?_ : _ = a.hom) ((Category.id_comp _).trans (Category.comp_id _)).symm
  exact Category.comp_id a.hom

variable {k : Type u} [CommRing k] [Algebra ℚ k] {S H : SSet.{u + 1}} {q : S ⟶ DGAlgebra k}
  (hq : leftFibrations q) {f : H ⟶ S} (hf : leftFibrations f)
  (hinj : ∀ ⦃A B : SemifreeObj k⦄ (p : A.1 ⟶ B.1) (a : S _⦋1⦌), q.app _ a = (algebraEdge p).edge →
    Function.Surjective (mapZeroHomology p) → (∀ x, mapZeroHomology p x = 0 → IsNilpotent x) →
    IsTransportInjective f a)

include hq hf hinj in
/-- **A left fibration with injective transports along nil-thickenings is étale.** -/
theorem isFlatMap_and_etale_of_isTransportInjective {R C : SemifreeObj k} {φ : R.1 ⟶ C.1}
    {s : S _⦋0⦌} {d : H _⦋0⦌} {e : Edge s (f.app _ d)}
    (hc : IsStronglyInitial (underObjects.ofEdge e)) (he : q.app _ e.edge = (algebraEdge φ).edge)
    (hfp : (mapZeroHomology φ).toRingHom.FinitePresentation) :
    IsFlatMap φ ∧ (mapZeroHomology φ).toRingHom.Etale := by
  have : Quasicategory (SimplicialNerve (SemifreeObj k)) := quasicategory_dgAlgebra k
  have := hq.innerFibration
  have : Quasicategory (DGAlgebra k) := quasicategory_dgAlgebra k
  have : Quasicategory S := quasicategory_of_innerFibration q
  have hs : q.app _ s = (ofNerve (SemifreeObj k)).app (op ⦋0⦌) (ComposableArrows.mk₀ R) := by
    rw [← e.src_eq, δ_naturality_apply, he]
    exact (algebraEdge φ).src_eq
  obtain ⟨L, hL, hL'⟩ := exists_strictUnder hq hs
  obtain ⟨E, w, rfl, -, hw, hwi⟩ := CellExtension.exists_semifree_factorization φ
  have hcX : (underObjects.toArrowsUnder f s ≫ underArrow s ≫ (ihom Δ[1]).map q).app _
      (underObjects.ofEdge e) = (strictArrows (SemifreeObj k)).app (op ⦋0⦌)
        (ComposableArrows.mk₀ ((underToArrow R).obj (Under.mk (homOfMap (E.incl ≫ w) : R ⟶ C)))) :=
    ihomEdge_injective ((ihomEdge_map_app q _).trans ((congrArg (q.app _)
      (ihomEdge_toArrowsUnder_ofEdge e)).trans (he.trans (ihomEdge_strictArrows
        (Arrow.mk (homOfMap (E.incl ≫ w) : R ⟶ C))).symm)))
  obtain ⟨c', hc', hcL⟩ := exists_isStronglyInitial_strictUnder hq hf hL hL' hc
    (X := Under.mk (homOfMap E.incl : R ⟶ E.semifreeTotal)) hcX
    (Under.homMk (homOfMap w) (homOfMap_comp _ _).symm) hwi
  obtain ⟨GA⟩ := FreeGenerators.nonempty_of_isSemifree (E.isSemifree_total R.2)
  have hbij : Function.Bijective (mapZeroHomology w) := by
    rw [mapZeroHomology_eq_zeroHomologyMap]
    exact bijective_zeroHomologyMap_of_isHomologyBijective hw
  let i := RingEquiv.ofBijective (mapZeroHomology w).toRingHom hbij
  have hi : (mapZeroHomology (E.incl ≫ w)).toRingHom =
      i.toRingHom.comp (mapZeroHomology E.incl).toRingHom :=
    RingHom.ext (mapZeroHomology_comp_apply E.incl w)
  have hi' : (mapZeroHomology E.incl).toRingHom =
      i.symm.toRingHom.comp (mapZeroHomology (E.incl ≫ w)).toRingHom := by
    rw [hi]
    exact RingHom.ext fun x => (i.symm_apply_apply _).symm
  obtain ⟨hflat, het⟩ := (E.isFlatMap_and_etale_iff_nullTests GA R.2
    (hi' ▸ RingHom.finitePresentation_respectsIso.1 _ i.symm hfp)).2 fun j =>
      nullTests_of_isTransportInjective E (fun _ => GA.classZero_of_ne) GA.classZero_d hf hL' hc'
        hcL (fun X Y π p hπ hs hn => hinj p _ ((ConcreteCategory.congr_hom (NatTrans.congr_app hL
          (op ⦋1⦌)) (nerve.edgeMk π).edge).trans (congrArg ((ofNerve _).app (op ⦋1⦌))
            ((CategoryTheory.nerveMap_app_mk₁ (Under.forget R) π).trans
              (congrArg ComposableArrows.mk₁ hπ)))) hs hn) (Int.natCast_nonneg j)
  exact ⟨hflat.comp (isFlatMap_of_isHomologyBijective hw),
    hi ▸ RingHom.Etale.respectsIso.1 _ i het⟩

end MainEquivalence
