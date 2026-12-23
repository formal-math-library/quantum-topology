import Canon.Lemmas.LanglandsTheory.UnitAssociative.Proofs.UnitImageValues
import Canon.Lemmas.MainEquivalence.Isogeny.Proofs.RestrictedColours
import Canon.Lemmas.MainEquivalence.Isogeny.Proofs.RestrictedValues

/-!
# Satake functors for restricted representations

Let `r : W ⟶ W'` be a map of prestacks and `η` a map from trivial torsors to `W`.  The sheaf of a
representation on a power of `W'`, for `η` followed by `r`, pulls back to a sheaf of the same
representation on the power of `W`: a frame of a point of the one power is a frame of its image in
the other, with the same scalars.  So restriction along `r` followed by a Satake functor for `η` has
the values of a Satake functor at the trivial representations.

## Main definitions

* `MainEquivalence.mapFrame f e`: the image of a frame along a map of prestacks.

## Main results

* `MainEquivalence.isRepresentationSheaf_underlyingPullback`: the sheaf of a representation, pulled
  back along any map.
* `SatakeTheory.MainEquivalence.hasUnitValues_restriction`: a Satake functor after restriction.
-/

universe u

open CategoryTheory AlgebraicGeometry Simplicial Opposite InfinityCat DerivedGeometry
  LanglandsStatement LanglandsTheory SSet
open DerivedGeometry.Prestack (dgPoints dgPointsMap sectionMap underlyingPullback)

noncomputable section

namespace MainEquivalence

/-- The images of an edge in a nerve along equal maps, between given objects. -/
theorem eqToHom_homEquiv_map {S S' : SSet.{u + 1}} {D : Type (u + 1)} [Category.{u} D] {g : S ⟶ S'}
    {p : S ⟶ nerve D} {p' : S' ⟶ nerve D} (h : g ≫ p' = p) {s t : S _⦋0⦌} (e : SSet.Edge s t)
    {A B C : D} (i : A ⟶ B) (h₀ : B = (p.app (op ⦋0⦌) s).obj 0) (h₁ : (p.app (op ⦋0⦌) t).obj 0 = C)
    (h₀' : B = (p'.app (op ⦋0⦌) (g.app (op ⦋0⦌) s)).obj 0)
    (h₁' : (p'.app (op ⦋0⦌) (g.app (op ⦋0⦌) t)).obj 0 = C) :
    i ≫ eqToHom h₀' ≫ nerve.homEquiv ((e.map g).map p') ≫ eqToHom h₁' =
      i ≫ eqToHom h₀ ≫ nerve.homEquiv (e.map p) ≫ eqToHom h₁ := by
  subst h
  rfl

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H] {n : ℕ}

section Pullback

variable {Y Y' : Prestack k} (f : Y ⟶ Y') {η : powerClassifying k H n ⟶ Y.obj}

/-- The image of a frame along a map of prestacks. -/
def mapFrame {y : (dgPoints Y : SSet.{u + 1}) _⦋0⦌} (e : TorsorFrame η y) :
    TorsorFrame (η ≫ f.hom) ((dgPointsMap f).app _ y) :=
  ⟨e.torsor, e.edge.map f.hom.left⟩

variable {f}

/-- It gives the same map to the components. -/
theorem toComponents_mapFrame {y : (dgPoints Y : SSet.{u + 1}) _⦋0⦌} (e : TorsorFrame η y) :
    (mapFrame f e).toComponents = e.toComponents := by
  have h : f.hom.left ≫ Y'.proj ≫ animatedAlgebras.piZero k = Y.proj ≫ animatedAlgebras.piZero k :=
    (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) (Over.w f.hom))
  exact eqToHom_homEquiv_map h e.edge _ _ _ _ _

variable [Algebra ℚ k]

/-- It has the same scalars. -/
theorem isScalars_mapFrame {y : (dgPoints Y : SSet.{u + 1}) _⦋0⦌} {M : SemifreeTuple k}
    {E₁ : (Prestack.QCoh Y : SSet.{u + 1}) _⦋0⦌} {E : (Prestack.QCoh Y' : SSet.{u + 1}) _⦋0⦌}
    {e : TorsorFrame η y} {hM : tupleOf ((sectionMap Y E₁).app _ y) = M}
    (hM' : tupleOf ((sectionMap Y' E).app _ ((dgPointsMap f).app _ y)) = M)
    {c : e.torsor.base →ₐ[k] ((tensorForms M.alg.1).obj (op ⦋0⦌)).zeroHomology}
    (h : e.IsScalars hM c) : (mapFrame f e).IsScalars hM' c := by
  intro r
  have hr := congrArg (fun z => z.hom r) (toComponents_mapFrame (f := f) e)
  obtain ⟨⟨a, ha, hca⟩, hb⟩ := h r
  exact ⟨⟨a, ha.trans hr.symm, hca⟩, fun a ha => hb a (ha.trans hr)⟩

/-- **The sheaf of a representation, pulled back along a map of prestacks.** -/
theorem isRepresentationSheaf_underlyingPullback {V : PowerRepresentation k H n}
    {E : (Prestack.QCoh Y' : SSet.{u + 1}) _⦋0⦌} (h : IsRepresentationSheaf (η ≫ f.hom) V E) :
    IsRepresentationSheaf η V ((underlyingPullback f).app _ E) := by
  have hS : sectionMap Y ((underlyingPullback f).app _ E) = dgPointsMap f ≫ sectionMap Y' E :=
    SatakeTheory.sectionMap_pullback f E
  have hy {d : SimplexCategoryᵒᵖ} (y : (dgPoints Y : SSet.{u + 1}).obj d) :
      (sectionMap Y ((underlyingPullback f).app _ E)).app _ y =
        (sectionMap Y' E).app _ ((dgPointsMap f).app _ y) := by
    rw [hS, NatTrans.comp_app, ConcreteCategory.comp_apply]
  obtain ⟨Φ, hΦ, hfree, hframe, hedge⟩ := LanglandsTheory.isRepresentationSheaf_iff.1 h
  have hedge' (ε : (dgPoints Y' : SSet.{u + 1}) _⦋1⦌) (y y' : (dgPoints Y' : SSet.{u + 1}) _⦋0⦌)
      (h₁ : (dgPoints Y' : SSet.{u + 1}).δ 1 ε = y) (h₀ : (dgPoints Y' : SSet.{u + 1}).δ 0 ε = y')
      (S : (moduleFamily k) _⦋1⦌) (hS : S = (sectionMap Y' E).app _ ε) (M M' : SemifreeTuple k)
      (hM₀ : tupleOf ((moduleFamily k).δ 1 S) = M) (hM₀' : tupleOf ((moduleFamily k).δ 0 S) = M')
      (g : M.level (op ⦋0⦌) ⟶ M'.level (op ⦋0⦌)) (hg : moduleEdgeMap S ≍ g)
      (hM : tupleOf ((sectionMap Y' E).app _ y) = M)
      (hM' : tupleOf ((sectionMap Y' E).app _ y') = M')
      (i : Fin M.index.card) (j : Fin M'.index.card) (hij : g.indexHom i = some j)
      (o : PowerTorsor k H n)
      (e : SSet.Edge ((η ≫ f.hom).left.app _ (ComposableArrows.mk₀ o)) y.1.1)
      (e' : SSet.Edge ((η ≫ f.hom).left.app _ (ComposableArrows.mk₀ o)) y'.1.1)
      (s : Nonempty (SSet.Edge.CompStruct e (SSet.Edge.mk ε.1.1 (congrArg (·.1.1) h₁)
        (congrArg (·.1.1) h₀)) e')) (v : V.carrier) (x : (levelModule M i).cycles 0)
      (x' : (levelModule M' j).cycles 0) (hx : QuotientAddGroup.mk x = Φ _ M hM i ⟨o, e⟩ v)
      (hx' : QuotientAddGroup.mk x' = Φ _ M' hM' j ⟨o, e'⟩ v) :
      (g.maps j).single i 0 x.1 x.2.1 - x'.1 ∈ (levelModule M' j).boundaries 0 := by
    subst h₁ h₀ hS hM₀ hM₀'
    obtain rfl := eq_of_heq hg
    exact hedge ε hM hM' i j hij o e e' s v x x' hx hx'
  refine LanglandsTheory.isRepresentationSheaf_iff.2
    ⟨fun y M hM j e => Φ _ M ((congrArg tupleOf (hy y)).symm.trans hM) j (mapFrame f e),
    fun y M hM j e => hΦ _ M _ j (mapFrame f e), fun y M hM j e => hfree _ M _ j (mapFrame f e),
    ?_, ?_⟩
  · rintro y M hM j e e' m ⟨s⟩ c hc v
    exact hframe _ M _ j (mapFrame f e) (mapFrame f e') m ⟨s.map f.hom.left⟩ c
      (isScalars_mapFrame _ hc) v
  · intro ε S M M' g hM hM' i j hij o e e' ⟨s⟩ v x x' hx hx'
    exact hedge' ((dgPointsMap f).app _ ε) _ _ (δ_naturality_apply (dgPointsMap f) 1 ε).symm
      (δ_naturality_apply (dgPointsMap f) 0 ε).symm S (hy ε) M M' rfl rfl g HEq.rfl _ _ i j hij o
      (e.map f.hom.left) (e'.map f.hom.left) ⟨s.map f.hom.left⟩ v x x' hx hx'

end Pullback

variable {W W' : Prestack k} (η : classifyingPoints k H ⟶ W.obj) (r : W ⟶ W')

variable (n) in
/-- The power of a composite. -/
theorem powerClassifyingMap_comp : powerClassifyingMap (η ≫ r.hom) n =
    powerClassifyingMap η n ≫ (powerMap r n).hom :=
  powerEval_hom_ext fun i => by
    rw [powerClassifyingMap_powerEval, Category.assoc, powerMap_powerEval, ← Category.assoc,
      ← Category.assoc, powerClassifyingMap_powerEval]

variable {η r} [CharZero k] {X : Over (Spec (CommRingCat.of k))}
  {V : PowerRepresentation k H (n + 1)}

/-- **The object given by a representation restricts along any map of prestacks.** -/
theorem isGivenByRepresentation_map {F : (representationFamily X W' : SSet.{u + 1}) _⦋0⦌}
    (hF : IsGivenByRepresentation X (η ≫ r.hom) n V F) :
    IsGivenByRepresentation X η n V ((representationRestriction X r).app _ F) := by
  obtain ⟨h, E, hE, e⟩ := hF
  rw [powerClassifyingMap_comp] at hE
  refine ⟨h, (underlyingPullback (powerMap r (n + 1))).app _ E,
    isRepresentationSheaf_underlyingPullback hE, ?_⟩
  obtain ⟨σ, s, hs⟩ := F
  obtain rfl : σ = wholeVertex n := h
  have e₁ := CatTransfer.areNaturallyEquivalentOver_comp_left (restrictedPoints X r n) e
  have eL : 𝟙 _ ≫ restrictedPoints X r n ≫ s = restrictedPoints X r n ≫ 𝟙 _ ≫ s := by
    rw [Category.id_comp, Category.id_comp]
  have eR : markedEvaluation X W n ≫
        sectionMap _ ((underlyingPullback (powerMap r (n + 1))).app _ E) =
      restrictedPoints X r n ≫ markedEvaluation X W' n ≫ sectionMap _ E := by
    rw [SatakeTheory.sectionMap_pullback, ← Category.assoc, ← restrictedPoints_markedEvaluation,
      Category.assoc]
  exact (congrArg₂ (AreNaturallyEquivalentOver (moduleFamilyProj k)) eL eR).mpr e₁

end MainEquivalence

namespace SatakeTheory.MainEquivalence

open _root_.MainEquivalence

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [Algebra.FiniteType k H]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {Hd : Type u} [CommRing Hd] [HopfAlgebra k Hd]
  {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  {P : HopfAlgebra.BorelTorus k H Λ} {Pd : HopfAlgebra.BorelTorus k Hd (Module.Dual ℤ Λ)}
  {W W' : Prestack k} {η : classifyingPoints k Hd ⟶ W.obj}
  {S : representationFamily X W ⟶ (automorphicFamily k H X : SSet.{u + 1})}

/-- **A Satake functor after restriction of representations** still has its values at the trivial
ones. -/
theorem hasUnitValues_restriction (hS : IsSatakeMap P Pd η S) (r : W ⟶ W') :
    UnitAssociative.HasUnitValues P (representationRestriction X r ≫ S) :=
  have h := isGivenByRepresentation_map (isGivenByRepresentation_unitRepresentations X (η ≫ r.hom) 0
    (PowerRepresentation.ofComodule (FDComod.trivialRep (k := k) (A := Hd) k))
    (Module.finrank_self k) fun _ _ => rfl)
  ⟨preservesValuesAndColimits_comp (preservesValuesAndColimits_representationRestriction X r) hS.1,
    hS.2.2.1 0 _ _ h, hS.2.2.2.2.1 _ _ (Module.finrank_self k) (fun _ => rfl) h⟩

omit [IsAlgClosed k] in
/-- Restriction of representations keeps the crystals on tuples. -/
theorem isIdentityOnTuples_representationRestriction (hS : IsIdentityOnTuples S) (r : W ⟶ W') :
    IsIdentityOnTuples (representationRestriction X r ≫ S) := by
  refine Eq.trans ?_ ((congrArg (· ≫ S ≫ (automorphicFamily k H X).ι)
    (representationPullback_restriction X r)).trans hS)
  simp only [Category.assoc]

end SatakeTheory.MainEquivalence

end
