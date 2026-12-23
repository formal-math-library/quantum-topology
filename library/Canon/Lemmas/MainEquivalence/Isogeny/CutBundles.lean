import Canon.LanglandsStatement.GlobalCut
import Canon.Lemmas.LanglandsSpectral.LS.GroupResidueDuality
import Canon.Lemmas.MainEquivalence.Isogeny.BundleMaps
import Canon.Lemmas.MainEquivalence.Isogeny.GlobalChains

/-!
# Lines at the cuts of a chain along a map of groups

The bundle on the curve at a cut of a chain maps to that of an induced chain, so a line on the stack
of bundles and its inverse image have the same values there.

## Main definitions

* `MainEquivalence.InducedGlobalBundles.cutLine`: the comparison of the values of the lines.

## Main results

* `MainEquivalence.InducedGlobalBundles.map_cutLine`: it commutes with maps of chains.
-/

noncomputable section

universe u w

open CategoryTheory MonoidalCategory AlgebraicGeometry ClassicalLanglands HopfAlgebra
  LanglandsStatement LanglandsSpectral SatakeTheory.Tori

namespace MainEquivalence

variable {k H₁ H₂ : Type u} [Field k] [CommRing H₁] [HopfAlgebra k H₁] [CommRing H₂]
  [HopfAlgebra k H₂] {φ : H₂ →ₐc[k] H₁}

section Restrict

variable {Y Y' U U' : Over (Spec (CommRingCat.of k))}
  {P : SchemeTorsor (hopfGroup k H₁) Y} {Q : SchemeTorsor (hopfGroup k H₁) Y'}
  {P' : SchemeTorsor (hopfGroup k H₂) Y} {Q' : SchemeTorsor (hopfGroup k H₂) Y'}

/-- Restrictions of maps of torsors commute with the maps along a map of groups. -/
theorem pullback_restrict (w : TorsorMapAlong φ P P') (v : TorsorMapAlong φ Q Q') {f : Y' ⟶ Y}
    (e : SchemeTorsor.MapOver f Q P) (e' : SchemeTorsor.MapOver f Q' P')
    (h : v.hom ≫ e'.hom = e.hom ≫ w.hom) {j : U ⟶ Y} {j' : U' ⟶ Y'} (fU : U' ⟶ U)
    (hU : fU ≫ j = j' ≫ f) :
    (v.pullback j').hom ≫ (e'.restrict fU hU).hom =
      (e.restrict fU hU).hom ≫ (w.pullback j).hom := by
  have hw : (w.pullback j).hom ≫ P'.pullbackFst j = P.pullbackFst j ≫ w.hom :=
    (w.pullback_hom_pullbackFst j).symm
  have hv : (v.pullback j').hom ≫ Q'.pullbackFst j' = Q.pullbackFst j' ≫ v.hom :=
    (v.pullback_hom_pullbackFst j').symm
  refine (P'.isPullback_pullbackFst j).hom_ext ?_ ?_
  · rw [Category.assoc, e'.restrict_hom_fst, reassoc_of% hv, h, Category.assoc, hw,
      e.restrict_hom_fst_assoc]
  · rw [Category.assoc, e'.restrict_hom_proj, ← Category.assoc, (v.pullback j').hom_proj,
      Category.assoc, (w.pullback j).hom_proj, e.restrict_hom_proj]

/-- The extension of a restriction is the restriction of the extension. -/
theorem mapAlong_restrict (w : TorsorMapAlong φ P P') (v : TorsorMapAlong φ Q Q') {f : Y' ⟶ Y}
    (e : SchemeTorsor.MapOver f Q P) {j : U ⟶ Y} {j' : U' ⟶ Y'} (fU : U' ⟶ U)
    (hU : fU ≫ j = j' ≫ f) :
    (mapAlong v w e).restrict fU hU =
      mapAlong (v.pullback j') (w.pullback j) (e.restrict fU hU) :=
  SchemeTorsor.MapOver.ext (hom_ext_along (v.pullback j')
    ((pullback_restrict w v e (mapAlong v w e) (hom_mapAlong v w e) fU hU).trans
      (hom_mapAlong (v.pullback j') (w.pullback j) (e.restrict fU hU)).symm))

/-- The extension of a composite with a map that extends another. -/
theorem mapAlong_compOver {Z : Over (Spec (CommRingCat.of k))} {R : SchemeTorsor (hopfGroup k H₁) Z}
    {R' : SchemeTorsor (hopfGroup k H₂) Z} (w : TorsorMapAlong φ P P') (v : TorsorMapAlong φ Q Q')
    (u : TorsorMapAlong φ R R') {f : Y' ⟶ Y} {g : Y ⟶ Z} {l : Y' ⟶ Z}
    (e : SchemeTorsor.MapOver f Q P) (r : SchemeTorsor.MapOver g P R)
    (r' : SchemeTorsor.MapOver g P' R') (h : r.hom ≫ u.hom = w.hom ≫ r'.hom) (hl : f ≫ g = l) :
    (mapAlong v w e).compOver r' hl = mapAlong v u (e.compOver r hl) :=
  SchemeTorsor.MapOver.ext (hom_ext_along v ((show v.hom ≫ (mapAlong v w e).hom ≫ r'.hom =
      (e.hom ≫ r.hom) ≫ u.hom by rw [hom_mapAlong_assoc, Category.assoc, h]).trans
    (hom_mapAlong v u (e.compOver r hl)).symm))

end Restrict

variable {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]

namespace InducedGlobalBundles

variable {A B : GlobalChain.{u, w} X (hopfGroup k H₁)} (T : InducedGlobalBundles φ A)
  (S : InducedGlobalBundles φ B)

/-- The map of the bundles on the curve at a cut. -/
def cutAlong (c : GlobalCut A.operation) :
    TorsorMapAlong φ (A.cutBundle c.1 c.2).torsor (T.chain.cutBundle c.1 c.2).torsor :=
  (T.along c.1).pullback (c.1.wholeCurve A.points c.2)

/-- The maps of induced bundles at the cuts extend those of the bundles. -/
theorem cutMap_map (f : GlobalChain.Hom A B) {D : GlobalCut A.operation}
    {c : GlobalCut B.operation} (h : D.1 ≤ c.1.lift f.operation) :
    GlobalChain.cutMap (T.map S f) h =
      bunMapAlong (T.cutAlong D) (S.cutAlong c) (GlobalChain.cutMap f h) :=
  congrArg (fun t => (⟨f.map, t⟩ : BunPoint.Hom (T.chain.cutBundle D.1 D.2)
      (S.chain.cutBundle c.1 c.2)))
    ((congrArg (fun t => SchemeTorsor.MapOver.restrict t (X ◁ testHom f.map)
      (GlobalChain.fromCurve_cutMap f h)) (mapAlong_compOver (T.along (c.1.lift f.operation))
        (S.along c.1) (T.along D.1) (f.torsor c.1) (A.restrict h) (T.restrict h)
          (T.restrict_along h) rfl)).trans
      (mapAlong_restrict (T.along D.1) (S.along c.1) ((f.torsor c.1).compOver (A.restrict h) rfl)
        (X ◁ testHom f.map) (GlobalChain.fromCurve_cutMap f h)))

variable [Algebra.FiniteType k H₂] {L₁ : StackLine (bunStack X (hopfGroup k H₁))}
  {L₂ : StackLine (bunStack X (hopfGroup k H₂))}
  (i : StackLine.Iso L₁ (L₂.pullback (bunHopfMap X φ)))

/-- The value of the first line at a cut, as that of the second at the induced bundle. -/
def cutLine (c : GlobalCut A.operation) :
    bunLine L₁ (A.cutBundle c.1 c.2) ≃ₗ[A.algebra] bunLine L₂ (T.chain.cutBundle c.1 c.2) :=
  lineAlong i (T.cutAlong c)

/-- It commutes with maps of chains. -/
theorem map_cutLine (f : GlobalChain.Hom A B) {D : GlobalCut A.operation}
    {c : GlobalCut B.operation} (h : D.1 ≤ c.1.lift f.operation)
    (x : bunLine L₁ (A.cutBundle D.1 D.2)) :
    L₂.map (GlobalChain.cutMap (T.map S f) h) (T.cutLine i D x) =
      S.cutLine i c (L₁.map (GlobalChain.cutMap f h) x) :=
  (congrArg (fun t => L₂.map t (T.cutLine i D x)) (cutMap_map T S f h)).trans
    (map_lineAlong i (T.cutAlong D) (S.cutAlong c) (GlobalChain.cutMap f h) x)

end InducedGlobalBundles

end MainEquivalence
