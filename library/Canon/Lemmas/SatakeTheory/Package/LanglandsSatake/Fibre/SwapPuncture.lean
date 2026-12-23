import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Fibre.CoprimePair
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Fibre.FamilyOpenChart
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Fibre.SwapSquares

/-!
# The family of pairs over the parameters where its roots differ

Over parameters where `s` is a unit let the coprime part cover the support of a complex `A` which
is there `q^!` of the direct image by `e` of a complex `X` on pairs invariant under the jets of the
second factor.  Then the direct image of `A` to the pairs is, over these parameters, the direct
image from the pairs at coprime roots of the inverse image of the direct image of the inverse image
of `X` along the jets.

## Main results

* `LanglandsSatake.nonempty_pull_familyRootPair_coprime_iso`
-/

noncomputable section

universe w u

open CategoryTheory Limits AlgebraicGeometry LanglandsStatement Polynomial ClassicalLanglands
  DerivedGeometry ClassicalLanglands.ProperComparison
  SatakePackage.ClassicalLanglands.ProperComparison

namespace SatakePackage.LanglandsSatake

open _root_.LanglandsSatake

open SatakePackage

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] (ρ : MatrixRealisation k H)

omit [HopfAlgebra k H] [CommRing H] in
/-- Three composites of varieties agree when their maps of schemes over the field do. -/
private theorem comp_comp_eq_of_hom {Y Z W Y' Z' V : SmoothVariety k}
    {Y₀ Z₀ W₀ Y₀' Z₀' V₀ : Over (Spec (CommRingCat.of k))} (hY : Y.obj = Y₀) (hZ : Z.obj = Z₀)
    (hW : W.obj = W₀) (hY' : Y'.obj = Y₀') (hZ' : Z'.obj = Z₀') (hV : V.obj = V₀)
    (f : Y ⟶ Z) (g : Z ⟶ W) (h : W ⟶ V) (f' : Y ⟶ Y') (g' : Y' ⟶ Z') (h' : Z' ⟶ V)
    {a : Y₀ ⟶ Z₀} {b : Z₀ ⟶ W₀} {c : W₀ ⟶ V₀} {a' : Y₀ ⟶ Y₀'} {b' : Y₀' ⟶ Z₀'}
    {c' : Z₀' ⟶ V₀} (ha : HEq f.hom a) (hb : HEq g.hom b) (hc : HEq h.hom c)
    (ha' : HEq f'.hom a') (hb' : HEq g'.hom b') (hc' : HEq h'.hom c')
    (e : a ≫ b ≫ c = (a' ≫ b') ≫ c') : f ≫ g ≫ h = (f' ≫ g') ≫ h' := by
  subst hY hZ hW hY' hZ' hV ha hb hc ha' hb' hc'
  exact ObjectProperty.hom_ext _ e

omit [HopfAlgebra k H] [CommRing H] in
/-- Two composites of varieties agree when their maps of schemes over the field do. -/
private theorem comp_eq_comp_comp_of_hom {Y Z Y' Z' V : SmoothVariety k}
    {Y₀ Z₀ Y₀' Z₀' V₀ : Over (Spec (CommRingCat.of k))} (hY : Y.obj = Y₀) (hZ : Z.obj = Z₀)
    (hY' : Y'.obj = Y₀') (hZ' : Z'.obj = Z₀') (hV : V.obj = V₀)
    (f : Y ⟶ Z) (g : Z ⟶ V) (f' : Y ⟶ Y') (g' : Y' ⟶ Z') (h' : Z' ⟶ V)
    {a : Y₀ ⟶ Z₀} {b : Z₀ ⟶ V₀} {a' : Y₀ ⟶ Y₀'} {b' : Y₀' ⟶ Z₀'} {c' : Z₀' ⟶ V₀}
    (ha : HEq f.hom a) (hb : HEq g.hom b) (ha' : HEq f'.hom a') (hb' : HEq g'.hom b')
    (hc' : HEq h'.hom c') (e : a ≫ b = a' ≫ b' ≫ c') : f ≫ g = f' ≫ g' ≫ h' := by
  subst hY hZ hY' hZ' hV ha hb ha' hb' hc'
  exact ObjectProperty.hom_ext _ e

/-- A product with a jet forgets it. -/
abbrev forgetJets (N a : ℕ) [Algebra.Smooth k (JetAlgebra k H (2 * a))] :
    prodVariety (prodVariety (ambientVariety ρ N) (jetVariety k H a)) (ambientVariety ρ a) ⟶
      prodVariety (ambientVariety ρ N) (ambientVariety ρ a) :=
  prodVarietyMap (prodVarietyFst _ _) _

variable {R R' : Type u} [CommRing R] [Algebra k R] [CommRing R'] [Algebra k R']
  [Algebra.Smooth k R] [Algebra.Smooth k R'] [Nontrivial R] [Nontrivial R'] {N a : ℕ}
  [Algebra.Smooth k (JetAlgebra k H (2 * a))] (φ : R →ₐ[k] R') (s : R) (hs : IsUnit (φ s))
  {r q : R'[X]} (hq : IsRootMultiplier N a (φ s) r q)
  (hf : (rootPolynomial s a).Monic) (hfa : (rootPolynomial s a).natDegree = a)

/-- The maps of the punctured family. -/
abbrev familyChange (X : SmoothVariety k) :
    prodVariety X (parameterVariety k R') ⟶ prodVariety X (parameterVariety k R) :=
  ObjectProperty.homMk (parameterChange φ X.obj)

/-- The pairs at coprime roots, as a map of varieties. -/
abbrev coprimeInclusionMap :
    prodVariety (prodVariety (ambientVariety ρ N) (ambientVariety ρ a)) (parameterVariety k R') ⟶
      familySources (R := R') ρ (N + a) (N + a) :=
  ObjectProperty.homMk (coprimeInclusion ρ rfl hs r q hq)

/-- The part of the family at coprime roots, as a map of varieties. -/
abbrev coprimeTorsorMap :
    prodVariety (prodVariety (prodVariety (ambientVariety ρ N) (jetVariety k H a))
      (ambientVariety ρ a)) (parameterVariety k R') ⟶ familyGraphs (R := R') ρ a (N + a) :=
  ObjectProperty.homMk (coprimeTorsor ρ rfl hs hq)

variable (N a) in
/-- The shear at coprime roots, as an automorphism of varieties. -/
abbrev coprimeShearIso :
    prodVariety (prodVariety (prodVariety (ambientVariety ρ N) (jetVariety k H a))
      (ambientVariety ρ a)) (parameterVariety k R') ≅
    prodVariety (prodVariety (prodVariety (ambientVariety ρ N) (jetVariety k H a))
      (ambientVariety ρ a)) (parameterVariety k R') where
  hom := prodVarietyMap (jetShear ρ (prodVarietySnd _ (jetVariety k H a))).hom _
  inv := prodVarietyMap (jetShear ρ (prodVarietySnd _ (jetVariety k H a))).inv _
  hom_inv_id := ObjectProperty.hom_ext _ ((prod.map_map _ _ _ _).trans (by
    rw [← ObjectProperty.FullSubcategory.comp_hom, Iso.hom_inv_id, Category.comp_id]
    exact prod.map_id_id))
  inv_hom_id := ObjectProperty.hom_ext _ ((prod.map_map _ _ _ _).trans (by
    rw [← ObjectProperty.FullSubcategory.comp_hom, Iso.inv_hom_id, Category.comp_id]
    exact prod.map_id_id))

omit [CommRing H] [HopfAlgebra k H] [Nontrivial R] [Nontrivial R'] in
/-- A map of varieties and a change of the parameters, read on the varieties. -/
private theorem prodVarietyMap_familyChange_fst {Y Z : SmoothVariety k} (f : Y ⟶ Z) :
    (prodVarietyMap f (parameterVariety k R') ≫ familyChange φ Z) ≫
      prodVarietyFst Z (parameterVariety k R) = prodVarietyFst Y (parameterVariety k R') ≫ f :=
  ObjectProperty.hom_ext _ (show (prod.map f.hom (𝟙 (baseOver k R')) ≫ parameterChange φ Z.obj) ≫
      prod.fst = prod.fst ≫ f.hom by
    rw [Category.assoc, parameterChange, prod.map_fst, Category.comp_id, prod.map_fst])

/-- A statement on a monic polynomial of a given degree, for an equal polynomial. -/
private theorem forall_monic_congr {A : Type*} [CommRing A] {d : ℕ}
    (S : ∀ h : A[X], h.Monic → h.natDegree = d → Prop) {h₀ h : A[X]} {hm₀ : h₀.Monic}
    {hd₀ : h₀.natDegree = d} (h₁ : S h₀ hm₀ hd₀) (e : h₀ = h) (hm : h.Monic)
    (hd : h.natDegree = d) : S h hm hd := by
  subst e
  exact h₁

omit [CommRing H] [HopfAlgebra k H] [Nontrivial R] [Nontrivial R'] in
/-- A change of the parameters is cartesian over maps of varieties over them. -/
private theorem isPullback_familyChange {Y Z : SmoothVariety k}
    {Y₀ Z₀ : Over (Spec (CommRingCat.of k))} (hY : Y.obj = Y₀) (hZ : Z.obj = Z₀)
    {f : prodVariety Y (parameterVariety k R) ⟶ prodVariety Z (parameterVariety k R)}
    {f' : prodVariety Y (parameterVariety k R') ⟶ prodVariety Z (parameterVariety k R')}
    {e : Y₀ ⨯ baseOver k R ⟶ Z₀ ⨯ baseOver k R} {e' : Y₀ ⨯ baseOver k R' ⟶ Z₀ ⨯ baseOver k R'}
    (hf : HEq f.hom e) (hf' : HEq f'.hom e') (he : e ≫ prod.snd = prod.snd)
    (he' : e' ≫ prod.snd = prod.snd) (h : parameterChange φ Y₀ ≫ e = e' ≫ parameterChange φ Z₀) :
    IsPullback (toSchemeHom (familyChange φ Y)) (toSchemeHom f') (toSchemeHom f)
      (toSchemeHom (familyChange φ Z)) := by
  subst hY hZ hf hf'
  exact isPullback_parameterChange φ he he' h

variable [IsAlgClosed k] [CharZero k]
  [∀ X : Over (Spec (CommRingCat.of k)),
    HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf X))]
  (P : HolonomicPreservation.{w} k) (I : HolonomicInputs P)
  {off : (prodVariety (ambientVariety ρ N) (ambientVariety ρ a)).obj.left.Opens}
  {X₀ : Hol.{w} (prodVariety (ambientVariety ρ N) (ambientVariety ρ a))}
  (hX : I.operations.vanishesOn _ off X₀) {D : (familyGraphs (R := R) ρ a (N + a)).obj.left.Opens}
  {A : Hol.{w} (familyGraphs (R := R) ρ a (N + a))}
  (α : A ⟶ (P.holPull (familyQMap ρ a (N + a) (rootPolynomial s a) hf hfa)).obj
    ((P.holPush (familyEMap ρ hf hfa (rfl : N + a = N + a) (X ^ N) (monic_X_pow N)
      (natDegree_X_pow N))).obj ((P.holPull (prodVarietyFst _ _)).obj X₀)))
  (hA : I.operations.vanishesOn _ D A)
  (hα : ∀ x : point (k := k) ⟶ familyGraphs (R := R) ρ a (N + a), pointImage x ∉ D →
    IsIso ((P.holPull x).map α))
  (hoff : ∀ x : point (k := k) ⟶ _,
    pointImage (x ≫ coprimeTorsorMap ρ φ s hs hq ≫ familyChange φ _) ∈ D →
      pointImage (x ≫ prodVarietyFst _ _ ≫ forgetJets ρ N a) ∈ off)
  (hcover : ∀ o, toSchemeHom (familyChange φ (prodVariety (graphVariety ρ a (N + a))
      (ambientVariety ρ a))) o ∈ D ∨
    o ∈ Set.range (toSchemeHom (coprimeTorsorMap ρ φ s hs hq)))
  (hjet : Nonempty ((P.holPull (ObjectProperty.homMk
      (prod.map (𝟙 (ambientVariety ρ N).obj) (jetActMap ρ a).hom) :
        prodVariety (ambientVariety ρ N) (prodVariety (jetVariety k H a) (ambientVariety ρ a)) ⟶
          prodVariety (ambientVariety ρ N) (ambientVariety ρ a))).obj X₀ ≅
    (P.holPull (ObjectProperty.homMk (prod.map (𝟙 (ambientVariety ρ N).obj)
      (prodVarietySnd (jetVariety k H a) (ambientVariety ρ a)).hom) :
        prodVariety (ambientVariety ρ N) (prodVariety (jetVariety k H a) (ambientVariety ρ a)) ⟶
          prodVariety (ambientVariety ρ N) (ambientVariety ρ a))).obj X₀))

include I hjet in
omit [Nontrivial R'] in
/-- A module invariant under the jets of the second factor is fixed by the shear. -/
theorem nonempty_pull_coprimeShearIso_inv_iso :
    Nonempty ((P.holPull ((coprimeShearIso ρ (R' := R') N a).inv ≫ prodVarietyFst _ _ ≫
        forgetJets ρ N a)).obj X₀ ≅
      (P.holPull (prodVarietyFst _ (parameterVariety k R') ≫ forgetJets ρ N a)).obj X₀) := by
  let g : prodVariety (prodVariety (prodVariety (ambientVariety ρ N) (jetVariety k H a))
      (ambientVariety ρ a)) (parameterVariety k R') ⟶
      prodVariety (ambientVariety ρ N) (prodVariety (jetVariety k H a) (ambientVariety ρ a)) :=
    ObjectProperty.homMk (prod.lift (prod.fst ≫ prod.fst ≫ prod.fst)
      (prod.fst ≫ prod.map (prod.snd : ρ.latticeAmbient N k ⨯ affineJetScheme k H (2 * a) ⟶ _)
        (𝟙 _)))
  refine nonempty_pull_inv_iso I.operations (coprimeShearIso ρ (R' := R') N a) _ g ?_ ?_ hjet
  · exact ObjectProperty.hom_ext _
      (FrameRows.map_shear_point (ρ := ρ) (a := a) (prod.snd :
        ρ.latticeAmbient N k ⨯ affineJetScheme k H (2 * a) ⟶ _) prod.fst)
  · exact ObjectProperty.hom_ext _
      (FrameRows.map_point (ρ := ρ) (a := a) (prod.snd :
        ρ.latticeAmbient N k ⨯ affineJetScheme k H (2 * a) ⟶ _) prod.fst)

include I hX hA hα hoff hcover hjet in
/-- **The family of pairs where its roots differ.** -/
theorem nonempty_pull_familyRootPair_coprime_iso [IsOpenImmersion (baseMap k φ).left] :
    Nonempty ((P.holPull (X := familySources (R := R') ρ (N + a) (N + a))
        (Y := familySources (R := R) ρ (N + a) (N + a))
        (familyChange φ (prodVariety (ambientVariety ρ (N + a))
          (ambientVariety ρ (N + a))))).obj
          ((P.holPush (familyRootPairMap ρ s (N + a) (rootPolynomial s a) hf hfa)).obj A) ≅
      (P.holPush (coprimeInclusionMap ρ φ s hs hq)).obj ((P.holPull (prodVarietyFst _ _)).obj
        ((P.holPush (forgetJets ρ N a)).obj ((P.holPull (forgetJets ρ N a)).obj X₀)))) :=
            zeta% clean% by
  have hf' : (rootPolynomial (φ s) a).Monic := monic_rootPolynomial (φ s) a
  have hfa' : (rootPolynomial (φ s) a).natDegree = a := natDegree_rootPolynomial (φ s) a
  have hmap : (rootPolynomial s a).map φ.toRingHom = rootPolynomial (φ s) a := by
    simp [rootPolynomial]
  have hh : (X ^ N : R[X]).map φ.toRingHom = X ^ N := by simp
  have hj' : IsOpenImmersion (toSchemeHom (familyChange φ
      (prodVariety (ambientVariety ρ (N + a)) (ambientVariety ρ (N + a))))) :=
    MorphismProperty.of_isPullback (P := @IsOpenImmersion)
      ((isPullback_parameterChange_snd φ _).map (Over.forget _)).flip ‹_›
  have hsq : IsPullback
      (toSchemeHom (familyChange φ
        (prodVariety (graphVariety ρ a (N + a)) (ambientVariety ρ a))))
      (toSchemeHom (familyRootPairMap ρ (φ s) (N + a) (rootPolynomial (φ s) a) hf' hfa'))
      (toSchemeHom (familyRootPairMap ρ s (N + a) (rootPolynomial s a) hf hfa))
      (toSchemeHom (familyChange φ
        (prodVariety (ambientVariety ρ (N + a)) (ambientVariety ρ (N + a))))) :=
    isPullback_familyChange φ (Y₀ := graphAmbient ρ a (N + a) ⨯ ρ.latticeAmbient a k)
      (Z₀ := ρ.latticeAmbient (N + a) k ⨯ ρ.latticeAmbient (N + a) k) rfl rfl
      (e := familyRootPair ρ s (N + a) (rootPolynomial s a) hf hfa)
      (e' := familyRootPair ρ (φ s) (N + a) (rootPolynomial (φ s) a) hf' hfa') HEq.rfl HEq.rfl
      (familyRootPair_snd ρ (N + a) s hf hfa) (familyRootPair_snd ρ (N + a) (φ s) hf' hfa')
      (parameterChange_familyRootPair φ ρ (N + a) s hf hfa hf' hfa' hmap)
  have : IsClosedImmersion (toSchemeHom (coprimeTorsorMap ρ φ s hs hq)) :=
    isClosedImmersion_coprimeTorsor ρ rfl hs hq
  have hQ : coprimeTorsor ρ rfl hs hq ≫ familyQ ρ (N + a) (rootPolynomial (φ s) a) hf' hfa' =
      prod.map (prod.map prod.fst (𝟙 _)) (𝟙 _) ≫ familyInclusionProd ρ rfl
        (X ^ N) (rootPolynomial (φ s) a) (monic_X_pow N) (natDegree_X_pow N) hf' hfa' :=
    forall_monic_congr (h := rootPolynomial (φ s) a) (fun h hm hd =>
      coprimeTorsor ρ rfl hs hq ≫ familyQ ρ (N + a) h hm hd =
        prod.map (prod.map prod.fst (𝟙 _)) (𝟙 _) ≫ familyInclusionProd ρ rfl (X ^ N) h
          (monic_X_pow N) (natDegree_X_pow N) hm hd)
      (coprimeTorsor_familyQ ρ rfl hs hq) rfl hf' hfa'
  have hg : coprimeTorsorMap ρ φ s hs hq ≫
      familyChange φ (prodVariety (graphVariety ρ a (N + a)) (ambientVariety ρ a)) ≫
      familyQMap ρ a (N + a) (rootPolynomial s a) hf hfa =
      (prodVarietyMap (forgetJets ρ N a) (parameterVariety k R') ≫
        familyChange φ (prodVariety (ambientVariety ρ N) (ambientVariety ρ a))) ≫
          familyEMap ρ hf hfa rfl (X ^ N) (monic_X_pow N) (natDegree_X_pow N) :=
    comp_comp_eq_of_hom
      (Y₀ := ((ρ.latticeAmbient N k ⨯ affineJetScheme k H (2 * a)) ⨯ ρ.latticeAmbient a k) ⨯
        baseOver k R')
      (Z₀ := (graphAmbient ρ a (N + a) ⨯ ρ.latticeAmbient a k) ⨯ baseOver k R')
      (W₀ := (graphAmbient ρ a (N + a) ⨯ ρ.latticeAmbient a k) ⨯ baseOver k R)
      (Y₀' := (ρ.latticeAmbient N k ⨯ ρ.latticeAmbient a k) ⨯ baseOver k R')
      (Z₀' := (ρ.latticeAmbient N k ⨯ ρ.latticeAmbient a k) ⨯ baseOver k R)
      (V₀ := (ρ.latticeAmbient (N + a) k ⨯ ρ.latticeAmbient a k) ⨯ baseOver k R)
      rfl rfl rfl rfl rfl rfl _ _ _ _ _ _ (a := coprimeTorsor ρ rfl hs hq)
      (b := parameterChange φ (graphAmbient ρ a (N + a) ⨯ ρ.latticeAmbient a k))
      (c := familyQ ρ (N + a) (rootPolynomial s a) hf hfa)
      (a' := prod.map (prod.map prod.fst (𝟙 (ρ.latticeAmbient a k))) (𝟙 (baseOver k R')))
      (b' := parameterChange φ (ρ.latticeAmbient N k ⨯ ρ.latticeAmbient a k))
      (c' := familyInclusionProd ρ rfl (X ^ N) (rootPolynomial s a) (monic_X_pow N)
        (natDegree_X_pow N) hf hfa) HEq.rfl HEq.rfl HEq.rfl HEq.rfl HEq.rfl HEq.rfl (by
      rw [parameterChange_familyQ ρ φ hf hfa hf' hfa' hmap, reassoc_of% hQ, Category.assoc,
        parameterChange_familyInclusionProd ρ φ rfl (monic_X_pow N) (natDegree_X_pow N) hf hfa
          (monic_X_pow N) (natDegree_X_pow N) hf' hfa' hh hmap])
  have hπ : coprimeTorsorMap ρ φ s hs hq ≫
      familyRootPairMap ρ (φ s) (N + a) (rootPolynomial (φ s) a) hf' hfa' =
      (coprimeShearIso ρ (R' := R') N a).hom ≫ prodVarietyMap (forgetJets ρ N a) _ ≫
        coprimeInclusionMap ρ φ s hs hq :=
    comp_eq_comp_comp_of_hom
      (Y₀ := ((ρ.latticeAmbient N k ⨯ affineJetScheme k H (2 * a)) ⨯ ρ.latticeAmbient a k) ⨯
        baseOver k R')
      (Z₀ := (graphAmbient ρ a (N + a) ⨯ ρ.latticeAmbient a k) ⨯ baseOver k R')
      (Y₀' := ((ρ.latticeAmbient N k ⨯ affineJetScheme k H (2 * a)) ⨯ ρ.latticeAmbient a k) ⨯
        baseOver k R')
      (Z₀' := (ρ.latticeAmbient N k ⨯ ρ.latticeAmbient a k) ⨯ baseOver k R')
      (V₀ := (ρ.latticeAmbient (N + a) k ⨯ ρ.latticeAmbient (N + a) k) ⨯ baseOver k R')
      rfl rfl rfl rfl rfl _ _ _ _ _ (a := coprimeTorsor ρ rfl hs hq)
      (b := familyRootPair ρ (φ s) (N + a) (rootPolynomial (φ s) a) hf' hfa')
      (a' := prod.map (shearHom (Z := ρ.latticeAmbient N k ⨯ affineJetScheme k H (2 * a)) prod.snd
        (fun j => ρ.jetMatrix j a) fun j => ρ.jetMatrix_rightInverse j a) (𝟙 (baseOver k R')))
      (b' := prod.map (prod.map prod.fst (𝟙 (ρ.latticeAmbient a k))) (𝟙 (baseOver k R')))
      (c' := coprimeInclusion ρ rfl hs r q hq) HEq.rfl HEq.rfl HEq.rfl HEq.rfl HEq.rfl
      (forall_monic_congr (h := rootPolynomial (φ s) a) (fun h hm hd =>
        coprimeTorsor ρ rfl hs hq ≫ familyRootPair ρ (φ s) (N + a) h hm hd =
          prod.map (shearHom (Z := ρ.latticeAmbient N k ⨯ affineJetScheme k H (2 * a)) prod.snd
              (fun j => ρ.jetMatrix j a) fun j => ρ.jetMatrix_rightInverse j a) (𝟙 _) ≫
            prod.map (prod.map prod.fst (𝟙 _)) (𝟙 _) ≫ coprimeInclusion ρ rfl hs r q hq)
        (coprimeTorsor_familyRootPair ρ rfl hs hq) rfl hf' hfa')
  have hτ := nonempty_pull_coprimeShearIso_inv_iso ρ (R' := R') P I hjet
  exact nonempty_pull_family_iso_of_openPart (T := familySources (R := R) ρ (N + a) (N + a))
    (U' := familySources (R := R') ρ (N + a) (N + a)) (X₁ := familySources (R := R) ρ N a) P I
    (prodVarietyFst _ _) _ _ D _
    (familyChange φ (prodVariety (ambientVariety ρ (N + a)) (ambientVariety ρ (N + a))))
    (familyChange φ (prodVariety (graphVariety ρ a (N + a)) (ambientVariety ρ a)))
    (familyRootPairMap ρ (φ s) (N + a) (rootPolynomial (φ s) a) hf' hfa') hsq
    (coprimeTorsorMap ρ φ s hs hq)
    (prodVarietyMap (forgetJets ρ N a) (parameterVariety k R') ≫
      familyChange φ (prodVariety (ambientVariety ρ N) (ambientVariety ρ a))) hg
    (prodVarietyFst _ _) (forgetJets ρ N a)
    (prodVarietyMap_familyChange_fst φ (forgetJets ρ N a))
    α hA hα (fun x hx => isZero_pull_of_vanishesOn I.operations hX _ (hoff x hx))
    (coprimeShearIso ρ (R' := R') N a)
    (prodVarietyMap (forgetJets ρ N a) _) (forgetJets ρ N a) (prodVarietyFst _ _)
    (isPullback_prodVarietyFst _ _ (parameterVariety k R') (forgetJets ρ N a))
    (coprimeInclusionMap ρ φ s hs hq) hπ hτ hcover

end SatakePackage.LanglandsSatake

end
