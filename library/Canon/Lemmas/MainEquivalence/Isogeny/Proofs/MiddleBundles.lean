import Canon.Lemmas.MainEquivalence.Isogeny.Proofs.ReducedChains

/-!
# The bundles of a chain in the middle

Let `A` be a chain of bundles on a curve that comes, up to an isomorphism of the rings, from a chain
for another group. Its bundles at two cuts are modifications of each other, and the bundle at a cut
is a modification of the image of the lift of the last bundle. Off all labels of the chain these
modifications are the maps of the chain, so the lifts of the first and the last bundle agree there.

## Main definitions

* `MainEquivalence.stepBetween`: the bundle at a cut as a modification of that at another one.
* `MainEquivalence.overLift`: the bundle at a cut as a modification of the image of a lift.

## Main results

* `MainEquivalence.exists_comp_bottomModification_off`: modifications off all labels.
* `MainEquivalence.exists_lastReduction`: the lift of the last bundle.
* `MainEquivalence.exists_firstReduction`: the lift of the first bundle.
-/

noncomputable section

universe u w

open CategoryTheory MonoidalCategory AlgebraicGeometry Opposite ClassicalLanglands HopfAlgebra
  LanglandsStatement LanglandsSpectral LanglandsTheory.Hecke
open AlgebraicGeometry.SchemeTorsor (MapOver)

namespace MainEquivalence

/-- Composites of the same arrows, with other names of the objects, are the same arrow. -/
theorem arrow_comp_congr {C : Type*} [Category* C] {A B D A' B' D' : C} {f : A ⟶ B} {g : B ⟶ D}
    {f' : A' ⟶ B'} {g' : B' ⟶ D'} (hf : Arrow.mk f = Arrow.mk f') (hg : Arrow.mk g = Arrow.mk g') :
    Arrow.mk (f ≫ g) = Arrow.mk (f' ≫ g') := by
  cases hf
  cases hg
  rfl

/-- Equal maps are equal with other names of the objects. -/
theorem heq_of_arrow {C : Type*} [Category* C] {A B A' B' D E D' E' : C} {f : A ⟶ B} {g : D ⟶ E}
    {f' : A' ⟶ B'} {g' : D' ⟶ E'} (h : HEq f g) (hf : Arrow.mk f = Arrow.mk f')
    (hg : Arrow.mk g = Arrow.mk g') : HEq f' g' := by
  cases hf
  cases hg
  exact h

/-- A map off some points, read in a part with an inverse change of parameters. -/
theorem comp_eq_of_inverse {C : Type*} [Category* C] {Z P U D Y Y' : C} {p : Z ⟶ P} {a : P ⟶ U}
    {b : U ⟶ D} {j : D ⟶ Y} {i : U ⟶ Y'} {v : Y' ⟶ Y} {w : Y ⟶ Y'} {τ : Z ⟶ Y} (h : b ≫ j = i ≫ v)
    (hp : p ≫ a ≫ i = τ ≫ w) (hw : w ≫ v = 𝟙 Y) : (p ≫ a ≫ b) ≫ j = τ := by
  rw [Category.assoc, Category.assoc, h, ← Category.assoc a, ← Category.assoc p, hp, Category.assoc,
    hw, Category.comp_id]

/-- The bases of the two ways from a point of a restriction to a bundle. -/
theorem comp_eq_of_offBase {C : Type*} [Category* C] {Z T P Q D Y Y' U : C} {τ : Z ⟶ T} {s : T ⟶ P}
    {p : P ⟶ Q} {a : T ⟶ D} {i : D ⟶ Y} {g : Y ⟶ Q} {f : Y ⟶ Y'} {v : Y' ⟶ Q} {r : Z ⟶ U}
    {l : U ⟶ Y'} {z : Z ⟶ Y'} (hs : s ≫ p = a ≫ i ≫ g) (hg : g = f ≫ v)
    (hτ : τ ≫ a ≫ i ≫ f = z) (hr : r ≫ l = z) : (τ ≫ s) ≫ p = r ≫ l ≫ v := by
  rw [Category.assoc, hs, hg, ← Category.assoc r, hr, ← hτ]
  simp only [Category.assoc]

/-- The base of the lift of a bundle off some points. -/
theorem comp_eq_of_bases {C : Type*} [Category* C] {U D Y Y' Z : C} {a : U ⟶ D} {i : D ⟶ Y}
    {g : Y ⟶ Y'} {t : Y' ⟶ Z} {r : Y ⟶ Z} {l : U ⟶ Z} {v : Z ⟶ Y} (ha : a ≫ i = l ≫ v)
    (hg : g ≫ t = r) (hr : v ≫ r = 𝟙 Z) : (a ≫ i ≫ g) ≫ t = l := by
  rw [Category.assoc, Category.assoc, hg, ← Category.assoc, ha, Category.assoc, hr,
    Category.comp_id]

/-- The lift of a bundle off some points and its image. -/
theorem comp_eq_of_squares {C : Type*} [Category* C] {Z R F B B' Q A : C} {q : Z ⟶ R} {m : R ⟶ B}
    {b : B ⟶ Q} {u : Q ⟶ A} {c : B ⟶ B'} {n : B' ⟶ A} {v : R ⟶ F} {m' : F ⟶ B'} {r : F ⟶ A}
    (hu : b ≫ u = c ≫ n) (h : v ≫ m' = m ≫ c) (h' : m' ≫ n = r) :
    ((q ≫ m) ≫ b) ≫ u = (q ≫ v) ≫ r := by
  rw [Category.assoc, hu, Category.assoc, ← Category.assoc m, ← h, Category.assoc, h',
    Category.assoc]

section Bundles

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))}
  {G : Over (Spec (CommRingCat.of k))} [GrpObj G] {I : Type u} [Fintype I] {E C : BunPoint X G}
  {x : I → (testScheme E.algebra ⟶ X)} {D : Over (Spec (CommRingCat.of k))}
  {T : SchemeTorsor G D} {φ : E.algebra ⟶ C.algebra}
  {bs : D ⟶ X ⊗ (algSpec (CommRingCat.of k)).obj (Opposite.op C.algebra)}
  {bt : D ⟶ X ⊗ (algSpec (CommRingCat.of k)).obj (Opposite.op E.algebra)}
  {s : MapOver bs T C.torsor} {t : MapOver bt T E.torsor}
  {a : graphsComplement (paramTuple x φ.hom) ⟶ D}
  {hs : a ≫ bs = graphsComplementι (paramTuple x φ.hom)} {ht : a ≫ bt = offToBase x φ.hom}

/-- The modification of two bundles with a common restriction takes the map of the restriction to
one of them to that to the other. -/
theorem comp_ofBundleMaps_off {Z : Over (Spec (CommRingCat.of k))} {τ : Z ⟶ T.tot}
    {p : Z ⟶ (E.torsor.pullback (offToBase x φ.hom)).tot}
    (h : p ≫ E.torsor.pullbackFst _ = τ ≫ t.hom)
    (h' : p ≫ (E.torsor.pullback _).proj ≫ a = τ ≫ T.proj) :
    p ≫ (ofBundleMaps x φ s t a hs ht).off.hom = τ ≫ s.hom := by
  let L := t.lift (MapOver.ofPullback E.torsor (offToBase x φ.hom)) a ht
  have h₁ : L.hom ≫ t.hom = E.torsor.pullbackFst _ := MapOver.lift_hom_fst _ _ _ _
  have h₂ : p ≫ L.hom = τ := t.isPullback.hom_ext (by rw [Category.assoc, h₁, h])
    (by rw [Category.assoc, L.isPullback.w, h'])
  exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ s.hom) h₂)

end Bundles

section Tuples

variable {B : Scheme.{u}} {X S : Over B} {I J : Type*} [Fintype I] [Fintype J] [IsSeparated X.hom]

/-- The complement of the graphs of some points in that of fewer points. -/
theorem exists_complementMap {y : J → (S ⟶ X)} {z : I → (S ⟶ X)} (h : ∀ i, ∃ j, y j = z i) :
    ∃ r : graphsComplement y ⟶ graphsComplement z,
      r ≫ graphsComplementι z = graphsComplementι y := by
  choose l hl using h
  obtain rfl : y ∘ l = z := funext hl
  exact ⟨graphsComplementRelabel l y, graphsComplementRelabel_ι l y⟩

end Tuples

section Chains

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  {G : Over (Spec (CommRingCat.of k))} [GrpObj G] {W U : GlobalChain.{u, w} X G}

/-- The map from a node to a cut under it is that from every node between. -/
theorem restrict_sourceMap (f : GlobalChain.Hom W U) (d : GlobalCut W.operation)
    {N N' : GlobalNode U.operation} (hN : N ≤ N') (h : d.1 ≤ N.lift f.operation)
    (h' : d.1 ≤ N'.lift f.operation) :
    (U.restrict hN).hom ≫ (sourceMap f d N h).hom = (sourceMap f d N' h').hom := by
  rw [sourceMap_hom, sourceMap_hom, Category.assoc, ← Category.assoc (U.restrict hN).hom,
    f.naturality hN, Category.assoc, ← Category.assoc (W.restrict _).hom, W.restrict_trans,
    Category.assoc]

/-- The map from a node to the bundle at a cut runs over the chain between. -/
theorem exists_sourceMap_comp {W' : GlobalChain.{u, w} X G} {e : GlobalChain.Hom W W'}
    {f : GlobalChain.Hom W' U} {r : GlobalChain.Hom W U} (hr : e.comp f = r)
    {c : GlobalCut W.operation} {d : GlobalCut W'.operation} (hd : c.1 ≤ d.1.lift e.operation)
    {N : GlobalNode U.operation} (h : d.1 ≤ N.lift f.operation) (h' : c.1 ≤ N.lift r.operation) :
    ∃ m : MapOver (X ◁ testHom e.map) (W'.cutBundle d.1 d.2).torsor (W.cutBundle c.1 c.2).torsor,
      (sourceMap f d N h).hom ≫ m.hom = (sourceMap r c N h').hom := by
  subst hr
  exact ⟨BunPoint.Hom.torsor (GlobalChain.cutMap e hd), eq_of_heq (heq_of_arrow
    (heq_of_eq (sourceMap_cutMap e f c d hd N h h')) (arrow_comp_congr rfl rfl) rfl)⟩

section Off

variable {V : GlobalChain.{u, w} X G} {I : Type u} [Fintype I] {f : GlobalChain.Hom W U}
  {g : GlobalChain.Hom V U} [IsIso f.map] {d : GlobalCut W.operation} {c : GlobalCut V.operation}
  {N : GlobalNode U.operation} {h₁ : c.1 ≤ N.lift g.operation} {h₂ : d.1 ≤ N.lift f.operation}
  {ψ : V.algebra ⟶ W.algebra} {hψ : ψ ≫ f.map = g.map} {x : I → (testScheme V.algebra ⟶ X)}
  {hN : ∀ i ∈ N.punctured, ∃ j : I, testHom (inv f.map) ≫ U.points i = paramTuple x ψ.hom j}

/-- The modification of two bundles of a chain takes the map of a node above them to one of them to
that to the other. -/
theorem comp_bottomModification_off {N' : GlobalNode U.operation} (hN' : N ≤ N')
    (h₁' : c.1 ≤ N'.lift g.operation) (h₂' : d.1 ≤ N'.lift f.operation)
    {Z : Over (Spec (CommRingCat.of k))} {τ : Z ⟶ (U.torsor N').tot}
    {p : Z ⟶ ((V.cutBundle c.1 c.2).torsor.pullback (offToBase x ψ.hom)).tot}
    (h : p ≫ (V.cutBundle c.1 c.2).torsor.pullbackFst _ = τ ≫ (sourceMap g c N' h₁').hom)
    (hp : p ≫ ((V.cutBundle c.1 c.2).torsor.pullback _).proj ≫ graphsComplementι _ =
      τ ≫ (U.torsor N').proj ≫ domainι U.points N' ≫ X ◁ testHom f.map) :
    p ≫ (bottomModification f g d c N h₁ h₂ ψ hψ x hN).off.hom =
      τ ≫ (sourceMap f d N' h₂').hom := by
  have hr := restrict_sourceMap f d hN' h₂ h₂'
  have hr' := restrict_sourceMap g c hN' h₁ h₁'
  have key := comp_ofBundleMaps_off (E := V.cutBundle c.1 c.2) (C := W.cutBundle d.1 d.2)
    (x := x) (φ := ψ) (s := sourceMap f d N h₂)
    (t := sourceMap g c N h₁) (a := bottomDomain f d c N ψ x hN)
    (hs := bottomDomain_sourceBase f d c N ψ x hN) (ht := bottomDomain_toBase f g d c N ψ hψ x hN)
    (τ := τ ≫ (U.restrict hN').hom) (p := p)
  have h₅ : p ≫ (V.cutBundle c.1 c.2).torsor.pullbackFst _ =
      (τ ≫ (U.restrict hN').hom) ≫ (sourceMap g c N h₁).hom :=
    h.trans ((Category.assoc _ _ _).trans (congrArg (τ ≫ ·) hr')).symm
  have h₃ : bottomDomain f d c N ψ x hN ≫ domainι U.points N =
      graphsComplementι (paramTuple x ψ.hom) ≫ X ◁ testHom (inv f.map) := offToDomain_ι ..
  have h₄ : X ◁ testHom f.map ≫ X ◁ testHom (inv f.map) = 𝟙 (X ⊗ testScheme U.algebra) := by
    rw [← MonoidalCategory.whiskerLeft_comp, ← PuncturedDiscData.testHom_comp, IsIso.inv_hom_id,
      PuncturedDiscData.testHom_id, MonoidalCategory.whiskerLeft_id]
  have h₆ : p ≫ ((V.cutBundle c.1 c.2).torsor.pullback _).proj ≫ bottomDomain f d c N ψ x hN =
      (τ ≫ (U.restrict hN').hom) ≫ (U.torsor N).proj := by
    refine graphsComplement.hom_ext ?_
    refine (comp_eq_of_inverse (τ := τ ≫ (U.torsor N').proj ≫ domainι U.points N') h₃
      (hp.trans ((Category.assoc _ _ _).trans (congrArg (τ ≫ ·) (Category.assoc _ _ _))).symm)
      h₄).trans ?_
    change _ = ((τ ≫ (U.restrict hN').hom) ≫ (U.torsor N).proj) ≫ domainι U.points N
    rw [Category.assoc, Category.assoc, ← Category.assoc (U.restrict hN').hom,
      (U.restrict hN').isPullback.w, Category.assoc, restrictDomain_domainι]
  exact (key h₅ h₆).trans ((Category.assoc _ _ _).trans (congrArg (τ ≫ ·) hr))

/-- A point of the bundle at a node, off some points, gives one of the target of the
modification. -/
theorem exists_comp_bottomModification_off {J : Type*} [Fintype J]
    {y : J → (testScheme W.algebra ⟶ X)} (hy : ∀ i, ∃ j, y j = paramTuple x ψ.hom i)
    {N' : GlobalNode U.operation} (hN' : N ≤ N') (h₁' : c.1 ≤ N'.lift g.operation)
    (h₂' : d.1 ≤ N'.lift f.operation) {Z : Over (Spec (CommRingCat.of k))}
    {z : Z ⟶ graphsComplement y} {τ : Z ⟶ (U.torsor N').tot}
    (hτ : τ ≫ (U.torsor N').proj ≫ domainι U.points N' ≫ X ◁ testHom f.map =
      z ≫ graphsComplementι y) :
    ∃ p : Z ⟶ ((V.cutBundle c.1 c.2).torsor.pullback (offToBase x ψ.hom)).tot,
      p ≫ (V.cutBundle c.1 c.2).torsor.pullbackFst _ = τ ≫ (sourceMap g c N' h₁').hom ∧
      p ≫ ((V.cutBundle c.1 c.2).torsor.pullback _).proj ≫ graphsComplementι _ =
        z ≫ graphsComplementι y ∧
      p ≫ (bottomModification f g d c N h₁ h₂ ψ hψ x hN).off.hom =
        τ ≫ (sourceMap f d N' h₂').hom := by
  obtain ⟨r, hr⟩ := exists_complementMap hy
  have hg : X ◁ testHom g.map = X ◁ testHom f.map ≫ X ◁ algHomEquivSpec ψ.hom := by
    rw [← hψ, PuncturedDiscData.testHom_comp, MonoidalCategory.whiskerLeft_comp,
      algHomEquivSpec_eq_testHom]
    rfl
  have hz : (z ≫ r) ≫ graphsComplementι (paramTuple x ψ.hom) = z ≫ graphsComplementι y :=
    (Category.assoc _ _ _).trans (congrArg (z ≫ ·) hr)
  obtain ⟨p, hp, hp'⟩ := ((V.cutBundle c.1 c.2).torsor.isPullback_pullbackFst
    (offToBase x ψ.hom)).exists_lift (τ ≫ (sourceMap g c N' h₁').hom) (z ≫ r)
      (comp_eq_of_offBase (sourceMap g c N' h₁').isPullback.w hg hτ hz)
  have hp'' := (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ graphsComplementι _) hp').trans hz)
  exact ⟨p, hp, hp'', comp_bottomModification_off hN' h₁' h₂' hp (hp''.trans hτ.symm)⟩

end Off

end Chains

section Between

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  {G : Over (Spec (CommRingCat.of k))} [GrpObj G] (A : GlobalChain.{u, w} X G)

instance isIso_id_map : IsIso (GlobalChain.Hom.id A).map :=
  inferInstanceAs (IsIso (𝟙 A.algebra))

/-- The identity of a chain is over the identity of the curve. -/
theorem whiskerLeft_map_id :
    X ◁ testHom (GlobalChain.Hom.id A).map = 𝟙 (X ⊗ testScheme A.algebra) :=
  (congrArg (X ◁ ·) (PuncturedDiscData.testHom_id _)).trans (MonoidalCategory.whiskerLeft_id _ _)

variable {A} {c₀ c₁ : GlobalCut A.operation} {N : GlobalNode A.operation} (h₀ : c₀.1 ≤ N)
  (h₁ : c₁.1 ≤ N) {I : Type u} [Fintype I] {l : I → Fin A.operation.tgt.size}
  (hl : N.punctured ⊆ Set.range l)

omit [Fintype I] in
include hl in
/-- The punctured points of the node are among the given ones. -/
theorem exists_paramTuple_eq (i : Fin A.operation.tgt.size) (hi : i ∈ N.punctured) :
    ∃ j, testHom (inv (GlobalChain.Hom.id A).map) ≫ A.points i =
      paramTuple (fun i => A.points (l i)) (𝟙 A.algebra : A.algebra ⟶ A.algebra).hom j := by
  obtain ⟨j, rfl⟩ := hl hi
  exact ⟨j, congrArg (· ≫ A.points (l j)) ((congrArg testHom (IsIso.inv_id (X := A.algebra))).trans
    (algHomEquivSpec_eq_testHom (𝟙 A.algebra)).symm)⟩

/-- **The modification of two bundles of a chain** under a node: the first one as a modification of
the second one. -/
def stepBetween :
    Modification A.algebra (fun i => A.points (l i)) (A.cutBundle c₁.1 c₁.2).torsor :=
  bottomModification (GlobalChain.Hom.id A) (GlobalChain.Hom.id A) c₀ c₁ N
    (h₁.trans (GlobalNode.lift_id N).ge) (h₀.trans (GlobalNode.lift_id N).ge) (𝟙 A.algebra)
    (Category.id_comp _) _ (exists_paramTuple_eq hl)

/-- A point of the bundle at a node gives one of the target of the modification. -/
theorem exists_comp_stepBetween_off {J : Type*} [Fintype J] {y : J → (testScheme A.algebra ⟶ X)}
    (hy : ∀ i, ∃ j, y j = A.points (l i)) {N' : GlobalNode A.operation} (hN : N ≤ N')
    (h₀' : c₀.1 ≤ N'.lift (GlobalChain.Hom.id A).operation)
    (h₁' : c₁.1 ≤ N'.lift (GlobalChain.Hom.id A).operation) {Z : Over (Spec (CommRingCat.of k))}
    {z : Z ⟶ graphsComplement y} {τ : Z ⟶ (A.torsor N').tot}
    (hτ : τ ≫ (A.torsor N').proj ≫ domainι A.points N' = z ≫ graphsComplementι y) :
    ∃ p : Z ⟶ ((A.cutBundle c₁.1 c₁.2).torsor.pullback
        (offToBase _ (stepBetween h₀ h₁ hl).map)).tot,
      p ≫ (A.cutBundle c₁.1 c₁.2).torsor.pullbackFst _ =
        τ ≫ (sourceMap (GlobalChain.Hom.id A) c₁ N' h₁').hom ∧
      p ≫ (stepBetween h₀ h₁ hl).off.hom =
        τ ≫ (sourceMap (GlobalChain.Hom.id A) c₀ N' h₀').hom := by
  have hy' (i) : ∃ j, y j =
      paramTuple (fun i => A.points (l i)) (𝟙 A.algebra : A.algebra ⟶ A.algebra).hom i := by
    obtain ⟨j, hj⟩ := hy i
    exact ⟨j, hj.trans ((Category.id_comp _).symm.trans (congrArg (· ≫ A.points (l i))
      ((algHomEquivSpec_eq_testHom (𝟙 A.algebra)).trans (PuncturedDiscData.testHom_id _)).symm))⟩
  have hτ' : τ ≫ (A.torsor N').proj ≫ domainι A.points N' ≫ X ◁ testHom (GlobalChain.Hom.id A).map =
      z ≫ graphsComplementι y := (congrArg (τ ≫ ·) (congrArg (_ ≫ ·) ((congrArg (_ ≫ ·)
    (whiskerLeft_map_id A)).trans (Category.comp_id _)))).trans hτ
  obtain ⟨p, h, -, h'⟩ := exists_comp_bottomModification_off (W := A) (V := A) (U := A)
    (f := GlobalChain.Hom.id A) (g := GlobalChain.Hom.id A) (d := c₀) (c := c₁) (N := N)
    (h₁ := h₁.trans (GlobalNode.lift_id N).ge) (h₂ := h₀.trans (GlobalNode.lift_id N).ge)
    (ψ := 𝟙 A.algebra) (hψ := Category.id_comp _) (x := fun i => A.points (l i))
    (hN := exists_paramTuple_eq hl) hy' hN h₁' h₀' hτ'
  exact ⟨p, h, h'⟩

/-- A point of the bundle of a later chain at a node gives one of the target of the modification. -/
theorem exists_comp_stepBetween_off_of_hom {J : Type*} [Fintype J] {U : GlobalChain.{u, w} X G}
    (r : GlobalChain.Hom A U) {y : J → (testScheme A.algebra ⟶ X)}
    (hy : ∀ i, ∃ j, y j = A.points (l i))
    {M : GlobalNode U.operation} (hM : N ≤ M.lift r.operation) (h₀' : c₀.1 ≤ M.lift r.operation)
    (h₁' : c₁.1 ≤ M.lift r.operation) {Z : Over (Spec (CommRingCat.of k))}
    {z : Z ⟶ graphsComplement y} {τ : Z ⟶ (U.torsor M).tot}
    (hτ : τ ≫ (U.torsor M).proj ≫ domainι U.points M ≫ X ◁ testHom r.map =
      z ≫ graphsComplementι y) :
    ∃ p : Z ⟶ ((A.cutBundle c₁.1 c₁.2).torsor.pullback
        (offToBase _ (stepBetween h₀ h₁ hl).map)).tot,
      p ≫ (A.cutBundle c₁.1 c₁.2).torsor.pullbackFst _ = τ ≫ (sourceMap r c₁ M h₁').hom ∧
      p ≫ (stepBetween h₀ h₁ hl).off.hom = τ ≫ (sourceMap r c₀ M h₀').hom := by
  let M' := M.lift r.operation
  let n := nodeMap r M' M le_rfl
  have hn : n.hom ≫ (A.torsor M').proj ≫ domainι A.points M' =
      (U.torsor M).proj ≫ domainι U.points M ≫ X ◁ testHom r.map := by
    rw [← Category.assoc, n.isPullback.w, Category.assoc, Category.assoc, restrictDomain_domainι,
      GlobalChain.liftDomain, GlobalNode.domainHom_ι]
  have hc (c : GlobalCut A.operation) (h : c.1 ≤ M') :
      n.hom ≫ (sourceMap (GlobalChain.Hom.id A) c M' (h.trans (GlobalNode.lift_id M').ge)).hom =
        (sourceMap r c M h).hom := by
    have hr : (GlobalChain.Hom.id A).comp r = r := Category.id_comp (X := A) (Y := U) r
    exact (nodeMap_sourceMap (GlobalChain.Hom.id A) r c M' M le_rfl
      (h.trans (GlobalNode.lift_id M').ge) (by rw [hr]; exact h)).trans (sourceMap_congr hr c M _ h)
  obtain ⟨p, hp, hp'⟩ := exists_comp_stepBetween_off h₀ h₁ hl hy hM
    (h₀'.trans (GlobalNode.lift_id M').ge) (h₁'.trans (GlobalNode.lift_id M').ge) (z := z)
    (τ := τ ≫ n.hom) ((Category.assoc _ _ _).trans ((congrArg (τ ≫ ·) hn).trans hτ))
  exact ⟨p, hp.trans ((Category.assoc _ _ _).trans (congrArg (τ ≫ ·) (hc c₁ h₁'))),
    hp'.trans ((Category.assoc _ _ _).trans (congrArg (τ ≫ ·) (hc c₀ h₀')))⟩

end Between

section Along

variable {k H₁ H₂ : Type u} [Field k] [CommRing H₁] [HopfAlgebra k H₁] [CommRing H₂]
  [HopfAlgebra k H₂] {φ : H₂ →ₐc[k] H₁} {D Z Y : Over (Spec (CommRingCat.of k))} {d : Z ⟶ Y}
  [IsIso d] {P : SchemeTorsor (hopfGroup k H₁) Z} {P' : SchemeTorsor (hopfGroup k H₂) Z}
  {T : SchemeTorsor (hopfGroup k H₂) Y} {R : SchemeTorsor (hopfGroup k H₁) D} {c : D ⟶ Z}
  {y : D ⟶ Y}

/-- The lift of a bundle with a map from a restriction of another one. -/
theorem exists_along_of_squares (p : TorsorMapAlong φ P P') (l : MapOver d P' T) (σ : MapOver c R P)
    (hy : c ≫ d = y) {E F : Over (Spec (CommRingCat.of k))} {q : R.tot ⟶ E} {m : E ⟶ P.tot}
    {v : E ⟶ F} {n : F ⟶ P'.tot} {r : F ⟶ T.tot} {z : R.tot ⟶ T.tot} (hσ : σ.hom = q ≫ m)
    (h : v ≫ n = m ≫ p.hom) (h' : n ≫ l.hom = r) (hz : (q ≫ v) ≫ r = z) :
    ∃ (Q : SchemeTorsor (hopfGroup k H₁) Y) (_ : MapOver d P Q) (u : TorsorMapAlong φ Q T)
      (s : MapOver y R Q), s.hom ≫ u.hom = z := by
  obtain ⟨Q, b, u, hu⟩ := exists_along_of_isIso p l
  refine ⟨Q, b, u, σ.compOver b hy, ?_⟩
  exact (congrArg (fun e => (e ≫ b.hom) ≫ u.hom) hσ).trans ((comp_eq_of_squares hu h h').trans hz)

end Along

section Lifts

variable {k H₁ H₂ : Type u} [Field k] [CommRing H₁] [HopfAlgebra k H₁] [CommRing H₂]
  [HopfAlgebra k H₂] {φ : H₂ →ₐc[k] H₁} {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  {A : GlobalChain.{u, u + 1} X (hopfGroup k H₂)} {B C : GlobalChain.{u, u + 1} X (hopfGroup k H₁)}
  (S : InducedGlobalBundles φ C) {r : GlobalChain.Hom A S.chain} [IsIso r.map]
  {c₁ : GlobalCut A.operation} {d' : GlobalCut C.operation} {N : GlobalNode C.operation}
  (h₁ : d'.1 ≤ N) (h₂ : c₁.1 ≤ N.lift r.operation) {I : Type u} [Fintype I]
  {l : I → Fin C.operation.tgt.size} (hl : N.punctured ⊆ Set.range l)

omit [Fintype I] in
include hl in
/-- The punctured points of the node are among the given ones. -/
theorem exists_paramTuple_eq_of_lift (i : Fin C.operation.tgt.size) (hi : i ∈ N.punctured) :
    ∃ j, testHom (inv r.map) ≫ S.chain.points i =
      paramTuple (fun i => S.chain.points (l i)) (inv r.map).hom j := by
  obtain ⟨j, rfl⟩ := hl hi
  exact ⟨j, congrArg (· ≫ S.chain.points (l j)) (algHomEquivSpec_eq_testHom (inv r.map)).symm⟩

/-- **A bundle of a chain as a modification of the image of the lift** of its last part. -/
def overLift :
    Modification A.algebra (fun i => S.chain.points (l i)) (S.chain.cutBundle d'.1 d'.2).torsor :=
  bottomModification r (S.map S (GlobalChain.Hom.id C)) c₁ d' N
    (h₁.trans (GlobalNode.lift_id N).ge) h₂ (inv r.map) (IsIso.inv_hom_id r.map) _
      (exists_paramTuple_eq_of_lift S hl)

/-- A point of the bundle at a node gives one of the target of the modification. -/
theorem exists_comp_overLift_off {J : Type*} [Fintype J] {y : J → (testScheme A.algebra ⟶ X)}
    (hy : ∀ i, ∃ j, y j = testHom (inv r.map) ≫ C.points (l i)) {N' : GlobalNode C.operation}
    (hN : N ≤ N') (h₁' : d'.1 ≤ N'.lift (S.map S (GlobalChain.Hom.id C)).operation)
    (h₂' : c₁.1 ≤ N'.lift r.operation) {Z : Over (Spec (CommRingCat.of k))}
    {z : Z ⟶ graphsComplement y} {τ : Z ⟶ (S.chain.torsor N').tot}
    (hτ : τ ≫ (S.chain.torsor N').proj ≫ domainι S.chain.points N' ≫ X ◁ testHom r.map =
      z ≫ graphsComplementι y) :
    ∃ p : Z ⟶ ((S.chain.cutBundle d'.1 d'.2).torsor.pullback
        (offToBase _ (overLift S h₁ h₂ hl).map)).tot,
      p ≫ (S.chain.cutBundle d'.1 d'.2).torsor.pullbackFst _ =
        τ ≫ (sourceMap (S.map S (GlobalChain.Hom.id C)) d' N' h₁').hom ∧
      p ≫ ((S.chain.cutBundle d'.1 d'.2).torsor.pullback _).proj ≫ graphsComplementι _ =
        z ≫ graphsComplementι y ∧
      p ≫ (overLift S h₁ h₂ hl).off.hom = τ ≫ (sourceMap r c₁ N' h₂').hom := by
  have hy' (i) : ∃ j, y j = paramTuple (fun i => S.chain.points (l i)) (inv r.map).hom i := by
    obtain ⟨j, hj⟩ := hy i
    exact ⟨j, hj.trans (congrArg (· ≫ C.points (l i))
      (algHomEquivSpec_eq_testHom (inv r.map)).symm)⟩
  exact exists_comp_bottomModification_off (W := A) (U := S.chain) (V := S.chain) (f := r)
    (g := S.map S (GlobalChain.Hom.id C)) (d := c₁) (c := d') (N := N) (N' := N')
    (h₁ := h₁.trans (GlobalNode.lift_id N).ge) (h₂ := h₂) (ψ := inv r.map)
    (hψ := IsIso.inv_hom_id r.map) (x := fun i => S.chain.points (l i))
    (hN := exists_paramTuple_eq_of_lift S hl) hy' hN h₁' h₂' hτ

variable {J : Type*} [Fintype J] {y : J → (testScheme A.algebra ⟶ X)}
  {a : graphsComplement y ⟶ (wholeNode C.operation).domain C.points}
  (ha : a ≫ domainι C.points (wholeNode C.operation) =
    graphsComplementι y ≫ X ◁ testHom (inv r.map))

include ha in
/-- The bundle off all labels is over the complement of the points. -/
theorem comp_along_proj :
    ((C.torsor _).pullbackFst a ≫ (S.along _).hom) ≫ (S.chain.torsor (wholeNode C.operation)).proj ≫
      domainι S.chain.points _ ≫ X ◁ testHom r.map =
        ((C.torsor _).pullback a).proj ≫ graphsComplementι y := by
  have hr : X ◁ testHom (inv r.map) ≫ X ◁ testHom r.map = 𝟙 (X ⊗ testScheme A.algebra) := by
    rw [← MonoidalCategory.whiskerLeft_comp, ← PuncturedDiscData.testHom_comp, IsIso.hom_inv_id,
      PuncturedDiscData.testHom_id, MonoidalCategory.whiskerLeft_id]
  have hy : a ≫ domainι C.points _ ≫ X ◁ testHom r.map = graphsComplementι y :=
    (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) ha).trans ((Category.assoc _ _ _).trans
      ((congrArg (_ ≫ ·) hr).trans (Category.comp_id _))))
  have hτ : ((C.torsor _).pullbackFst a ≫ (S.along _).hom) ≫
      (S.chain.torsor (wholeNode C.operation)).proj = ((C.torsor _).pullback a).proj ≫ a :=
    (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (S.along _).hom_proj).trans
      ((C.torsor _).isPullback_pullbackFst a).w)
  exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) hτ).trans
    ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) hy)))

include ha in
/-- The lift of the last bundle off all labels. -/
theorem exists_lastReduction (hy : ∀ i, ∃ j, y j = testHom (inv r.map) ≫ C.points (l i))
    (h : c₁.1 ≤ (wholeNode C.operation).lift r.operation) :
    ∃ (s : MapOver (graphsComplementι y ≫ X ◁ algHomEquivSpec (overLift S h₁ h₂ hl).map)
        ((C.torsor _).pullback a) (C.cutBundle d'.1 d'.2).torsor)
      (p : ((C.torsor _).pullback a).tot ⟶ ((S.chain.cutBundle d'.1 d'.2).torsor.pullback
        (offToBase _ (overLift S h₁ h₂ hl).map)).tot),
      p ≫ SchemeTorsor.pullbackFst _ _ = s.hom ≫ (S.cutAlong d').hom ∧
      p ≫ (SchemeTorsor.pullback _ _).proj ≫ graphsComplementι _ =
        ((C.torsor _).pullback a).proj ≫ graphsComplementι y ∧
      p ≫ (overLift S h₁ h₂ hl).off.hom =
        ((C.torsor _).pullbackFst a ≫ (S.along _).hom) ≫ (sourceMap r c₁ _ h).hom := by
  let w := wholeNode C.operation
  have hd' : d'.1 ≤ w.lift (GlobalChain.Hom.id C).operation :=
    (le_wholeNode _).trans (GlobalNode.lift_id w).ge
  let s₀ := sourceMap (GlobalChain.Hom.id C) d' w hd'
  let s := (MapOver.ofPullback (C.torsor w) a).compOver s₀ ((congrArg (a ≫ ·) ((congrArg (_ ≫ ·)
    (whiskerLeft_map_id C)).trans (Category.comp_id _))).trans
      (ha.trans (congrArg (_ ≫ X ◁ ·) (algHomEquivSpec_eq_testHom (inv r.map)).symm)))
  obtain ⟨p, h₃, h₄, h₅⟩ := exists_comp_overLift_off S h₁ h₂ hl hy (le_wholeNode N) hd' h
    (comp_along_proj S ha)
  refine ⟨s, p, h₃.trans ?_, h₄, h₅⟩
  exact ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·)
    (along_sourceMap S S _ d' w hd').symm).trans (Category.assoc _ _ _).symm)).symm

include ha in
/-- The lift of the first bundle off all labels. -/
theorem exists_firstReduction {T : InducedGlobalBundles φ B} {g : GlobalChain.Hom B C}
    {t : GlobalChain.Hom A T.chain} [IsIso t.map] (ht : t.comp (T.map S g) = r)
    {c₀ : GlobalCut A.operation} {d : GlobalCut B.operation} (hd : c₀.1 ≤ d.1.lift t.operation)
    (hg : d.1 ≤ (wholeNode C.operation).lift g.operation)
    (h : c₀.1 ≤ (wholeNode C.operation).lift r.operation) :
    ∃ (Q : SchemeTorsor (hopfGroup k H₁) (X ⊗ testScheme A.algebra))
      (_ : MapOver (X ◁ testHom t.map) (B.cutBundle d.1 d.2).torsor Q)
      (u : TorsorMapAlong φ Q (A.cutBundle c₀.1 c₀.2).torsor)
      (s : MapOver (graphsComplementι y) ((C.torsor _).pullback a) Q),
        s.hom ≫ u.hom =
          ((C.torsor _).pullbackFst a ≫ (S.along _).hom) ≫ (sourceMap r c₀ _ h).hom := by
  let w := wholeNode C.operation
  obtain ⟨m, hm⟩ := exists_sourceMap_comp ht hd (N := w) hg h
  have hr : X ◁ testHom (inv r.map) ≫ X ◁ testHom r.map = 𝟙 (X ⊗ testScheme A.algebra) := by
    rw [← MonoidalCategory.whiskerLeft_comp, ← PuncturedDiscData.testHom_comp, IsIso.hom_inv_id,
      PuncturedDiscData.testHom_id, MonoidalCategory.whiskerLeft_id]
  have hg' : X ◁ testHom g.map ≫ X ◁ testHom t.map = X ◁ testHom r.map := by
    rw [← MonoidalCategory.whiskerLeft_comp, ← PuncturedDiscData.testHom_comp]
    exact congrArg (X ◁ testHom ·) (congrArg GlobalChain.Hom.map ht)
  have hb : (a ≫ sourceBase g d w) ≫ X ◁ testHom t.map = graphsComplementι y :=
    comp_eq_of_bases ha hg' hr
  exact exists_along_of_squares (T.cutAlong d) m ((MapOver.ofPullback (C.torsor w) a).comp
    (sourceMap g d w hg)) hb (q := (C.torsor w).pullbackFst a) (m := (sourceMap g d w hg).hom)
    (v := (S.along w).hom) (n := (sourceMap (T.map S g) d w hg).hom) (r := (sourceMap r c₀ w h).hom)
    rfl (eq_of_heq (heq_of_arrow (heq_of_eq (along_sourceMap T S g d w hg))
      (arrow_comp_congr rfl rfl) (arrow_comp_congr rfl rfl)))
    (eq_of_heq (heq_of_arrow (heq_of_eq hm) (arrow_comp_congr rfl rfl) rfl))
    (eq_of_heq (heq_of_arrow HEq.rfl (arrow_comp_congr (arrow_comp_congr rfl rfl) rfl) rfl))

end Lifts

end MainEquivalence
