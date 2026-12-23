/-
A-infinity categories in which homeomorphisms and collar maps act apart.
-/
import Canon.Lemmas.StatementNotions.AInfinityCategory.Intervals.CollarMaps
import Canon.Lemmas.StatementNotions.AInfinityCategory.Intervals.Restriction

/-!
# Homeomorphisms and collar maps that act apart

Morrison and Walker list the action of the chains on the homeomorphisms between two intervals and
the action of the chains on the collar maps of an interval apart.  Both are restrictions of one
action of the chains on all embeddings.

## Main definitions

* `PLBlob.SeparateActions comp product`: the two kinds of actions.

## Main results

* `PLBlob.SeparateActions.exists_aInfinityCategory`: they are those of an A∞ `1`-category.
-/

open CategoryTheory MonoidalCategory Set Simplicial Topology
open ChainFactorization StatementNotions StatementNotions.ChainPairing

universe w

noncomputable section

namespace PLBlob

variable {K : Type w} [CommRing K] {Obj : Type}
  {hom : Obj → Obj → OneBall ⥤ ChainComplex (ModuleCat.{w} K) ℕ}

/-- Actions, **apart** from each other, of the chains on the families of homeomorphisms between any
two intervals and of the chains on the families of collar maps of any interval.  A single
homeomorphism acts as it does on the complexes of morphisms; a single collar map glues product
morphisms on and maps the result back by a homeomorphism. -/
structure SeparateActions (comp : ∀ x y z, GluingMap (hom x y) (hom y z) (hom x z))
    (product : ∀ (x : Obj) (J : OneBall), 𝟙_ _ ⟶ (hom x x).obj J) where
  /-- The action of the families of homeomorphisms. -/
  homeo (x y : Obj) (J J' : OneBall) :
    (homeomorphisms J J').toSSet.chainComplex (ModuleCat.of K K) ⊗ (hom x y).obj J ⟶
      (hom x y).obj J'
  homeo_vertex (x y : Obj) {J J' : OneBall} (f : J ⟶ J') (φ : (homeomorphisms J J').toSSet _⦋0⦌)
    (_ : ∀ p u, φ.1.down.1 p u = f.1 u) :
    unitHom (simplexChain K φ) ▷ _ ≫ homeo x y J J' = (λ_ _).hom ≫ (hom x y).map f
  /-- The action of the families of collar maps. -/
  collar (x y : Obj) (J : OneBall) :
    (collarMaps J).toSSet.chainComplex (ModuleCat.of K K) ⊗ (hom x y).obj J ⟶ (hom x y).obj J
  collar_vertex (x y : Obj) {a' a b b' : ℝ} (ha : a' ≤ a) (hab : a < b) (hb : b ≤ b')
    (s : OneBall.mk (ha.trans_lt (hab.trans_le hb)) ⟶ .mk hab)
    (φ : (collarMaps (.mk hab)).toSSet _⦋0⦌)
    (_ : ∀ p (u : Icc a b) (v : Icc a' b'), (u : ℝ) = v → φ.1.down.1 p u = s.1 v) :
    unitHom (simplexChain K φ) ▷ _ ≫ collar x y (.mk hab) =
      (λ_ _).hom ≫ GluingMap.padAbove (comp x y y) (product y) hab hb ≫
        GluingMap.padBelow (comp x x y) (product x) ha (hab.trans_le hb) ≫ (hom x y).map s

/-- A vertex acts through its image. -/
theorem vertex_chainComplexMap {L M : SSet.{w}} {X Z : ChainComplex (ModuleCat.{w} K) ℕ}
    (i : L ⟶ M) (e : M.chainComplex (ModuleCat.of K K) ⊗ X ⟶ Z) (φ : L _⦋0⦌) :
    unitHom (simplexChain K φ) ▷ X ≫ SSet.chainComplexMap i (ModuleCat.of K K) ▷ X ≫ e =
      unitHom (simplexChain K (i.app _ φ)) ▷ X ≫ e := by
  rw [← comp_whiskerRight_assoc, unitHom_comp, chainComplexMap_simplexChain]

/-- In an A∞ `1`-category the actions restrict to the homeomorphisms and to the collar maps. -/
def IntervalCategory.separate (D : IntervalCategory hom) : SeparateActions D.comp D.product where
  homeo x y J J' := SSet.chainComplexMap (homeomorphisms J J').ι _ ▷ _ ≫ D.families x y J J'
  homeo_vertex x y _ _ f φ hφ :=
    (vertex_chainComplexMap _ _ φ).trans (D.families_homeo x y f φ.1 hφ)
  collar x y J := SSet.chainComplexMap (collarMaps J).ι _ ▷ _ ≫ D.families x y J J
  collar_vertex x y _ _ _ _ ha hab hb s φ hφ :=
    (vertex_chainComplexMap _ _ φ).trans (D.families_collar x y ha hab hb s φ.1 hφ)

namespace SeparateActions

variable {comp : ∀ x y z, GluingMap (hom x y) (hom y z) (hom x z)}
  {product : ∀ (x : Obj) (J : OneBall), 𝟙_ _ ⟶ (hom x x).obj J} (S : SeparateActions comp product)

include S

/-- Homeomorphisms of an interval act by maps homotopic to the identity. -/
theorem nonempty_homotopy_map (x y : Obj) {J : OneBall} (f : J ⟶ J) :
    Nonempty (Homotopy ((hom x y).map f) (𝟙 _)) := by
  obtain ⟨v, ⟨H⟩⟩ := homeomorphisms.exists_contraction J J
  obtain ⟨φ, hφ⟩ := homeomorphisms.exists_vertex f
  obtain ⟨ψ, hψ⟩ := homeomorphisms.exists_vertex (𝟙 J)
  have h := nonempty_homotopy_vertex H (S.homeo x y J J) (S.homeo_vertex x y f φ hφ)
    (S.homeo_vertex x y (𝟙 J) ψ hψ)
  rwa [CategoryTheory.Functor.map_id] at h

/-- Some collar map that makes room at the last end acts by a map homotopic to the identity. -/
theorem exists_homotopy_above (x y : Obj) {a b c : ℝ} (hab : a < b) (hbc : b ≤ c) :
    ∃ s : OneBall.mk (hab.trans_le hbc) ⟶ .mk hab, Nonempty (Homotopy
      (GluingMap.padAbove (comp x y y) (product y) hab hbc ≫ (hom x y).map s) (𝟙 _)) := by
  obtain ⟨v, ⟨H⟩⟩ := collarMaps.exists_contraction (.mk hab)
  obtain ⟨s, φ, hφ⟩ := collarMaps.exists_last hab hbc
  refine ⟨s, ?_⟩
  have h := nonempty_homotopy_vertex H (S.collar x y _) (S.collar_vertex x y le_rfl hab hbc s φ hφ)
    (S.collar_vertex x y le_rfl hab le_rfl (𝟙 _)
      ⟨intervalEmbeddings.id ∅ _, fun _ => .inl (.of_forall fun _ => rfl)⟩
      fun _ _ _ h => Subtype.ext h)
  simpa using h

/-- Some collar map that makes room at the first end acts by a map homotopic to the identity. -/
theorem exists_homotopy_below (x y : Obj) {a b c : ℝ} (hab : a ≤ b) (hbc : b < c) :
    ∃ s : OneBall.mk (hab.trans_lt hbc) ⟶ .mk hbc, Nonempty (Homotopy
      (GluingMap.padBelow (comp x x y) (product x) hab hbc ≫ (hom x y).map s) (𝟙 _)) := by
  obtain ⟨v, ⟨H⟩⟩ := collarMaps.exists_contraction (.mk hbc)
  obtain ⟨s, φ, hφ⟩ := collarMaps.exists_first hab hbc
  refine ⟨s, ?_⟩
  have h := nonempty_homotopy_vertex H (S.collar x y _) (S.collar_vertex x y hab hbc le_rfl s φ hφ)
    (S.collar_vertex x y le_rfl hbc le_rfl (𝟙 _)
      ⟨intervalEmbeddings.id ∅ _, fun _ => .inl (.of_forall fun _ => rfl)⟩
      fun _ _ _ h => Subtype.ext h)
  simpa using h

/-- Single embeddings of the unit interval in itself act by maps homotopic to the identity. -/
theorem nonempty_homotopy (comp_natural : ∀ x y z, GluingMap.IsNatural (comp x y z))
    (product_map : ∀ (x : Obj) {J J' : OneBall} (f : J ⟶ J'),
      product x J ≫ (hom x x).map f = product x J')
    (x y : Obj) {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1) (f : OneBall.unit ⟶ .mk hab) :
    Nonempty (Homotopy ((hom x y).map f ≫ GluingMap.padAbove (comp x y y) (product y) hab hb ≫
      GluingMap.padBelow (comp x x y) (product x) ha (hab.trans_le hb)) (𝟙 _)) := by
  obtain ⟨a', b', ha', hb', s, hs⟩ := OneBall.exists_extension ha hab hb f
  obtain ⟨r, ⟨h⟩⟩ := S.exists_homotopy_above x y zero_lt_one hb'
  obtain ⟨r', ⟨h'⟩⟩ := S.exists_homotopy_below x y ha' (zero_lt_one.trans_le hb')
  obtain ⟨g, rfl⟩ : ∃ g : OneBall.unit ⟶ .unit, s = r' ≫ r ≫ g := by
    have := OneBall.isIso (r' ≫ r)
    exact ⟨inv (r' ≫ r) ≫ s, by rw [← Category.assoc, IsIso.hom_inv_id_assoc]⟩
  obtain ⟨k⟩ := S.nonempty_homotopy_map x y g
  have e := GluingMap.pad_map (comp_natural x y y) (comp_natural x x y) (product_map y)
    (product_map x) ha' zero_lt_one hb' ha hab hb f _ hs
  simp only [GluingMap.pad, Functor.map_comp, Category.assoc] at e
  refine ⟨(Homotopy.ofEq ?_).trans (((h'.compRight ((hom x y).map r ≫ (hom x y).map g)).compLeft
    (GluingMap.padAbove (comp x y y) (product y) zero_lt_one hb')).trans ((Homotopy.ofEq ?_).trans
      ((h.compRight ((hom x y).map g)).trans ((Homotopy.ofEq (Category.id_comp _)).trans k))))⟩
  · rw [← e, Category.assoc]
  · rw [Category.id_comp, Category.assoc]

omit S in
/-- The actions are unique up to homotopy. -/
theorem nonempty_homotopy_separate (S S' : SeparateActions comp product) :
    (∀ x y J J', Nonempty (Homotopy (S.homeo x y J J') (S'.homeo x y J J'))) ∧
      ∀ x y J, Nonempty (Homotopy (S.collar x y J) (S'.collar x y J)) := by
  refine ⟨fun x y J J' => ?_, fun x y J => ?_⟩
  · obtain ⟨v, ⟨H⟩⟩ := homeomorphisms.exists_contraction J J'
    obtain ⟨f⟩ := OneBall.nonempty_hom J J'
    obtain ⟨φ, hφ⟩ := homeomorphisms.exists_vertex f
    exact nonempty_homotopy_of_vertex_eq H
      ((S.homeo_vertex x y f φ hφ).trans (S'.homeo_vertex x y f φ hφ).symm)
  · obtain ⟨v, ⟨H⟩⟩ := collarMaps.exists_contraction J
    have h (S : SeparateActions comp product) := S.collar_vertex x y le_rfl J.2 le_rfl (𝟙 J)
      ⟨intervalEmbeddings.id ∅ J, fun _ => .inl (.of_forall fun _ => rfl)⟩
      fun _ _ _ h => Subtype.ext h
    exact nonempty_homotopy_of_vertex_eq H ((h S).trans (h S').symm)

/-- Homeomorphisms and collar maps that act **apart** are those of an A∞ `1`-category: its action of
the chains on all embeddings restricts, up to homotopy, to the two given actions.  So these are
associative up to coherent homotopy, also together, and compatible with composition. -/
theorem exists_aInfinityCategory (comp_natural : ∀ x y z, GluingMap.IsNatural (comp x y z))
    (comp_assoc : ∀ (x y z t : Obj) {a b c d : ℝ} (hab : a < b) (hbc : b < c) (hcd : c < d),
      comp x y z hab hbc ▷ _ ≫ comp x z t (hab.trans hbc) hcd =
        (α_ _ _ _).hom ≫ _ ◁ comp y z t hbc hcd ≫ comp x y t hab (hbc.trans hcd))
    (product_map : ∀ (x : Obj) {J J' : OneBall} (f : J ⟶ J'),
      product x J ≫ (hom x x).map f = product x J')
    (product_comp : ∀ (x : Obj) {a b c : ℝ} (hab : a < b) (hbc : b < c),
      (λ_ _).inv ≫ (product x _ ⊗ₘ product x _) ≫ comp x x x hab hbc = product x _) :
    ∃ A : AInfinityCategory hom, A.comp = comp ∧ A.product = product ∧
      (∀ x y J J', Nonempty (Homotopy (A.extend.separate.homeo x y J J') (S.homeo x y J J'))) ∧
        ∀ x y J, Nonempty (Homotopy (A.extend.separate.collar x y J) (S.collar x y J)) := by
  obtain ⟨A, rfl, rfl⟩ := AInfinityCategory.exists_of_homotopy comp comp_natural comp_assoc product
    product_map product_comp (S.nonempty_homotopy comp_natural product_map)
  exact ⟨A, rfl, rfl, nonempty_homotopy_separate A.extend.separate S⟩

end SeparateActions

end PLBlob

end
