import Canon.Lemmas.SatakeTheory.RankOne.DerivedGeometry.SupportConditions.ChartAtlas.DiscretePoints

/-!
# Edges into points over discrete animated algebras

In a left fibration over animated algebras with an initial point, a point over a discrete algebra
receives an edge from another point for every map of `π₀` compatible with the maps from the
initial point, and the edge has that map.

See more: Ben-Zvi–Francis–Nadler, Proposition 3.19.

## Main results

* `DerivedGeometry.exists_edge_pointMap_eq`: the edge.
* `DerivedGeometry.exists_edge_pointMap_eq_of_mem`: in an upward closed set of points.
-/

universe u

open CategoryTheory Simplicial Opposite SSet InfinityCat

noncomputable section

namespace SatakeTheory.RankOne.DerivedGeometry

open _root_.DerivedGeometry

variable {k : Type u} [CommRing k] {P : SSet.{u + 1}} {p : P ⟶ animatedAlgebras k}

/-- A point over a discrete animated algebra is equivalent to one over an algebra itself. -/
theorem exists_isInvertibleEdge_discretePoint (hp : leftFibrations p) (y : P _⦋0⦌)
    (hy : p.app _ y ∈ discreteAnimatedObjects k) :
    ∃ (y' : DiscretePoint p) (i : Edge y y'.pt), InfinityCat.IsInvertibleEdge i := by
  have := animatedAlgebras.quasicategory k
  obtain ⟨c, e, he⟩ : ∃ (c : _) (e : Edge ((animatedAlgebras.ofAlgebraFunctor k).app _ c)
      (p.app _ y)), InfinityCat.IsInvertibleEdge e := by
    have h : p.app _ y ∈
        (essentialImage (animatedAlgebras.ofAlgebraFunctor k)).obj (op ⦋0⦌) := by
      rw [essentialImage_ofAlgebraFunctor]
      exact (vertex_mem_fullSubcomplex_iff (p.app _ y)).2 hy
    exact (vertex_mem_fullSubcomplex_iff (p.app _ y)).1 h
  obtain ⟨I⟩ := he.nonempty_invStruct
  obtain ⟨y', i, hy', hi⟩ := hp.exists_edge_lift y I.inv
  refine ⟨⟨y', nerveEquiv c, hy'.trans (congrArg _ (nerveEquiv.symm_apply_apply c).symm)⟩, i, ?_⟩
  have := quasicategory_of_leftFibrations hp
  exact (isInvertibleEdge_iff_edge i).2 (hp.isInvertibleEdge_of_map
    (hi ▸ (isInvertibleEdge_iff_edge I.inv).1
      ⟨_, _, ⟨I.invHomId⟩, ⟨I.homInvId⟩⟩))

/-- The map of rings of an edge, with another name for its end. -/
private theorem edgeMap_comp_eqToHom {D : SSet.{u + 1}} (F : D ⟶ nerve (CommAlgCat.{u} k))
    {x y y' : D _⦋0⦌} (h : y = y') (g : Edge x y) :
    edgeMap F g ≫ eqToHom (congrArg (fun z ↦ pointRing F (𝟙 _) z) h) =
      InfinityCat.NerveEdge.hom ((g.map F).ofEq rfl (congrArg (F.app _) h)) := by
  subst h
  rw [eqToHom_refl, Category.comp_id]
  exact congrArg nerve.homEquiv (Edge.ext rfl)

/-- **An edge into a point over a discrete algebra realises a map of `π₀`** compatible with the
maps from an initial point. -/
theorem exists_edge_pointMap_eq (hp : leftFibrations p) {a z y : P _⦋0⦌}
    (ha : IsStronglyInitial a) (hy : p.app _ y ∈ discreteAnimatedObjects k) (ea : Edge a z)
    (eb : Edge a y) (φ : pointRing (animatedAlgebras.piZero k) p z ⟶
      pointRing (animatedAlgebras.piZero k) p y)
    (h : pointMap (animatedAlgebras.piZero k) p ea ≫ φ =
      pointMap (animatedAlgebras.piZero k) p eb) :
    ∃ g : Edge z y, pointMap (animatedAlgebras.piZero k) p g = φ := by
  obtain ⟨hA, hN, ⟨adj⟩⟩ := exists_adjunction_piZero (k := k)
  have := animatedAlgebras.quasicategory k
  have := quasicategory_of_leftFibrations hp
  obtain ⟨y', i, hi⟩ := exists_isInvertibleEdge_discretePoint hp y hy
  obtain ⟨w, hw, e, he⟩ := exists_edge_discretePoint hp z
    (φ ≫ pointMap (animatedAlgebras.piZero k) p i ≫ y'.ringIso.hom)
  let w' : DiscretePoint p := ⟨w, y'.R, hw⟩
  obtain ⟨aw, haw⟩ := TwoCells.exists_homMk_eq
    (Truncated.HomotopyCategory.homMk (V := (truncation 2).obj P) ea.toTruncated ≫
      Truncated.HomotopyCategory.homMk e.toTruncated)
  obtain ⟨t₁⟩ := (TwoCells.nonempty_compStruct_iff ea e aw).2 haw.symm
  obtain ⟨ay, hay⟩ := TwoCells.exists_homMk_eq
    (Truncated.HomotopyCategory.homMk (V := (truncation 2).obj P) eb.toTruncated ≫
      Truncated.HomotopyCategory.homMk i.toTruncated)
  obtain ⟨t₂⟩ := (TwoCells.nonempty_compStruct_iff eb i ay).2 hay.symm
  have pc : ∀ {x x' x'' : P _⦋0⦌} {f : Edge x x'} {f' : Edge x' x''} {f'' : Edge x x''},
      Edge.CompStruct f f' f'' → pointMap (animatedAlgebras.piZero k) p f ≫
        pointMap (animatedAlgebras.piZero k) p f' = pointMap (animatedAlgebras.piZero k) p f'' :=
    fun t => nerve.homEquiv_comp (t.map (p ≫ animatedAlgebras.piZero k))
  have key : pointMap (animatedAlgebras.piZero k) p aw ≫ w'.ringIso.hom =
      pointMap (animatedAlgebras.piZero k) p ay ≫ y'.ringIso.hom := by
    rw [← pc t₁, ← pc t₂, Category.assoc,
      Category.assoc, he, reassoc_of% h]
  obtain ⟨v, hv⟩ := adj.exists_edge_of_pointHom_eq hp ha aw ay (b := nerveEquiv.symm y'.R) hw
    y'.over (congrArg (· ≫ adj.counitHom _)
      ((edgeMap_comp_eqToHom _ hw (aw.map p)).symm.trans (Eq.trans
        ((cancel_mono (discreteRingIso y'.R).hom).1
          ((Category.assoc _ _ _).trans (key.trans (Category.assoc _ _ _).symm)))
        (edgeMap_comp_eqToHom _ y'.over (ay.map p)))))
  have hv' : DiscretePoint.hom (x := w') (y := y') v = 𝟙 y'.R :=
    DiscretePoint.hom_eq_of_edge (x := w') (y := y') (hv.trans
      (congrArg Edge.edge (((congrArg
        (Edge.map · (animatedAlgebras.ofAlgebraFunctor k)) (nerve.edgeMk_id y'.R)).trans
          (Edge.map_id _ _))) : (discreteEdge (𝟙 y'.R)).edge = _).symm)
  obtain ⟨I⟩ := hi.nonempty_invStruct
  obtain ⟨g₁, hg₁⟩ := TwoCells.exists_homMk_eq
    (Truncated.HomotopyCategory.homMk (V := (truncation 2).obj P) e.toTruncated ≫
      Truncated.HomotopyCategory.homMk v.toTruncated)
  obtain ⟨s₁⟩ := (TwoCells.nonempty_compStruct_iff e v g₁).2 hg₁.symm
  obtain ⟨g, hg⟩ := TwoCells.exists_homMk_eq
    (Truncated.HomotopyCategory.homMk (V := (truncation 2).obj P) g₁.toTruncated ≫
      Truncated.HomotopyCategory.homMk I.inv.toTruncated)
  obtain ⟨s₂⟩ := (TwoCells.nonempty_compStruct_iff g₁ I.inv g).2 hg.symm
  refine ⟨g, ?_⟩
  have hvm : w'.ringIso.inv ≫ pointMap (animatedAlgebras.piZero k) p v ≫ y'.ringIso.hom = 𝟙 _ := hv'
  rw [← pc s₂, ← pc s₁, Category.assoc,
    show pointMap (animatedAlgebras.piZero k) p v = w'.ringIso.hom ≫ y'.ringIso.inv from by
      rwa [Iso.inv_comp_eq, Category.comp_id, ← Iso.eq_comp_inv] at hvm]
  simp only [w', Category.assoc]
  rw [reassoc_of% he, Iso.hom_inv_id_assoc]
  have := pc I.homInvId
  rw [show pointMap (animatedAlgebras.piZero k) p (Edge.id y) = 𝟙 _ from
    (congrArg nerve.homEquiv (Edge.map_id _ _)).trans (nerve.homEquiv_id _)] at this
  simp only [this, Category.comp_id]

/-- Realisation of maps by edges descends along a map of simplicial sets. -/
theorem exists_edge_pointMap_map {Y Z W : SSet.{u + 1}} (π : W ⟶ nerve (CommAlgCat.{u} k))
    (f : Y ⟶ Z) (r : Z ⟶ W) {o z y : Y _⦋0⦌} (a : Edge o z) (b : Edge o y)
    {o₀ z₀ y₀ : Z _⦋0⦌} (ho : f.app _ o = o₀) (hz : f.app _ z = z₀) (hy : f.app _ y = y₀)
    {ea : Edge o₀ z₀} {eb : Edge o₀ y₀} (ha : f.app _ a.edge = ea.edge)
    (hb : f.app _ b.edge = eb.edge)
    (H : ∀ φ, pointMap π (f ≫ r) a ≫ φ = pointMap π (f ≫ r) b →
      ∃ g : Edge z y, pointMap π (f ≫ r) g = φ)
    (φ : pointRing π r z₀ ⟶ pointRing π r y₀) (h : pointMap π r ea ≫ φ = pointMap π r eb) :
    ∃ g : Edge z₀ y₀, pointMap π r g = φ := by
  subst ho hz hy
  obtain rfl : a.map f = ea := Edge.ext ha
  obtain rfl : b.map f = eb := Edge.ext hb
  obtain ⟨g, hg⟩ := H φ h
  exact ⟨g.map f, hg⟩

/-- The same in an upward closed set of points with an initial point. -/
theorem exists_edge_pointMap_eq_of_mem (hp : leftFibrations p) {U : Set (P _⦋0⦌)}
    (hU : ∀ x x', Edge x x' → x ∈ U → x' ∈ U) {o z y : P _⦋0⦌}
    (ho : o ∈ (InfinityCat.fullSubcomplex P U).obj (op ⦋0⦌))
    (hinit : IsStronglyInitial (X := (InfinityCat.fullSubcomplex P U : SSet.{u + 1})) ⟨o, ho⟩)
    (hy : p.app _ y ∈ discreteAnimatedObjects k) (ea : Edge o z) (eb : Edge o y)
    (φ : pointRing (animatedAlgebras.piZero k) p z ⟶ pointRing (animatedAlgebras.piZero k) p y)
    (h : pointMap (animatedAlgebras.piZero k) p ea ≫ φ =
      pointMap (animatedAlgebras.piZero k) p eb) :
    ∃ g : Edge z y, pointMap (animatedAlgebras.piZero k) p g = φ := by
  let ι := (InfinityCat.fullSubcomplex P U).ι
  have hq : leftFibrations (ι ≫ p) := MorphismProperty.comp_mem SSet.leftHornInclusions.{u + 1}.rlp
    _ _ (leftFibrations_fullSubcomplex_ι U hU) hp
  have hoU := (vertex_mem_fullSubcomplex_iff _).1 ho
  have hzU := hU _ _ ea hoU
  have hyU := hU _ _ eb hoU
  let a : Edge (X := (InfinityCat.fullSubcomplex P U : SSet.{u + 1})) ⟨o, ho⟩
      ⟨z, (vertex_mem_fullSubcomplex_iff _).2 hzU⟩ :=
    Edge.mk ⟨ea.edge, edge_mem_fullSubcomplex_of_mem ea hoU hzU⟩ (Subtype.ext ea.src_eq)
      (Subtype.ext ea.tgt_eq)
  let b : Edge (X := (InfinityCat.fullSubcomplex P U : SSet.{u + 1})) ⟨o, ho⟩
      ⟨y, (vertex_mem_fullSubcomplex_iff _).2 hyU⟩ :=
    Edge.mk ⟨eb.edge, edge_mem_fullSubcomplex_of_mem eb hoU hyU⟩ (Subtype.ext eb.src_eq)
      (Subtype.ext eb.tgt_eq)
  have hy' : (ι ≫ p).app _ (⟨y, (vertex_mem_fullSubcomplex_iff _).2 hyU⟩ :
      (InfinityCat.fullSubcomplex P U : SSet.{u + 1}) _⦋0⦌) ∈ discreteAnimatedObjects k := hy
  exact exists_edge_pointMap_map (animatedAlgebras.piZero k) ι p a b (ea := ea) (eb := eb) rfl rfl
    rfl rfl rfl (exists_edge_pointMap_eq hq hinit hy' a b) φ h

end SatakeTheory.RankOne.DerivedGeometry
