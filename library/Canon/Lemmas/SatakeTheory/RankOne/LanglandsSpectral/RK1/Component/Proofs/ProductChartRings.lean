import Canon.Lemmas.DerivedGeometry.QCohSmall.BasicOpens
import Canon.Lemmas.SatakeTheory.RankOne.DerivedGeometry.AffineMorphism.PathFibreProductOpens
import Canon.Lemmas.SatakeTheory.RankOne.DerivedGeometry.PerfectStacks.DiscreteTargets

/-!
# Rings of affine opens of strict products

The point corepresenting a pair of corepresented parts of two left fibrations over animated
algebras has as `π₀` the coproduct of the `π₀` of the two corepresenting points, as its maps to a
discrete algebra are the pairs of maps.  So it is of finite type when both are.

Original citation: Görtz, Wedhorn, Algebraic geometry I.
See more: Stacks Project, Lemma 26.17.2.

## Main results

* `LanglandsSpectral.RK1.ProductCharts.finiteType_pointRing_of_pair`: finite type.
-/

universe u

open CategoryTheory Limits Simplicial Opposite SSet InfinityCat DerivedGeometry
  SatakeTheory.RankOne.DerivedGeometry

noncomputable section

namespace SatakeTheory.RankOne.LanglandsSpectral.RK1.ProductCharts

variable {k : Type u} [CommRing k]

/-- An algebra with the universal property of a coproduct of two finitely generated algebras is
finitely generated. -/
theorem finiteType_of_existsUnique {A B R : CommAlgCat.{u} k} (α : A ⟶ R) (β : B ⟶ R)
    (hex : ∀ (T : CommAlgCat.{u} k) (f : A ⟶ T) (g : B ⟶ T), ∃ φ : R ⟶ T, α ≫ φ = f ∧ β ≫ φ = g)
    (huniq : ∀ (T : CommAlgCat.{u} k) (φ ψ : R ⟶ T), α ≫ φ = α ≫ ψ → β ≫ φ = β ≫ ψ → φ = ψ)
    (hA : Algebra.FiniteType k A) (hB : Algebra.FiniteType k B) : Algebra.FiniteType k R := by
  let S : Subalgebra k R := α.hom.range ⊔ β.hom.range
  obtain ⟨φ, hα, hβ⟩ := hex (CommAlgCat.of k S)
    (CommAlgCat.ofHom (α.hom.codRestrict S fun x => Algebra.mem_sup_left ⟨x, rfl⟩))
    (CommAlgCat.ofHom (β.hom.codRestrict S fun x => Algebra.mem_sup_right ⟨x, rfl⟩))
  have h : φ ≫ CommAlgCat.ofHom S.val = 𝟙 R := by
    refine huniq R _ _ ?_ ?_ <;>
    · rw [← Category.assoc, Category.comp_id]
      first | rw [hα] | rw [hβ]
      rfl
  have hS : S = ⊤ := eq_top_iff.2 fun x _ =>
    Eq.subst (motive := fun y => y ∈ S) (congrArg (fun m : R ⟶ R => m.hom x) h) (φ.hom x : S).2
  refine ⟨hS ▸ Subalgebra.FG.sup ?_ ?_⟩
  · rw [← Algebra.map_top]; exact hA.out.map _
  · rw [← Algebra.map_top]; exact hB.out.map _

variable {L P : SSet.{u + 1}} {q : L ⟶ animatedAlgebras k} {p : P ⟶ animatedAlgebras k}
  {r : L ⟶ P}

/-- The map of `π₀` from a point to a point mapping to the end of an edge out of it. -/
def componentMap (hr : r ≫ p = q) {a : P _⦋0⦌} {w : L _⦋0⦌} (e : SSet.Edge a (r.app _ w)) :
    pointRing (animatedAlgebras.piZero k) p a ⟶ pointRing (animatedAlgebras.piZero k) q w :=
  pointMap (animatedAlgebras.piZero k) p e ≫ eqToHom (by subst hr; rfl)

/-- The maps of the components are natural along edges of pairs. -/
theorem componentMap_comp (hr : r ≫ p = q) {U : Set (P _⦋0⦌)} {a : P _⦋0⦌}
    {ha : a ∈ (InfinityCat.fullSubcomplex P U).obj (op ⦋0⦌)}
    (hinit : IsStronglyInitial (X := (InfinityCat.fullSubcomplex P U : SSet.{u + 1})) ⟨a, ha⟩)
    {w w' : L _⦋0⦌} (hw : r.app _ w ∈ U) (hw' : r.app _ w' ∈ U)
    (e : SSet.Edge a (r.app _ w)) (g : SSet.Edge w w') (e' : SSet.Edge a (r.app _ w')) :
    componentMap hr e ≫ pointMap (animatedAlgebras.piZero k) q g = componentMap hr e' := by
  subst hr
  change pointMap _ p e ≫ pointMap _ p (g.map r) = pointMap _ p e'
  exact pointMap_comp_of_mem hinit hw hw' e (g.map r) e'

/-- At a point over a discrete algebra the map of a component is that of the component. -/
theorem componentMap_ringIso (hr : r ≫ p = q) {a : P _⦋0⦌} (z : DiscretePoint q)
    (e : SSet.Edge a (r.app _ z.pt)) :
    componentMap hr e ≫ z.ringIso.hom =
      pointMap (animatedAlgebras.piZero k) p e ≫ (z.map r hr).ringIso.hom := by
  subst hr
  rfl

/-- A pushed point whose components receive equal maps from an initial point is joined to the other
one by an edge over the identity. -/
theorem exists_edge_over_id (hp : leftFibrations p) {U : Set (P _⦋0⦌)}
    (hU : ∀ x x', SSet.Edge x x' → x ∈ U → x' ∈ U) {a : P _⦋0⦌}
    {ha : a ∈ (InfinityCat.fullSubcomplex P U).obj (op ⦋0⦌)}
    (hinit : IsStronglyInitial (X := (InfinityCat.fullSubcomplex P U : SSet.{u + 1})) ⟨a, ha⟩)
    (T : CommAlgCat.{u} k) {x y : P _⦋0⦌} (hx : p.app _ x = discreteVertex T)
    (hy : p.app _ y = discreteVertex T) (ex : SSet.Edge a x) (ey : SSet.Edge a y)
    (h : pointMap (animatedAlgebras.piZero k) p ex ≫
        (DiscretePoint.ringIso ⟨x, T, hx⟩).hom =
      pointMap (animatedAlgebras.piZero k) p ey ≫ (DiscretePoint.ringIso ⟨y, T, hy⟩).hom) :
    ∃ g : SSet.Edge x y, p.app _ g.edge = (discreteEdge (𝟙 T)).edge := by
  let x₀ : DiscretePoint p := ⟨x, T, hx⟩
  let y₀ : DiscretePoint p := ⟨y, T, hy⟩
  obtain ⟨g, hg⟩ := exists_edge_pointMap_eq_of_mem hp hU ha hinit
    (hy ▸ ofAlgebraFunctor_mem_discreteAnimatedObjects k _) ex ey
    (x₀.ringIso.hom ≫ y₀.ringIso.inv)
    (by rw [← Category.assoc, h, Category.assoc, Iso.hom_inv_id, Category.comp_id])
  obtain ⟨g', hg', -⟩ := DiscretePoint.exists_edge_over hp (x := x₀) (y := y₀) g
  refine ⟨g', hg'.trans ?_⟩
  rw [show DiscretePoint.hom (x := x₀) (y := y₀) g = 𝟙 T by
    rw [DiscretePoint.hom, hg, Category.assoc, Iso.inv_hom_id, Category.comp_id, Iso.inv_hom_id]]

variable {X Y : SSet.{u + 1}} {pX : X ⟶ animatedAlgebras k} {pY : Y ⟶ animatedAlgebras k}
  {PX : Set (X _⦋0⦌)} {PY : Set (Y _⦋0⦌)}

/-- **The ring of a corepresented pair of finite type rings is of finite type.** -/
theorem finiteType_pointRing_of_pair (hX : leftFibrations pX) (hY : leftFibrations pY)
    (hXu : ∀ x x', SSet.Edge x x' → x ∈ PX → x' ∈ PX)
    (hYu : ∀ x x', SSet.Edge x x' → x ∈ PY → x' ∈ PY)
    {a : (InfinityCat.fullSubcomplex X PX : SSet.{u + 1}) _⦋0⦌} (ha : IsStronglyInitial a)
    {b : (InfinityCat.fullSubcomplex Y PY : SSet.{u + 1}) _⦋0⦌} (hb : IsStronglyInitial b)
    {w : (InfinityCat.fullSubcomplex (pullback pX pY)
      {z | (pullback.fst pX pY).app _ z ∈ PX ∧ (pullback.snd pX pY).app _ z ∈ PY} :
        SSet.{u + 1}) _⦋0⦌} (hw : IsStronglyInitial w)
    (hfa : Algebra.FiniteType k (pointRing (animatedAlgebras.piZero k) pX a.1))
    (hfb : Algebra.FiniteType k (pointRing (animatedAlgebras.piZero k) pY b.1)) :
    Algebra.FiniteType k
      (pointRing (animatedAlgebras.piZero k) (pullback.snd pX pY ≫ pY) w.1) := by
  have hr : pullback.fst pX pY ≫ pX = pullback.snd pX pY ≫ pY := pullback.condition
  have hq : leftFibrations (pullback.snd pX pY ≫ pY) :=
    MorphismProperty.comp_mem leftHornInclusions.rlp _ _
      (MorphismProperty.pullback_snd (P := leftHornInclusions.rlp) pX pY hX) hY
  obtain ⟨hwX, hwY⟩ := (vertex_mem_fullSubcomplex_iff _).1 w.2
  obtain ⟨ea⟩ := nonempty_edge_of_mem ha hwX
  obtain ⟨eb⟩ := nonempty_edge_of_mem hb hwY
  refine finiteType_of_existsUnique (componentMap hr ea) (componentMap rfl eb)
    (fun T f g => ?_) (fun T φ ψ hφ hψ => ?_) hfa hfb
  · obtain ⟨x, hx, ex, hex⟩ := exists_edge_discretePoint hX a.1 f
    obtain ⟨y, hy, ey, hey⟩ := exists_edge_discretePoint hY b.1 g
    obtain ⟨z, hzx, hzy⟩ : ∃ z : (pullback pX pY : SSet.{u + 1}) _⦋0⦌,
        (pullback.fst pX pY).app _ z = x ∧ (pullback.snd pX pY).app _ z = y :=
      ⟨ArrowVertex.pullbackSimplex x y (hx.trans hy.symm), ArrowVertex.fst_pullbackSimplex _ _ _,
        ArrowVertex.snd_pullbackSimplex _ _ _⟩
    subst hzx hzy
    have hxm := hXu _ _ ex ((vertex_mem_fullSubcomplex_iff _).1 a.2)
    have hym := hYu _ _ ey ((vertex_mem_fullSubcomplex_iff _).1 b.2)
    have hz : (pullback.snd pX pY ≫ pY).app _ z = discreteVertex T := by
      rw [NatTrans.comp_app_apply, hy]
    obtain ⟨e⟩ := nonempty_edge_of_mem hw (show z ∈ _ from ⟨hxm, hym⟩)
    let z₀ : DiscretePoint (pullback.snd pX pY ≫ pY) := ⟨z, T, hz⟩
    refine ⟨pointMap (animatedAlgebras.piZero k) _ e ≫ z₀.ringIso.hom, ?_, ?_⟩
    · rw [← Category.assoc, componentMap_comp hr ha hwX hxm ea e ex]
      exact (componentMap_ringIso hr z₀ ex).trans hex
    · rw [← Category.assoc, componentMap_comp rfl hb hwY hym eb e ey]
      exact (componentMap_ringIso rfl z₀ ey).trans hey
  obtain ⟨z, hz, d, hd⟩ := exists_edge_discretePoint hq w.1 φ
  obtain ⟨z', hz', d', hd'⟩ := exists_edge_discretePoint hq w.1 ψ
  let z₀ : DiscretePoint (pullback.snd pX pY ≫ pY) := ⟨z, T, hz⟩
  let z₁ : DiscretePoint (pullback.snd pX pY ≫ pY) := ⟨z', T, hz'⟩
  have hzX := hXu _ _ (d.map (pullback.fst pX pY)) hwX
  have hzY := hYu _ _ (d.map (pullback.snd pX pY)) hwY
  have hzX' := hXu _ _ (d'.map (pullback.fst pX pY)) hwX
  have hzY' := hYu _ _ (d'.map (pullback.snd pX pY)) hwY
  obtain ⟨a₀⟩ := nonempty_edge_of_mem ha hzX
  obtain ⟨a₁⟩ := nonempty_edge_of_mem ha hzX'
  obtain ⟨b₀⟩ := nonempty_edge_of_mem hb hzY
  obtain ⟨b₁⟩ := nonempty_edge_of_mem hb hzY'
  obtain ⟨gX, hgX⟩ := exists_edge_over_id hX hXu ha T (z₀.map _ hr).over (z₁.map _ hr).over a₀ a₁
    (by
      refine ((componentMap_ringIso hr z₀ a₀).symm.trans ?_).trans (componentMap_ringIso hr z₁ a₁)
      rw [← componentMap_comp hr ha hwX hzX ea d a₀, ← componentMap_comp hr ha hwX hzX' ea d' a₁,
        Category.assoc, Category.assoc, hd, hd', hφ])
  obtain ⟨gY, hgY⟩ := exists_edge_over_id hY hYu hb T (z₀.map _ rfl).over (z₁.map _ rfl).over b₀ b₁
    (by
      refine ((componentMap_ringIso rfl z₀ b₀).symm.trans ?_).trans
        (componentMap_ringIso rfl z₁ b₁)
      rw [← componentMap_comp rfl hb hwY hzY eb d b₀, ← componentMap_comp rfl hb hwY hzY' eb d' b₁,
        Category.assoc, Category.assoc, hd, hd', hψ])
  obtain ⟨s, hsX, hsY⟩ : ∃ s : (pullback pX pY : SSet.{u + 1}) _⦋1⦌,
      (pullback.fst pX pY).app _ s = gX.edge ∧ (pullback.snd pX pY).app _ s = gY.edge :=
    ⟨ArrowVertex.pullbackSimplex gX.edge gY.edge (hgX.trans hgY.symm),
      ArrowVertex.fst_pullbackSimplex _ _ _,
      ArrowVertex.snd_pullbackSimplex _ _ _⟩
  have hext : ∀ {n : ℕ} {s t : (pullback pX pY : SSet.{u + 1}) _⦋n⦌},
      (pullback.fst pX pY).app _ s = (pullback.fst pX pY).app _ t →
      (pullback.snd pX pY).app _ s = (pullback.snd pX pY).app _ t → s = t := fun {n s t} h h' =>
    ((Types.isPullback_iff _ _ _ _).1 ((IsPullback.of_hasPullback pX pY).map
      ((CategoryTheory.evaluation _ _).obj (op ⦋n⦌)))).2.1 _ _ ⟨h, h'⟩
  let g : SSet.Edge z z' := SSet.Edge.mk s
    (hext (by rw [δ_naturality_apply, hsX, gX.src_eq]; rfl)
      (by rw [δ_naturality_apply, hsY, gY.src_eq]; rfl))
    (hext (by rw [δ_naturality_apply, hsX, gX.tgt_eq]; rfl)
      (by rw [δ_naturality_apply, hsY, gY.tgt_eq]; rfl))
  have hg : DiscretePoint.hom (x := z₀) (y := z₁) g = 𝟙 T :=
    DiscretePoint.hom_eq_of_edge ((congrArg (pY.app _) hsY).trans hgY)
  have hg' : pointMap (animatedAlgebras.piZero k) (pullback.snd pX pY ≫ pY) g ≫
      z₁.ringIso.hom = z₀.ringIso.hom := by
    rw [DiscretePoint.hom, Iso.inv_comp_eq, Category.comp_id] at hg
    exact hg
  rw [← hd, ← hd', ← pointMap_comp_of_mem (p := pullback.snd pX pY ≫ pY) hw
    (show z ∈ _ from ⟨hzX, hzY⟩) (show z' ∈ _ from ⟨hzX', hzY'⟩) d g d', Category.assoc, hg']

end SatakeTheory.RankOne.LanglandsSpectral.RK1.ProductCharts

end
