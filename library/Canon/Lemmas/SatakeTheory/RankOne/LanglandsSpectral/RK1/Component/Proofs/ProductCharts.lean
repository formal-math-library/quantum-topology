import Canon.DerivedGeometry.PrestackProduct
import Canon.Lemmas.DerivedGeometry.PrincipalOpens.Basic
import Canon.Lemmas.SatakeTheory.RankOne.Bridge.Proofs.DerivedGeometry.ProperPushforward.FibreProductCover
import Canon.Lemmas.SatakeTheory.RankOne.DerivedGeometry.AffineOpenPoints
import Canon.Lemmas.SatakeTheory.RankOne.DerivedGeometry.PerfectStacks.Proofs.SchemeChartSystem
import Canon.Lemmas.SatakeTheory.RankOne.LanglandsSpectral.RK1.Component.Proofs.ProductChartRings
import Canon.Lemmas.SatakeTheory.RankOne.LanglandsStatement.RankOne.Proofs.DerivedPointModel.PointSplitting

/-!
# Charts of finite type of products and of the derived point

Products of prestacks with finitely many affine charts of finite type have such charts, the pairs
of charts.  The self-intersection of a point of the affine line is one such chart: the ring of
classes of degree zero is a field with a point over the ground field, so it is that field.

Original citation: Görtz, Wedhorn, Algebraic geometry I.
See more: Stacks Project, Lemma 26.17.4; Drinfeld and Gaitsgory, On some finiteness questions for
algebraic stacks, arXiv:1108.5351, Definition 3.1.9.

## Main results

* `LanglandsSpectral.RK1.exists_finite_charts_prod`: products.
* `LanglandsSpectral.RK1.exists_finite_charts_pointSelfIntersection`: the derived point.
-/

universe u

open CategoryTheory Limits Simplicial Opposite SSet InfinityCat
open DerivedGeometry SatakeTheory.RankOne.DerivedGeometry DerivedGeometry.Prestack
  SatakeTheory.RankOne.DerivedGeometry.Prestack DerivedGeometry.PerfectStacks
  SatakeTheory.RankOne.DerivedGeometry.PerfectStacks

noncomputable section

namespace SatakeTheory.RankOne.LanglandsSpectral.RK1

attribute [local instance] DivisionRing.toRatAlgebra

variable {k : Type u} [Field k] [CharZero k]

/-- The pair of two affine opens with rings of finite type is an affine open with such a ring, at
a dg point, under every pair of points under the two. -/
theorem exists_chart_prod {X Y : Prestack k} {a : X.points _⦋0⦌} {b : Y.points _⦋0⦌}
    (ha : IsAffineOpenPoint X a) (hb : IsAffineOpenPoint Y b)
    (hfa : Algebra.FiniteType k (pointRing (animatedAlgebras.piZero k) X.proj a))
    (hfb : Algebra.FiniteType k (pointRing (animatedAlgebras.piZero k) Y.proj b)) :
    ∃ y : (dgPoints (Prestack.prod X Y) : SSet.{u + 1}) _⦋0⦌,
      IsAffineOpenPoint (Prestack.prod X Y) y.1.1 ∧ Algebra.FiniteType k (schemeRing y) ∧
      ∀ z, Nonempty (SSet.Edge a ((Prestack.prod.fst X Y).hom.left.app _ z)) →
        Nonempty (SSet.Edge b ((Prestack.prod.snd X Y).hom.left.app _ z)) →
        Nonempty (SSet.Edge y.1.1 z) := by
  have := animatedAlgebras.quasicategory k
  have hT := isEquivalence_toAnimated (k := k)
  obtain ⟨P, hP, haP, hainit⟩ := ha
  obtain ⟨Q, hQ, hbQ, hbinit⟩ := hb
  obtain ⟨w, hw⟩ := exists_isStronglyInitial_pairsIn (animatedAlgebras.hasPushouts k)
    (animatedAlgebras.exists_isStronglyInitial k) X.property Y.property
    (fun _ _ e => hP.mem_of_edge e) (fun _ _ e => hQ.mem_of_edge e) ⟨_, hainit⟩ ⟨_, hbinit⟩
  have hR := ProductCharts.finiteType_pointRing_of_pair X.property Y.property
    (fun _ _ e => hP.mem_of_edge e) (fun _ _ e => hQ.mem_of_edge e) hainit hbinit hw hfa hfb
  have hW := (isZariskiOpen_preimage_map (Prestack.prod.fst X Y) hP).inter
    (isZariskiOpen_preimage_map (Prestack.prod.snd X Y) hQ)
  have hwo : IsAffineOpenPoint (Prestack.prod X Y) w.1 := ⟨_, hW, w.2, hw⟩
  obtain ⟨y, hy, ⟨e₁⟩, ⟨e₂⟩⟩ := exists_dgPoint_isAffineOpenPoint hT hwo
  refine ⟨y, hy, ?_, fun z ⟨ea⟩ ⟨eb⟩ => ?_⟩
  · obtain ⟨P', hP', hyP', hyinit⟩ := hy
    have hyP := (vertex_mem_fullSubcomplex_iff _).1 hyP'
    have hwW := (vertex_mem_fullSubcomplex_iff _).1 w.2
    have h₁ : pointMap (animatedAlgebras.piZero k) (Prestack.prod X Y).proj e₁ ≫
        pointMap (animatedAlgebras.piZero k) (Prestack.prod X Y).proj e₂ = 𝟙 _ :=
      (pointMap_comp_of_mem hyinit (hP'.mem_of_edge e₁ hyP) hyP e₁ e₂ (SSet.Edge.id _)).trans
        (pointMap_edge_id _ _ _)
    have h₂ : pointMap (animatedAlgebras.piZero k) (Prestack.prod X Y).proj e₂ ≫
        pointMap (animatedAlgebras.piZero k) (Prestack.prod X Y).proj e₁ = 𝟙 _ :=
      (pointMap_comp_of_mem hw (hW.mem_of_edge e₂ hwW) hwW e₂ e₁ (SSet.Edge.id _)).trans
        (pointMap_edge_id _ _ _)
    exact (hR.equiv (CommAlgCat.algEquivOfIso ⟨_, _, h₂, h₁⟩)).equiv (dgPoints.piZeroEquiv y).symm
  · obtain ⟨e⟩ := nonempty_edge_of_mem hw (x := z) ⟨hP.mem_of_edge ea
      ((vertex_mem_fullSubcomplex_iff _).1 haP), hQ.mem_of_edge eb
      ((vertex_mem_fullSubcomplex_iff _).1 hbQ)⟩
    have : Quasicategory (Prestack.prod X Y).points :=
      quasicategory_of_leftFibrations (Prestack.prod X Y).property
    exact ⟨(InfinityCat.exists_compStruct e₁ e).choose⟩

/-- **Products have finitely many affine charts of finite type** when the factors have. -/
theorem exists_finite_charts_prod {X Y : Prestack k}
    (hX : ∃ (n : ℕ) (y : Fin n → (dgPoints X : SSet.{u + 1}) _⦋0⦌),
      (∀ i, IsAffineOpenPoint X (y i).1.1) ∧
      (∀ x, IsField (pointRing (animatedAlgebras.piZero k) X.proj x) →
        ∃ i, Nonempty (SSet.Edge (y i).1.1 x)) ∧
      ∀ i, Algebra.FiniteType k (schemeRing (y i)))
    (hY : ∃ (n : ℕ) (y : Fin n → (dgPoints Y : SSet.{u + 1}) _⦋0⦌),
      (∀ i, IsAffineOpenPoint Y (y i).1.1) ∧
      (∀ x, IsField (pointRing (animatedAlgebras.piZero k) Y.proj x) →
        ∃ i, Nonempty (SSet.Edge (y i).1.1 x)) ∧
      ∀ i, Algebra.FiniteType k (schemeRing (y i))) :
    ∃ (n : ℕ) (y : Fin n → (dgPoints (Prestack.prod X Y) : SSet.{u + 1}) _⦋0⦌),
      (∀ i, IsAffineOpenPoint (Prestack.prod X Y) (y i).1.1) ∧
      (∀ x, IsField (pointRing (animatedAlgebras.piZero k) (Prestack.prod X Y).proj x) →
        ∃ i, Nonempty (SSet.Edge (y i).1.1 x)) ∧
      ∀ i, Algebra.FiniteType k (schemeRing (y i)) := by
  obtain ⟨n, a, ha, hac, haf⟩ := hX
  obtain ⟨m, b, hb, hbc, hbf⟩ := hY
  choose y hy hyf hyz using fun i : Fin n × Fin m => exists_chart_prod (ha i.1) (hb i.2)
    ((haf i.1).equiv (dgPoints.piZeroEquiv (a i.1)))
    ((hbf i.2).equiv (dgPoints.piZeroEquiv (b i.2)))
  refine ⟨n * m, fun i => y (finProdFinEquiv.symm i), fun i => hy _, fun x hx => ?_,
    fun i => hyf _⟩
  obtain ⟨i, hi⟩ := hac _ (isField_pointRing_map (Prestack.prod.fst X Y) x hx)
  obtain ⟨j, hj⟩ := hbc _ (isField_pointRing_map (Prestack.prod.snd X Y) x hx)
  exact ⟨finProdFinEquiv (i, j), by simpa using hyz (i, j) x hi hj⟩

omit [CharZero k] in
/-- A field with a point over the ground field is that field. -/
theorem finiteType_of_isField_algHom {A : Type*} [CommRing A] [Algebra k A] (hA : IsField A)
    (φ : A →ₐ[k] k) : Algebra.FiniteType k A := by
  have hinj : Function.Injective φ := (injective_iff_map_eq_zero φ).2 fun r hr => by
    by_contra hr'
    obtain ⟨r', hr''⟩ := hA.mul_inv_cancel hr'
    exact one_ne_zero (α := k) (by rw [← map_one φ, ← hr'', map_mul, hr, zero_mul])
  have hk : Algebra.FiniteType k k := inferInstance
  exact hk.equiv (AlgEquiv.ofBijective φ ⟨hinj, fun t => ⟨algebraMap k _ t, φ.commutes t⟩⟩).symm

/-- A dg point over a field with an edge to a point over the ground field is over it. -/
theorem finiteType_schemeRing_of_isField {Z : Prestack k} (c : (dgPoints Z : SSet.{u + 1}) _⦋0⦌)
    (hR : IsField (algebraOf ((dgPoints.algebra Z).app _ c)).1.zeroHomology) {y : Z.points _⦋0⦌}
    (hy : Z.proj.app _ y = discreteVertex (CommAlgCat.of k k)) (e : SSet.Edge c.1.1 y) :
    Algebra.FiniteType k (algebraOf ((dgPoints.algebra Z).app _ c)).1.zeroHomology :=
  finiteType_of_isField_algHom hR (((pointMap (animatedAlgebras.piZero k) Z.proj e ≫
      (DiscretePoint.ringIso (p := Z.proj) ⟨y, CommAlgCat.of k k, hy⟩).hom).hom).comp
    (dgPoints.piZeroEquiv c).toAlgHom)

/-- **The self-intersection of a point of the affine line has one chart of finite type.** -/
theorem exists_finite_charts_pointSelfIntersection
    {V : Over (animatedAlgebras k : SSet.{u + 1})} (hV : SSet.leftFibrations V.hom)
    {x : V.left _⦋0⦌} (hx : IsStronglyInitial x)
    (hxB : V.hom.app _ x = (animatedAlgebras.ofAlgebraFunctor k).app (op ⦋0⦌)
      (nerveEquiv.symm (CommAlgCat.of k (Polynomial k))))
    (o : Over.mk (𝟙 (animatedAlgebras k : SSet.{u + 1})) ⟶ V) :
    ∃ (n : ℕ) (y : Fin n → (dgPoints (pointSelfIntersection hV o) : SSet.{u + 1}) _⦋0⦌),
      (∀ i, IsAffineOpenPoint (pointSelfIntersection hV o) (y i).1.1) ∧
      (∀ x, IsField (pointRing (animatedAlgebras.piZero k) (pointSelfIntersection hV o).proj x) →
        ∃ i, Nonempty (SSet.Edge (y i).1.1 x)) ∧
      ∀ i, Algebra.FiniteType k (schemeRing (y i)) := by
  obtain ⟨P, z, hz, hzP, hfield, -, g, hg, hg₀, -⟩ :=
    exists_isStronglyInitial_selfIntersection_affineLine (isEquivalence_toAnimated (k := k))
      hV hx hxB o
  let c : (dgPoints (pointSelfIntersection hV o) : SSet.{u + 1}) _⦋0⦌ :=
    ⟨(z, algebraVertex P), hzP⟩
  refine ⟨1, fun _ => c, fun _ => AffineOpenPoints.isAffineOpenPoint_of_isStronglyInitial hz,
    fun x _ => ⟨0, hz.nonempty_edge x⟩, fun _ => ?_⟩
  have hF : IsField P.1.zeroHomology := by
    refine ⟨⟨0, 1, fun h => hg₀ ?_⟩, mul_comm, fun {a} ha => ?_⟩
    · obtain ⟨v, hv, hdv⟩ := CommDGAlgCat.toZeroHomology_eq_iff.1
        ((map_zero _).trans (h.trans (map_one (CommDGAlgCat.toZeroHomology P.1)).symm))
      refine ⟨g * v, ?_, ?_⟩
      · simpa using SetLike.mul_mem_graded hg.1 hv
      · have hdg : P.1.obj.d g = 0 := hg.2
        rw [P.1.obj.d_mul v hg.1, hdg, hdv]
        simp
    · obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
      obtain ⟨a', ha', v, hv, hdv⟩ := hfield a.1 a.2 fun ⟨v, hv, hdv⟩ =>
        ha (Ideal.Quotient.eq_zero_iff_mem.2 ⟨v, by simpa using hv, hdv⟩)
      refine ⟨CommDGAlgCat.toZeroHomology P.1 ⟨a', ha'⟩,
        CommDGAlgCat.toZeroHomology_eq_iff.2 ⟨v, by simpa using hv, ?_⟩⟩
      simpa using hdv
  let s : Over.mk (𝟙 (animatedAlgebras k : SSet.{u + 1})) ⟶ InfinityCat.pathFibreProduct o o :=
    InfinityCat.pathFibreProduct.lift (𝟙 _) (𝟙 _) rfl
  obtain ⟨e⟩ := hz.nonempty_edge (s.left.app _ (discreteVertex (CommAlgCat.of k k)))
  exact finiteType_schemeRing_of_isField c hF
    (ConcreteCategory.congr_hom (NatTrans.congr_app (Over.w s) (op ⦋0⦌)) _) e

end SatakeTheory.RankOne.LanglandsSpectral.RK1

end
