import Canon.Lemmas.LanglandsSpectral.ICN.CoordinateDual
import Canon.Lemmas.LanglandsSpectral.ICN.Dictionary.ChartSpanSections
import Canon.Lemmas.LanglandsSpectral.LS.Cotangent.Chart.RowLegs
import Canon.Lemmas.LanglandsSpectral.LS.HorizontalValues
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Krichever.TorsorColumns

/-!
# Natural columns are the values of a horizontal section

Let `A` be a bundle with connection on a smooth curve `X` and `V` a representation of its group.
Suppose given, for every classical point of the de Rham space of `X`, a column of functions on the
torsor of `A` at the point that transforms as `V` requires, naturally in the point.  Over an affine
chart of `X` such a column is a section of the bundle of `V`, and these glue.  The two maps from
the chart to its dual numbers given by a vector field are both maps of classical points, so the
derivation of the connection kills the column: the section is horizontal.

## Main results

* `SatakeTheory.MainEquivalence.derivation_eq_zero`: natural functions are horizontal.
* `SatakeTheory.MainEquivalence.exists_horizontal_rows`: the section.
* `SatakeTheory.MainEquivalence.exists_horizontalSection`: its values, for the coadjoint bundle.
-/

noncomputable section

universe u w

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits AlgebraicGeometry Opposite
open ClassicalLanglands DerivedGeometry DeRhamCrystal LanglandsStatement LanglandsSpectral
open SatakeTheory.CoarseFunctor TrivSqZeroExt
open TopologicalSpace (Opens)
open LanglandsStatement.ProjectiveLine (baseDerivation)
open scoped TensorProduct

namespace SatakeTheory.MainEquivalence

section Sheaves

variable {R : Type u} [CommRing R] {Y : TopCat.{u}} {F G : TopCat.Sheaf (ModuleCat.{u} R) Y}
  {ι : Type w} {U : ι → Opens Y} (hU : ⊤ ≤ ⨆ i, U i)

include hU

/-- Sections over a cover that agree near every common point glue. -/
theorem exists_glued_section (s : ∀ i, F.obj.obj (op (U i)))
    (h : ∀ i j, ∀ p ∈ U i ⊓ U j, ∃ (W : Opens Y) (hi : W ≤ U i) (hj : W ≤ U j), p ∈ W ∧
      (F.obj.map (homOfLE hi).op).hom (s i) = (F.obj.map (homOfLE hj).op).hom (s j)) :
    ∃ t : F.obj.obj (op ⊤), ∀ i, (F.obj.map (homOfLE (le_top : U i ≤ ⊤)).op).hom t = s i := by
  refine (F.existsUnique_gluing' U ⊤ (fun _ => homOfLE le_top) hU s fun i j => ?_).exists
  choose W hi hj hp hs using fun p : (U i ⊓ U j : Opens Y) => h i j p p.2
  refine F.eq_of_locally_eq' W (U i ⊓ U j) (fun p => homOfLE (le_inf (hi p) (hj p)))
    (fun p h => Opens.mem_iSup.2 ⟨⟨p, h⟩, hp _⟩) _ _ fun p => ?_
  rw [← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply, ← Functor.map_comp,
    ← Functor.map_comp]
  exact hs p

/-- A map of sheaves kills a global section that it kills locally. -/
theorem app_eq_zero_of_locally (φ : F ⟶ G) (s : F.obj.obj (op ⊤))
    (h : ∀ i, (φ.hom.app (op (U i))).hom
      ((F.obj.map (homOfLE (le_top : U i ≤ ⊤)).op).hom s) = 0) :
    (φ.hom.app (op ⊤)).hom s = 0 :=
  G.eq_of_locally_eq' U ⊤ (fun _ => homOfLE le_top) hU _ _ fun i =>
    ((ConcreteCategory.congr_hom (φ.hom.naturality (homOfLE (le_top : U i ≤ ⊤)).op) s).symm.trans
      (h i)).trans (map_zero _).symm

end Sheaves

section Algebra

variable {k H B E : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [CommRing B] [Algebra k B]
  [CommRing E] [Algebra k E]

/-- Multiplication by the unit of nilpotence is injective on the functions on a torsor. -/
theorem eq_zero_of_dualEps_mul {R : Type u} [CommRing R] [Algebra k R] {s : E ≃ₐ[k] DualNumber B}
    {g : B →ₐ[k] E} (hg : ∀ a, s (g a) = inl a) {T : HopfAlgebra.AffineTorsor k H (R ⊗[k] B)}
    {T' : HopfAlgebra.AffineTorsor k H (R ⊗[k] E)}
    (f : HopfAlgebra.AffineTorsor.Hom (Algebra.TensorProduct.map (AlgHom.id k R) g) T T') {a : T.A}
    (h : algebraMap _ T'.A (dualEps R s) * f.toAlgHom a = 0) : a = 0 := by
  obtain ⟨q, hq, -⟩ := exists_toDualTarget hg f
  have := congrArg q.toAlgHom h
  rw [map_mul, q.map_algebraMap, dualSplit_dualEps, hq, map_zero] at this
  rw [← T.dualPart_eps_mul a, this, map_zero]

/-- The vector field dual to an étale coordinate. -/
theorem exists_coordinateField {φ : Polynomial k →ₐ[k] B} (hφ : φ.toRingHom.Etale) :
    ∃ (_ : Algebra (Polynomial k) B) (_ : IsScalarTower k (Polynomial k) B)
      (_ : Algebra.FormallyEtale (Polynomial k) B) (D : Derivation k B B),
      D (algebraMap (Polynomial k) B Polynomial.X) = 1 := by
  obtain ⟨c, hc⟩ := exists_coordinateLine φ hφ
  let := φ.toRingHom.toAlgebra
  have h : Algebra.Etale (Polynomial k) B := hφ
  exact ⟨this, .of_algebraMap_eq fun r => (φ.commutes r).symm, inferInstance, c.deriv 0,
    (congrArg (c.deriv 0) hc.symm).trans (by simp)⟩

/-- Maps of algebras that agree modulo nilpotents agree on reductions. -/
theorem reductionInclusion_comp_eq {X : Over (Spec (CommRingCat.of k))} {f f' : B →ₐ[k] E}
    (h : ∀ a, Ideal.Quotient.mk (nilradical E) (f a) = Ideal.Quotient.mk (nilradical E) (f' a))
    (j : (Spec (.of B)).asOver (Spec (.of k)) ⟶ X) :
    ReductionPoint.reductionInclusion (CommAlgCat.of k E) ≫ algHomEquivSpec f ≫ j =
      ReductionPoint.reductionInclusion (CommAlgCat.of k E) ≫ algHomEquivSpec f' ≫ j := by
  change algHomEquivSpec (Ideal.Quotient.mkₐ k (nilradical E)) ≫ algHomEquivSpec f ≫ j =
    algHomEquivSpec (Ideal.Quotient.mkₐ k (nilradical E)) ≫ algHomEquivSpec f' ≫ j
  rw [← algHomEquivSpec_comp_assoc, ← algHomEquivSpec_comp_assoc]
  exact congrArg (fun f => algHomEquivSpec f ≫ j) (AlgHom.ext h)

/-- The rows over a chart of the restriction of a global section are its values at the point of
the torsor over the chart. -/
theorem bundleRows_map_top [Algebra.FinitePresentation k H] {Y : Over (Spec (CommRingCat.of k))}
    {P : SchemeTorsor ((Spec (.of H)).asOver (Spec (.of k))) Y} {T : HopfAlgebra.AffineTorsor k H B}
    {j : (Spec (.of B)).asOver (Spec (.of k)) ⟶ Y}
    {q : (Spec (.of T)).asOver (Spec (.of k)) ⟶ P.tot}
    (hq : BeilinsonDrinfeldGrassmannian.IsBaseChange T.torsor P j q) {U : Y.left.Opens}
    (hU : ∀ x, j.left x ∈ U) {V : FDComod.{u, u} k H} {n : ℕ} (b : Module.Basis (Fin n) k V)
    (s : Γ(P.associatedBundle V, ⊤)) (i : Fin n) :
    (bundleRows hq hU b ((P.associatedBundle V).presheaf.map (homOfLE (le_top : U ≤ ⊤)).op s)).1 i =
      evalPoint q (TensorProduct.equivFinsuppOfBasisRight b
        (show equivariantSections Y.hom P.proj.left P.schemeAct P.schemeAct_proj V ⊤ from s).1 i) :=
  (congrArg (BunG.Chart.funMap hq hU) (coords_rTensor V b _ _ i)).trans
    (specPullback_eq_evalPoint q.left (hf := Category.id_comp _) (Category.comp_id _) _)

end Algebra

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))} [IsSeparated X.hom]
  [SmoothOfRelativeDimension 1 X.hom]

omit [IsSeparated X.hom] [SmoothOfRelativeDimension 1 X.hom] in
/-- A cover of the curve gives one of the product with the parameters. -/
theorem top_le_iSup_openOver {R : Type u} [CommRing R] [Algebra k R] {ι : Type w}
    {U : ι → X.left.Opens} (h : ∀ p, ∃ i, p ∈ U i) : ⊤ ≤ ⨆ i, openOver R (U i) := fun y _ =>
  Opens.mem_iSup.2 (h ((fst X _).left y))

/-- Every point of the curve lies in a chart with an étale coordinate. -/
theorem exists_isChartPoint_etale (p : X.left) :
    ∃ x : ReductionPoint X, IsChartPoint x ∧ p ∈ Set.range (pointLift x).left ∧
      ∃ φ : Polynomial k →ₐ[k] x.1.obj, φ.toRingHom.Etale := by
  obtain ⟨S, _, _, j, ⟨hj, φ, hφ⟩, hp⟩ := exists_coordinateChart (X := X) p
  let := φ.toRingHom.toAlgebra
  have : IsScalarTower k (Polynomial k) S := .of_algebraMap_eq fun r => (φ.commutes r).symm
  have : Algebra.Etale (Polynomial k) S := hφ
  have : Algebra.Smooth k (Polynomial k) := ⟨inferInstance, inferInstance⟩
  have : Algebra.Smooth k S := Algebra.Smooth.comp k (Polynomial k) S
  have : IsReduced S := Algebra.Smooth.isReduced_of_field k
  have hl := pointLift_chartPoint (X := X) j
  exact ⟨chartPoint S j, ⟨‹IsReduced S›, hl.symm ▸ hj⟩, hl.symm ▸ hp, φ, hφ⟩

/-- A smaller chart has a smaller image. -/
theorem le_of_comp_eq {q q' : ReductionPoint X} {β : q.1.obj →ₐ[k] q'.1.obj}
    (h : algHomEquivSpec β ≫ pointLift q = pointLift q') {U U' : X.left.Opens}
    (hU : (U : Set X.left) = Set.range (pointLift q).left)
    (hU' : (U' : Set X.left) = Set.range (pointLift q').left) : U' ≤ U := fun p hp => by
  obtain ⟨y, hy⟩ := hU'.le hp
  exact hU.ge ⟨(algHomEquivSpec β).left y, (congrArg (fun m => m.left y) h).trans hy⟩

variable [CharZero k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  {A : LocalSystemPoint X ((Spec (.of H)).asOver (Spec (.of k)))} {q : ReductionPoint X}
  {D : Derivation k q.1.obj q.1.obj}
  {δ : Derivation k (chartRestriction q A).torsor.A (chartRestriction q A).torsor.A}

/-- **A function on the torsor that all maps of points carry to the same functions is
horizontal.** -/
theorem derivation_eq_zero
    (hδ : (chartRestriction q A).torsor.IsConnectionOver
      (baseDerivation A.toBunPoint.algebra D) δ)
    (hC : A.connection.HasDerivation (chartRestriction q A) δ)
    {a : (chartRestriction q A).torsor.A}
    (ha : ∀ (z : ReductionPoint X) (f f' : q ⟶ z),
      (transportedMap (𝟙 A) f').toAlgHom a = (transportedMap (𝟙 A) f).toAlgHom a) : δ a = 0 := by
  have : Algebra.FiniteType k q.1.obj := q.1.property
  let j := algHomEquivSpec (inlAlgHom k q.1.obj q.1.obj) ≫ pointLift q
  let z : ReductionPoint X := chartPoint (DualNumber q.1.obj) j
  obtain ⟨f, hf⟩ := exists_hom_of_comp_eq (x' := z) (reductionInclusion_pointLift q) (a' := j) rfl
    (inlAlgHom k q.1.obj q.1.obj) rfl
  obtain ⟨f', hf'⟩ := exists_hom_of_comp_eq (x' := z) (reductionInclusion_pointLift q)
    (a' := algHomEquivSpec (derivationHom D) ≫ pointLift q)
    (reductionInclusion_comp_eq (mk_nilradical_derivationHom D) _) (derivationHom D) rfl
  have hs : ∀ a, (AlgEquiv.refl : z.1.obj ≃ₐ[k] DualNumber q.1.obj) (f.1.hom.hom a) = inl a :=
    fun a => DFunLike.congr_fun hf a
  have h := legHom_apply (x₀ := q) (z := z) (f := f) (f' := f') hs
    (fun a => DFunLike.congr_fun hf' a) hδ hC a
  exact eq_zero_of_dualEps_mul hs (legHom A f) (left_eq_add.1 ((ha z f f').symm.trans h))

/-- The sheaf of sections of an associated bundle, linear over the parameters. -/
abbrev bundleSheaf (A : LocalSystemPoint X ((Spec (.of H)).asOver (Spec (.of k))))
    (V : FDComod.{u, u} k H) : TopCat.Sheaf (ModuleCat.{u} A.toBunPoint.algebra) A.space :=
  (SchemeTorsor.ConnectionAlongFst.scalars (A := CommRingCat.of A.toBunPoint.algebra) (𝟙 _)).obj
    (A.toBunPoint.torsor.associatedBundle V)

variable (A) [Algebra.FinitePresentation k H] {V : FDComod.{u, u} k H} {n : ℕ}
  (b : Module.Basis (Fin n) k V)
  (v : ∀ q : ReductionPoint X, (chartRestriction q A).torsor.rows fun i l =>
    HopfAlgebra.antipode k (FDComod.coeff V b l i))

/-- The section over the image of a chart with given rows. -/
abbrev rowSection (q : ReductionPoint X) [IsOpenImmersion (pointLift q).left] :
    (bundleSheaf A V).obj.obj
      (op (openOver A.toBunPoint.algebra (pointLift q).left.opensRange)) :=
  chartRowsEquiv (chartRestriction q A) (U := (pointLift q).left.opensRange) rfl b (v q)

variable (hv : ∀ ⦃q q' : ReductionPoint X⦄ (m : q ⟶ q') (i : Fin n),
    (transportedMap (𝟙 A) m).toAlgHom ((v q).1 i) = (v q').1 i)

include hv

/-- The sections of natural rows restrict to each other. -/
theorem map_rowSection {q q' : ReductionPoint X} [IsOpenImmersion (pointLift q).left]
    [IsOpenImmersion (pointLift q').left] (f : q ⟶ q')
    (hf : algHomEquivSpec f.1.hom.hom ≫ pointLift q = pointLift q')
    (h : (pointLift q').left.opensRange ≤ (pointLift q).left.opensRange) :
    ((bundleSheaf A V).obj.map (homOfLE ((fst X _).left.preimage_mono h :
      openOver A.toBunPoint.algebra _ ≤ openOver _ _)).op).hom (rowSection A b v q) =
        rowSection A b v q' :=
  (map_chartRowsEquiv (chartRestriction q A) rfl b (chartRestriction q' A) rfl h (F := legHom A f)
    ((point_transportedMap_of_comp_eq (𝟙 A) f hf).trans (Category.comp_id _)) (v q)).trans
      (congrArg _ (Subtype.ext (funext fun i => hv f i)))

/-- On a chart with a coordinate the section of natural rows is horizontal. -/
theorem covariantDerivative_rowSection {q : ReductionPoint X}
    [IsOpenImmersion (pointLift q).left] {φ : Polynomial k →ₐ[k] q.1.obj}
    (hφ : φ.toRingHom.Etale) :
    ((A.covariantDerivative V).hom.app (op _)).hom (rowSection A b v q) = 0 := by
  obtain ⟨_, _, _, D, hD⟩ := exists_coordinateField hφ
  obtain ⟨δ, hδ, hC⟩ := exists_chartDerivation A D
  refine (covariantDerivative_chartRowsEquiv_apply (chartRestriction q A) rfl b hD hδ hC
    (v q)).trans ?_
  have h0 : rowsDerivativeLinear hδ (v q) = 0 := Subtype.ext (funext fun i =>
    derivation_eq_zero hδ hC fun z f f' => (hv f' i).trans (hv f i).symm)
  exact (congrArg _ h0).trans (map_zero _)

/-- Natural rows glue. -/
theorem exists_section_rows : ∃ s : (bundleSheaf A V).obj.obj (op ⊤), ∀ (q : ReductionPoint X)
    [IsOpenImmersion (pointLift q).left], IsReduced q.1.obj →
      ((bundleSheaf A V).obj.map (homOfLE le_top).op).hom s = rowSection A b v q := by
  let ι := {x : ReductionPoint X // IsChartPoint x}
  have hι : ∀ x : ι, IsOpenImmersion (pointLift x.1).left := fun x => x.2.2
  let U : ι → X.left.Opens := fun x => (pointLift x.1).left.opensRange
  let W : ι → Opens A.space := fun x => openOver A.toBunPoint.algebra (U x)
  have hW : ⊤ ≤ ⨆ x, W x :=
    top_le_iSup_openOver fun p => (exists_isChartPoint p).elim fun x h => ⟨⟨x, h.1⟩, h.2⟩
  let t : ∀ x : ι, (bundleSheaf A V).obj.obj (op (W x)) := fun x => rowSection A b v x.1
  have h : ∀ x x' : ι, ∀ y ∈ W x ⊓ W x', ∃ (O : Opens A.space) (hi : O ≤ W x) (hj : O ≤ W x'),
      y ∈ O ∧ ((bundleSheaf A V).obj.map (homOfLE hi).op).hom (t x) =
        ((bundleSheaf A V).obj.map (homOfLE hj).op).hom (t x') := by
    intro x x' y hy
    obtain ⟨z, f, f', hz, hp, hf, hf'⟩ := exists_isChartPoint_hom x.2 x'.2 hy.1 hy.2
    have := hz.2
    have hx : U ⟨z, hz⟩ ≤ U x := le_of_comp_eq hf rfl rfl
    have hx' : U ⟨z, hz⟩ ≤ U x' := le_of_comp_eq hf' rfl rfl
    exact ⟨W ⟨z, hz⟩, (fst X _).left.preimage_mono hx, (fst X _).left.preimage_mono hx', hp,
      (map_rowSection A b v hv f hf hx).trans (map_rowSection A b v hv f' hf' hx').symm⟩
  obtain ⟨s, hs⟩ := exists_glued_section hW t h
  exact ⟨s, fun q hq hr => hs ⟨q, hr, hq⟩⟩

/-- **Natural rows are the restrictions of a horizontal section.** -/
theorem exists_horizontal_rows : ∃ s : A.horizontalSections V, ∀ (q : ReductionPoint X)
    [IsOpenImmersion (pointLift q).left], IsReduced q.1.obj →
      ((bundleSheaf A V).obj.map (homOfLE le_top).op).hom s.1 = rowSection A b v q := by
  let ι := {x : ReductionPoint X // IsChartPoint x ∧
    ∃ φ : Polynomial k →ₐ[k] x.1.obj, φ.toRingHom.Etale}
  have hι : ∀ x : ι, IsOpenImmersion (pointLift x.1).left := fun x => x.2.1.2
  obtain ⟨s, hs⟩ := exists_section_rows A b v hv
  refine ⟨⟨s, app_eq_zero_of_locally (F := bundleSheaf A V)
    (U := fun x : ι => openOver A.toBunPoint.algebra (pointLift x.1).left.opensRange)
    (top_le_iSup_openOver fun p => ?_) (A.covariantDerivative V) s fun x => ?_⟩, hs⟩
  · obtain ⟨x, hx, hp, hφ⟩ := exists_isChartPoint_etale p
    exact ⟨⟨x, hx, hφ⟩, hp⟩
  · obtain ⟨φ, hφ⟩ := x.2.2
    exact (congrArg _ (hs x.1 x.2.1.1)).trans (covariantDerivative_rowSection A b v hv hφ)

omit hv [Algebra.FinitePresentation k H]

open HopfAlgebra in
/-- **Natural columns are the values of a horizontal section of the coadjoint bundle.** -/
theorem exists_horizontalSection [Algebra.FiniteType k H] {n : ℕ}
    (b : Module.Basis (Fin n) k (coadjointComodule k H))
    (v : ∀ q : ReductionPoint X,
      columnSections ((coadjointComodule k H).coeff b) (pointRestriction A q).torsor)
    (hv : ∀ ⦃q q' : ReductionPoint X⦄ (m : q ⟶ q') (i : Fin n),
      (transportedMap (𝟙 A) m).toAlgHom ((v q).1 i) = (v q').1 i) :
    ∃ s : A.horizontalSections (coadjointComodule k H), ∀ q : ReductionPoint X, IsChartPoint q →
      (evalPoint (pointRestriction A q).point).toLinearMap.rTensor _ (horizontalVector A s) =
        ∑ i, (v q).1 i ⊗ₜ b i := by
  have : Algebra.FinitePresentation k H := Algebra.FinitePresentation.of_finiteType.1 ‹_›
  obtain ⟨s, hs⟩ := exists_horizontal_rows A b (fun q => ⟨(v q).1, (v q).2⟩) hv
  refine ⟨s, fun q hq => ?_⟩
  have := hq.2
  have h := congrArg (fun t => bundleRows (isBaseChange_point (chartRestriction q A))
    (prodChart_mem (R := A.toBunPoint.algebra) (U := (pointLift q).left.opensRange) rfl) b
      (sectionValueMap A.toBunPoint.torsor (A := CommRingCat.of A.toBunPoint.algebra) (𝟙 _) _ _ t))
        (hs q hq.1)
  refine (TensorProduct.equivFinsuppOfBasisRight b).injective (Finsupp.ext fun i => ?_)
  have h' := congrFun (congrArg Subtype.val (h.trans (bundleRows_chartRowsEquiv _ _ b _))) i
  refine (coords_rTensor _ b _ _ i).trans (Eq.trans ?_ (h'.trans ?_))
  · exact (bundleRows_map_top (isBaseChange_point (chartRestriction q A)) (prodChart_mem rfl) b
      s.1 i).symm
  · simp only [map_sum, Finsupp.finsetSum_apply,
      TensorProduct.equivFinsuppOfBasisRight_apply_tmul_apply, b.repr_self, Finsupp.single_apply,
      ite_smul, one_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ, if_true]

end SatakeTheory.MainEquivalence

end
