import Canon.Lemmas.ClassicalLanglands.GroupDifferentials.Chart
import Canon.Lemmas.LanglandsSatake.Exact.ProductDimension
import Canon.Lemmas.SatakeTheory.RankOne.LanglandsSpectral.RK1.Laumon.SchemeDeRhamPoints
import Mathlib.RingTheory.Filtration

/-!
# Ideals on constant families of points of a scheme

Let `X` be an integral scheme of finite type over an algebraically closed field `k` and `K` a field
over `k`.  Suppose that every algebra `D` under `K` with a point of `X` over the reduced quotient of
`D` has an ideal of `D`, and that these ideals are carried to each other by maps of algebras.  If
the ideal vanishes at one point over `K`, then it vanishes at all of them: on the infinitesimal
neighbourhoods of a point the ideal is the one at the point, so that Krull's theorem makes it vanish
on charts, and charts meet.

## Main definitions and results

* `SatakeTheory.MainEquivalence.PointIdeals.reducedPoints`: points over reduced quotients.
* `SatakeTheory.MainEquivalence.PointIdeals.ideal_eq_bot_of_eq_bot`: the theorem.
-/

universe u

open CategoryTheory AlgebraicGeometry SatakeTheory.RankOne.LanglandsStatement.CentralTwistFixtures
  SatakeTheory.RankOne.LanglandsSpectral.RankOne
open scoped TensorProduct

noncomputable section

namespace SatakeTheory.MainEquivalence.PointIdeals

variable {k : Type u} [Field k]

/-- Pushing an ideal forward along a composite. -/
theorem map_map_comp {A B C : CommAlgCat.{u} k} (I : Ideal A) (f : A ⟶ B) (g : B ⟶ C) :
    (I.map f.hom).map g.hom = I.map (f ≫ g).hom :=
  Ideal.map_mapₐ f.hom g.hom

variable {X : Over (Spec (CommRingCat.of k))} {K : CommAlgCat.{u} k}

variable (X) in
/-- The points of a scheme over algebras. -/
abbrev algebraPoints : CommAlgCat.{u} k ⥤ Type u :=
  (Scheme.schemePoints (CommRingCat.of k)).obj X

variable (X) in
/-- The points of a scheme over the reduced quotients of algebras. -/
abbrev reducedPoints : CommAlgCat.{u} k ⥤ Type u :=
  discreteReduction k ⋙ algebraPoints X

/-- A point of a scheme over an algebra, on the reduced quotient. -/
def reducePoint {D : CommAlgCat.{u} k} (ξ : (algebraPoints X).obj D) : (reducedPoints X).obj D :=
  (algebraPoints X).map ((toDiscreteReduction k).app D) ξ

/-- Reduction is natural. -/
theorem map_reducePoint {D D' : CommAlgCat.{u} k} (φ : D ⟶ D') (ξ : (algebraPoints X).obj D) :
    (reducedPoints X).map φ (reducePoint ξ) = reducePoint ((algebraPoints X).map φ ξ) := by
  change (algebraPoints X).map _ ((algebraPoints X).map _ ξ) =
    (algebraPoints X).map _ ((algebraPoints X).map _ ξ)
  rw [← Functor.map_comp_apply, ← Functor.map_comp_apply, ← (toDiscreteReduction k).naturality]
  rfl

/-- Points along maps that differ by nilpotents have the same reduction. -/
theorem reducePoint_eq_of_isNilpotent {R D : CommAlgCat.{u} k} (f g : R ⟶ D)
    (h : ∀ r, IsNilpotent (f.hom r - g.hom r)) (ξ : (algebraPoints X).obj R) :
    reducePoint ((algebraPoints X).map f ξ) = reducePoint ((algebraPoints X).map g ξ) := by
  have e : f ≫ (toDiscreteReduction k).app D = g ≫ (toDiscreteReduction k).app D := by
    refine CommAlgCat.hom_ext (AlgHom.ext fun r => ?_)
    have hr : f.hom r - g.hom r ∈ RingHom.ker ((toDiscreteReduction k).app D).hom := by
      rw [(surjective_and_ker_toDiscreteReduction D).2]
      exact mem_nilradical.2 (h r)
    exact sub_eq_zero.1 ((map_sub _ _ _).symm.trans hr)
  rw [reducePoint, reducePoint, ← Functor.map_comp_apply, ← Functor.map_comp_apply, e]

variable {I : ∀ {D : CommAlgCat.{u} k}, (K ⟶ D) → (reducedPoints X).obj D → Ideal D}
  (hI : ∀ {D D' : CommAlgCat.{u} k} (i : K ⟶ D) (φ : D ⟶ D') (ξ),
    (I i ξ).map φ.hom = I (i ≫ φ) ((reducedPoints X).map φ ξ))
include hI

/-- **An ideal that vanishes at one point vanishes near it.** -/
theorem ideal_eq_bot_of_point {C : CommAlgCat.{u} k} [IsDomain C] [IsNoetherianRing C]
    (i : K ⟶ C) (e : C ⟶ K) (he : i ≫ e = 𝟙 K) [Nontrivial K] (ξ : (algebraPoints X).obj C)
    (h : I (𝟙 K) (reducePoint ((algebraPoints X).map e ξ)) = ⊥) : I i (reducePoint ξ) = ⊥ := by
  let P := algebraPoints X
  let m : Ideal C := RingHom.ker e.hom
  have hm : m ≠ ⊤ := RingHom.ker_ne_top _
  rw [eq_bot_iff, ← Ideal.iInf_pow_eq_bot_of_isDomain m hm]
  refine le_iInf fun n => ?_
  let q : C ⟶ CommAlgCat.of k (C ⧸ m ^ n) := CommAlgCat.ofHom (Ideal.Quotient.mkₐ k (m ^ n))
  have h₁ : reducePoint (P.map q ξ) = reducePoint (P.map (e ≫ i ≫ q) ξ) := by
    refine reducePoint_eq_of_isNilpotent _ _ (fun c => ⟨n, ?_⟩) ξ
    have hc : c - i.hom (e.hom c) ∈ m := by
      have := congrArg (fun f : K ⟶ K => f.hom (e.hom c)) he
      exact RingHom.mem_ker.2 ((map_sub _ _ _).trans (sub_eq_zero.2 this.symm))
    change (Ideal.Quotient.mk (m ^ n) c - Ideal.Quotient.mk (m ^ n) (i.hom (e.hom c))) ^ n = 0
    rw [← map_sub, ← map_pow]
    exact Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.pow_mem_pow hc n)
  have h₂ : (I i (reducePoint ξ)).map q.hom = ⊥ := by
    have key := hI (𝟙 K) (i ≫ q) (reducePoint (P.map e ξ))
    rw [Category.id_comp, h, Ideal.map_bot] at key
    rw [hI, map_reducePoint, h₁, Functor.map_comp_apply P e, ← map_reducePoint, ← key]
  exact (Ideal.map_eq_bot_iff_le_ker q.hom).1 h₂ |>.trans_eq (Ideal.Quotient.mkₐ_ker k (m ^ n))

/-- An ideal that vanishes near a point vanishes at the point. -/
theorem ideal_eq_bot_of_near {C : CommAlgCat.{u} k} (i : K ⟶ C) (e : C ⟶ K) (he : i ≫ e = 𝟙 K)
    (ξ : (algebraPoints X).obj C) (h : I i (reducePoint ξ) = ⊥) :
    I (𝟙 K) (reducePoint ((algebraPoints X).map e ξ)) = ⊥ := by
  rw [← map_reducePoint, ← he, ← hI, h, Ideal.map_bot]

/-- The base change of a chart to `K`. -/
abbrev chartBaseChange (K R : CommAlgCat.{u} k) : CommAlgCat.{u} k :=
  CommAlgCat.of k (K ⊗[k] R)

/-- An ideal vanishes at a point of a chart if it vanishes on the base change of the chart. -/
theorem ideal_chart_eq_bot_iff [IsAlgClosed k] {R : CommAlgCat.{u} k} [IsDomain R]
    [Algebra.FiniteType k R] (hK : IsField K) (f : R ⟶ K) (ξ : (algebraPoints X).obj R) :
    I (𝟙 K) (reducePoint ((algebraPoints X).map f ξ)) = ⊥ ↔
      I (CommAlgCat.ofHom Algebra.TensorProduct.includeLeft : K ⟶ chartBaseChange K R)
        (reducePoint ((algebraPoints X).map (CommAlgCat.ofHom Algebra.TensorProduct.includeRight)
          ξ)) = ⊥ := by
  let := hK.toField
  have : IsDomain (chartBaseChange K R) := LanglandsSatake.isDomain_tensorProduct K R
  have : IsNoetherianRing (chartBaseChange K R) :=
    Algebra.FiniteType.isNoetherianRing K (K ⊗[k] R)
  have hc : ∀ (x : K) (y : R), Commute (AlgHom.id k K x) (f.hom y) := fun _ _ => Commute.all _ _
  let e : chartBaseChange K R ⟶ K :=
    CommAlgCat.ofHom (Algebra.TensorProduct.lift (AlgHom.id k K) f.hom hc)
  have he : (CommAlgCat.ofHom Algebra.TensorProduct.includeLeft : K ⟶ chartBaseChange K R) ≫ e =
      𝟙 K := CommAlgCat.hom_ext (Algebra.TensorProduct.lift_comp_includeLeft _ _ hc)
  have hf : (CommAlgCat.ofHom Algebra.TensorProduct.includeRight : R ⟶ chartBaseChange K R) ≫ e =
      f := CommAlgCat.hom_ext (Algebra.TensorProduct.lift_comp_includeRight _ _ hc)
  rw [← hf, Functor.map_comp_apply]
  exact ⟨ideal_eq_bot_of_point hI _ e he _, ideal_eq_bot_of_near hI _ e he _⟩

/-- Vanishing on the base change of a chart is seen on dense open parts. -/
theorem ideal_chart_map_eq_bot_iff {R R' : CommAlgCat.{u} k} (g : R ⟶ R')
    (hg : Function.Injective g.hom) (ξ : (algebraPoints X).obj R) :
    I (CommAlgCat.ofHom Algebra.TensorProduct.includeLeft : K ⟶ chartBaseChange K R')
        (reducePoint ((algebraPoints X).map (CommAlgCat.ofHom Algebra.TensorProduct.includeRight)
          ((algebraPoints X).map g ξ))) = ⊥ ↔
      I (CommAlgCat.ofHom Algebra.TensorProduct.includeLeft : K ⟶ chartBaseChange K R)
        (reducePoint ((algebraPoints X).map (CommAlgCat.ofHom Algebra.TensorProduct.includeRight)
          ξ)) = ⊥ := by
  let G : chartBaseChange K R ⟶ chartBaseChange K R' :=
    CommAlgCat.ofHom (Algebra.TensorProduct.map (AlgHom.id k K) g.hom)
  have hG : Function.Injective G.hom :=
    Module.Flat.lTensor_preserves_injective_linearMap (M := K) g.hom.toLinearMap hg
  have h₁ : (CommAlgCat.ofHom Algebra.TensorProduct.includeLeft : K ⟶ chartBaseChange K R) ≫ G =
      CommAlgCat.ofHom Algebra.TensorProduct.includeLeft :=
    CommAlgCat.hom_ext (Algebra.TensorProduct.map_comp_includeLeft _ _)
  have h₂ : (CommAlgCat.ofHom Algebra.TensorProduct.includeRight : R ⟶ chartBaseChange K R) ≫ G =
      g ≫ CommAlgCat.ofHom Algebra.TensorProduct.includeRight :=
    CommAlgCat.hom_ext (Algebra.TensorProduct.map_comp_includeRight _ _)
  rw [← Functor.map_comp_apply, ← h₂, ← h₁, Functor.map_comp_apply, ← map_reducePoint, ← hI,
    Ideal.map_eq_bot_iff_of_injective hG]

attribute [local instance] chartAlgebra

omit hI in
/-- The functions on an affine open are of finite type. -/
theorem finiteType_chartRing [LocallyOfFiniteType X.hom] {U : X.left.Opens} (hU : IsAffineOpen U) :
    Algebra.FiniteType k (chartRing X U) :=
  RingHom.finiteType_algebraMap.1 <| RingHom.FiniteType.comp
    (X.hom.finiteType_appLE (isAffineOpen_top _) hU (le_top.trans_eq X.hom.preimage_top.symm))
    (RingHom.FiniteType.of_surjective _
      (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (CommRingCat.of k)).inv).2)

omit hI in
/-- The restriction of functions to a smaller chart. -/
theorem exists_chartRing_restriction [IsIntegral X.left] {U V : X.left.Opens} (hU : IsAffineOpen U)
    (hV : IsAffineOpen V) (h : V ≤ U) [Nonempty V] :
    ∃ g : chartRing X U ⟶ chartRing X V, Function.Injective g.hom ∧
      (algebraPoints X).map g (affineChart hU) = affineChart hV := by
  obtain ⟨g, hg⟩ := exists_affineChart_factor hU (affineChart hV) fun x =>
    h (hV.range_fromSpec.le ⟨x, rfl⟩)
  refine ⟨g, ?_, hg⟩
  have e : Spec.map (CommRingCat.ofHom g.hom.toRingHom) =
      Spec.map (X.left.presheaf.map (homOfLE h).op) := by
    rw [← cancel_mono hU.fromSpec, IsAffineOpen.map_fromSpec]
    exact congrArg (·.left) hg
  have key : ∀ x, g.hom x = (X.left.presheaf.map (homOfLE h).op).hom x := fun x =>
    congrArg (fun f : _ →+* _ => f x) (congrArg CommRingCat.Hom.hom (Spec.map_injective e))
  exact fun x y hxy => map_injective_of_isIntegral X.left (homOfLE h)
    ((key x).symm.trans (hxy.trans (key y)))

omit hI in
/-- Every point over a field lies in a chart. -/
theorem exists_chart_of_point (hK : IsField K) (p : (algebraPoints X).obj K) :
    ∃ (U : X.left.Opens) (hU : IsAffineOpen U) (_ : Nonempty U) (f : chartRing X U ⟶ K),
      (algebraPoints X).map f (affineChart hU) = p := by
  let := hK.toField
  obtain ⟨U, hU, hpU, -⟩ := exists_isAffineOpen_mem_and_subset (x := p.left (⊥ : PrimeSpectrum K))
    (U := ⊤) trivial
  obtain ⟨f, hf⟩ := exists_affineChart_factor hU p fun x => by
    rwa [Subsingleton.elim (α := PrimeSpectrum K) x ⊥]
  exact ⟨U, hU, ⟨⟨_, hpU⟩⟩, f, hf⟩

omit hI in
/-- Points over the reduced quotient of a field are points over the field. -/
theorem exists_reducePoint_eq (hK : IsField K) (p : (reducedPoints X).obj K) :
    ∃ q, reducePoint q = p := by
  let := hK.toField
  have h := surjective_and_ker_toDiscreteReduction K
  have : IsIso ((toDiscreteReduction k).app K) :=
    (ConcreteCategory.isIso_iff_bijective _).2 ⟨(RingHom.injective_iff_ker_eq_bot _).2
      (h.2.trans (nilradical_eq_zero K)), h.1⟩
  refine ⟨(algebraPoints X).map (inv ((toDiscreteReduction k).app K)) p, ?_⟩
  rw [reducePoint, ← Functor.map_comp_apply, IsIso.inv_hom_id, Functor.map_id_apply]

/-- **An ideal that vanishes at one point vanishes at all points.** -/
theorem ideal_eq_bot_of_eq_bot [IsAlgClosed k] [IsIntegral X.left] [LocallyOfFiniteType X.hom]
    (hK : IsField K) {p : (reducedPoints X).obj K} (q : (reducedPoints X).obj K)
    (h : I (𝟙 K) p = ⊥) : I (𝟙 K) q = ⊥ := by
  obtain ⟨p, rfl⟩ := exists_reducePoint_eq hK p
  obtain ⟨q, rfl⟩ := exists_reducePoint_eq hK q
  obtain ⟨U, hU, _, f, rfl⟩ := exists_chart_of_point hK p
  obtain ⟨U', hU', _, f', rfl⟩ := exists_chart_of_point hK q
  obtain ⟨x, hx⟩ := nonempty_preirreducible_inter U.isOpen U'.isOpen (Set.nonempty_coe_sort.1 ‹_›)
    (Set.nonempty_coe_sort.1 ‹_›)
  obtain ⟨V, hV, hxV, hVU⟩ := exists_isAffineOpen_mem_and_subset (U := U ⊓ U') hx
  have : Nonempty V := ⟨⟨x, hxV⟩⟩
  have := finiteType_chartRing hU
  have := finiteType_chartRing hU'
  obtain ⟨g, hg, hg'⟩ := exists_chartRing_restriction hU hV (fun y hy => (hVU hy).1)
  obtain ⟨g', hg₁, hg₁'⟩ := exists_chartRing_restriction hU' hV (fun y hy => (hVU hy).2)
  refine (ideal_chart_eq_bot_iff hI hK f' (affineChart hU')).2
    ((ideal_chart_map_eq_bot_iff hI g' hg₁ (affineChart hU')).1 ?_)
  rw [hg₁', ← hg']
  exact (ideal_chart_map_eq_bot_iff hI g hg (affineChart hU)).2
    ((ideal_chart_eq_bot_iff hI hK f (affineChart hU)).1 h)

end SatakeTheory.MainEquivalence.PointIdeals

end
