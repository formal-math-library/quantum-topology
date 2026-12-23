import Canon.ClassicalLanglands.Picard.Maps
import Canon.Lemmas.DerivedGeometry.AnimatedDG.GroundInitial
import Canon.Lemmas.DerivedGeometry.FunctorDeRham
import Canon.Lemmas.SatakeTheory.RankOne.LanglandsStatement.RankOne.BasePoint

/-!
# The points of the de Rham prestack of a scheme over a field

A map from the point to the de Rham prestack of a functor of points is the base point of
`(Spec k)_dR` followed by the map of a `k`-point of the functor.

See more: Gaitsgory–Rozenblyum, *Crystals and D-modules*, §1.1.

## Main results

* `LanglandsSpectral.RK1.eq_of_comp_nerveMap_elements`: maps to nerves of categories of elements.
* `LanglandsSpectral.RK1.exists_point_deRham_eq`: the points.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite SSet
open AlgebraicGeometry InfinityCat DerivedGeometry DerivedGeometry.Prestack LanglandsStatement
  SatakeTheory.RankOne.LanglandsStatement

noncomputable section

namespace SatakeTheory.RankOne.LanglandsSpectral.RK1

/-- **Maps to the nerve of a category of elements are given by their projection and vertices.** -/
theorem eq_of_comp_nerveMap_elements {C : Type (u + 1)} [Category.{u} C] {P : C ⥤ Type u}
    {A : SSet.{u + 1}} {e₁ e₂ : A ⟶ nerve P.Elements}
    (h : e₁ ≫ nerveMap (CategoryOfElements.π P) = e₂ ≫ nerveMap (CategoryOfElements.π P))
    (h₀ : ∀ a : A _⦋0⦌, e₁.app _ a = e₂.app _ a) : e₁ = e₂ := by
  ext d x
  have hobj (e : A ⟶ nerve P.Elements) (i : Fin (d.unop.len + 1)) :
      ComposableArrows.obj' (e.app d x) i =
        ComposableArrows.obj' (e.app _ (A.map (SimplexCategory.const ⦋0⦌ d.unop i).op x)) 0 :=
    (congrArg (fun s : ComposableArrows P.Elements 0 => s.obj 0)
      (NatTrans.naturality_apply e (SimplexCategory.const ⦋0⦌ d.unop i).op x)).symm
  have hp := NatTrans.congr_app h d
  have hF := ConcreteCategory.congr_hom hp x
  refine CategoryTheory.Functor.ext (fun i => (hobj e₁ i).trans
    ((congrArg (fun s : ComposableArrows P.Elements 0 => s.obj 0) (h₀ _)).trans (hobj e₂ i).symm))
    fun i j f => (CategoryOfElements.π P).map_injective ?_
  have := Functor.congr_hom hF f
  simp only [Functor.map_comp, eqToHom_map]
  exact this

/-- Maps to the nerve of a category of elements with one projection that agree at a vertex with
edges to all vertices are equal. -/
theorem eq_of_comp_nerveMap_elements_of_edges {C : Type (u + 1)} [Category.{u} C] {P : C ⥤ Type u}
    {A : SSet.{u + 1}} {e₁ e₂ : A ⟶ nerve P.Elements}
    (h : e₁ ≫ nerveMap (CategoryOfElements.π P) = e₂ ≫ nerveMap (CategoryOfElements.π P))
    (g : A _⦋0⦌) (hedge : ∀ a, Nonempty (SSet.Edge g a)) (hg : e₁.app _ g = e₂.app _ g) :
    e₁ = e₂ := by
  refine eq_of_comp_nerveMap_elements h fun a => ?_
  obtain ⟨E⟩ := hedge a
  -- the edge carries the value at `g` to that at `a`
  have key : ∀ {u v u' v' : P.Elements} (m : u ⟶ v) (m' : u' ⟶ v') (h₀ : u = u')
      (h₁ : v.1 = v'.1),
      m.1 = eqToHom (congrArg Sigma.fst h₀) ≫ m'.1 ≫ eqToHom h₁.symm → v = v' := by
    rintro u ⟨c, v⟩ u' ⟨c', v'⟩ ⟨m, hm⟩ ⟨m', hm'⟩ rfl (rfl : c = c') hmm
    rw [eqToHom_refl, eqToHom_refl, Category.comp_id, Category.id_comp] at hmm
    obtain rfl : m = m' := hmm
    exact congrArg (Sigma.mk c) (hm.symm.trans hm')
  have hF := Functor.congr_hom
    (ConcreteCategory.congr_hom (NatTrans.congr_app h (op ⦋1⦌)) E.edge) (homOfLE (Fin.zero_le 1))
  let v (e : A ⟶ nerve P.Elements) (i : Fin 2) : P.Elements :=
    (e.app _ E.edge : ComposableArrows P.Elements 1).obj i
  have hs : ∀ e : A ⟶ nerve P.Elements,
      v e 0 = (e.app _ g : ComposableArrows P.Elements 0).obj 0 := fun e =>
    congrArg (fun s : ComposableArrows P.Elements 0 => s.obj 0) (E.map e).src_eq
  have ht : ∀ e : A ⟶ nerve P.Elements,
      v e 1 = (e.app _ a : ComposableArrows P.Elements 0).obj 0 := fun e =>
    congrArg (fun s : ComposableArrows P.Elements 0 => s.obj 0) (E.map e).tgt_eq
  have hobj := Functor.congr_obj
    (ConcreteCategory.congr_hom (NatTrans.congr_app h (op ⦋1⦌)) E.edge)
  refine ComposableArrows.ext₀ ((ht e₁).symm.trans ((key
    ((e₁.app _ E.edge : ComposableArrows P.Elements 1).map (homOfLE (Fin.zero_le 1)))
    ((e₂.app _ E.edge : ComposableArrows P.Elements 1).map (homOfLE (Fin.zero_le 1)))
    ((hs e₁).trans ((congrArg (fun s : ComposableArrows P.Elements 0 => s.obj 0) hg).trans
      (hs e₂).symm)) (hobj 1) ?_).trans (ht e₂)))
  exact hF

variable {k : Type u} [Field k]

/-- An algebra with the ground field as underlying algebra has it as reduction: one map out of it
to every algebra, and a map to the ground field. -/
theorem subsingleton_hom_and_exists_hom_reduction {R : CommAlgCat.{u} k}
    (h : Function.Bijective (algebraMap k R)) :
    (∀ (S : CommAlgCat.{u} k) (a b : (CommAlgCat.nilradicalReduction k).obj R ⟶ S), a = b) ∧
      Nonempty ((CommAlgCat.nilradicalReduction k).obj R ⟶ CommAlgCat.of k k) := by
  refine ⟨fun S a b => CommAlgCat.hom_ext (AlgHom.ext fun y => ?_), ?_⟩
  · obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective y
    obtain ⟨c, rfl⟩ := h.2 y
    exact (a.hom.commutes c).trans (b.hom.commutes c).symm
  · let e : k ≃ₐ[k] R := AlgEquiv.ofBijective (Algebra.ofId k R) h
    exact ⟨CommAlgCat.ofHom (Ideal.Quotient.liftₐ (nilradical R) e.symm.toAlgHom fun y hy =>
      ((mem_nilradical.1 hy).map e.symm.toAlgHom).eq_zero)⟩

/-- A point of a scheme over an algebra with a map to the ground field and no other endomorphism
comes from a point over the ground field. -/
theorem exists_comp_eq_of_hom_ground {W : Over (AlgebraicGeometry.Spec (CommRingCat.of k))}
    {c : CommAlgCat.{u} k}
    (p : (algSpec (CommRingCat.of k)).obj (op c) ⟶ W) (γ : c ⟶ CommAlgCat.of k k)
    (h : ∀ a b : c ⟶ c, a = b) :
    ∃ t : Over.mk (𝟙 (AlgebraicGeometry.Spec (CommRingCat.of k))) ⟶ W,
      ∀ z : (algSpec (CommRingCat.of k)).obj (op c) ⟶
        Over.mk (𝟙 (AlgebraicGeometry.Spec (CommRingCat.of k))),
        z ≫ t = p := by
  let e : Over.mk (𝟙 (AlgebraicGeometry.Spec (CommRingCat.of k))) ⟶
      (algSpec (CommRingCat.of k)).obj (op (CommAlgCat.of k k)) :=
    Over.homMk (𝟙 (AlgebraicGeometry.Spec (CommRingCat.of k))) (by simp; exact Category.id_comp _)
  refine ⟨e ≫ (algSpec (CommRingCat.of k)).map γ.op ≫ p, fun z => ?_⟩
  have hz : z ≫ e = (algSpec (CommRingCat.of k)).map (CommAlgCat.ofHom (Algebra.ofId k c)).op := by
    ext1
    exact (Category.comp_id _).trans ((Category.comp_id _).symm.trans (Over.w z))
  rw [← Category.assoc, hz, ← Category.assoc, ← Functor.map_comp, ← op_comp,
    h (γ ≫ _) (𝟙 c), op_id]
  exact (congrArg (· ≫ p) ((algSpec (CommRingCat.of k)).map_id _)).trans (Category.id_comp p)

/-- A point of the de Rham prestack is given by its value at a vertex with the ground ring as
components and edges to all vertices. -/
theorem exists_point_deRham_eq_of_vertex (W : Over (AlgebraicGeometry.Spec (CommRingCat.of k)))
    (f : point k ⟶ (ClassicalLanglands.schemePrestack W).deRham)
    (g : (animatedAlgebras k : SSet.{u + 1}) _⦋0⦌) (hg : ∀ a, Nonempty (SSet.Edge g a))
    (hbij : Function.Bijective (algebraMap k (piZeroObj g))) :
    ∃ t : Over.mk (𝟙 (AlgebraicGeometry.Spec (CommRingCat.of k))) ⟶ W,
      f = BasePoint.baseSection k ≫ ClassicalPrestack.deRhamMap
        (ClassicalPrestack.ofFunctorMap ((Scheme.schemePoints (CommRingCat.of k)).map t)) := by
  let P := (Scheme.schemePoints (CommRingCat.of k)).obj W
  let r := animatedAlgebras.reducedPiZero k
  let s := Hom.points f ≫
    (DerivedGeometry.fibreProduct (ClassicalLanglands.schemePrestack W).pointsProjection r).ι
  have hs₂ : s ≫ snd _ _ = 𝟙 (animatedAlgebras k) := Hom.points_proj f
  let e₁ : (animatedAlgebras k : SSet.{u + 1}) ⟶ nerve P.Elements := s ≫ fst _ _
  have hs₁ : e₁ ≫ nerveMap (CategoryOfElements.π P) = r := by
    have hw := (isPullback_fibreProduct
      (ClassicalLanglands.schemePrestack W).pointsProjection r).w
    refine Eq.trans ?_ ((congrArg (· ≫ r) hs₂).trans (Category.id_comp r))
    refine Eq.trans ?_ ((congrArg (Hom.points f ≫ ·) hw).trans ?_)
    · exact (congrArg (· ≫ nerveMap _) (Category.assoc _ _ _)).trans (Category.assoc _ _ _)
    · exact ((congrArg (· ≫ r) (Category.assoc _ _ _)).trans (Category.assoc _ _ _)).symm
  -- the vertex of the ground ring
  let x₀ : P.Elements := ComposableArrows.obj' (e₁.app _ g) 0
  have hpt := fun a => ConcreteCategory.congr_hom (NatTrans.congr_app hs₁ (op ⦋0⦌)) a
  have hx₀ : x₀.1 = (CommAlgCat.nilradicalReduction k).obj (piZeroObj g) :=
    congrArg (fun s : ComposableArrows (CommAlgCat.{u} k) 0 => s.obj 0) (hpt g)
  obtain ⟨hsub₀, ⟨γ₀⟩⟩ := subsingleton_hom_and_exists_hom_reduction hbij
  have hsub : ∀ (R : CommAlgCat.{u} k) (a b : x₀.1 ⟶ R), a = b := fun R a b =>
    (cancel_epi (eqToHom hx₀.symm)).1 (hsub₀ R _ _)
  let γ : x₀.1 ⟶ CommAlgCat.of k k := eqToHom hx₀ ≫ γ₀
  obtain ⟨t, ht⟩ := exists_comp_eq_of_hom_ground (W := W) x₀.2 γ (hsub x₀.1)
  have ht' : ∀ z : ((Scheme.schemePoints (CommRingCat.of k)).obj
      (Over.mk (𝟙 (AlgebraicGeometry.Spec (CommRingCat.of k))))).Elements, z.1 = x₀.1 →
      (CategoryOfElements.map ((Scheme.schemePoints (CommRingCat.of k)).map t)).obj z = x₀ := by
    rintro ⟨c, z⟩ (rfl : c = x₀.1)
    exact Sigma.ext rfl (heq_of_eq (ht z))
  refine ⟨t, ObjectProperty.hom_ext _ (Over.OverMorphism.ext ?_)⟩
  refine (cancel_mono
    (DerivedGeometry.fibreProduct (ClassicalLanglands.schemePrestack W).pointsProjection r).ι).1 ?_
  refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
  · let e₂ : (animatedAlgebras k : SSet.{u + 1}) ⟶ nerve P.Elements :=
      (r ≫ nerveMap (BasePoint.pointFunctor k)) ≫ nerveMap (CategoryOfElements.map
        ((Scheme.schemePoints (CommRingCat.of k)).map t))
    have he : nerveMap (BasePoint.pointFunctor k) ≫ nerveMap (CategoryOfElements.map
        ((Scheme.schemePoints (CommRingCat.of k)).map t)) ≫ nerveMap (CategoryOfElements.π P) =
        𝟙 _ := rfl
    have hF : ∀ {A B : ClassicalPrestack k} (F : A.toBasedCategory ⥤ᵇ B.toBasedCategory),
        (Hom.points (ClassicalPrestack.deRhamMap F) ≫
          (DerivedGeometry.fibreProduct B.pointsProjection r).ι) ≫ fst _ _ =
          (DerivedGeometry.fibreProduct A.pointsProjection r).ι ≫ fst _ _ ≫
            ClassicalPrestack.pointsMap F := fun F => by
      change (Subcomplex.lift _ (ClassicalPrestack.range_deRhamMap_le F) ≫ Subfunctor.ι _) ≫
        fst _ _ = _
      rw [Subcomplex.lift_ι, Category.assoc, whiskerRight_fst]
    have hb : Hom.points (BasePoint.baseSection k) ≫ (DerivedGeometry.fibreProduct
        (ClassicalLanglands.schemePrestack (Over.mk (𝟙 (AlgebraicGeometry.Spec
          (CommRingCat.of k))))).pointsProjection r).ι =
        lift (r ≫ nerveMap (BasePoint.pointFunctor k)) (𝟙 _) := rfl
    refine (?_ : e₁ = e₂).trans ?_
    · refine eq_of_comp_nerveMap_elements_of_edges (hs₁.trans ((Category.comp_id r).symm.trans
        ((congrArg (r ≫ ·) he.symm).trans ?_))) g hg ?_
      · simp only [e₂, Category.assoc]
      exact ComposableArrows.ext₀ (ht' _ hx₀.symm).symm
    · refine (congrArg (· ≫ nerveMap _)
        ((congrArg (· ≫ fst _ _) hb).trans (lift_fst _ _)).symm).trans ((Category.assoc _ _ _).trans
          ((Category.assoc _ _ _).trans ?_))
      refine (congrArg (Hom.points (BasePoint.baseSection k) ≫ ·)
        (hF (ClassicalPrestack.ofFunctorMap
          ((Scheme.schemePoints (CommRingCat.of k)).map t))).symm).trans ?_
      exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ fst _ _) (Category.assoc _ _ _).symm)
  · exact hs₂

/-- **A point of the de Rham prestack is a point of the scheme.** -/
theorem exists_point_deRham_eq [Algebra ℚ k] (W : Over (AlgebraicGeometry.Spec (CommRingCat.of k)))
    (f : point k ⟶ (ClassicalLanglands.schemePrestack W).deRham) :
    ∃ t : Over.mk (𝟙 (AlgebraicGeometry.Spec (CommRingCat.of k))) ⟶ W,
      f = BasePoint.baseSection k ≫ ClassicalPrestack.deRhamMap
        (ClassicalPrestack.ofFunctorMap ((Scheme.schemePoints (CommRingCat.of k)).map t)) :=
  exists_point_deRham_eq_of_vertex W f _ (isStronglyInitial_toAnimated_ground k).nonempty_edge
    (bijective_algebraMap_piZeroObj_ground k)

end SatakeTheory.RankOne.LanglandsSpectral.RK1

end
