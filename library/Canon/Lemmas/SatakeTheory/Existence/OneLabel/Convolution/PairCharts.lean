import Canon.DerivedGeometry.SmoothVarieties
import Canon.Lemmas.SatakeTheory.ConvolutionNotions.TwistedLocal

/-!
# Charts of pairs of lattices with a section to the graphs

Over the charts of the lattices of loops of level `N` there is a section to the graphs of loops.  It
makes the pairs of lattices over the chart a product, on which twisted products are external
products.

## Main definitions and results

* `SatakeTheory.PairChart`: the charts.
* `SatakeTheory.exists_pairChart`: they exist round the lattice of every loop of level `N`.
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry DerivedGeometry ClassicalLanglands LanglandsStatement
  LanglandsSatake
open AlgebraicGeometry (LoopGroup ArcGroup JetAlgebra)
open scoped TensorProduct

namespace SatakeTheory

attribute [local instance] MatrixRealisation.smooth_latticeAmbient

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] {ρ : MatrixRealisation k H}

section Slice

variable {a b : ℕ} {R : Type u} [CommRing R] [Algebra k R] (D : SliceData ρ a b R)

/-- Evaluation of jets at the unit. -/
def evalUnitJet (k H R : Type u) [Field k] [CommRing H] [HopfAlgebra k H] [CommRing R] [Algebra k R]
    (n : ℕ) : R ⊗[k] JetAlgebra k H n →ₐ[R] R :=
  Algebra.TensorProduct.lift (AlgHom.id R R)
    ((Algebra.ofId k R).comp (ArcGroup.jetPoint (1 : ArcGroup k H k) n)) fun _ _ => Commute.all _ _

/-- The section of a slice by unit matrices. -/
def sliceSection : parameterSpace (k := k) R ⟶ graphAmbient ρ a b :=
  D.pointHom (S := R) (fun _ => 1) fun j => by rw [Matrix.det_one]; exact isUnit_one

/-- The unit section is the slice of the jets at the unit. -/
theorem sliceSection_left : (sliceSection D).left =
    Spec.map (CommRingCat.ofHom (evalUnitJet k H R (2 * a)).toRingHom) ≫ D.jetPointHom.left := by
  let : Algebra (R ⊗[k] JetAlgebra k H (2 * a)) R := (evalUnitJet k H R (2 * a)).toRingHom.toAlgebra
  have : IsScalarTower R (R ⊗[k] JetAlgebra k H (2 * a)) R :=
    IsScalarTower.of_algebraMap_eq (R := R) (S := R ⊗[k] JetAlgebra k H (2 * a)) (A := R)
      fun r => (AlgHom.commutes (evalUnitJet k H R (2 * a)) r).symm
  have : IsScalarTower k (R ⊗[k] JetAlgebra k H (2 * a)) R :=
    IsScalarTower.of_algebraMap_eq (R := k) (S := R ⊗[k] JetAlgebra k H (2 * a)) (A := R)
      fun r => (AlgHom.commutes ((evalUnitJet k H R (2 * a)).restrictScalars k) r).symm
  have e : ∀ j, (jetSliceMatrix ρ a j R).map
      (algebraMap (R ⊗[k] JetAlgebra k H (2 * a)) R) = 1 := fun j => by
    have h := congrArg (fun M : Matrix (ρ.Slots j a) (ρ.Slots j a) k => M.map (algebraMap k R))
      (jetValue_unitArc ρ a j)
    refine Eq.trans ?_ (h.trans (Matrix.map_one _ (map_zero _) (map_one _)))
    ext p q
    simp only [jetSliceMatrix, MatrixRealisation.jetValue, Matrix.map_apply]
    rw [RingHom.algebraMap_toAlgebra]
    exact (Algebra.TensorProduct.lift_tmul (AlgHom.id R R)
      ((Algebra.ofId k R).comp (ArcGroup.jetPoint (1 : ArcGroup k H k) (2 * a)))
        (fun _ _ => Commute.all _ _) 1 (ρ.jetMatrix j a p q)).trans (one_mul _)
  have hu : ∀ j, IsUnit ((jetSliceMatrix ρ a j R).map
      (algebraMap (R ⊗[k] JetAlgebra k H (2 * a)) R)).det := fun j =>
    (congrArg (fun M : Matrix (ρ.Slots j a) (ρ.Slots j a) R => IsUnit M.det) (e j)).mpr
      (by rw [Matrix.det_one]; exact isUnit_one)
  refine Eq.symm ((D.map_point (fun j => jetSliceMatrix ρ a j R)
    (fun j => isUnit_det_jetSliceMatrix ρ a j R) (A := R) hu).trans ?_)
  congr 1
  exact funext e

/-- On the unit section times the smaller window the map to pairs is the graft followed by the
embedding of the chart. -/
theorem sliceSection_graphPair {u : parameterSpace (k := k) R ⟶ ρ.latticeAmbient b k}
    (h : sliceSection D ≫ graphLattice ρ a b = u) :
    prod.map (𝟙 _) (constantGraft D) ≫ chartEmbedding D u =
      prod.map (sliceSection D) (𝟙 _) ≫ graphPair ρ a b := by
  rw [← cancel_epi (productFamilyIso (k := k) (ρ := ρ) (R := R) a).hom, ← lift_graftHom_eq,
    productFamilyIso_hom, prod.lift_map_assoc, Category.comp_id, graphPair, prod.comp_lift,
    prod.lift_fst_assoc, Category.assoc, h]
  refine congrArg (prod.lift _) (Eq.symm ?_)
  refine (D.pointHom_graphAct (S := R) (fun _ => 1) _ fun _ => ⟨1, one_mul 1⟩).trans ?_
  refine (congrArg (· ≫ D.graftHom ≫ ρ.ambientProjection b R) (?_ : _ = 𝟙 _)).trans
    (Category.id_comp _)
  exact Over.OverMorphism.ext (ρ.ambientMap_one a _)

end Slice

/-- A value of a functor in two variables depends only on the functor and the objects. -/
theorem nonempty_iso_of_functor_eq {C D E : Type*} [Category* C] [Category* D] [Category* E]
    {F F' : C ⥤ D ⥤ E} {A A' : C} {B B' : D} {Z : E} (i : Nonempty (Z ≅ (F.obj A).obj B))
    (h : F = F') (hA : A = A') (hB : B = B') : Nonempty (Z ≅ (F'.obj A').obj B') := by
  subst h hA hB
  exact i

variable (ρ) [CharZero k] (a N : ℕ)

/-- **A chart of the pairs of lattices**: an open part of the lattices with a section to the graphs
that makes the pairs of lattices over it a product. -/
structure PairChart where
  /-- The base of the chart. -/
  base : Over (Spec (CommRingCat.of k))
  property : smoothSeparatedFiniteType k base
  /-- The lattices. -/
  lattice : base ⟶ ρ.latticeAmbient (a + N) k
  isOpenImmersion_lattice : IsOpenImmersion lattice.left
  /-- The graphs. -/
  graph : base ⟶ graphAmbient ρ a (a + N)
  graph_comp : graph ≫ graphLattice ρ a (a + N) = lattice
  subset_preimage : lattice.left ⁻¹' closure (ρ.loopClosedPoint (a + N) '' {g | ρ.IsBounded N g}) ⊆
    graph.left ⁻¹' loopGraphLocus ρ a N
  /-- The lattices of level `a` in the fibres. -/
  fibre : ρ.latticeAmbient a k ⟶ ρ.latticeAmbient (a + N) k
  isClosedImmersion_fibre : IsClosedImmersion fibre.left
  /-- The pairs over the base. -/
  pairs : base ⨯ ρ.latticeAmbient (a + N) k ⟶ pairAmbient ρ (a + N)
  isOpenImmersion_pairs : IsOpenImmersion pairs.left
  pairs_fst : pairs ≫ prod.fst = prod.fst ≫ lattice
  range_pairs : Set.range pairs.left =
    (prod.fst : pairAmbient ρ (a + N) ⟶ _).left ⁻¹' Set.range lattice.left
  map_fibre_pairs : prod.map (𝟙 _) fibre ≫ pairs = prod.map graph (𝟙 _) ≫ graphPair ρ a (a + N)

namespace PairChart

variable {ρ a N} (c : PairChart ρ a N)

instance : IsOpenImmersion c.lattice.left := c.isOpenImmersion_lattice

instance : IsClosedImmersion c.fibre.left := c.isClosedImmersion_fibre

instance : IsOpenImmersion c.pairs.left := c.isOpenImmersion_pairs

instance : Smooth c.base.hom := c.property.1

/-- On the chart twisted products are external products. -/
def IsProductChart : Prop :=
  ∀ (A : SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient (a + N) k)))
    (B : SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient a k))),
    IsHolonomicDModule A →
    IsZeroOn A ⟨(closure (ρ.loopClosedPoint (a + N) '' {g | ρ.IsBounded N g}))ᶜ,
      isClosed_closure.isOpen_compl⟩ →
    IsHolonomicDModule B →
    IsInvariantAlong (ρ.ambientAction a) (ρ.ambientProjection a (JetAlgebra k H (2 * a))) B →
    Nonempty ((restrictDModules c.pairs).obj (((twistedProduct ρ a (a + N)).obj A).obj B) ≅
      ((externalProduct c.base (ρ.latticeAmbient (a + N) k)).obj
        ((restrictDModules c.lattice).obj A)).obj ((pushforwardDModule c.fibre).obj B))

end PairChart

variable [IsAlgClosed k] [ConnectedSpace (PrimeSpectrum H)] {X : Type u} [AddCommGroup X]
  [Module.Free ℤ X] [Module.Finite ℤ X] (hG : HopfAlgebra.IsReductive k H)
  (P : HopfAlgebra.BorelTorus k H X) {N} {g : LoopGroup k H k} (hg : ρ.IsBounded N g)

include hG P hg in
/-- **Charts of pairs exist** round the lattice of every loop of level `N`. -/
theorem exists_pairChart : ∃ c : PairChart ρ a N,
    ρ.loopClosedPoint (a + N) g ∈ Set.range c.lattice.left ∧ c.IsProductChart := by
  have : Algebra.Smooth k H := hG.1
  obtain ⟨R, _, _, D, u₀, hu₀, hgu, huhom, ⟨hpq, hclosed⟩, hlocus⟩ :=
    exists_torsorChart_image ρ hG P (M := a) hg
  let u : parameterSpace (k := k) R ⟶ ρ.latticeAmbient (a + N) k := Over.homMk u₀ huhom
  have : IsOpenImmersion u.left := hu₀
  have hR : Smooth (parameterSpace (k := k) R).hom := by
    rw [← Over.w u]
    infer_instance
  have : Algebra.Smooth k R :=
    RingHom.smooth_algebraMap.1 ((HasRingHomProperty.Spec_iff (P := @Smooth.{u})).1 hR)
  have : Algebra.Smooth k (JetAlgebra k H (2 * a)) := JetAlgebra.smooth k H (2 * a)
  have : Algebra.Smooth k (R ⊗[k] JetAlgebra k H (2 * a)) :=
    Algebra.Smooth.comp k R (R ⊗[k] JetAlgebra k H (2 * a))
  have hsec : Spec.map (CommRingCat.ofHom (evalUnitJet k H R (2 * a)).toRingHom) ≫
      Spec.map (CommRingCat.ofHom (algebraMap R (R ⊗[k] JetAlgebra k H (2 * a)))) = 𝟙 _ := by
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp,
      show (evalUnitJet k H R (2 * a)).toRingHom.comp (algebraMap R _) = RingHom.id R from
        (evalUnitJet k H R (2 * a)).comp_algebraMap]
    exact Spec.map_id _
  have hu : sliceSection D ≫ graphLattice ρ a (a + N) = u := Over.OverMorphism.ext (by
    rw [Over.comp_left, sliceSection_left, Category.assoc]
    refine (congrArg (_ ≫ ·) hpq).trans ?_
    exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ u₀) hsec).trans (Category.id_comp _)))
  have := isOpenImmersion_chartEmbedding D u
  refine ⟨⟨parameterSpace R, ⟨hR, inferInstanceAs (IsSeparated (Spec.map _)),
    inferInstanceAs (QuasiCompact (Spec.map _))⟩, u, hu₀, sliceSection D, hu, fun x hx => ?_,
    constantGraft D, isClosedImmersion_constantGraft D, chartEmbedding D u,
    inferInstance, chartEmbedding_fst D u, range_chartEmbedding D u,
    sliceSection_graphPair D hu⟩, hgu, fun A B hA hA₀ hB hinv =>
      nonempty_iso_of_functor_eq (nonempty_restrict_twistedProduct_iso ρ D u hG hpq _ hclosed
        hlocus hA hA₀ hB hinv) rfl rfl rfl⟩
  rw [Set.mem_preimage, sliceSection_left, Scheme.Hom.comp_apply]
  refine (hlocus.ge ⟨_, ?_, rfl⟩).1
  have h := (Scheme.Hom.comp_apply _ _ x).symm.trans (congrArg (fun f => f.base x) hsec)
  exact (congrArg (fun y => u.left y ∈ closure _) h).mpr hx

end SatakeTheory

end
