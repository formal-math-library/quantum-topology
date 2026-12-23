import Canon.Lemmas.SatakeTheory.DisjointAction.Proofs.BackLifts
import Canon.Lemmas.SatakeTheory.Existence.Gluing.Proofs.TupleLabels
import Canon.Lemmas.SatakeTheory.Existence.Strata.LabelledSpace
import Canon.Lemmas.SatakeTheory.Existence.Strata.LocusEquivalence

/-!
# The tuples restrict to loci of labelled points

The tuples over a part whose labels reach those of the whole are the tuples over the whole whose
points agree and are disjoint as those of the part.

## Main definitions

* `SatakeTheory.tupleLabelledSpace`: the tuples, as a labelled space.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry Opposite Limits DerivedGeometry InfinityCat ClassicalLanglands
  LanglandsStatement SSet LanglandsSpectral LanglandsTheory LanglandsTheory.Hecke
open LanglandsStatement.FactorisationOperation (labelMap labelMap_comp colour Label)

namespace SatakeTheory

variable {k : Type u} [Field k] (X : Over (Spec (CommRingCat.of k)))
  {ρ σ : FactorisationOperation.{u + 1}}

variable (σ) in
/-- The points of different clusters are disjoint. -/
theorem isDisjoint_ofTuples {i j : Label σ} (h : ¬ (colour σ).cluster i j)
    (b : (classicalTuples X σ).obj) : (PointLabels.ofTuples X σ).IsDisjoint i j b :=
  b.1.2.down.2 _ _ fun h' => h ((eqToHom b.2).post.reflects _ _ _ i j h')

/-- The points of the end of a map over a map of operations. -/
theorem point_ofTuples_of_isMapOver {f : ρ ⟶ σ} {a : (classicalTuples X ρ).obj}
    {b : (classicalTuples X σ).obj} {m : a.1 ⟶ b.1}
    (hm : IsMapOver (CategoryOfElements.π (operationTupleFunctor X)) f m) (i : Label σ) :
    testHom m.1.2 ≫ (PointLabels.ofTuples X ρ).point (labelMap f i) a =
      (PointLabels.ofTuples X σ).point i b := by
  obtain ⟨ha, hb, _, e⟩ := hm
  refine Eq.trans ?_ (point_tupleLabelMap m _).symm
  refine congrArg (testHom m.1.2 ≫ a.1.2.down.1 ·) ?_
  refine (labelMap_comp _ i).symm.trans (Eq.trans ?_ (labelMap_comp _ i))
  refine congrArg (labelMap · i) ?_
  rw [show m.1.1 = _ from congrArg Prod.fst e]
  exact ((Category.assoc _ _ _).trans (congrArg (eqToHom ha ≫ ·) ((Category.assoc _ _ _).trans
    ((congrArg (f ≫ ·) (eqToHom_trans _ _)).trans (Category.comp_id f))))).symm

/-- The tuples moved along a map of operations have points that agree and are disjoint as those of
the whole. -/
theorem operationTransport_tuples_mem_locus (f : ρ ⟶ σ) (a : (classicalTuples X ρ).obj) :
    (operationTransport (CategoryOfElements.π (operationTupleFunctor X)) (exists_isHomLift_tuples X)
      (existsUnique_factor_tuples X) f).obj a ∈ (PointLabels.ofTuples X σ).locus
        (Setoid.ker (labelMap f)) ((colour ρ).cluster.comap (labelMap f)) := by
  let T := operationTransport (CategoryOfElements.π (operationTupleFunctor X))
    (exists_isHomLift_tuples X) (existsUnique_factor_tuples X) f
  have h := point_ofTuples_of_isMapOver X (a := a) (b := T.obj a)
    (isMapOver_transportHom (exists_isHomLift_tuples X) f a)
  refine ⟨fun i j hij => ?_, fun i j hij => ?_⟩
  · exact (h i).symm.trans ((congrArg (testHom _ ≫ (PointLabels.ofTuples X ρ).point · a) hij).trans
      (h j))
  · change LiesOffGraphs (fun _ : PUnit.{1} =>
      ((PointLabels.ofTuples X σ).point i (T.obj a)).left) (𝟙 _)
        ((PointLabels.ofTuples X σ).point j (T.obj a)).left
    rw [← h i, ← h j]
    exact LiesOffGraphs.restrict (isDisjoint_ofTuples X ρ hij a) (testHom _).left

/-- **Tuples have backward lifts** along a part whose labels are onto those of the whole, at points
that agree and are disjoint as those of the part. -/
theorem hasBackLift_tuples {f : ρ ⟶ σ} (hf : Function.Surjective (labelMap f))
    {R : CommAlgCat.{u} k} (y : OperationTuple X (σ, R))
    (hy : ∀ i j, labelMap f i = labelMap f j → y.1 i = y.1 j)
    (hd : ∀ i j, ¬ (colour ρ).cluster (labelMap f i) (labelMap f j) →
      LiesOffGraphs (fun _ : PUnit.{1} => (y.1 i).left) (𝟙 _) (y.1 j).left) :
    DisjointAction.HasBackLift (CategoryOfElements.π (operationTupleFunctor X)) f
      ⟨(σ, R), ⟨y⟩⟩ := by
  let x : Label ρ → (testScheme R ⟶ X) := fun i => y.1 (Function.surjInv hf i)
  have hx (i : Label σ) : x (labelMap f i) = y.1 i := hy _ _ (Function.surjInv_eq hf _)
  have hxd : IsClusterDisjoint X (colour ρ) x := fun i j hij =>
    hd _ _ (by rwa [Function.surjInv_eq hf, Function.surjInv_eq hf])
  let a : (operationTupleFunctor X).Elements := ⟨(ρ, R), ⟨x, hxd⟩⟩
  let m : a ⟶ ⟨(σ, R), ⟨y⟩⟩ :=
    ⟨Prod.mkHom f (𝟙 R), congrArg ULift.up (Subtype.ext (funext fun i => by
      change (algSpec _).map (𝟙 R).op ≫ x (labelMap f i) = y.1 i
      rw [hx, op_id, CategoryTheory.Functor.map_id, Category.id_comp]))⟩
  refine ⟨a, m, ⟨rfl, rfl, rfl, Prod.ext ((Category.id_comp _).trans (Category.comp_id _)).symm
    rfl⟩, ?_⟩
  rintro ⟨⟨ρ', R'⟩, z⟩ g ⟨ha, hb, h, e⟩
  change ρ' = ρ at ha
  change R' = R at h
  subst ha h
  have hg : g.1 = Prod.mkHom f (𝟙 R') :=
    e.trans (Prod.ext ((Category.id_comp _).trans (Category.comp_id _)) rfl)
  obtain rfl : z = ⟨x, hxd⟩ := by
    refine congrArg ULift.up (Subtype.ext (funext fun i => ?_))
    obtain ⟨j, rfl⟩ := hf i
    have hz := (point_tupleLabelMap g j).trans (congrArg (fun q : (ρ', R') ⟶ (σ, R') =>
      (algSpec (CommRingCat.of k)).map q.2.op ≫ z.down.1 (labelMap q.1 j)) hg)
    refine Eq.trans ?_ (hz.symm.trans (hx j).symm)
    rw [show (Prod.mkHom f (𝟙 R')).2.op = 𝟙 _ from rfl, CategoryTheory.Functor.map_id,
      Category.id_comp]
  refine ⟨𝟙 a, ⟨⟨rfl, rfl, rfl, ?_⟩, ?_⟩, fun χ ⟨⟨_, _, _, e'⟩, _⟩ => ?_⟩
  · exact Prod.ext ((Category.id_comp _).trans (Category.comp_id _)).symm rfl
  · exact (Category.id_comp m).trans (CategoryOfElements.ext _ _ _ hg.symm)
  · exact CategoryOfElements.ext _ _ _ (e'.trans (Prod.ext
      ((Category.id_comp _).trans (Category.comp_id _)) rfl))

/-- **Tuples over a part whose labels reach those of the whole**, as the locus over the whole. -/
theorem exists_locusTransport_tuples {f : ρ ⟶ σ} (hf : Function.Surjective (labelMap f)) :
    ∃ (h : operationPrestack _ _ (OneLabel.leftFibrations_lift_tuples X) ρ ⟶
        operationPrestack _ _ (OneLabel.leftFibrations_lift_tuples X) σ)
      (w : operationPrestack _ _ (OneLabel.leftFibrations_lift_tuples X) ρ ⟶
        (PointLabels.ofTuples X σ).part (Setoid.ker (labelMap f))
          ((colour ρ).cluster.comap (labelMap f)) (classicalTuplesIso X σ).inv),
      IsPointTransport (OneLabel.leftFibrations_lift_tuples X) f h ∧
        Prestack.IsPointwiseEquivalence w ∧ w ≫ Prestack.subprestackMap _ _ = h := by
  obtain ⟨w, hw, hwh⟩ := exists_isPointwiseEquivalence_subprestack
    (hP := fun {_ _} φ => PointLabels.locus_of_hom φ)
    (PointLabels.ofTuples X σ).deRhamSet_locus_closed _ (operationTransport_tuples_mem_locus X f)
    (fun R _ => DisjointAction.isEquivalence_restrictedTransport _ _ f _ R fun b hb => by
      obtain ⟨⟨⟨σ', R⟩, y⟩, h⟩ := b
      change σ' = σ at h
      subst h
      have hy : ∀ i, (PointLabels.ofTuples X σ').point i ⟨⟨⟨σ', R⟩, y⟩, rfl⟩ = y.down.1 i :=
        fun i => congrArg y.down.1 (FactorisationOperation.labelMap_id i)
      refine hasBackLift_tuples X hf y.down
        (fun i j hij => (hy i).symm.trans ((hb.1 i j hij).trans (hy j))) fun i j hij => ?_
      exact (congrArg₂ (fun p q : testScheme R ⟶ X =>
        LiesOffGraphs (fun _ : PUnit.{1} => p.left) (𝟙 _) q.left) (hy i) (hy j)).mp (hb.2 i j hij))
    (classicalTuplesIso X ρ).symm (classicalTuplesIso X σ).symm
  exact ⟨_, w, exists_operationPrestackMap_transport _ _ (isPullback_tupleChains X) _ f, hw, hwh⟩

/-- **The tuples** have their own points. -/
def tupleLabelledSpace : LabelledSpace X (OneLabel.leftFibrations_lift_tuples X) where
  prestack := classicalTuples X
  labels := PointLabels.ofTuples X
  map σ := (classicalTuplesIso X σ).inv
  mem_locus σ b := ⟨fun _ _ h => congrArg (fun i => (PointLabels.ofTuples X σ).point i b) h,
    fun _ _ h => isDisjoint_ofTuples X σ h b⟩
  exists_transport hf := exists_locusTransport_tuples X hf.surjective

end SatakeTheory

end
