import Canon.DerivedGeometry.QuotientPrestack
import Canon.DerivedGeometry.SchemePoints
import Canon.Lemmas.LanglandsSatake.Level.InclusionSquares
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.DiscJetAlgebra
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.DiscJetMatrix

/-!
# The action of jets on the points of the lattice ambient

Invertible matrices over an algebra act on the points of the lattice ambient over that algebra.  So
do the jets of changes of coordinate and arcs, through their matrices.

## Main definitions

* `LanglandsStatement.MatrixRealisation.constantPoint`: a point over `k` as a point over its
  algebra.
* `LanglandsStatement.MatrixRealisation.movedPoint`: its image under matrices.
* `LanglandsStatement.MatrixRealisation.discJetAction ρ N g`: the action of a jet over an algebra.
* `LanglandsStatement.MatrixRealisation.discJetPoints ρ N`: the action of the group of jets on the
  functor of points.

## Main results

* `LanglandsStatement.MatrixRealisation.comp_discJetAction`: the action of a jet over an algebra on
  points.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry DerivedGeometry Opposite SatakeTheory.OneLabel

namespace LanglandsStatement.MatrixRealisation

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] (ρ : MatrixRealisation k H)
  (N : ℕ)

section Family

variable {R S : CommAlgCat.{u} k} {K : Type u} [CommRing K] [Algebra k K]
  (x : (algSpec (.of k)).obj (op R) ⟶ ρ.latticeAmbient N k)

/-- A point of the ambient, as a point over its algebra. -/
def constantPoint : (algSpec (.of k)).obj (op R) ⟶
    (Over.map (Spec.map (CommRingCat.ofHom (algebraMap k R)))).obj (ρ.latticeAmbient N R) :=
  Over.homMk ((LanglandsSatake.isPullback_ambientProjection ρ N R).lift x.left (𝟙 _)
      ((Over.w x).trans (Category.id_comp _).symm))
    ((Category.assoc _ _ _).symm.trans ((congrArg
      (· ≫ Spec.map (CommRingCat.ofHom (algebraMap k R))) (IsPullback.lift_snd _ _ _ _)).trans
        (Category.id_comp _)))

theorem constantPoint_projection : ρ.constantPoint N x ≫ ρ.ambientProjection N R = x :=
  Over.OverMorphism.ext (IsPullback.lift_fst _ _ _ _)

theorem constantPoint_hom : (ρ.constantPoint N x).left ≫ (ρ.latticeAmbient N R).hom = 𝟙 _ :=
  IsPullback.lift_snd _ _ _ _

/-- The image of a point under invertible matrices over its algebra. -/
def movedPoint (C : ∀ j, Matrix (ρ.Slots j N) (ρ.Slots j N) R) (hC : ∀ j, ∃ D, C j * D = 1) :
    (algSpec (.of k)).obj (op R) ⟶ ρ.latticeAmbient N k :=
  ρ.constantPoint N x ≫ ρ.familyAction N C hC

theorem movedPoint_one (h : ∀ j, ∃ D, (1 : Matrix (ρ.Slots j N) (ρ.Slots j N) R) * D = 1) :
    ρ.movedPoint N x (fun _ => 1) h = x :=
  ρ.constantPoint_projection N x

variable {x} in
theorem movedPoint_congr {C C' : ∀ j, Matrix (ρ.Slots j N) (ρ.Slots j N) R} (h : ∀ j, C j = C' j)
    (hC : ∀ j, ∃ D, C j * D = 1) (hC' : ∀ j, ∃ D, C' j * D = 1) :
    ρ.movedPoint N x C hC = ρ.movedPoint N x C' hC' := by
  obtain rfl := funext h
  rfl

/-- Two families of matrices act in a row as their product. -/
theorem movedPoint_movedPoint {C D : ∀ j, Matrix (ρ.Slots j N) (ρ.Slots j N) R}
    (hC : ∀ j, ∃ E, C j * E = 1) (hD : ∀ j, ∃ E, D j * E = 1) (h : ∀ j, ∃ E, D j * C j * E = 1) :
    ρ.movedPoint N (ρ.movedPoint N x D hD) C hC = ρ.movedPoint N x (fun j => D j * C j) h := by
  have e (j) : D j * (C j).map (RingHom.id R) = D j * C j := by rw [RingHom.coe_id, Matrix.map_id]
  have hy : (ρ.constantPoint N (ρ.movedPoint N x D hD)).left =
      (ρ.constantPoint N x).left ≫ ρ.ambientMap N (RingHom.id R) D hD := by
    refine (LanglandsSatake.isPullback_ambientProjection ρ N R).hom_ext ?_ ?_
    · rw [Category.assoc, LanglandsSatake.ambientMap_id_comp_projection]
      exact congrArg Over.Hom.left (ρ.constantPoint_projection N _)
    · rw [Category.assoc, ambientMap_hom, constantPoint_hom]
      exact ((congrArg (· ≫ Spec.map _) (ρ.constantPoint_hom N x)).trans
        ((Category.id_comp _).trans (Spec.map_id _))).symm
  refine Over.OverMorphism.ext ((congrArg (· ≫ (ρ.familyAction N C hC).left) hy).trans
    ((Category.assoc _ _ _).trans ?_))
  refine congrArg ((ρ.constantPoint N x).left ≫ ·)
    ((ambientMap_comp ρ N (algebraMap k R) C hC (RingHom.id R) D hD fun j => ?_).trans ?_)
  · rw [e j]
    exact h j
  · exact ρ.ambientMap_congr N (RingHom.id_comp _) (funext e) _ _

variable {N} in
/-- **A family of matrices acts on a point as its value there.** -/
theorem comp_familyAction (φ : K →ₐ[k] R) (y : (algSpec (.of k)).obj (op R) ⟶
      (Over.map (Spec.map (CommRingCat.ofHom (algebraMap k K)))).obj (ρ.latticeAmbient N K))
    (hy : y.left ≫ (ρ.latticeAmbient N K).hom = Spec.map (CommRingCat.ofHom φ.toRingHom))
    {C : ∀ j, Matrix (ρ.Slots j N) (ρ.Slots j N) K} (hC : ∀ j, ∃ D, C j * D = 1)
    (hC' : ∀ j, ∃ D, (C j).map φ * D = 1) : y ≫ ρ.familyAction N C hC =
      ρ.movedPoint N (y ≫ ρ.ambientProjection N K) (fun j => (C j).map φ) hC' := by
  have hone (j) : (1 : Matrix (ρ.Slots j N) (ρ.Slots j N) R) *
      (1 : Matrix (ρ.Slots j N) (ρ.Slots j N) K).map φ.toRingHom = 1 := by
    rw [Matrix.map_one _ (map_zero _) (map_one _), one_mul]
  have hC'' (j) : (1 : Matrix (ρ.Slots j N) (ρ.Slots j N) R) * (C j).map φ.toRingHom =
      (C j).map φ := one_mul _
  have hφ : φ.toRingHom.comp (algebraMap k K) = algebraMap k R := φ.comp_algebraMap
  set x := y ≫ ρ.ambientProjection N K with hx
  have hy' : y.left = (ρ.constantPoint N x).left ≫
      ρ.ambientMap N φ.toRingHom (fun _ => 1) fun _ => ⟨1, one_mul 1⟩ := by
    refine (LanglandsSatake.isPullback_ambientProjection ρ N K).hom_ext ?_ ?_
    · rw [Category.assoc, ambientProjection_left_eq_ambientMap,
        ambientMap_comp ρ N _ _ _ _ _ _ fun j => ⟨1, by rw [hone j, mul_one]⟩,
        ρ.ambientMap_congr N hφ (funext hone) _ fun j => ⟨1, mul_one 1⟩]
      exact congrArg Over.Hom.left (ρ.constantPoint_projection N x).symm
    · rw [Category.assoc, ambientMap_hom, hy]
      exact ((congrArg (· ≫ Spec.map _) (ρ.constantPoint_hom N x)).trans (Category.id_comp _)).symm
  refine Over.OverMorphism.ext ?_
  rw [movedPoint, Over.comp_left, Over.comp_left, hy', Category.assoc]
  refine congrArg ((ρ.constantPoint N x).left ≫ ·) ((ambientMap_comp ρ N _ C hC _ _ _
    fun j => (hC'' j).symm ▸ hC' j).trans ?_)
  exact ρ.ambientMap_congr N hφ (funext hC'') _ _

/-- The image of a point under matrices is natural in maps of algebras. -/
theorem map_movedPoint (f : R ⟶ S) {C : ∀ j, Matrix (ρ.Slots j N) (ρ.Slots j N) R}
    (hC : ∀ j, ∃ D, C j * D = 1) (hC' : ∀ j, ∃ D, (C j).map f.hom * D = 1) :
    (algSpec (.of k)).map f.op ≫ ρ.movedPoint N x C hC =
      ρ.movedPoint N ((algSpec (.of k)).map f.op ≫ x) (fun j => (C j).map f.hom) hC' := by
  have h := ρ.comp_familyAction f.hom ((algSpec (.of k)).map f.op ≫ ρ.constantPoint N x)
    (((Category.assoc _ _ _).trans (congrArg (((algSpec (.of k)).map f.op).left ≫ ·)
      (ρ.constantPoint_hom N x))).trans (Category.comp_id _)) hC hC'
  rw [Category.assoc, Category.assoc, constantPoint_projection] at h
  exact h

end Family

/-- The action of a jet over an algebra on the lattice ambient, as a map from the ambient over the
algebra. -/
def discJetAction {K : Type u} [CommRing K] [Algebra k K] (g : DiscJet k H K (2 * N)) :
    (Over.map (Spec.map (CommRingCat.ofHom (algebraMap k K)))).obj (ρ.latticeAmbient N K) ⟶
      ρ.latticeAmbient N k :=
  ρ.familyAction N (fun j => ρ.discJetMatrix N j g) fun j => ⟨_, ρ.discJetMatrix_mul_inv N j g⟩

/-- **The action of the jets on the points of the lattice ambient.** -/
def discJetPoints : ActedFunctor (DiscJet.functor k H (2 * N)) where
  space := (Scheme.schemePoints (.of k)).obj (ρ.latticeAmbient N k)
  act _ :=
    { toFun g x := ρ.movedPoint N x (fun j => ρ.discJetMatrix N j g)
        fun j => ⟨_, ρ.discJetMatrix_mul_inv N j g⟩
      map_one' := funext fun x =>
        (ρ.movedPoint_congr N (fun _ => ρ.discJetMatrix_one N _) _ fun _ => ⟨1, one_mul 1⟩).trans
          (ρ.movedPoint_one N x _)
      map_mul' g h := funext fun x =>
        (ρ.movedPoint_congr N (fun j => ρ.discJetMatrix_mul N j g h) _ fun j =>
          ⟨_, (ρ.discJetMatrix_mul N j g h).symm ▸ ρ.discJetMatrix_mul_inv N j (g * h)⟩).trans
          (ρ.movedPoint_movedPoint N x _ _ _).symm }
  natural f g x := (ρ.map_movedPoint N x f _ fun j =>
      ⟨_, (ρ.discJetMatrix_map N j g f.hom).symm ▸ ρ.discJetMatrix_mul_inv N j _⟩).trans
    (ρ.movedPoint_congr N (fun j => (ρ.discJetMatrix_map N j g f.hom).symm) _ _)

theorem discJetPoints_act {R : CommAlgCat.{u} k} (g : DiscJet k H R (2 * N))
    (x : (algSpec (.of k)).obj (op R) ⟶ ρ.latticeAmbient N k) : (ρ.discJetPoints N).act R g x =
      ρ.movedPoint N x (fun j => ρ.discJetMatrix N j g)
        fun j => ⟨_, ρ.discJetMatrix_mul_inv N j g⟩ :=
  rfl

variable {N} in
/-- **The action of a jet over an algebra on points is that of its values.** -/
theorem comp_discJetAction {R : CommAlgCat.{u} k} {K : Type u} [CommRing K] [Algebra k K]
    (g : DiscJet k H K (2 * N)) (φ : K →ₐ[k] R) (y : (algSpec (.of k)).obj (op R) ⟶
      (Over.map (Spec.map (CommRingCat.ofHom (algebraMap k K)))).obj (ρ.latticeAmbient N K))
    (hy : y.left ≫ (ρ.latticeAmbient N K).hom = Spec.map (CommRingCat.ofHom φ.toRingHom)) :
    y ≫ ρ.discJetAction N g =
      (ρ.discJetPoints N).act R (DiscJet.map φ g) (y ≫ ρ.ambientProjection N K) :=
  have h (j) := ρ.discJetMatrix_map N j g φ
  (ρ.comp_familyAction φ y hy _ fun j => ⟨_, h j ▸ ρ.discJetMatrix_mul_inv N j _⟩).trans
    ((ρ.movedPoint_congr N (fun j => (h j).symm) _ _).trans (ρ.discJetPoints_act N _ _).symm)

end LanglandsStatement.MatrixRealisation

end
