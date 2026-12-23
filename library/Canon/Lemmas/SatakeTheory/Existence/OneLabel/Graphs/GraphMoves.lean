import Canon.Lemmas.LanglandsSatake.Exact.GraphTranslation
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Graphs.GraphPoint
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.JetLevels

/-!
# Jets acting on graphs at both ends

The jets of changes of coordinate and arcs have graphs between a window and itself, which compose
as the jets multiply.  So two jets move a graph between two windows, one at each end.  On the graph
of a loop this is a change of the coordinate with arcs on both sides of the loop.

## Main definitions and results

* `SatakeTheory.OneLabel.graphMul`, `SatakeTheory.OneLabel.graphImage`: composites and images on points.
* `SatakeTheory.OneLabel.discJetGraph`: the graph of a jet.
* `SatakeTheory.OneLabel.moveGraph`: a graph moved at both ends.
* `SatakeTheory.OneLabel.moveGraph_graphPointOver`: the graphs of loops.
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry LanglandsStatement LanglandsSatake Grassmannian
  Opposite
open scoped LaurentSeries Matrix

namespace SatakeTheory.OneLabel

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] {ρ : MatrixRealisation k H}
  {a b c d : ℕ}

section Compose

variable {Z Z' : Over (Spec (CommRingCat.of k))}

/-- The composite of two points of the graph ambients. -/
def graphMul (x : Z ⟶ graphAmbient ρ b c) (y : Z ⟶ graphAmbient ρ a b) : Z ⟶ graphAmbient ρ a c :=
  prod.lift x y ≫ graphComp ρ a b c

/-- The image of a point of the lattice ambient under one of the graph ambient. -/
def graphImage (x : Z ⟶ graphAmbient ρ a b) (v : Z ⟶ ρ.latticeAmbient a k) :
    Z ⟶ ρ.latticeAmbient b k :=
  prod.lift x v ≫ graphAct ρ a b

theorem comp_graphMul (f : Z' ⟶ Z) (x : Z ⟶ graphAmbient ρ b c) (y : Z ⟶ graphAmbient ρ a b) :
    f ≫ graphMul x y = graphMul (f ≫ x) (f ≫ y) := by
  rw [graphMul, ← Category.assoc, prod.comp_lift]
  rfl

theorem graphMul_assoc (x : Z ⟶ graphAmbient ρ c d) (y : Z ⟶ graphAmbient ρ b c)
    (z : Z ⟶ graphAmbient ρ a b) : graphMul (graphMul x y) z = graphMul x (graphMul y z) := by
  have h := congrArg (prod.lift (prod.lift x y) z ≫ ·) (graphComp_assoc ρ a b c d)
  simp only [prod.lift_map_assoc, Category.comp_id] at h
  rw [← Category.assoc, lift_associator_hom, prod.lift_map_assoc, Category.comp_id] at h
  exact h

theorem graphImage_graphMul (x : Z ⟶ graphAmbient ρ b c) (y : Z ⟶ graphAmbient ρ a b)
    (v : Z ⟶ ρ.latticeAmbient a k) :
    graphImage (graphMul x y) v = graphImage x (graphImage y v) := by
  have h := congrArg (prod.lift (prod.lift x y) v ≫ ·) (graphComp_act ρ a b c)
  simp only [prod.lift_map_assoc, Category.comp_id] at h
  rw [← Category.assoc, lift_associator_hom, prod.lift_map_assoc, Category.comp_id] at h
  exact h

theorem comp_graphLattice (x : Z ⟶ graphAmbient ρ a b) :
    x ≫ graphLattice ρ a b = graphImage x (originMap ρ Z a) := by
  rw [graphLattice, ← Category.assoc, prod.comp_lift, Category.comp_id, comp_originMap]
  rfl

end Compose

section Unit

variable {A : Type u} [CommRing A] {ι κ : Type u} [Fintype ι] [DecidableEq ι]

/-- The graph of the identity is a unit on the right. -/
theorem relationComp_one_ker (N : Submodule A (ι ⊕ κ → A)) : relationComp N (LinearMap.ker
    (Matrix.fromCols (1 : Matrix ι ι A) (1 : Matrix ι ι A)).mulVecLin) = N := by
  ext x
  rw [← Sum.elim_comp_inl_inr x]
  simp only [mem_relationComp, mem_ker_fromCols_one, Matrix.one_mulVec]
  refine ⟨fun ⟨β, h, e⟩ => ?_, fun h => ⟨-(x ∘ Sum.inl), add_neg_cancel _, by rwa [neg_neg]⟩⟩
  rwa [eq_neg_of_add_eq_zero_left h]

variable [Fintype κ] [DecidableEq κ]

omit [Fintype ι] [DecidableEq ι] in
theorem mem_relationComp_ker_left {ν : Type u} [Fintype ν] {N : Submodule A (ι ⊕ κ → A)}
    (C : Matrix κ ν A) {α : ι → A} {β : ν → A} : Sum.elim α β ∈ relationComp
      (LinearMap.ker (Matrix.fromCols (1 : Matrix κ κ A) C).mulVecLin) N ↔
        Sum.elim α (C *ᵥ β) ∈ N := by
  simp only [mem_relationComp, mem_ker_fromCols_one, neg_add_eq_zero]
  exact ⟨fun ⟨_, h, e⟩ => e ▸ h, fun h => ⟨_, h, rfl⟩⟩

theorem mem_relationComp_ker_right {ν : Type u} {N : Submodule A (ι ⊕ ν → A)} {C D : Matrix ι ι A}
    (h : D * C = 1) {α : ι → A} {β : ν → A} : Sum.elim α β ∈ relationComp N
      (LinearMap.ker (Matrix.fromCols (1 : Matrix ι ι A) C).mulVecLin) ↔
        Sum.elim (D *ᵥ α) β ∈ N := by
  have h' := mul_eq_one_comm.1 h
  simp only [mem_relationComp, mem_ker_fromCols_one]
  constructor
  · rintro ⟨γ, e, hγ⟩
    rwa [eq_neg_of_add_eq_zero_left e, Matrix.mulVec_neg, Matrix.mulVec_mulVec, h,
      Matrix.one_mulVec]
  · refine fun hN => ⟨-(D *ᵥ α), ?_, by rwa [neg_neg]⟩
    rw [Matrix.mulVec_neg, Matrix.mulVec_mulVec, h', Matrix.one_mulVec, add_neg_cancel]

end Unit

section Jet

variable {R S : CommAlgCat.{u} k} (γ γ' : DiscJet k H R (2 * b))

variable (ρ b) in
/-- The graph of a jet. -/
def discJetGraph (γ : DiscJet k H R (2 * b)) :
    (algSpec (.of k)).obj (op R) ⟶ graphAmbient ρ b b :=
  translationGraph ρ (fun j => ρ.discJetMatrix b j γ) fun j => ⟨_, ρ.discJetMatrix_mul_inv b j γ⟩

/-- The equations of the graph of a jet over another algebra. -/
theorem isPointOf_discJetGraph {A : Type u} [CommRing A] [Algebra k A] [Algebra R A]
    [IsScalarTower k R A] (j : Fin ρ.count) :
    IsPointOf (Spec.map (CommRingCat.ofHom (algebraMap R A)) ≫
        ((discJetGraph ρ b γ ≫ graphProj ρ b b j) ≫ graphFactorι k _ _).left)
      (LinearMap.ker (Matrix.fromCols (1 : Matrix (ρ.Slots j b) (ρ.Slots j b) A)
        ((ρ.discJetMatrix b j γ).map (algebraMap R A))).mulVecLin) := by
  have h := isPointOf_comp_matrixGraphHom (k := k) (𝟙 (baseOver k R))
    (x := Spec.map (CommRingCat.ofHom (algebraMap R A))) (Category.comp_id _)
    (ρ.discJetMatrix b j γ) ⟨_, ρ.discJetMatrix_mul_inv b j γ⟩
  rw [Category.id_comp] at h
  rw [show discJetGraph ρ b γ ≫ graphProj ρ b b j = _ from translationGraph_proj ρ _ _ j]
  exact h

/-- The equations of the graph of a jet. -/
theorem isLocalPoint_discJetGraph (j : Fin ρ.count) :
    IsLocalPoint (LinearMap.ker (Matrix.fromCols (1 : Matrix (ρ.Slots j b) (ρ.Slots j b) R)
      (ρ.discJetMatrix b j γ)).mulVecLin)
        ((discJetGraph ρ b γ ≫ graphProj ρ b b j) ≫ graphFactorι k _ _).left := by
  have h := isPointOf_discJetGraph (ρ := ρ) (A := R) γ j
  rw [Algebra.algebraMap_self, RingHom.coe_id, Matrix.map_id,
    show CommRingCat.ofHom (RingHom.id R) = 𝟙 _ from rfl, Spec.map_id] at h
  exact isLocalPoint_of_isPointOf ((congrArg (IsPointOf · _) (Category.id_comp _)).mp h)

/-- The equations of a composite. -/
theorem isLocalPoint_graphMul {x : (algSpec (.of k)).obj (op R) ⟶ graphAmbient ρ b c}
    {y : (algSpec (.of k)).obj (op R) ⟶ graphAmbient ρ a b} {j : Fin ρ.count}
    {W' : Submodule R (ρ.Slots j b ⊕ ρ.Slots j c → R)}
    {W : Submodule R (ρ.Slots j a ⊕ ρ.Slots j b → R)}
    (hx : IsLocalPoint W' ((x ≫ graphProj ρ b c j) ≫ graphFactorι k _ _).left)
    (hy : IsLocalPoint W ((y ≫ graphProj ρ a b j) ≫ graphFactorι k _ _).left) :
    IsLocalPoint (relationComp W' W)
      ((graphMul x y ≫ graphProj ρ a c j) ≫ graphFactorι k _ _).left := by
  have e : graphMul x y ≫ graphProj ρ a c j =
      prod.lift (x ≫ graphProj ρ b c j) (y ≫ graphProj ρ a b j) ≫ compHom k _ _ _ := by
    rw [graphMul, Category.assoc, graphComp_proj, prod.lift_map_assoc]
  rw [e]
  exact IsLocalPoint.compHom hx hy

/-- The graphs of jets compose as the jets multiply. -/
theorem discJetGraph_mul :
    discJetGraph ρ b (γ * γ') = graphMul (discJetGraph ρ b γ) (discJetGraph ρ b γ') := by
  refine graphAmbient_hom_ext_of_isLocalPoint (isLocalPoint_discJetGraph (γ * γ')) fun j => ?_
  rw [MatrixRealisation.discJetMatrix_mul, ← relationComp_ker_fromCols_one]
  exact isLocalPoint_graphMul (isLocalPoint_discJetGraph γ j) (isLocalPoint_discJetGraph γ' j)

/-- The equations of the base change of a point. -/
private theorem isLocalPoint_map [Algebra R S] {f : R ⟶ S} (hf : algebraMap R S = f.hom.toRingHom)
    {ι : Type u} [Fintype ι] {Y Z : Over (Spec (CommRingCat.of k))}
    {y : (algSpec (.of k)).obj (op R) ⟶ Y} {p : Y ⟶ Z} {q : Z ⟶ latticeFactor k ι}
    {N : Submodule R (ι → R)} (h : IsLocalPoint N ((y ≫ p) ≫ q).left) :
    IsLocalPoint (extendSubmodule S N) ((((algSpec (.of k)).map f.op ≫ y) ≫ p) ≫ q).left := by
  have : IsScalarTower k R S := IsScalarTower.of_algebraMap_eq fun r => by
    rw [hf]
    exact (f.hom.commutes r).symm
  have e : ((algSpec (.of k)).map f.op).left = Spec.map (CommRingCat.ofHom (algebraMap R S)) := by
    rw [hf]
    rfl
  rw [Category.assoc, Category.assoc, Over.comp_left, ← Category.assoc y, e]
  exact h.map S

/-- Jets over another algebra. -/
theorem map_discJetGraph (f : R ⟶ S) : (algSpec (.of k)).map f.op ≫ discJetGraph ρ b γ =
    discJetGraph ρ b (DiscJet.map f.hom γ) := by
  refine graphAmbient_hom_ext_of_isLocalPoint (fun j => ?_) (isLocalPoint_discJetGraph _)
  let _ : Algebra R S := f.hom.toRingHom.toAlgebra
  have h := isLocalPoint_map (f := f) rfl (isLocalPoint_discJetGraph (ρ := ρ) γ j)
  rw [extendSubmodule_ker_fintype (T := Matrix.fromRows 1 0) (by
    rw [Matrix.fromCols_mul_fromRows, Matrix.one_mul, Matrix.mul_zero, add_zero])] at h
  convert h using 3
  rw [MatrixRealisation.discJetMatrix_map, Matrix.fromCols_map,
    Matrix.map_one _ (map_zero _) (map_one _)]
  rfl

/-- The graph of the trivial jet is a unit on the left. -/
theorem one_graphMul (x : (algSpec (.of k)).obj (op R) ⟶ graphAmbient ρ a b) :
    graphMul (discJetGraph ρ b 1) x = x := by
  have h := lift_translationGraph_one ρ (K := R) (fun _ => ⟨1, one_mul 1⟩) (𝟙 _) x
  rw [Category.id_comp] at h
  refine Eq.trans ?_ h
  simp only [discJetGraph, MatrixRealisation.discJetMatrix_one]
  rfl

/-- The graph of the trivial jet is a unit on the right. -/
theorem graphMul_one (x : (algSpec (.of k)).obj (op R) ⟶ graphAmbient ρ a b) :
    graphMul x (discJetGraph ρ a 1) = x := by
  refine graphAmbient_hom_ext ρ fun j => ?_
  rw [graphMul, Category.assoc, graphComp_proj, prod.lift_map_assoc]
  set g := x ≫ graphProj ρ a b j
  refine over_hom_ext_of_points (fun A x => ∃ (_ : Algebra k A) (_ : Algebra R A)
    (_ : IsScalarTower k R A) (N : Submodule A (ρ.Slots j a ⊕ ρ.Slots j b → A)),
      IsPointOf (x ≫ (g ≫ graphFactorι k _ _).left) N ∧
        x ≫ (𝟙 (baseOver k R) : _ ⟶ baseOver k R).left =
          Spec.map (CommRingCat.ofHom (algebraMap R A)))
    (fun y => exists_nhd_over_isPointOf _ _ y) ?_
  rintro A x ⟨i, i', i'', N, hN, hx⟩
  have h := isPointOf_discJetGraph (ρ := ρ) (A := A) (1 : DiscJet k H R (2 * a)) j
  have hx' : x = Spec.map (CommRingCat.ofHom (algebraMap R A)) := (Category.comp_id x).symm.trans hx
  rw [MatrixRealisation.discJetMatrix_one, Matrix.map_one _ (map_zero _) (map_one _), ← hx'] at h
  have hl := isPointOf_lift_compHom hN h
  rw [relationComp_one_ker] at hl
  have : IsOpenImmersion (graphFactorι k (ρ.Slots j a) (ρ.Slots j b)).left :=
    isOpenImmersion_graphFactorι k _ _
  refine (cancel_mono (graphFactorι k (ρ.Slots j a) (ρ.Slots j b)).left).1 ?_
  rw [point_comp, point_comp]
  exact hl.unique hN

end Jet

section Image

variable {R : CommAlgCat.{u} k} (γ : DiscJet k H R (2 * b))

/-- The graph of a jet acts on lattices as the jet does. -/
theorem graphImage_discJetGraph (v : (algSpec (.of k)).obj (op R) ⟶ ρ.latticeAmbient b k) :
    graphImage (discJetGraph ρ b γ) v = (ρ.discJetPoints b).act R γ v := by
  have h := congrArg (ρ.constantPoint b v ≫ ·) (lift_translationGraph_act ρ (b := b)
    (fun j => ρ.discJetMatrix b j γ) fun j => ⟨_, ρ.discJetMatrix_mul_inv b j γ⟩)
  have hone : ρ.constantPoint b v ≫ (Over.homMk (ρ.latticeAmbient b R).hom rfl :
      (Over.map (Spec.map (CommRingCat.ofHom (algebraMap k R)))).obj (ρ.latticeAmbient b R) ⟶
        baseOver k R) = 𝟙 (baseOver k R) := Over.OverMorphism.ext (ρ.constantPoint_hom b v)
  refine Eq.trans ?_ h
  rw [← Category.assoc, prod.comp_lift, MatrixRealisation.constantPoint_projection,
    ← Category.assoc, hone]
  exact congrArg (prod.lift · v ≫ graphAct ρ b b) (Category.id_comp _).symm

theorem comap_originKernel {j : Fin ρ.count} :
    (originKernel ρ b j R).comap (ρ.discJetMatrix b j γ).mulVecLin = originKernel ρ b j R := by
  have h (γ : DiscJet k H R (2 * b)) {v : ρ.Slots j b → R} (hv : v ∈ originKernel ρ b j R) :
      ρ.discJetMatrix b j γ *ᵥ v ∈ originKernel ρ b j R := fun p hp =>
    Finset.sum_eq_zero fun q _ => by
      by_cases hq : p.down.2 ≤ q.down.2
      · rw [hv q (hp.trans hq), mul_zero]
      · exact mul_eq_zero_of_left ((ρ.discJetMatrix_apply b j γ p q).trans (if_neg hq)) _
  refine le_antisymm (fun v hv => ?_) fun v hv => h γ hv
  have := h γ⁻¹ hv
  rwa [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, ← MatrixRealisation.discJetMatrix_mul,
    mul_inv_cancel, MatrixRealisation.discJetMatrix_one, Matrix.one_mulVec] at this

/-- Jets keep the trivial lattice. -/
theorem graphImage_discJetGraph_originMap :
    graphImage (discJetGraph ρ b γ) (originMap ρ _ b) = originMap ρ _ b := by
  refine latticeAmbient_hom_ext ρ fun j => Over.OverMorphism.ext ?_
  have hv : IsLocalPoint (originKernel ρ b j R)
      (originMap ρ ((algSpec (.of k)).obj (op R)) b ≫ latticeProj ρ b j).left := by
    rw [originMap_eq_loopPointOver, ← windowKernel_one]
    exact (isLatticePoint_windowPoint (hasLevel_one b)).isLocalPoint (hasLevel_one b).projective j
  have key := IsLocalPoint.imageHom (isLocalPoint_discJetGraph (ρ := ρ) γ j) hv
  rw [relationImage_ker_fromCols_one, comap_originKernel] at key
  have e : graphImage (discJetGraph ρ b γ) (originMap ρ _ b) ≫ latticeProj ρ b j =
      prod.lift (discJetGraph ρ b γ ≫ graphProj ρ b b j) (originMap ρ _ b ≫ latticeProj ρ b j) ≫
        imageHom k _ _ := by
    rw [graphImage, Category.assoc, graphAct_proj, prod.lift_map_assoc]
  rw [e]
  exact key.unique hv

end Image

section Move

variable {R S : CommAlgCat.{u} k}

/-- A graph moved by jets at both ends. -/
def moveGraph (γ : DiscJet k H R (2 * b)) (γ' : DiscJet k H R (2 * a))
    (x : (algSpec (.of k)).obj (op R) ⟶ graphAmbient ρ a b) :
    (algSpec (.of k)).obj (op R) ⟶ graphAmbient ρ a b :=
  graphMul (graphMul (discJetGraph ρ b γ) x) (discJetGraph ρ a γ'⁻¹)

variable (γ δ : DiscJet k H R (2 * b)) (γ' δ' : DiscJet k H R (2 * a))
  (x : (algSpec (.of k)).obj (op R) ⟶ graphAmbient ρ a b)

theorem moveGraph_one : moveGraph 1 1 x = x := by
  rw [moveGraph, one_graphMul, inv_one, graphMul_one]

theorem moveGraph_mul : moveGraph (γ * δ) (γ' * δ') x = moveGraph γ γ' (moveGraph δ δ' x) := by
  rw [moveGraph, mul_inv_rev, discJetGraph_mul, discJetGraph_mul]
  simp only [moveGraph, graphMul_assoc]

theorem map_moveGraph (f : R ⟶ S) : (algSpec (.of k)).map f.op ≫ moveGraph γ γ' x =
    moveGraph (DiscJet.map f.hom γ) (DiscJet.map f.hom γ') ((algSpec (.of k)).map f.op ≫ x) := by
  rw [moveGraph, comp_graphMul, comp_graphMul, map_discJetGraph, map_discJetGraph, map_inv]
  rfl

/-- Composites of moved graphs. -/
theorem graphMul_moveGraph (ε : DiscJet k H R (2 * c))
    (y : (algSpec (.of k)).obj (op R) ⟶ graphAmbient ρ b c) :
    graphMul (moveGraph ε γ y) (moveGraph γ γ' x) = moveGraph ε γ' (graphMul y x) := by
  have h : graphMul (discJetGraph ρ b γ⁻¹) (graphMul (discJetGraph ρ b γ) x) = x := by
    rw [← graphMul_assoc, ← discJetGraph_mul, inv_mul_cancel, one_graphMul]
  rw [moveGraph, moveGraph, moveGraph, graphMul_assoc, graphMul_assoc,
    ← graphMul_assoc _ _ (discJetGraph ρ a γ'⁻¹), h]
  simp only [graphMul_assoc]

/-- The lattice of a moved graph. -/
theorem moveGraph_graphLattice : moveGraph γ γ' x ≫ graphLattice ρ a b =
    (ρ.discJetPoints b).act R γ (x ≫ graphLattice ρ a b) := by
  rw [comp_graphLattice, comp_graphLattice, moveGraph, graphImage_graphMul,
    graphImage_discJetGraph_originMap, graphImage_graphMul, graphImage_discJetGraph]
  rfl

/-- **A change of the coordinate with arcs on both sides of a loop moves its graph.** -/
theorem moveGraph_graphPointOver {N : ℕ} {g : LoopGroup k H R} (c : DiscChange R S)
    (u v : ArcGroup k H S) (hg : HasLevel ρ N g) (hab : a + N ≤ b) :
    moveGraph (c.jet (2 * b) u) (c.jet (2 * a) v)
        ((algSpec (.of k)).map c.base.op ≫ graphPointOver hg hab) =
      graphPointOver (hg.mul_loops_mul c u v⁻¹) hab := by
  refine graphAmbient_hom_ext_of_isLocalPoint (fun j => ?_) (isLocalPoint_graphPointOver _ hab)
  let _ : Algebra R S := c.base.hom.toRingHom.toAlgebra
  have h := isLocalPoint_map (f := c.base) rfl (isLocalPoint_graphPointOver hg hab j)
  rw [extendSubmodule_graphKernel (hg.1 j) (hg.2 j) (matrix_mul_inv ρ g j) (matrix_inv_mul ρ g j)
    hab] at h
  have key := isLocalPoint_graphMul (isLocalPoint_graphMul
    (isLocalPoint_discJetGraph (ρ := ρ) (c.jet (2 * b) u) j) (x := _)
    (y := (algSpec (.of k)).map c.base.op ≫ graphPointOver hg hab) h)
    (isLocalPoint_discJetGraph (ρ := ρ) (c.jet (2 * a) v)⁻¹ j)
  refine (congrArg (IsLocalPoint · _) (Submodule.ext fun w => ?_)).mpr key
  have e (P : Fin (ρ.size j) → (R : Type u)⸨X⸩) : discMap ρ c u j (ρ.matrix g j *ᵥ P) =
      ρ.matrix (ArcGroup.toLoopGroup k H S u * c.loops H g * ArcGroup.toLoopGroup k H S v⁻¹) j *ᵥ
        discMap ρ c v j P := by
    refine (discMap_loops ρ c u j g P).trans ?_
    rw [discMap, Matrix.mulVec_mulVec, ← matrix_mul, map_inv, inv_mul_cancel_right]
  rw [mem_graphKernel_iff_of_semilinear (isFiltered_discMap ρ c u j) (isFiltered_discMap ρ c v j)
    (hg.1 j) ((hg.mul_loops_mul c u v⁻¹).1 j) e hab (isUnit_det_bandMatrix_discMap ρ c v j _ _)]
  have hv := ρ.discJetMatrix_mul_inv a j (c.jet (2 * a) v)
  have hw := mem_relationComp_ker_right (N := relationComp (LinearMap.ker (Matrix.fromCols 1
    (ρ.discJetMatrix b j (c.jet (2 * b) u))).mulVecLin) (LinearMap.ker
      ((graphRows a b (ρ.matrix g j)).map (algebraMap R S)).mulVecLin)) hv
    (α := w ∘ Sum.inl) (β := w ∘ Sum.inr)
  rw [Sum.elim_comp_inl_inr, mem_relationComp_ker_left] at hw
  rw [hw, ← discMatrix_eq_discJetMatrix, ← discMatrix_eq_discJetMatrix]
  rfl

end Move

end SatakeTheory.OneLabel

end
