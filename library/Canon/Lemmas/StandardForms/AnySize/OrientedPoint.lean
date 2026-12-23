import Canon.CobordismLurie.AnyUniverse
import Canon.CobordismProgram.CalabiYau
import Canon.Lemmas.Bordism.Higher.ConstFunctor
import Canon.Lemmas.Bordism.Higher.FramedPoint
import Canon.Lemmas.CobordismProgram.CalabiYau.DiscModel

/-!
# The frame of an oriented point

The point with the orientation of an orthonormal frame is the unit square whose structure carries
the coordinate directions to the frame, so different frames give different points.  The boundary
circle of a disc is cut into two half circles at a pair of points of opposite orientations.

## Main definitions

* `StandardForms.AnySize.oppositeFrame e`: the frame of a plane with the second vector reversed.
* `StandardForms.AnySize.identityLow E`: the identity of the lifted 0- and 1-manifolds.

## Main results

* `StandardForms.AnySize.evalObj_lift_ofNatTrans`: the values of strict theories.
* `StandardForms.AnySize.exists_mem_orientedPoint`: the vector over the middle of the square.
* `StandardForms.AnySize.orientedPoint_injective`: the frame is determined by the point.
* `StandardForms.AnySize.exists_mem_cutMiddle`: the two points in the middle of a cut circle.
-/

universe w

open CategoryTheory Simplicial Opposite HigherCat HigherBord Bundle CobordismProgram
open CobordismLurie (liftGamma)
open HigherCat.NUpleSimplicialSpace (truncation)

noncomputable section

namespace StandardForms.AnySize

/-- The frame `e` of a plane with its second vector reversed. -/
def oppositeFrame {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (e : OrthonormalBasis (Fin 2) ℝ V) : OrthonormalBasis (Fin 2) ℝ V :=
  e.map ((ℝ ∙ e 1)ᗮ).reflection

/-- The vectors of the opposite frame. -/
theorem oppositeFrame_apply {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (e : OrthonormalBasis (Fin 2) ℝ V) (i : Fin 2) : oppositeFrame e i = ![e 0, -e 1] i := by
  rw [oppositeFrame, OrthonormalBasis.map_apply]
  fin_cases i
  · exact Submodule.reflection_mem_subspace_eq_self
      (Submodule.mem_orthogonal_singleton_iff_inner_right.2 (e.orthonormal.2 Fin.zero_ne_one.symm))
  · exact Submodule.reflection_orthogonalComplement_singleton_eq_neg _

variable {X : Type} [TopologicalSpace X] {E : X → Type} [∀ x, NormedAddCommGroup (E x)]
  [∀ x, InnerProductSpace ℝ (E x)] [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin 2)) E)]
  [FiberBundle (EuclideanSpace ℝ (Fin 2)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin 2)) E]

variable (E) in
/-- The theory on the lifted 0- and 1-manifolds that takes each of them to itself. -/
def identityLow : liftGamma.{w} (oneDimensional E) ⟶ liftGamma.{w} (ncPart E) ⋙ truncation 1 1 :=
  𝟙 (liftGamma.{w} (oneDimensional E))

/-- A strict theory on the lifted 0- and 1-manifolds has at a lifted 0-manifold its value there. -/
theorem evalObj_lift_ofNatTrans {C : SegalGamma ⥤ NUpleSimplicialSpace.{w} (1 + 1)}
    (G : liftGamma.{w} (oneDimensional E) ⟶ C ⋙ truncation 1 1)
    (q : NUpleSimplicialSpace.Obj ((oneDimensional E).obj (1 : ℕ))) :
    (symmMonoidalFun.evalObj (A := liftGamma.{w} (oneDimensional E)) (C ⋙ truncation 1 1)
        (ULift.up q)).app (op ⦋0⦌) (symmMonoidalFun.ofNatTrans G) =
      ((G.app (1 : ℕ)).app (op (zeroIndex 1))).app (op ⦋0⦌) (ULift.up q) :=
  (congrArg (fun t => (ConcreteCategory.hom (t.app (op ⦋0⦌))) (symmMonoidalFun.ofNatTrans G))
    (symmMonoidalFun.evalObj_eq _ _)).trans (symmMonoidalFun.evalAt_ofNatTrans G _ _)

/-- The structure of the point with the orientation of the frame `b` carries each coordinate
direction to the vector of `b` with the same index. -/
theorem exists_mem_orientedPoint (x : X) (b : OrthonormalBasis (Fin 2) ℝ (E x)) (i : Fin 2) :
    ∃ z ∈ (oneDimensional.point E x b).1.1.2 (0 : Fin 1), z.1.2.2 = Pi.single i 1 ∧
      z.2 = TotalSpace.mk' (EuclideanSpace ℝ (Fin 2)) x (b i) := by
  have hb : ((fun _ => 1 / 2 : Fin 2 → ℝ), ExtSimplex.vertex (0 : Fin 1)) ∈
      boxFamily fun _ : Fin 2 => IntSimplex.unitFamily 0 0 := fun _ => by
    show (0 : ℝ) < 1 / 2 ∧ (1 / 2 : ℝ) < 1
    norm_num
  refine ⟨(((0, fun _ => 1 / 2, ExtSimplex.vertex (0 : Fin 1)), (0, Pi.single i 1)),
    TotalSpace.mk' (EuclideanSpace ℝ (Fin 2)) x (b i)),
    ⟨(PBordStrGamma.mem_point_graph x b _).2 ⟨rfl, hb, rfl, ?_⟩,
      Fin.forall_fin_two.2 ⟨hb 0, hb 1⟩⟩, rfl, rfl⟩
  fin_cases i <;> simp

/-- A structure vector of the point over a coordinate direction is the vector of the frame. -/
theorem eq_of_mem_orientedPoint {x : X} {b : OrthonormalBasis (Fin 2) ℝ (E x)} {i : Fin 2} {v : E x}
    {z : GraphInf (EuclideanSpace ℝ (Fin 2)) E (1 + 1) 0}
    (hz : z ∈ (oneDimensional.point E x b).1.1.2 (0 : Fin 1)) (hi : z.1.2.2 = Pi.single i 1)
    (hv : z.2 = TotalSpace.mk' (EuclideanSpace ℝ (Fin 2)) x v) : v = b i := by
  obtain ⟨-, -, -, h⟩ := (PBordStrGamma.mem_point_graph x b z).1 hz.1
  have h₂ := (TotalSpace.mk.injEq _ _ _ _ ▸ hv.symm.trans h :
    x = x ∧ HEq v (∑ j, z.1.2.2 j • b j))
  rw [eq_of_heq h₂.2, hi]
  fin_cases i <;> simp

/-- Different frames give different points. -/
theorem orientedPoint_injective (x : X) : Function.Injective (oneDimensional.point E x) := by
  intro b b' h
  refine DFunLike.ext _ _ fun i => ?_
  obtain ⟨z, hz, hi, hv⟩ := exists_mem_orientedPoint x b i
  exact eq_of_mem_orientedPoint (h ▸ hz) hi hv

/-- The middle of the cut circle has two points with opposite orientations, those of `e` and of `e`
with the second vector reversed, up to a positive scaling of the coordinate directions. -/
theorem exists_mem_cutMiddle (p : X) (e : OrthonormalBasis (Fin 2) ℝ (E p)) :
    ∃ y : Bool → ℕ → ℝ, y true ≠ y false ∧ ∀ (σ : Bool) (i : Fin 2), ∃ r : ℝ, 0 < r ∧
      ∃ z ∈ (((((oneDimensional E).obj (1 : ℕ)).map
          (Quiver.Hom.op (fun _ => SimplexCategory.const ⦋0⦌ ⦋2⦌ 1 :
            zeroIndex 1 ⟶ fun _ => ⦋2⦌))).app _ (modelCut p e)).1.1.2 (0 : Fin 1)),
        z.1.1.1 = y σ ∧ z.1.2.2 = Pi.single i 1 ∧ z.2 =
          TotalSpace.mk' (EuclideanSpace ℝ (Fin 2)) p (r • (if σ then e else oppositeFrame e) i) := by
  let w : Bool → Fin 2 → ℝ := fun σ => ![0, if σ then -(3 / 2) else 3 / 2]
  let a : Bool → Fin 2 → Fin 2 → ℝ := fun σ i =>
    ![![1, 0], ![0, if σ then 1 / 3 else -(1 / 3)]] i
  refine ⟨fun σ => extendZero 2 (w σ), fun h => ?_, fun σ i => ⟨![1, 1 / 3] i,
    by fin_cases i <;> simp, (((extendZero 2 (w σ), tiltTimes (w σ), ExtSimplex.vertex 0),
      (extendZero 2 (a σ i), fderiv ℝ tiltTimes (w σ) (a σ i))),
      TotalSpace.mk' (EuclideanSpace ℝ (Fin 2)) p (a σ i 0 • e 0 + a σ i 1 • e 1)),
    ⟨(StrSimplex.mem_graphInf_graphSurface isCutGraph_cut p e _).2
      ⟨w σ, a σ i, ExtSimplex.vertex 0, ?_, rfl⟩, ?_⟩, rfl, ?_, ?_⟩⟩
  · have := congrFun (show extendZero 2 (w true) = extendZero 2 (w false) from h) 1
    rw [extendZero_two, extendZero_two] at this
    simp [w, coordPair] at this
    norm_num at this
  · refine Fin.forall_fin_two.2 ⟨?_, ?_⟩
    · show (-4 : ℝ) < w σ 0 ∧ w σ 0 < 4
      simp [w]
    · show -4 < -(w σ 0 ^ 2 + w σ 1 ^ 2) ∧ -(w σ 0 ^ 2 + w σ 1 ^ 2) < -2
      cases σ <;> simp [w] <;> norm_num
  · refine Fin.forall_fin_two.2 ⟨?_, ?_⟩
    · show (-1 : ℝ) < w σ 0 ∧ w σ 0 < 1
      simp [w]
    · show -4 < -(w σ 0 ^ 2 + w σ 1 ^ 2) ∧ -(w σ 0 ^ 2 + w σ 1 ^ 2) < -2
      cases σ <;> simp [w] <;> norm_num
  · show fderiv ℝ tiltTimes (w σ) (a σ i) = _
    rw [fderiv_tiltTimes]
    funext j
    cases σ <;> fin_cases i <;> fin_cases j <;> simp [w, a] <;> norm_num
  · refine congrArg (TotalSpace.mk' (EuclideanSpace ℝ (Fin 2)) p) ?_
    cases σ <;> fin_cases i <;> simp [a, oppositeFrame_apply]

end StandardForms.AnySize
