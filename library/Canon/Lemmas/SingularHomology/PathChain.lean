import Mathlib.AlgebraicTopology.SingularHomology.Basic
import Mathlib.AlgebraicTopology.SimplicialSet.TopAdj
import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Category.ModuleCat.Colimits
import Mathlib.GroupTheory.Abelianization.Defs
import Mathlib.RingTheory.TensorProduct.Basic

section

/-!
# Paths as singular one-chains

A path `γ` in a topological space `X` is a singular `1`-simplex of `X`, once the standard
`1`-simplex is identified with the unit interval.  This file records how the resulting
`1`-chains behave modulo boundaries, for Mathlib's singular chain complex with coefficients in
an object `R` of a preadditive category `C`:

* the concatenation of two paths is the sum of the two chains (`pathClass_trans`);
* a constant path is a boundary (`pathClass_refl`);
* paths that are homotopic relative to their end points give the same class
  (`pathClass_eq_of_homotopic`);
* the reversed path gives the opposite class (`pathClass_symm`).

Here the class of a path is a morphism from `R` to the quotient of the `1`-chains by the
boundaries (`HomologicalComplex.opcycles`).  These are the computations behind the Hurewicz
homomorphism in degree one.
-/

universe w v u

open CategoryTheory Limits Simplicial

namespace Hurewicz

variable {X : Type w} [TopologicalSpace X]

/-- The singular `n`-simplex of `X` given by a continuous map from the standard simplex. -/
noncomputable def mapSimplex (n : ℕ) (f : C(stdSimplex ℝ (Fin (n + 1)), X)) :
    (TopCat.toSSet.obj (TopCat.of X)) _⦋n⦌ :=
  ((TopCat.of X).toSSetObjEquiv _).symm f

/-- The `i`-th face of the singular simplex of a map `f` is the singular simplex of `f`
composed with the `i`-th face inclusion of the standard simplex. -/
lemma δ_mapSimplex (n : ℕ) (f : C(stdSimplex ℝ (Fin (n + 2)), X)) (i : Fin (n + 2)) :
    (TopCat.toSSet.obj (TopCat.of X)).δ i (mapSimplex (n + 1) f) =
      mapSimplex n (f.comp ⟨stdSimplex.map i.succAbove, stdSimplex.continuous_map _⟩) :=
  rfl

/-- The singular `1`-simplex of a path: the path precomposed with the homeomorphism from the
standard `1`-simplex to the unit interval that sends the vertex `0` to `0` and the vertex `1`
to `1`. -/
noncomputable def pathSimplex {a b : X} (γ : Path a b) :
    (TopCat.toSSet.obj (TopCat.of X)) _⦋1⦌ :=
  mapSimplex 1 (γ.toContinuousMap.comp
    ⟨stdSimplexHomeomorphUnitInterval, stdSimplexHomeomorphUnitInterval.continuous⟩)

/-- The singular `1`-simplex of a path `γ` is the map `z ↦ γ.extend (z 1)`. -/
lemma pathSimplex_eq {a b : X} (γ : Path a b) :
    pathSimplex γ = mapSimplex 1 ⟨fun z => γ.extend (z 1),
      γ.continuous_extend.comp ((continuous_apply 1).comp continuous_subtype_val)⟩ := by
  unfold pathSimplex
  congr 1
  ext z
  simp only [ContinuousMap.comp_apply, ContinuousMap.coe_mk, Path.coe_toContinuousMap]
  rw [Path.extend_apply γ ⟨stdSimplex.zero_le z 1, stdSimplex.le_one z 1⟩]
  rfl

/-- Coordinates of a point of the standard simplex pushed forward along a map of vertices. -/
lemma stdSimplex_map_apply {n m : ℕ} (f : Fin n → Fin m) (z : stdSimplex ℝ (Fin n))
    (j : Fin m) :
    (stdSimplex.map (S := ℝ) f z) j = ∑ x ∈ Finset.univ.filter (fun x => f x = j), z x := by
  simp [FunOnFinite.linearMap_apply_apply]

/-- The face of the standard `2`-simplex opposite to the vertex `0` is `z ↦ (0, z 0, z 1)`. -/
lemma face_zero_apply (z : stdSimplex ℝ (Fin 2)) :
    (stdSimplex.map (S := ℝ) (Fin.succAbove (0 : Fin 3)) z) 0 = 0 ∧
    (stdSimplex.map (S := ℝ) (Fin.succAbove (0 : Fin 3)) z) 1 = z 0 ∧
    (stdSimplex.map (S := ℝ) (Fin.succAbove (0 : Fin 3)) z) 2 = z 1 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [stdSimplex_map_apply, show Finset.univ.filter
      (fun x : Fin 2 => Fin.succAbove (0 : Fin 3) x = 0) = ∅ by decide]
    simp
  · rw [stdSimplex_map_apply, show Finset.univ.filter
      (fun x : Fin 2 => Fin.succAbove (0 : Fin 3) x = 1) = {0} by decide]
    simp
  · rw [stdSimplex_map_apply, show Finset.univ.filter
      (fun x : Fin 2 => Fin.succAbove (0 : Fin 3) x = 2) = {1} by decide]
    simp

/-- The face of the standard `2`-simplex opposite to the vertex `1` is `z ↦ (z 0, 0, z 1)`. -/
lemma face_one_apply (z : stdSimplex ℝ (Fin 2)) :
    (stdSimplex.map (S := ℝ) (Fin.succAbove (1 : Fin 3)) z) 0 = z 0 ∧
    (stdSimplex.map (S := ℝ) (Fin.succAbove (1 : Fin 3)) z) 1 = 0 ∧
    (stdSimplex.map (S := ℝ) (Fin.succAbove (1 : Fin 3)) z) 2 = z 1 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [stdSimplex_map_apply, show Finset.univ.filter
      (fun x : Fin 2 => Fin.succAbove (1 : Fin 3) x = 0) = {0} by decide]
    simp
  · rw [stdSimplex_map_apply, show Finset.univ.filter
      (fun x : Fin 2 => Fin.succAbove (1 : Fin 3) x = 1) = ∅ by decide]
    simp
  · rw [stdSimplex_map_apply, show Finset.univ.filter
      (fun x : Fin 2 => Fin.succAbove (1 : Fin 3) x = 2) = {1} by decide]
    simp

/-- The face of the standard `2`-simplex opposite to the vertex `2` is `z ↦ (z 0, z 1, 0)`. -/
lemma face_two_apply (z : stdSimplex ℝ (Fin 2)) :
    (stdSimplex.map (S := ℝ) (Fin.succAbove (2 : Fin 3)) z) 0 = z 0 ∧
    (stdSimplex.map (S := ℝ) (Fin.succAbove (2 : Fin 3)) z) 1 = z 1 ∧
    (stdSimplex.map (S := ℝ) (Fin.succAbove (2 : Fin 3)) z) 2 = 0 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [stdSimplex_map_apply, show Finset.univ.filter
      (fun x : Fin 2 => Fin.succAbove (2 : Fin 3) x = 0) = {0} by decide]
    simp
  · rw [stdSimplex_map_apply, show Finset.univ.filter
      (fun x : Fin 2 => Fin.succAbove (2 : Fin 3) x = 1) = {1} by decide]
    simp
  · rw [stdSimplex_map_apply, show Finset.univ.filter
      (fun x : Fin 2 => Fin.succAbove (2 : Fin 3) x = 2) = ∅ by decide]
    simp

/-- The coordinate functions of the standard simplex are continuous. -/
lemma continuous_coord {n : ℕ} (j : Fin n) :
    Continuous (fun t : stdSimplex ℝ (Fin n) => t j) :=
  (continuous_apply j).comp continuous_subtype_val

/-- The sum of the two coordinates of a point of the standard `1`-simplex is `1`. -/
lemma coord_zero_eq (z : stdSimplex ℝ (Fin 2)) : z 0 = 1 - z 1 := by
  have h := stdSimplex.add_eq_one z
  linarith

/-- The singular `2`-simplex `t ↦ (α · β)(t 2 + t 1 / 2)` whose edges are `α`, `β` and the
concatenation `α · β`. -/
noncomputable def transTriangle {a b c : X} (α : Path a b) (β : Path b c) :
    C(stdSimplex ℝ (Fin 3), X) :=
  ⟨fun t => (α.trans β).extend (t 2 + t 1 / 2),
    (α.trans β).continuous_extend.comp
      ((continuous_coord 2).add ((continuous_coord 1).div_const 2))⟩

/-- The edge of `transTriangle α β` opposite to the vertex `2` is `α`. -/
lemma δ_two_transTriangle {a b c : X} (α : Path a b) (β : Path b c) :
    (TopCat.toSSet.obj (TopCat.of X)).δ 2 (mapSimplex 2 (transTriangle α β)) =
      pathSimplex α := by
  rw [δ_mapSimplex, pathSimplex_eq]
  congr 1
  ext z
  obtain ⟨-, h1, h2⟩ := face_two_apply z
  have hz : z 1 ≤ 1 := stdSimplex.le_one z 1
  simp only [transTriangle, ContinuousMap.comp_apply, ContinuousMap.coe_mk]
  rw [h1, h2, Path.extend_trans_of_le_half _ _ (by linarith)]
  congr 1
  ring

/-- The edge of `transTriangle α β` opposite to the vertex `0` is `β`. -/
lemma δ_zero_transTriangle {a b c : X} (α : Path a b) (β : Path b c) :
    (TopCat.toSSet.obj (TopCat.of X)).δ 0 (mapSimplex 2 (transTriangle α β)) =
      pathSimplex β := by
  rw [δ_mapSimplex, pathSimplex_eq]
  congr 1
  ext z
  obtain ⟨-, h1, h2⟩ := face_zero_apply z
  have hz : 0 ≤ z 1 := stdSimplex.zero_le z 1
  have hz0 := coord_zero_eq z
  simp only [transTriangle, ContinuousMap.comp_apply, ContinuousMap.coe_mk]
  rw [h1, h2, Path.extend_trans_of_half_le _ _ (by linarith)]
  congr 1
  linarith

/-- The edge of `transTriangle α β` opposite to the vertex `1` is the concatenation of `α`
and `β`. -/
lemma δ_one_transTriangle {a b c : X} (α : Path a b) (β : Path b c) :
    (TopCat.toSSet.obj (TopCat.of X)).δ 1 (mapSimplex 2 (transTriangle α β)) =
      pathSimplex (α.trans β) := by
  rw [δ_mapSimplex, pathSimplex_eq]
  congr 1
  ext z
  obtain ⟨-, h1, h2⟩ := face_one_apply z
  simp only [transTriangle, ContinuousMap.comp_apply, ContinuousMap.coe_mk]
  rw [h1, h2]
  congr 1
  ring

/-- The diagonal path `s ↦ F (s, s)` of a homotopy `F` between two paths from `a` to `b`. -/
noncomputable def diagPath {a b : X} {α α' : Path a b} (F : Path.Homotopy α α') : Path a b where
  toFun s := F (s, s)
  continuous_toFun := F.continuous.comp (continuous_id.prodMk continuous_id)
  source' := by simp
  target' := by simp

/-- The singular `2`-simplex `t ↦ F (t 2, t 1 + t 2)` cut out of a homotopy `F` of paths: the
half of the square above the diagonal. -/
noncomputable def upperTriangle {a b : X} {α α' : Path a b} (F : Path.Homotopy α α') :
    C(stdSimplex ℝ (Fin 3), X) :=
  ⟨fun t => F (Set.projIcc 0 1 zero_le_one (t 2), Set.projIcc 0 1 zero_le_one (t 1 + t 2)),
    F.continuous.comp ((continuous_projIcc.comp (continuous_coord 2)).prodMk
      (continuous_projIcc.comp ((continuous_coord 1).add (continuous_coord 2))))⟩

/-- The singular `2`-simplex `t ↦ F (t 1 + t 2, t 2)` cut out of a homotopy `F` of paths: the
half of the square below the diagonal. -/
noncomputable def lowerTriangle {a b : X} {α α' : Path a b} (F : Path.Homotopy α α') :
    C(stdSimplex ℝ (Fin 3), X) :=
  ⟨fun t => F (Set.projIcc 0 1 zero_le_one (t 1 + t 2), Set.projIcc 0 1 zero_le_one (t 2)),
    F.continuous.comp ((continuous_projIcc.comp
      ((continuous_coord 1).add (continuous_coord 2))).prodMk
      (continuous_projIcc.comp (continuous_coord 2)))⟩

/-- The projection onto the unit interval fixes the coordinate `z 1` of a point of the
standard `1`-simplex. -/
lemma projIcc_coord (z : stdSimplex ℝ (Fin 2)) :
    Set.projIcc (0 : ℝ) 1 zero_le_one (z 1) = ⟨z 1, stdSimplex.zero_le z 1, stdSimplex.le_one z 1⟩ :=
  Set.projIcc_of_mem _ ⟨stdSimplex.zero_le z 1, stdSimplex.le_one z 1⟩

/-- The edge of `upperTriangle F` opposite to the vertex `2` is the initial path. -/
lemma δ_two_upperTriangle {a b : X} {α α' : Path a b} (F : Path.Homotopy α α') :
    (TopCat.toSSet.obj (TopCat.of X)).δ 2 (mapSimplex 2 (upperTriangle F)) = pathSimplex α := by
  rw [δ_mapSimplex, pathSimplex_eq]
  congr 1
  ext z
  obtain ⟨-, h1, h2⟩ := face_two_apply z
  simp only [upperTriangle, ContinuousMap.comp_apply, ContinuousMap.coe_mk]
  rw [h1, h2, add_zero, projIcc_coord, Set.projIcc_left,
    Path.extend_apply α ⟨stdSimplex.zero_le z 1, stdSimplex.le_one z 1⟩]
  exact F.apply_zero _

/-- The edge of `upperTriangle F` opposite to the vertex `0` is constant. -/
lemma δ_zero_upperTriangle {a b : X} {α α' : Path a b} (F : Path.Homotopy α α') :
    (TopCat.toSSet.obj (TopCat.of X)).δ 0 (mapSimplex 2 (upperTriangle F)) =
      pathSimplex (Path.refl b) := by
  rw [δ_mapSimplex, pathSimplex_eq]
  congr 1
  ext z
  obtain ⟨-, h1, h2⟩ := face_zero_apply z
  have hz0 := coord_zero_eq z
  simp only [upperTriangle, ContinuousMap.comp_apply, ContinuousMap.coe_mk]
  rw [h1, h2, show z 0 + z 1 = 1 by linarith, Set.projIcc_right]
  simp

/-- The edge of `upperTriangle F` opposite to the vertex `1` is the diagonal path. -/
lemma δ_one_upperTriangle {a b : X} {α α' : Path a b} (F : Path.Homotopy α α') :
    (TopCat.toSSet.obj (TopCat.of X)).δ 1 (mapSimplex 2 (upperTriangle F)) =
      pathSimplex (diagPath F) := by
  rw [δ_mapSimplex, pathSimplex_eq]
  congr 1
  ext z
  obtain ⟨-, h1, h2⟩ := face_one_apply z
  simp only [upperTriangle, ContinuousMap.comp_apply, ContinuousMap.coe_mk]
  rw [h1, h2, zero_add, projIcc_coord,
    Path.extend_apply (diagPath F) ⟨stdSimplex.zero_le z 1, stdSimplex.le_one z 1⟩]
  rfl

/-- The edge of `lowerTriangle F` opposite to the vertex `2` is constant. -/
lemma δ_two_lowerTriangle {a b : X} {α α' : Path a b} (F : Path.Homotopy α α') :
    (TopCat.toSSet.obj (TopCat.of X)).δ 2 (mapSimplex 2 (lowerTriangle F)) =
      pathSimplex (Path.refl a) := by
  rw [δ_mapSimplex, pathSimplex_eq]
  congr 1
  ext z
  obtain ⟨-, h1, h2⟩ := face_two_apply z
  simp only [lowerTriangle, ContinuousMap.comp_apply, ContinuousMap.coe_mk]
  rw [h1, h2, add_zero, Set.projIcc_left]
  simp

/-- The edge of `lowerTriangle F` opposite to the vertex `0` is the final path. -/
lemma δ_zero_lowerTriangle {a b : X} {α α' : Path a b} (F : Path.Homotopy α α') :
    (TopCat.toSSet.obj (TopCat.of X)).δ 0 (mapSimplex 2 (lowerTriangle F)) = pathSimplex α' := by
  rw [δ_mapSimplex, pathSimplex_eq]
  congr 1
  ext z
  obtain ⟨-, h1, h2⟩ := face_zero_apply z
  have hz0 := coord_zero_eq z
  simp only [lowerTriangle, ContinuousMap.comp_apply, ContinuousMap.coe_mk]
  rw [h1, h2, show z 0 + z 1 = 1 by linarith, Set.projIcc_right, projIcc_coord,
    Path.extend_apply α' ⟨stdSimplex.zero_le z 1, stdSimplex.le_one z 1⟩]
  exact F.apply_one _

/-- The edge of `lowerTriangle F` opposite to the vertex `1` is the diagonal path. -/
lemma δ_one_lowerTriangle {a b : X} {α α' : Path a b} (F : Path.Homotopy α α') :
    (TopCat.toSSet.obj (TopCat.of X)).δ 1 (mapSimplex 2 (lowerTriangle F)) =
      pathSimplex (diagPath F) := by
  rw [δ_mapSimplex, pathSimplex_eq]
  congr 1
  ext z
  obtain ⟨-, h1, h2⟩ := face_one_apply z
  simp only [lowerTriangle, ContinuousMap.comp_apply, ContinuousMap.coe_mk]
  rw [h1, h2, zero_add, projIcc_coord,
    Path.extend_apply (diagPath F) ⟨stdSimplex.zero_le z 1, stdSimplex.le_one z 1⟩]
  rfl

/-- The point `0` of the unit interval corresponds to the vertex `0` of the standard
`1`-simplex. -/
lemma homeo_symm_zero :
    stdSimplexHomeomorphUnitInterval.symm 0 = stdSimplex.vertex (S := ℝ) (0 : Fin 2) :=
  (Homeomorph.symm_apply_eq _).2 rfl

/-- The point `1` of the unit interval corresponds to the vertex `1` of the standard
`1`-simplex. -/
lemma homeo_symm_one :
    stdSimplexHomeomorphUnitInterval.symm 1 = stdSimplex.vertex (S := ℝ) (1 : Fin 2) :=
  (Homeomorph.symm_apply_eq _).2 rfl

/-- The image of the standard `0`-simplex under the `i`-th face map of the standard
`1`-simplex is a vertex. -/
lemma face_point (i j : Fin 2) (h : Fin.succAbove i 0 = j) :
    stdSimplex.map (S := ℝ) (Fin.succAbove i) (default : stdSimplex ℝ (Fin 1)) =
      stdSimplex.vertex j := by
  rw [Subsingleton.elim (default : stdSimplex ℝ (Fin 1)) (stdSimplex.vertex 0),
    stdSimplex.map_vertex, h]

/-- The end point of the singular simplex of a path, as a singular `0`-simplex. -/
lemma δ_zero_pathSimplex {a b : X} (γ : Path a b) :
    (TopCat.toSSet.obj (TopCat.of X)).δ 0 (pathSimplex γ) =
      (TopCat.toSSetObj₀Equiv (X := TopCat.of X)).symm b := by
  apply TopCat.toSSetObj₀Equiv.injective
  rw [Equiv.apply_symm_apply]
  change γ (stdSimplexHomeomorphUnitInterval
    (stdSimplex.map (S := ℝ) (Fin.succAbove 0) (default : stdSimplex ℝ (Fin 1)))) = b
  rw [face_point 0 1 rfl]
  exact γ.target

/-- The starting point of the singular simplex of a path, as a singular `0`-simplex. -/
lemma δ_one_pathSimplex {a b : X} (γ : Path a b) :
    (TopCat.toSSet.obj (TopCat.of X)).δ 1 (pathSimplex γ) =
      (TopCat.toSSetObj₀Equiv (X := TopCat.of X)).symm a := by
  apply TopCat.toSSetObj₀Equiv.injective
  rw [Equiv.apply_symm_apply]
  change γ (stdSimplexHomeomorphUnitInterval
    (stdSimplex.map (S := ℝ) (Fin.succAbove 1) (default : stdSimplex ℝ (Fin 1)))) = a
  rw [face_point 1 0 rfl]
  exact γ.source

/-- The path traced by a singular `1`-simplex, from its vertex `0` to its vertex `1`. -/
noncomputable def simplexPath (σ : (TopCat.toSSet.obj (TopCat.of X)) _⦋1⦌) :
    Path (X := X) (TopCat.toSSetObj₀Equiv ((TopCat.toSSet.obj (TopCat.of X)).δ 1 σ))
      (TopCat.toSSetObj₀Equiv ((TopCat.toSSet.obj (TopCat.of X)).δ 0 σ)) where
  toFun s := (TopCat.of X).toSSetObjEquiv _ σ (stdSimplexHomeomorphUnitInterval.symm s)
  continuous_toFun := (ContinuousMap.continuous _).comp
    stdSimplexHomeomorphUnitInterval.symm.continuous
  source' := by
    rw [homeo_symm_zero, ← face_point 1 0 rfl]
    rfl
  target' := by
    rw [homeo_symm_one, ← face_point 0 1 rfl]
    rfl

/-- A singular `1`-simplex is the singular simplex of the path that it traces. -/
lemma pathSimplex_simplexPath (σ : (TopCat.toSSet.obj (TopCat.of X)) _⦋1⦌) :
    pathSimplex (simplexPath σ) = σ := by
  unfold pathSimplex mapSimplex
  rw [Equiv.symm_apply_eq]
  ext z
  simp [simplexPath]

/-- The path traced by the singular simplex of a path is that path. -/
lemma simplexPath_pathSimplex_apply {a b : X} (γ : Path a b) (t : unitInterval) :
    simplexPath (pathSimplex γ) t = γ t := by
  simp only [simplexPath, pathSimplex, mapSimplex, Equiv.apply_symm_apply,
    ContinuousMap.comp_apply, ContinuousMap.coe_mk, Homeomorph.apply_symm_apply]
  rfl

/-- The edge of the standard `2`-simplex opposite to the vertex `i`, as a path from the
vertex `j` to the vertex `k`. -/
noncomputable def edgePath (i j k : Fin 3) (hj : Fin.succAbove i 0 = j)
    (hk : Fin.succAbove i 1 = k) :
    Path (stdSimplex.vertex (S := ℝ) j) (stdSimplex.vertex k) where
  toFun t := stdSimplex.map (Fin.succAbove i) (stdSimplexHomeomorphUnitInterval.symm t)
  continuous_toFun := (stdSimplex.continuous_map _).comp
    stdSimplexHomeomorphUnitInterval.symm.continuous
  source' := by rw [homeo_symm_zero, stdSimplex.map_vertex, hj]
  target' := by rw [homeo_symm_one, stdSimplex.map_vertex, hk]

/-- In the standard `2`-simplex, going along the edge from the vertex `0` to the vertex `1`
and then along the edge from `1` to `2` is homotopic to going along the edge from `0` to `2`:
the simplex is convex, hence simply connected. -/
lemma edgePath_homotopic :
    ((edgePath 2 0 1 rfl rfl).trans (edgePath 0 1 2 rfl rfl)).Homotopic
      (edgePath 1 0 2 rfl rfl) := by
  have : ContractibleSpace (stdSimplex ℝ (Fin 3)) :=
    (convex_stdSimplex ℝ (Fin 3)).contractibleSpace ⟨_, single_mem_stdSimplex ℝ 0⟩
  exact SimplyConnectedSpace.paths_homotopic _ _

section Chains

variable {C : Type u} [Category.{v} C] [HasCoproducts.{w} C] [Preadditive C]
  [CategoryWithHomology C] (R : C)

/-- The class of a singular `1`-simplex modulo boundaries, as a morphism from the coefficient
object to the quotient of the singular `1`-chains of `X` by the boundaries. -/
noncomputable def simplexClass (σ : (TopCat.toSSet.obj (TopCat.of X)) _⦋1⦌) :
    R ⟶ ((TopCat.toSSet.obj (TopCat.of X)).chainComplex R).opcycles 1 :=
  (TopCat.toSSet.obj (TopCat.of X)).ιChainComplex σ ≫
    ((TopCat.toSSet.obj (TopCat.of X)).chainComplex R).pOpcycles 1

/-- The class of a path modulo boundaries: the class of its singular `1`-simplex. -/
noncomputable def pathClass {a b : X} (γ : Path a b) :
    R ⟶ ((TopCat.toSSet.obj (TopCat.of X)).chainComplex R).opcycles 1 :=
  simplexClass R (pathSimplex γ)

omit [CategoryWithHomology C] in
/-- The boundary of a singular `2`-simplex is the alternating sum of its three edges. -/
lemma ι_d_two (τ : (TopCat.toSSet.obj (TopCat.of X)) _⦋2⦌) :
    (TopCat.toSSet.obj (TopCat.of X)).ιChainComplex τ ≫
        ((TopCat.toSSet.obj (TopCat.of X)).chainComplex R).d 2 1 =
      (TopCat.toSSet.obj (TopCat.of X)).ιChainComplex
          ((TopCat.toSSet.obj (TopCat.of X)).δ 0 τ) -
        (TopCat.toSSet.obj (TopCat.of X)).ιChainComplex
          ((TopCat.toSSet.obj (TopCat.of X)).δ 1 τ) +
        (TopCat.toSSet.obj (TopCat.of X)).ιChainComplex
          ((TopCat.toSSet.obj (TopCat.of X)).δ 2 τ) := by
  have h := (TopCat.toSSet.obj (TopCat.of X)).ιChainComplex_d R (n := 1) τ
  rw [Fin.sum_univ_three] at h
  have h2 : ((-1 : ℤ) ^ ((0 : Fin 3) : ℕ)) = 1 := by norm_num
  have h3 : ((-1 : ℤ) ^ ((1 : Fin 3) : ℕ)) = -1 := by norm_num
  have h4 : ((-1 : ℤ) ^ ((2 : Fin 3) : ℕ)) = 1 := by norm_num
  rw [h2, h3, h4] at h
  simp only [one_smul, neg_smul] at h
  rw [sub_eq_add_neg]
  exact h

omit [CategoryWithHomology C] in
/-- The boundary of a singular `1`-simplex is its end vertex minus its starting vertex. -/
lemma ι_d_one (σ : (TopCat.toSSet.obj (TopCat.of X)) _⦋1⦌) :
    (TopCat.toSSet.obj (TopCat.of X)).ιChainComplex σ ≫
        ((TopCat.toSSet.obj (TopCat.of X)).chainComplex R).d 1 0 =
      (TopCat.toSSet.obj (TopCat.of X)).ιChainComplex
          ((TopCat.toSSet.obj (TopCat.of X)).δ 0 σ) -
        (TopCat.toSSet.obj (TopCat.of X)).ιChainComplex
          ((TopCat.toSSet.obj (TopCat.of X)).δ 1 σ) := by
  have h := (TopCat.toSSet.obj (TopCat.of X)).ιChainComplex_d R (n := 0) σ
  rw [Fin.sum_univ_two] at h
  have h2 : ((-1 : ℤ) ^ ((0 : Fin 2) : ℕ)) = 1 := by norm_num
  have h3 : ((-1 : ℤ) ^ ((1 : Fin 2) : ℕ)) = -1 := by norm_num
  rw [h2, h3] at h
  simp only [one_smul, neg_smul] at h
  rw [sub_eq_add_neg]
  exact h

/-- The three edges of a singular `2`-simplex satisfy, modulo boundaries, the relation
`[δ₁ τ] = [δ₂ τ] + [δ₀ τ]`. -/
lemma simplexClass_triangle (τ : (TopCat.toSSet.obj (TopCat.of X)) _⦋2⦌) :
    simplexClass R ((TopCat.toSSet.obj (TopCat.of X)).δ 1 τ) =
      simplexClass R ((TopCat.toSSet.obj (TopCat.of X)).δ 2 τ) +
        simplexClass R ((TopCat.toSSet.obj (TopCat.of X)).δ 0 τ) := by
  have h' := congrArg
    (fun f => f ≫ ((TopCat.toSSet.obj (TopCat.of X)).chainComplex R).pOpcycles 1) (ι_d_two R τ)
  simp only [Category.assoc, HomologicalComplex.d_pOpcycles, comp_zero,
    Preadditive.add_comp, Preadditive.sub_comp] at h'
  simp only [simplexClass]
  calc _ = (TopCat.toSSet.obj (TopCat.of X)).ιChainComplex
            ((TopCat.toSSet.obj (TopCat.of X)).δ 1 τ) ≫
          ((TopCat.toSSet.obj (TopCat.of X)).chainComplex R).pOpcycles 1 + 0 := by rw [add_zero]
    _ = _ := by rw [h']; abel

/-- The boundary of the class of a singular `1`-simplex is its end vertex minus its starting
vertex. -/
lemma simplexClass_fromOpcycles (σ : (TopCat.toSSet.obj (TopCat.of X)) _⦋1⦌) :
    simplexClass R σ ≫ ((TopCat.toSSet.obj (TopCat.of X)).chainComplex R).fromOpcycles 1 0 =
      (TopCat.toSSet.obj (TopCat.of X)).ιChainComplex
          ((TopCat.toSSet.obj (TopCat.of X)).δ 0 σ) -
        (TopCat.toSSet.obj (TopCat.of X)).ιChainComplex
          ((TopCat.toSSet.obj (TopCat.of X)).δ 1 σ) := by
  simp only [simplexClass, Category.assoc, HomologicalComplex.p_fromOpcycles]
  exact ι_d_one R σ

/-- The class of a loop is a cycle: its boundary vanishes. -/
lemma pathClass_fromOpcycles_of_loop {x : X} (γ : Path x x) :
    pathClass R γ ≫ ((TopCat.toSSet.obj (TopCat.of X)).chainComplex R).fromOpcycles 1 0 = 0 := by
  unfold pathClass
  rw [simplexClass_fromOpcycles, δ_zero_pathSimplex, δ_one_pathSimplex, sub_self]

/-- The class of the path traced by a singular `1`-simplex is the class of the simplex. -/
lemma pathClass_simplexPath (σ : (TopCat.toSSet.obj (TopCat.of X)) _⦋1⦌) :
    pathClass R (simplexPath σ) = simplexClass R σ := by
  unfold pathClass
  rw [pathSimplex_simplexPath]

/-- Modulo boundaries, the class of a concatenation of paths is the sum of the classes. -/
lemma pathClass_trans {a b c : X} (α : Path a b) (β : Path b c) :
    pathClass R (α.trans β) = pathClass R α + pathClass R β := by
  have h := simplexClass_triangle R (mapSimplex 2 (transTriangle α β))
  rwa [δ_one_transTriangle, δ_two_transTriangle, δ_zero_transTriangle] at h

/-- A constant path is a boundary. -/
lemma pathClass_refl (a : X) : pathClass R (Path.refl a) = 0 := by
  have h := pathClass_trans R (Path.refl a) (Path.refl a)
  rw [Path.refl_trans_refl] at h
  exact left_eq_add.mp h

/-- Modulo boundaries, the class of a path only depends on its homotopy class relative to
the end points. -/
lemma pathClass_eq_of_homotopy {a b : X} {α α' : Path a b} (F : Path.Homotopy α α') :
    pathClass R α = pathClass R α' := by
  have h1 := simplexClass_triangle R (mapSimplex 2 (upperTriangle F))
  rw [δ_one_upperTriangle, δ_two_upperTriangle, δ_zero_upperTriangle] at h1
  have h2 := simplexClass_triangle R (mapSimplex 2 (lowerTriangle F))
  rw [δ_one_lowerTriangle, δ_two_lowerTriangle, δ_zero_lowerTriangle] at h2
  have h1' : pathClass R (diagPath F) = pathClass R α + pathClass R (Path.refl b) := h1
  have h2' : pathClass R (diagPath F) = pathClass R (Path.refl a) + pathClass R α' := h2
  rw [pathClass_refl, add_zero] at h1'
  rw [pathClass_refl, zero_add] at h2'
  rw [← h1', h2']

/-- Modulo boundaries, homotopic paths have the same class. -/
lemma pathClass_eq_of_homotopic {a b : X} {α α' : Path a b} (h : α.Homotopic α') :
    pathClass R α = pathClass R α' :=
  h.elim (pathClass_eq_of_homotopy R)

/-- Modulo boundaries, the class of the reversed path is the opposite of the class. -/
lemma pathClass_symm {a b : X} (α : Path a b) : pathClass R α.symm = -pathClass R α := by
  have h := pathClass_eq_of_homotopy R (Path.Homotopy.reflTransSymm α)
  rw [pathClass_refl, pathClass_trans] at h
  exact (neg_eq_of_add_eq_zero_right h.symm).symm

/-- The class of a path does not depend on how its end points are named. -/
lemma pathClass_cast {a b a' b' : X} (α : Path a b) (ha : a' = a) (hb : b' = b) :
    pathClass R (α.cast ha hb) = pathClass R α := by
  subst ha hb
  rfl

/-- The homomorphism from the fundamental group to the (multiplicatively written) group of
morphisms from the coefficient object to the `1`-chains modulo boundaries, sending the class of
a loop to the class of its singular `1`-simplex. -/
noncomputable def loopClassHom (x : X) :
    FundamentalGroup X x →* Multiplicative
      (R ⟶ ((TopCat.toSSet.obj (TopCat.of X)).chainComplex R).opcycles 1) where
  toFun p := Multiplicative.ofAdd
    (Quotient.lift (s := Path.Homotopic.setoid x x) (fun γ : Path x x => pathClass R γ)
      (fun _ _ h => pathClass_eq_of_homotopic R h) p)
  map_one' := by
    change Multiplicative.ofAdd (pathClass R (Path.refl x)) = 1
    rw [pathClass_refl]
    rfl
  map_mul' p q := by
    induction p using Path.Homotopic.Quotient.ind with | mk p =>
    induction q using Path.Homotopic.Quotient.ind with | mk q =>
    change Multiplicative.ofAdd (pathClass R (q.trans p)) =
      Multiplicative.ofAdd (pathClass R p) * Multiplicative.ofAdd (pathClass R q)
    rw [pathClass_trans, ← ofAdd_add, add_comm]

/-- The value of `loopClassHom` on the class of a loop is the class of the loop modulo
boundaries. -/
lemma loopClassHom_mk {x : X} (γ : Path x x) :
    loopClassHom R x (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ)) =
      Multiplicative.ofAdd (pathClass R γ) :=
  rfl

end Chains

end Hurewicz


end

section

/-!
# The Hurewicz theorem in degree one

Let `X` be a topological space with a base point `x`, let `R` be a commutative ring and let
`H₁(X; R)` be the first singular homology of `X` with coefficients in `R`.  The class in
`H₁(X; R)` of a loop based at `x` only depends on its class in the fundamental group, and this
defines an `R`-linear map

`R ⊗ π₁(X, x)ᵃᵇ ⟶ H₁(X; R)`        (`Hurewicz.toHomology`)

which is an isomorphism when `X` is path-connected (`Hurewicz.hurewiczIso`).  For `R = ℤ` this
is the classical Hurewicz isomorphism `π₁(X, x)ᵃᵇ ≅ H₁(X; ℤ)`.

Singular homology is Mathlib's: `H₁(X; R)` is the homology in degree `1` of the singular chain
complex of `X` in the category of `R`-modules with coefficients in an `R`-module `A₀` that is
free of rank one (given with a linear equivalence `φ : A₀ ≃ₗ[R] R`), for instance `R` itself
or `ULift R`.  That is, `(chains X A₀).homology 1` is by definition
`((AlgebraicTopology.singularHomologyFunctor (ModuleCat R) 1).obj A₀).obj (TopCat.of X)`.

The proof is the classical one.  The inverse sends a singular `1`-simplex `σ` to the class of
the loop that runs from `x` to the starting point of `σ` along a chosen path, then along `σ`,
and back to `x` along a chosen path.
-/

universe v u

open CategoryTheory Limits Simplicial TensorProduct

namespace Hurewicz

variable {R : Type v} [CommRing R] {X : Type u} [TopologicalSpace X]

variable (X) in
/-- The singular chain complex of `X` with coefficients in the `R`-module `A₀`. -/
noncomputable abbrev chains (A₀ : ModuleCat.{max u v} R) :
    ChainComplex (ModuleCat.{max u v} R) ℕ :=
  (TopCat.toSSet.obj (TopCat.of X)).chainComplex A₀

section Generator

variable {A₀ : ModuleCat.{max u v} R} (φ : A₀ ≃ₗ[R] R)

/-- The morphism from the coefficient module `A₀`, free of rank one with generator
`φ.symm 1`, that sends the generator to `m`. -/
noncomputable def gen {M : ModuleCat.{max u v} R} (m : M) : A₀ ⟶ M :=
  ModuleCat.ofHom ((LinearMap.toSpanSingleton R M m).comp φ.toLinearMap)

/-- The morphism `gen φ m` sends the generator to `m`. -/
lemma gen_apply {M : ModuleCat.{max u v} R} (m : M) : (gen φ m).hom (φ.symm 1) = m := by
  simp [gen]

/-- A morphism from the coefficient module is determined by the image of the generator. -/
lemma gen_ext {M : ModuleCat.{max u v} R} {f g : A₀ ⟶ M}
    (h : f.hom (φ.symm 1) = g.hom (φ.symm 1)) : f = g := by
  ext a
  have ha : a = φ a • φ.symm 1 := by
    apply φ.injective
    simp
  rw [ha, map_smul, map_smul, h]

/-- Every morphism from the coefficient module is of the form `gen φ m`. -/
lemma gen_eq {M : ModuleCat.{max u v} R} (f : A₀ ⟶ M) : gen φ (f.hom (φ.symm 1)) = f :=
  gen_ext φ (gen_apply φ _)

/-- The assignment `m ↦ gen φ m` is injective. -/
lemma gen_injective {M : ModuleCat.{max u v} R} {m m' : M} (h : gen φ m = gen φ m') :
    m = m' := by
  rw [← gen_apply φ m, ← gen_apply φ m', h]

/-- The assignment `m ↦ gen φ m` is additive. -/
lemma gen_add {M : ModuleCat.{max u v} R} (m m' : M) :
    gen φ (m + m') = gen φ m + gen φ m' :=
  gen_ext φ (by
    rw [gen_apply, ModuleCat.hom_add, LinearMap.add_apply, gen_apply, gen_apply])

/-- Composing `gen φ m` with a morphism `f` gives `gen φ (f m)`. -/
lemma gen_comp {M N : ModuleCat.{max u v} R} (m : M) (f : M ⟶ N) :
    gen φ m ≫ f = gen φ (f.hom m) :=
  gen_ext φ (by rw [ModuleCat.hom_comp, LinearMap.comp_apply, gen_apply, gen_apply])

/-- Evaluation of a morphism from the coefficient module at the generator, as an additive
map. -/
noncomputable def evalGen (M : ModuleCat.{max u v} R) : (A₀ ⟶ M) →+ M where
  toFun f := f.hom (φ.symm 1)
  map_zero' := by rw [ModuleCat.hom_zero, LinearMap.zero_apply]
  map_add' f g := by rw [ModuleCat.hom_add, LinearMap.add_apply]

end Generator

section Forward

variable (R X) in
/-- The abelianised fundamental group of `X` at `x`, written additively and tensored with the
coefficient ring `R`, as an `R`-module. -/
noncomputable abbrev abModule (x : X) : ModuleCat.{max u v} R :=
  ModuleCat.of R (R ⊗[ℤ] Additive (Abelianization (FundamentalGroup X x)))

/-- The class of a loop in the abelianised fundamental group, written additively. -/
noncomputable def abClass {x : X} (γ : Path x x) :
    Additive (Abelianization (FundamentalGroup X x)) :=
  Additive.ofMul (Abelianization.of (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ)))

variable (R) in
/-- The class `1 ⊗ [γ]` of a loop in the abelianised fundamental group tensored with `R`. -/
noncomputable def tClass {x : X} (γ : Path x x) :
    R ⊗[ℤ] Additive (Abelianization (FundamentalGroup X x)) :=
  (1 : R) ⊗ₜ[ℤ] abClass γ

/-- Morphisms out of the abelianised fundamental group tensored with `R` are determined by
their values on classes of loops. -/
lemma abModule_hom_ext {x : X} {M : ModuleCat.{max u v} R} {f g : abModule R X x ⟶ M}
    (h : ∀ γ : Path x x, f.hom (tClass R γ) = g.hom (tClass R γ)) : f = g := by
  refine ModuleCat.hom_ext (LinearMap.ext fun t => ?_)
  induction t using TensorProduct.induction_on with
  | zero => rw [map_zero, map_zero]
  | add a b ha hb => rw [map_add, map_add, ha, hb]
  | tmul r m =>
    induction m using Additive.rec with | ofMul m =>
    induction m using QuotientGroup.induction_on with | H p =>
    induction p using Path.Homotopic.Quotient.ind with | mk γ =>
    have hr : r ⊗ₜ[ℤ] abClass γ = r • tClass R γ := by
      rw [tClass, TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    change f.hom (r ⊗ₜ[ℤ] abClass γ) = g.hom (r ⊗ₜ[ℤ] abClass γ)
    rw [hr, map_smul, map_smul, h γ]

variable {A₀ : ModuleCat.{max u v} R} (φ : A₀ ≃ₗ[R] R)

variable (X) in
/-- The additive map from the abelianised fundamental group to the singular `1`-chains modulo
boundaries that sends the class of a loop to the class of its singular `1`-simplex. -/
noncomputable def toOpcyclesAddHom (x : X) :
    Additive (Abelianization (FundamentalGroup X x)) →+ (chains X A₀).opcycles 1 :=
  MonoidHom.toAdditiveLeft (Abelianization.lift
    ((AddMonoidHom.toMultiplicative (evalGen φ ((chains X A₀).opcycles 1))).comp
      (loopClassHom A₀ x)))

variable (X) in
/-- The Hurewicz map with values in the singular `1`-chains modulo boundaries. -/
noncomputable def toOpcycles (x : X) : abModule R X x ⟶ (chains X A₀).opcycles 1 :=
  ModuleCat.ofHom ((toOpcyclesAddHom X φ x).toIntLinearMap.liftBaseChange R)

/-- The Hurewicz map sends the class of a loop to the class of its singular `1`-simplex. -/
lemma toOpcycles_tClass {x : X} (γ : Path x x) :
    (toOpcycles X φ x).hom (tClass R γ) = (pathClass A₀ γ).hom (φ.symm 1) := by
  change (1 : R) • (pathClass A₀ γ).hom (φ.symm 1) = _
  rw [one_smul]

/-- The Hurewicz map on the class of a loop, in terms of morphisms from the coefficient
module. -/
lemma gen_tClass_toOpcycles {x : X} (γ : Path x x) :
    gen φ (M := abModule R X x) (tClass R γ) ≫ toOpcycles X φ x = pathClass A₀ γ := by
  rw [gen_comp, toOpcycles_tClass, gen_eq]

/-- The Hurewicz map takes values in cycles. -/
lemma toOpcycles_fromOpcycles (x : X) :
    toOpcycles X φ x ≫ (chains X A₀).fromOpcycles 1 0 = 0 := by
  apply abModule_hom_ext
  intro γ
  rw [ModuleCat.hom_comp, LinearMap.comp_apply, toOpcycles_tClass, ← LinearMap.comp_apply,
    ← ModuleCat.hom_comp, pathClass_fromOpcycles_of_loop]
  simp

variable (X) in
/-- The **Hurewicz homomorphism** in degree one with coefficients in `R`, from the abelianised
fundamental group of `X` at `x` tensored with `R` to the first singular homology of `X` with
coefficients in the free `R`-module of rank one `A₀`.  It is defined for every space `X`; see
`hurewiczIso` for path-connected spaces. -/
noncomputable def toHomology (x : X) : abModule R X x ⟶ (chains X A₀).homology 1 :=
  ((chains X A₀).homologyIsKernel 1 0 (by simp)).lift
    (KernelFork.ofι (toOpcycles X φ x) (toOpcycles_fromOpcycles φ x))

/-- The Hurewicz homomorphism followed by the inclusion of homology into chains modulo
boundaries is the map sending a loop to the class of its singular simplex. -/
lemma toHomology_ι (x : X) :
    toHomology X φ x ≫ (chains X A₀).homologyι 1 = toOpcycles X φ x :=
  ((chains X A₀).homologyIsKernel 1 0 (by simp)).fac
    (KernelFork.ofι (toOpcycles X φ x) (toOpcycles_fromOpcycles φ x)) WalkingParallelPair.zero

end Forward

section PathConnected

variable [PathConnectedSpace X]

/-- The loop at `x` obtained from a path from `a` to `b` by going from `x` to `a` along a
chosen path, then along the given path, and back from `b` to `x` along a chosen path. -/
noncomputable def conjPath (x : X) {a b : X} (γ : Path a b) : Path x x :=
  (PathConnectedSpace.somePath x a).trans (γ.trans (PathConnectedSpace.somePath x b).symm)

/-- The class of `conjPath x γ` in the fundamental group is the conjugate of the class of `γ`
in the fundamental groupoid by the classes of the chosen paths. -/
lemma mk_conjPath (x : X) {a b : X} (γ : Path a b) :
    FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (conjPath x γ)) =
      FundamentalGroupoid.fromPath
          (Path.Homotopic.Quotient.mk (PathConnectedSpace.somePath x a)) ≫
        FundamentalGroupoid.fromPath (Path.Homotopic.Quotient.mk γ) ≫
        Groupoid.inv (FundamentalGroupoid.fromPath
          (Path.Homotopic.Quotient.mk (PathConnectedSpace.somePath x b))) :=
  rfl

/-- The class in the abelianised fundamental group at `x` of a path between arbitrary points,
closed up by chosen paths. -/
noncomputable def conjClass (x : X) {a b : X} (γ : Path a b) :
    Additive (Abelianization (FundamentalGroup X x)) :=
  abClass (conjPath x γ)

/-- The class of a concatenation of paths is the sum of the classes. -/
lemma conjClass_trans (x : X) {a b c : X} (γ : Path a b) (γ' : Path b c) :
    conjClass x (γ.trans γ') = conjClass x γ + conjClass x γ' := by
  have h : FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (conjPath x (γ.trans γ'))) =
      FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (conjPath x γ')) *
        FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (conjPath x γ)) := by
    rw [End.mul_def, mk_conjPath, mk_conjPath, mk_conjPath]
    have : FundamentalGroupoid.fromPath (Path.Homotopic.Quotient.mk (γ.trans γ')) =
        FundamentalGroupoid.fromPath (Path.Homotopic.Quotient.mk γ) ≫
          FundamentalGroupoid.fromPath (Path.Homotopic.Quotient.mk γ') := rfl
    rw [this]
    simp
  unfold conjClass abClass
  rw [h, map_mul, ofMul_mul, add_comm]

/-- The class of a path only depends on the underlying map from the unit interval. -/
lemma conjClass_congr (x : X) {a b a' b' : X} (γ : Path a b) (γ' : Path a' b')
    (h : ∀ t, γ t = γ' t) : conjClass x γ = conjClass x γ' := by
  obtain rfl : a = a' := by rw [← γ.source, ← γ'.source, h]
  obtain rfl : b = b' := by rw [← γ.target, ← γ'.target, h]
  obtain rfl : γ = γ' := Path.ext (funext h)
  rfl

/-- Homotopic paths have the same class. -/
lemma conjClass_eq_of_homotopic (x : X) {a b : X} {γ γ' : Path a b} (h : γ.Homotopic γ') :
    conjClass x γ = conjClass x γ' := by
  unfold conjClass abClass
  rw [mk_conjPath, mk_conjPath, (FundamentalGroupoid.fromPath_eq_iff_homotopic γ γ').2 h]

/-- For a loop at the base point, closing up by the chosen paths does not change the class in
the abelianised fundamental group. -/
lemma conjClass_loop {x : X} (γ : Path x x) : conjClass x γ = abClass γ := by
  unfold conjClass abClass
  have h : FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (conjPath x γ)) =
      ((FundamentalGroup.fromPath
          (Path.Homotopic.Quotient.mk (PathConnectedSpace.somePath x x)))⁻¹ *
        FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ)) *
        FundamentalGroup.fromPath
          (Path.Homotopic.Quotient.mk (PathConnectedSpace.somePath x x)) := by
    rfl
  rw [h]
  congr 1
  rw [map_mul, map_mul, map_inv, mul_comm, mul_inv_cancel_left]

/-- For a map `f` from the standard `2`-simplex to `X`, the classes of the three edges of `f`
satisfy the triangle relation. -/
lemma conjClass_edges (x : X) (f : C(stdSimplex ℝ (Fin 3), X)) :
    conjClass x ((edgePath 1 0 2 rfl rfl).map f.continuous) =
      conjClass x ((edgePath 2 0 1 rfl rfl).map f.continuous) +
        conjClass x ((edgePath 0 1 2 rfl rfl).map f.continuous) := by
  rw [← conjClass_trans, ← Path.map_trans]
  exact conjClass_eq_of_homotopic x (edgePath_homotopic.map f).symm

/-- The classes of the three edges of a singular `2`-simplex satisfy the triangle relation. -/
lemma conjClass_triangle (x : X) (τ : (TopCat.toSSet.obj (TopCat.of X)) _⦋2⦌) :
    conjClass x (simplexPath ((TopCat.toSSet.obj (TopCat.of X)).δ 1 τ)) =
      conjClass x (simplexPath ((TopCat.toSSet.obj (TopCat.of X)).δ 2 τ)) +
        conjClass x (simplexPath ((TopCat.toSSet.obj (TopCat.of X)).δ 0 τ)) := by
  have h := conjClass_edges x ((TopCat.of X).toSSetObjEquiv _ τ)
  have h2 : conjClass x (simplexPath ((TopCat.toSSet.obj (TopCat.of X)).δ 2 τ)) =
      conjClass x ((edgePath 2 0 1 rfl rfl).map
        ((TopCat.of X).toSSetObjEquiv _ τ).continuous) :=
    conjClass_congr x _ _ (fun t => rfl)
  have h0 : conjClass x (simplexPath ((TopCat.toSSet.obj (TopCat.of X)).δ 0 τ)) =
      conjClass x ((edgePath 0 1 2 rfl rfl).map
        ((TopCat.of X).toSSetObjEquiv _ τ).continuous) :=
    conjClass_congr x _ _ (fun t => rfl)
  have h1 : conjClass x (simplexPath ((TopCat.toSSet.obj (TopCat.of X)).δ 1 τ)) =
      conjClass x ((edgePath 1 0 2 rfl rfl).map
        ((TopCat.of X).toSSetObjEquiv _ τ).continuous) :=
    conjClass_congr x _ _ (fun t => rfl)
  rw [h0, h1, h2]
  exact h

variable {A₀ : ModuleCat.{max u v} R} (φ : A₀ ≃ₗ[R] R)

/-- The map from singular `1`-chains to the abelianised fundamental group at `x` tensored with
`R` sending a singular `1`-simplex to the class of the loop obtained by closing it up with
chosen paths. -/
noncomputable def chainToAb (x : X) : (chains X A₀).X 1 ⟶ abModule R X x :=
  Cofan.IsColimit.desc
    ((TopCat.toSSet.obj (TopCat.of X)).isColimitChainComplexXCofan A₀ 1)
    (fun σ => gen φ (M := abModule R X x) ((1 : R) ⊗ₜ[ℤ] conjClass x (simplexPath σ)))

/-- The value of `chainToAb` on a singular `1`-simplex. -/
lemma ι_chainToAb (x : X) (σ : (TopCat.toSSet.obj (TopCat.of X)) _⦋1⦌) :
    (TopCat.toSSet.obj (TopCat.of X)).ιChainComplex σ ≫ chainToAb φ x =
      gen φ (M := abModule R X x) ((1 : R) ⊗ₜ[ℤ] conjClass x (simplexPath σ)) :=
  Cofan.IsColimit.fac
    ((TopCat.toSSet.obj (TopCat.of X)).isColimitChainComplexXCofan A₀ 1) _ σ

/-- The map `chainToAb` vanishes on boundaries. -/
lemma d_chainToAb (x : X) : (chains X A₀).d 2 1 ≫ chainToAb φ x = 0 := by
  apply SSet.chainComplex_hom_ext
  intro τ
  rw [← Category.assoc, ι_d_two, Preadditive.add_comp, Preadditive.sub_comp, ι_chainToAb,
    ι_chainToAb, ι_chainToAb, conjClass_triangle, comp_zero, TensorProduct.tmul_add, gen_add]
  abel

/-- The map from the first singular homology of a path-connected space to its abelianised
fundamental group tensored with `R` that is inverse to the Hurewicz homomorphism. -/
noncomputable def fromHomology (x : X) : (chains X A₀).homology 1 ⟶ abModule R X x :=
  (chains X A₀).homologyι 1 ≫
    (chains X A₀).descOpcycles (chainToAb φ x) 2 (by simp) (d_chainToAb φ x)

/-- The Hurewicz homomorphism followed by `fromHomology` is the identity. -/
lemma toHomology_fromHomology (x : X) : toHomology X φ x ≫ fromHomology φ x = 𝟙 _ := by
  rw [fromHomology, ← Category.assoc, toHomology_ι]
  apply abModule_hom_ext
  intro γ
  apply gen_injective φ
  rw [← gen_comp, ← Category.assoc, gen_tClass_toOpcycles]
  unfold pathClass simplexClass
  rw [Category.assoc, HomologicalComplex.p_descOpcycles, ι_chainToAb,
    conjClass_congr x (simplexPath (pathSimplex γ)) γ (simplexPath_pathSimplex_apply γ),
    conjClass_loop]
  rfl

/-- The map from singular `0`-chains to singular `1`-chains sending a point to the chosen
path from the base point to it. -/
noncomputable def coneMap (A₀ : ModuleCat.{max u v} R) (x : X) :
    (chains X A₀).X 0 ⟶ (chains X A₀).X 1 :=
  Cofan.IsColimit.desc
    ((TopCat.toSSet.obj (TopCat.of X)).isColimitChainComplexXCofan A₀ 0)
    (fun v => (TopCat.toSSet.obj (TopCat.of X)).ιChainComplex
      (pathSimplex (PathConnectedSpace.somePath x
        (TopCat.toSSetObj₀Equiv (X := TopCat.of X) v))))

/-- The value of `coneMap` on a singular `0`-simplex. -/
lemma ι_coneMap (A₀ : ModuleCat.{max u v} R) (x : X)
    (v : (TopCat.toSSet.obj (TopCat.of X)) _⦋0⦌) :
    (TopCat.toSSet.obj (TopCat.of X)).ιChainComplex v ≫ coneMap A₀ x =
      (TopCat.toSSet.obj (TopCat.of X)).ιChainComplex
        (pathSimplex (PathConnectedSpace.somePath x
          (TopCat.toSSetObj₀Equiv (X := TopCat.of X) v))) :=
  Cofan.IsColimit.fac
    ((TopCat.toSSet.obj (TopCat.of X)).isColimitChainComplexXCofan A₀ 0) _ v

/-- On `1`-chains modulo boundaries, `chainToAb` followed by the Hurewicz map differs from the
identity by a map that factors through the boundary operator. -/
lemma descOpcycles_toOpcycles (x : X) :
    (chains X A₀).descOpcycles (chainToAb φ x) 2 (by simp) (d_chainToAb φ x) ≫
        toOpcycles X φ x =
      𝟙 _ - (chains X A₀).fromOpcycles 1 0 ≫ coneMap A₀ x ≫ (chains X A₀).pOpcycles 1 := by
  rw [← cancel_epi ((chains X A₀).pOpcycles 1), HomologicalComplex.p_descOpcycles_assoc]
  apply SSet.chainComplex_hom_ext
  intro σ
  rw [← Category.assoc, ι_chainToAb, Preadditive.comp_sub, Preadditive.comp_sub,
    Category.comp_id, HomologicalComplex.p_fromOpcycles_assoc]
  unfold conjClass
  rw [← tClass, gen_tClass_toOpcycles]
  unfold conjPath
  rw [pathClass_trans, pathClass_trans, pathClass_symm, pathClass_simplexPath,
    ← Category.assoc ((TopCat.toSSet.obj (TopCat.of X)).ιChainComplex σ), ι_d_one,
    Preadditive.sub_comp, ← Category.assoc, ← Category.assoc, ι_coneMap, ι_coneMap]
  unfold pathClass simplexClass
  abel

/-- `fromHomology` followed by the Hurewicz homomorphism is the identity. -/
lemma fromHomology_toHomology (x : X) : fromHomology φ x ≫ toHomology X φ x = 𝟙 _ := by
  rw [← cancel_mono ((chains X A₀).homologyι 1), Category.assoc, toHomology_ι, fromHomology,
    Category.assoc, descOpcycles_toOpcycles, Preadditive.comp_sub, Category.comp_id,
    HomologicalComplex.homologyι_comp_fromOpcycles_assoc, zero_comp, sub_zero,
    Category.id_comp]

variable (X) in
/-- **Hurewicz theorem in degree one**: for a path-connected space `X` with base point `x` and
a commutative ring `R`, the Hurewicz homomorphism is an isomorphism from the abelianised
fundamental group of `X` at `x` tensored with `R` to the first singular homology of `X` with
coefficients in the free `R`-module of rank one `A₀`. -/
noncomputable def hurewiczIso (x : X) : abModule R X x ≅ (chains X A₀).homology 1 where
  hom := toHomology X φ x
  inv := fromHomology φ x
  hom_inv_id := toHomology_fromHomology φ x
  inv_hom_id := fromHomology_toHomology φ x

end PathConnected

end Hurewicz


end
