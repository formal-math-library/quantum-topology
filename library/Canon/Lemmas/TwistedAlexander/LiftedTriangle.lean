/-
Lifted points, paths and triangles of the universal cover of a pointed space, and the exactness
of its chain complex in degrees zero and one.
-/
import Canon.Lemmas.TwistedAlexander.LiftedChains
import Canon.Lemmas.SingularHomology.PathChain

/-!
# Lifted paths and triangles: the universal cover is simply connected, on chains

`Canon.Lemmas.TwistedAlexander.LiftedChains` describes the singular simplices of the universal
cover of a pointed space `(X, x₀)` as pairs of a singular simplex of `X` and a path class from
`x₀` to its vertex `0`.  This file works out the lifted simplices of dimension at most two and
proves that the chain complex they span is exact in degree `1` and, after augmentation, in
degree `0`: the chain-level form of the facts that the universal cover is path connected and
simply connected.  No local hypothesis on `X` is used.

## Lifted simplices of low dimension

* `LiftedSimplex.of σ h c`: the lift of a continuous map `σ` on a standard simplex that starts
  at the point named by the path class `c` from `x₀` to `σ (vertex 0)`.
* `LiftedSimplex.ofPoint y c`: the point of the universal cover over `y` named by `c`;
  `LiftedSimplex.ofPath c α`: the lift of the path `α` starting at the point named by `c`;
  `LiftedSimplex.ofConst y c`: the constant triangle at that point.  Every lifted `0`-simplex is
  a lifted point and every lifted `1`-simplex is a lifted path (`exists_eq_ofPoint`,
  `exists_eq_ofPath`).
* The lift of `α` starting at `c` ends at `c · α` (`δ_zero_ofPath`), and the faces of the lift
  at `c` of a triangle with edges `a` (from the vertex `0` to `1`), `b` (from `1` to `2`) and
  `m` (from `0` to `2`) are the lifts of `a` and `m` at `c` and the lift of `b` at `c · a`
  (`δ_two_of`, `δ_one_of`, `δ_zero_of`).

## Chains

`liftedBoundary k n` is the differential of `universalCoverChains k X x₀` as a `k`-linear map
between the free modules on the lifted simplices.

* `liftedBoundary_ofPath`, `liftedBoundary_of`: boundaries of lifted paths and triangles.
* `exists_liftedBoundary_eq_triangle`: if `a · b` is homotopic to `m` then
  `(a, c) + (b, c · a) - (m, c)` is a boundary.
* `exists_liftedBoundary_eq_of_liftedBoundary_eq_zero`: a `1`-chain with zero boundary is a
  boundary.
* `exists_liftedBoundary_eq_of_liftedAugmentation_eq_zero`: a `0`-chain whose coefficients sum
  to zero is a boundary.

Both exactness statements come from the cone over the base point: `LiftedSimplex.cone c` is a
lifted path from the base point to the point named by `c`, and every `1`-chain is the cone on
its boundary up to a boundary (`exists_liftedBoundary_eq_sub_liftedCone`).
-/

universe u

open CategoryTheory Simplicial Opposite

noncomputable section

namespace AlgebraicTopology

variable {X : Type u} [TopologicalSpace X] {x₀ : X}

namespace LiftedSimplex

/-- The `i`-th face of a lifted simplex. -/
abbrev δ {n : ℕ} (i : Fin (n + 2)) (s : LiftedSimplex X x₀ (op ⦋n + 1⦌)) :
    LiftedSimplex X x₀ (op ⦋n⦌) :=
  map (SimplexCategory.δ i).op s

/-- The lifted simplex of a continuous map `σ` on the standard simplex that starts at the point
of the universal cover named by the path class `c` from the base point to `u = σ (vertex 0)`. -/
def of {n : ℕ} (σ : C(stdSimplex ℝ (Fin (n + 1)), X)) {u : X}
    (h : σ (stdSimplex.vertex 0) = u) (c : Path.Homotopic.Quotient x₀ u) :
    LiftedSimplex X x₀ (op ⦋n⦌) :=
  ⟨Hurewicz.mapSimplex n σ, c.cast rfl h⟩

/-- Lifted simplices of equal maps starting at equal points are equal. -/
lemma of_congr {n : ℕ} {σ σ' : C(stdSimplex ℝ (Fin (n + 1)), X)} {u u' : X}
    {h : σ (stdSimplex.vertex 0) = u} {h' : σ' (stdSimplex.vertex 0) = u'}
    {c : Path.Homotopic.Quotient x₀ u} {c' : Path.Homotopic.Quotient x₀ u'}
    (hσ : σ = σ') (hu : u = u') (hc : c = c'.cast rfl hu) : of σ h c = of σ' h' c' := by
  subst hσ hu
  rw [Path.Homotopic.Quotient.cast_rfl_rfl] at hc
  rw [hc]

/-- Two lifted simplices over the same singular simplex are equal when their path classes are
transports of one and the same class. -/
lemma ext_of {n : SimplexCategoryᵒᵖ} {a b : LiftedSimplex X x₀ n} (h : a.simplex = b.simplex)
    {u : X} (c : Path.Homotopic.Quotient x₀ u)
    (ha : (TopCat.of X).toSSetObjEquiv n a.simplex (stdSimplex.vertex 0) = u)
    (hb : (TopCat.of X).toSSetObjEquiv n b.simplex (stdSimplex.vertex 0) = u)
    (hla : a.lift = c.cast rfl ha) (hlb : b.lift = c.cast rfl hb) : a = b := by
  obtain ⟨σ, ca⟩ := a
  obtain ⟨τ, cb⟩ := b
  obtain rfl : σ = τ := h
  have hla' : ca = c.cast rfl ha := hla
  have hlb' : cb = c.cast rfl hb := hlb
  rw [hla', hlb']

/-- **Simplicial operators on lifted simplices of maps.**  Let `σ` be a map on the standard
`n`-simplex and `τ` its composite with the affine map of a simplicial operator `f`.  If `γ` is a
path of the `n`-simplex from the vertex `0` to the image under `f` of the vertex `0`, and `e` is
its image under `σ`, then `f` sends the lift of `σ` at `c` to the lift of `τ` at `c · e`. -/
lemma map_of {n m : ℕ} (f : (op ⦋n⦌ : SimplexCategoryᵒᵖ) ⟶ op ⦋m⦌)
    (σ : C(stdSimplex ℝ (Fin (n + 1)), X)) {u : X} (h : σ (stdSimplex.vertex 0) = u)
    (c : Path.Homotopic.Quotient x₀ u)
    (τ : C(stdSimplex ℝ (Fin (m + 1)), X)) {w : X} (hτ : τ (stdSimplex.vertex 0) = w)
    (hστ : ∀ z, τ z = σ (stdSimplex.map f.unop.toOrderHom z))
    (γ : Path (stdSimplex.vertex (S := ℝ) (0 : Fin (n + 1)))
      (stdSimplex.map f.unop.toOrderHom (stdSimplex.vertex 0)))
    (e : Path u w) (he : ∀ t, e t = σ (γ t)) :
    map f (of σ h c) = of τ hτ (c.trans (Path.Homotopic.Quotient.mk e)) := by
  subst h
  have hw : σ (stdSimplex.map f.unop.toOrderHom (stdSimplex.vertex 0)) = w := by
    rw [← hστ]; exact hτ
  subst hw
  have hτσ : τ = σ.comp ⟨stdSimplex.map f.unop.toOrderHom, stdSimplex.continuous_map _⟩ :=
    ContinuousMap.ext hστ
  subst hτσ
  have hee : e = γ.map σ.continuous := Path.ext (funext he)
  subst hee
  refine ext' rfl ?_
  change (c.cast rfl rfl).trans (edgeClass σ (stdSimplex.vertex 0)
      (stdSimplex.map f.unop.toOrderHom (stdSimplex.vertex 0))) =
    ((c.trans (Path.Homotopic.Quotient.mk (γ.map σ.continuous))).cast rfl rfl).cast rfl rfl
  rw [Path.Homotopic.Quotient.cast_rfl_rfl, Path.Homotopic.Quotient.cast_rfl_rfl,
    Path.Homotopic.Quotient.cast_rfl_rfl, edgeClass_eq σ γ]

/-! ### Lifted points and lifted paths -/

/-- The point of the universal cover over `y` named by the path class `c`, as a lifted
`0`-simplex. -/
def ofPoint (y : X) (c : Path.Homotopic.Quotient x₀ y) : LiftedSimplex X x₀ (op ⦋0⦌) :=
  of (u := y) (ContinuousMap.const _ y) rfl c

/-- The constant triangle at the point of the universal cover over `y` named by the path class
`c`, as a lifted `2`-simplex. -/
def ofConst (y : X) (c : Path.Homotopic.Quotient x₀ y) : LiftedSimplex X x₀ (op ⦋2⦌) :=
  of (u := y) (ContinuousMap.const _ y) rfl c

/-- A path, as a map on the standard `1`-simplex, sends the vertex `0` to its source. -/
lemma pathMap_vertex_zero {u v : X} (α : Path u v) :
    (α.toContinuousMap.comp ⟨stdSimplexHomeomorphUnitInterval,
      stdSimplexHomeomorphUnitInterval.continuous⟩) (stdSimplex.vertex 0) = u := by
  change α (stdSimplexHomeomorphUnitInterval (stdSimplex.vertex 0)) = u
  rw [← Hurewicz.homeo_symm_zero, Homeomorph.apply_symm_apply]
  exact α.source

/-- A path, as a map on the standard `1`-simplex, sends the vertex `1` to its target. -/
lemma pathMap_vertex_one {u v : X} (α : Path u v) :
    (α.toContinuousMap.comp ⟨stdSimplexHomeomorphUnitInterval,
      stdSimplexHomeomorphUnitInterval.continuous⟩) (stdSimplex.vertex 1) = v := by
  change α (stdSimplexHomeomorphUnitInterval (stdSimplex.vertex 1)) = v
  rw [← Hurewicz.homeo_symm_one, Homeomorph.apply_symm_apply]
  exact α.target

/-- The lift of the path `α` that starts at the point of the universal cover named by the path
class `c` from the base point to the source of `α`, as a lifted `1`-simplex. -/
def ofPath {u v : X} (c : Path.Homotopic.Quotient x₀ u) (α : Path u v) :
    LiftedSimplex X x₀ (op ⦋1⦌) :=
  of (α.toContinuousMap.comp ⟨stdSimplexHomeomorphUnitInterval,
    stdSimplexHomeomorphUnitInterval.continuous⟩) (pathMap_vertex_zero α) c

/-- The singular simplex under the lift of a path is the singular simplex of the path. -/
@[simp]
lemma ofPath_simplex {u v : X} (c : Path.Homotopic.Quotient x₀ u) (α : Path u v) :
    (ofPath c α).simplex = Hurewicz.pathSimplex α :=
  rfl

/-- The singular simplex of a map determines the map. -/
lemma mapSimplex_injective (n : ℕ) : Function.Injective (Hurewicz.mapSimplex (X := X) n) :=
  fun _ _ h => ((TopCat.of X).toSSetObjEquiv (op ⦋n⦌)).symm.injective h

/-- The lifted simplex of a map whose singular simplex is that of a path is the lift of the
path. -/
lemma of_eq_ofPath (τ : C(stdSimplex ℝ (Fin 2), X)) {u v : X}
    (hτ : τ (stdSimplex.vertex 0) = u) (c : Path.Homotopic.Quotient x₀ u) (a : Path u v)
    (ha : Hurewicz.mapSimplex 1 τ = Hurewicz.pathSimplex a) : of τ hτ c = ofPath c a :=
  of_congr (mapSimplex_injective 1 ha) rfl (Path.Homotopic.Quotient.cast_rfl_rfl c).symm

/-- Every lifted `0`-simplex is a point of the universal cover. -/
lemma exists_eq_ofPoint (s : LiftedSimplex X x₀ (op ⦋0⦌)) :
    ∃ (y : X) (c : Path.Homotopic.Quotient x₀ y), s = ofPoint y c := by
  obtain ⟨σ, c⟩ := s
  refine ⟨(TopCat.of X).toSSetObjEquiv _ σ (stdSimplex.vertex 0), c, ?_⟩
  have hσ : Hurewicz.mapSimplex 0 (ContinuousMap.const _
      ((TopCat.of X).toSSetObjEquiv _ σ (stdSimplex.vertex 0))) = σ := by
    unfold Hurewicz.mapSimplex
    rw [Equiv.symm_apply_eq]
    ext z
    rw [Subsingleton.elim z (stdSimplex.vertex 0)]
    rfl
  exact ext_of hσ.symm c rfl rfl (Path.Homotopic.Quotient.cast_rfl_rfl c).symm rfl

/-- Every lifted `1`-simplex is the lift of a path. -/
lemma exists_eq_ofPath (s : LiftedSimplex X x₀ (op ⦋1⦌)) :
    ∃ (u v : X) (c : Path.Homotopic.Quotient x₀ u) (α : Path u v), s = ofPath c α := by
  obtain ⟨σ, c⟩ := s
  have hu : (TopCat.of X).toSSetObjEquiv _ σ (stdSimplex.vertex 0) =
      TopCat.toSSetObj₀Equiv ((TopCat.toSSet.obj (TopCat.of X)).δ 1 σ) := by
    rw [← Hurewicz.face_point 1 0 rfl]
    rfl
  refine ⟨_, _, c.cast rfl hu.symm, Hurewicz.simplexPath σ, ?_⟩
  refine ext_of (Hurewicz.pathSimplex_simplexPath σ).symm c rfl ?_
    (Path.Homotopic.Quotient.cast_rfl_rfl c).symm ?_
  · rw [ofPath_simplex, Hurewicz.pathSimplex_simplexPath]
  · exact Path.Homotopic.Quotient.cast_cast c _ _ _ _

/-- The path of the standard `1`-simplex from the vertex `0` to the vertex `1`. -/
def stdEdge : Path (stdSimplex.vertex (S := ℝ) (0 : Fin 2)) (stdSimplex.vertex 1) where
  toFun t := stdSimplexHomeomorphUnitInterval.symm t
  continuous_toFun := stdSimplexHomeomorphUnitInterval.symm.continuous
  source' := Hurewicz.homeo_symm_zero
  target' := Hurewicz.homeo_symm_one

/-- The lift of a path starts at the point at which it was lifted. -/
lemma δ_one_ofPath {u v : X} (c : Path.Homotopic.Quotient x₀ u) (α : Path u v) :
    (ofPath c α).δ 1 = ofPoint u c := by
  have hv : stdSimplex.map (S := ℝ) (SimplexCategory.δ (1 : Fin 2)).toOrderHom
      (stdSimplex.vertex (0 : Fin 1)) = stdSimplex.vertex 0 := by
    rw [stdSimplex.map_vertex]; rfl
  have key := map_of (x₀ := x₀) (SimplexCategory.δ (1 : Fin 2)).op
    (α.toContinuousMap.comp ⟨stdSimplexHomeomorphUnitInterval,
      stdSimplexHomeomorphUnitInterval.continuous⟩) (pathMap_vertex_zero α) c
    (ContinuousMap.const _ u) rfl (fun z => by
      rw [Subsingleton.elim z (stdSimplex.vertex 0)]
      change u = _
      erw [hv]
      exact (pathMap_vertex_zero α).symm)
    ((Path.refl _).cast rfl hv) (Path.refl u) (fun t => (pathMap_vertex_zero α).symm)
  refine key.trans ?_
  exact of_congr rfl rfl ((Path.Homotopic.Quotient.trans_refl c).trans
    (Path.Homotopic.Quotient.cast_rfl_rfl c).symm)

/-- **The lift of a path `α` at the point named by `c` ends at the point named by `c · α`.** -/
lemma δ_zero_ofPath {u v : X} (c : Path.Homotopic.Quotient x₀ u) (α : Path u v) :
    (ofPath c α).δ 0 = ofPoint v (c.trans (Path.Homotopic.Quotient.mk α)) := by
  have hv : stdSimplex.map (S := ℝ) (SimplexCategory.δ (0 : Fin 2)).toOrderHom
      (stdSimplex.vertex (0 : Fin 1)) = stdSimplex.vertex 1 := by
    rw [stdSimplex.map_vertex]; rfl
  exact map_of (x₀ := x₀) (SimplexCategory.δ (0 : Fin 2)).op
    (α.toContinuousMap.comp ⟨stdSimplexHomeomorphUnitInterval,
      stdSimplexHomeomorphUnitInterval.continuous⟩) (pathMap_vertex_zero α) c
    (ContinuousMap.const _ v) rfl (fun z => by
      rw [Subsingleton.elim z (stdSimplex.vertex 0)]
      change v = _
      erw [hv]
      exact (pathMap_vertex_one α).symm)
    (stdEdge.cast rfl hv) α (fun t => by
      change α t = α (stdSimplexHomeomorphUnitInterval (stdSimplexHomeomorphUnitInterval.symm t))
      rw [Homeomorph.apply_symm_apply])

/-! ### Lifted triangles -/

/-- The face opposite to the vertex `2` of the lift at `c` of a triangle whose edge from the
vertex `0` to the vertex `1` is the path `a`: the lift of `a` at `c`. -/
lemma δ_two_of (T : C(stdSimplex ℝ (Fin 3), X)) {u v : X}
    (h : T (stdSimplex.vertex 0) = u) (c : Path.Homotopic.Quotient x₀ u) (a : Path u v)
    (ha : (TopCat.toSSet.obj (TopCat.of X)).δ 2 (Hurewicz.mapSimplex 2 T) =
      Hurewicz.pathSimplex a) :
    (of T h c).δ 2 = ofPath c a := by
  have hv : stdSimplex.map (S := ℝ) (SimplexCategory.δ (2 : Fin 3)).toOrderHom
      (stdSimplex.vertex (0 : Fin 2)) = stdSimplex.vertex 0 := by
    rw [stdSimplex.map_vertex]; rfl
  have hτ : (T.comp ⟨stdSimplex.map (Fin.succAbove (2 : Fin 3)), stdSimplex.continuous_map _⟩)
      (stdSimplex.vertex 0) = u := by
    change T (stdSimplex.map (Fin.succAbove (2 : Fin 3)) (stdSimplex.vertex 0)) = u
    rw [stdSimplex.map_vertex]; exact h
  have key := map_of (x₀ := x₀) (SimplexCategory.δ (2 : Fin 3)).op T h c
    (T.comp ⟨stdSimplex.map (Fin.succAbove (2 : Fin 3)), stdSimplex.continuous_map _⟩) hτ
    (fun z => rfl) ((Path.refl _).cast rfl hv) (Path.refl u) (fun t => h.symm)
  refine key.trans ?_
  rw [of_eq_ofPath _ hτ _ a ha]
  exact of_congr rfl rfl ((Path.Homotopic.Quotient.trans_refl c).trans
    (Path.Homotopic.Quotient.cast_rfl_rfl c).symm)

/-- The face opposite to the vertex `1` of the lift at `c` of a triangle whose edge from the
vertex `0` to the vertex `2` is the path `m`: the lift of `m` at `c`. -/
lemma δ_one_of (T : C(stdSimplex ℝ (Fin 3), X)) {u w : X}
    (h : T (stdSimplex.vertex 0) = u) (c : Path.Homotopic.Quotient x₀ u) (m : Path u w)
    (hm : (TopCat.toSSet.obj (TopCat.of X)).δ 1 (Hurewicz.mapSimplex 2 T) =
      Hurewicz.pathSimplex m) :
    (of T h c).δ 1 = ofPath c m := by
  have hv : stdSimplex.map (S := ℝ) (SimplexCategory.δ (1 : Fin 3)).toOrderHom
      (stdSimplex.vertex (0 : Fin 2)) = stdSimplex.vertex 0 := by
    rw [stdSimplex.map_vertex]; rfl
  have hτ : (T.comp ⟨stdSimplex.map (Fin.succAbove (1 : Fin 3)), stdSimplex.continuous_map _⟩)
      (stdSimplex.vertex 0) = u := by
    change T (stdSimplex.map (Fin.succAbove (1 : Fin 3)) (stdSimplex.vertex 0)) = u
    rw [stdSimplex.map_vertex]; exact h
  have key := map_of (x₀ := x₀) (SimplexCategory.δ (1 : Fin 3)).op T h c
    (T.comp ⟨stdSimplex.map (Fin.succAbove (1 : Fin 3)), stdSimplex.continuous_map _⟩) hτ
    (fun z => rfl) ((Path.refl _).cast rfl hv) (Path.refl u) (fun t => h.symm)
  refine key.trans ?_
  rw [of_eq_ofPath _ hτ _ m hm]
  exact of_congr rfl rfl ((Path.Homotopic.Quotient.trans_refl c).trans
    (Path.Homotopic.Quotient.cast_rfl_rfl c).symm)

/-- **The face opposite to the vertex `0` of a lifted triangle.**  If the edge of the triangle
from the vertex `0` to the vertex `1` is the path `a` and the edge from `1` to `2` is the path
`b`, then the face opposite to the vertex `0` of its lift at `c` is the lift of `b` at the end
`c · a` of the lift of `a`. -/
lemma δ_zero_of (T : C(stdSimplex ℝ (Fin 3), X)) {u v w : X}
    (h : T (stdSimplex.vertex 0) = u) (c : Path.Homotopic.Quotient x₀ u) (a : Path u v)
    (b : Path v w)
    (ha : (TopCat.toSSet.obj (TopCat.of X)).δ 2 (Hurewicz.mapSimplex 2 T) =
      Hurewicz.pathSimplex a)
    (hb : (TopCat.toSSet.obj (TopCat.of X)).δ 0 (Hurewicz.mapSimplex 2 T) =
      Hurewicz.pathSimplex b) :
    (of T h c).δ 0 = ofPath (c.trans (Path.Homotopic.Quotient.mk a)) b := by
  have hv : stdSimplex.map (S := ℝ) (SimplexCategory.δ (0 : Fin 3)).toOrderHom
      (stdSimplex.vertex (0 : Fin 2)) = stdSimplex.vertex 1 := by
    rw [stdSimplex.map_vertex]; rfl
  have ha' : ∀ z, T (stdSimplex.map (Fin.succAbove (2 : Fin 3)) z) =
      a (stdSimplexHomeomorphUnitInterval z) :=
    fun z => congrArg (fun g : C(stdSimplex ℝ (Fin 2), X) => g z)
      (mapSimplex_injective 1 ((Hurewicz.δ_mapSimplex 1 T 2).symm.trans ha))
  have hT1 : T (stdSimplex.vertex 1) = v := by
    have := ha' (stdSimplex.vertex 1)
    rw [stdSimplex.map_vertex, ← Hurewicz.homeo_symm_one, Homeomorph.apply_symm_apply] at this
    exact this.trans a.target
  have hτ : (T.comp ⟨stdSimplex.map (Fin.succAbove (0 : Fin 3)), stdSimplex.continuous_map _⟩)
      (stdSimplex.vertex 0) = v := by
    change T (stdSimplex.map (Fin.succAbove (0 : Fin 3)) (stdSimplex.vertex 0)) = v
    rw [stdSimplex.map_vertex]; exact hT1
  have key := map_of (x₀ := x₀) (SimplexCategory.δ (0 : Fin 3)).op T h c
    (T.comp ⟨stdSimplex.map (Fin.succAbove (0 : Fin 3)), stdSimplex.continuous_map _⟩) hτ
    (fun z => rfl) ((Hurewicz.edgePath 2 0 1 rfl rfl).cast rfl hv) a (fun t => by
      change a t = T (stdSimplex.map (Fin.succAbove (2 : Fin 3))
        (stdSimplexHomeomorphUnitInterval.symm t))
      rw [ha', Homeomorph.apply_symm_apply])
  refine key.trans ?_
  exact of_eq_ofPath _ hτ _ b hb

/-- A triangle whose edge from the vertex `0` to the vertex `1` is a path from `u` sends the
vertex `0` to `u`. -/
lemma vertex_zero_of_δ_two (T : C(stdSimplex ℝ (Fin 3), X)) {u v : X} (a : Path u v)
    (ha : (TopCat.toSSet.obj (TopCat.of X)).δ 2 (Hurewicz.mapSimplex 2 T) =
      Hurewicz.pathSimplex a) :
    T (stdSimplex.vertex 0) = u := by
  have h := congrArg (fun g : C(stdSimplex ℝ (Fin 2), X) => g (stdSimplex.vertex 0))
    (mapSimplex_injective 1 ((Hurewicz.δ_mapSimplex 1 T 2).symm.trans ha))
  change T (stdSimplex.map (Fin.succAbove (2 : Fin 3)) (stdSimplex.vertex 0)) =
    a (stdSimplexHomeomorphUnitInterval (stdSimplex.vertex 0)) at h
  rw [stdSimplex.map_vertex, ← Hurewicz.homeo_symm_zero, Homeomorph.apply_symm_apply] at h
  exact h.trans a.source

/-- Every face of the constant triangle is the constant path. -/
lemma δ_mapSimplex_const (u : X) (i : Fin 3) :
    (TopCat.toSSet.obj (TopCat.of X)).δ i
        (Hurewicz.mapSimplex 2 (ContinuousMap.const (stdSimplex ℝ (Fin 3)) u)) =
      Hurewicz.pathSimplex (Path.refl u) :=
  rfl

/-! ### The cone over the base point -/

/-- The lifted path from the base point of the universal cover to the point named by `c`: the
lift, starting at the constant class, of a path in the class `c`.  The choice of the path does
not matter up to boundaries (`exists_liftedBoundary_eq_sub_of_homotopic`). -/
def cone {y : X} (c : Path.Homotopic.Quotient x₀ y) : LiftedSimplex X x₀ (op ⦋1⦌) :=
  ofPath (Path.Homotopic.Quotient.refl x₀) (Quotient.out c)

/-- The cone on a lifted `0`-simplex: a lifted path from the base point of the universal cover
to it. -/
def coneOf (s : LiftedSimplex X x₀ (op ⦋0⦌)) : LiftedSimplex X x₀ (op ⦋1⦌) :=
  cone s.lift

/-- The cone on the point named by `c` is `cone c`. -/
lemma coneOf_ofPoint (y : X) (c : Path.Homotopic.Quotient x₀ y) :
    (ofPoint y c).coneOf = cone c := by
  change cone (c.cast rfl rfl) = cone c
  rw [Path.Homotopic.Quotient.cast_rfl_rfl]

end LiftedSimplex

/-! ### Chains -/

variable (k : Type u) [CommRing k]

/-- The differential of the chain complex of the universal cover, as a `k`-linear map between
the free modules on the lifted simplices. -/
def liftedBoundary (n : ℕ) : MonoidAlgebra k (LiftedSimplex X x₀ (op ⦋n + 1⦌)) →ₗ[k]
    MonoidAlgebra k (LiftedSimplex X x₀ (op ⦋n⦌)) :=
  ((universalCoverChains k X x₀).d (n + 1) n).hom.toLinearMap

/-- `liftedBoundary` is the differential of `universalCoverChains`. -/
lemma liftedBoundary_apply (n : ℕ) (z : MonoidAlgebra k (LiftedSimplex X x₀ (op ⦋n + 1⦌))) :
    liftedBoundary k n z = ((universalCoverChains k X x₀).d (n + 1) n).hom z :=
  rfl

/-- The boundary of a lifted simplex is the alternating sum of its faces. -/
lemma liftedBoundary_single (n : ℕ) (s : LiftedSimplex X x₀ (op ⦋n + 1⦌)) (r : k) :
    liftedBoundary k n (MonoidAlgebra.single s r) =
      ∑ i : Fin (n + 2), MonoidAlgebra.single (s.δ i) ((-1 : k) ^ (i : ℕ) * r) :=
  universalCoverChains_d_single k n s r

/-- The basis chain of a lifted simplex. -/
abbrev liftedChain {n : ℕ} (s : LiftedSimplex X x₀ (op ⦋n⦌)) :
    MonoidAlgebra k (LiftedSimplex X x₀ (op ⦋n⦌)) :=
  MonoidAlgebra.single s (1 : k)

/-- A chain supported on one lifted simplex is a multiple of its basis chain. -/
lemma single_eq_smul_liftedChain {n : ℕ} (s : LiftedSimplex X x₀ (op ⦋n⦌)) (r : k) :
    MonoidAlgebra.single s r = r • liftedChain k s := by
  simp [liftedChain]

/-- The boundary of the lift of a path at `c` is its end point `c · α` minus its starting
point `c`. -/
lemma liftedBoundary_ofPath {u v : X} (c : Path.Homotopic.Quotient x₀ u) (α : Path u v) :
    liftedBoundary k 0 (liftedChain k (LiftedSimplex.ofPath c α)) =
      liftedChain k (LiftedSimplex.ofPoint v (c.trans (Path.Homotopic.Quotient.mk α))) -
        liftedChain k (LiftedSimplex.ofPoint u c) := by
  rw [liftedBoundary_single, Fin.sum_univ_two, LiftedSimplex.δ_zero_ofPath,
    LiftedSimplex.δ_one_ofPath]
  simp [sub_eq_add_neg]

/-- **The boundary of a lifted triangle.**  For a triangle with edges `a` (from the vertex `0`
to the vertex `1`), `b` (from `1` to `2`) and `m` (from `0` to `2`), lifted at `c`, it is
`(b, c · a) - (m, c) + (a, c)`. -/
lemma liftedBoundary_of (T : C(stdSimplex ℝ (Fin 3), X)) {u v w : X}
    (h : T (stdSimplex.vertex 0) = u) (c : Path.Homotopic.Quotient x₀ u) (a : Path u v)
    (b : Path v w) (m : Path u w)
    (ha : (TopCat.toSSet.obj (TopCat.of X)).δ 2 (Hurewicz.mapSimplex 2 T) =
      Hurewicz.pathSimplex a)
    (hb : (TopCat.toSSet.obj (TopCat.of X)).δ 0 (Hurewicz.mapSimplex 2 T) =
      Hurewicz.pathSimplex b)
    (hm : (TopCat.toSSet.obj (TopCat.of X)).δ 1 (Hurewicz.mapSimplex 2 T) =
      Hurewicz.pathSimplex m) :
    liftedBoundary k 1 (liftedChain k (LiftedSimplex.of T h c)) =
      liftedChain k (LiftedSimplex.ofPath (c.trans (Path.Homotopic.Quotient.mk a)) b) -
        liftedChain k (LiftedSimplex.ofPath c m) + liftedChain k (LiftedSimplex.ofPath c a) := by
  rw [liftedBoundary_single, Fin.sum_univ_three, LiftedSimplex.δ_zero_of T h c a b ha hb,
    LiftedSimplex.δ_one_of T h c m hm, LiftedSimplex.δ_two_of T h c a ha]
  simp [sub_eq_add_neg]

/-- The lift of a constant path is the boundary of the lift of the constant triangle. -/
lemma liftedBoundary_ofConst {u : X} (c : Path.Homotopic.Quotient x₀ u) :
    liftedBoundary k 1 (liftedChain k (LiftedSimplex.ofConst u c)) =
      liftedChain k (LiftedSimplex.ofPath c (Path.refl u)) := by
  have key := liftedBoundary_of (x₀ := x₀) k (ContinuousMap.const (stdSimplex ℝ (Fin 3)) u)
    (u := u) rfl c (Path.refl u) (Path.refl u) (Path.refl u)
    (LiftedSimplex.δ_mapSimplex_const u 2) (LiftedSimplex.δ_mapSimplex_const u 0)
    (LiftedSimplex.δ_mapSimplex_const u 1)
  have hc : c.trans (Path.Homotopic.Quotient.mk (Path.refl u)) = c :=
    Path.Homotopic.Quotient.trans_refl c
  rw [hc] at key
  refine key.trans ?_
  abel

/-- The boundary of the lift at `c` of the triangle of two composable paths `α` and `β` is
`(β, c · α) - (α · β, c) + (α, c)`. -/
lemma liftedBoundary_transTriangle {u v w : X} (c : Path.Homotopic.Quotient x₀ u)
    (α : Path u v) (β : Path v w) :
    liftedBoundary k 1 (liftedChain k (LiftedSimplex.of (Hurewicz.transTriangle α β)
        (LiftedSimplex.vertex_zero_of_δ_two _ α (Hurewicz.δ_two_transTriangle α β)) c)) =
      liftedChain k (LiftedSimplex.ofPath (c.trans (Path.Homotopic.Quotient.mk α)) β) -
        liftedChain k (LiftedSimplex.ofPath c (α.trans β)) +
        liftedChain k (LiftedSimplex.ofPath c α) :=
  liftedBoundary_of k _ _ c α β (α.trans β) (Hurewicz.δ_two_transTriangle α β)
    (Hurewicz.δ_zero_transTriangle α β) (Hurewicz.δ_one_transTriangle α β)

/-- **The lifts of two homotopic paths at the same point differ by a boundary.** -/
lemma exists_liftedBoundary_eq_sub_of_homotopic {u v : X} (c : Path.Homotopic.Quotient x₀ u)
    {α α' : Path u v} (hα : α.Homotopic α') :
    ∃ z : MonoidAlgebra k (LiftedSimplex X x₀ (op ⦋2⦌)), liftedBoundary k 1 z =
      liftedChain k (LiftedSimplex.ofPath c α) - liftedChain k (LiftedSimplex.ofPath c α') := by
  obtain ⟨F⟩ := hα
  have hU := liftedBoundary_of k (Hurewicz.upperTriangle F)
    (LiftedSimplex.vertex_zero_of_δ_two _ α (Hurewicz.δ_two_upperTriangle F)) c α
    (Path.refl v) (Hurewicz.diagPath F) (Hurewicz.δ_two_upperTriangle F)
    (Hurewicz.δ_zero_upperTriangle F) (Hurewicz.δ_one_upperTriangle F)
  have hL := liftedBoundary_of k (Hurewicz.lowerTriangle F)
    (LiftedSimplex.vertex_zero_of_δ_two _ (Path.refl u) (Hurewicz.δ_two_lowerTriangle F)) c
    (Path.refl u) α' (Hurewicz.diagPath F) (Hurewicz.δ_two_lowerTriangle F)
    (Hurewicz.δ_zero_lowerTriangle F) (Hurewicz.δ_one_lowerTriangle F)
  have hc : c.trans (Path.Homotopic.Quotient.mk (Path.refl u)) = c :=
    Path.Homotopic.Quotient.trans_refl c
  rw [hc] at hL
  refine ⟨liftedChain k (LiftedSimplex.of (Hurewicz.upperTriangle F)
      (LiftedSimplex.vertex_zero_of_δ_two _ α (Hurewicz.δ_two_upperTriangle F)) c) -
    liftedChain k (LiftedSimplex.of (Hurewicz.lowerTriangle F)
      (LiftedSimplex.vertex_zero_of_δ_two _ (Path.refl u) (Hurewicz.δ_two_lowerTriangle F)) c) -
    liftedChain k (LiftedSimplex.ofConst v (c.trans (Path.Homotopic.Quotient.mk α))) +
    liftedChain k (LiftedSimplex.ofConst u c), ?_⟩
  rw [map_add, map_sub, map_sub, hU, hL, liftedBoundary_ofConst, liftedBoundary_ofConst]
  abel

/-- **The triangle relation on the universal cover.**  Let `a`, `b`, `m` be paths from `u` to
`v`, from `v` to `w` and from `u` to `w` such that `a · b` is homotopic to `m`, and let `c` name
a point of the universal cover over `u`.  Then `(a, c) + (b, c · a) - (m, c)` is a boundary. -/
theorem exists_liftedBoundary_eq_triangle {u v w : X} (c : Path.Homotopic.Quotient x₀ u)
    (a : Path u v) (b : Path v w) (m : Path u w)
    (h : (Path.Homotopic.Quotient.mk a).trans (Path.Homotopic.Quotient.mk b) =
      Path.Homotopic.Quotient.mk m) :
    ∃ z : MonoidAlgebra k (LiftedSimplex X x₀ (op ⦋2⦌)), liftedBoundary k 1 z =
      liftedChain k (LiftedSimplex.ofPath c a) +
        liftedChain k (LiftedSimplex.ofPath (c.trans (Path.Homotopic.Quotient.mk a)) b) -
        liftedChain k (LiftedSimplex.ofPath c m) := by
  have hH : (a.trans b).Homotopic m := by
    apply Path.Homotopic.Quotient.exact
    rw [Path.Homotopic.Quotient.mk_trans, h]
  obtain ⟨z, hz⟩ := exists_liftedBoundary_eq_sub_of_homotopic k c hH
  refine ⟨liftedChain k (LiftedSimplex.of (Hurewicz.transTriangle a b)
    (LiftedSimplex.vertex_zero_of_δ_two _ a (Hurewicz.δ_two_transTriangle a b)) c) + z, ?_⟩
  rw [map_add, liftedBoundary_transTriangle, hz]
  abel

/-- The boundary of the cone on the point named by `c` is that point minus the base point. -/
lemma liftedBoundary_cone {y : X} (c : Path.Homotopic.Quotient x₀ y) :
    liftedBoundary k 0 (liftedChain k (LiftedSimplex.cone c)) =
      liftedChain k (LiftedSimplex.ofPoint y c) -
        liftedChain k (LiftedSimplex.ofPoint x₀ (Path.Homotopic.Quotient.refl x₀)) := by
  have h : (Path.Homotopic.Quotient.refl x₀).trans
      (Path.Homotopic.Quotient.mk (Quotient.out c)) = c := by
    rw [Path.Homotopic.Quotient.refl_trans]
    exact Quotient.out_eq c
  unfold LiftedSimplex.cone
  rw [liftedBoundary_ofPath, h]

/-- The lift of a path is, up to a boundary, the difference of the cones on its end points. -/
lemma exists_liftedBoundary_eq_ofPath_sub_cone {u v : X} (c : Path.Homotopic.Quotient x₀ u)
    (α : Path u v) :
    ∃ z : MonoidAlgebra k (LiftedSimplex X x₀ (op ⦋2⦌)), liftedBoundary k 1 z =
      liftedChain k (LiftedSimplex.ofPath c α) -
        liftedChain k (LiftedSimplex.cone (c.trans (Path.Homotopic.Quotient.mk α))) +
        liftedChain k (LiftedSimplex.cone c) := by
  have h1 : Path.Homotopic.Quotient.mk (Quotient.out c) = c := Quotient.out_eq c
  have h2 : Path.Homotopic.Quotient.mk (Quotient.out (c.trans (Path.Homotopic.Quotient.mk α))) =
      c.trans (Path.Homotopic.Quotient.mk α) := Quotient.out_eq _
  obtain ⟨z, hz⟩ := exists_liftedBoundary_eq_triangle k (Path.Homotopic.Quotient.refl x₀)
    (Quotient.out c) α (Quotient.out (c.trans (Path.Homotopic.Quotient.mk α))) (by rw [h1, h2])
  rw [Path.Homotopic.Quotient.refl_trans, h1] at hz
  refine ⟨z, hz.trans ?_⟩
  unfold LiftedSimplex.cone
  abel

/-- The cone map on `0`-chains of the universal cover: the `k`-linear map sending a lifted
point to a lifted path from the base point to it. -/
def liftedCone : MonoidAlgebra k (LiftedSimplex X x₀ (op ⦋0⦌)) →ₗ[k]
    MonoidAlgebra k (LiftedSimplex X x₀ (op ⦋1⦌)) :=
  MonoidAlgebra.mapDomainLinearMap k k LiftedSimplex.coneOf

/-- The cone map on a basis chain. -/
lemma liftedCone_liftedChain (s : LiftedSimplex X x₀ (op ⦋0⦌)) :
    liftedCone k (liftedChain k s) = liftedChain k s.coneOf :=
  MonoidAlgebra.mapDomainLinearMap_single _ _ _

/-- **Every `1`-chain of the universal cover is, up to a boundary, the cone on its boundary.** -/
theorem exists_liftedBoundary_eq_sub_liftedCone
    (z : MonoidAlgebra k (LiftedSimplex X x₀ (op ⦋1⦌))) :
    ∃ w : MonoidAlgebra k (LiftedSimplex X x₀ (op ⦋2⦌)), liftedBoundary k 1 w =
      z - liftedCone k (liftedBoundary k 0 z) := by
  induction z using MonoidAlgebra.induction_linear with
  | zero => exact ⟨0, by simp⟩
  | add x y hx hy =>
    obtain ⟨wx, hwx⟩ := hx
    obtain ⟨wy, hwy⟩ := hy
    refine ⟨wx + wy, ?_⟩
    rw [map_add, hwx, hwy, map_add, map_add]
    abel
  | single s r =>
    obtain ⟨u, v, c, α, rfl⟩ := s.exists_eq_ofPath
    obtain ⟨w, hw⟩ := exists_liftedBoundary_eq_ofPath_sub_cone k c α
    refine ⟨r • w, ?_⟩
    rw [single_eq_smul_liftedChain, map_smul, map_smul, map_smul, hw, liftedBoundary_ofPath,
      map_sub, liftedCone_liftedChain, liftedCone_liftedChain, LiftedSimplex.coneOf_ofPoint,
      LiftedSimplex.coneOf_ofPoint, ← smul_sub]
    congr 1
    abel

/-- **The chains of the universal cover are exact in degree `1`**: a `1`-chain with zero
boundary is a boundary. -/
theorem exists_liftedBoundary_eq_of_liftedBoundary_eq_zero
    (z : MonoidAlgebra k (LiftedSimplex X x₀ (op ⦋1⦌))) (hz : liftedBoundary k 0 z = 0) :
    ∃ w : MonoidAlgebra k (LiftedSimplex X x₀ (op ⦋2⦌)), liftedBoundary k 1 w = z := by
  obtain ⟨w, hw⟩ := exists_liftedBoundary_eq_sub_liftedCone k z
  exact ⟨w, by rw [hw, hz, map_zero, sub_zero]⟩

/-- The augmentation of the `0`-chains of the universal cover: the sum of the coefficients. -/
def liftedAugmentation : MonoidAlgebra k (LiftedSimplex X x₀ (op ⦋0⦌)) →ₗ[k] k :=
  Finsupp.linearCombination k (fun _ => (1 : k)) ∘ₗ
    (MonoidAlgebra.coeffLinearEquiv k).toLinearMap

/-- The augmentation of a chain supported on one lifted point is its coefficient. -/
@[simp]
lemma liftedAugmentation_single (s : LiftedSimplex X x₀ (op ⦋0⦌)) (r : k) :
    liftedAugmentation k (MonoidAlgebra.single s r) = r := by
  simp [liftedAugmentation]

/-- The augmentation vanishes on boundaries. -/
theorem liftedAugmentation_liftedBoundary
    (z : MonoidAlgebra k (LiftedSimplex X x₀ (op ⦋1⦌))) :
    liftedAugmentation k (liftedBoundary k 0 z) = 0 := by
  induction z using MonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy => rw [map_add, map_add, hx, hy, add_zero]
  | single s r =>
    obtain ⟨u, v, c, α, rfl⟩ := s.exists_eq_ofPath
    rw [single_eq_smul_liftedChain, map_smul, map_smul, liftedBoundary_ofPath, map_sub,
      liftedAugmentation_single, liftedAugmentation_single, sub_self, smul_zero]

/-- Every `0`-chain of the universal cover is the boundary of its cone plus its augmentation
times the base point. -/
theorem eq_liftedBoundary_liftedCone_add (z : MonoidAlgebra k (LiftedSimplex X x₀ (op ⦋0⦌))) :
    z = liftedBoundary k 0 (liftedCone k z) + liftedAugmentation k z •
      liftedChain k (LiftedSimplex.ofPoint x₀ (Path.Homotopic.Quotient.refl x₀)) := by
  induction z using MonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy =>
    rw [map_add, map_add, map_add, add_smul]
    nth_rewrite 1 [hx, hy]
    abel
  | single s r =>
    obtain ⟨y, c, rfl⟩ := s.exists_eq_ofPoint
    rw [liftedAugmentation_single]
    nth_rewrite 2 [single_eq_smul_liftedChain]
    rw [map_smul, map_smul, liftedCone_liftedChain, LiftedSimplex.coneOf_ofPoint,
      liftedBoundary_cone, ← smul_add, sub_add_cancel, single_eq_smul_liftedChain]

/-- **The augmented chains of the universal cover are exact in degree `0`**: a `0`-chain whose
coefficients sum to zero is a boundary. -/
theorem exists_liftedBoundary_eq_of_liftedAugmentation_eq_zero
    (z : MonoidAlgebra k (LiftedSimplex X x₀ (op ⦋0⦌))) (hz : liftedAugmentation k z = 0) :
    ∃ w : MonoidAlgebra k (LiftedSimplex X x₀ (op ⦋1⦌)), liftedBoundary k 0 w = z :=
  ⟨liftedCone k z, by
    have h := eq_liftedBoundary_liftedCone_add k z
    rw [hz, zero_smul, add_zero] at h
    exact h.symm⟩

end AlgebraicTopology
