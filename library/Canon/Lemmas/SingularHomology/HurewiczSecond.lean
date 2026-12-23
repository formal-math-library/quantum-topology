/-
The Hurewicz theorem in degree two for spaces without second homology.
-/
import Canon.Lemmas.EilenbergMacLane.Filling
import Canon.Lemmas.FundamentalGroup.Commute
import Canon.Lemmas.HomotopyGroup.Sphere
import Canon.Lemmas.InfinityCat.OperadicNerveCube.SquareFilling
import Canon.Lemmas.SingularHomology.Basic
import Canon.Lemmas.SingularHomology.ChainFunctional
import Canon.Lemmas.Topology.LoopObstruction

/-!
# The Hurewicz theorem in degree two

In a simply connected space `X` whose second integral homology vanishes the second homotopy groups
are trivial, so every map of the two-sphere is null-homotopic.

Choose a path from every point to the base point, and for every curve a continuous family of paths
from its points to the base point that starts and ends with the chosen ones. A singular
tetrahedron joins the points of its edge `[01]` to those of its edge `[23]` by segments. Closed up
with the chosen paths they form a square in the loop space of `X`, and each side of the square
depends on one face of the tetrahedron only. As the fundamental group of the loop space is
commutative, the relation between the sides of these squares says that the classes of the sides
give a cocycle of `X` with values in that group. It vanishes on cycles if `X` has no second
homology, and on a triangle with constant boundary its value is the class of the triangle in the
second homotopy group.

## Main results

* `HomotopyGroup.subsingleton_two_of_homology`: the second homotopy groups are trivial.
* `ContinuousMap.nullhomotopic_of_homology_two`: maps of the two-sphere are null-homotopic.
* `ContinuousMap.exists_extend_of_homology_two`: a map of the boundary of a compact convex body of
  dimension three extends to the body.
-/

open Set
open scoped unitInterval

noncomputable section

universe u

namespace HurewiczSecond

section ClosedClass

variable {Y : Type u} [TopologicalSpace Y] [PathConnectedSpace Y] (y₀ : Y)

/-- The class of a curve closed up by chosen paths from the base point to its ends. -/
def closedClass (b : C(I, Y)) : FundamentalGroup Y y₀ :=
  FundamentalGroup.fromPath
    (((Path.Homotopic.Quotient.mk (PathConnectedSpace.somePath y₀ (b 0))).trans
      (Path.Homotopic.Quotient.mk ⟨b, rfl, rfl⟩)).trans
        (Path.Homotopic.Quotient.mk (PathConnectedSpace.somePath y₀ (b 1))).symm)

/-- The class of a path. -/
theorem closedClass_path {a b : Y} (p : Path a b) :
    closedClass y₀ p.toContinuousMap = FundamentalGroup.fromPath
      (((Path.Homotopic.Quotient.mk (PathConnectedSpace.somePath y₀ a)).trans
        (Path.Homotopic.Quotient.mk p)).trans
          (Path.Homotopic.Quotient.mk (PathConnectedSpace.somePath y₀ b)).symm) := by
  rcases p with ⟨f, rfl, rfl⟩
  rfl

/-- The class of a constant curve is trivial. -/
theorem closedClass_const (y : Y) : closedClass y₀ (.const I y) = 1 := by
  refine (closedClass_path y₀ (Path.refl y)).trans ?_
  rw [Path.Homotopic.Quotient.mk_refl, Path.Homotopic.Quotient.trans_refl,
    Path.Homotopic.Quotient.trans_symm]
  rfl

/-- A loop whose class is trivial is null-homotopic. -/
theorem homotopic_refl_of_closedClass {y : Y} (p : Path y y)
    (h : closedClass y₀ p.toContinuousMap = 1) : p.Homotopic (Path.refl y) := by
  rw [closedClass_path] at h
  rw [← Path.Homotopic.Quotient.eq, Path.Homotopic.Quotient.mk_refl]
  have e : ∀ (A : Path.Homotopic.Quotient y₀ y) (P : Path.Homotopic.Quotient y y),
      (A.trans P).trans A.symm = Path.Homotopic.Quotient.refl y₀ →
        P = Path.Homotopic.Quotient.refl y := by
    intro A P h
    have h' := congrArg (fun z => (A.symm.trans z).trans A) h
    simp only [Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.symm_trans,
      Path.Homotopic.Quotient.trans_refl] at h'
    rwa [← Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.symm_trans,
      Path.Homotopic.Quotient.refl_trans] at h'
  exact e _ _ h

/-- The classes of the sides of a square: the two ways round it agree. -/
theorem closedClass_square (S : C(I × I, Y)) :
    closedClass y₀ (S.comp (.prodMk (.const I 1) (.id I))) *
        closedClass y₀ (S.comp (.prodMk (.id I) (.const I 0))) =
      closedClass y₀ (S.comp (.prodMk (.id I) (.const I 1))) *
        closedClass y₀ (S.comp (.prodMk (.const I 0) (.id I))) := by
  have := Path.simplyConnectedSpace_unitSquare
  let p₁ : Path ((0, 0) : I × I) (1, 0) := ⟨.prodMk (.id I) (.const I 0), rfl, rfl⟩
  let p₂ : Path ((1, 0) : I × I) (1, 1) := ⟨.prodMk (.const I 1) (.id I), rfl, rfl⟩
  let q₁ : Path ((0, 0) : I × I) (0, 1) := ⟨.prodMk (.const I 0) (.id I), rfl, rfl⟩
  let q₂ : Path ((0, 1) : I × I) (1, 1) := ⟨.prodMk (.id I) (.const I 1), rfl, rfl⟩
  have h : (p₁.trans p₂).Homotopic (q₁.trans q₂) := SimplyConnectedSpace.paths_homotopic _ _
  have h' := Path.Homotopic.Quotient.eq.2 (h.map S)
  simp only [Path.map_trans, Path.Homotopic.Quotient.mk_trans] at h'
  have e : ∀ {a b d : Y} (P₁ : Path.Homotopic.Quotient a b) (P₂ : Path.Homotopic.Quotient b d)
      (A : Path.Homotopic.Quotient y₀ a) (B : Path.Homotopic.Quotient y₀ b)
      (D : Path.Homotopic.Quotient y₀ d),
      ((A.trans P₁).trans B.symm).trans ((B.trans P₂).trans D.symm) =
        A.trans ((P₁.trans P₂).trans D.symm) := by
    intro a b d P₁ P₂ A B D
    simp only [Path.Homotopic.Quotient.trans_assoc]
    rw [← Path.Homotopic.Quotient.trans_assoc B.symm B, Path.Homotopic.Quotient.symm_trans,
      Path.Homotopic.Quotient.refl_trans]
  exact (e _ _ _ _ _).trans ((congrArg (fun z => Path.Homotopic.Quotient.trans _
    (Path.Homotopic.Quotient.trans z _)) h').trans (e _ _ _ _ _).symm)

end ClosedClass


section Segments

variable {n m : ℕ}

/-- The point that divides the segment between two points of a standard simplex in a given
ratio. -/
def stdSegment (p q : stdSimplex ℝ (Fin n)) (u : I) : stdSimplex ℝ (Fin n) :=
  ⟨AffineMap.lineMap p.1 q.1 (u : ℝ), (convex_stdSimplex ℝ (Fin n)).lineMap_mem p.2 q.2 u.2⟩

@[simp] theorem stdSegment_zero (p q : stdSimplex ℝ (Fin n)) : stdSegment p q 0 = p :=
  Subtype.ext (by simp [stdSegment])

@[simp] theorem stdSegment_one (p q : stdSimplex ℝ (Fin n)) : stdSegment p q 1 = q :=
  Subtype.ext (by simp [stdSegment])

@[simp] theorem stdSegment_self (p : stdSimplex ℝ (Fin n)) (u : I) : stdSegment p p u = p :=
  Subtype.ext (by simp [stdSegment])

/-- The point of a segment depends continuously on the ends and on the ratio. -/
@[fun_prop] theorem continuous_stdSegment {Z : Type*} [TopologicalSpace Z]
    {p q : Z → stdSimplex ℝ (Fin n)} {u : Z → I} (hp : Continuous p) (hq : Continuous q)
    (hu : Continuous u) : Continuous fun z => stdSegment (p z) (q z) (u z) := by
  refine Continuous.subtype_mk ?_ _
  simp only [AffineMap.lineMap_apply_module]
  fun_prop

/-- The map of standard simplices that a map of the vertices induces. -/
def stdMap (f : Fin m → Fin n) : C(stdSimplex ℝ (Fin m), stdSimplex ℝ (Fin n)) :=
  ⟨stdSimplex.map f, stdSimplex.continuous_map f⟩

/-- The vertices under a map of standard simplices. -/
@[simp] theorem stdMap_vertex (f : Fin m → Fin n) (i : Fin m) :
    stdMap f (stdSimplex.vertex i) = stdSimplex.vertex (f i) :=
  stdSimplex.map_vertex f i

/-- Maps of standard simplices carry segments to segments. -/
@[simp] theorem stdMap_stdSegment (f : Fin m → Fin n) (p q : stdSimplex ℝ (Fin m)) (u : I) :
    stdMap f (stdSegment p q u) = stdSegment (stdMap f p) (stdMap f q) u := by
  refine Subtype.ext ?_
  change FunOnFinite.linearMap ℝ ℝ f (AffineMap.lineMap p.1 q.1 (u : ℝ)) =
    AffineMap.lineMap (FunOnFinite.linearMap ℝ ℝ f p.1) (FunOnFinite.linearMap ℝ ℝ f q.1) (u : ℝ)
  simp only [AffineMap.lineMap_apply_module, map_add, map_smul]

end Segments

section Tethers

variable {X : Type u} [TopologicalSpace X]

/-- Paths from all points to the base point, and for every curve a continuous family of paths from
its points to the base point that starts and ends with the chosen ones. -/
structure Tethers (x₀ : X) where
  /-- The path of a point. -/
  path : ∀ x, Path x x₀
  /-- The paths of the points of a curve, as one map of the square. -/
  family : C(I, X) → C(I × I, X)
  family_start : ∀ e s, family e (s, 0) = e s
  family_end : ∀ e s, family e (s, 1) = x₀
  family_left : ∀ e u, family e (0, u) = path (e 0) u
  family_right : ∀ e u, family e (1, u) = path (e 1) u
  path_base : path x₀ = Path.refl x₀
  family_base : family (.const I x₀) = .const (I × I) x₀

/-- In a simply connected space such paths exist: a square whose sides are given can be filled. -/
theorem nonempty_tethers [SimplyConnectedSpace X] (x₀ : X) : Nonempty (Tethers x₀) := by
  classical
  let g : ∀ x, Path x x₀ := Function.update (fun x => PathConnectedSpace.somePath x x₀) x₀
    (Path.refl x₀)
  have hg : g x₀ = Path.refl x₀ := Function.update_self _ _ _
  have key : ∀ e : C(I, X), ∃ K : C(I × I, X), (∀ s, K (s, 0) = e s) ∧ (∀ s, K (s, 1) = x₀) ∧
      (∀ u, K (0, u) = g (e 0) u) ∧ (∀ u, K (1, u) = g (e 1) u) ∧
        (e = .const I x₀ → K = .const (I × I) x₀) := by
    intro e
    by_cases he : e = .const I x₀
    · subst he
      refine ⟨.const _ x₀, fun s => rfl, fun s => rfl, fun u => ?_, fun u => ?_, fun _ => rfl⟩ <;>
      · change x₀ = g x₀ u
        rw [hg]
        rfl
    · obtain ⟨K, h₁, h₂, h₃, h₄⟩ := FactorizationHomology.Bridge.exists_square
        (bottom := (⟨e, rfl, rfl⟩ : Path (e 0) (e 1))) (right := g (e 1)) (left := g (e 0))
        (top := Path.refl x₀) (SimplyConnectedSpace.paths_homotopic _ _)
      exact ⟨K, h₁, h₄, h₃, h₂, fun h => absurd h he⟩
  choose K h₁ h₂ h₃ h₄ h₅ using key
  exact ⟨⟨g, K, h₁, h₂, h₃, h₄, hg, h₅ _ rfl⟩⟩

variable {x₀ : X} (T : Tethers x₀)

/-- Equal points have equal paths. -/
theorem Tethers.path_congr {x y : X} (h : x = y) (u : I) : T.path x u = T.path y u := by
  subst h; rfl

/-- The path of a point of a curve. -/
def Tethers.at (e : C(I, X)) (s : I) : Path (e s) x₀ where
  toFun u := T.family e (s, u)
  continuous_toFun := by fun_prop
  source' := T.family_start e s
  target' := T.family_end e s

/-- A path between two tethered points, closed up. -/
def closeUp {a b : X} (p : Path a x₀) (m : Path a b) (q : Path b x₀) : Path x₀ x₀ :=
  (p.symm.trans m).trans q

/-- The closed path depends on the values of its three parts only. -/
theorem closeUp_congr {a b a' b' : X} {p : Path a x₀} {m : Path a b} {q : Path b x₀}
    {p' : Path a' x₀} {m' : Path a' b'} {q' : Path b' x₀} (hp : ∀ u, p u = p' u)
    (hm : ∀ u, m u = m' u) (hq : ∀ u, q u = q' u) : closeUp p m q = closeUp p' m' q' := by
  ext u
  simp only [closeUp, Path.trans_apply, Path.symm_apply, Function.comp_apply, hp, hm, hq]

/-- A continuous family of paths gives a continuous family of closed paths. -/
theorem continuous_closeUp {Z : Type*} [TopologicalSpace Z] {a b : Z → X}
    {p : ∀ z, Path (a z) x₀} {m : ∀ z, Path (a z) (b z)} {q : ∀ z, Path (b z) x₀}
    (hp : Continuous ↿p) (hm : Continuous ↿m) (hq : Continuous ↿q) :
    Continuous fun z => closeUp (p z) (m z) (q z) :=
  Path.continuous_uncurry_iff.1 (Path.trans_continuous_family _
    (Path.trans_continuous_family _ (Path.symm_continuous_family _ hp) _ hm) _ hq)

/-- The curve along an edge of a singular simplex. -/
def edge {n : ℕ} (ρ : C(stdSimplex ℝ (Fin n), X)) (i j : Fin n) : C(I, X) where
  toFun s := ρ (stdSegment (stdSimplex.vertex i) (stdSimplex.vertex j) s)

/-- The image of a segment in a singular simplex. -/
def cross {n : ℕ} (ρ : C(stdSimplex ℝ (Fin n), X)) (p q : stdSimplex ℝ (Fin n)) :
    Path (ρ p) (ρ q) where
  toFun u := ρ (stdSegment p q u)
  source' := by simp
  target' := by simp

@[simp] theorem cross_apply {n : ℕ} (ρ : C(stdSimplex ℝ (Fin n), X)) (p q : stdSimplex ℝ (Fin n))
    (u : I) : cross ρ p q u = ρ (stdSegment p q u) := rfl

/-- The loops across a singular tetrahedron between its first and its last edge. -/
def square (ρ : C(stdSimplex ℝ (Fin 4), X)) : C(I × I, Path x₀ x₀) where
  toFun z := closeUp (T.at (edge ρ 0 1) z.1)
    (cross ρ (stdSegment (stdSimplex.vertex 0) (stdSimplex.vertex 1) z.1)
      (stdSegment (stdSimplex.vertex 2) (stdSimplex.vertex 3) z.2)) (T.at (edge ρ 2 3) z.2)
  continuous_toFun := continuous_closeUp
    (show Continuous fun w : (I × I) × I => T.family (edge ρ 0 1) (w.1.1, w.2) by fun_prop)
    (show Continuous fun w : (I × I) × I => ρ (stdSegment
      (stdSegment (stdSimplex.vertex 0) (stdSimplex.vertex 1) w.1.1)
      (stdSegment (stdSimplex.vertex 2) (stdSimplex.vertex 3) w.1.2) w.2) by fun_prop)
    (show Continuous fun w : (I × I) × I => T.family (edge ρ 2 3) (w.1.2, w.2) by fun_prop)

/-- The loops across a singular triangle from its first vertex. -/
def fromVertex (τ : C(stdSimplex ℝ (Fin 3), X)) : C(I, Path x₀ x₀) where
  toFun t := closeUp (T.path (τ (stdSimplex.vertex 0)))
    (cross τ (stdSimplex.vertex 0) (stdSegment (stdSimplex.vertex 1) (stdSimplex.vertex 2) t))
    (T.at (edge τ 1 2) t)
  continuous_toFun := continuous_closeUp
    (show Continuous fun w : I × I => T.path (τ (stdSimplex.vertex 0)) w.2 by fun_prop)
    (show Continuous fun w : I × I => τ (stdSegment (stdSimplex.vertex 0)
      (stdSegment (stdSimplex.vertex 1) (stdSimplex.vertex 2) w.1) w.2) by fun_prop)
    (show Continuous fun w : I × I => T.family (edge τ 1 2) (w.1, w.2) by fun_prop)

/-- The loops across a singular triangle to its last vertex. -/
def toVertex (τ : C(stdSimplex ℝ (Fin 3), X)) : C(I, Path x₀ x₀) where
  toFun s := closeUp (T.at (edge τ 0 1) s)
    (cross τ (stdSegment (stdSimplex.vertex 0) (stdSimplex.vertex 1) s) (stdSimplex.vertex 2))
    (T.path (τ (stdSimplex.vertex 2)))
  continuous_toFun := continuous_closeUp
    (show Continuous fun w : I × I => T.family (edge τ 0 1) (w.1, w.2) by fun_prop)
    (show Continuous fun w : I × I => τ (stdSegment
      (stdSegment (stdSimplex.vertex 0) (stdSimplex.vertex 1) w.1) (stdSimplex.vertex 2) w.2) by
        fun_prop)
    (show Continuous fun w : I × I => T.path (τ (stdSimplex.vertex 2)) w.2 by fun_prop)

@[simp] theorem edge_zero {n : ℕ} (ρ : C(stdSimplex ℝ (Fin n), X)) (i j : Fin n) :
    edge ρ i j 0 = ρ (stdSimplex.vertex i) := by simp [edge]

@[simp] theorem edge_one {n : ℕ} (ρ : C(stdSimplex ℝ (Fin n), X)) (i j : Fin n) :
    edge ρ i j 1 = ρ (stdSimplex.vertex j) := by simp [edge]

/-- The edges of a face are edges of the simplex. -/
theorem edge_comp {n m : ℕ} (ρ : C(stdSimplex ℝ (Fin n), X)) (f : Fin m → Fin n) (i j : Fin m) :
    edge (ρ.comp (stdMap f)) i j = edge ρ (f i) (f j) := by
  ext s
  simp [edge]

/-- One side of the square of a tetrahedron belongs to the face opposite to the first vertex. -/
theorem square_one_left (ρ : C(stdSimplex ℝ (Fin 4), X)) :
    (square T ρ).comp (.prodMk (.const I 1) (.id I)) =
      fromVertex T (ρ.comp (stdMap ![1, 2, 3])) := by
  ext1 t
  refine closeUp_congr (fun u => ?_) (fun u => ?_) fun u => ?_
  · exact (T.family_right _ u).trans (T.path_congr (by simp) u)
  · refine (cross_apply ρ _ _ u).trans (Eq.trans ?_ (cross_apply _ _ _ u).symm)
    simp
  · exact congrArg (fun e => T.family e (t, u)) (edge_comp ρ ![1, 2, 3] 1 2).symm

/-- One side of the square of a tetrahedron belongs to the face opposite to the second vertex. -/
theorem square_zero_left (ρ : C(stdSimplex ℝ (Fin 4), X)) :
    (square T ρ).comp (.prodMk (.const I 0) (.id I)) =
      fromVertex T (ρ.comp (stdMap ![0, 2, 3])) := by
  ext1 t
  refine closeUp_congr (fun u => ?_) (fun u => ?_) fun u => ?_
  · exact (T.family_left _ u).trans (T.path_congr (by simp) u)
  · refine (cross_apply ρ _ _ u).trans (Eq.trans ?_ (cross_apply _ _ _ u).symm)
    simp
  · exact congrArg (fun e => T.family e (t, u)) (edge_comp ρ ![0, 2, 3] 1 2).symm

/-- One side of the square of a tetrahedron belongs to the face opposite to the last vertex. -/
theorem square_zero_right (ρ : C(stdSimplex ℝ (Fin 4), X)) :
    (square T ρ).comp (.prodMk (.id I) (.const I 0)) =
      toVertex T (ρ.comp (stdMap ![0, 1, 2])) := by
  ext1 s
  refine closeUp_congr (fun u => ?_) (fun u => ?_) fun u => ?_
  · exact congrArg (fun e => T.family e (s, u)) (edge_comp ρ ![0, 1, 2] 0 1).symm
  · refine (cross_apply ρ _ _ u).trans (Eq.trans ?_ (cross_apply _ _ _ u).symm)
    simp
  · exact (T.family_left _ u).trans (T.path_congr (by simp) u)

/-- One side of the square of a tetrahedron belongs to the face opposite to the third vertex. -/
theorem square_one_right (ρ : C(stdSimplex ℝ (Fin 4), X)) :
    (square T ρ).comp (.prodMk (.id I) (.const I 1)) =
      toVertex T (ρ.comp (stdMap ![0, 1, 3])) := by
  ext1 s
  refine closeUp_congr (fun u => ?_) (fun u => ?_) fun u => ?_
  · exact congrArg (fun e => T.family e (s, u)) (edge_comp ρ ![0, 1, 3] 0 1).symm
  · refine (cross_apply ρ _ _ u).trans (Eq.trans ?_ (cross_apply _ _ _ u).symm)
    simp
  · exact (T.family_right _ u).trans (T.path_congr (by simp) u)

end Tethers

section Cocycle

variable {X : Type u} [TopologicalSpace X]

/-- Restrictions to faces, one after the other. -/
theorem comp_stdMap_comp {l m n : ℕ} (ρ : C(stdSimplex ℝ (Fin n), X)) (f : Fin m → Fin n)
    (g : Fin l → Fin m) : (ρ.comp (stdMap f)).comp (stdMap g) = ρ.comp (stdMap (f ∘ g)) := by
  ext s
  exact congrArg ρ (stdSimplex.map_comp_apply g f s)

/-- Let two functions on singular triangles satisfy the relation between the sides of the squares of
all tetrahedra. Then one of them is a cocycle after its values on degenerate triangles are
subtracted. -/
theorem sum_faces_eq_zero {M : Type*} [AddCommGroup M] (A B : C(stdSimplex ℝ (Fin 3), X) → M)
    (h : ∀ ρ : C(stdSimplex ℝ (Fin 4), X),
      B (ρ.comp (stdMap ![1, 2, 3])) + A (ρ.comp (stdMap ![0, 1, 2])) =
        A (ρ.comp (stdMap ![0, 1, 3])) + B (ρ.comp (stdMap ![0, 2, 3])))
    (ρ : C(stdSimplex ℝ (Fin 4), X)) :
    ∑ i : Fin 4, (-1 : ℤ) ^ (i : ℕ) • (B (ρ.comp (AlgebraicTopology.stdFace i)) -
      B ((ρ.comp (AlgebraicTopology.stdFace i)).comp (stdMap ![1, 1, 2]))) = 0 := by
  have c : ∀ {g g' : Fin 3 → Fin 4} (f : Fin 3 → Fin 3), g ∘ f = g' →
      (ρ.comp (stdMap g)).comp (stdMap f) = ρ.comp (stdMap g') :=
    fun f h => (comp_stdMap_comp ρ _ f).trans (h ▸ rfl)
  have d : ∀ {g : Fin 4 → Fin 4} (f g' : Fin 3 → Fin 4), g ∘ f = g' →
      (ρ.comp (stdMap g)).comp (stdMap f) = ρ.comp (stdMap g') :=
    fun f g' h => (comp_stdMap_comp ρ _ f).trans (h ▸ rfl)
  have h₁ := h ρ
  have h₂ := h (ρ.comp (stdMap ![0, 1, 1, 2]))
  rw [d ![1, 2, 3] ![1, 1, 2] (by decide), d ![0, 1, 2] ![0, 1, 1] (by decide),
    d ![0, 1, 3] ![0, 1, 2] (by decide), d ![0, 2, 3] ![0, 1, 2] (by decide)] at h₂
  have h₃ := h (ρ.comp (stdMap ![0, 1, 1, 3]))
  rw [d ![1, 2, 3] ![1, 1, 3] (by decide), d ![0, 1, 2] ![0, 1, 1] (by decide),
    d ![0, 1, 3] ![0, 1, 3] (by decide), d ![0, 2, 3] ![0, 1, 3] (by decide)] at h₃
  have f₀ : AlgebraicTopology.stdFace (0 : Fin 4) = stdMap ![1, 2, 3] :=
    congrArg stdMap (show (0 : Fin 4).succAbove = ![1, 2, 3] by decide)
  have f₁ : AlgebraicTopology.stdFace (1 : Fin 4) = stdMap ![0, 2, 3] :=
    congrArg stdMap (show (1 : Fin 4).succAbove = ![0, 2, 3] by decide)
  have f₂ : AlgebraicTopology.stdFace (2 : Fin 4) = stdMap ![0, 1, 3] :=
    congrArg stdMap (show (2 : Fin 4).succAbove = ![0, 1, 3] by decide)
  have f₃ : AlgebraicTopology.stdFace (3 : Fin 4) = stdMap ![0, 1, 2] :=
    congrArg stdMap (show (3 : Fin 4).succAbove = ![0, 1, 2] by decide)
  rw [Fin.sum_univ_four, f₀, f₁, f₂, f₃, c (g' := ![2, 2, 3]) _ (by decide),
    c (g := ![0, 2, 3]) (g' := ![2, 2, 3]) _ (by decide), c (g' := ![1, 1, 3]) _ (by decide),
    c (g' := ![1, 1, 2]) _ (by decide)]
  have h₄ := sub_eq_zero.2 (congrArg₂ (· - ·) (congrArg₂ (· + ·) h₁ h₂) h₃)
  rw [← h₄]
  simp
  abel

/-- If the second homology vanishes, a cocycle has the same value on two singular triangles with
the same sides. -/
theorem eq_of_faces_eq [Subsingleton (((AlgebraicTopology.singularHomologyFunctor
      (ModuleCat.{u} ℤ) 2).obj (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X))]
    {M : Type u} [AddCommGroup M] (w : C(stdSimplex ℝ (Fin 3), X) → M)
    (hw : ∀ ρ : C(stdSimplex ℝ (Fin 4), X),
      ∑ i : Fin 4, (-1 : ℤ) ^ (i : ℕ) • w (ρ.comp (AlgebraicTopology.stdFace i)) = 0)
    {τ κ : C(stdSimplex ℝ (Fin 3), X)} (h : ∀ i : Fin 3,
      τ.comp (AlgebraicTopology.stdFace i) = κ.comp (AlgebraicTopology.stdFace i)) :
    w τ = w κ := by
  obtain ⟨φ, hφ⟩ := AlgebraicTopology.exists_linearMap_simplexChain_of_addCommGroup w
  have hd := AlgebraicTopology.linearMap_ext_simplexChain (X := X) (n := 3)
    (φ := φ ∘ₗ ((((AlgebraicTopology.singularChainComplexFunctor (ModuleCat.{u} ℤ)).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X)).d 3 2).hom) (ψ := 0) fun ρ => by
    rw [LinearMap.comp_apply, AlgebraicTopology.d_simplexChain, map_sum]
    simpa only [map_zsmul, hφ, LinearMap.zero_apply] using hw ρ
  obtain ⟨Φ, hΦ⟩ := AlgebraicTopology.exists_linearMap_homology φ fun c => LinearMap.congr_fun hd c
  obtain ⟨z, hz⟩ := AlgebraicTopology.exists_cycles_of_d_eq_zero (n := 1)
    (AlgebraicTopology.simplexChain τ - AlgebraicTopology.simplexChain κ) (by
      rw [map_sub, AlgebraicTopology.d_simplexChain, AlgebraicTopology.d_simplexChain, sub_eq_zero]
      simp only [h])
  have h₀ := (hΦ z).symm.trans ((congrArg Φ (Subsingleton.elim _ 0)).trans (map_zero Φ))
  rw [hz, map_sub, hφ, hφ] at h₀
  exact sub_eq_zero.1 h₀

end Cocycle

section Triangle

variable {X : Type u} [TopologicalSpace X] {x₀ : X}

/-- A loop of loops that becomes null-homotopic after constant paths are added at the ends is
null-homotopic. -/
theorem homotopic_refl_of_closeUp (p : Path (Path.refl x₀) (Path.refl x₀))
    (F : C(Path x₀ x₀, Path x₀ x₀)) (hF : ∀ m, F m = closeUp (Path.refl x₀) m (Path.refl x₀))
    (h : (p.map F.continuous).Homotopic (Path.refl _)) : p.Homotopic (Path.refl _) := by
  let L : C(Path x₀ x₀, Path x₀ x₀) := HSpace.hmul.comp ((ContinuousMap.const _ HSpace.e).prodMk
    (ContinuousMap.id _))
  let R : C(Path x₀ x₀, Path x₀ x₀) := HSpace.hmul.comp ((ContinuousMap.id _).prodMk
    (ContinuousMap.const _ HSpace.e))
  have hL : L.HomotopicRel (ContinuousMap.id _) {Path.refl x₀} := ⟨HSpace.eHmul⟩
  have hR : R.HomotopicRel (ContinuousMap.id _) {Path.refl x₀} := ⟨HSpace.hmulE⟩
  have hFR : F = R.comp L := by
    ext1 m
    rw [hF, closeUp, Path.refl_symm]
    rfl
  have hid : F.HomotopicRel (ContinuousMap.id _) {Path.refl x₀} := by
    rw [hFR]
    exact (hL.comp_continuousMap R).trans hR
  have he : F (Path.refl x₀) = Path.refl x₀ := hid.fst_eq_snd rfl
  have h₁ := Path.Homotopic.Quotient.map_eq_cast F hid he (Path.Homotopic.Quotient.mk p)
  rw [← Path.Homotopic.Quotient.eq] at h ⊢
  rw [Path.Homotopic.Quotient.mk_map, h₁] at h
  have h₂ := congrArg (fun q => q.cast he.symm he.symm) h
  exact (by simpa using h₂ : Path.Homotopic.Quotient.mk p = _).trans
    (Path.Homotopic.Quotient.refl_cast' he.symm)

/-- A segment between two points of a face lies in the face. -/
theorem stdSegment_apply_eq_zero {n : ℕ} {p q : stdSimplex ℝ (Fin n)} {i : Fin n} (hp : p i = 0)
    (hq : q i = 0) (u : I) : stdSegment p q u i = 0 := by
  change (AffineMap.lineMap p.1 q.1 (u : ℝ) : Fin n → ℝ) i = 0
  have hp' : p.1 i = 0 := hp
  have hq' : q.1 i = 0 := hq
  simp [AffineMap.lineMap_apply_module, hp', hq']

/-- The loop of loops that a singular triangle with constant boundary gives: the segments from the
first vertex to the points of the opposite side. -/
def triangleLoop (τ : C(stdSimplex ℝ (Fin 3), X)) (hτ : ∀ p, (∃ i, p i = 0) → τ p = x₀) :
    Path (Path.refl x₀) (Path.refl x₀) where
  toFun t :=
    { toFun := fun u => τ (stdSegment (stdSimplex.vertex 0)
        (stdSegment (stdSimplex.vertex 1) (stdSimplex.vertex 2) t) u)
      source' := hτ _ ⟨1, by simp⟩
      target' := hτ _ ⟨0, by
        simpa using stdSegment_apply_eq_zero (by simp) (by simp) t⟩ }
  continuous_toFun := Path.continuous_uncurry_iff.1 (show Continuous fun w : I × I =>
    τ (stdSegment (stdSimplex.vertex 0)
      (stdSegment (stdSimplex.vertex 1) (stdSimplex.vertex 2) w.1) w.2) by fun_prop)
  source' := by
    ext u
    exact hτ _ ⟨2, by simpa using stdSegment_apply_eq_zero (by simp) (by simp) u⟩
  target' := by
    ext u
    exact hτ _ ⟨1, by simpa using stdSegment_apply_eq_zero (by simp) (by simp) u⟩

/-- For a triangle with constant boundary the loops from its first vertex are those of
`triangleLoop` up to constant paths at the ends. -/
theorem fromVertex_eq (T : Tethers x₀) (τ : C(stdSimplex ℝ (Fin 3), X))
    (hτ : ∀ p, (∃ i, p i = 0) → τ p = x₀) (t : I) :
    fromVertex T τ t = closeUp (Path.refl x₀) (triangleLoop τ hτ t) (Path.refl x₀) := by
  have h₀ : τ (stdSimplex.vertex 0) = x₀ := hτ _ ⟨1, by simp⟩
  have h₁ : edge τ 1 2 = .const I x₀ := by
    ext s
    exact hτ _ ⟨0, stdSegment_apply_eq_zero (by simp) (by simp) s⟩
  refine closeUp_congr (fun u => ?_) (fun u => rfl) fun u => ?_
  · rw [T.path_congr h₀, T.path_base]
  · change T.family (edge τ 1 2) (t, u) = x₀
    rw [h₁, T.family_base]
    rfl

/-- In a simply connected space without second homology every singular triangle with constant
boundary gives a null-homotopic loop of loops. -/
theorem triangleLoop_homotopic_refl [SimplyConnectedSpace X]
    [Subsingleton (((AlgebraicTopology.singularHomologyFunctor
      (ModuleCat.{u} ℤ) 2).obj (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X))]
    (τ : C(stdSimplex ℝ (Fin 3), X)) (hτ : ∀ p, (∃ i, p i = 0) → τ p = x₀) :
    (triangleLoop τ hτ).Homotopic (Path.refl _) := by
  obtain ⟨T⟩ := nonempty_tethers x₀
  have : PathConnectedSpace (Path x₀ x₀) := ⟨⟨Path.refl x₀⟩, BipartiteRealization.joined_loops⟩
  let _ : CommGroup (FundamentalGroup (Path x₀ x₀) (Path.refl x₀)) :=
    { (inferInstance : Group (FundamentalGroup (Path x₀ x₀) (Path.refl x₀))) with
      mul_comm := fun p q =>
        Path.Homotopic.Quotient.trans_comm_of_hSpace (Y := Path x₀ x₀) q p }
  let A : C(stdSimplex ℝ (Fin 3), X) → Additive (FundamentalGroup (Path x₀ x₀) (Path.refl x₀)) :=
    fun τ => .ofMul (closedClass _ (toVertex T τ))
  let B : C(stdSimplex ℝ (Fin 3), X) → Additive (FundamentalGroup (Path x₀ x₀) (Path.refl x₀)) :=
    fun τ => .ofMul (closedClass _ (fromVertex T τ))
  have rel : ∀ ρ : C(stdSimplex ℝ (Fin 4), X),
      B (ρ.comp (stdMap ![1, 2, 3])) + A (ρ.comp (stdMap ![0, 1, 2])) =
        A (ρ.comp (stdMap ![0, 1, 3])) + B (ρ.comp (stdMap ![0, 2, 3])) := fun ρ => by
    have h := closedClass_square (Path.refl x₀) (square T ρ)
    rw [square_one_left, square_zero_left, square_zero_right, square_one_right] at h
    exact h
  have hκ : ∀ p : stdSimplex ℝ (Fin 3), (∃ i, p i = 0) →
    ContinuousMap.const (stdSimplex ℝ (Fin 3)) x₀ p = x₀ := fun _ _ => rfl
  have hw := eq_of_faces_eq (fun τ => B τ - B (τ.comp (stdMap ![1, 1, 2])))
    (sum_faces_eq_zero A B rel) (τ := τ) (κ := .const _ x₀) fun i => by
      ext p
      exact hτ _ ⟨i, AlgebraicTopology.stdFace_apply_self i p⟩
  have h₁ : τ.comp (stdMap ![1, 1, 2]) = .const _ x₀ := by
    have e : (0 : Fin 3).succAbove ∘ ![0, 0, 1] = ![1, 1, 2] := by decide
    rw [← e, ← comp_stdMap_comp]
    ext p
    exact hτ _ ⟨0, AlgebraicTopology.stdFace_apply_self 0 _⟩
  have hB : B τ = B (.const _ x₀) := by
    simpa only [h₁, ContinuousMap.const_comp, sub_self, sub_eq_zero] using hw
  have hc : fromVertex T (.const _ x₀) = .const I (Path.refl x₀) := by
    ext1 t
    rw [fromVertex_eq T _ hκ t]
    ext u
    simp [closeUp, triangleLoop, Path.trans_apply]
  have h₂ : closedClass (Path.refl x₀) (fromVertex T τ) = 1 :=
    (show _ = closedClass (Path.refl x₀) (fromVertex T (.const _ x₀)) from hB).trans
      (by rw [hc, closedClass_const])
  let F : C(Path x₀ x₀, Path x₀ x₀) := ⟨fun m => closeUp (Path.refl x₀) m (Path.refl x₀),
    continuous_closeUp (by fun_prop) (by fun_prop) (by fun_prop)⟩
  refine homotopic_refl_of_closeUp _ F (fun m => rfl)
    (homotopic_refl_of_closedClass (Path.refl x₀) _ (Eq.trans (congrArg _ ?_) h₂))
  ext1 t
  exact (fromVertex_eq T τ hτ t).symm

end Triangle

section Collapse

/-- The square, folded onto the triangle. -/
def fold : C(I × I, stdSimplex ℝ (Fin 3)) where
  toFun z := stdSegment (stdSimplex.vertex 0)
    (stdSegment (stdSimplex.vertex 1) (stdSimplex.vertex 2) z.1) z.2

/-- The first coordinate of a point of the folded square. -/
theorem fold_zero (z : I × I) : fold z 0 = 1 - z.2 := by
  change (AffineMap.lineMap _ (AffineMap.lineMap _ _ (z.1 : ℝ)) (z.2 : ℝ) : Fin 3 → ℝ) 0 = _
  simp [AffineMap.lineMap_apply_module]

/-- The second coordinate of a point of the folded square. -/
theorem fold_one (z : I × I) : fold z 1 = z.2 * (1 - z.1) := by
  change (AffineMap.lineMap _ (AffineMap.lineMap _ _ (z.1 : ℝ)) (z.2 : ℝ) : Fin 3 → ℝ) 1 = _
  simp [AffineMap.lineMap_apply_module]

/-- The third coordinate of a point of the folded square. -/
theorem fold_two (z : I × I) : fold z 2 = z.2 * z.1 := by
  change (AffineMap.lineMap _ (AffineMap.lineMap _ _ (z.1 : ℝ)) (z.2 : ℝ) : Fin 3 → ℝ) 2 = _
  simp [AffineMap.lineMap_apply_module]

/-- The square covers the triangle. -/
theorem fold_surjective : Function.Surjective fold := by
  intro p
  have hs := stdSimplex.sum_eq_one p
  rw [Fin.sum_univ_three] at hs
  have h₀ := stdSimplex.zero_le p 0
  have h₁ := stdSimplex.zero_le p 1
  have h₂ := stdSimplex.zero_le p 2
  rcases (add_nonneg h₁ h₂).eq_or_lt with h | h
  · refine ⟨(0, 0), stdSimplex.ext (funext fun i => ?_)⟩
    fin_cases i
    · simp [fold_zero]; linarith
    · simp [fold_one]; linarith
    · simp [fold_two]; linarith
  · refine ⟨(⟨p 2 / (p 1 + p 2), by positivity, (div_le_one h).2 (by linarith)⟩,
      ⟨p 1 + p 2, h.le, by linarith⟩), stdSimplex.ext (funext fun i => ?_)⟩
    fin_cases i
    · simp [fold_zero]; linarith
    · simp [fold_one]; field_simp; ring
    · simp [fold_two]; field_simp

/-- The square is folded along one side only. -/
theorem eq_or_of_fold_eq {z z' : I × I} (h : fold z = fold z') : z = z' ∨ z.2 = 0 ∧ z'.2 = 0 := by
  have h₀ : z.2 = z'.2 := by
    have := congrArg (fun p : stdSimplex ℝ (Fin 3) => p 0) h
    simp only [fold_zero] at this
    exact Subtype.ext (by linarith)
  by_cases hz : z.2 = 0
  · exact Or.inr ⟨hz, h₀ ▸ hz⟩
  · refine Or.inl (Prod.ext ?_ h₀)
    have := congrArg (fun p : stdSimplex ℝ (Fin 3) => p 2) h
    simp only [fold_two, ← h₀] at this
    exact Subtype.ext (mul_left_cancel₀ (fun e => hz (Subtype.ext e)) this)

/-- Maps of the square that are constant on the folded side are maps of the triangle. -/
theorem isQuotientMap_fold : Topology.IsQuotientMap fold :=
  fold.continuous.isClosedMap.isQuotientMap fold.continuous fold_surjective

end Collapse

end HurewiczSecond

/-- **Hurewicz theorem in degree two.** In a simply connected space without second homology the
second homotopy groups are trivial. -/
theorem HomotopyGroup.subsingleton_two_of_homology {X : Type u} [TopologicalSpace X]
    [SimplyConnectedSpace X] {B₀ : ModuleCat.{u} ℤ} (ψ : B₀ ≃ₗ[ℤ] ℤ)
    (h : Subsingleton (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{u} ℤ) 2).obj
      B₀).obj (TopCat.of X))) (x₀ : X) : Subsingleton (HomotopyGroup (Fin 2) X x₀) := by
  have := (AlgebraicTopology.singularHomologyLinearEquivOfCoefficients
    (A := ModuleCat.of ℤ (ULift.{u} ℤ)) (ULift.moduleEquiv.trans ψ.symm) 2 X).toEquiv.subsingleton
  rw [HomotopyGroup.subsingleton_iff]
  intro g
  let g' : C(I × I, X) := ⟨fun z => g ![z.1, z.2], g.1.continuous.comp (by fun_prop)⟩
  have hb : ∀ z : I × I, (z.1 = 0 ∨ z.1 = 1 ∨ z.2 = 0 ∨ z.2 = 1) → g' z = x₀ := by
    rintro z (h | h | h | h)
    · exact g.2 _ ⟨0, Or.inl h⟩
    · exact g.2 _ ⟨0, Or.inr h⟩
    · exact g.2 _ ⟨1, Or.inl h⟩
    · exact g.2 _ ⟨1, Or.inr h⟩
  have hf : Function.FactorsThrough g' HurewiczSecond.fold := by
    intro z z' h
    rcases HurewiczSecond.eq_or_of_fold_eq h with rfl | ⟨h₁, h₂⟩
    · rfl
    · rw [hb z (by simp [h₁]), hb z' (by simp [h₂])]
  let τ := HurewiczSecond.isQuotientMap_fold.lift g' hf
  have hτ' : ∀ z, τ (HurewiczSecond.fold z) = g' z :=
    fun z => DFunLike.congr_fun (HurewiczSecond.isQuotientMap_fold.lift_comp g' hf) z
  have hτ : ∀ p, (∃ i, p i = 0) → τ p = x₀ := by
    rintro p ⟨i, hi⟩
    obtain ⟨z, rfl⟩ := HurewiczSecond.fold_surjective p
    rw [hτ']
    refine hb z ?_
    fin_cases i
    · exact Or.inr (Or.inr (Or.inr (Subtype.ext
        (sub_eq_zero.1 ((HurewiczSecond.fold_zero z).symm.trans hi)).symm)))
    · rcases mul_eq_zero.1 ((HurewiczSecond.fold_one z).symm.trans hi) with h | h
      · exact Or.inr (Or.inr (Or.inl (Subtype.ext h)))
      · exact Or.inr (Or.inl (Subtype.ext (sub_eq_zero.1 h).symm))
    · rcases mul_eq_zero.1 ((HurewiczSecond.fold_two z).symm.trans hi) with h | h
      · exact Or.inr (Or.inr (Or.inl (Subtype.ext h)))
      · exact Or.inl (Subtype.ext h)
  obtain ⟨H⟩ := HurewiczSecond.triangleLoop_homotopic_refl τ hτ
  have hH : Continuous fun w : (I × I) × I => H w.1 w.2 :=
    Path.continuous_uncurry_iff.2 H.continuous
  have h₀ : ∀ y : Fin 2 → I, H (0, y 0) (y 1) = g y := fun y => by
    rw [H.apply_zero]
    refine (hτ' (y 0, y 1)).trans (congrArg g (funext fun i => ?_))
    fin_cases i <;> rfl
  refine ⟨⟨⟨⟨fun w => H (w.1, w.2 0) (w.2 1), hH.comp (show Continuous
    fun w : I × (Fin 2 → I) => ((w.1, w.2 0), w.2 1) by fun_prop)⟩, h₀, fun y => ?_⟩, ?_⟩⟩
  · exact DFunLike.congr_fun (H.apply_one (y 0)) (y 1)
  · rintro s y ⟨i, hi⟩
    refine Eq.trans ?_ (g.2 y ⟨i, hi⟩).symm
    change H (s, y 0) (y 1) = x₀
    fin_cases i
    · rcases hi with hi | hi
      · exact (congrArg (fun t => H (s, t) (y 1)) hi).trans
          (DFunLike.congr_fun (H.source s) (y 1))
      · exact (congrArg (fun t => H (s, t) (y 1)) hi).trans
          (DFunLike.congr_fun (H.target s) (y 1))
    · rcases hi with hi | hi
      · exact (congrArg (H (s, y 0)) hi).trans (H (s, y 0)).source
      · exact (congrArg (H (s, y 0)) hi).trans (H (s, y 0)).target

/-- In a simply connected space without second homology every map of the two-sphere is
null-homotopic. -/
theorem ContinuousMap.nullhomotopic_of_homology_two {X : Type u} [TopologicalSpace X]
    [SimplyConnectedSpace X] {B₀ : ModuleCat.{u} ℤ} (ψ : B₀ ≃ₗ[ℤ] ℤ)
    (h : Subsingleton (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{u} ℤ) 2).obj
      B₀).obj (TopCat.of X))) (f : C(Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, X)) :
    f.Nullhomotopic := by
  by_contra hf
  exact EuclideanSpace.not_subsingleton_homotopyGroup_of_not_nullhomotopic two_pos f hf
    (HomotopyGroup.subsingleton_two_of_homology ψ h _)

/-- In a simply connected space without second homology every map of the boundary of a compact
convex body of dimension three extends to the body. -/
theorem ContinuousMap.exists_extend_of_homology_two {X : Type u} [TopologicalSpace X]
    [SimplyConnectedSpace X] {B₀ : ModuleCat.{u} ℤ} (ψ : B₀ ≃ₗ[ℤ] ℤ)
    (h : Subsingleton (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{u} ℤ) 2).obj
      B₀).obj (TopCat.of X))) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (hE : Module.finrank ℝ E = 3) {K : Set E} (hc : Convex ℝ K)
    (hK : IsCompact K) (hne : (interior K).Nonempty) (f : C(frontier K, X)) :
    ∃ g : C(K, X), ∀ x : frontier K, g ⟨x, hK.isClosed.frontier_subset x.2⟩ = f x := by
  obtain ⟨g, hg⟩ := ContinuousMap.exists_extend_of_convex_body two_pos hE
    (HomotopyGroup.subsingleton_two_of_homology ψ h) hc hK hne (Homeomorph.refl K)
    {y | (y : E) ∈ frontier K} (fun _ => Iff.rfl)
    ⟨fun y => f ⟨y.1, y.2⟩, f.continuous.comp (by fun_prop)⟩
  exact ⟨g, fun x => hg ⟨⟨x, hK.isClosed.frontier_subset x.2⟩, x.2⟩⟩
