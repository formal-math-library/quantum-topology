import Canon.Models.WeakEquivalence.PathFibration
import Canon.Models.WeakEquivalence.SimplexBoundary
import Mathlib.AlgebraicTopology.SimplicialSet.Boundary
import Mathlib.AlgebraicTopology.SimplicialSet.TopAdj
import Mathlib.Topology.Category.TopCat.Basic

universe u

noncomputable section

open scoped unitInterval Topology
open CategoryTheory Simplicial Opposite

namespace WeakEquivalence

variable {X Y : TopCat.{u}} (f : X ⟶ Y)

/-- The mapping path space of `f` as an object of `TopCat`. -/
abbrev pathSpace : TopCat.{u} := TopCat.of (PathSpace f.hom)

/-- The projection `E_f → Y`. -/
abbrev pathProj : pathSpace f ⟶ Y := TopCat.ofHom (PathSpace.proj f.hom)

/-- A map `Δ[n] ⟶ Sing Z` as a continuous map `Δⁿ → Z`. -/
def toMap {Z : TopCat.{u}} {n : ℕ} (s : (Δ[n] : SSet.{u}) ⟶ TopCat.toSSet.obj Z) :
    C(Simplex n, Z) :=
  Z.toSSetObjEquiv (op ⦋n⦌) (SSet.yonedaEquiv s)

/-- A map `Δ[n] ⟶ Sing Z` is determined by its continuous map `Δⁿ → Z`. -/
theorem toMap_injective {Z : TopCat.{u}} {n : ℕ} :
    Function.Injective (toMap (Z := Z) (n := n)) :=
  (Z.toSSetObjEquiv (op ⦋n⦌)).injective.comp SSet.yonedaEquiv.injective

/-- A continuous map `Δⁿ → Z` as a map `Δ[n] ⟶ Sing Z`. -/
def ofMap {Z : TopCat.{u}} {n : ℕ} (g : C(Simplex n, Z)) :
    (Δ[n] : SSet.{u}) ⟶ TopCat.toSSet.obj Z :=
  SSet.yonedaEquiv.symm ((Z.toSSetObjEquiv (op ⦋n⦌)).symm g)

/-- The continuous map of the map `Δ[n] ⟶ Sing Z` of `g` is `g`. -/
theorem toMap_ofMap {Z : TopCat.{u}} {n : ℕ} (g : C(Simplex n, Z)) : toMap (ofMap g) = g := by
  rw [toMap, ofMap, Equiv.apply_symm_apply, Equiv.apply_symm_apply]

/-- Restricting a map `Δ[n + 1] ⟶ Sing Z` to the `i`-th face restricts its continuous map. -/
theorem toMap_δ_comp {Z : TopCat.{u}} {n : ℕ} (s : (Δ[n + 1] : SSet.{u}) ⟶ TopCat.toSSet.obj Z)
    (i : Fin (n + 2)) (y : Simplex n) : toMap (SSet.stdSimplex.δ i ≫ s) y = toMap s (face i y) := by
  rw [toMap, SSet.stdSimplex.yonedaEquiv_δ_comp, TopCat.toSSetObjEquiv_δ_apply, map_succAbove]
  rfl

/-- Composing a map `Δ[n] ⟶ Sing Z` with `Sing g` composes its continuous map with `g`. -/
theorem toMap_comp_map {Z W : TopCat.{u}} {n : ℕ} (s : (Δ[n] : SSet.{u}) ⟶ TopCat.toSSet.obj Z)
    (g : Z ⟶ W) (y : Simplex n) : toMap (s ≫ TopCat.toSSet.map g) y = g (toMap s y) := by
  rw [toMap, SSet.yonedaEquiv_comp]
  rfl

section Glue

variable {Z : TopCat.{u}} {m : ℕ} (t : (∂Δ[m + 1] : SSet.{u}) ⟶ TopCat.toSSet.obj Z)

/-- The faces of a map `∂Δ[m + 1] ⟶ Sing Z` agree where they meet. -/
theorem toMap_boundary_compat (i j : Fin (m + 2)) (y y' : Simplex m) (e : face i y = face j y') :
    toMap (SSet.boundary.ι i ≫ t) y = toMap (SSet.boundary.ι j ≫ t) y' := by
  have key : ∀ (i j : Fin (m + 2)) (y y' : Simplex m), i < j → face i y = face j y' →
      toMap (SSet.boundary.ι i ≫ t) y = toMap (SSet.boundary.ι j ≫ t) y' := by
    intro i j y y' hij e
    cases m with
    | zero => exact absurd e (face_ne_face_zero hij.ne y y')
    | succ k =>
      obtain ⟨j', rfl⟩ := Fin.exists_succ_eq.2 (Fin.ne_zero_of_lt hij)
      obtain ⟨i', rfl⟩ := Fin.exists_castSucc_eq.2 (Fin.ne_last_of_lt hij)
      have hle : i' ≤ j' := Fin.castSucc_lt_succ_iff.1 hij
      obtain ⟨w, rfl, rfl⟩ := exists_face_face hle e
      rw [← toMap_δ_comp, ← toMap_δ_comp]
      congr 2
      rw [← Category.assoc, ← Category.assoc]
      congr 1
      rw [← cancel_mono (∂Δ[k + 2] : (Δ[k + 2] : SSet.{u}).Subcomplex).ι, Category.assoc,
        Category.assoc, SSet.boundary.ι_ι, SSet.boundary.ι_ι]
      exact (CosimplicialObject.δ_comp_δ SSet.stdSimplex hle).symm
  rcases lt_trichotomy i j with h | h | h
  · exact key i j y y' h e
  · subst h
    rw [face_injective i e]
  · exact (key j i y' y h e.symm).symm

/-- The continuous map on the boundary of `Δᵐ⁺¹` given by a map `∂Δ[m + 1] ⟶ Sing Z`. -/
def boundaryMap : C(simplexBoundary (m + 1), Z) :=
  glue (fun i => toMap (SSet.boundary.ι i ≫ t)) (toMap_boundary_compat t)

/-- On the `i`-th face the map on the boundary is the `i`-th face of `t`. -/
theorem boundaryMap_face (i : Fin (m + 2)) (y : Simplex m) :
    boundaryMap t ⟨face i y, face_mem_boundary i y⟩ = toMap (SSet.boundary.ι i ≫ t) y :=
  glue_face _ _ i y

end Glue

/-- The boundary of `Δ⁰` is empty. -/
theorem isEmpty_simplexBoundary_zero : IsEmpty (simplexBoundary 0) :=
  ⟨fun ⟨x, i, hi⟩ => by
    have h := x.2.2
    have hi0 : i = 0 := Fin.ext (Nat.lt_one_iff.1 i.2)
    rw [Fin.sum_univ_one, ← hi0] at h
    exact zero_ne_one (hi.symm.trans h)⟩

/-- If `f` has the property `HelpHomotopy` for the pairs `(Δⁿ, ∂Δⁿ)`, the singular complex of
`E_f → Y` has the right lifting property against the inclusions `∂Δ[n] ⊆ Δ[n]`. -/
theorem hasLiftingProperty_boundary
    (hf : ∀ n, HelpHomotopy f.hom (Simplex n) (simplexBoundary n)) (n : ℕ) :
    HasLiftingProperty (∂Δ[n] : (Δ[n] : SSet.{u}).Subcomplex).ι
      (TopCat.toSSet.map (pathProj f)) := by
  refine ⟨fun {t b} sq => ⟨?_⟩⟩
  cases n with
  | zero =>
    have := isEmpty_simplexBoundary_zero
    obtain ⟨l, -, hl⟩ := PathSpace.exists_lift f.hom (hf 0)
      ⟨fun z => isEmptyElim z, continuous_of_const fun z => isEmptyElim z⟩ (toMap b)
      fun z => isEmptyElim z
    exact ⟨
      { l := ofMap (Z := pathSpace f) l
        fac_left := SSet.boundary.hom_ext₀
        fac_right := toMap_injective (ContinuousMap.ext fun y => by
          rw [toMap_comp_map, toMap_ofMap]
          exact hl y) }⟩
  | succ m =>
    have hab : ∀ z : simplexBoundary (m + 1),
        PathSpace.proj f.hom (boundaryMap (Z := pathSpace f) t z) = toMap b z := by
      rintro ⟨x, i, hx⟩
      obtain ⟨y, rfl⟩ := exists_face_eq i x hx
      rw [boundaryMap_face]
      have e := toMap_comp_map (SSet.boundary.ι i ≫ t) (pathProj f) y
      rw [Category.assoc, sq.w, ← Category.assoc, SSet.boundary.ι_ι, toMap_δ_comp] at e
      exact e.symm
    obtain ⟨l, hl, hp⟩ := PathSpace.exists_lift f.hom (hf (m + 1))
      (boundaryMap (Z := pathSpace f) t) (toMap b) hab
    exact ⟨
      { l := ofMap (Z := pathSpace f) l
        fac_left := SSet.boundary.hom_ext fun i => toMap_injective (ContinuousMap.ext fun y => by
          rw [← Category.assoc, SSet.boundary.ι_ι, toMap_δ_comp, toMap_ofMap]
          exact (hl ⟨face i y, face_mem_boundary i y⟩).trans (boundaryMap_face t i y))
        fac_right := toMap_injective (ContinuousMap.ext fun y => by
          rw [toMap_comp_map, toMap_ofMap]
          exact hp y) }⟩

end WeakEquivalence
