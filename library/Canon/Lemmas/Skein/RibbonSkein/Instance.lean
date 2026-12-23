/-
Consequences of an instance of the skein relation, and the skein module outside dimension three.
-/
import Canon.Lemmas.Skein.RibbonSkein.Isotopy
import Canon.Lemmas.Skein.RibbonSkein.Space

/-!
# Consequences of an instance of the skein relation

The graphs of an instance of the skein relation have the same points outside the cube, and
inside the cube their points are those drawn by their diagrams.  A manifold that has an oriented
coordinate cube has dimension three; in a manifold of another dimension there is no instance of
the skein relation and every ribbon graph is empty, so the skein module is free of rank one on
the empty graph; so is the skein module of the manifold without points.

## Main results

* `RibbonSkein.IsRelationInstance.support_diff_eq`, `.support_inter_subset`, `.image_subset`.
* `RibbonSkein.IsRelationInstance.finrank_eq`.
* `RibbonSkein.skeinModule.equivOfFinrankNe`: outside dimension three the skein module is `k`.
* `RibbonSkein.skeinModule.equivOfIsEmpty`: the skein module of the manifold without points is
  `k`.
-/

universe v u

open CategoryTheory MonoidalCategory Set RibbonGraphB
open scoped Manifold ContDiff

noncomputable section

namespace RibbonSkein

variable {V : Type u} [Category.{v} V] [MonoidalCategory V] [RightRigidCategory V]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {o : Manifold.Orientation I M}
  {k : Type*} [CommRing k] [BraidedCategory V] [Preadditive V] [Linear k V]
  [MonoidalPreadditive V] [MonoidalLinear k V] {θ : 𝟭 V ≅ 𝟭 V}

namespace IsRelationInstance

variable {n : ℕ} {c : Fin n → k} {T : Fin n → InManifold V o} {β : ℝ × ℝ × ℝ → M}
  {X Y : FreeMonoidalCategory (V × Bool)} {D : Fin n → RibbonDiagramB V X Y}

/-- The twist of an instance of the skein relation is a ribbon structure. -/
theorem isRibbon (h : IsRelationInstance θ o c T β D) : TensorCat.IsRibbon θ :=
  h.1

/-- The cube of an instance of the skein relation is an oriented coordinate cube. -/
theorem isOrientedCube (h : IsRelationInstance θ o c T β D) : IsOrientedCube o β :=
  h.2.1

/-- The evaluations of the diagrams of an instance of the skein relation, with its coefficients,
have the sum zero. -/
theorem sum_smul_eval (h : IsRelationInstance θ o c T β D) :
    ∑ i, c i • RibbonDiagramB.eval θ (D i) = 0 :=
  h.2.2.2.2

/-- A manifold in which there is an instance of the skein relation has dimension three. -/
theorem finrank_eq (h : IsRelationInstance θ o c T β D) : Module.finrank ℝ E = 3 :=
  IsOrientedCube.finrank_eq h.isOrientedCube

/-- The graphs of an instance of the skein relation have the same points outside the cube. -/
theorem support_diff_eq (h : IsRelationInstance θ o c T β D) (i j : Fin n) :
    (T i).support \ β '' Icc 0 1 = (T j).support \ β '' Icc 0 1 := by
  have key : ∀ i j : Fin n, (T i).support \ β '' Icc 0 1 ⊆ (T j).support \ β '' Icc 0 1 := by
    intro i j x hx
    rw [EmbeddedRibbonGraph.support_eq_points] at hx ⊢
    refine ⟨ManifoldFigure.points_part_subset _ (β '' Icc 0 1)ᶜ ?_, hx.2⟩
    rw [← h.2.2.1 i j]
    exact ManifoldFigure.inter_subset_points_part _ _ hx
  exact Subset.antisymm (key i j) (key j i)

/-- Inside the cube, the points of a graph of an instance of the skein relation are images of
points drawn by its diagram. -/
theorem support_inter_subset (h : IsRelationInstance θ o c T β D) (i : Fin n) :
    (T i).support ∩ β '' Icc 0 1 ⊆
      β '' (Prod.fst '' (D i).figure.1 ∪ ⋃ w ∈ (D i).figure.2, range w.1) := by
  intro x hx
  rw [EmbeddedRibbonGraph.support_eq_points] at hx
  rw [← ManifoldFigure.points_image (I := I), ← h.2.2.2.1 i]
  exact ManifoldFigure.inter_subset_points_part _ _ hx

/-- The images of the points drawn by the diagram of a graph of an instance of the skein
relation are points of the graph. -/
theorem image_subset (h : IsRelationInstance θ o c T β D) (i : Fin n) :
    β '' (Prod.fst '' (D i).figure.1 ∪ ⋃ w ∈ (D i).figure.2, range w.1) ⊆ (T i).support := by
  rw [← ManifoldFigure.points_image (I := I), ← h.2.2.2.1 i,
    EmbeddedRibbonGraph.support_eq_points]
  exact ManifoldFigure.points_part_subset _ _

end IsRelationInstance

/-- When `θ` is not a ribbon structure there are no skein relations. -/
theorem relations_eq_empty_of_not_isRibbon (hθ : ¬ TensorCat.IsRibbon θ) :
    relations (k := k) θ o = ∅ := by
  refine eq_empty_of_forall_notMem ?_
  rintro x ⟨n, c, T, β, X, Y, D, h, -⟩
  exact hθ h.isRibbon

namespace skeinModule

open EmbeddedRibbonGraph

/-- When `θ` is not a ribbon structure the skein module is free on the isotopy classes of ribbon
graphs: the quotient map onto it is injective. -/
theorem toSkein_injective_of_not_isRibbon (hθ : ¬ TensorCat.IsRibbon θ) :
    Function.Injective (toSkein k θ o) := by
  intro x y hxy
  have h := toSkein_eq_zero_iff.1 (show toSkein k θ o (x - y) = 0 by rw [map_sub, hxy, sub_self])
  rw [relations_eq_empty_of_not_isRibbon hθ, Submodule.span_empty, Submodule.mem_bot] at h
  exact sub_eq_zero.1 h

omit [BraidedCategory V] [Preadditive V] in
/-- In a manifold whose dimension is not three every ribbon graph is empty. -/
theorem support_eq_empty_of_finrank_ne (h : Module.finrank ℝ E ≠ 3)
    (T : InManifold V o) : T.support = ∅ := by
  by_contra hT
  exact h (InManifold.finrank_eq_three T (nonempty_iff_ne_empty.2 hT))

variable (k θ) in
/-- **Without cubes.**  If a manifold has no oriented coordinate cube and every ribbon graph in
it is empty, its skein module is `k`, the class of every graph corresponding to `1`: there is no
instance of the skein relation, and the only ribbon graph is the empty one. -/
def equivOfSupportEqEmpty (hβ : ∀ β : ℝ × ℝ × ℝ → M, ¬ IsOrientedCube o β)
    (hT : ∀ T : InManifold V o, T.support = ∅) : skeinModule k θ o ≃ₗ[k] k :=
  LinearEquiv.ofLinearMap
    (lift k θ (fun _ : InManifold V o => (1 : k)) (fun _ _ _ => rfl)
      (fun _ _ _ _ _ _ _ hrel => absurd hrel.isOrientedCube (hβ _)))
    ((LinearMap.id : k →ₗ[k] k).smulRight (mk k θ (InManifold.void o : InManifold V o)))
    (by
      refine LinearMap.ext_ring ?_
      simp only [LinearMap.comp_apply, LinearMap.smulRight_apply, LinearMap.id_apply, one_smul,
        lift_mk])
    (hom_ext fun T => by
      simp only [LinearMap.comp_apply, LinearMap.smulRight_apply, LinearMap.id_apply, lift_mk,
        one_smul]
      exact mk_eq_of_isotopic (isotopic_of_support_eq_empty (hT _) (hT _)))

/-- Without cubes and without non-empty graphs, the equivalence of the skein module with `k`
sends the class of every ribbon graph to `1`. -/
theorem equivOfSupportEqEmpty_mk (hβ : ∀ β : ℝ × ℝ × ℝ → M, ¬ IsOrientedCube o β)
    (hT : ∀ T : InManifold V o, T.support = ∅) (T : InManifold V o) :
    equivOfSupportEqEmpty k θ hβ hT (mk k θ T) = 1 :=
  lift_mk (fun _ : InManifold V o => (1 : k)) (fun _ _ _ => rfl)
    (fun _ _ _ _ _ _ _ hrel => absurd hrel.isOrientedCube (hβ _)) T

variable (k θ) in
/-- **Outside dimension three.**  In a manifold whose dimension is not three there are no
oriented coordinate cubes, and the only ribbon graph is the empty one: the skein module is `k`,
the class of every graph corresponding to `1`. -/
def equivOfFinrankNe (h : Module.finrank ℝ E ≠ 3) : skeinModule k θ o ≃ₗ[k] k :=
  equivOfSupportEqEmpty k θ (fun _ hβ => h (IsOrientedCube.finrank_eq hβ))
    (support_eq_empty_of_finrank_ne h)

/-- Outside dimension three the equivalence of the skein module with `k` sends the class of
every ribbon graph to `1`. -/
theorem equivOfFinrankNe_mk (h : Module.finrank ℝ E ≠ 3) (T : InManifold V o) :
    equivOfFinrankNe k θ h (mk k θ T) = 1 :=
  equivOfSupportEqEmpty_mk _ _ T

variable (k θ) in
/-- **The manifold without points.**  Its only ribbon graph is the empty one and it has no
oriented coordinate cube: its skein module is `k`, the class of the empty graph corresponding
to `1`. -/
def equivOfIsEmpty [IsEmpty M] (o : Manifold.Orientation I M) : skeinModule k θ o ≃ₗ[k] k :=
  equivOfSupportEqEmpty k θ (fun β _ => isEmptyElim (β 0)) fun _ => eq_empty_of_isEmpty _

/-- The equivalence with `k` of the skein module of the manifold without points sends the class
of the empty graph to `1`. -/
theorem equivOfIsEmpty_mk [IsEmpty M] (T : InManifold V o) :
    equivOfIsEmpty k θ o (mk k θ T) = 1 :=
  equivOfSupportEqEmpty_mk _ _ T

end skeinModule

end RibbonSkein
