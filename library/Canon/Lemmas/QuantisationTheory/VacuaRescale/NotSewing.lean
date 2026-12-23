/-
Rescaling by the number of components is not sewing.
-/
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Factorisation.Uniqueness
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Glueing.VacuaFunctor
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.PlumbedTorus.Curves
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.StandardSpheres.Glueing
import Canon.Lemmas.QuantisationTheory.ConformalBlocks.SewnScalars
import Canon.Lemmas.QuantisationTheory.VacuaRescale.Morphisms
import Canon.Lemmas.Topology.SumComponentCount

/-!
# Rescaled identifications do not sew

Sewing fixes the ratio of two rescaled identifications on a surface and on the surface glued from
it, up to one scalar for each label.  A sphere glued to a torus keeps the number of components,
two spheres glued to a sphere lose one, and at level zero there is one label: so sewing is a
condition independent of morphisms and disjoint unions.

## Main results

* `QuantisationTheory.VacuaRescale.not_isSewing_rescale`: the rescaled identification does not sew.
* `QuantisationTheory.VacuaRescale.exists_not_isVacuaIdentification`: an identification keeping
  morphisms and disjoint unions which is not the one of the vacua.
-/

noncomputable section

open scoped TensorProduct Manifold Topology
open BordismB BordismB.SphereTorus BordismB.MarkedSurface CFT ModularFunctor
  FarTopology.ConformalBlocks

namespace QuantisationTheory.VacuaRescale

variable {N : ℕ} {hN : 2 ≤ N} {K : ℕ}

/-- At a glueing near which a section other than zero is sewn before and after rescaling, the
ratio of the sewing elements is the ratio of the scalars. -/
theorem mul_componentScalar_eq {S S' : MarkedSurface} {p q : S.points}
    {g : Module.RaySpace (TangentSpace (𝓡 2) (p : S.surface.carrier)) →
      Module.RaySpace (TangentSpace (𝓡 2) (q : S.surface.carrier))} {m : ℕ}
    {V : BordismB.ModularFunctor (LevelLabel hN K)}
    {e : SectionIdentification V} {γ γ' : SewingFamily hN K} {r : ℂ}
    (hr : ∀ a d, γ' a d = r • γ a d) (G : S.Glueing p q g S') {c : PointedCurve S m}
    (hc : c.IsAdapted g)
    (hp : ∀ x, ∃ k, c.point (Sum.inr k) ∈ connectedComponent (α := S.surface.carrier) x)
    {l : S'.points → LevelLabel hN K} {x : V.obj (MarkedSurface.Labeled.mk S' l)} (hx : x ≠ 0)
    (H : IsSewnNear G γ c (fun i : Σ l, V.obj (MarkedSurface.Labeled.mk S' l) => i.1)
      (fun i => (e _ i.2).1) fun i μ => (e _ (V.glueIso G i.1 i.2 μ)).1)
    (H' : IsSewnNear G γ' c (fun i : Σ l, V.obj (MarkedSurface.Labeled.mk S' l) => i.1)
      (fun i => (rescale e _ i.2).1)
        fun i μ => (rescale e _ (V.glueIso G i.1 i.2 μ)).1) :
    r * componentScalar S = componentScalar S' :=
  SewnScalars.mul_scalar_eq componentScalar hr hc hp hx H H'

/-- For `sl(2)` at level zero there is one label. -/
theorem subsingleton_levelLabel : Subsingleton (LevelLabel (le_rfl : 2 ≤ 2) 0) := by
  refine ⟨fun a b => ?_⟩
  have key : ∀ a : LevelLabel (le_rfl : 2 ≤ 2) 0, ∀ i, a.weight.1 i = 0 := fun a i => by
    have h0 := a.nonneg_and_sum_le.1 i
    have h1 : a.weight.1 i ≤ ((0 : ℕ) : ℤ) := (Finset.single_le_sum
      (fun j _ => a.nonneg_and_sum_le.1 j) (Finset.mem_univ i)).trans a.nonneg_and_sum_le.2
    omega
  exact Subtype.ext (funext fun i => (key a i).trans (key b i).symm)

/-- The torus without marked points has a space other than zero. -/
theorem nontrivial_obj_torus (V : BordismB.ModularFunctor (LevelLabel hN K))
    (r' : Manifold.FlatTorus 2 → Module.RaySpace (EuclideanSpace ℝ (Fin 2)))
    (l : (markedTorusWith ∅ r').points → LevelLabel hN K) :
    Nontrivial (V.obj (MarkedSurface.Labeled.mk (markedTorusWith ∅ r') l)) := by
  let r : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 →
    Module.RaySpace (EuclideanSpace ℝ (Fin 2)) := fun _ => planeRay 0
  let G := FarTopology.PlumbedTorus.glueing r r'
  have hne : northPoint 0 ∅ r ≠ southPoint 0 ∅ r := fun h =>
    north_ne_south (congrArg Subtype.val h)
  have hall : ∀ z : (markedPoleSphere 0 ∅ r).points,
      z = northPoint 0 ∅ r ∨ z = southPoint 0 ∅ r := fun z => by
    rcases (mem_points_markedPoleSphere 0 ∅ r).1 z.2 with hz | hz
    · exact (mem_poles.1 hz).imp Subtype.ext Subtype.ext
    · exact absurd hz (Finset.notMem_empty _)
  have h : Module.finrank ℂ
      (V.obj (MarkedSurface.Labeled.mk (markedPoleSphere 0 ∅ r) (G.label l LabelSet.one))) = 1 :=
    (V.finrank_sphere_two _ _ (G.label l LabelSet.one) _ _ hne hall).1
      (by rw [G.label_left, G.label_right, LabelSet.dual_dual])
  have := Module.nontrivial_of_finrank_eq_succ (n := 0) h
  obtain ⟨y, hy⟩ := exists_ne (0 : V.obj
    (MarkedSurface.Labeled.mk (markedPoleSphere 0 ∅ r) (G.label l LabelSet.one)))
  classical
  refine ⟨⟨(V.glueIso G l).symm (DirectSum.lof ℂ _ _ LabelSet.one y), 0, fun h0 => hy ?_⟩⟩
  have h1 := congrArg (fun z => V.glueIso G l z LabelSet.one) h0
  simpa [DirectSum.lof_eq_of] using h1

/-- **The rescaled identification does not sew**: one family of sewing elements serves the glueing
of a sphere to a torus and that of two spheres to a sphere. -/
theorem not_isSewing_rescale
    {V : BordismB.ModularFunctor (LevelLabel (le_rfl : 2 ≤ 2) 0)} {e : SectionIdentification V}
    (H : IsSewing V e) : ¬ IsSewing V (rescale e) := by
  rintro ⟨γ', hγ', H'⟩
  obtain ⟨γ, hγ, H⟩ := H
  have := subsingleton_levelLabel
  obtain ⟨r, -, hr₀⟩ := (hγ LabelSet.one).exists_eq_smul (hγ' LabelSet.one)
  have hr : ∀ a d, γ' a d = r • γ a d := fun a => by
    obtain rfl : a = LabelSet.one := Subsingleton.elim _ _
    exact hr₀
  -- the sphere glued to the torus
  let ρ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 →
    Module.RaySpace (EuclideanSpace ℝ (Fin 2)) := fun _ => planeRay 0
  let ρ' : Manifold.FlatTorus 2 → Module.RaySpace (EuclideanSpace ℝ (Fin 2)) := fun _ => planeRay 0
  let l : (markedTorusWith ∅ ρ').points → LevelLabel (le_rfl : 2 ≤ 2) 0 := fun _ => LabelSet.one
  have := nontrivial_obj_torus V ρ' l
  obtain ⟨x, hx⟩ := exists_ne (0 : V.obj (MarkedSurface.Labeled.mk (markedTorusWith ∅ ρ') l))
  let G₁ := FarTopology.PlumbedTorus.glueing ρ ρ'
  obtain ⟨m₁, c₁, hc₁, hp₁⟩ := PointedCurve.exists_isAdapted G₁
  have h₁ := mul_componentScalar_eq hr G₁ hc₁ hp₁ hx
    (H _ _ _ _ _ _ m₁ c₁ hc₁) (H' _ _ _ _ _ _ m₁ c₁ hc₁)
  -- two spheres glued to a sphere
  let a := MarkedSurface.standardNumbering 2 0
  obtain ⟨g₂, hg₂⟩ := StandardSpheres.exists_isGlueingMap_pair (MarkedSurface.standardPoints 2)
    (MarkedSurface.standardPoints 2) (MarkedSurface.standardRay 2) (MarkedSurface.standardRay 2) a a
  obtain ⟨G, -⟩ := StandardSpheres.exists_glueing_standardSphere_concat (m := 1) (n := 1) 0 0 g₂ hg₂
  let l₂ : MarkedSurface.standardPoints 2 → LevelLabel (le_rfl : 2 ≤ 2) 0 := fun _ => LabelSet.one
  have : Nontrivial (V.obj (MarkedSurface.Labeled.mk
      (MarkedSurface.markedSphere (MarkedSurface.standardPoints 2) (MarkedSurface.standardRay 2))
      l₂)) :=
    Module.nontrivial_of_finrank_eq_succ (R := ℂ) (n := 0)
      ((V.finrank_sphere_two (MarkedSurface.standardPoints 2) (MarkedSurface.standardRay 2) l₂
        (MarkedSurface.standardNumbering 2 0) (MarkedSurface.standardNumbering 2 1)
        ((MarkedSurface.standardNumbering 2).injective.ne (by decide)) fun z => by
          obtain ⟨j, rfl⟩ := (MarkedSurface.standardNumbering 2).surjective z
          fin_cases j <;> simp).1 (Subsingleton.elim _ _))
  obtain ⟨y, hy⟩ := exists_ne (0 : V.obj (MarkedSurface.Labeled.mk
    (MarkedSurface.markedSphere (MarkedSurface.standardPoints 2) (MarkedSurface.standardRay 2)) l₂))
  obtain ⟨m₂, c₂, hc₂, hp₂⟩ := PointedCurve.exists_isAdapted G
  have h₂ := mul_componentScalar_eq hr G hc₂ hp₂ hy
    (H _ _ _ _ _ _ m₂ c₂ hc₂) (H' _ _ _ _ _ _ m₂ c₂ hc₂)
  -- the components
  have : ConnectedSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    Subtype.connectedSpace (isConnected_sphere
      (by rw [rank_eq_card_basis (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis]; norm_num) _
      zero_le_one)
  have hS : Nat.card (ConnectedComponents (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)) = 1 :=
    _root_.card_connectedComponents_eq_one
  have : ConnectedSpace (Manifold.FlatTorus 2) :=
    inferInstanceAs (ConnectedSpace (UnitAddTorus (Fin 2)))
  have e₁ : componentScalar (markedPoleSphere 0 ∅ ρ) = Units.mk0 2 two_ne_zero :=
    (congrArg (Units.mk0 (2 : ℂ) two_ne_zero ^ ·) hS).trans (pow_one _)
  have e₂ : componentScalar (markedTorusWith ∅ ρ') = Units.mk0 2 two_ne_zero :=
    (congrArg (Units.mk0 (2 : ℂ) two_ne_zero ^ ·) (_root_.card_connectedComponents_eq_one
      (X := Manifold.FlatTorus 2))).trans (pow_one _)
  have e₄ : componentScalar (MarkedSurface.standardSphere 2) = Units.mk0 2 two_ne_zero :=
    (congrArg (Units.mk0 (2 : ℂ) two_ne_zero ^ ·) hS).trans (pow_one _)
  have e₃ : componentScalar ((MarkedSurface.standardSphere 2).union
      (MarkedSurface.standardSphere 2)) = Units.mk0 2 two_ne_zero * Units.mk0 2 two_ne_zero := by
    rw [componentScalar_union, e₄]
  change r * ((componentScalar (markedPoleSphere 0 ∅ ρ) : ℂˣ) : ℂ) =
    ((componentScalar (markedTorusWith ∅ ρ') : ℂˣ) : ℂ) at h₁
  change r * ((componentScalar ((MarkedSurface.standardSphere 2).union
      (MarkedSurface.standardSphere 2)) : ℂˣ) : ℂ) =
    ((componentScalar (MarkedSurface.standardSphere 2) : ℂˣ) : ℂ) at h₂
  rw [e₁, e₂, Units.val_mk0] at h₁
  rw [e₃, e₄, Units.val_mul, Units.val_mk0] at h₂
  have : r = 1 := mul_right_cancel₀ two_ne_zero (h₁.trans (one_mul _).symm)
  subst this
  norm_num at h₂

/-- **Morphisms and disjoint unions do not give sewing**: some identification is compatible with
both and is no identification with the vacua, its sections being multiples of those of one which
is. -/
theorem exists_not_isVacuaIdentification :
    ∃ (V : BordismB.ModularFunctor (LevelLabel (le_rfl : 2 ≤ 2) 0)) (e : SectionIdentification V),
      (∀ (X Y : MarkedSurface.Labeled (LevelLabel (le_rfl : 2 ≤ 2) 0)) (f : X ⟶ Y) (x : V.obj X),
        IsSectionImage f (e X x) (e Y (V.map f x))) ∧
      (∀ (X Y : MarkedSurface.Labeled (LevelLabel (le_rfl : 2 ≤ 2) 0)) (x : V.obj X) (y : V.obj Y),
        IsSectionProduct (e X x) (e Y y) (e (X.sum Y) ((V.unionIso X Y).symm (x ⊗ₜ[ℂ] y)))) ∧
      ¬ IsSewing V e ∧ ¬ IsVacuaIdentification V e :=
  let ⟨V, e, he⟩ := exists_isVacuaIdentification_level (le_rfl : 2 ≤ 2) 0
  ⟨V, rescale e, isSectionImage_rescale he, isSectionProduct_rescale he,
    not_isSewing_rescale he.2.2, fun h => not_isSewing_rescale he.2.2 h.2.2⟩

end QuantisationTheory.VacuaRescale

end
