/-
The vacua of a sphere with one or two marked points.
-/
import Canon.TopologicalTheories.ConformalBlocks.Labels
import Canon.Lemmas.Bordism.MarkedSphere
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.ForgetPoints
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.SlVacua.Pointed
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.SlVacua.PointedPropagation
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.SlVacua.Properties
import Canon.Lemmas.FloerAnalysis.Diag.GeneralPosition.Basic
import Canon.Lemmas.Surface.DiscType
import Canon.Lemmas.Surface.TorusType

/-!
# The vacua of spheres with one or two marked points

On a connected surface of genus zero the vacua of a pointed curve with one marked point form a
line when its weight is zero and vanish otherwise; with two marked points they form a line when
the weights are dual and vanish otherwise.  Further points do not matter, by propagation.

## Main results

* `FarTopology.ConformalBlocks.finrank_vacua_markedSphere_one`: one marked point on the sphere.
* `FarTopology.ConformalBlocks.finrank_vacua_markedSphere_two`: two marked points on the sphere.
-/

noncomputable section

open scoped Manifold ContDiff
open BordismB CFT Function Module
open ModularFunctor (LabelSet)

namespace FarTopology.ConformalBlocks

variable {N : ℕ} (hN : 2 ≤ N) {K : ℕ}

/-- A connected surface of genus zero has no holomorphic one-form but zero. -/
theorem ComplexStructure.holomorphicOneForms_eq_bot_of_isOfType {S : BordismB.ClosedOrientedManifold 2}
    (C : ComplexStructure S) [ConnectedSpace C.Curve] (h : Surface.IsOfType C.Curve 0 0 0) :
    RiemannSurface.holomorphicOneForms C.Curve = ⊥ :=
  Submodule.finrank_eq_zero.1 (FloerAnalysis.Diag.finrank_holomorphicOneForms_of_isOfType h)

variable {S : MarkedSurface} {m : ℕ}

/-- On a connected surface with a marked point the vacua of a pointed curve have the dimension of
those at the marked points alone. -/
theorem finrank_vacua_eq_keepPoints (c : PointedCurve S m) (l : S.points → Weight N K)
    [ConnectedSpace c.complexStructure.Curve] (p : S.points) :
    finrank ℂ (vacua hN c l) = finrank ℂ (vacua hN
      (c.keepPoints ⟨Fin.elim0, fun k => k.elim0⟩ fun x => ⟨Sum.inl p,
        (PreconnectedSpace.connectedComponent_eq_univ (X := c.complexStructure.Curve) x).symm ▸
          Set.mem_univ _⟩) l) :=
  (exists_vacua_equiv_isPropagation hN (c.isExtension_keepPoints _ _) (l := l)).choose.finrank_eq

/-- **One marked point in genus zero.**  The vacua form a line when its weight is zero and vanish
otherwise. -/
theorem finrank_vacua_of_points_unique (c : PointedCurve S m) (l : S.points → Weight N K)
    [ConnectedSpace c.complexStructure.Curve] (h : Surface.IsOfType c.complexStructure.Curve 0 0 0)
    (p : S.points) (hp : ∀ z : S.points, z = p) :
    ((l p).1 = 0 → finrank ℂ (vacua hN c l) = 1) ∧
      ((l p).1 ≠ 0 → finrank ℂ (vacua hN c l) = 0) := by
  rw [finrank_vacua_eq_keepPoints hN c l p]
  generalize hc : c.keepPoints _ _ = c₀
  have : ConnectedSpace c₀.complexStructure.Curve := by subst hc; assumption
  have hX : RiemannSurface.holomorphicOneForms c₀.complexStructure.Curve = ⊥ := by
    subst hc
    exact c.complexStructure.holomorphicOneForms_eq_bot_of_isOfType h
  let : Unique (PointIndex S 0) :=
    { default := Sum.inl p
      uniq := fun
        | Sum.inl z => congrArg Sum.inl (hp z)
        | Sum.inr k => k.elim0 }
  rw [vacua_eq_slVacua hN c₀ l]
  let := Classical.decEq (PointIndex S 0)
  refine ⟨fun h0 => ?_, fun hne => ?_⟩
  · obtain ⟨e, -⟩ := exists_slVacua_equiv_of_unique hN hX c₀.insertion (pointWeight hN l) h0
    rw [e.finrank_eq, finrank_self]
  · rw [slVacua_eq_bot_of_unique hN hX c₀.insertion (pointWeight hN l) hne, finrank_bot]

/-- **Two marked points in genus zero.**  The vacua form a line when the weights are dual and
vanish otherwise. -/
theorem finrank_vacua_of_points_two (c : PointedCurve S m) (l : S.points → Weight N K)
    [ConnectedSpace c.complexStructure.Curve] (h : Surface.IsOfType c.complexStructure.Curve 0 0 0)
    (p q : S.points) (hpq : p ≠ q) (hp : ∀ z : S.points, z = p ∨ z = q) :
    ((l p).1 = dualWeight (l q).1 → finrank ℂ (vacua hN c l) = 1) ∧
      ((l p).1 ≠ dualWeight (l q).1 → finrank ℂ (vacua hN c l) = 0) := by
  rw [finrank_vacua_eq_keepPoints hN c l p]
  generalize hc : c.keepPoints _ _ = c₀
  have : ConnectedSpace c₀.complexStructure.Curve := by subst hc; assumption
  have hX : RiemannSurface.holomorphicOneForms c₀.complexStructure.Curve = ⊥ := by
    subst hc
    exact c.complexStructure.holomorphicOneForms_eq_bot_of_isOfType h
  let f : Option Unit → PointIndex S 0 := fun o => o.elim (Sum.inl p) fun _ => Sum.inl q
  have hf : Bijective f := by
    refine ⟨?_, ?_⟩
    · rintro (_ | _) (_ | _) h' <;> simp_all [f]
    · rintro (z | k)
      · rcases hp z with rfl | rfl
        exacts [⟨none, rfl⟩, ⟨some (), rfl⟩]
      · exact k.elim0
  let e := Equiv.ofBijective f hf
  have : Nonempty (PointIndex S 0) := ⟨Sum.inl p⟩
  let := Classical.decEq (PointIndex S 0)
  rw [vacua_eq_slVacua hN c₀ l]
  obtain ⟨E, -⟩ := exists_slVacua_equiv_reindex hN e c₀.insertion (pointWeight hN l)
  rw [← E.finrank_eq]
  refine ⟨fun heq => ?_, fun hne => ?_⟩
  · obtain ⟨E'⟩ := nonempty_slVacua_equiv_of_two hN hX (c₀.insertion.reindex e)
      (fun k => pointWeight hN l (e k)) heq
    rw [E'.finrank_eq, finrank_self]
  · rw [slVacua_eq_bot_of_two hN hX (c₀.insertion.reindex e)
      (fun k => pointWeight hN l (e k)) hne, finrank_bot]

variable {P : Finset (BordismB.ClosedOrientedManifold.sphere 2).carrier}
  {r : ∀ x : P, Module.RaySpace
    (TangentSpace (𝓡 2) (x : (BordismB.ClosedOrientedManifold.sphere 2).carrier))}

/-- The surface of a pointed curve on a marked sphere has genus zero. -/
theorem isOfType_markedSphere (c : PointedCurve (MarkedSurface.markedSphere P r) m) :
    Surface.IsOfType c.complexStructure.Curve 0 0 0 :=
  Surface.isOfType_of_homeomorph_standard (Homeomorph.setCongr Surface.standard_zero_eq_sphere.symm)

/-- The sphere of a pointed curve on a marked sphere is connected. -/
theorem connectedSpace_markedSphere (c : PointedCurve (MarkedSurface.markedSphere P r) m) :
    ConnectedSpace c.complexStructure.Curve :=
  Subtype.connectedSpace (isConnected_sphere (by simp [← finrank_eq_rank]) _ zero_le_one)

/-- **MF4 for the vacua.**  On the sphere with one marked point the vacua form a line for the
trivial label and vanish for the others. -/
theorem finrank_vacua_markedSphere_one (l : P → LevelLabel hN K) (x : P) (hx : ∀ z : P, z = x)
    (c : PointedCurve (MarkedSurface.markedSphere P r) m) :
    (l x = LabelSet.one → finrank ℂ (vacua hN c fun z => (l z).weight) = 1) ∧
      (l x ≠ LabelSet.one → finrank ℂ (vacua hN c fun z => (l z).weight) = 0) := by
  have := connectedSpace_markedSphere c
  obtain ⟨h1, h0⟩ := finrank_vacua_of_points_unique hN c (fun z => (l z).weight)
    (isOfType_markedSphere c) x hx
  exact ⟨fun h => h1 (congrArg (fun a => a.weight.1) h), fun h => h0 fun he => h (Subtype.ext he)⟩

/-- **MF5 for the vacua.**  On the sphere with two marked points the vacua form a line for dual
labels and vanish otherwise. -/
theorem finrank_vacua_markedSphere_two (l : P → LevelLabel hN K) (x y : P) (hxy : x ≠ y)
    (h : ∀ z : P, z = x ∨ z = y) (c : PointedCurve (MarkedSurface.markedSphere P r) m) :
    (l x = LabelSet.dual (l y) → finrank ℂ (vacua hN c fun z => (l z).weight) = 1) ∧
      (l x ≠ LabelSet.dual (l y) → finrank ℂ (vacua hN c fun z => (l z).weight) = 0) := by
  have := connectedSpace_markedSphere c
  obtain ⟨h1, h0⟩ := finrank_vacua_of_points_two hN c (fun z => (l z).weight)
    (isOfType_markedSphere c) x y hxy h
  exact ⟨fun h => h1 (congrArg (fun a => a.weight.1) h), fun h => h0 fun he => h (Subtype.ext he)⟩

end FarTopology.ConformalBlocks

end
