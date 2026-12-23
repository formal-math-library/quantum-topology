/-
Sewing sees the scalars of surfaces without marked points.
-/
import Canon.Lemmas.QuantisationTheory.ConformalBlocks.SewnScalars
import Canon.Lemmas.QuantisationTheory.VacuaRescale.NotSewing

/-!
# An identification doubled on surfaces without marked points

Such an identification is not sewing: a sphere glued to a torus asks the elements to be doubled,
two spheres glued to a sphere ask them to stay.  Only the curves with further points show this,
since a surface without marked points has no pointed curve without further points.

## Main results

* `QuantisationTheory.SewnScalars.not_isSewing_doubleUnmarked`: the doubled identification does not
  sew.
* `QuantisationTheory.SewnScalars.isSewnNear_doubleUnmarked_of_no_further_points`: near curves
  without further points it does, with the same elements.
-/

noncomputable section

open scoped TensorProduct Manifold Topology
open BordismB BordismB.SphereTorus BordismB.MarkedSurface CFT ModularFunctor FarTopology.ConformalBlocks

namespace QuantisationTheory.SewnScalars

variable {N : ℕ} {hN : 2 ≤ N} {K : ℕ}

open scoped Classical in
/-- Two on a surface without marked points which is not empty, one on the others. -/
def unmarkedScalar (S : MarkedSurface) : ℂˣ :=
  if S.points = ∅ ∧ Nonempty S.surface.carrier then Units.mk0 2 two_ne_zero else 1

/-- A surface with a marked point has the scalar one. -/
theorem unmarkedScalar_eq_one {S : MarkedSurface} (p : S.points) : unmarkedScalar S = 1 :=
  if_neg fun h => (h.1.symm ▸ Finset.notMem_empty (p : S.surface.carrier)) p.2

/-- A surface which is not empty and has no marked point has no pointed curve without further
points. -/
theorem isEmpty_pointedCurve_zero {S : MarkedSurface} (h : S.points = ∅)
    (hne : Nonempty S.surface.carrier) : IsEmpty (PointedCurve S 0) :=
  ⟨fun c => hne.elim fun x => (c.exists_point_mem x).elim fun i _ => i.elim
    (fun p => (h.symm ▸ Finset.notMem_empty (p : S.surface.carrier)) p.2) Fin.elim0⟩

/-- An identification doubled on the surfaces without marked points which are not empty. -/
def doubleUnmarked {V : BordismB.ModularFunctor (LevelLabel hN K)} (e : SectionIdentification V) :
    SectionIdentification V :=
  scaled unmarkedScalar e

/-- **Near a curve without further points the doubled identification is sewn with the same
elements.** -/
theorem isSewnNear_doubleUnmarked_of_no_further_points {S S' : MarkedSurface} {p q : S.points}
    {g : Module.RaySpace (TangentSpace (𝓡 2) (p : S.surface.carrier)) →
      Module.RaySpace (TangentSpace (𝓡 2) (q : S.surface.carrier))}
    {V : BordismB.ModularFunctor (LevelLabel hN K)} {e : SectionIdentification V}
    {γ : SewingFamily hN K} {G : S.Glueing p q g S'} {c : PointedCurve S 0}
    (H : IsSewnNear G γ c (fun i : Σ l, V.obj (MarkedSurface.Labeled.mk S' l) => i.1)
      (fun i => (e _ i.2).1) fun i μ => (e _ (V.glueIso G i.1 i.2 μ)).1) :
    IsSewnNear G γ c (fun i : Σ l, V.obj (MarkedSurface.Labeled.mk S' l) => i.1)
      (fun i => (doubleUnmarked e _ i.2).1)
        fun i μ => (doubleUnmarked e _ (V.glueIso G i.1 i.2 μ)).1 := by
  by_cases h : S'.points = ∅ ∧ Nonempty S'.surface.carrier
  · obtain ⟨f, hf, he⟩ := H
    exact ⟨f, hf, he.mono fun _ _ _ c' => (isEmpty_pointedCurve_zero h.1 h.2).elim c'⟩
  · refine isSewnNear_scaled unmarkedScalar (r := 1) (fun a d => (one_smul _ _).symm) ?_ H
    rw [unmarkedScalar_eq_one p, show unmarkedScalar S' = 1 from if_neg h, Units.val_one, one_mul]

/-- **An identification doubled on surfaces without marked points does not sew.** -/
theorem not_isSewing_doubleUnmarked
    {V : BordismB.ModularFunctor (LevelLabel (le_rfl : 2 ≤ 2) 0)} {e : SectionIdentification V}
    (H : IsSewing V e) : ¬ IsSewing V (doubleUnmarked e) := by
  rintro ⟨γ', hγ', H'⟩
  obtain ⟨γ, hγ, H⟩ := H
  have := VacuaRescale.subsingleton_levelLabel
  obtain ⟨r, -, hr₀⟩ := (hγ LabelSet.one).exists_eq_smul (hγ' LabelSet.one)
  have hr : ∀ a d, γ' a d = r • γ a d := fun a => by
    obtain rfl : a = LabelSet.one := Subsingleton.elim _ _
    exact hr₀
  -- the sphere glued to the torus
  let ρ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 →
    Module.RaySpace (EuclideanSpace ℝ (Fin 2)) := fun _ => planeRay 0
  let ρ' : Manifold.FlatTorus 2 → Module.RaySpace (EuclideanSpace ℝ (Fin 2)) := fun _ => planeRay 0
  let l : (markedTorusWith ∅ ρ').points → LevelLabel (le_rfl : 2 ≤ 2) 0 := fun _ => LabelSet.one
  have := VacuaRescale.nontrivial_obj_torus V ρ' l
  obtain ⟨x, hx⟩ := exists_ne (0 : V.obj (MarkedSurface.Labeled.mk (markedTorusWith ∅ ρ') l))
  let G₁ := FarTopology.PlumbedTorus.glueing ρ ρ'
  obtain ⟨m₁, c₁, hc₁, hp₁⟩ := PointedCurve.exists_isAdapted G₁
  have h₁ : r * ((unmarkedScalar (markedPoleSphere 0 ∅ ρ) : ℂˣ) : ℂ) =
      ((unmarkedScalar (markedTorusWith ∅ ρ') : ℂˣ) : ℂ) :=
    mul_scalar_eq unmarkedScalar hr hc₁ hp₁ hx
      (H _ _ _ _ _ G₁ m₁ c₁ hc₁) (H' _ _ _ _ _ G₁ m₁ c₁ hc₁)
  rw [unmarkedScalar_eq_one (northPoint 0 ∅ ρ), Units.val_one, mul_one,
    show unmarkedScalar (markedTorusWith ∅ ρ') = Units.mk0 2 two_ne_zero from
      if_pos ⟨rfl, ⟨(0 : Manifold.FlatTorus 2)⟩⟩, Units.val_mk0] at h₁
  -- two spheres glued to a sphere
  let a := MarkedSurface.standardNumbering 2 0
  obtain ⟨g₂, hg₂⟩ := StandardSpheres.exists_isGlueingMap_pair (MarkedSurface.standardPoints 2)
    (MarkedSurface.standardPoints 2) (MarkedSurface.standardRay 2) (MarkedSurface.standardRay 2) a a
  obtain ⟨G, -⟩ := StandardSpheres.exists_glueing_standardSphere_concat (m := 1) (n := 1) 0 0 g₂ hg₂
  let S₂ := MarkedSurface.markedSphere (MarkedSurface.standardPoints 2) (MarkedSurface.standardRay 2)
  let l₂ : MarkedSurface.standardPoints 2 → LevelLabel (le_rfl : 2 ≤ 2) 0 := fun _ => LabelSet.one
  have : Nontrivial (V.obj (MarkedSurface.Labeled.mk S₂ l₂)) :=
    Module.nontrivial_of_finrank_eq_succ (R := ℂ) (n := 0)
      ((V.finrank_sphere_two (MarkedSurface.standardPoints 2) (MarkedSurface.standardRay 2) l₂
        (MarkedSurface.standardNumbering 2 0) (MarkedSurface.standardNumbering 2 1)
        ((MarkedSurface.standardNumbering 2).injective.ne (by decide)) fun z => by
          obtain ⟨j, rfl⟩ := (MarkedSurface.standardNumbering 2).surjective z
          fin_cases j <;> simp).1 (Subsingleton.elim _ _))
  obtain ⟨y, hy⟩ := exists_ne (0 : V.obj (MarkedSurface.Labeled.mk S₂ l₂))
  obtain ⟨m₂, c₂, hc₂, hp₂⟩ := PointedCurve.exists_isAdapted G
  have h₂ : r * ((unmarkedScalar ((MarkedSurface.standardSphere 2).union
      (MarkedSurface.standardSphere 2)) : ℂˣ) : ℂ) =
      ((unmarkedScalar (MarkedSurface.standardSphere 2) : ℂˣ) : ℂ) :=
    mul_scalar_eq unmarkedScalar hr hc₂ hp₂ hy
      (H _ _ _ _ _ G m₂ c₂ hc₂) (H' _ _ _ _ _ G m₂ c₂ hc₂)
  rw [unmarkedScalar_eq_one (S := (standardSphere 2).union (standardSphere 2))
      ⟨Sum.inl a.1, Finset.inl_mem_disjSum.2 a.2⟩,
    unmarkedScalar_eq_one (S := standardSphere 2) a, Units.val_one, mul_one, h₁] at h₂
  norm_num at h₂

end QuantisationTheory.SewnScalars

end
