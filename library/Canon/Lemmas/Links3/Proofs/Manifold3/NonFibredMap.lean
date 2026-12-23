/-
Maps to the circle that are not fibred, and the class induced by a map to the circle.
-/
import Canon.Bridge.Proofs.Manifold3.TopSurface.Existence
import Canon.Lemmas.Knot.TorusKnotGroupModel
import Canon.Lemmas.Topology.CircleClass
import Canon.Topology.ThreeManifold.FiberedClass

/-!
# Maps to the circle that are not fibred

The degree of loops in the proofs is the class induced by the map to the circle.  So a map is not
fibred in the sense of the proofs if the kernel of its class is not finitely generated.
-/

namespace Published3.Links.NonFibredMap

open NormalSurfaces.Haken.Hierarchy

variable {M : Type} [TopologicalSpace M]

/-- The degree of the loops at a point under a map to the circle is the class induced by the map. -/
theorem inducedClassOfMap_op (f : C(M, Circle)) (x : M) (γ : FundamentalGroup M x) :
    Circle.inducedClassOfMap f x (MulOpposite.op γ) = Canon.windingHom f x γ := by
  obtain ⟨p, rfl⟩ := FundamentalGroup.exists_eq_fromPath_mk γ
  obtain ⟨b, hb⟩ : ∃ b, Circle.exp b = f x := ⟨_, Circle.exp_arg _⟩
  let L : C(unitInterval, ℝ) := Circle.isCoveringMap_exp.liftPath (f.comp p.toContinuousMap) b
    (by simp [hb])
  have hL : ∀ s, Circle.exp (L s) = f (p s) := fun s =>
    congrFun (Circle.isCoveringMap_exp.liftPath_lifts _ b _) s
  have h1 : Circle.inducedClassOfMap f x
      (MulOpposite.op (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk p))) =
        FundamentalGroup.windingHom f x
          (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk p)) :=
    Circle.ofAdd_round_monodromy_exp _ _
  have h2 := FundamentalGroup.windingHom_mk f p L hL
  rw [h1]
  set k := Multiplicative.toAdd (FundamentalGroup.windingHom f x
    (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk p)))
  rw [Canon.windingHom, MonoidHom.comp_apply, Canon.mapOfEq_fromPath]
  refine Eq.symm (Circle.degreeEquiv_of_lift (k := k)
    ⟨fun s => L s - L 0, L.continuous.sub continuous_const⟩ (fun s => ?_) ?_)
  · have h3 : Circle.exp (L s - L 0) = f (p s) / f (p 0) := by
      rw [Circle.exp_sub, hL, hL]
    rw [p.source, div_eq_mul_inv] at h3
    exact h3
  · change L 1 - L 0 - (L 0 - L 0) = _
    rw [sub_self, sub_zero, ← h2, mul_comm]

/-- A map to the circle is not fibred if and only if at no point the kernel of its class on the
fundamental group is finitely generated. -/
theorem isNonFibredMap_iff (f : C(M, Circle)) :
    IsNonFibredMap f ↔ ∀ x, ¬ (Circle.inducedClassOfMap f x).ker.FG := by
  refine forall_congr' fun x => not_congr ?_
  have h : (Circle.inducedClassOfMap f x).ker =
      (Canon.windingHom f x).ker.map (MulEquiv.inv' (FundamentalGroup M x)).toMonoidHom := by
    ext g
    rw [Subgroup.mem_map_equiv, MonoidHom.mem_ker, MonoidHom.mem_ker, ← inducedClassOfMap_op]
    change _ ↔ Circle.inducedClassOfMap f x g⁻¹ = 1
    rw [map_inv, inv_eq_one]
  rw [h, Subgroup.fg_iff_submonoid_fg, Subgroup.fg_iff_submonoid_fg]
  exact ⟨fun h => h.map _, fun h => h.map_injective _ (MulEquiv.injective _)⟩

end Published3.Links.NonFibredMap
