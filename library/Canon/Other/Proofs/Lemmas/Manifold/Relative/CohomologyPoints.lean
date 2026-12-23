import Canon.Other.Proofs.Lemmas.Manifold.Relative.CohomologyAbsolute
import Canon.Other.Proofs.Lemmas.Manifold.Relative.Gluing
import Canon.Other.Proofs.Lemmas.Manifold.Relative.PathValue
import Canon.Other.Proofs.TQFT.NonSemisimple.DecoratedSurface

/-!
# First cohomology relative to scattered points

A class extends to one relative to a larger totally disconnected set, so relative to such a set
every homomorphism on first homology comes from a class, and relative to a set with at most one
point in each path component from at most one. The base points of a decorated surface are of both
kinds.

## Main results

* `Canon.RelativeCohomologyOne.surjective_map_id`, `surjective_toHomologyHom`;
* `Canon.RelativeCohomologyOne.eq_zero_of_joined`;
* `Canon.RelativeCohomologyOne.injective_toHomologyHom_of_joined`;
* `Canon.DecoratedSurface.eq_of_joined`.
-/

noncomputable section

open Set

namespace Canon

namespace RelativeCohomologyOne

variable {X : Type} [TopologicalSpace X] {A : Type} [AddCommGroup A] {s : Set X}

/-- A class extends to one relative to a larger set, if that is totally disconnected. -/
theorem surjective_map_id {t : Set X} (ht : IsTotallyDisconnected t)
    (hst : MapsTo (ContinuousMap.id X) s t) :
    Function.Surjective (map (A := A) (ContinuousMap.id X) hst) := fun c => by
  obtain ⟨f, rfl⟩ := mk_surjective c
  have hcst : ∀ x, f.1 (ContinuousMap.const _ x) = 0 := fun x => by
    have h : singularCoboundary X A 1 f.1 (ContinuousMap.const _ x) = 0 := congrFun f.2.2 _
    simp [singularCoboundary, SingularSimplex.face, Fin.sum_univ_three] at h
    exact h
  have hmem : f.1 ∈ relativeCocycles X A t := by
    refine ⟨mem_relativeCochains.2 fun σ hσ => ?_, f.2.2⟩
    have hsub := ht _ hσ (isPreconnected_range σ.continuous)
    rw [show σ = ContinuousMap.const _ (σ (stdSimplex.vertex 0)) from
      ContinuousMap.ext fun u => hsub (mem_range_self u) (mem_range_self _)]
    exact hcst _
  exact ⟨mk ⟨f.1, hmem⟩, rfl⟩

/-- Relative to a totally disconnected set every homomorphism on first homology is the value of a
class. -/
theorem surjective_toHomologyHom (hs : IsTotallyDisconnected s) :
    Function.Surjective (toHomologyHom : RelativeCohomologyOne X A s → _) := fun h => by
  obtain ⟨c, rfl⟩ := bijective_toHomologyHom_empty.2 h
  obtain ⟨c, rfl⟩ := surjective_map_id hs (mapsTo_empty (ContinuousMap.id X) s) c
  exact ⟨c, AddMonoidHom.ext fun a => by rw [toHomologyHom_map, singularHomologyMap_id]⟩

/-- A class with no value on first homology and none on some path between any two joined points
of the set is zero. -/
theorem eq_zero_of_joined (c : RelativeCohomologyOne X A s) (hc : toHomologyHom c = 0)
    (hs : ∀ (p) (hp : p ∈ s) (q) (hq : q ∈ s), Joined p q →
      ∃ γ : Path p q, pathValue γ hp hq c = 0) : c = 0 := by
  classical
  obtain ⟨f, rfl⟩ := mk_surjective c
  have h0 : map (ContinuousMap.id X) (Set.mapsTo_empty (ContinuousMap.id X) s) (mk f) = 0 :=
    bijective_toHomologyHom_empty.1 (AddMonoidHom.ext fun a => by
      rw [toHomologyHom_map, singularHomologyMap_id, hc, map_zero])
  rw [map_mk, mk_eq_zero] at h0
  obtain ⟨g, -, hg⟩ := h0
  have hgs : ∀ p ∈ s, ∀ q ∈ s, Joined p q →
      g (ContinuousMap.const _ p) = g (ContinuousMap.const _ q) := fun p hp q hq h => by
    obtain ⟨γ, hγ⟩ := hs p hp q hq h
    rw [pathValue_mk] at hγ
    have h1 := congrFun hg (Hurewicz.pathSimplex γ)
    rw [coboundary_pathSimplex] at h1
    refine (sub_eq_zero.1 ?_).symm
    exact h1.trans hγ
  let k : X → A := fun x =>
    if h : ∃ p ∈ s, Joined x p then g (ContinuousMap.const _ h.choose) else 0
  have hk : ∀ x y, Joined x y → k x = k y := fun x y hxy => by
    show dite _ _ _ = dite _ _ _
    by_cases hx : ∃ p ∈ s, Joined x p
    · have hy : ∃ p ∈ s, Joined y p := hx.imp fun p hp => ⟨hp.1, hxy.symm.trans hp.2⟩
      rw [dif_pos hx, dif_pos hy]
      exact hgs _ hx.choose_spec.1 _ hy.choose_spec.1
        (hx.choose_spec.2.symm.trans (hxy.trans hy.choose_spec.2))
    · have hy : ¬∃ p ∈ s, Joined y p := fun h => hx (h.imp fun p hp => ⟨hp.1, hxy.trans hp.2⟩)
      rw [dif_neg hx, dif_neg hy]
  have hd : singularCoboundary X A 0 (fun σ => k (σ (stdSimplex.vertex 0))) = 0 := by
    funext σ
    have : PathConnectedSpace (stdSimplex ℝ (Fin 2)) :=
      isPathConnected_iff_pathConnectedSpace.1
        ((convex_stdSimplex ℝ _).isPathConnected ⟨_, (stdSimplex.vertex 0).2⟩)
    show ∑ i : Fin 2, (-1 : ℤ) ^ (i : ℕ) •
      k (σ (stdSimplex.map i.succAbove (stdSimplex.vertex 0))) = 0
    rw [Fin.sum_univ_two,
      hk _ (σ (stdSimplex.map (1 : Fin 2).succAbove (stdSimplex.vertex 0)))
        ((PathConnectedSpace.joined _ _).map σ.continuous)]
    simp
  refine mk_eq_zero.2 ⟨g - fun σ => k (σ (stdSimplex.vertex 0)),
    mem_relativeCochains.2 fun σ hσ => ?_, by rw [map_sub, hd, sub_zero]; exact hg⟩
  set x := σ (stdSimplex.vertex 0)
  have hx : ∃ p ∈ s, Joined x p := ⟨x, hσ ⟨_, rfl⟩, .refl x⟩
  show g σ - k x = 0
  rw [show k x = g (ContinuousMap.const _ hx.choose) from dif_pos hx,
    ← hgs _ (hσ ⟨_, rfl⟩) _ hx.choose_spec.1 hx.choose_spec.2, sub_eq_zero]
  exact congrArg g (ContinuousMap.ext fun t => congrArg σ (Subsingleton.elim t _))

/-- Relative to a set with at most one point in each path component a class is determined by its
values on first homology. -/
theorem injective_toHomologyHom_of_joined (hs : ∀ p ∈ s, ∀ q ∈ s, Joined p q → p = q) :
    Function.Injective (toHomologyHom : RelativeCohomologyOne X A s → _) :=
  (injective_iff_map_eq_zero _).2 fun c hc => eq_zero_of_joined c hc fun p hp q hq h => by
    obtain rfl := hs p hp q hq h
    refine ⟨Path.refl p, ?_⟩
    rw [← Path.refl_trans_refl]
    exact pathValue_trans_symm (Path.refl p) hp c

end RelativeCohomologyOne

namespace DecoratedSurface

variable {r : ℕ} [r.AtLeastTwo] (S : DecoratedSurface r)

/-- No two base points of a decorated surface are joined. -/
theorem eq_of_joined : ∀ p ∈ S.baseSet, ∀ q ∈ S.baseSet, Joined p q → p = q := by
  rintro p ⟨i, hi⟩ q ⟨j, hj⟩ h
  have hc : IsConnected (range (h.somePath.map continuous_subtype_val)) :=
    isConnected_range (h.somePath.map continuous_subtype_val).continuous
  have hm : (q : S.surface.carrier) ∈ connectedComponent (p : S.surface.carrier) :=
    hc.subset_connectedComponent ⟨0, Path.source _⟩ ⟨1, Path.target _⟩
  rw [← hi, ← hj] at hm
  have : i = j := S.bijective_component.1 (ConnectedComponents.coe_eq_coe.2
    (connectedComponent_eq hm))
  exact Subtype.ext (hi.symm.trans ((congrArg S.basePoint this).trans hj))

end DecoratedSurface

end Canon

end
