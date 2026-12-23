import Canon.Lemmas.Port.Notions.Manifold.Surface.CupForm

/-!
# Classes of real one-cocycles

Every cocycle represents a class, and pulling back cochains represents pulling back classes.
-/

noncomputable section

open scoped Manifold

namespace Port

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

/-- Every cocycle represents a class. -/
theorem exists_isRepresentedBy_of_isRealOneCocycle {a : SingularSimplex X 1 → ℝ}
    (ha : IsRealOneCocycle a) : ∃ u : RealFirstCohomology X, u.IsRepresentedBy a := by
  obtain ⟨s, hs⟩ : ∃ s : singularHomology 1 X → singularCycles X 0,
      ∀ h, cycleClass X 0 (s h) = h := Classical.skolem.1 cycleClass_surjective
  have key : ∀ z w : singularCycles X 0, cycleClass X 0 z = cycleClass X 0 w →
      evalChain a z.1 = evalChain a w.1 := fun z w h => by
    obtain ⟨b, hb⟩ := (cycleClass_eq_zero_iff (z - w)).1 (by rw [map_sub, h, sub_self])
    have hd : (evalChain a).comp (singularBoundary X 1) = 0 :=
      singularChains_addHom_ext fun σ => by
        simp only [AddMonoidHom.comp_apply, σ.singularBoundary_eq_edge, map_add, map_sub,
          evalChain_toChain, AddMonoidHom.zero_apply]
        rw [ha σ]
        ring
    rw [← sub_eq_zero, ← map_sub, ← AddSubgroup.coe_sub, ← hb]
    exact DFunLike.congr_fun hd b
  refine ⟨AddMonoidHom.mk' (fun h => evalChain a (s h).1) fun h h' => ?_, fun z => ?_⟩
  · rw [← map_add, ← AddSubgroup.coe_add]
    exact key _ _ (by rw [map_add, hs, hs, hs])
  · exact key _ _ (hs _).symm

/-- The pullback of a class is represented by the pullback of a cochain. -/
theorem RealFirstCohomology.IsRepresentedBy.map {u : RealFirstCohomology Y}
    {a : SingularSimplex Y 1 → ℝ} (ha : u.IsRepresentedBy a) (f : C(X, Y)) :
    (RealFirstCohomology.map f u).IsRepresentedBy fun σ => a (f.comp σ) := fun z => by
  have hz : pushChain f 1 z.1 ∈ singularCycles Y 0 := by
    show singularBoundary Y 0 _ = 0
    rw [← pushChain_singularBoundary, show singularBoundary X 0 z.1 = 0 from z.2, map_zero]
  have e : evalChain (fun σ : SingularSimplex X 1 => a (f.comp σ)) =
      (evalChain a).comp (pushChain f 1) :=
    singularChains_addHom_ext fun σ => by simp [pushChain_toChain]
  rw [e, AddMonoidHom.comp_apply, ha ⟨_, hz⟩]
  exact congrArg u (singularHomologyMap_cycleClass f z hz).symm

end Port

end
