/-
Free involutions of spaces without homology below degree three.
-/
import Canon.Other.Proofs.Lemmas.Topology.SingularHomology.DoubleCover

/-!
# Free involutions of spaces without low homology

Let `σ` be the deck involution of a double covering `π : X → Q`, where `X` is path connected and its
cycles of degrees one and two bound.  Then some cycle of degree three of `Q` does not bound: a
point and its image are joined, the two joining paths bound together, and so on.  If the image in
`Q` of the resulting chain of degree three bounded, then, going down again, a point would be twice
a chain up to a boundary.

## Main results

* `NormalSurfaces.Haken.exists_cycle_not_boundary_of_deckInvolution`.
-/

open Set Function Canon

namespace NormalSurfaces.Haken

variable {X Q : Type} [TopologicalSpace X] [TopologicalSpace Q] {π : C(X, Q)} {σ : C(X, X)}

/-- The lifted and the moved lifted chains are independent. -/
theorem eq_zero_of_liftChain_add (h : IsDeckInvolution π σ) {n : ℕ} {u v : singularChains Q n}
    (he : h.liftChain n u + pushChain σ n (h.liftChain n v) = 0) : u = 0 := by
  classical
  let r : singularChains X n →+ singularChains Q n :=
    evalChain fun l => if l = h.lift (π.comp l) then SingularSimplex.toChain (π.comp l) else 0
  have h₁ : ∀ c : singularChains Q n, r (h.liftChain n c) = c := fun c =>
    DFunLike.congr_fun (singularChains_addHom_ext (f := r.comp (h.liftChain n))
      (g := AddMonoidHom.id _) fun ρ => by
        simp [r, IsDeckInvolution.liftChain, h.comp_lift]) c
  have h₂ : ∀ c : singularChains Q n, r (pushChain σ n (h.liftChain n c)) = 0 := fun c =>
    DFunLike.congr_fun (singularChains_addHom_ext
      (f := r.comp ((pushChain σ n).comp (h.liftChain n))) (g := 0) fun ρ => by
        have hπ : π.comp (σ.comp (h.lift ρ)) = ρ := by
          rw [← ContinuousMap.comp_assoc, h.comp_involution, h.comp_lift]
        simp only [r, IsDeckInvolution.liftChain, AddMonoidHom.comp_apply, evalChain_toChain,
          pushChain_toChain, AddMonoidHom.zero_apply, hπ]
        exact if_neg fun e' =>
          h.apply_ne _ (DFunLike.congr_fun e' (stdSimplex.vertex 0))) c
  have := congrArg r he
  rwa [map_add, h₁, h₂, add_zero, map_zero] at this

/-- A chain fixed by the involution is a transfer. -/
theorem exists_eq_transferChain (h : IsDeckInvolution π σ) {n : ℕ} {c : singularChains X n}
    (hc : pushChain σ n c = c) : ∃ u, c = h.transferChain n u := by
  obtain ⟨u, v, rfl⟩ := h.exists_eq_lift_add c
  have hσσ : ∀ e : singularChains X n, pushChain σ n (pushChain σ n e) = e := fun e => by
    rw [← pushChain_comp, show σ.comp σ = ContinuousMap.id X from
      ContinuousMap.ext h.apply_apply, pushChain_id]
  rw [map_add, hσσ] at hc
  have := eq_zero_of_liftChain_add h (u := v - u) (v := u - v) (by
    rw [map_sub, map_sub, map_sub]
    have e := sub_eq_zero.2 hc
    abel_nf at e ⊢
    exact e)
  rw [sub_eq_zero] at this
  exact ⟨u, by rw [this]; rfl⟩

/-- The transfer of chains is injective. -/
theorem eq_zero_of_transferChain_eq_zero (h : IsDeckInvolution π σ) {n : ℕ}
    {u : singularChains Q n} (hu : h.transferChain n u = 0) : u = 0 :=
  eq_zero_of_liftChain_add h (v := u) hu

/-- The base of a double covering whose total space has no homology in degrees one and two has a
cycle of degree three that does not bound. -/
theorem exists_cycle_not_boundary_of_deckInvolution (h : IsDeckInvolution π σ)
    [PathConnectedSpace X]
    (h1 : ∀ z, singularBoundary X 0 z = 0 → ∃ w, singularBoundary X 1 w = z)
    (h2 : ∀ z, singularBoundary X 1 z = 0 → ∃ w, singularBoundary X 2 w = z) :
    ∃ z, singularBoundary Q 2 z = 0 ∧ ∀ c, singularBoundary Q 3 c ≠ z := by
  obtain ⟨x⟩ := (inferInstance : PathConnectedSpace X).nonempty
  have hσσ : ∀ {n} (c : singularChains X n), pushChain σ n (pushChain σ n c) = c := fun c => by
    rw [← pushChain_comp, show σ.comp σ = ContinuousMap.id X from
      ContinuousMap.ext h.apply_apply, pushChain_id]
  set a := SingularSimplex.toChain (ContinuousMap.const _ x : SingularSimplex X 0) with ha
  obtain ⟨e, he⟩ := exists_boundary_eq_of_chainAugmentation_eq_zero
    (c := pushChain σ 0 a - a) (by rw [map_sub, chainAugmentation_pushChain, sub_self])
  obtain ⟨u, hu⟩ := h1 (e + pushChain σ 1 e) (by
    rw [map_add, ← pushChain_singularBoundary, he, map_sub, hσσ]
    abel)
  obtain ⟨b, hb⟩ := h2 (pushChain σ 2 u - u) (by
    rw [map_sub, ← pushChain_singularBoundary, hu, map_add, hσσ]
    abel)
  refine ⟨pushChain π 3 b, by
    rw [← pushChain_singularBoundary, hb, map_sub, h.pushChain_involution, sub_self],
    fun c hc => ?_⟩
  -- down from degree three to a point
  obtain ⟨d, hd⟩ := h.exists_eq_sub_involution
    (c := b - singularBoundary X 3 (h.liftChain 4 c)) (by
      rw [map_sub, pushChain_singularBoundary, h.pushChain_liftChain, hc, sub_self])
  have hd' := congrArg (singularBoundary X 2) hd
  rw [map_sub, hb, singularBoundary_boundary, sub_zero, map_sub,
    ← pushChain_singularBoundary] at hd'
  obtain ⟨u', hu'⟩ := exists_eq_transferChain h
    (c := u + singularBoundary X 2 d) (by
      rw [map_add]
      have := sub_eq_zero.2 hd'
      rw [← sub_eq_zero]
      abel_nf at this ⊢
      exact this)
  have hu'' := congrArg (singularBoundary X 1) hu'
  rw [map_add, hu, singularBoundary_boundary, add_zero,
    h.singularBoundary_transferChain, ← h.transferChain_pushChain e] at hu''
  have hπe : pushChain π 1 e = singularBoundary Q 1 u' := sub_eq_zero.1
    (eq_zero_of_transferChain_eq_zero h (by rw [map_sub, hu'', sub_self]))
  obtain ⟨d', hd''⟩ := h.exists_eq_sub_involution
    (c := e - singularBoundary X 1 (h.liftChain 2 u')) (by
      rw [map_sub, pushChain_singularBoundary, h.pushChain_liftChain, hπe, sub_self])
  have hd''' := congrArg (singularBoundary X 0) hd''
  rw [map_sub, he, singularBoundary_boundary, sub_zero, map_sub,
    ← pushChain_singularBoundary] at hd'''
  obtain ⟨a', ha'⟩ := exists_eq_transferChain h (c := a + singularBoundary X 0 d') (by
    rw [map_add]
    have := sub_eq_zero.2 hd'''
    rw [← sub_eq_zero]
    abel_nf at this ⊢
    exact this)
  have := congrArg (fun t => chainAugmentation Q (pushChain π 0 t)) ha'
  simp only [h.pushChain_transferChain, map_add, map_nsmul, chainAugmentation_pushChain,
    chainAugmentation_boundary, ha, chainAugmentation_toChain, nsmul_eq_mul] at this
  push_cast at this
  omega

end NormalSurfaces.Haken
