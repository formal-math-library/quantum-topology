import Canon.Lemmas.Algebra.SimplicialModules.WhiskerLeft

/-!
# Tensor products of levelwise quasi-isomorphisms with levelwise semifree modules

A levelwise semifree simplicial module with a differential is K-flat at every level.  So a map
of simplicial modules with differentials that is bijective on homology at every level is, after
tensoring with it, bijective on the homology of totalizations.

## Main results

* `RefinedNotions.isTotalEquiv_whiskerRight_of_levels`.
-/

universe u

open CategoryTheory Opposite Simplicial MonoidalCategory TensorProduct SimplicialDifferential

namespace RefinedNotions

/-- The cone of a map bijective on homology is exact. -/
theorem exact_cone_of_isHomologyEquiv {U V : Type u} [AddCommGroup U] [AddCommGroup V]
    {D : U →+ U} {D' : V →+ V} {G : U →+ V} (hD : ∀ x, D (D x) = 0) (hD' : ∀ y, D' (D' y) = 0)
    (hG : ∀ x, G (D x) = D' (G x)) (h : IsHomologyEquiv D D' G) {C : U × V → U × V}
    (hC : ∀ x y, C (x, y) = (-D x, G x + D' y)) : Function.Exact C C := by
  rintro ⟨x, y⟩
  rw [hC, Prod.mk_eq_zero, neg_eq_zero]
  refine ⟨fun ⟨hx, hy⟩ => ?_, ?_⟩
  · obtain ⟨w, hw⟩ := h.2 x hx ⟨-y, by rw [map_neg, neg_eq_iff_add_eq_zero, add_comm, hy]⟩
    obtain ⟨u, hu, v, hv⟩ := h.1 (y + G w) (by rw [map_add, ← hG, hw, add_comm, hy])
    exact ⟨(u - w, -v), by
      rw [hC, map_sub, hu, hw, zero_sub, neg_neg, map_sub, map_neg, hv, sub_add, sub_add_eq_sub_sub]
      simp⟩
  · rintro ⟨⟨u, v⟩, h'⟩
    rw [hC, Prod.mk.injEq] at h'
    obtain ⟨rfl, rfl⟩ := h'
    exact ⟨by rw [map_neg, hD, neg_zero], by
      rw [map_neg, hG, map_add, hD', add_zero, neg_add_cancel]⟩

variable {A : SimplicialObject CommRingCat.{u}}
  {K L N : PresheafOfModules.{u} (A ⋙ forget₂ CommRingCat RingCat)} {d e : K ⟶ K}
  {d' e' : L ⟶ L} {δ s P : N ⟶ N} {g : K ⟶ L}

/-- At a level where a module with a differential is exact, so is its tensor product with a
levelwise semifree module. -/
theorem exact_app_tensor (he : e ≫ e = 𝟙 K) (hed : e ≫ d = -(d ≫ e))
    (hN : IsLevelwiseSemifree δ s) (hP : P ≫ P = P) (hPδ : P ≫ δ = δ ≫ (𝟙 N - P))
    (hPs : P - (𝟙 N - P) = s) {n : SimplexCategoryᵒᵖ}
    (h : Function.Exact (d.app n) (d.app n)) :
    Function.Exact ((d ▷ N + e ⊗ₘ δ).app n) ((d ▷ N + e ⊗ₘ δ).app n) := by
  obtain ⟨ι, b, rank, hb⟩ := hN.exists_basis n
  have hflat := isKFlat_of_basis (R := A.obj n) (C := N.obj n) _ _ b rank
    (congrArg (fun f : N ⟶ N => f.app n) hN.d_d) (congrArg (fun f : N ⟶ N => f.app n) hN.e_d)
    (fun i => (hb i).1) (fun i => (hb i).2) (K.obj n) (d.app n) h
  have := isIso_signSwap (K := K) he hP
  let σ : K.obj n ⊗[A.obj n] N.obj n →ₗ[A.obj n] N.obj n ⊗[A.obj n] K.obj n :=
    ((signSwap e P).app n).hom
  let D : K.obj n ⊗[A.obj n] N.obj n →ₗ[A.obj n] K.obj n ⊗[A.obj n] N.obj n :=
    ((d ▷ N + e ⊗ₘ δ).app n).hom
  let D' : N.obj n ⊗[A.obj n] K.obj n →ₗ[A.obj n] N.obj n ⊗[A.obj n] K.obj n :=
    ((δ ▷ K + s ⊗ₘ d).app n).hom
  have hσ : Function.Bijective σ :=
    ConcreteCategory.bijective_of_isIso ((PresheafOfModules.evaluation _ n).map (signSwap e P))
  have hσD : ∀ z, σ (D z) = D' (σ z) := fun z =>
    congrArg (fun f : K ⊗ N ⟶ N ⊗ K => f.app n z)
      (hPs ▸ differential_comp_signSwap d δ he hed hP hPδ)
  have hD' : Function.Exact D' D' := hflat
  change Function.Exact D D
  intro z
  rw [← map_eq_zero_iff σ hσ.1, hσD, hD' (σ z)]
  refine ⟨fun ⟨y, hy⟩ => ?_, fun ⟨y, hy⟩ => ⟨σ y, by rw [← hσD, hy]⟩⟩
  obtain ⟨y, rfl⟩ := hσ.2 y
  exact ⟨y, hσ.1 (by rw [hσD, hy])⟩

/-- **Tensoring with a levelwise semifree module turns maps bijective on homology at every level
into maps bijective on the homology of totalizations.** -/
theorem isTotalEquiv_whiskerRight_of_levels (hd : d ≫ d = 0) (he : e ≫ e = 𝟙 K)
    (hed : e ≫ d = -(d ≫ e)) (hd' : d' ≫ d' = 0) (he' : e' ≫ e' = 𝟙 L)
    (hed' : e' ≫ d' = -(d' ≫ e')) (hN : IsLevelwiseSemifree δ s) (hP : P ≫ P = P)
    (hPδ : P ≫ δ = δ ≫ (𝟙 N - P)) (hPs : P - (𝟙 N - P) = s) (hg : d ≫ g = g ≫ d')
    (hge : e ≫ g = g ≫ e')
    (h : ∀ n, IsHomologyEquiv (d.app n).hom.toAddMonoidHom (d'.app n).hom.toAddMonoidHom
      (g.app n).hom.toAddMonoidHom) :
    IsTotalEquiv (g ▷ N) (d ▷ N + e ⊗ₘ δ) (d' ▷ N + e' ⊗ₘ δ) := by
  refine isTotalEquiv_whiskerRight_of_exact g d d' e e' δ (tensorDifferential_sq hd hed hN.d_d)
    (tensorDifferential_sq hd' hed' hN.d_d) (tensor_differential_comp_whiskerRight hg hge)
    (exact_totalMap_of_exact _ fun n => exact_app_tensor (coneSign_comp_self e e' he he')
      (coneSign_comp_coneMap g d d' e e' hed hed' hge) hN hP hPδ hPs ?_)
  exact exact_cone_of_isHomologyEquiv (fun x => congrArg (fun f : K ⟶ K => f.app n x) hd)
    (fun x => congrArg (fun f : L ⟶ L => f.app n x) hd')
    (fun x => congrArg (fun f : K ⟶ L => f.app n x) hg) (h n) (coneMap_app g d d' n)

end RefinedNotions
