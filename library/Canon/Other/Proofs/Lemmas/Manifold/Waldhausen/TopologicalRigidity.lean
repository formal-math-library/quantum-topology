import Canon.Other.Proofs.Lemmas.Manifold.PeripheralRigid.OfDiscsRetreat
import Canon.Other.Proofs.Lemmas.Manifold.Waldhausen.SideModel

/-!
# Peripheral rigidity of irreducible manifolds

Through their side models two compact connected orientable irreducible manifolds with non-empty
boundary are peripherally rigid: a correspondence of the classes of paths between boundary points
along a homeomorphism of the boundaries is induced by a homeomorphism that extends it.

## Main results

* `Canon.IsIrreducible.exists_homeomorph_of_boundaryPathIso`
-/

noncomputable section

open Set Function Topology
open scoped Manifold ContDiff
open Path.Homotopic (Quotient)

namespace Canon

/-- The parameter space of the boundary of a manifold is the edge of its side model. -/
private theorem exists_edgeHomeomorph {A M P : Type*} [TopologicalSpace A] [TopologicalSpace M]
    [TopologicalSpace P] {h : P → ℝ} (e : M ≃ₜ {x // 0 ≤ h x}) {i : C(A, M)} (hi : IsEmbedding i)
    (he : ∀ x, h (e x) = 0 ↔ x ∈ range i) :
    ∃ r : A ≃ₜ {x // h x = 0}, ∀ a, e (i a) = Chartwise.edgeIncl h (r a) := by
  let ψ : A → {x // h x = 0} := fun a => ⟨(e (i a)).1, (he _).2 (mem_range_self a)⟩
  have hψc : Continuous ψ :=
    (continuous_subtype_val.comp (e.continuous.comp i.continuous)).subtype_mk _
  have hv : IsEmbedding fun a => (e (i a)).1 :=
    IsEmbedding.subtypeVal.comp (e.isEmbedding.comp hi)
  have hψe : IsEmbedding ψ := .of_comp hψc continuous_subtype_val hv
  have hψs : Surjective ψ := fun x => by
    obtain ⟨a, ha⟩ := (he (e.symm ⟨x, x.2.ge⟩)).1 (by rw [e.apply_symm_apply]; exact x.2)
    refine ⟨a, Subtype.ext ?_⟩
    show (e (i a)).1 = _
    rw [ha, e.apply_symm_apply]
  exact ⟨hψe.toHomeomorphOfSurjective hψs, fun a => Subtype.ext rfl⟩

/-- A correspondence of the classes of paths between boundary points of two compact connected
orientable irreducible manifolds along a homeomorphism of their boundaries is induced by a
homeomorphism of the manifolds that extends it. -/
theorem IsIrreducible.exists_homeomorph_of_boundaryPathIso {A A' M N : Type}
    [TopologicalSpace A] [TopologicalSpace A'] [TopologicalSpace M] [TopologicalSpace N]
    [CompactSpace M] [ConnectedSpace M] [CompactSpace N] [ConnectedSpace N]
    (hM : IsIrreducible M) (hN : IsIrreducible N) (hMo : IsOrientableManifold 3 M)
    (hNo : IsOrientableManifold 3 N) [Nonempty A] {i : C(A, M)} {i' : C(A', N)}
    (hi : IsEmbedding i) (hir : range i = manifoldBoundary 3 M) (hi' : IsEmbedding i')
    (hir' : range i' = manifoldBoundary 3 N) {b : A ≃ₜ A'}
    (Θ : BoundaryPathIso i i' (b : C(A, A'))) :
    ∃ (H : M ≃ₜ N) (hH : ∀ x, H (i x) = i' (b x)),
      ∀ x y γ, Θ.toEquiv x y γ = quotientHomeomorphEquiv H (hH x) (hH y) γ := by
  obtain ⟨a₀⟩ := ‹Nonempty A›
  obtain ⟨P, _, _, _, _, _, _, oP, h, hh, hb, hbP, hr, hne, e, he⟩ :=
    hN.exists_sideModel hNo ⟨i' (b a₀), hir' ▸ mem_range_self _⟩
  obtain ⟨Q, _, _, _, _, _, _, oQ, k, hk, hbk, -, -, hkne, f, hf⟩ :=
    hM.exists_sideModel hMo ⟨i a₀, hir ▸ mem_range_self _⟩
  obtain ⟨r, hrf⟩ := exists_edgeHomeomorph (h := k) f hi fun x => by rw [hir]; exact hf x
  obtain ⟨r', hr'⟩ := exists_edgeHomeomorph (h := h) e hi' fun x => by rw [hir']; exact he x
  have hfi : ∀ x, f.symm (Chartwise.edgeIncl k x) = i (r.symm x) := fun x => by
    rw [f.symm_apply_eq, hrf, r.apply_symm_apply]
  let rk : C({x // k x = 0}, A) := ⟨r.symm, r.symm.continuous⟩
  let rh : C(A', {x // h x = 0}) := ⟨r', r'.continuous⟩
  let b₀ : {x // k x = 0} ≃ₜ {x // h x = 0} := (r.symm.trans b).trans r'
  let Θ₀ : BoundaryPathIso (Chartwise.edgeIncl k) (Chartwise.edgeIncl h) (b₀ : C(_, _)) := by
    exact (Θ.compHomeomorph e rh hr').precompHomeomorph f.symm rk hfi
  obtain ⟨H₀, hH₀, hΘ₀⟩ := Chartwise.isPeripherallyRigid_of_chains (M := Q) oQ oP
    (Chartwise.not_forall_isStageChain_univ hbP) hh hb (subset_univ _) hr hne k hk hbk hkne _ Θ₀
  let H : M ≃ₜ N := (f.trans H₀).trans e.symm
  have hH : ∀ x, H (i x) = i' (b x) := fun x => by
    show e.symm (H₀ (f (i x))) = _
    rw [hrf, hH₀, e.symm_apply_eq]
    show Chartwise.edgeIncl h (r' (b (r.symm (r x)))) = _
    rw [r.symm_apply_apply, hr']
  refine ⟨H, hH, fun x y => ?_⟩
  obtain ⟨x, rfl⟩ := r.symm.surjective x
  obtain ⟨y, rfl⟩ := r.symm.surjective y
  intro γ
  obtain ⟨δ, rfl⟩ := (quotientHomeomorphEquiv f.symm (hfi x) (hfi y)).surjective γ
  apply (quotientHomeomorphEquiv e (hr' _) (hr' _)).injective
  refine (hΘ₀ x y δ).trans ?_
  induction δ using Path.Homotopic.Quotient.ind with | mk p => ?_
  refine congrArg Path.Homotopic.Quotient.mk (Path.ext (funext fun t => ?_))
  show H₀ (p t) = e (e.symm (H₀ (f (f.symm (p t)))))
  rw [f.apply_symm_apply, e.apply_symm_apply]

end Canon

end
