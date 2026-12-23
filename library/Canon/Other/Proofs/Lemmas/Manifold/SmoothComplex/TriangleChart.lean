import Canon.Other.Proofs.Lemmas.Manifold.SmoothComplex.TetraChart

/-!
# A straightening chart of a triangle of a mesh

A triangle of a mesh that is a face of a tetrahedron is, in a parametrisation of an open
set of the manifold by an open set of space, the standard triangle of the first two coordinates.

## Main results

* `Canon.IsMesh.exists_triangleChart`
-/

noncomputable section

open Set Function Geometry
open scoped Manifold ContDiff

namespace Canon

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {M : Type*} [TopologicalSpace M]
  [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {K : SimplicialComplex ℝ E} {h : E → M}

/-- A triangle in a tetrahedron of a mesh is the standard triangle of the first two
coordinates in a smooth parametrisation of an open set of the manifold. -/
theorem IsMesh.exists_triangleChart (hh : IsMesh K h) {t : Finset E}
    (ht : t ∈ K.faces) (h4 : t.card = 4) {p q r : E} (hp : p ∈ t) (hq : q ∈ t) (hr : r ∈ t)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r) :
    ∃ ψ : PartialDiffeomorph (𝓡 3) (𝓡 3) (EuclideanSpace ℝ (Fin 3)) M ∞,
      ∀ X : EuclideanSpace ℝ (Fin 3), X 2 = 0 → 0 ≤ X 0 → 0 ≤ X 1 → X 0 + X 1 ≤ 1 →
        X ∈ ψ.source ∧ ψ X = h (p + X 0 • (q - p) + X 1 • (r - p)) := by
  classical
  obtain ⟨T, a, ψ, hT, hT4, hai, haT, hsrc, heq⟩ := hh.exists_tetraChart ht h4
  have hmem : ∀ v ∈ t, ∃ v' ∈ T, a v' = v := fun v hv => by
    obtain ⟨v', hv', he⟩ : v ∈ a '' (T : Set (EuclideanSpace ℝ (Fin 3))) := haT ▸ hv
    exact ⟨v', hv', he⟩
  obtain ⟨p', hp', rfl⟩ := hmem p hp
  obtain ⟨q', hq', rfl⟩ := hmem q hq
  obtain ⟨r', hr', rfl⟩ := hmem r hr
  have hsub : ({p', q', r'} : Finset (EuclideanSpace ℝ (Fin 3))) ⊆ T := by
    simp [Finset.insert_subset_iff, hp', hq', hr']
  have h3 : ({p', q', r'} : Finset (EuclideanSpace ℝ (Fin 3))).card = 3 :=
    Finset.card_eq_three.2 ⟨p', q', r', fun e => hpq (e ▸ rfl), fun e => hpr (e ▸ rfl),
      fun e => hqr (e ▸ rfl), rfl⟩
  obtain ⟨v, hv⟩ : ∃ v, T \ {p', q', r'} = {v} := Finset.card_eq_one.1 (by
    rw [Finset.card_sdiff_of_subset hsub, hT4, h3])
  obtain ⟨hvT, hvp, hvq, hvr⟩ : v ∈ T ∧ v ≠ p' ∧ v ≠ q' ∧ v ≠ r' := by
    have h' : v ∈ T \ {p', q', r'} := by rw [hv]; exact Finset.mem_singleton_self v
    simpa using h'
  have hpq' : p' ≠ q' := fun e => hpq (e ▸ rfl)
  have hpr' : p' ≠ r' := fun e => hpr (e ▸ rfl)
  have hqr' : q' ≠ r' := fun e => hqr (e ▸ rfl)
  obtain ⟨f, hfdef⟩ : ∃ f : Fin 4 → EuclideanSpace ℝ (Fin 3), f = ![p', q', r', v] := ⟨_, rfl⟩
  have hfT : ∀ i, f i ∈ T := hfdef ▸ Fin.forall_fin_succ.2 ⟨hp', Fin.forall_fin_succ.2 ⟨hq',
    Fin.forall_fin_succ.2 ⟨hr', Fin.forall_fin_one.2 hvT⟩⟩⟩
  have hfi : Injective f := hfdef ▸ Fin.cons_injective_iff.2 ⟨by
      simp [hpq', hpr', hvp.symm], Fin.cons_injective_iff.2 ⟨by simp [hqr', hvq.symm],
        Fin.cons_injective_iff.2 ⟨by simp [hvr.symm], injective_of_subsingleton _⟩⟩⟩
  have hf : AffineIndependent ℝ f :=
    AffineIndependent.comp_embedding (p := ((↑) : T → EuclideanSpace ℝ (Fin 3)))
      (⟨fun i => ⟨f i, hfT i⟩, fun i j hij => hfi (congrArg Subtype.val hij)⟩ : Fin 4 ↪ T) hT
  have hli : LinearIndependent ℝ fun i : Fin 3 => f i.succ - f 0 :=
    ((affineIndependent_iff_linearIndependent_vsub ℝ f 0).1 hf).comp
      (fun i : Fin 3 => (⟨i.succ, Fin.succ_ne_zero i⟩ : {j : Fin 4 // j ≠ 0}))
      fun i j hij => Fin.succ_injective _ (congrArg Subtype.val hij)
  let b := basisOfLinearIndependentOfCardEqFinrank hli (by simp)
  let A : EuclideanSpace ℝ (Fin 3) ≃L[ℝ] EuclideanSpace ℝ (Fin 3) :=
    ((EuclideanSpace.equiv (Fin 3) ℝ).toLinearEquiv.trans b.equivFun.symm).toContinuousLinearEquiv
  let D : Diffeomorph (𝓡 3) (𝓡 3) (EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) ∞ :=
    { toFun := fun X => p' + A X
      invFun := fun Y => A.symm (Y - p')
      left_inv := fun X => by simp
      right_inv := fun Y => by simp
      contMDiff_toFun := (contDiff_const.add A.contDiff).contMDiff
      contMDiff_invFun := (A.symm.contDiff.comp (contDiff_id.sub contDiff_const)).contMDiff }
  refine ⟨D.toPartialDiffeomorph.trans ψ, fun X h2 h0 h1 hle => ?_⟩
  have hA : p' + A X = p' + X 0 • (q' - p') + X 1 • (r' - p') := by
    show p' + b.equivFun.symm (EuclideanSpace.equiv (Fin 3) ℝ X) = _
    rw [b.equivFun_symm_apply, Fin.sum_univ_three]
    simp [b, hfdef, h2, add_assoc]
  have hC : p' + A X ∈ convexHull ℝ (T : Set (EuclideanSpace ℝ (Fin 3))) := by
    rw [hA, show p' + X 0 • (q' - p') + X 1 • (r' - p') =
      (1 - X 0 - X 1) • p' + (X 0 • q' + X 1 • r') by module]
    have h := (convex_convexHull ℝ (T : Set (EuclideanSpace ℝ (Fin 3)))).sum_mem (t := Finset.univ)
      (w := ![1 - X 0 - X 1, X 0, X 1]) (z := ![p', q', r']) (fun i _ => by
        fin_cases i <;> simp <;> linarith) (by simp [Fin.sum_univ_three]; ring) fun i _ => by
        fin_cases i <;> apply subset_convexHull <;> simp [hp', hq', hr']
    simpa [Fin.sum_univ_three, add_assoc] using h
  refine ⟨⟨trivial, hsrc hC⟩, ?_⟩
  show ψ (p' + A X) = _
  rw [heq (hsrc hC), comp_apply, hA]
  congr 1
  have hd : ∀ u w, a.linear (u - w) = a u - a w := fun u w => a.linearMap_vsub u w
  rw [show p' + X 0 • (q' - p') + X 1 • (r' - p') =
      (X 0 • (q' - p') + X 1 • (r' - p')) +ᵥ p' by rw [vadd_eq_add]; abel,
    a.map_vadd, map_add, map_smul, map_smul, hd, hd, vadd_eq_add]
  abel

end Canon

end
