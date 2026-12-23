import Canon.Other.Proofs.Manifold.RelativeCohomology

/-!
# Homotopy invariance of relative first cohomology

Maps of pairs that are homotopic through maps of pairs pull a class back to the same class: on a
simplex the two pullbacks of a cocycle differ by the values on the tracks of its two ends, and on
a track inside the subset the cocycle vanishes.

## Main results

* `Canon.RelativeCohomologyOne.map_eq_of_homotopy`
-/

noncomputable section

open CategoryTheory Set Function
open scoped unitInterval

namespace Canon.RelativeCohomologyOne

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {A : Type} [AddCommGroup A]
  {s : Set X} {t : Set Y}

/-- A cocycle vanishes on chains that are zero modulo boundaries. -/
lemma evalChain_of_pOpcycles_eq_zero (f : relativeCocycles X A s) {z : singularChains X 1}
    (hz : (singularChainComplex X).pOpcycles 1 z = 0) :
    evalChain (f : SingularSimplex X 1 → A) z = 0 := by
  have key : ∀ j, j = 2 → (∃ w, (singularChainComplex X).d j 1 w = z) →
      ∃ w, singularBoundary X 1 w = z := by
    rintro j rfl ⟨w, hw⟩
    exact ⟨w, hw⟩
  obtain ⟨w, rfl⟩ := key _ (ChainComplex.prev ℕ 1)
    ((ShortComplex.moduleCat_pOpcycles_eq_zero_iff ((singularChainComplex X).sc 1) z).1 hz)
  exact evalChain_boundary f w

/-- A cocycle is additive on paths. -/
lemma apply_pathSimplex_trans (f : relativeCocycles X A s) {a b c : X} (p : Path a b)
    (q : Path b c) : f.1 (Hurewicz.pathSimplex (p.trans q)) =
      f.1 (Hurewicz.pathSimplex p) + f.1 (Hurewicz.pathSimplex q) := by
  have h := evalChain_of_pOpcycles_eq_zero f
    (z := SingularSimplex.toChain (n := 1) (Hurewicz.pathSimplex (p.trans q)) -
      SingularSimplex.toChain (n := 1) (Hurewicz.pathSimplex p) -
      SingularSimplex.toChain (n := 1) (Hurewicz.pathSimplex q)) (by
      rw [map_sub, map_sub, sub_sub, sub_eq_zero]
      exact Hurewicz.pathClass_trans p q)
  rw [map_sub, map_sub, evalChain_toChain, evalChain_toChain, evalChain_toChain, sub_sub,
    sub_eq_zero] at h
  exact h

/-- A cocycle takes the same value on homotopic paths. -/
lemma apply_pathSimplex_homotopic (f : relativeCocycles X A s) {a b : X} {p q : Path a b}
    (h : p.Homotopic q) : f.1 (Hurewicz.pathSimplex p) = f.1 (Hurewicz.pathSimplex q) := by
  have h' := evalChain_of_pOpcycles_eq_zero f
    (z := SingularSimplex.toChain (n := 1) (Hurewicz.pathSimplex p) -
      SingularSimplex.toChain (n := 1) (Hurewicz.pathSimplex q)) (by
      rw [map_sub, sub_eq_zero]
      exact Hurewicz.pathClass_homotopic h)
  rwa [map_sub, evalChain_toChain, evalChain_toChain, sub_eq_zero] at h'

/-- Maps of pairs that are homotopic through maps of pairs induce the same homomorphism. -/
theorem map_eq_of_homotopy {φ ψ : C(X, Y)} (hφ : MapsTo φ s t) (hψ : MapsTo ψ s t)
    (H : ContinuousMap.Homotopy φ ψ) (hH : ∀ u, ∀ x ∈ s, H (u, x) ∈ t)
    (c : RelativeCohomologyOne Y A t) : map φ hφ c = map ψ hψ c := by
  obtain ⟨f, rfl⟩ := mk_surjective c
  let track : (x : X) → Path (φ x) (ψ x) := fun x ↦
    { toFun := fun u ↦ H (u, x)
      continuous_toFun := by fun_prop
      source' := H.apply_zero x
      target' := H.apply_one x }
  let g : SingularSimplex X 0 → A := fun ρ ↦
    f.1 (Hurewicz.pathSimplex (track (ρ (stdSimplex.vertex 0))))
  have hg : g ∈ relativeCochains X A s 0 := fun ρ hρ ↦ f.2.1 _ (by
    rintro _ ⟨w, rfl⟩
    exact hH _ _ (hρ ⟨_, rfl⟩))
  have key : ∀ ρ : SingularSimplex X 1, singularCoboundary X A 0 g ρ =
      f.1 (ψ.comp ρ) - f.1 (φ.comp ρ) := by
    intro ρ
    let e : stdSimplex ℝ (Fin 2) ≃ₜ I := stdSimplexHomeomorphUnitInterval
    let τ : C(I, X) := ρ.comp (e.symm : C(I, stdSimplex ℝ (Fin 2)))
    let G : C(I × I, Y) := ⟨fun q ↦ H (q.1, τ q.2), by fun_prop⟩
    let s₀ : Path ((0 : I), (0 : I)) (1, 0) :=
      { toFun := fun u ↦ (u, 0), continuous_toFun := by fun_prop, source' := rfl, target' := rfl }
    let t₁ : Path ((1 : I), (0 : I)) (1, 1) :=
      { toFun := fun v ↦ (1, v), continuous_toFun := by fun_prop, source' := rfl, target' := rfl }
    let t₀ : Path ((0 : I), (0 : I)) (0, 1) :=
      { toFun := fun v ↦ (0, v), continuous_toFun := by fun_prop, source' := rfl, target' := rfl }
    let s₁ : Path ((0 : I), (1 : I)) (1, 1) :=
      { toFun := fun u ↦ (u, 1), continuous_toFun := by fun_prop, source' := rfl, target' := rfl }
    have : ContractibleSpace I := (convex_Icc (0 : ℝ) 1).contractibleSpace ⟨0, by simp⟩
    have h := apply_pathSimplex_homotopic f
      ((SimplyConnectedSpace.paths_homotopic (s₀.trans t₁) (t₀.trans s₁)).map G)
    rw [Path.map_trans, Path.map_trans, apply_pathSimplex_trans, apply_pathSimplex_trans] at h
    have hρe : ∀ w, τ (e w) = ρ w := fun w ↦ congrArg ρ (e.symm_apply_apply w)
    have h₁ : Hurewicz.pathSimplex (t₁.map G.continuous) = ψ.comp ρ := ContinuousMap.ext fun w ↦
      ((H.apply_one (τ (e w))).trans (congrArg ψ (hρe w)) :)
    have h₀ : Hurewicz.pathSimplex (t₀.map G.continuous) = φ.comp ρ := ContinuousMap.ext fun w ↦
      ((H.apply_zero (τ (e w))).trans (congrArg φ (hρe w)) :)
    have hv : ∀ i : Fin 2, (ρ.face i) (stdSimplex.vertex 0) =
        ρ (stdSimplex.vertex (i.succAbove 0)) := fun i ↦
      congrArg ρ (stdSimplex.map_vertex _ _)
    have e₀ : e.symm 0 = stdSimplex.vertex 0 := by
      rw [← stdSimplexHomeomorphUnitInterval_zero]; exact e.symm_apply_apply _
    have e₁ : e.symm 1 = stdSimplex.vertex 1 := by
      rw [← stdSimplexHomeomorphUnitInterval_one]; exact e.symm_apply_apply _
    have g₀ : g (ρ.face 1) = f.1 (Hurewicz.pathSimplex (s₀.map G.continuous)) :=
      congrArg f.1 (ContinuousMap.ext fun w ↦
        congrArg H (Prod.ext rfl ((hv 1).trans (congrArg ρ e₀.symm))))
    have g₁ : g (ρ.face 0) = f.1 (Hurewicz.pathSimplex (s₁.map G.continuous)) :=
      congrArg f.1 (ContinuousMap.ext fun w ↦
        congrArg H (Prod.ext rfl ((hv 0).trans (congrArg ρ e₁.symm))))
    rw [h₁, h₀] at h
    show ∑ i : Fin 2, (-1 : ℤ) ^ (i : ℕ) • g (ρ.face i) = _
    rw [Fin.sum_univ_two]
    simp only [Fin.val_zero, Fin.val_one, pow_zero, pow_one, one_smul, neg_smul, g₀, g₁]
    linear_combination (norm := abel) -h
  rw [map_mk, map_mk, eq_comm, ← sub_eq_zero, ← map_sub, mk_eq_zero]
  exact ⟨g, hg, funext fun ρ ↦ (key ρ).trans rfl⟩

end Canon.RelativeCohomologyOne

end
