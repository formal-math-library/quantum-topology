/-
Orientation-preserving maps carry the local class of the orientation to the local class.
-/
import Canon.Lemmas.Bordism.Lagrangian
import Canon.Lemmas.Manifold.LocalCycleAffine

/-!
# The local class under orientation-preserving maps

A continuous map between oriented manifolds which is differentiable and preserves orientation
at an interior point `x`, and which sends no other point to the image of `x`, carries the chains
that represent the orientation at `x` to chains that represent the orientation at the image.
-/

open CategoryTheory Simplicial Opposite Module AlgebraicTopology
open scoped Manifold Topology

noncomputable section

namespace Manifold

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  {E' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {M' : Type} [TopologicalSpace M'] [ChartedSpace H' M'] [IsManifold I' 1 M']

/-- `Manifold.isLocalCycleAt_single_affineSimplexOn` with the point `g p` under another name
`y`, so that the frame and the orientation may be given at `y`. -/
theorem isLocalCycleAt_single_affineSimplexOn_of_eq {o : Orientation I M} {n : ℕ}
    (hn : finrank ℝ E = n) {E₂ : Type*} [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    {D : Set E₂} {g : E₂ → M} (hg : ContinuousOn g D) {p : E₂} (hD : D ∈ 𝓝 p) {y : M}
    (hy : g p = y) (hx : I.IsInteriorPoint y) (hgp : ∀ q ∈ D, g q = y → q = p)
    (L : E₂ ≃L[ℝ] E) (hL : HasFDerivAt (fun q => extChartAt I y (g q)) (L : E₂ →L[ℝ] E) p)
    (a : Fin (n + 1) → E₂)
    (ha : ∀ t : stdSimplex ℝ (Fin (n + 1)), SingularSimplex.affine a t ∈ D)
    (t₀ : stdSimplex ℝ (Fin (n + 1))) (ht₀ : ∀ k, 0 < t₀ k)
    (h₀ : SingularSimplex.affine a t₀ = p)
    (b : Basis (Fin (finrank ℝ E)) ℝ (TangentSpace I y))
    (hb : ∀ (i : Fin (finrank ℝ E)) (k : Fin (n + 1)), (k : ℕ) = i + 1 → b i = L (a k - a 0))
    (c : ℤ) (hc : b.orientation = o.toFun y ∧ c = 1 ∨ b.orientation = -o.toFun y ∧ c = -1) :
    IsLocalCycleAt o (Finsupp.single (affineSimplexOn hg a ha) c) y := by
  subst hy
  exact isLocalCycleAt_single_affineSimplexOn hn hg hD hx hgp L hL a ha t₀ ht₀ h₀ b hb c hc

/-- An affine simplex in the preferred chart at the interior point `x`, read through the inverse
of the chart and a map `f` which is differentiable and orientation preserving at `x` and sends no
other point of the chart domain `D` to `f x`, represents the orientation at `f x` with the sign of
its frame at `x`. -/
theorem isLocalCycleAt_single_affineSimplexOn_comp {o : Orientation I M}
    {o' : Orientation I' M'} {n : ℕ} (hn : finrank ℝ E = n) {x : M} (f : C(M, M'))
    (hx : I.IsInteriorPoint x) (hx' : I'.IsInteriorPoint (f x))
    (hf : MDifferentiableAt I I' f x) (ho : o.PreservesAt o' f x) {D : Set E}
    (hD : D ∈ 𝓝 (extChartAt I x x))
    (hg : ContinuousOn (fun q => f ((extChartAt I x).symm q)) D)
    (hfx : ∀ q ∈ D, f ((extChartAt I x).symm q) = f x → q = extChartAt I x x)
    (a : Fin (n + 1) → E)
    (ha : ∀ t : stdSimplex ℝ (Fin (n + 1)), SingularSimplex.affine a t ∈ D)
    (t₀ : stdSimplex ℝ (Fin (n + 1))) (ht₀ : ∀ k, 0 < t₀ k)
    (h₀ : SingularSimplex.affine a t₀ = extChartAt I x x)
    (b : Basis (Fin (finrank ℝ E)) ℝ (TangentSpace I x))
    (hb : ∀ (i : Fin (finrank ℝ E)) (k : Fin (n + 1)), (k : ℕ) = i + 1 → b i = a k - a 0)
    (c : ℤ) (hor : b.orientation = o.toFun x ∧ c = 1 ∨ b.orientation = -o.toFun x ∧ c = -1) :
    IsLocalCycleAt o' (Finsupp.single (affineSimplexOn hg a ha) c) (f x) := by
  obtain ⟨A, hA, hAo⟩ := ho
  -- the tangent spaces have a finite basis, and the same dimension
  have : FiniteDimensional ℝ E := Module.Finite.of_basis b
  have hn' : finrank ℝ E' = n := A.finrank_eq.symm.trans hn
  -- the derivative of `f` at `x` as a continuous linear equivalence
  have hAE : ∀ v : E, A v = mfderiv I I' f x v := hA
  let A' : E ≃ₗ[ℝ] E' := A
  have hLd : HasFDerivAt (fun q => extChartAt I' (f x) (f ((extChartAt I x).symm q)))
      ((A'.toContinuousLinearEquiv : E ≃L[ℝ] E') : E →L[ℝ] E') (extChartAt I x x) := by
    have h := hf.hasMFDerivAt.2.hasFDerivAt (mem_interior_iff_mem_nhds.1 hx)
    have hL : ((A'.toContinuousLinearEquiv : E ≃L[ℝ] E') : E →L[ℝ] E') = mfderiv I I' f x :=
      ContinuousLinearMap.ext fun v => hAE v
    rw [hL]
    exact h
  -- the image frame
  let b' : Basis (Fin (finrank ℝ E')) ℝ (TangentSpace I' (f x)) :=
    (b.map A).reindex (finCongr A.finrank_eq)
  have hb' : ∀ (i : Fin (finrank ℝ E')) (k : Fin (n + 1)), (k : ℕ) = i + 1 →
      b' i = A'.toContinuousLinearEquiv (a k - a 0) := by
    intro i k hk
    have h1 : b' i = A (b ((finCongr A.finrank_eq).symm i)) := by
      simp only [b', Basis.reindex_apply, Basis.map_apply]
      rfl
    rw [h1, hb ((finCongr A.finrank_eq).symm i) k hk]
    rfl
  have hbo : b'.orientation = _root_.Orientation.reindex ℝ (TangentSpace I' (f x))
      (finCongr A.finrank_eq) (_root_.Orientation.map (Fin (finrank ℝ E)) A b.orientation) := by
    rw [Basis.orientation_reindex, Basis.orientation_map]
    rfl
  have hc : b'.orientation = o'.toFun (f x) ∧ c = 1 ∨
      b'.orientation = -o'.toFun (f x) ∧ c = -1 := by
    rcases hor with ⟨h, hc⟩ | ⟨h, hc⟩
    · exact Or.inl ⟨by rw [hbo, h, hAo], hc⟩
    · refine Or.inr ⟨?_, hc⟩
      rw [hbo, h, ← hAo]
      exact (congrArg _ (_root_.Orientation.map_neg A (o.toFun x))).trans
        (_root_.Orientation.reindex_neg _ _)
  exact isLocalCycleAt_single_affineSimplexOn_of_eq hn' hg hD (by simp) hx' hfx
    A'.toContinuousLinearEquiv hLd a ha t₀ ht₀ h₀ b' hb' c hc

/-- **Orientation-preserving maps carry the local class to the local class.**  Let `f` be a
continuous map which is differentiable at the interior point `x`, preserves orientation at `x`,
sends `x` to an interior point, and sends no other point to `f x`.  If `z` represents the
orientation at `x`, its image represents the orientation at `f x`. -/
theorem IsLocalCycleAt.push {o : Orientation I M} {o' : Orientation I' M'} {n : ℕ}
    (hn : finrank ℝ E = n) {z : singularChain M n} {x : M} (f : C(M, M'))
    (hx : I.IsInteriorPoint x) (hx' : I'.IsInteriorPoint (f x))
    (hf : MDifferentiableAt I I' f x) (ho : o.PreservesAt o' f x)
    (hfx : ∀ y, f y = f x → y = x) (hz : IsLocalCycleAt o z x) :
    IsLocalCycleAt o' (singularChainPush n f z) (f x) := by
  obtain ⟨a, b, t₀, τ, w, u, c, hb, hor, ht₀, hp, hτ, hu, hw⟩ := hz
  -- the map `f` read in the preferred chart at `x`
  have hg : ContinuousOn (fun q => f ((extChartAt I x).symm q)) (extChartAt I x).target :=
    f.continuous.comp_continuousOn (continuousOn_extChartAt_symm x)
  have ha : ∀ t : stdSimplex ℝ (Fin (n + 1)),
      SingularSimplex.affine a t ∈ (extChartAt I x).target := fun t => (hτ t).1
  -- the image of the simplex `τ` is an affine simplex read through this map
  have hτ' : singularSimplexMap n f τ = affineSimplexOn hg a ha := by
    refine SingularSimplex.ext_toMap fun t => ?_
    rw [toMap_singularSimplexMap, affineSimplexOn, SingularSimplex.toMap_ofMap]
    exact congrArg f (hτ t).2
  -- the image of `z` is homologous to the image of the simplex
  have hrel : HomologousRel {f x}ᶜ (Finsupp.single (affineSimplexOn hg a ha) c)
      (singularChainPush n f z) := by
    refine ⟨singularChainPush (n + 1) f w, singularChainPush n f u,
      singularChainPush_mem_singularChainsIn n f (S := {x}ᶜ) (T := {f x}ᶜ)
        (fun y (hy : y ≠ x) (h : f y = f x) => hy (hfx y h)) hu, ?_⟩
    refine (singularChainBoundary_singularChainPush (n + 1) f w).trans ?_
    change singularChainPush n f (singularChainBoundary M (n + 1) w) = _
    rw [hw, map_sub, map_sub, singularChainPush_single, hτ']
  refine IsLocalCycleAt.of_homologousRel ?_ hrel
  exact isLocalCycleAt_single_affineSimplexOn_comp hn f hx hx' hf ho
    (mem_interior_iff_mem_nhds.1 (ModelWithCorners.isInteriorPoint_iff.1 hx)) hg
    (fun q hq h => by
      have h2 := hfx _ h
      rw [← (extChartAt I x).right_inv hq, h2])
    a ha t₀ ht₀ hp b hb c hor

end Manifold
