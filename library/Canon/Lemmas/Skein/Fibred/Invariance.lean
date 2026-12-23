/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.Fibred.LocalInvariance
import Canon.Lemmas.Skein.Fibred.Fragmentation
import Canon.Lemmas.Skein.Fibred.GermPosition
import Canon.Lemmas.Skein.Fibred.GermDiffeo

/-!
# Invariance of the value along a family of band germs

Let `p : M → F` be a smoothly fibred map from an oriented three-manifold to a surface.  A
regular band germ has a value in the skein module of link diagrams on `F`: the class of the
shadow diagram of its cores, times the power of `-A³` given by its half-twist number.  This
file proves that the value is the same at the two ends of a smooth family of band germs with
regular ends.

The family is cut into finitely many families each of which moves only in one fibre chart
(`Skein.Fibred.exists_chain_local_of_isBandGerm`); a chain of diffeomorphisms of `M`, each
obtained from the preceding one by a step supported in one fibre chart, carries all the junction
germs to regular germs (`Skein.Fibred.exists_chain_diffeomorph_isRegularGerm`); and along a
family which moves only in one fibre chart the value does not change
(`Skein.Fibred.IsGermFamily.isValue_eq_of_local`).

## Main results

* `Skein.Fibred.isLocalFamily_of_forall_or`, `Skein.Fibred.isLocalFamily_of_support`: two
  sources of families which move only over the unit disc of a chart of the base;
* `Skein.Fibred.IsGermFamily.isValue_eq`: invariance of the value.
-/

open scoped Manifold ContDiff Topology

noncomputable section

namespace Skein.Fibred

open SurfaceDiagram

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]
  [IsManifold (𝓡∂ 2) ∞ F]

variable {R : Type*} [CommRing R] {A : Rˣ} {T : Set F → Prop}

omit [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [ChartedSpace (EuclideanHalfSpace 2) F] [IsManifold (𝓡∂ 2) ∞ F] in
/-- A family in which every parameter of a core is stationary or has its core point in a set
lying over the open unit disc of a chart of the base moves only over the unit disc. -/
theorem isLocalFamily_of_forall_or {p : M → F}
    {e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2))}
    {n : ℕ} {G : ℝ → Fin n → ℝ × ℝ → M} {U : Set M}
    (hU : ∀ x ∈ U, p x ∈ e.symm '' Metric.ball 0 1)
    (h : ∀ i s, (∀ u ∈ Set.Icc (0 : ℝ) 1, ∀ t, G u i (s, t) = G 0 i (s, t)) ∨
      ∀ u ∈ Set.Icc (0 : ℝ) 1, G u i (s, 0) ∈ U) : IsLocalFamily p e 1 G := by
  intro i s
  rcases h i s with h1 | h2
  · exact Or.inl fun u hu => Filter.Eventually.of_forall (h1 u hu)
  · exact Or.inr fun u hu => Set.image_mono Metric.ball_subset_closedBall (hU _ (h2 u hu))

omit [IsManifold I ∞ M] [ChartedSpace (EuclideanHalfSpace 2) F] [IsManifold (𝓡∂ 2) ∞ F] in
/-- A family of diffeomorphisms starting at the identity and moving only points of a closed set
which lies over the closed unit disc of a chart of the base carries a family of band germs to a
family which moves only over the unit disc. -/
theorem isLocalFamily_of_support {p : M → F}
    {e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2))}
    {n : ℕ} {g : Fin n → ℝ × ℝ → M} (hg : IsBandGerm I g) {φ : ℝ → M ≃ₘ⟮I, I⟯ M} {B : Set M}
    (hB : IsClosed B) (hBp : ∀ x ∈ B, p x ∈ e.symm '' Metric.closedBall 0 1)
    (hφ0 : ∀ x, φ 0 x = x) (hsupp : ∀ v x, φ v x ≠ x → x ∈ B) :
    IsLocalFamily p e 1 fun v i q => φ v (g i q) := by
  intro i s
  by_cases hx : g i (s, 0) ∈ B
  · refine Or.inr fun u _ => hBp _ ?_
    show φ u (g i (s, 0)) ∈ B
    by_cases hfix : φ u (g i (s, 0)) = g i (s, 0)
    · rw [hfix]
      exact hx
    · by_contra hy
      have h2 : φ u (φ u (g i (s, 0))) = φ u (g i (s, 0)) := by
        by_contra h'
        exact hy (hsupp u _ h')
      exact hfix ((φ u).injective h2)
  · refine Or.inl fun u _ => ?_
    have hcont : Continuous fun t : ℝ => g i (s, t) :=
      (hg.1 i).continuous.comp (continuous_const.prodMk continuous_id)
    have hev : ∀ᶠ t in 𝓝 (0 : ℝ), g i (s, t) ∈ Bᶜ :=
      hcont.continuousAt.preimage_mem_nhds (hB.isOpen_compl.mem_nhds hx)
    filter_upwards [hev] with t ht
    show φ u (g i (s, t)) = φ 0 (g i (s, t))
    rw [hφ0]
    by_contra hne
    exact ht (hsupp u _ hne)

/-- **Invariance.**  Along a smooth family of band germs with regular ends the value is the same at
both ends. -/
theorem IsGermFamily.isValue_eq [T2Space M] [T2Space F] {o : Manifold.Orientation I M}
    {p : M → F} (hp : IsSmoothlyFibred o p) (hT : ∀ C, Surface.BoundsSmoothDisk C → T C) {n : ℕ}
    {G : ℝ → Fin n → ℝ × ℝ → M} (hG : IsGermFamily I G) (h0 : IsRegularGerm o p (G 0))
    (h1 : IsRegularGerm o p (G 1)) {x₀ x₁ : LoopSkein T R A (∅ : Set F)}
    (hx₀ : IsValue R A T o p (G 0) x₀) (hx₁ : IsValue R A T o p (G 1) x₁) : x₀ = x₁ := by
  -- if `M` is empty there are no curves
  rcases isEmpty_or_nonempty M with hM | hM
  · have h01 : G 1 = G 0 := funext fun i => funext fun q => (hM.false (G 0 i q)).elim
    rw [h01] at hx₁
    exact IsValue.unique hp h0 hx₀ hx₁
  obtain ⟨N, K, e, ψ, C, U, hK0, hKstep, hKN, hloc⟩ :=
    exists_chain_local_of_isBandGerm hp.1 hG.1 hG.2
  have hu0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := Set.left_mem_Icc.2 zero_le_one
  have hu1 : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := Set.right_mem_Icc.2 zero_le_one
  -- the junction germs are band germs
  have hgerm : ∀ j : Fin (N + 1), IsBandGerm I (K j 0) := by
    intro j
    rcases Nat.lt_or_ge (j : ℕ) N with hj | hj
    · exact (hloc j hj).1.2 0 hu0
    · have hjN : (j : ℕ) = N := le_antisymm (Nat.lt_succ_iff.1 j.2) hj
      rw [hjN, hKN]
      exact hG.2 1 hu1
  -- general position of all the junction germs by one chain of diffeomorphisms
  obtain ⟨L, Θ, hΘ0, hchain, hsmallm, hreg, hkeep⟩ :=
    exists_chain_diffeomorph_isRegularGerm hp.1 (g := fun j : Fin (N + 1) => K j 0) hgerm
      (Q := ∅) (W := ∅) isClosed_empty le_rfl (fun j => isRegularGermOver_empty o p _)
      (K := fun k : Fin N => C k) (U := fun k : Fin N => U k)
      (fun k => (hloc k k.2).2.2.1) (fun k => (hloc k k.2).2.2.2.1)
      (fun k => (hloc k k.2).2.2.2.2.1)
  have hsmall : ∀ k : Fin N, Θ L '' C k ⊆ U k := fun k => hsmallm L le_rfl k
  -- a regular germ has the same value as its images along the chain
  have hends : ∀ (g : Fin n → ℝ × ℝ → M) (x : LoopSkein T R A (∅ : Set F)),
      (∀ m ≤ L, IsRegularGerm o p fun i q => Θ m (g i q)) → IsValue R A T o p g x →
      ∀ m ≤ L, IsValue R A T o p (fun i q => Θ m (g i q)) x := by
    intro g x hgreg hx m
    induction m with
    | zero =>
      intro _
      have hfun : (fun i q => Θ 0 (g i q)) = g := funext fun i => funext fun q => hΘ0 _
      rw [hfun]
      exact hx
    | succ m ih =>
      intro hm
      have hm' : m < L := hm
      obtain ⟨e', ψ', B, φ, hchart, hBc, hBp, hφsm, hφ0, hsupp, -, -, hΘs, -, -⟩ := hchain m hm'
      have hxm := ih hm'.le
      have hrm := hgreg m hm'.le
      have hrm1 := hgreg (m + 1) hm
      obtain ⟨y, hy⟩ := hrm1.exists_isValue (R := R) (A := A) (T := T) hp
      have hfam := hrm.1.isGermFamily_diffeomorph hφsm (τ := fun v => v) contDiff_id
      have hl := isLocalFamily_of_support (p := p) (e := e') hrm.1 hBc hBp hφ0 hsupp
      have hf0 : (fun i q => φ 0 (Θ m (g i q))) = fun i q => Θ m (g i q) :=
        funext fun i => funext fun q => hφ0 _
      have hf1 : (fun i q => φ 1 (Θ m (g i q))) = fun i q => Θ (m + 1) (g i q) :=
        funext fun i => funext fun q => (hΘs _).symm
      have hxy : x = y := IsGermFamily.isValue_eq_of_local hp hT hchart hfam hl
        (by rw [hf0]; exact hrm) (by rw [hf1]; exact hrm1) (by rw [hf0]; exact hxm)
        (by rw [hf1]; exact hy)
      rw [hxy]
      exact hy
  -- the images of the junction germs under the last diffeomorphism all have the value `x₀`
  have h0' : IsRegularGerm o p (K (0 : Fin (N + 1)) 0) := by
    show IsRegularGerm o p (K 0 0)
    rw [hK0]
    exact h0
  have hmid : ∀ k ≤ N, IsValue R A T o p (fun i q => Θ L (K k 0 i q)) x₀ := by
    intro k
    induction k with
    | zero =>
      intro _
      exact hends (K 0 0) x₀ (hkeep 0 h0') (by rw [hK0]; exact hx₀) L le_rfl
    | succ k ih =>
      intro hk
      have hk' : k < N := hk
      obtain ⟨hfam, hchart, -, -, -, hUp, hor⟩ := hloc k hk'
      have hxk := ih hk'.le
      have hrk := hreg ⟨k, Nat.lt_succ_of_lt hk'⟩
      have hrk1 := hreg ⟨k + 1, Nat.succ_lt_succ hk'⟩
      obtain ⟨y, hy⟩ := hrk1.exists_isValue (R := R) (A := A) (T := T) hp
      have hfam' := IsGermFamily.comp_diffeomorph (G := K k) hfam (Θ L)
      have hor' : ∀ i s, (∀ u ∈ Set.Icc (0 : ℝ) 1, ∀ t,
          Θ L (K k u i (s, t)) = Θ L (K k 0 i (s, t))) ∨
          ∀ u ∈ Set.Icc (0 : ℝ) 1, Θ L (K k u i (s, 0)) ∈ U k := by
        intro i s
        rcases hor i s with h | h
        · exact Or.inl fun u hu t => congrArg (Θ L) (h u hu t)
        · exact Or.inr fun u hu => hsmall ⟨k, hk'⟩ ⟨_, h u hu, rfl⟩
      have hl := isLocalFamily_of_forall_or (p := p) (e := e k)
        (G := fun u i q => Θ L (K k u i q)) hUp hor'
      have hf1 : (fun i q => Θ L (K k 1 i q)) = fun i q => Θ L (K (k + 1) 0 i q) := by
        rw [hKstep k hk']
      have hxy : x₀ = y := IsGermFamily.isValue_eq_of_local hp hT hchart hfam' hl
        hrk (by rw [hf1]; exact hrk1) hxk (by rw [hf1]; exact hy)
      rw [hxy]
      exact hy
  -- the other end
  have h1' : IsRegularGerm o p (K (Fin.last N) 0) := by
    show IsRegularGerm o p (K N 0)
    rw [hKN]
    exact h1
  have hend1 : IsValue R A T o p (fun i q => Θ L (K N 0 i q)) x₁ :=
    hends (K N 0) x₁ (hkeep (Fin.last N) h1') (by rw [hKN]; exact hx₁) L le_rfl
  exact IsValue.unique hp (hreg (Fin.last N)) (hmid N le_rfl) hend1

end Skein.Fibred
