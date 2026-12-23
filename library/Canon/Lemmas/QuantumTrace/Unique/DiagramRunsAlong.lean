/-
Diagrams whose curves run along the curves of another diagram outside a region: they are
diagrams, with fewer crossings when the region contains a crossing.
-/
import Canon.Lemmas.QuantumTrace.Unique.DiagramParam

/-!
# Diagrams which run along a diagram outside a region

The smoothing of a crossing of a diagram of a stated tangle changes the diagram in a small
region around the crossing.  Outside the region the curves of the new diagram run along the
curves of the old one, and inside the region the new curves do not cross.  This file shows
that such curves form a diagram again, whose crossings are crossings of the old diagram outside
the region.

The comparison is made with heights: the curves of both diagrams carry heights, the heights of
the new diagram separate the times at which its curves pass through one point, and every time
of a new curve outside the region has a time of an old curve with the same point and height
along which the new curve runs.

## Main results

* `Skein.IsTangleDiagram.of_runsAlong`: curves which run along a diagram outside a region, and
  do not cross in the region, form a diagram, whose crossings are crossings of the old diagram
  outside the region.
* `Skein.IsTangleDiagram.ncard_diagramCrossings_lt_of_subset`: such a diagram has fewer
  crossings, when the region contains a crossing of the old diagram.
-/

open scoped Manifold ContDiff Topology
open Set Filter

noncomputable section

namespace Skein

variable {S : Type*} [TopologicalSpace S] {F E : Type*} {n m n' m' : ℕ}
  {lam : Surface.IdealTriangulation S F E}

/-- Two differentiable curves of which the first, at times arbitrarily close to `τ`, is the
second run at the speed `w` from the time `τ₀` on, have the same point at these times, and the
velocity of the first is `w` times the velocity of the second. -/
theorem eq_and_deriv_eq_smul_of_frequently_eq {γ γ₀ : ℝ → Fin 3 → ℝ} {τ τ₀ w : ℝ}
    (hγ : DifferentiableAt ℝ γ τ) (hγ₀ : DifferentiableAt ℝ γ₀ τ₀)
    (h : ∃ᶠ s in 𝓝[≠] τ, γ s = γ₀ (τ₀ + w * (s - τ))) :
    γ τ = γ₀ τ₀ ∧ deriv γ τ = w • deriv γ₀ τ₀ := by
  have hl : HasDerivAt (fun s : ℝ => τ₀ + w * (s - τ)) w τ := by
    have h1 : HasDerivAt (fun s : ℝ => s - τ) 1 τ := (hasDerivAt_id τ).sub_const τ
    simpa using (h1.const_mul w).const_add τ₀
  have hτ₀ : τ₀ + w * (τ - τ) = τ₀ := by ring
  have hδ : HasDerivAt (fun s : ℝ => γ₀ (τ₀ + w * (s - τ))) (w • deriv γ₀ τ₀) τ := by
    have h2 : HasDerivAt γ₀ (deriv γ₀ τ₀) (τ₀ + w * (τ - τ)) := by
      rw [hτ₀]
      exact hγ₀.hasDerivAt
    exact HasDerivAt.scomp τ h2 hl
  have hpt : γ τ = γ₀ τ₀ := by
    have h1 : Tendsto γ (𝓝[≠] τ) (𝓝 (γ τ)) := hγ.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have h2 : Tendsto (fun s : ℝ => γ₀ (τ₀ + w * (s - τ))) (𝓝[≠] τ) (𝓝 (γ₀ (τ₀ + w * (τ - τ)))) :=
      hδ.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have h3 := tendsto_nhds_unique_of_frequently_eq h1 h2 h
    rwa [hτ₀] at h3
  refine ⟨hpt, ?_⟩
  have h1 : Tendsto (slope γ τ) (𝓝[≠] τ) (𝓝 (deriv γ τ)) :=
    hasDerivAt_iff_tendsto_slope.1 hγ.hasDerivAt
  have h2 : Tendsto (slope (fun s : ℝ => γ₀ (τ₀ + w * (s - τ))) τ) (𝓝[≠] τ)
      (𝓝 (w • deriv γ₀ τ₀)) := hasDerivAt_iff_tendsto_slope.1 hδ
  refine tendsto_nhds_unique_of_frequently_eq h1 h2 (h.mono fun s hs => ?_)
  simp only [slope, vsub_eq_sub]
  rw [hs, hpt, hτ₀]

/-- The curves of a diagram are differentiable. -/
theorem differentiable_diagramCurve {side : F → Fin 3 → E} {f : Fin m → F}
    {y : Fin n → ℝ → Fin 3 → ℝ} {x : Fin m → ℝ → Fin 3 → ℝ} (hloop : ∀ i, IsFaceLoop (y i))
    (hstrand : ∀ j, IsFaceStrand side (f j) (x j)) (k : Fin n ⊕ Fin m) :
    Differentiable ℝ (diagramCurve y x k) := by
  rcases k with i | j
  · exact differentiable_pi.2 fun c => ((hloop i).contDiff c).differentiable (by simp)
  · exact differentiable_pi.2 fun c => ((hstrand j).contDiff c).differentiable (by simp)

/-- The velocity of a curve of a diagram is not zero at the times of its interval. -/
theorem deriv_diagramCurve_ne_zero {side : F → Fin 3 → E} {f : Fin m → F}
    {y : Fin n → ℝ → Fin 3 → ℝ} {x : Fin m → ℝ → Fin 3 → ℝ} (hloop : ∀ i, IsFaceLoop (y i))
    (hstrand : ∀ j, IsFaceStrand side (f j) (x j)) (k : Fin n ⊕ Fin m) {τ : ℝ}
    (hτ : τ ∈ diagramDom n m k) : deriv (diagramCurve y x k) τ ≠ 0 := by
  intro h0
  have hpi : ∀ c : Fin 3, deriv (fun s => diagramCurve y x k s c) τ = 0 := by
    intro c
    have h1 := deriv_pi (x := τ) (φ := fun s c => diagramCurve y x k s c) fun c =>
      (differentiable_pi.1 (differentiable_diagramCurve hloop hstrand k) c).differentiableAt
    have h2 : deriv (fun s c => diagramCurve y x k s c) τ = 0 := h0
    rw [h2] at h1
    exact (congrFun h1 c).symm
  rcases k with i | j
  · obtain ⟨c, hc⟩ := (hloop i).deriv_ne τ
    exact hc (hpi c)
  · obtain ⟨c, hc⟩ := (hstrand j).deriv_ne τ hτ
    exact hc (hpi c)

/-- **Curves which run along a diagram outside a region form a diagram.**  Let `y`, `x` be the
curves of a diagram with the heights `η`, and let `y'`, `x'` be regular closed curves and
collared strands with the heights `η'` such that: the heights `η'` separate the times at which
the new curves pass through one point, and no such point lies in the region `U`; and for every
time `τ` of a new curve whose point lies outside `U` there is a time `τ₀` of an old curve of the
same face, with the same height, such that at times arbitrarily close to `τ` the new curve is
the old curve run from `τ₀` on at a constant speed.  Then the new curves form a diagram, and its
crossings are crossings of the old diagram outside `U`. -/
theorem IsTangleDiagram.of_runsAlong {g : Fin n → F} {y : Fin n → ℝ → Fin 3 → ℝ}
    {f : Fin m → F} {x : Fin m → ℝ → Fin 3 → ℝ} {g' : Fin n' → F}
    {y' : Fin n' → ℝ → Fin 3 → ℝ} {f' : Fin m' → F} {x' : Fin m' → ℝ → Fin 3 → ℝ}
    (hd : IsTangleDiagram lam g y f x) (hloop : ∀ i, IsFaceLoop (y' i))
    (hstrand : ∀ j, IsFaceStrand lam.side (f' j) (x' j))
    (hcollar : ∀ (j : Fin m') (b : Bool), ∃ (k : Fin 3) (t c δ : ℝ), 0 < c ∧ 0 < δ ∧
      ∀ τ ∈ Icc (0 : ℝ) 1, |τ - endParam b| ≤ δ →
        x' j τ = Surface.collarPoint k t (c * |τ - endParam b|))
    {η : Fin n ⊕ Fin m → ℝ → ℝ} (hper : ∀ i τ, η (Sum.inl i) (τ + 1) = η (Sum.inl i) τ)
    {η' : Fin n' ⊕ Fin m' → ℝ → ℝ} {U : Set (F × (Fin 3 → ℝ))}
    (hsep : ∀ (k k' : Fin n' ⊕ Fin m') (τ τ' : ℝ), τ ∈ diagramDom n' m' k →
      τ' ∈ diagramDom n' m' k' → (k, τ) ≠ (k', τ') →
      diagramFace g' f' k = diagramFace g' f' k' →
      diagramCurve y' x' k τ = diagramCurve y' x' k' τ' →
      η' k τ ≠ η' k' τ' ∧ (diagramFace g' f' k, diagramCurve y' x' k τ) ∉ U)
    (hold : ∀ (k : Fin n' ⊕ Fin m') (τ : ℝ), τ ∈ diagramDom n' m' k →
      (diagramFace g' f' k, diagramCurve y' x' k τ) ∉ U →
      ∃ (k₀ : Fin n ⊕ Fin m) (τ₀ w : ℝ), τ₀ ∈ KRel.coreDom (n := n) (m := m) k₀ ∧
        diagramFace g f k₀ = diagramFace g' f' k ∧ η k₀ τ₀ = η' k τ ∧
        ∃ᶠ s in 𝓝[≠] τ, diagramCurve y' x' k s = diagramCurve y x k₀ (τ₀ + w * (s - τ))) :
    IsTangleDiagram lam g' y' f' x' ∧
      diagramCrossings g' y' f' x' ⊆ diagramCrossings g y f x \ U := by
  -- every time of a new curve outside the region has a time of an old curve
  have key : ∀ (k : Fin n' ⊕ Fin m') (τ : ℝ), τ ∈ diagramDom n' m' k →
      (diagramFace g' f' k, diagramCurve y' x' k τ) ∉ U →
      ∃ (k₀ : Fin n ⊕ Fin m) (τ₀ w : ℝ), τ₀ ∈ diagramDom n m k₀ ∧ w ≠ 0 ∧
        diagramFace g f k₀ = diagramFace g' f' k ∧ η k₀ τ₀ = η' k τ ∧
        diagramCurve y x k₀ τ₀ = diagramCurve y' x' k τ ∧
        deriv (diagramCurve y' x' k) τ = w • deriv (diagramCurve y x k₀) τ₀ := by
    intro k τ hτ hU
    obtain ⟨k₀, τ₀, w, hτ₀, hface, hη, hfr⟩ := hold k τ hτ hU
    obtain ⟨hpt, hder⟩ := eq_and_deriv_eq_smul_of_frequently_eq
      (differentiable_diagramCurve hloop hstrand k τ)
      (differentiable_diagramCurve hd.isFaceLoop hd.isFaceStrand k₀ τ₀) hfr
    have hw : w ≠ 0 := by
      rintro rfl
      rw [zero_smul] at hder
      exact deriv_diagramCurve_ne_zero hloop hstrand k hτ hder
    rcases k₀ with i | j
    · -- a closed curve: reduce the time to its period
      have hyper : Function.Periodic (y i) 1 := (hd.isFaceLoop i).periodic
      have hηper : Function.Periodic (η (Sum.inl i)) 1 := hper i
      have hfract : ∀ u : ℝ, y i (Int.fract τ₀ + u) = y i (τ₀ + u) := by
        intro u
        have h1 := hyper.sub_int_mul_eq (x := τ₀ + u) ⌊τ₀⌋
        rw [← h1, mul_one, ← Int.self_sub_floor]
        congr 1
        ring
      have hfr' : ∃ᶠ s in 𝓝[≠] τ, diagramCurve y' x' k s =
          diagramCurve y x (Sum.inl i) (Int.fract τ₀ + w * (s - τ)) :=
        hfr.mono fun s hs => hs.trans (hfract _).symm
      obtain ⟨hpt', hder'⟩ := eq_and_deriv_eq_smul_of_frequently_eq
        (differentiable_diagramCurve hloop hstrand k τ)
        (differentiable_diagramCurve hd.isFaceLoop hd.isFaceStrand (Sum.inl i) (Int.fract τ₀))
        hfr'
      refine ⟨Sum.inl i, Int.fract τ₀, w, ⟨Int.fract_nonneg τ₀, Int.fract_lt_one τ₀⟩, hw, hface,
        ?_, hpt'.symm, hder'⟩
      rw [← hη]
      have h1 := hηper.sub_int_mul_eq (x := τ₀) ⌊τ₀⌋
      rw [mul_one] at h1
      exact h1
    · exact ⟨Sum.inr j, τ₀, w, hτ₀, hw, hface, hη, hpt.symm, hder⟩
  -- two times of the new curves at one point have two times of the old curves at that point
  have pair : ∀ (k k' : Fin n' ⊕ Fin m') (τ τ' : ℝ), τ ∈ diagramDom n' m' k →
      τ' ∈ diagramDom n' m' k' → (k, τ) ≠ (k', τ') →
      diagramFace g' f' k = diagramFace g' f' k' →
      diagramCurve y' x' k τ = diagramCurve y' x' k' τ' →
      (diagramFace g' f' k, diagramCurve y' x' k τ) ∉ U ∧
      ∃ (k₀ k₀' : Fin n ⊕ Fin m) (τ₀ τ₀' w w' : ℝ), τ₀ ∈ diagramDom n m k₀ ∧
        τ₀' ∈ diagramDom n m k₀' ∧ (k₀, τ₀) ≠ (k₀', τ₀') ∧ w ≠ 0 ∧ w' ≠ 0 ∧
        diagramFace g f k₀ = diagramFace g' f' k ∧ diagramFace g f k₀' = diagramFace g' f' k' ∧
        diagramCurve y x k₀ τ₀ = diagramCurve y' x' k τ ∧
        diagramCurve y x k₀' τ₀' = diagramCurve y' x' k' τ' ∧
        deriv (diagramCurve y' x' k) τ = w • deriv (diagramCurve y x k₀) τ₀ ∧
        deriv (diagramCurve y' x' k') τ' = w' • deriv (diagramCurve y x k₀') τ₀' := by
    intro k k' τ τ' hτ hτ' hne hface hcurve
    obtain ⟨hηne, hU⟩ := hsep k k' τ τ' hτ hτ' hne hface hcurve
    have hU' : (diagramFace g' f' k', diagramCurve y' x' k' τ') ∉ U := by
      rw [← hface, ← hcurve]
      exact hU
    obtain ⟨k₀, τ₀, w, hτ₀, hw, hf₀, hη₀, hpt₀, hder₀⟩ := key k τ hτ hU
    obtain ⟨k₀', τ₀', w', hτ₀', hw', hf₀', hη₀', hpt₀', hder₀'⟩ := key k' τ' hτ' hU'
    refine ⟨hU, k₀, k₀', τ₀, τ₀', w, w', hτ₀, hτ₀', ?_, hw, hw', hf₀, hf₀', hpt₀, hpt₀', hder₀,
      hder₀'⟩
    intro he
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
    exact hηne (hη₀.symm.trans hη₀')
  have hsub : diagramCrossings g' y' f' x' ⊆ diagramCrossings g y f x \ U := by
    rintro P ⟨k, k', τ, τ', hτ, hτ', hne, hP, hP'⟩
    have hface : diagramFace g' f' k = diagramFace g' f' k' :=
      (congrArg Prod.fst hP).trans (congrArg Prod.fst hP').symm
    have hcurve : diagramCurve y' x' k τ = diagramCurve y' x' k' τ' :=
      (congrArg Prod.snd hP).trans (congrArg Prod.snd hP').symm
    obtain ⟨hU, k₀, k₀', τ₀, τ₀', w, w', hτ₀, hτ₀', hne₀, -, -, hf₀, hf₀', hpt₀, hpt₀', -, -⟩ :=
      pair k k' τ τ' hτ hτ' hne hface hcurve
    refine ⟨⟨k₀, k₀', τ₀, τ₀', hτ₀, hτ₀', hne₀, ?_, ?_⟩, ?_⟩
    · rw [hf₀, hpt₀]
      exact hP
    · rw [hf₀', hpt₀']
      exact hP'
    · rw [← hP]
      exact hU
  refine ⟨⟨hloop, hstrand, hcollar, hd.finite.subset (hsub.trans sdiff_subset), ?_, ?_⟩, hsub⟩
  · -- transversality
    intro k k' τ τ' hτ hτ' hne hface hcurve
    obtain ⟨-, k₀, k₀', τ₀, τ₀', w, w', hτ₀, hτ₀', hne₀, hw, hw', hf₀, hf₀', hpt₀, hpt₀', hder₀,
      hder₀'⟩ := pair k k' τ τ' hτ hτ' hne hface hcurve
    have hind := hd.transverse k₀ k₀' τ₀ τ₀' hτ₀ hτ₀' hne₀ (hf₀.trans (hface.trans hf₀'.symm))
      (hpt₀.trans (hcurve.trans hpt₀'.symm))
    rw [hder₀, hder₀']
    rw [LinearIndependent.pair_iff] at hind ⊢
    intro s t hst
    have h1 := hind (s * w) (t * w') (by rw [mul_smul, mul_smul]; exact hst)
    exact ⟨(mul_eq_zero.1 h1.1).resolve_right hw, (mul_eq_zero.1 h1.2).resolve_right hw'⟩
  · -- no triple points
    intro k k' k'' τ τ' τ'' hτ hτ' hτ'' hface hface' hcurve hcurve'
    by_contra hcon
    push Not at hcon
    obtain ⟨hne, hne', hne''⟩ := hcon
    obtain ⟨hη1, hU⟩ := hsep k k' τ τ' hτ hτ' hne hface hcurve
    obtain ⟨hη2, hU'⟩ := hsep k' k'' τ' τ'' hτ' hτ'' hne' hface' hcurve'
    obtain ⟨hη3, -⟩ := hsep k k'' τ τ'' hτ hτ'' hne'' (hface.trans hface')
      (hcurve.trans hcurve')
    have hU'' : (diagramFace g' f' k'', diagramCurve y' x' k'' τ'') ∉ U := by
      rw [← hface', ← hcurve']
      exact hU'
    obtain ⟨k₀, τ₀, w, hτ₀, -, hf₀, hη₀, hpt₀, -⟩ := key k τ hτ hU
    obtain ⟨k₀', τ₀', w', hτ₀', -, hf₀', hη₀', hpt₀', -⟩ := key k' τ' hτ' hU'
    obtain ⟨k₀'', τ₀'', w'', hτ₀'', -, hf₀'', hη₀'', hpt₀'', -⟩ := key k'' τ'' hτ'' hU''
    rcases hd.double k₀ k₀' k₀'' τ₀ τ₀' τ₀'' hτ₀ hτ₀' hτ₀'' (hf₀.trans (hface.trans hf₀'.symm))
      (hf₀'.trans (hface'.trans hf₀''.symm)) (hpt₀.trans (hcurve.trans hpt₀'.symm))
      (hpt₀'.trans (hcurve'.trans hpt₀''.symm)) with he | he | he
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
      exact hη1 (hη₀.symm.trans hη₀')
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
      exact hη2 (hη₀'.symm.trans hη₀'')
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
      exact hη3 (hη₀.symm.trans hη₀'')

/-- **Smoothing a crossing lowers the number of crossings.**  Curves whose crossings are
crossings of a diagram outside a region have fewer crossings than the diagram, when the region
contains one of its crossings. -/
theorem IsTangleDiagram.ncard_diagramCrossings_lt_of_subset {g : Fin n → F}
    {y : Fin n → ℝ → Fin 3 → ℝ} {f : Fin m → F} {x : Fin m → ℝ → Fin 3 → ℝ} {g' : Fin n' → F}
    {y' : Fin n' → ℝ → Fin 3 → ℝ} {f' : Fin m' → F} {x' : Fin m' → ℝ → Fin 3 → ℝ}
    (hd : IsTangleDiagram lam g y f x) {U : Set (F × (Fin 3 → ℝ))}
    (hsub : diagramCrossings g' y' f' x' ⊆ diagramCrossings g y f x \ U)
    {P : F × (Fin 3 → ℝ)} (hP : P ∈ diagramCrossings g y f x) (hPU : P ∈ U) :
    (diagramCrossings g' y' f' x').ncard < (diagramCrossings g y f x).ncard := by
  refine Set.ncard_lt_ncard ⟨hsub.trans sdiff_subset, fun h => ?_⟩ hd.finite
  exact (hsub (h hP)).2 hPU

end Skein
