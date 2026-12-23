/-
The primitive of a closed twisted form on pairs of points, with its value on the diagonal.
-/
import Canon.Lemmas.Gauge.AxelrodSinger.Family.Primitive

/-!
# Primitives on pairs of points

Around an acyclic flat connection a closed twisted two-form on pairs of distinct points with a value
on the diagonal is the derivative of a twisted one-form with a value there: near the diagonal by the
contraction along the segments, what is left extends to all pairs, where closed twisted two-forms
are exact.  No contraction with the bracket is asked to vanish.

## Main results

* `StatementNotions.AxelrodSinger.exists_primitive`.
-/

open MulOpposite Set Filter Manifold Gauge Gauge.AxelrodSinger
open scoped Manifold ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace StatementNotions.AxelrodSinger

/-- Three-space. -/
private abbrev E₃ : Type := EuclideanSpace ℝ (Fin 3)

/-- The model of pairs of points. -/
private abbrev I₂ : ModelWithCorners ℝ (E₃ × E₃) (ModelProd E₃ E₃) := (𝓡 3).prod (𝓡 3)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G]
  [LieGroup I ∞ G]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {P : PrincipalBundle G M} [ChartedSpace H' P.E]
  [IsManifold I' ∞ P.E]
  {hP : P.IsSmooth (𝓡 3) I I'} {Θ : P.flatConnections I I' hP} {B : LinearMap.BilinForm ℝ E}
  {τ : (p : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace (𝓡 3) p}

/-- **Primitives.**  A closed twisted two-form on pairs of distinct points with a value on the
diagonal has a primitive with a value there. -/
theorem exists_primitive (C : Collar τ)
    (hsec : ∀ x : M, ∃ (U : Set M) (s : M → P.E), IsParallelSection Θ U s ∧ x ∈ U)
    (hΘ : IsAcyclic Θ)
    (hB : B.IsSymm ∧ (∀ x, x ≠ 0 → 0 < B x x) ∧ IsInvariantUnderAdjointAction I G B)
    {D : P.E → P.E → (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) [⋀^Fin 2]→L[ℝ]
      (E →L[ℝ] E →L[ℝ] ℝ)}
    {σ : P.E → EuclideanSpace ℝ (Fin 3) [⋀^Fin 2]→L[ℝ] (E →L[ℝ] E →L[ℝ] ℝ)}
    (hD : IsTwistedOn Θ (distinctPairs M) D) (hd : IsTwistedDerivOn Θ (distinctPairs M) D 0)
    (hσe : ∀ (a : G) (p : P.E) (v : Fin 2 → EuclideanSpace ℝ (Fin 3)) (ξ ζ : E),
      σ (op a • p) v ξ ζ = σ p v (adjointMap I a ξ) (adjointMap I a ζ))
    (hv : HasDiagonalValue Θ D σ) :
    ∃ (μ : P.E → P.E → (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) [⋀^Fin 1]→L[ℝ]
        (E →L[ℝ] E →L[ℝ] ℝ))
      (β : P.E → EuclideanSpace ℝ (Fin 3) [⋀^Fin 1]→L[ℝ] (E →L[ℝ] E →L[ℝ] ℝ)),
      IsTwistedOn Θ (distinctPairs M) μ ∧ IsTwistedDerivOn Θ (distinctPairs M) μ D ∧
        HasDiagonalValue Θ μ β ∧ IsDiagonalForm Θ β ∧ IsDiagonalDeriv Θ β σ := by
  obtain ⟨hσ, hσd⟩ := hv.isDiagonalForm hD hd hσe
  obtain ⟨S, hS, hSv, hSd⟩ := C.exists_transportedForm hσ
  obtain ⟨K, hK, hKd, hKv⟩ := C.exists_twistedContraction hD hd hσ hv hS hSv
  obtain ⟨χ, hχ, hχs, hχ1⟩ := exists_diagonalCutoff M
    (Collar.isOpen_transportDomain (C := C) (Θ := Θ)) (Collar.mem_transportDomain_self hsec)
  have hKχ : IsTwistedOn Θ (distinctPairs M) (scaledPair χ K) :=
    hK.scaled isOpen_distinctPairs hχ hχs
  obtain ⟨D', hD', hDd'⟩ := exists_twistedDeriv hsec isOpen_distinctPairs hKχ
  have hd2 : IsTwistedDerivOn Θ (distinctPairs M) (D - D') 0 := by
    have h := IsTwistedDerivOn.sub hD hD' hd (hDd'.deriv_zero isOpen_distinctPairs hKχ)
    rwa [sub_zero] at h
  set V := interior {z | χ z = 1} ∩ C.transportDomain Θ
  have hVdiag : ∀ y, (y, y) ∈ V := fun y =>
    ⟨mem_interior_iff_mem_nhds.2 (hχ1 y), Collar.mem_transportDomain_self hsec y⟩
  have heV : ∀ p q, P.proj p ≠ P.proj q → (P.proj p, P.proj q) ∈ V →
      (D - D') p q = S p q := by
    intro p q hne hV
    obtain ⟨U, s, hs, h1⟩ := hsec (P.proj p)
    obtain ⟨W, t, ht, h2⟩ := hsec (P.proj q)
    refine (hD.sub hD').equivariant.eq_of_pairComponent hS.equivariant (s := s) (t := t)
      (z := (P.proj p, P.proj q)) (hs.2.2 _ h1).1 (ht.2.2 _ h2).1 (fun ξ ζ => ?_) rfl rfl
    have hev : ∀ᶠ w in 𝓝 (P.proj p, P.proj q),
        pairComponent (scaledPair χ K) s t ξ ζ w = pairComponent K s t ξ ζ w := by
      filter_upwards [isOpen_interior.mem_nhds hV.1,
        (hs.1.prod ht.1).mem_nhds (show (P.proj p, P.proj q) ∈ U ×ˢ W from ⟨h1, h2⟩)]
        with w hw hw'
      have hw1 : w ∈ {z | χ z = 1} := interior_subset hw
      rw [pairComponent_scaledPair χ (hs.2.2 _ hw'.1).1 (ht.2.2 _ hw'.2).1, show χ w = 1 from hw1,
        one_smul]
    have h := (hDd' U W s t hs ht ξ ζ _ ⟨⟨h1, h2⟩, hne⟩).symm.trans
      ((extDeriv_congr_of_eventuallyEq hev).trans
        (hKd U W s t hs ht ξ ζ _ ⟨⟨h1, h2⟩, hne, hV.2⟩))
    refine ContinuousAlternatingMap.ext fun v => ?_
    have h' := congrArg (fun A : (E₃ × E₃) [⋀^Fin 2]→L[ℝ] ℝ => A v) h
    show D (s (P.proj p)) (t (P.proj q)) v ξ ζ - D' (s (P.proj p)) (t (P.proj q)) v ξ ζ = _
    rw [show D' (s (P.proj p)) (t (P.proj q)) v ξ ζ =
      D (s (P.proj p)) (t (P.proj q)) v ξ ζ - S (s (P.proj p)) (t (P.proj q)) v ξ ζ from h',
      sub_sub_cancel]
    rfl
  obtain ⟨D₃, hD₃, hD₃d, hD₃off, hD₃diag⟩ := C.exists_extension hsec (hD.sub hD') hd2 hS
    (hSd hσd) (isOpen_interior.inter (Collar.isOpen_transportDomain (C := C) (Θ := Θ))) hVdiag
    inter_subset_right heV
  obtain ⟨M₂, hM₂, hM₂d⟩ := exists_twisted_primitive hsec hΘ hB hD₃ hD₃d
  refine ⟨scaledPair χ K + M₂, diagonalRestriction M₂, hKχ.add (hM₂.mono (subset_univ _)), ?_, ?_,
    hM₂.isDiagonalForm, ?_⟩
  · have h := IsTwistedDerivOn.add hKχ (hM₂.mono (subset_univ _)) hDd' (hM₂d.mono (subset_univ _))
    intro U W s t hs ht ξ ζ z hz
    rw [h U W s t hs ht ξ ζ z hz]
    refine ContinuousAlternatingMap.ext fun v => ?_
    show D' (s z.1) (t z.2) v ξ ζ + D₃ (s z.1) (t z.2) v ξ ζ = D (s z.1) (t z.2) v ξ ζ
    rw [hD₃off _ _ (by rw [(hs.2.2 _ hz.1.1).1, (ht.2.2 _ hz.1.2).1]; exact hz.2)]
    show D' (s z.1) (t z.2) v ξ ζ +
      (D (s z.1) (t z.2) v ξ ζ - D' (s z.1) (t z.2) v ξ ζ) = _
    ring
  · intro x₀ U s hs ξ ζ
    refine ((hKv χ hχ hχs x₀ U s hs ξ ζ).add
      (hM₂.hasDiagonalValue x₀ U s hs ξ ζ)).congr_value fun q _ _ => ?_
    ext w
    show pointValue x₀ (diagComponent 0 s ξ ζ) q (fun i => polarFace (w i)) + _ = _
    rw [show pointValue x₀ (diagComponent 0 s ξ ζ) q (fun i => polarFace (w i)) = 0 from rfl,
      zero_add]
    rfl
  · intro U s hs ξ ζ y hy
    rw [hM₂d.isDiagonalDeriv hM₂ U s hs ξ ζ y hy]
    have h1 : pairComponent D₃ s s ξ ζ (y, y) =
        Manifold.pullback I₂ (𝓡 3) Prod.fst (diagComponent σ s ξ ζ) (y, y) := by
      rw [← hSv U s hs (y, y) (Collar.mem_segmentSet_self hy)]
      refine ContinuousAlternatingMap.ext fun v => ?_
      show D₃ (s y) (s y) v ξ ζ = S (s y) (s y) v ξ ζ
      rw [hD₃diag]
    rw [diagComponent_diagonalRestriction,
      pullback_apply_congr (f := fun y : M => (y, y)) (η' := Manifold.pullback I₂ (𝓡 3) Prod.fst
        (diagComponent σ s ξ ζ)) h1]
    exact pullback_fst_diagonal _ y

end StatementNotions.AxelrodSinger

end
