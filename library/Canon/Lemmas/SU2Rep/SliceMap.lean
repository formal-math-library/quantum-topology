/-
The map (relator, slice, trace functions) on the parameters of the family of representations of a
free group, and its inverse near the base point.
-/
import Canon.Lemmas.SU2Rep.WordFamily
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.LineDeriv.Basic

/-!
# The slice map and its local inverse

For a tuple `A` of matrices of `SU(2)` indexed by the letters `a i`, `b i`, a linear map `L` and
words `w j`, the *slice map* sends the parameter `x` of the family `SU2Rep.wordFamily A x` to

* the coordinates of the `su(2)`-part of the image of the relator of the surface group,
* the image under `L` of the coordinates of the `su(2)`-parts of the points of the chart,
* the traces of the images of the words `w j`.

It is smooth, and its derivative at `x = 0` is the frame of `SU2Rep.exists_traceFrame`.  Hence, at
a tuple that satisfies the relation and has two entries that do not commute, for a suitable `L`
and suitable words, the slice map is a diffeomorphism near `0`:
`SU2Rep.exists_sliceMap_openPartialHomeomorph`.

The file starts with the inverse function theorem in the form used here: a smooth map with
bijective derivative at a point restricts to a partial homeomorphism with smooth inverse.
-/

open Matrix
open scoped ContDiff

namespace SU2Rep

/-! ### The inverse function theorem -/

section Inverse

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- A map that is smooth on an open set `U` and whose derivative at a point `a` of `U` is
bijective restricts to a partial homeomorphism, with source inside `U` and containing `a`, whose
inverse is smooth on the target. -/
theorem exists_openPartialHomeomorph_of_bijective_fderiv [CompleteSpace E] [CompleteSpace F]
    {f : E → F} {U : Set E} (hU : IsOpen U)
    (hf : ContDiffOn ℝ ∞ f U) {a : E} (ha : a ∈ U) (hbij : Function.Bijective (fderiv ℝ f a)) :
    ∃ e : OpenPartialHomeomorph E F, a ∈ e.source ∧ e.source ⊆ U ∧ (∀ x, e x = f x) ∧
      ContDiffOn ℝ ∞ e.symm e.target := by
  set f' : E ≃L[ℝ] F := ContinuousLinearEquiv.ofBijective (fderiv ℝ f a)
    (LinearMap.ker_eq_bot.2 hbij.1) (LinearMap.range_eq_top.2 hbij.2) with hf'def
  have hfa : ContDiffAt ℝ ∞ f a := hf.contDiffAt (hU.mem_nhds ha)
  have hf' : HasFDerivAt f (f' : E →L[ℝ] F) a := by
    rw [hf'def, ContinuousLinearEquiv.coe_ofBijective]
    exact (hfa.differentiableAt (by simp)).hasFDerivAt
  set e₀ := hfa.toOpenPartialHomeomorph f hf' (by simp) with he₀
  set S : Set E := U ∩ fderiv ℝ f ⁻¹' Set.range ((↑) : (E ≃L[ℝ] F) → E →L[ℝ] F) with hSdef
  have hS : IsOpen S :=
    (hf.continuousOn_fderiv_of_isOpen hU (by simp)).isOpen_inter_preimage hU
      ContinuousLinearEquiv.isOpen
  refine ⟨e₀.restrOpen S hS, ?_, ?_, fun x => rfl, ?_⟩
  · rw [OpenPartialHomeomorph.restrOpen_source]
    refine ⟨hfa.mem_toOpenPartialHomeomorph_source hf' (by simp), ha, f', ?_⟩
    rw [hf'def, ContinuousLinearEquiv.coe_ofBijective]
  · rw [OpenPartialHomeomorph.restrOpen_source]
    exact fun x hx => hx.2.1
  · intro b hb
    have hmem : (e₀.restrOpen S hS).symm b ∈ (e₀.restrOpen S hS).source :=
      (e₀.restrOpen S hS).map_target hb
    rw [OpenPartialHomeomorph.restrOpen_source] at hmem
    obtain ⟨-, hbU, f₀', hf₀'⟩ := hmem
    have hfb : ContDiffAt ℝ ∞ f ((e₀.restrOpen S hS).symm b) := hf.contDiffAt (hU.mem_nhds hbU)
    refine ((e₀.restrOpen S hS).contDiffAt_symm hb (f₀' := f₀') ?_ hfb).contDiffWithinAt
    rw [hf₀']
    exact (hfb.differentiableAt (by simp)).hasFDerivAt

/-- The derivative of a differentiable map in a direction is its derivative along the line. -/
theorem fderiv_apply_eq_of_hasDerivAt_line {f : E → F} {x v : E} {m : F}
    (hf : DifferentiableAt ℝ f x) (h : HasDerivAt (fun t : ℝ => f (x + t • v)) m 0) :
    fderiv ℝ f x v = m :=
  (hf.hasFDerivAt.hasLineDerivAt v).unique h

end Inverse

/-! ### Smoothness and derivatives of coordinates and traces -/

section Coordinates

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The coordinates `su2Coord` as linear forms. -/
theorem su2Coord_eq_su2CoordLin (X : Matrix (Fin 2) (Fin 2) ℂ) (t : Fin 3) :
    su2Coord X t = su2CoordLin t X := by
  fin_cases t <;> rfl

/-- The coordinates of a family of matrices with smooth entries are smooth. -/
theorem contDiff_su2Coord_comp {U : E → Matrix (Fin 2) (Fin 2) ℂ}
    (hU : ∀ p q, ContDiff ℝ ∞ (fun y => U y p q)) : ContDiff ℝ ∞ (fun y => su2Coord (U y)) := by
  refine contDiff_pi.2 fun t => ?_
  fin_cases t
  · exact Complex.imCLM.contDiff.comp (hU 0 0)
  · exact Complex.reCLM.contDiff.comp (hU 0 1)
  · exact Complex.imCLM.contDiff.comp (hU 0 1)

/-- The real part of the trace of a family of matrices with smooth entries is smooth. -/
theorem contDiff_re_trace_comp {U : E → Matrix (Fin 2) (Fin 2) ℂ}
    (hU : ∀ p q, ContDiff ℝ ∞ (fun y => U y p q)) :
    ContDiff ℝ ∞ (fun y => ((U y).trace).re) := by
  have e : (fun y => ((U y).trace).re) = fun y => (U y 0 0 + U y 1 1).re := by
    funext y
    rw [Matrix.trace_fin_two]
  rw [e]
  exact Complex.reCLM.contDiff.comp ((hU 0 0).add (hU 1 1))

/-- The coordinates of a curve of matrices whose entries have derivatives at `0`. -/
theorem hasDerivAt_su2Coord {U : ℝ → Matrix (Fin 2) (Fin 2) ℂ} {D : Matrix (Fin 2) (Fin 2) ℂ}
    (hU : ∀ p q, HasDerivAt (fun t => U t p q) (D p q) 0) :
    HasDerivAt (fun t => su2Coord (U t)) (su2Coord D) 0 := by
  refine hasDerivAt_pi.2 fun s => ?_
  fin_cases s
  · exact Complex.imCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ) (hU 0 0)
  · exact Complex.reCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ) (hU 0 1)
  · exact Complex.imCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ) (hU 0 1)

end Coordinates

/-! ### The slice map -/

section Slice

variable {g n : ℕ}

/-- The slice map at the tuple `A`, for a linear map `L` and words `w j`: the parameter `x` of
the family around `A` is sent to the coordinates of the `su(2)`-part of the image of the relator
of the surface group, the image under `L` of the coordinates of the `su(2)`-parts of the points
of the chart, and the traces of the images of the words `w j`. -/
noncomputable def sliceMap (A : Fin g ⊕ Fin g → specialUnitaryGroup (Fin 2) ℂ)
    (L : (((Fin g ⊕ Fin g) × Fin 3) → ℝ) →ₗ[ℝ] (Fin 3 → ℝ))
    (w : Fin n → FreeGroup (Fin g ⊕ Fin g)) (x : ((Fin g ⊕ Fin g) × Fin 3) → ℝ) :
    (Fin 3 → ℝ) × (Fin 3 → ℝ) × (Fin n → ℝ) :=
  (su2Coord (wordFamily A x (commutatorProd (fun j : Fin g => FreeGroup.of (Sum.inl j))
      (fun j : Fin g => FreeGroup.of (Sum.inr j)) g)).1,
    L fun p => su2Coord (su2Curve (fun t => x (p.1, t)) 1).1 p.2,
    fun j => ((wordFamily A x (w j)).1.trace).re)

/-- The slice map is smooth. -/
theorem contDiff_sliceMap (A : Fin g ⊕ Fin g → specialUnitaryGroup (Fin 2) ℂ)
    (L : (((Fin g ⊕ Fin g) × Fin 3) → ℝ) →ₗ[ℝ] (Fin 3 → ℝ))
    (w : Fin n → FreeGroup (Fin g ⊕ Fin g)) : ContDiff ℝ ∞ (sliceMap A L w) := by
  refine ContDiff.prodMk ?_ (ContDiff.prodMk ?_ ?_)
  · exact contDiff_su2Coord_comp fun p q => contDiff_wordFamily A _ p q
  · refine L.toContinuousLinearMap.contDiff.comp (contDiff_pi.2 fun p => ?_)
    have hv : ContDiff ℝ ∞
        (fun x : ((Fin g ⊕ Fin g) × Fin 3) → ℝ => fun t : Fin 3 => x (p.1, t)) :=
      contDiff_pi.2 fun t => contDiff_apply ℝ ℝ (p.1, t)
    exact contDiff_pi.1 (contDiff_su2Coord_comp fun i j => contDiff_su2Curve_one_comp hv i j) p.2
  · exact contDiff_pi.2 fun j => contDiff_re_trace_comp fun p q => contDiff_wordFamily A _ p q

variable (ρ : FreeGroup (Fin g ⊕ Fin g) →* specialUnitaryGroup (Fin 2) ℂ)

/-- The derivative of the slice map along a line through `0`, at the tuple of a representation
`ρ` that sends the relator to `1`: the differential of the relator, `L`, and the differentials
of the trace functions. -/
theorem hasDerivAt_sliceMap_smul
    (hR : ρ (commutatorProd (fun j : Fin g => FreeGroup.of (Sum.inl j))
      (fun j : Fin g => FreeGroup.of (Sum.inr j)) g) = 1)
    (L : (((Fin g ⊕ Fin g) × Fin 3) → ℝ) →ₗ[ℝ] (Fin 3 → ℝ))
    (w : Fin n → FreeGroup (Fin g ⊕ Fin g)) (ξ : ((Fin g ⊕ Fin g) × Fin 3) → ℝ) :
    HasDerivAt (fun t : ℝ => sliceMap (fun k => ρ (FreeGroup.of k)) L w (t • ξ))
      (relatorDiff ρ ξ, L ξ, fun j => traceDiff ρ (w j) ξ) 0 := by
  refine HasDerivAt.prodMk ?_ (HasDerivAt.prodMk ?_ ?_)
  · have h := hasDerivAt_su2Coord fun p q => hasDerivAt_wordFamily_smul ρ ξ
      (commutatorProd (fun j : Fin g => FreeGroup.of (Sum.inl j))
        (fun j : Fin g => FreeGroup.of (Sum.inr j)) g) p q
    refine h.congr_deriv ?_
    funext t
    rw [hR, relatorDiff_apply, su2Coord_eq_su2CoordLin]
    simp
  · have hK : HasDerivAt (fun t : ℝ => fun p : (Fin g ⊕ Fin g) × Fin 3 =>
        su2Coord (su2Curve (fun s => (t • ξ) (p.1, s)) 1).1 p.2) ξ 0 := by
      refine hasDerivAt_pi.2 fun p => ?_
      have h1 : (fun t : ℝ => su2Coord (su2Curve (fun s => (t • ξ) (p.1, s)) 1).1 p.2) =
          fun t : ℝ => su2Coord (su2Curve (fun s => ξ (p.1, s)) t).1 p.2 := by
        funext t
        have h2 : (fun s : Fin 3 => (t • ξ) (p.1, s)) = t • fun s : Fin 3 => ξ (p.1, s) := rfl
        rw [h2, su2Curve_smul]
      rw [h1]
      have h3 := hasDerivAt_pi.1 (hasDerivAt_su2Coord
        (hasDerivAt_su2Curve (fun s => ξ (p.1, s)))) p.2
      refine h3.congr_deriv ?_
      rw [su2Coord_su2Mat]
      obtain ⟨k, s⟩ := p
      fin_cases s <;> rfl
    exact L.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hK
  · refine hasDerivAt_pi.2 fun j => ?_
    simp only [wordFamily_smul]
    exact hasDerivAt_re_trace_deform (freeCocycle_mem_cocycles ρ (su2Family_mem ξ)) (w j)

/-- The derivative of the slice map at `0`. -/
theorem fderiv_sliceMap_zero
    (hR : ρ (commutatorProd (fun j : Fin g => FreeGroup.of (Sum.inl j))
      (fun j : Fin g => FreeGroup.of (Sum.inr j)) g) = 1)
    (L : (((Fin g ⊕ Fin g) × Fin 3) → ℝ) →ₗ[ℝ] (Fin 3 → ℝ))
    (w : Fin n → FreeGroup (Fin g ⊕ Fin g)) (ξ : ((Fin g ⊕ Fin g) × Fin 3) → ℝ) :
    fderiv ℝ (sliceMap (fun k => ρ (FreeGroup.of k)) L w) 0 ξ =
      (relatorDiff ρ ξ, L ξ, fun j => traceDiff ρ (w j) ξ) := by
  refine fderiv_apply_eq_of_hasDerivAt_line
    ((contDiff_sliceMap _ L w).differentiable (by simp)).differentiableAt ?_
  simpa using hasDerivAt_sliceMap_smul ρ hR L w ξ

/-- The value of the slice map at `0`: the first two components vanish and the third lists the
traces of the images of the words. -/
theorem sliceMap_zero
    (hR : ρ (commutatorProd (fun j : Fin g => FreeGroup.of (Sum.inl j))
      (fun j : Fin g => FreeGroup.of (Sum.inr j)) g) = 1)
    (L : (((Fin g ⊕ Fin g) × Fin 3) → ℝ) →ₗ[ℝ] (Fin 3 → ℝ))
    (w : Fin n → FreeGroup (Fin g ⊕ Fin g)) :
    sliceMap (fun k => ρ (FreeGroup.of k)) L w 0 = (0, 0, fun j => ((ρ (w j)).1.trace).re) := by
  have h0 : wordFamily (fun k => ρ (FreeGroup.of k)) 0 = ρ := by
    apply FreeGroup.ext_hom
    intro k
    rw [wordFamily, genFamily_zero]
    simp
  have h1 : (fun p : (Fin g ⊕ Fin g) × Fin 3 =>
      su2Coord (su2Curve (fun t => (0 : ((Fin g ⊕ Fin g) × Fin 3) → ℝ) (p.1, t)) 1).1 p.2) = 0 := by
    funext p
    have h2 : (fun t : Fin 3 => (0 : ((Fin g ⊕ Fin g) × Fin 3) → ℝ) (p.1, t)) = 0 := rfl
    rw [h2, su2Curve_zero_left]
    obtain ⟨k, s⟩ := p
    fin_cases s <;> simp [su2Coord]
  rw [sliceMap, h0, hR, h1, map_zero]
  have h3 : su2Coord ((1 : specialUnitaryGroup (Fin 2) ℂ)).1 = 0 := by
    funext s
    fin_cases s <;> simp [su2Coord]
  rw [h3]

/-- **The slice map is a local diffeomorphism.**  Let `ρ` send the relator to `1` and two letters
to matrices that do not commute.  Then there are a left inverse `L` of the orbit map, `6g - 6`
words `w j` and a partial homeomorphism that agrees with the slice map of `L` and the `w j`,
whose source contains `0` and whose inverse is smooth. -/
theorem exists_sliceMap_openPartialHomeomorph
    (hR : ρ (commutatorProd (fun j : Fin g => FreeGroup.of (Sum.inl j))
      (fun j : Fin g => FreeGroup.of (Sum.inr j)) g) = 1) {k l : Fin g ⊕ Fin g}
    (hkl : ρ (FreeGroup.of k) * ρ (FreeGroup.of l) ≠ ρ (FreeGroup.of l) * ρ (FreeGroup.of k)) :
    ∃ (L : (((Fin g ⊕ Fin g) × Fin 3) → ℝ) →ₗ[ℝ] (Fin 3 → ℝ))
      (w : Fin (6 * g - 6) → FreeGroup (Fin g ⊕ Fin g))
      (e : OpenPartialHomeomorph (((Fin g ⊕ Fin g) × Fin 3) → ℝ)
        ((Fin 3 → ℝ) × (Fin 3 → ℝ) × (Fin (6 * g - 6) → ℝ))),
      (∀ x, L (orbitDiff ρ x) = x) ∧ (0 : ((Fin g ⊕ Fin g) × Fin 3) → ℝ) ∈ e.source ∧
        (∀ x, e x = sliceMap (fun k => ρ (FreeGroup.of k)) L w x) ∧
        ContDiffOn ℝ ∞ e.symm e.target := by
  obtain ⟨L, hL⟩ := LinearMap.exists_leftInverse_of_injective (orbitDiff ρ)
    (LinearMap.ker_eq_bot.2 (orbitDiff_injective ρ hkl))
  have hL' : ∀ x, L (orbitDiff ρ x) = x := fun x => LinearMap.congr_fun hL x
  obtain ⟨w, hw⟩ := exists_traceFrame ρ hR hkl L hL'
  have hbij : Function.Bijective
      (fderiv ℝ (sliceMap (fun k => ρ (FreeGroup.of k)) L w) 0) := by
    have e : ⇑(fderiv ℝ (sliceMap (fun k => ρ (FreeGroup.of k)) L w) 0) =
        fun ξ => (relatorDiff ρ ξ, L ξ, fun j => traceDiff ρ (w j) ξ) :=
      funext fun ξ => fderiv_sliceMap_zero ρ hR L w ξ
    rw [e]
    exact hw
  obtain ⟨e, h0, -, he, hsymm⟩ := exists_openPartialHomeomorph_of_bijective_fderiv isOpen_univ
    (contDiff_sliceMap (fun k => ρ (FreeGroup.of k)) L w).contDiffOn (Set.mem_univ 0) hbij
  exact ⟨L, w, e, hL', h0, he, hsymm⟩

end Slice

end SU2Rep
