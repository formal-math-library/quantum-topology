/-
A slice for the action of conjugation on the representations of a free group that send the
relator of the surface group to `1`, near one with two letters that do not commute.
-/
import Canon.Lemmas.SU2Rep.SliceMap

/-!
# A slice for conjugation near an irreducible representation of a surface group

Let `ρ` be a representation in `SU(2)` of the free group on the letters `a i`, `b i` that sends
the relator `R` of the surface group of genus `g` to `1` and two letters to matrices that do not
commute, and let `A` be the tuple of the images of the letters.  The inverse of the slice map of
`SU2Rep.exists_sliceMap_openPartialHomeomorph` gives a smooth family `z y` of parameters, for `y`
near the point `y⁰` of the traces of `6g - 6` words at `ρ`, such that the tuple
`genFamily A (z y)` satisfies the relation, has the traces `y` and lies on a slice transverse
to the orbits of conjugation.  A second use of the inverse function theorem, for the map
`SU2Rep.gaugeMap` of the parameters `(k, y)` of the conjugates of the tuples of the slice, shows
that every tuple near `A` that satisfies the relation is conjugate to a tuple of the slice:
`SU2Rep.exists_sliceChart`.
-/

open Matrix
open scoped ContDiff

namespace SU2Rep

/-! ### Continuity of the family -/

/-- The chart of `SU(2)` around the identity is continuous. -/
theorem continuous_su2Curve_one : Continuous fun x : Fin 3 → ℝ => su2Curve x 1 := by
  refine continuous_induced_rng.2 (continuous_matrix fun p q => ?_)
  exact (contDiff_su2Curve_one_comp contDiff_id p q).continuous

section Family

variable {ι : Type*}

/-- The tuple with parameter `x` around `A` depends continuously on `x`. -/
theorem continuous_genFamily (A : ι → specialUnitaryGroup (Fin 2) ℂ) :
    Continuous (genFamily A) := by
  refine continuous_pi fun k => ?_
  have h1 : Continuous fun x : ι × Fin 3 → ℝ => fun t : Fin 3 => x (k, t) :=
    continuous_pi fun t => continuous_apply (k, t)
  exact (continuous_su2Curve_one.comp h1).mul continuous_const

/-- The image of a word under the family depends continuously on the parameter. -/
theorem continuous_wordFamily_apply (A : ι → specialUnitaryGroup (Fin 2) ℂ) (w : FreeGroup ι) :
    Continuous fun x : ι × Fin 3 → ℝ => wordFamily A x w :=
  (continuous_lift_apply w).comp (continuous_genFamily A)

/-- At the parameter `0` the family around the tuple of a representation is the
representation. -/
theorem wordFamily_zero (ρ : FreeGroup ι →* specialUnitaryGroup (Fin 2) ℂ) :
    wordFamily (fun k => ρ (FreeGroup.of k)) 0 = ρ := by
  apply FreeGroup.ext_hom
  intro k
  rw [wordFamily, genFamily_zero]
  simp

end Family

/-- A matrix of `SU(2)` with positive scalar part and vanishing `su(2)`-part is the identity. -/
theorem eq_one_of_su2Coord_eq_zero {U : specialUnitaryGroup (Fin 2) ℂ}
    (h0 : su2Coord U.1 = 0) (hpos : 0 < (U.1 0 0).re) : U = 1 := by
  apply eq_one_of_re_apply_zero_zero_eq_one
  have h := re_sq_add_su2Coord_sq U
  rw [h0] at h
  simp only [Pi.zero_apply] at h
  nlinarith

/-- The coordinates of a family of matrices with entries smooth on a set are smooth on it. -/
theorem contDiffOn_su2Coord_comp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U : E → Matrix (Fin 2) (Fin 2) ℂ} {S : Set E}
    (hU : ∀ p q, ContDiffOn ℝ ∞ (fun y => U y p q) S) :
    ContDiffOn ℝ ∞ (fun y => su2Coord (U y)) S := by
  refine contDiffOn_pi.2 fun t => ?_
  fin_cases t
  · exact Complex.imCLM.contDiff.comp_contDiffOn (hU 0 0)
  · exact Complex.reCLM.contDiff.comp_contDiffOn (hU 0 1)
  · exact Complex.imCLM.contDiff.comp_contDiffOn (hU 0 1)

/-! ### The conjugates of the tuples of a family -/

section Gauge

variable {ι : Type*} {n : ℕ}

/-- The conjugate, by the inverse of the point of the chart of `SU(2)` with parameter `p.1`, of
the tuple around `A` with parameter `z p.2`. -/
noncomputable def conjTuple (A : ι → specialUnitaryGroup (Fin 2) ℂ)
    (z : (Fin n → ℝ) → ι × Fin 3 → ℝ) (p : (Fin 3 → ℝ) × (Fin n → ℝ)) :
    ι → specialUnitaryGroup (Fin 2) ℂ :=
  fun j => (su2Curve p.1 1)⁻¹ * genFamily A (z p.2) j * su2Curve p.1 1

/-- At the gauge parameter `0` the conjugated tuple is the tuple of the family itself. -/
theorem conjTuple_zero_left (A : ι → specialUnitaryGroup (Fin 2) ℂ)
    (z : (Fin n → ℝ) → ι × Fin 3 → ℝ) (y : Fin n → ℝ) :
    conjTuple A z (0, y) = genFamily A (z y) := by
  funext j
  simp [conjTuple, su2Curve_zero_left]

/-- The entries of the conjugates are smooth where the family of parameters is. -/
theorem contDiffOn_conjTuple [Fintype ι] (A : ι → specialUnitaryGroup (Fin 2) ℂ)
    {z : (Fin n → ℝ) → ι × Fin 3 → ℝ} {V₀ : Set (Fin n → ℝ)} (hz : ContDiffOn ℝ ∞ z V₀)
    (j : ι) (a b : Fin 2) :
    ContDiffOn ℝ ∞ (fun p : (Fin 3 → ℝ) × (Fin n → ℝ) => (conjTuple A z p j).1 a b)
      (Set.univ ×ˢ V₀) := by
  have hc : ∀ a b, ContDiffOn ℝ ∞
      (fun p : (Fin 3 → ℝ) × (Fin n → ℝ) => (su2Curve p.1 1).1 a b) (Set.univ ×ˢ V₀) :=
    fun a b => (contDiff_su2Curve_one_comp contDiff_fst a b).contDiffOn
  have hg : ∀ a b, ContDiffOn ℝ ∞
      (fun p : (Fin 3 → ℝ) × (Fin n → ℝ) => (genFamily A (z p.2) j).1 a b)
      (Set.univ ×ˢ V₀) := by
    intro a b
    have h1 : ContDiff ℝ ∞ (fun x : ι × Fin 3 → ℝ => (genFamily A x j).1 a b) := by
      have h := contDiff_wordFamily A (FreeGroup.of j) a b
      simpa [wordFamily] using h
    have h2 : ContDiffOn ℝ ∞ (fun p : (Fin 3 → ℝ) × (Fin n → ℝ) => z p.2) (Set.univ ×ˢ V₀) :=
      hz.comp contDiff_snd.contDiffOn fun p hp => hp.2
    exact h1.comp_contDiffOn h2
  exact contDiffOn_su2_mul (contDiffOn_su2_mul (contDiffOn_su2_inv hc) hg) hc a b

/-- The conjugates depend continuously on the parameters where the family of parameters does. -/
theorem continuousOn_conjTuple (A : ι → specialUnitaryGroup (Fin 2) ℂ)
    {z : (Fin n → ℝ) → ι × Fin 3 → ℝ} {V₀ : Set (Fin n → ℝ)} (hz : ContinuousOn z V₀) :
    ContinuousOn (conjTuple A z) (Set.univ ×ˢ V₀) := by
  refine continuousOn_pi.2 fun j => ?_
  have h1 : Continuous fun p : (Fin 3 → ℝ) × (Fin n → ℝ) => su2Curve p.1 1 :=
    continuous_su2Curve_one.comp continuous_fst
  have h2 : ContinuousOn (fun p : (Fin 3 → ℝ) × (Fin n → ℝ) => genFamily A (z p.2) j)
      (Set.univ ×ˢ V₀) :=
    ((continuous_apply j).comp (continuous_genFamily A)).comp_continuousOn
      (hz.comp continuous_snd.continuousOn fun p hp => hp.2)
  exact ((continuous_inv_su2.comp h1).continuousOn.mul h2).mul h1.continuousOn

/-- The gauge map of a family `z` of parameters around the tuple `A`, for a linear map `L`: the
pair `(k, y)` is sent to the image under `L` of the coordinates of the `su(2)`-parts of the
quotients by `A` of the conjugate with parameters `(k, y)`, and to `y`. -/
noncomputable def gaugeMap (A : ι → specialUnitaryGroup (Fin 2) ℂ)
    (L : (ι × Fin 3 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ))
    (z : (Fin n → ℝ) → ι × Fin 3 → ℝ) (p : (Fin 3 → ℝ) × (Fin n → ℝ)) :
    (Fin 3 → ℝ) × (Fin n → ℝ) :=
  (L fun q => su2Coord (conjTuple A z p q.1 * (A q.1)⁻¹).1 q.2, p.2)

/-- The gauge map is smooth where the family of parameters is. -/
theorem contDiffOn_gaugeMap [Fintype ι] (A : ι → specialUnitaryGroup (Fin 2) ℂ)
    (L : (ι × Fin 3 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ))
    {z : (Fin n → ℝ) → ι × Fin 3 → ℝ} {V₀ : Set (Fin n → ℝ)}
    (hz : ContDiffOn ℝ ∞ z V₀) : ContDiffOn ℝ ∞ (gaugeMap A L z) (Set.univ ×ˢ V₀) := by
  refine ContDiffOn.prodMk ?_ contDiff_snd.contDiffOn
  refine L.toContinuousLinearMap.contDiff.comp_contDiffOn (contDiffOn_pi.2 fun q => ?_)
  have hU : ∀ a b, ContDiffOn ℝ ∞
      (fun p : (Fin 3 → ℝ) × (Fin n → ℝ) => (conjTuple A z p q.1 * (A q.1)⁻¹).1 a b)
      (Set.univ ×ˢ V₀) :=
    fun a b => contDiffOn_su2_mul (contDiffOn_conjTuple A hz q.1)
      (fun a b => contDiffOn_const) a b
  exact contDiffOn_pi.1 (contDiffOn_su2Coord_comp hU) q.2

/-- On the slice, the gauge map at `k = 0` is the identity. -/
theorem gaugeMap_zero_left (A : ι → specialUnitaryGroup (Fin 2) ℂ)
    (L : (ι × Fin 3 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ))
    (z : (Fin n → ℝ) → ι × Fin 3 → ℝ) (y : Fin n → ℝ)
    (hy : L (fun q => su2Coord (su2Curve (fun t => z y (q.1, t)) 1).1 q.2) = 0) :
    gaugeMap A L z (0, y) = (0, y) := by
  rw [gaugeMap, conjTuple_zero_left]
  refine Prod.ext ?_ rfl
  simp only
  rw [← hy]
  refine congrArg L (funext fun q => ?_)
  rw [genFamily, mul_inv_cancel_right]

/-- The derivative of the gauge map at `(0, y₀)` is the identity, when the family of parameters
vanishes at `y₀` and lies on the slice of a left inverse `L` of the orbit map. -/
theorem fderiv_gaugeMap [Fintype ι] (ρ : FreeGroup ι →* specialUnitaryGroup (Fin 2) ℂ)
    {L : (ι × Fin 3 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ)} (hL : ∀ x, L (orbitDiff ρ x) = x)
    {z : (Fin n → ℝ) → ι × Fin 3 → ℝ} {V₀ : Set (Fin n → ℝ)}
    (hV₀ : IsOpen V₀) (hz : ContDiffOn ℝ ∞ z V₀) {y₀ : Fin n → ℝ} (hy₀ : y₀ ∈ V₀)
    (hz0 : z y₀ = 0)
    (hslice : ∀ y ∈ V₀, L (fun q => su2Coord (su2Curve (fun t => z y (q.1, t)) 1).1 q.2) = 0)
    (v : (Fin 3 → ℝ) × (Fin n → ℝ)) :
    fderiv ℝ (gaugeMap (fun k => ρ (FreeGroup.of k)) L z) (0, y₀) v = v := by
  set A : ι → specialUnitaryGroup (Fin 2) ℂ := fun k => ρ (FreeGroup.of k) with hA
  have hopen : IsOpen (Set.univ ×ˢ V₀ : Set ((Fin 3 → ℝ) × (Fin n → ℝ))) :=
    isOpen_univ.prod hV₀
  have hmem : ((0 : Fin 3 → ℝ), y₀) ∈ (Set.univ ×ˢ V₀ : Set ((Fin 3 → ℝ) × (Fin n → ℝ))) :=
    ⟨trivial, hy₀⟩
  have hdiff : DifferentiableAt ℝ (gaugeMap A L z) (0, y₀) :=
    ((contDiffOn_gaugeMap A L hz).contDiffAt (hopen.mem_nhds hmem)).differentiableAt (by simp)
  have h1 : fderiv ℝ (gaugeMap A L z) (0, y₀) (v.1, 0) = (v.1, 0) := by
    refine fderiv_apply_eq_of_hasDerivAt_line hdiff ?_
    set k : Fin 3 → ℝ := v.1 with hk
    have e : (fun t : ℝ => gaugeMap A L z ((0, y₀) + t • (k, (0 : Fin n → ℝ)))) = fun t : ℝ =>
        (L fun q => su2Coord ((su2Curve k t)⁻¹ * A q.1 * su2Curve k t * (A q.1)⁻¹).1 q.2,
          y₀) := by
      funext t
      have h : ((0 : Fin 3 → ℝ), y₀) + t • (k, (0 : Fin n → ℝ)) = (t • k, y₀) := by simp
      rw [h, gaugeMap]
      simp only [conjTuple, hz0, genFamily_zero, su2Curve_smul]
    rw [e]
    refine HasDerivAt.prodMk ?_ (hasDerivAt_const (0 : ℝ) y₀)
    have hK : HasDerivAt (fun t : ℝ => fun q : ι × Fin 3 =>
        su2Coord ((su2Curve k t)⁻¹ * A q.1 * su2Curve k t * (A q.1)⁻¹).1 q.2)
        (orbitDiff ρ k) 0 := by
      refine hasDerivAt_pi.2 fun q => ?_
      have hc := hasDerivAt_su2Curve k
      have hci := hasDerivAt_inv_apply (g := fun t => su2Curve k t) hc
      have hconst : ∀ (B : specialUnitaryGroup (Fin 2) ℂ) (i j : Fin 2),
          HasDerivAt (fun _ : ℝ => B.1 i j) ((0 : Matrix (Fin 2) (Fin 2) ℂ) i j) 0 :=
        fun B i j => by simpa using hasDerivAt_const (0 : ℝ) (B.1 i j)
      have m1 := hasDerivAt_mul_apply (g := fun t => (su2Curve k t)⁻¹) (h := fun _ => A q.1)
        hci (hconst (A q.1))
      have m2 := hasDerivAt_mul_apply (g := fun t => (su2Curve k t)⁻¹ * A q.1)
        (h := fun t => su2Curve k t) m1 hc
      have m3 := hasDerivAt_mul_apply (g := fun t => (su2Curve k t)⁻¹ * A q.1 * su2Curve k t)
        (h := fun _ => (A q.1)⁻¹) m2 (hconst (A q.1)⁻¹)
      have m4 := hasDerivAt_pi.1 (hasDerivAt_su2Coord m3) q.2
      refine m4.congr_deriv ?_
      rw [orbitDiff_apply, su2Coord_eq_su2CoordLin]
      congr 1
      have hAA : (A q.1).1 * ((A q.1)⁻¹).1 = 1 := congrArg Subtype.val (mul_inv_cancel (A q.1))
      have hstar : star (su2Mat (k 0) (k 1) (k 2)) = -su2Mat (k 0) (k 1) (k 2) :=
        (su2Mat_mem (k 0) (k 1) (k 2)).1
      simp only [su2Curve_zero, inv_one, one_mul, mul_zero, add_zero, hstar]
      change (-su2Mat (k 0) (k 1) (k 2) * (A q.1).1 * (1 : Matrix (Fin 2) (Fin 2) ℂ) +
        (A q.1).1 * su2Mat (k 0) (k 1) (k 2)) * ((A q.1)⁻¹).1 = _
      rw [mul_one, add_mul, mul_assoc, hAA, mul_one]
      rw [hA]
      abel
    exact (L.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hK).congr_deriv (hL k)
  have h2 : fderiv ℝ (gaugeMap A L z) (0, y₀) (0, v.2) = (0, v.2) := by
    refine fderiv_apply_eq_of_hasDerivAt_line hdiff ?_
    have hlin : HasDerivAt (fun t : ℝ => ((0 : Fin 3 → ℝ), y₀ + t • v.2)) (0, v.2) 0 := by
      refine HasDerivAt.prodMk (hasDerivAt_const (0 : ℝ) (0 : Fin 3 → ℝ)) ?_
      have h := ((hasDerivAt_id (0 : ℝ)).smul_const v.2).const_add y₀
      simpa using h
    refine hlin.congr_of_eventuallyEq ?_
    have hcont : Continuous fun t : ℝ => y₀ + t • v.2 := by fun_prop
    have hev : ∀ᶠ t : ℝ in nhds 0, y₀ + t • v.2 ∈ V₀ := by
      refine hcont.continuousAt.eventually (hV₀.mem_nhds ?_)
      simpa using hy₀
    filter_upwards [hev] with t ht
    have h : ((0 : Fin 3 → ℝ), y₀) + t • ((0 : Fin 3 → ℝ), v.2) = (0, y₀ + t • v.2) := by simp
    rw [h, gaugeMap_zero_left A L z _ (hslice _ ht)]
  have hv : v = (v.1, 0) + (0, v.2) := by simp
  calc fderiv ℝ (gaugeMap A L z) (0, y₀) v
      = fderiv ℝ (gaugeMap A L z) (0, y₀) ((v.1, 0) + (0, v.2)) := by rw [← hv]
    _ = (v.1, 0) + (0, v.2) := by rw [map_add, h1, h2]
    _ = v := hv.symm

end Gauge

/-! ### The slice chart -/

section Chart

variable {g : ℕ}

/-- **The slice chart.**  Let `ρ` send the relator of the surface group of genus `g` to `1` and
two letters to matrices that do not commute, and let `A` be the tuple of the images of the
letters.  There are `6g - 6` words `w j`, an open set `V` of `ℝ^(6g-6)` containing the point `y⁰`
of the traces of the `w j` at `ρ`, a smooth family `z` of parameters on `V` that vanishes at
`y⁰`, and an open set `O` of tuples, such that for `y` in `V` the tuple `genFamily A (z y)`
satisfies the relation, has the traces `y` on the words `w j`, sends the two letters to matrices
that do not commute and lies in `O`, and such that every tuple of `O` that satisfies the
relation is conjugate to `genFamily A (z y)` for some `y` in `V`. -/
theorem exists_sliceChart (ρ : FreeGroup (Fin g ⊕ Fin g) →* specialUnitaryGroup (Fin 2) ℂ)
    (hR : ρ (commutatorProd (fun j : Fin g => FreeGroup.of (Sum.inl j))
      (fun j : Fin g => FreeGroup.of (Sum.inr j)) g) = 1) {k l : Fin g ⊕ Fin g}
    (hkl : ρ (FreeGroup.of k) * ρ (FreeGroup.of l) ≠ ρ (FreeGroup.of l) * ρ (FreeGroup.of k)) :
    ∃ (w : Fin (6 * g - 6) → FreeGroup (Fin g ⊕ Fin g)) (V : Set (Fin (6 * g - 6) → ℝ))
      (z : (Fin (6 * g - 6) → ℝ) → ((Fin g ⊕ Fin g) × Fin 3) → ℝ)
      (O : Set (Fin g ⊕ Fin g → specialUnitaryGroup (Fin 2) ℂ)),
      IsOpen V ∧ (fun j => ((ρ (w j)).1.trace).re) ∈ V ∧
      z (fun j => ((ρ (w j)).1.trace).re) = 0 ∧ ContDiffOn ℝ ∞ z V ∧
      (∀ y ∈ V, wordFamily (fun k => ρ (FreeGroup.of k)) (z y)
        (commutatorProd (fun j : Fin g => FreeGroup.of (Sum.inl j))
          (fun j : Fin g => FreeGroup.of (Sum.inr j)) g) = 1) ∧
      (∀ y ∈ V, ∀ j,
        ((wordFamily (fun k => ρ (FreeGroup.of k)) (z y) (w j)).1.trace).re = y j) ∧
      (∀ y ∈ V, wordFamily (fun k => ρ (FreeGroup.of k)) (z y) (FreeGroup.of k) *
          wordFamily (fun k => ρ (FreeGroup.of k)) (z y) (FreeGroup.of l) ≠
        wordFamily (fun k => ρ (FreeGroup.of k)) (z y) (FreeGroup.of l) *
          wordFamily (fun k => ρ (FreeGroup.of k)) (z y) (FreeGroup.of k)) ∧
      IsOpen O ∧ (∀ y ∈ V, genFamily (fun k => ρ (FreeGroup.of k)) (z y) ∈ O) ∧
      ∀ B ∈ O, FreeGroup.lift B (commutatorProd (fun j : Fin g => FreeGroup.of (Sum.inl j))
          (fun j : Fin g => FreeGroup.of (Sum.inr j)) g) = 1 →
        ∃ y ∈ V, ∃ h : specialUnitaryGroup (Fin 2) ℂ,
          ∀ j, B j = h * genFamily (fun k => ρ (FreeGroup.of k)) (z y) j * h⁻¹ := by
  obtain ⟨L, w, e, hL, h0, he, hsymm⟩ := exists_sliceMap_openPartialHomeomorph ρ hR hkl
  set A : Fin g ⊕ Fin g → specialUnitaryGroup (Fin 2) ℂ := fun k => ρ (FreeGroup.of k) with hA
  set y₀ : Fin (6 * g - 6) → ℝ := fun j => ((ρ (w j)).1.trace).re with hy₀def
  have he0 : e 0 = (0, 0, y₀) := by rw [he, sliceMap_zero ρ hR L w]
  -- the family of parameters
  have hinc : ContDiff ℝ ∞
      (fun y : Fin (6 * g - 6) → ℝ => ((0 : Fin 3 → ℝ), (0 : Fin 3 → ℝ), y)) :=
    contDiff_const.prodMk (contDiff_const.prodMk contDiff_id)
  set V₀ : Set (Fin (6 * g - 6) → ℝ) :=
    (fun y : Fin (6 * g - 6) → ℝ => ((0 : Fin 3 → ℝ), (0 : Fin 3 → ℝ), y)) ⁻¹' e.target
    with hV₀def
  have hV₀ : IsOpen V₀ := e.open_target.preimage hinc.continuous
  set z : (Fin (6 * g - 6) → ℝ) → ((Fin g ⊕ Fin g) × Fin 3) → ℝ :=
    fun y => e.symm ((0 : Fin 3 → ℝ), (0 : Fin 3 → ℝ), y) with hzdef
  have hz : ContDiffOn ℝ ∞ z V₀ := hsymm.comp hinc.contDiffOn fun y hy => hy
  have hy₀ : y₀ ∈ V₀ := by
    change ((0 : Fin 3 → ℝ), (0 : Fin 3 → ℝ), y₀) ∈ e.target
    have h := e.map_source h0
    rwa [he0] at h
  have hz0 : z y₀ = 0 := by
    change e.symm ((0 : Fin 3 → ℝ), (0 : Fin 3 → ℝ), y₀) = 0
    have h := e.left_inv h0
    rwa [he0] at h
  have hzsrc : ∀ y ∈ V₀, z y ∈ e.source := fun y hy => e.map_target hy
  have hez : ∀ y ∈ V₀, sliceMap A L w (z y) = (0, 0, y) := fun y hy => by
    rw [← he]
    exact e.right_inv hy
  have hrel0 : ∀ y ∈ V₀, su2Coord (wordFamily A (z y)
      (commutatorProd (fun j : Fin g => FreeGroup.of (Sum.inl j))
        (fun j : Fin g => FreeGroup.of (Sum.inr j)) g)).1 = 0 :=
    fun y hy => congrArg Prod.fst (hez y hy)
  have hslice : ∀ y ∈ V₀,
      L (fun q => su2Coord (su2Curve (fun t => z y (q.1, t)) 1).1 q.2) = 0 :=
    fun y hy => congrArg (fun p => p.2.1) (hez y hy)
  have htr : ∀ y ∈ V₀, ∀ j, ((wordFamily A (z y) (w j)).1.trace).re = y j :=
    fun y hy j => congrFun (congrArg (fun p => p.2.2) (hez y hy)) j
  -- the gauge map is a local homeomorphism at `(0, y₀)`
  have hopen₂ : IsOpen (Set.univ ×ˢ V₀ : Set ((Fin 3 → ℝ) × (Fin (6 * g - 6) → ℝ))) :=
    isOpen_univ.prod hV₀
  have hbij : Function.Bijective (fderiv ℝ (gaugeMap A L z) (0, y₀)) := by
    have hid : ⇑(fderiv ℝ (gaugeMap A L z) (0, y₀)) = id :=
      funext fun v => fderiv_gaugeMap ρ hL hV₀ hz hy₀ hz0 hslice v
    rw [hid]
    exact Function.bijective_id
  obtain ⟨e₂, h0₂, hsrc₂, he₂, -⟩ := exists_openPartialHomeomorph_of_bijective_fderiv hopen₂
    (contDiffOn_gaugeMap A L hz) (a := ((0 : Fin 3 → ℝ), y₀)) ⟨trivial, hy₀⟩ hbij
  -- the tuples near `A`
  set P : Set (Fin g ⊕ Fin g → specialUnitaryGroup (Fin 2) ℂ) :=
    {B | ∀ j, 0 < ((B j * (A j)⁻¹).1 0 0).re} with hPdef
  have hP : IsOpen P := isOpen_setOf_forall_re_pos A
  set S₁ : Set (Fin g ⊕ Fin g → specialUnitaryGroup (Fin 2) ℂ) :=
    P ∩ tupleChart A ⁻¹' e.source with hS₁def
  have hS₁ : IsOpen S₁ := (continuousOn_tupleChart A).isOpen_inter_preimage hP e.open_source
  have hcw : ∀ v : FreeGroup (Fin g ⊕ Fin g),
      ContinuousOn (fun y => wordFamily A (z y) v) V₀ :=
    fun v => (continuous_wordFamily_apply A v).comp_continuousOn hz.continuousOn
  -- the domain of the chart
  set V : Set (Fin (6 * g - 6) → ℝ) :=
    ((V₀ ∩ (fun y : Fin (6 * g - 6) → ℝ => ((0 : Fin 3 → ℝ), y)) ⁻¹' e₂.source) ∩
      (V₀ ∩ (fun y => wordFamily A (z y)
        (commutatorProd (fun j : Fin g => FreeGroup.of (Sum.inl j))
          (fun j : Fin g => FreeGroup.of (Sum.inr j)) g)) ⁻¹'
        {U : specialUnitaryGroup (Fin 2) ℂ | 0 < (U.1 0 0).re})) ∩
      (V₀ ∩ (fun y => (wordFamily A (z y) (FreeGroup.of k) * wordFamily A (z y) (FreeGroup.of l),
        wordFamily A (z y) (FreeGroup.of l) * wordFamily A (z y) (FreeGroup.of k))) ⁻¹'
        {p : specialUnitaryGroup (Fin 2) ℂ × specialUnitaryGroup (Fin 2) ℂ | p.1 ≠ p.2})
    with hVdef
  have hV : IsOpen V := by
    refine ((hV₀.inter (e₂.open_source.preimage (by fun_prop))).inter ?_).inter ?_
    · refine (hcw _).isOpen_inter_preimage hV₀ ?_
      exact isOpen_lt continuous_const (Complex.continuous_re.comp
        ((continuous_apply 0).comp ((continuous_apply 0).comp continuous_subtype_val)))
    · refine (((hcw _).mul (hcw _)).prodMk ((hcw _).mul (hcw _))).isOpen_inter_preimage hV₀ ?_
      exact isOpen_ne_fun continuous_fst continuous_snd
  have hVV₀ : ∀ y ∈ V, y ∈ V₀ := fun y hy => hy.1.1.1
  have hVsrc : ∀ y ∈ V, ((0 : Fin 3 → ℝ), y) ∈ e₂.source := fun y hy => hy.1.1.2
  have hVnc : ∀ y ∈ V, wordFamily A (z y) (FreeGroup.of k) * wordFamily A (z y) (FreeGroup.of l) ≠
      wordFamily A (z y) (FreeGroup.of l) * wordFamily A (z y) (FreeGroup.of k) :=
    fun y hy => hy.2.2
  have hVrel : ∀ y ∈ V, wordFamily A (z y)
      (commutatorProd (fun j : Fin g => FreeGroup.of (Sum.inl j))
        (fun j : Fin g => FreeGroup.of (Sum.inr j)) g) = 1 :=
    fun y hy => eq_one_of_su2Coord_eq_zero (hrel0 y (hVV₀ y hy)) hy.1.2.2
  have hw0 : wordFamily A (z y₀) = ρ := by
    rw [hz0]
    exact wordFamily_zero ρ
  have hy₀V : y₀ ∈ V := by
    refine ⟨⟨⟨hy₀, h0₂⟩, hy₀, ?_⟩, hy₀, ?_⟩
    · change 0 < ((wordFamily A (z y₀) _).1 0 0).re
      rw [hw0, hR]
      simp
    · change wordFamily A (z y₀) (FreeGroup.of k) * wordFamily A (z y₀) (FreeGroup.of l) ≠
        wordFamily A (z y₀) (FreeGroup.of l) * wordFamily A (z y₀) (FreeGroup.of k)
      rw [hw0]
      exact hkl
  -- the parameters of the conjugates
  set Q : Set ((Fin 3 → ℝ) × (Fin (6 * g - 6) → ℝ)) :=
    (e₂.source ∩ conjTuple A z ⁻¹' S₁) ∩ Prod.snd ⁻¹' V with hQdef
  have hQ : IsOpen Q :=
    (((continuousOn_conjTuple A hz.continuousOn).mono hsrc₂).isOpen_inter_preimage
      e₂.open_source hS₁).inter (hV.preimage continuous_snd)
  have hQimg : IsOpen (e₂ '' Q) :=
    e₂.isOpen_image_of_subset_source hQ fun p hp => hp.1.1
  set O : Set (Fin g ⊕ Fin g → specialUnitaryGroup (Fin 2) ℂ) :=
    S₁ ∩ (fun B => (e (tupleChart A B)).2) ⁻¹' (e₂ '' Q) with hOdef
  have hO : IsOpen O := by
    have hc : ContinuousOn (fun B => (e (tupleChart A B)).2) S₁ :=
      continuous_snd.comp_continuousOn (e.continuousOn.comp
        ((continuousOn_tupleChart A).mono Set.inter_subset_left) fun B hB => hB.2)
    exact hc.isOpen_inter_preimage hS₁ hQimg
  have hPgen : ∀ x, genFamily A x ∈ P := fun x j => by
    rw [genFamily, mul_inv_cancel_right, su2Curve_one_apply_zero_zero_re]
    exact curveFactor_pos (by positivity) 1
  have hgenO : ∀ y ∈ V, genFamily A (z y) ∈ O := by
    intro y hy
    have hyV₀ := hVV₀ y hy
    have hS : genFamily A (z y) ∈ S₁ := by
      refine ⟨hPgen _, ?_⟩
      change tupleChart A (genFamily A (z y)) ∈ e.source
      rw [tupleChart_genFamily]
      exact hzsrc y hyV₀
    refine ⟨hS, ?_⟩
    change (e (tupleChart A (genFamily A (z y)))).2 ∈ e₂ '' Q
    rw [tupleChart_genFamily, he, hez y hyV₀]
    refine ⟨(0, y), ⟨⟨hVsrc y hy, ?_⟩, hy⟩, ?_⟩
    · change conjTuple A z (0, y) ∈ S₁
      rw [conjTuple_zero_left]
      exact hS
    · rw [he₂, gaugeMap_zero_left A L z y (hslice y hyV₀)]
  refine ⟨w, V, z, O, hV, hy₀V, hz0, hz.mono fun y hy => hVV₀ y hy, hVrel,
    fun y hy => htr y (hVV₀ y hy), hVnc, hO, hgenO, ?_⟩
  -- a tuple of `O` that satisfies the relation is conjugate to a tuple of the slice
  intro B hB hBR
  obtain ⟨⟨hBP, hBsrc⟩, p, ⟨⟨hpsrc, hpS⟩, hpV⟩, hpe⟩ := hB
  have hBsrc' : tupleChart A B ∈ e.source := hBsrc
  have hBgen : genFamily A (tupleChart A B) = B := genFamily_tupleChart A hBP
  have hpV' : p.2 ∈ V := hpV
  obtain ⟨hB'P, hB'src⟩ := hpS
  have hB'src' : tupleChart A (conjTuple A z p) ∈ e.source := hB'src
  have hB'gen : genFamily A (tupleChart A (conjTuple A z p)) = conjTuple A z p :=
    genFamily_tupleChart A hB'P
  have hconj : conjTuple A z p = fun j =>
      (su2Curve p.1 1)⁻¹ * genFamily A (z p.2) j * ((su2Curve p.1 1)⁻¹)⁻¹ := by
    funext j
    rw [inv_inv]
    rfl
  have hlift : ∀ v, FreeGroup.lift (conjTuple A z p) v =
      (su2Curve p.1 1)⁻¹ * wordFamily A (z p.2) v * ((su2Curve p.1 1)⁻¹)⁻¹ := by
    intro v
    rw [hconj, lift_conj]
    rfl
  have hone : su2Coord ((1 : specialUnitaryGroup (Fin 2) ℂ)).1 = 0 := by
    funext s
    fin_cases s <;> simp [su2Coord]
  have e1 : e (tupleChart A B) = (0, e₂ p) := by
    refine Prod.ext ?_ hpe.symm
    rw [he]
    change su2Coord (wordFamily A (tupleChart A B) _).1 = 0
    rw [wordFamily, hBgen, hBR, hone]
  have e2 : e (tupleChart A (conjTuple A z p)) = (0, e₂ p) := by
    rw [he, he₂]
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · change su2Coord (wordFamily A (tupleChart A (conjTuple A z p)) _).1 = 0
      rw [wordFamily, hB'gen, hlift, hVrel p.2 hpV', mul_one, mul_inv_cancel, hone]
    · change L (fun q => su2Coord
          (su2Curve (fun t => tupleChart A (conjTuple A z p) (q.1, t)) 1).1 q.2) =
        L (fun q => su2Coord (conjTuple A z p q.1 * (A q.1)⁻¹).1 q.2)
      refine congrArg L (funext fun q => ?_)
      have h : (fun t : Fin 3 => tupleChart A (conjTuple A z p) (q.1, t)) =
          su2Chart (conjTuple A z p q.1 * (A q.1)⁻¹) := rfl
      rw [h, su2Curve_su2Chart (hB'P q.1)]
    · funext j
      change ((wordFamily A (tupleChart A (conjTuple A z p)) (w j)).1.trace).re = p.2 j
      rw [wordFamily, hB'gen, hlift, trace_conj, htr p.2 (hVV₀ p.2 hpV')]
  have hx : tupleChart A B = tupleChart A (conjTuple A z p) :=
    e.injOn hBsrc' hB'src' (e1.trans e2.symm)
  have hBeq : B = conjTuple A z p := by rw [← hBgen, hx, hB'gen]
  refine ⟨p.2, hpV', (su2Curve p.1 1)⁻¹, fun j => ?_⟩
  rw [hBeq, hconj]

end Chart

end SU2Rep
