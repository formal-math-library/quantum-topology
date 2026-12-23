import Canon.Lemmas.SU2Rep.Invariant
import Canon.Lemmas.CharacterVariety.TracePolynomial
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Homomorphisms to `SU(2)` under pointwise convergence, and their conjugacy classes

Let `Γ` be a group. The set of homomorphisms `Γ →* SU(2)` is given any topology for which
evaluation `ρ ↦ (γ ↦ ρ γ)` is inducing, that is, the topology of pointwise convergence. The lemmas
of this file show that this space is compact and Hausdorff, that conjugation by `SU(2)` is a
continuous action on it with closed orbit relation, and that the quotient by a relation describing
conjugacy is compact and Hausdorff with an open quotient map.

For the free group on two generators `a`, `b` the traces of the images of `a`, `b`, `ab` give a
map `traceTriple` to `ℝ³`.  Every trace function is an integer polynomial in these three
(`exists_mvPolynomial_trace_eq_freeGroup_two`), and on the classes of the representations with
two non-commuting values the map is an open embedding onto the region `traceTripleRegion`
(`exists_isOpenEmbedding_traceTriple`).
-/

open Matrix Topology

namespace SU2Rep

variable {Γ : Type*} [Group Γ]

/-- The homomorphisms form a closed subset of the space of all functions `Γ → SU(2)`. -/
theorem isClosed_range_coe :
    IsClosed (Set.range fun (ρ : Γ →* specialUnitaryGroup (Fin 2) ℂ) (γ : Γ) => ρ γ) := by
  have h : (Set.range fun (ρ : Γ →* specialUnitaryGroup (Fin 2) ℂ) (γ : Γ) => ρ γ) =
      {φ | φ 1 = 1} ∩ ⋂ (γ : Γ) (δ : Γ), {φ | φ (γ * δ) = φ γ * φ δ} := by
    ext φ
    simp only [Set.mem_range, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_iInter]
    constructor
    · rintro ⟨ρ, rfl⟩
      exact ⟨map_one ρ, fun γ δ => map_mul ρ γ δ⟩
    · rintro ⟨h1, hm⟩
      exact ⟨⟨⟨φ, h1⟩, hm⟩, rfl⟩
  rw [h]
  refine IsClosed.inter (isClosed_eq (continuous_apply 1) continuous_const) ?_
  refine isClosed_iInter fun γ => isClosed_iInter fun δ => ?_
  exact isClosed_eq (continuous_apply _) ((continuous_apply γ).mul (continuous_apply δ))

variable [TopologicalSpace (Γ →* specialUnitaryGroup (Fin 2) ℂ)]

/-- Under pointwise convergence, evaluation at an element of `Γ` is continuous. -/
theorem continuous_eval
    (h : IsInducing fun (ρ : Γ →* specialUnitaryGroup (Fin 2) ℂ) (γ : Γ) => ρ γ) (γ : Γ) :
    Continuous fun ρ : Γ →* specialUnitaryGroup (Fin 2) ℂ => ρ γ :=
  (continuous_apply γ).comp h.continuous

/-- Under pointwise convergence, the space of homomorphisms `Γ →* SU(2)` is compact. -/
theorem compactSpace_hom
    (h : IsInducing fun (ρ : Γ →* specialUnitaryGroup (Fin 2) ℂ) (γ : Γ) => ρ γ) :
    CompactSpace (Γ →* specialUnitaryGroup (Fin 2) ℂ) := by
  have := compactSpace_su2
  have hc : IsCompact (Set.range fun (ρ : Γ →* specialUnitaryGroup (Fin 2) ℂ) (γ : Γ) => ρ γ) :=
    isClosed_range_coe.isCompact
  exact ⟨by simpa using h.isCompact_preimage' hc (le_refl _)⟩

/-- Under pointwise convergence, the space of homomorphisms `Γ →* SU(2)` is Hausdorff. -/
theorem t2Space_hom
    (h : IsInducing fun (ρ : Γ →* specialUnitaryGroup (Fin 2) ℂ) (γ : Γ) => ρ γ) :
    T2Space (Γ →* specialUnitaryGroup (Fin 2) ℂ) :=
  IsEmbedding.t2Space ⟨h, fun _ _ hρσ => DFunLike.coe_injective hρσ⟩

/-- Conjugation `(g, ρ) ↦ g ρ g⁻¹` is jointly continuous for pointwise convergence. -/
theorem continuous_conj
    (h : IsInducing fun (ρ : Γ →* specialUnitaryGroup (Fin 2) ℂ) (γ : Γ) => ρ γ) :
    Continuous fun p : specialUnitaryGroup (Fin 2) ℂ × (Γ →* specialUnitaryGroup (Fin 2) ℂ) =>
      (MulAut.conj p.1).toMonoidHom.comp p.2 := by
  rw [h.continuous_iff]
  refine continuous_pi fun γ => ?_
  have h1 : Continuous fun p : specialUnitaryGroup (Fin 2) ℂ ×
      (Γ →* specialUnitaryGroup (Fin 2) ℂ) => p.1 * p.2 γ * p.1⁻¹ :=
    (continuous_fst.mul ((continuous_eval h γ).comp continuous_snd)).mul
      (continuous_inv_su2.comp continuous_fst)
  exact h1

/-- The relation of being conjugate is closed in the square of the space of homomorphisms. -/
theorem isClosed_conj_rel
    (h : IsInducing fun (ρ : Γ →* specialUnitaryGroup (Fin 2) ℂ) (γ : Γ) => ρ γ) :
    IsClosed {p : (Γ →* specialUnitaryGroup (Fin 2) ℂ) × (Γ →* specialUnitaryGroup (Fin 2) ℂ) |
      ∃ g : specialUnitaryGroup (Fin 2) ℂ, (MulAut.conj g).toMonoidHom.comp p.1 = p.2} := by
  have := compactSpace_su2
  have := compactSpace_hom h
  have := t2Space_hom h
  have hc : Continuous fun p : specialUnitaryGroup (Fin 2) ℂ ×
      (Γ →* specialUnitaryGroup (Fin 2) ℂ) => (p.2, (MulAut.conj p.1).toMonoidHom.comp p.2) :=
    continuous_snd.prodMk (continuous_conj h)
  have hr : {p : (Γ →* specialUnitaryGroup (Fin 2) ℂ) × (Γ →* specialUnitaryGroup (Fin 2) ℂ) |
      ∃ g : specialUnitaryGroup (Fin 2) ℂ, (MulAut.conj g).toMonoidHom.comp p.1 = p.2} =
      Set.range fun p : specialUnitaryGroup (Fin 2) ℂ ×
        (Γ →* specialUnitaryGroup (Fin 2) ℂ) => (p.2, (MulAut.conj p.1).toMonoidHom.comp p.2) := by
    ext ⟨ρ, σ⟩
    constructor
    · rintro ⟨g, hg⟩
      exact ⟨(g, ρ), by simpa using hg⟩
    · rintro ⟨⟨g, ρ'⟩, hg⟩
      simp only [Prod.mk.injEq] at hg
      obtain ⟨rfl, rfl⟩ := hg
      exact ⟨g, rfl⟩
  rw [hr]
  exact (isCompact_range hc).isClosed

/-- Conjugation by a fixed element of `SU(2)` is continuous for pointwise convergence. -/
theorem continuous_conj_left
    (h : IsInducing fun (ρ : Γ →* specialUnitaryGroup (Fin 2) ℂ) (γ : Γ) => ρ γ)
    (g : specialUnitaryGroup (Fin 2) ℂ) :
    Continuous fun ρ : Γ →* specialUnitaryGroup (Fin 2) ℂ =>
      (MulAut.conj g).toMonoidHom.comp ρ := by
  have h3 : Continuous fun ρ : Γ →* specialUnitaryGroup (Fin 2) ℂ => (g, ρ) :=
    continuous_const.prodMk continuous_id
  have h4 := (continuous_conj h).comp h3
  exact h4

/-- The quotient map of the space of homomorphisms by conjugacy is open. -/
theorem isOpenMap_quotient_mk
    (h : IsInducing fun (ρ : Γ →* specialUnitaryGroup (Fin 2) ℂ) (γ : Γ) => ρ γ)
    (s : Setoid (Γ →* specialUnitaryGroup (Fin 2) ℂ))
    (hs : ∀ ρ σ, s.r ρ σ ↔
      ∃ g : specialUnitaryGroup (Fin 2) ℂ, (MulAut.conj g).toMonoidHom.comp ρ = σ) :
    IsOpenMap (Quotient.mk s) := by
  intro U hU
  have hU' : Quotient.mk s ⁻¹' (Quotient.mk s '' U) =
      ⋃ g : specialUnitaryGroup (Fin 2) ℂ,
        (fun ρ => (MulAut.conj g).toMonoidHom.comp ρ) ⁻¹' U := by
    ext σ
    constructor
    · rintro ⟨ρ, hρ, hρσ⟩
      obtain ⟨g, hg⟩ := (hs σ ρ).1 (s.symm (Quotient.exact hρσ))
      refine Set.mem_iUnion.2 ⟨g, ?_⟩
      change (MulAut.conj g).toMonoidHom.comp σ ∈ U
      rw [hg]
      exact hρ
    · intro hσ
      obtain ⟨g, hg⟩ := Set.mem_iUnion.1 hσ
      exact ⟨_, hg, Quotient.sound (s.symm ((hs _ _).2 ⟨g, rfl⟩))⟩
  have h2 : IsOpen (Quotient.mk s ⁻¹' (Quotient.mk s '' U)) := by
    rw [hU']
    exact isOpen_iUnion fun g => hU.preimage (continuous_conj_left h g)
  exact h2

/-- The quotient of the space of homomorphisms `Γ →* SU(2)` by conjugacy is Hausdorff. -/
theorem t2Space_quotient
    (h : IsInducing fun (ρ : Γ →* specialUnitaryGroup (Fin 2) ℂ) (γ : Γ) => ρ γ)
    (s : Setoid (Γ →* specialUnitaryGroup (Fin 2) ℂ))
    (hs : ∀ ρ σ, s.r ρ σ ↔
      ∃ g : specialUnitaryGroup (Fin 2) ℂ, (MulAut.conj g).toMonoidHom.comp ρ = σ) :
    T2Space (Quotient s) := by
  have hq : IsOpenQuotientMap (Quotient.mk s) :=
    ⟨Quotient.mk_surjective, continuous_quot_mk, isOpenMap_quotient_mk h s hs⟩
  rw [t2Space_iff_of_isOpenQuotientMap hq]
  convert isClosed_conj_rel h using 1
  ext ⟨ρ, σ⟩
  simp only [Set.mem_ofPred_eq]
  rw [← hs]
  exact Quotient.eq

/-- The quotient of the space of homomorphisms `Γ →* SU(2)` by any equivalence relation is
compact. -/
theorem compactSpace_quotient
    (h : IsInducing fun (ρ : Γ →* specialUnitaryGroup (Fin 2) ℂ) (γ : Γ) => ρ γ)
    (s : Setoid (Γ →* specialUnitaryGroup (Fin 2) ℂ)) :
    CompactSpace (Quotient s) := by
  have := compactSpace_hom h
  exact Quotient.compactSpace

/-! ### The free group on two generators -/

/-- An element commuting with the images of the generators of a free group commutes with the
image of every element. -/
theorem commute_map_freeGroup {ι G : Type*} [Group G] (ρ : FreeGroup ι →* G) (X : G)
    (hX : ∀ i, X * ρ (FreeGroup.of i) = ρ (FreeGroup.of i) * X) (w : FreeGroup ι) :
    X * ρ w = ρ w * X := by
  induction w using FreeGroup.induction_on with
  | C1 => simp
  | of i => exact hX i
  | inv_of i h =>
    rw [map_inv]
    have h1 : X = (ρ (FreeGroup.of i))⁻¹ * (X * ρ (FreeGroup.of i)) := by rw [h]; group
    calc X * (ρ (FreeGroup.of i))⁻¹
        = (ρ (FreeGroup.of i))⁻¹ * (X * ρ (FreeGroup.of i)) * (ρ (FreeGroup.of i))⁻¹ := by
          rw [← h1]
      _ = (ρ (FreeGroup.of i))⁻¹ * X := by group
  | mul x y hx hy =>
    rw [map_mul, ← mul_assoc, hx, mul_assoc, hy, mul_assoc]

/-- A representation of the free group on two generators has two non-commuting values exactly
when the images of the two generators do not commute. -/
theorem exists_not_commute_iff_freeGroup_two
    (ρ : FreeGroup (Fin 2) →* specialUnitaryGroup (Fin 2) ℂ) :
    (∃ γ δ : FreeGroup (Fin 2), ρ γ * ρ δ ≠ ρ δ * ρ γ) ↔
      ρ (FreeGroup.of 0) * ρ (FreeGroup.of 1) ≠ ρ (FreeGroup.of 1) * ρ (FreeGroup.of 0) := by
  constructor
  · rintro ⟨γ, δ, hne⟩ hc
    apply hne
    have h1 : ∀ (w : FreeGroup (Fin 2)) (i : Fin 2),
        ρ (FreeGroup.of i) * ρ w = ρ w * ρ (FreeGroup.of i) := by
      intro w i
      refine commute_map_freeGroup ρ _ (fun j => ?_) w
      fin_cases i <;> fin_cases j
      · rfl
      · exact hc
      · exact hc.symm
      · rfl
    exact commute_map_freeGroup ρ (ρ γ) (fun i => (h1 γ i).symm) δ
  · intro h
    exact ⟨_, _, h⟩

/-- The real part of the trace of an element of `SU(2)` is twice the real part of its upper left
entry. -/
theorem re_trace_su2 (A : specialUnitaryGroup (Fin 2) ℂ) :
    (Matrix.trace A.1).re = 2 * (A.1 0 0).re := by
  rw [trace_su2, Complex.ofReal_re]

/-- The point of `ℝ³` whose coordinates are the traces of the images, under a representation `ρ`
of the free group on two generators `a`, `b`, of `a`, `b` and `ab`. -/
noncomputable def traceTriple (ρ : FreeGroup (Fin 2) →* specialUnitaryGroup (Fin 2) ℂ) :
    EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![(Matrix.trace (ρ (FreeGroup.of 0)).1).re, (Matrix.trace (ρ (FreeGroup.of 1)).1).re,
    (Matrix.trace (ρ (FreeGroup.of 0 * FreeGroup.of 1)).1).re]

/-- The first coordinate of `traceTriple ρ`, as twice a real part. -/
theorem traceTriple_zero (ρ : FreeGroup (Fin 2) →* specialUnitaryGroup (Fin 2) ℂ) :
    traceTriple ρ 0 = 2 * ((ρ (FreeGroup.of 0)).1 0 0).re :=
  re_trace_su2 _

/-- The second coordinate of `traceTriple ρ`, as twice a real part. -/
theorem traceTriple_one (ρ : FreeGroup (Fin 2) →* specialUnitaryGroup (Fin 2) ℂ) :
    traceTriple ρ 1 = 2 * ((ρ (FreeGroup.of 1)).1 0 0).re :=
  re_trace_su2 _

/-- The third coordinate of `traceTriple ρ`, as twice a real part. -/
theorem traceTriple_two (ρ : FreeGroup (Fin 2) →* specialUnitaryGroup (Fin 2) ℂ) :
    traceTriple ρ 2 = 2 * ((ρ (FreeGroup.of 0) * ρ (FreeGroup.of 1)).1 0 0).re := by
  rw [← map_mul]
  exact re_trace_su2 _

/-- The open subset of `ℝ³` of the points `(x, y, z)` with `|x| < 2` and
`x² + y² + z² - xyz - 4 < 0`. -/
def traceTripleRegion : Set (EuclideanSpace ℝ (Fin 3)) :=
  {p | |p 0| < 2 ∧ p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2 - p 0 * p 1 * p 2 - 4 < 0}

/-- The region `traceTripleRegion` is open. -/
theorem isOpen_traceTripleRegion : IsOpen traceTripleRegion := by
  have hc : ∀ i : Fin 3, Continuous fun p : EuclideanSpace ℝ (Fin 3) => p i := fun i =>
    (continuous_apply i).comp (PiLp.continuous_ofLp 2 _)
  have h1 : IsOpen {p : EuclideanSpace ℝ (Fin 3) | |p 0| < 2} :=
    isOpen_lt (continuous_abs.comp (hc 0)) continuous_const
  have h2 : IsOpen {p : EuclideanSpace ℝ (Fin 3) |
      p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2 - p 0 * p 1 * p 2 - 4 < 0} :=
    isOpen_lt (((((hc 0).pow 2).add ((hc 1).pow 2)).add ((hc 2).pow 2)).sub
      (((hc 0).mul (hc 1)).mul (hc 2)) |>.sub continuous_const) continuous_const
  exact h1.inter h2

/-- The traces of the images of `a`, `b`, `ab` lie in the region exactly when the images of the
generators do not commute. -/
theorem traceTriple_mem_region_iff (ρ : FreeGroup (Fin 2) →* specialUnitaryGroup (Fin 2) ℂ) :
    traceTriple ρ ∈ traceTripleRegion ↔
      ρ (FreeGroup.of 0) * ρ (FreeGroup.of 1) ≠ ρ (FreeGroup.of 1) * ρ (FreeGroup.of 0) := by
  have e0 := traceTriple_zero ρ
  have e1 := traceTriple_one ρ
  have e2 := traceTriple_two ρ
  constructor
  · rintro ⟨-, h2⟩ hc
    rw [e0, e1, e2] at h2
    have := (commute_iff_re_eq _ _).1 hc
    nlinarith
  · intro h
    obtain ⟨h1, h2⟩ := re_lt_of_not_commute h
    refine ⟨?_, ?_⟩
    · rw [e0, abs_lt]
      have := abs_lt.1 ((sq_lt_one_iff_abs_lt_one _).1 h1)
      constructor <;> linarith [this.1, this.2]
    · rw [e0, e1, e2]
      nlinarith

/-- **Trace polynomials for the free group on two generators** (Fricke).  For every element `w`
there is a polynomial with integer coefficients in three variables whose value at the traces of
the images of `a`, `b`, `ab` is the trace of the image of `w`, for every representation in
`SU(2)` at once. -/
theorem exists_mvPolynomial_trace_eq_freeGroup_two (w : FreeGroup (Fin 2)) :
    ∃ P : MvPolynomial (Fin 3) ℤ,
      ∀ ρ : FreeGroup (Fin 2) →* specialUnitaryGroup (Fin 2) ℂ,
        (Matrix.trace (ρ w).1).re = MvPolynomial.aeval (fun i => traceTriple ρ i) P := by
  have hmem := CharacterVariety.traceIdentity_mem_of_mem_closure
    (f := fun (g : FreeGroup (Fin 2))
      (ρ : FreeGroup (Fin 2) →* specialUnitaryGroup (Fin 2) ℂ) => (Matrix.trace (ρ g).1).re)
    (FreeGroup.of : Fin 2 → FreeGroup (Fin 2))
    (by
      funext ρ
      simp only [map_one]
      rw [re_trace_su2, re_apply_zero_zero_one]
      simp)
    (by
      intro g h
      funext ρ
      simp only [map_mul, map_inv, Pi.add_apply, Pi.mul_apply]
      rw [re_trace_su2, re_trace_su2, re_trace_su2, re_trace_su2]
      linear_combination 2 * re_apply_zero_zero_mul_add_mul_inv (ρ g) (ρ h))
    (Algebra.adjoin ℤ (Set.range fun (i : Fin 3)
      (ρ : FreeGroup (Fin 2) →* specialUnitaryGroup (Fin 2) ℂ) => traceTriple ρ i))
    (by
      have h0 : (fun ρ : FreeGroup (Fin 2) →* specialUnitaryGroup (Fin 2) ℂ =>
          (Matrix.trace (ρ (FreeGroup.of 0)).1).re) ∈ Algebra.adjoin ℤ (Set.range fun (i : Fin 3)
            (ρ : FreeGroup (Fin 2) →* specialUnitaryGroup (Fin 2) ℂ) => traceTriple ρ i) :=
        Algebra.subset_adjoin ⟨0, rfl⟩
      have h1 : (fun ρ : FreeGroup (Fin 2) →* specialUnitaryGroup (Fin 2) ℂ =>
          (Matrix.trace (ρ (FreeGroup.of 1)).1).re) ∈ Algebra.adjoin ℤ (Set.range fun (i : Fin 3)
            (ρ : FreeGroup (Fin 2) →* specialUnitaryGroup (Fin 2) ℂ) => traceTriple ρ i) :=
        Algebra.subset_adjoin ⟨1, rfl⟩
      have h2 : (fun ρ : FreeGroup (Fin 2) →* specialUnitaryGroup (Fin 2) ℂ =>
          (Matrix.trace ((ρ (FreeGroup.of 0)).1 * (ρ (FreeGroup.of 1)).1)).re) ∈
            Algebra.adjoin ℤ (Set.range fun (i : Fin 3)
              (ρ : FreeGroup (Fin 2) →* specialUnitaryGroup (Fin 2) ℂ) => traceTriple ρ i) := by
        refine Algebra.subset_adjoin ⟨2, ?_⟩
        funext ρ
        show (Matrix.trace (ρ (FreeGroup.of 0 * FreeGroup.of 1)).1).re = _
        rw [map_mul]
        rfl
      intro I hI
      have hcases : I = {0} ∨ I = {1} ∨ I = {0, 1} := by
        revert I
        decide
      rcases hcases with rfl | rfl | rfl
      · simpa [List.finRange] using h0
      · simpa [List.finRange] using h1
      · simpa [List.finRange] using h2)
    (g := w) (by rw [FreeGroup.closure_range_of]; exact Subgroup.mem_top w)
  rw [Algebra.adjoin_range_eq_range_aeval] at hmem
  obtain ⟨P, hP⟩ := hmem
  refine ⟨P, fun ρ => ?_⟩
  have h3 := congrFun hP ρ
  rw [← h3]
  exact MvPolynomial.comp_aeval_apply (R := ℤ)
    (fun (i : Fin 3) (ρ : FreeGroup (Fin 2) →* specialUnitaryGroup (Fin 2) ℂ) => traceTriple ρ i)
    (Pi.evalAlgHom ℤ (fun _ : FreeGroup (Fin 2) →* specialUnitaryGroup (Fin 2) ℂ => ℝ) ρ) P

/-- A polynomial with integer coefficients in the coordinates is a smooth function on
Euclidean space. -/
theorem contDiff_aeval_euclideanSpace {n : ℕ} (P : MvPolynomial (Fin n) ℤ) :
    ContDiff ℝ ⊤ fun p : EuclideanSpace ℝ (Fin n) => MvPolynomial.aeval (fun i => p i) P := by
  induction P using MvPolynomial.induction_on with
  | C a => simpa using contDiff_const
  | add P Q hP hQ => simpa using hP.add hQ
  | mul_X P i hP =>
    have hi : ContDiff ℝ ⊤ fun p : EuclideanSpace ℝ (Fin n) => p i :=
      (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff
    simpa using hP.mul hi

variable [TopologicalSpace (FreeGroup (Fin 2) →* specialUnitaryGroup (Fin 2) ℂ)]

/-- The traces of the images of `a`, `b`, `ab` depend continuously on the representation, for
the topology of pointwise convergence. -/
theorem continuous_traceTriple
    (h : IsInducing fun (ρ : FreeGroup (Fin 2) →* specialUnitaryGroup (Fin 2) ℂ)
      (γ : FreeGroup (Fin 2)) => ρ γ) :
    Continuous (traceTriple : (FreeGroup (Fin 2) →* specialUnitaryGroup (Fin 2) ℂ) → _) := by
  have hc : ∀ γ : FreeGroup (Fin 2), Continuous
      fun ρ : FreeGroup (Fin 2) →* specialUnitaryGroup (Fin 2) ℂ => (Matrix.trace (ρ γ).1).re :=
    fun γ => Complex.continuous_re.comp
      (continuous_subtype_val.comp (continuous_eval h γ)).matrix_trace
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
  fin_cases i
  · exact hc _
  · exact hc _
  · exact hc _

/-- **The representation space of the free group on two generators.**  On the quotient of the
representations of the free group on `a`, `b` in `SU(2)` by conjugacy, the traces of `a`, `b`
and `ab` define a continuous map to `ℝ³`.  Its restriction to the classes of the representations
with two non-commuting values is an open embedding, with image the set of the `(x, y, z)` with
`|x| < 2` and `x² + y² + z² - xyz - 4 < 0`. -/
theorem exists_isOpenEmbedding_traceTriple
    (h : IsInducing fun (ρ : FreeGroup (Fin 2) →* specialUnitaryGroup (Fin 2) ℂ)
      (γ : FreeGroup (Fin 2)) => ρ γ)
    (s : Setoid (FreeGroup (Fin 2) →* specialUnitaryGroup (Fin 2) ℂ))
    (hs : ∀ ρ σ, s.r ρ σ ↔
      ∃ g : specialUnitaryGroup (Fin 2) ℂ, (MulAut.conj g).toMonoidHom.comp ρ = σ)
    (L : Set (Quotient s))
    (hL : ∀ ρ, Quotient.mk s ρ ∈ L ↔ ∃ γ δ : FreeGroup (Fin 2), ρ γ * ρ δ ≠ ρ δ * ρ γ) :
    ∃ c : Quotient s → EuclideanSpace ℝ (Fin 3),
      (∀ ρ, c (Quotient.mk s ρ) = traceTriple ρ) ∧ Continuous c ∧
        IsOpenEmbedding (fun x : L => c x) ∧ Set.range (fun x : L => c x) = traceTripleRegion := by
  have hw : ∀ ρ σ : FreeGroup (Fin 2) →* specialUnitaryGroup (Fin 2) ℂ, s.r ρ σ →
      traceTriple ρ = traceTriple σ := by
    intro ρ σ hρσ
    obtain ⟨g, rfl⟩ := (hs ρ σ).1 hρσ
    have e : ∀ γ : FreeGroup (Fin 2), Matrix.trace (((MulAut.conj g).toMonoidHom.comp ρ) γ).1 =
        Matrix.trace (ρ γ).1 := fun γ => trace_conj g (ρ γ)
    unfold traceTriple
    rw [e, e, e]
  let c : Quotient s → EuclideanSpace ℝ (Fin 3) := Quotient.lift traceTriple hw
  have hcmk : ∀ ρ, c (Quotient.mk s ρ) = traceTriple ρ := fun ρ => rfl
  have hcont : Continuous c := continuous_coinduced_dom.2 (continuous_traceTriple h)
  have hpre : ∀ x : Quotient s, x ∈ L ↔ c x ∈ traceTripleRegion := by
    intro x
    obtain ⟨ρ, rfl⟩ := Quotient.mk_surjective x
    rw [hL, hcmk, traceTriple_mem_region_iff, exists_not_commute_iff_freeGroup_two]
  have hLopen : IsOpen L := by
    have : L = c ⁻¹' traceTripleRegion := Set.ext hpre
    rw [this]
    exact isOpen_traceTripleRegion.preimage hcont
  have hinj : ∀ x ∈ L, ∀ y ∈ L, c x = c y → x = y := by
    intro x hx y hy hxy
    obtain ⟨ρ, rfl⟩ := Quotient.mk_surjective x
    obtain ⟨σ, rfl⟩ := Quotient.mk_surjective y
    rw [hL, exists_not_commute_iff_freeGroup_two] at hx
    rw [hcmk, hcmk] at hxy
    have e0 : 2 * ((ρ (FreeGroup.of 0)).1 0 0).re = 2 * ((σ (FreeGroup.of 0)).1 0 0).re := by
      rw [← traceTriple_zero, ← traceTriple_zero, hxy]
    have e1 : 2 * ((ρ (FreeGroup.of 1)).1 0 0).re = 2 * ((σ (FreeGroup.of 1)).1 0 0).re := by
      rw [← traceTriple_one, ← traceTriple_one, hxy]
    have e2 : 2 * ((ρ (FreeGroup.of 0) * ρ (FreeGroup.of 1)).1 0 0).re =
        2 * ((σ (FreeGroup.of 0) * σ (FreeGroup.of 1)).1 0 0).re := by
      rw [← traceTriple_two, ← traceTriple_two, hxy]
    obtain ⟨g, hg0, hg1⟩ := exists_conj_pair_of_re_eq (A' := σ (FreeGroup.of 0))
      (B' := σ (FreeGroup.of 1)) hx (by linarith) (by linarith) (by linarith)
    refine Quotient.sound ((hs ρ σ).2 ⟨g, FreeGroup.ext_hom _ _ fun i => ?_⟩)
    fin_cases i
    · exact hg0
    · exact hg1
  have hsurj : ∀ p ∈ traceTripleRegion, ∃ x ∈ L, c x = p := by
    rintro p ⟨hp1, hp2⟩
    have h1 : (p 0 / 2) ^ 2 < 1 := by
      have := abs_lt.1 hp1
      nlinarith [this.1, this.2]
    have h2 : (p 0 / 2) ^ 2 + (p 1 / 2) ^ 2 + (p 2 / 2) ^ 2 -
        2 * (p 0 / 2) * (p 1 / 2) * (p 2 / 2) < 1 := by nlinarith
    obtain ⟨A, B, hA, hB, hAB⟩ := exists_pair_re_eq h1 h2
    have hρ : traceTriple (FreeGroup.lift ![A, B]) = p := by
      ext i
      fin_cases i
      · show traceTriple (FreeGroup.lift ![A, B]) 0 = p 0
        rw [traceTriple_zero, FreeGroup.lift_apply_of]
        show 2 * (A.1 0 0).re = p 0
        rw [hA]; ring
      · show traceTriple (FreeGroup.lift ![A, B]) 1 = p 1
        rw [traceTriple_one, FreeGroup.lift_apply_of]
        show 2 * (B.1 0 0).re = p 1
        rw [hB]; ring
      · show traceTriple (FreeGroup.lift ![A, B]) 2 = p 2
        rw [traceTriple_two, FreeGroup.lift_apply_of, FreeGroup.lift_apply_of]
        show 2 * ((A * B).1 0 0).re = p 2
        rw [hAB]; ring
    refine ⟨Quotient.mk s (FreeGroup.lift ![A, B]), ?_, hρ⟩
    rw [hpre, hcmk, hρ]
    exact ⟨hp1, hp2⟩
  have hcompact : CompactSpace (Quotient s) := compactSpace_quotient h s
  have hclosed : IsClosedMap c := hcont.isClosedMap
  have hopen : ∀ W : Set (Quotient s), IsOpen W → W ⊆ L → IsOpen (c '' W) := by
    intro W hW hWL
    have e : c '' W = traceTripleRegion ∩ (c '' Wᶜ)ᶜ := by
      ext p
      constructor
      · rintro ⟨x, hx, rfl⟩
        refine ⟨(hpre x).1 (hWL hx), ?_⟩
        rintro ⟨y, hy, hyx⟩
        have hyL : y ∈ L := (hpre y).2 (by rw [hyx]; exact (hpre x).1 (hWL hx))
        exact hy (hinj y hyL x (hWL hx) hyx ▸ hx)
      · rintro ⟨hp, hnot⟩
        obtain ⟨x, hxL, rfl⟩ := hsurj p hp
        by_contra hcon
        exact hnot ⟨x, fun hxW => hcon ⟨x, hxW, rfl⟩, rfl⟩
    rw [e]
    exact isOpen_traceTripleRegion.inter (hclosed _ hW.isClosed_compl).isOpen_compl
  refine ⟨c, hcmk, hcont, ?_, ?_⟩
  · refine IsOpenEmbedding.of_continuous_injective_isOpenMap
      (hcont.comp continuous_subtype_val) ?_ ?_
    · intro x y hxy
      exact Subtype.ext (hinj x x.2 y y.2 hxy)
    · intro V hV
      have e : (fun x : L => c x) '' V = c '' (Subtype.val '' V) := by
        rw [Set.image_image]
      rw [e]
      refine hopen _ (hLopen.isOpenMap_subtype_val V hV) ?_
      rintro _ ⟨x, -, rfl⟩
      exact x.2
  · ext p
    constructor
    · rintro ⟨x, rfl⟩
      exact (hpre x).1 x.2
    · intro hp
      obtain ⟨x, hxL, hx⟩ := hsurj p hp
      exact ⟨⟨x, hxL⟩, hx⟩

end SU2Rep
